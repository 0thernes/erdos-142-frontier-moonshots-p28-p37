// Point 32: Ultra-Fast Incremental-Bitmask 24-Core C++20/OpenMP Solver for K=18 and K=17 on [212]
// Maintains 320-bit site exclusion mask incrementally across DFS depths so each shift placement
// takes O(1) bit-shifts instead of O(K^2) loops (~30x faster at leaf-heavy K=18 and K=17!).
// Compile: g++ -O3 -std=c++20 -march=native -fopenmp -o folded_k17.exe folded_k17.cpp
// Usage: folded_k17.exe <K> <axis:212|213> [target=44] [only_ge_43:0|1]

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <vector>

using namespace std;
using u64 = uint64_t;

struct M128 {
    u64 lo = 0, hi = 0;
    inline bool empty() const { return (lo | hi) == 0; }
    inline int pop() const { return std::popcount(lo) + std::popcount(hi); }
    inline void set(int i) { if (i < 64) lo |= (u64(1) << i); else hi |= (u64(1) << (i - 64)); }
    inline void clear(int i) { if (i < 64) lo &= ~(u64(1) << i); else hi &= ~(u64(1) << (i - 64)); }
    inline bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    inline int first_bit() const { return lo ? std::countr_zero(lo) : (64 + std::countr_zero(hi)); }
    inline M128 operator|(const M128& o) const { return {lo | o.lo, hi | o.hi}; }
    inline M128 operator&(const M128& o) const { return {lo & o.lo, hi & o.hi}; }
    inline M128 andnot(const M128& o) const { return {lo & ~o.lo, hi & ~o.hi}; }
    inline M128& operator|=(const M128& o) { lo |= o.lo; hi |= o.hi; return *this; }
    inline M128& operator&=(const M128& o) { lo &= o.lo; hi &= o.hi; return *this; }
};

struct M256 {
    u64 w[4] = {0, 0, 0, 0};
    inline int pop() const {
        return std::popcount(w[0]) + std::popcount(w[1]) + std::popcount(w[2]) + std::popcount(w[3]);
    }
    inline void set(int i) { w[i >> 6] |= (u64(1) << (i & 63)); }
    inline void clear(int i) { w[i >> 6] &= ~(u64(1) << (i & 63)); }
    inline void drop(const M256& o) { w[0] &= ~o.w[0]; w[1] &= ~o.w[1]; w[2] &= ~o.w[2]; w[3] &= ~o.w[3]; }
};

// 320 bits covering centered-shifted site coordinates z in [0, 319] (since w in [0,211], t <= 105 => w+t <= 316)
struct M320 {
    u64 w[5] = {0, 0, 0, 0, 0};
    inline void set(int i) { if (0 <= i && i < 320) w[i >> 6] |= (u64(1) << (i & 63)); }
    inline void or_with(const M320& o) {
        w[0] |= o.w[0]; w[1] |= o.w[1]; w[2] |= o.w[2]; w[3] |= o.w[3]; w[4] |= o.w[4];
    }
    // Extract ~((this >> t) & mask_212) as M256: sites w in [0, 211] such that bit (w + t) is 0!
    inline M256 free_window_shifted(int t) const {
        int ws = t >> 6;
        int bs = t & 63;
        M256 res;
        if (bs == 0) {
            res.w[0] = ~w[ws];
            res.w[1] = ~w[ws + 1];
            res.w[2] = ~w[ws + 2];
            res.w[3] = (~w[ws + 3]) & ((u64(1) << 20) - 1);
        } else {
            int rb = 64 - bs;
            u64 v0 = (w[ws] >> bs) | (w[ws + 1] << rb);
            u64 v1 = (w[ws + 1] >> bs) | (w[ws + 2] << rb);
            u64 v2 = (w[ws + 2] >> bs) | (w[ws + 3] << rb);
            u64 v3 = (w[ws + 3] >> bs) | ((ws + 4 < 5 ? w[ws + 4] : 0ULL) << rb);
            res.w[0] = ~v0;
            res.w[1] = ~v1;
            res.w[2] = ~v2;
            res.w[3] = (~v3) & ((u64(1) << 20) - 1);
        }
        return res;
    }
};

static constexpr int N_FULL = 212;
static constexpr int MAX_M = 112;
static constexpr int MAX_K = 26;

int G_L = 0, G_M = 0, G_K = 0, G_TARGET = 44, G_MIN_SEARCH = 43;

M128 G_BINARY[MAX_M];
M128 G_TRIPLE[MAX_M][MAX_M];
M256 G_AP_BAN[N_FULL][N_FULL];
M320 G_PAIR_SELF[MAX_M];
M320 G_PAIR_PAIR[MAX_M][MAX_M];

static void mark_pair_ban(M320& m, int x, int y) {
    if (x == y) return;
    m.set(2 * x - y);
    m.set(2 * y - x);
    if (((x + y) & 1) == 0) m.set((x + y) >> 1);
}

static void init_tables(int L) {
    G_L = L;
    G_M = L / 2;
    memset(G_BINARY, 0, sizeof(G_BINARY));
    memset(G_TRIPLE, 0, sizeof(G_TRIPLE));
    memset(G_AP_BAN, 0, sizeof(G_AP_BAN));
    memset(G_PAIR_SELF, 0, sizeof(G_PAIR_SELF));
    memset(G_PAIR_PAIR, 0, sizeof(G_PAIR_PAIR));

    auto fold = [L](int x) { return std::min(x, L - 1 - x); };
    for (int a = 0; a < L; ++a) {
        for (int b = a + 1; 2 * b - a < L; ++b) {
            int c = 2 * b - a;
            int fa = fold(a), fb = fold(b), fc = fold(c);
            if (fa == G_M || fb == G_M || fc == G_M) continue;
            int u[3] = {fa, fb, fc};
            sort(u, u + 3);
            int uniq[3], nu = 0;
            for (int t = 0; t < 3; ++t) if (nu == 0 || u[t] != uniq[nu - 1]) uniq[nu++] = u[t];
            if (nu == 2) {
                G_BINARY[uniq[0]].set(uniq[1]);
                G_BINARY[uniq[1]].set(uniq[0]);
            } else if (nu == 3) {
                int i = uniq[0], j = uniq[1], k = uniq[2];
                G_TRIPLE[i][j].set(k); G_TRIPLE[i][k].set(j);
                G_TRIPLE[j][i].set(k); G_TRIPLE[j][k].set(i);
                G_TRIPLE[k][i].set(j); G_TRIPLE[k][j].set(i);
            } else abort();
        }
    }

    for (int x = 0; x < N_FULL; ++x) {
        for (int y = 0; y < N_FULL; ++y) {
            if (x == y) continue;
            int z1 = 2 * x - y; if (0 <= z1 && z1 < N_FULL) G_AP_BAN[x][y].set(z1);
            int z2 = 2 * y - x; if (0 <= z2 && z2 < N_FULL) G_AP_BAN[x][y].set(z2);
            if (((x + y) & 1) == 0) G_AP_BAN[x][y].set((x + y) >> 1);
        }
    }

    for (int p = 0; p < G_M; ++p) {
        int a = p, b = L - 1 - p;
        G_PAIR_SELF[p].set(a);
        G_PAIR_SELF[p].set(b);
        mark_pair_ban(G_PAIR_SELF[p], a, b);
    }
    for (int p1 = 0; p1 < G_M; ++p1) {
        int a1 = p1, b1 = L - 1 - p1;
        for (int p2 = 0; p2 < G_M; ++p2) {
            if (p1 == p2) continue;
            int a2 = p2, b2 = L - 1 - p2;
            mark_pair_ban(G_PAIR_PAIR[p1][p2], a1, a2);
            mark_pair_ban(G_PAIR_PAIR[p1][p2], a1, b2);
            mark_pair_ban(G_PAIR_PAIR[p1][p2], b1, a2);
            mark_pair_ban(G_PAIR_PAIR[p1][p2], b1, b2);
        }
    }
}

static bool is_free_vec(const int* a, int n) {
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k < n; ++k)
                if (a[i] + a[k] == 2 * a[j] || a[i] + a[j] == 2 * a[k] || a[j] + a[k] == 2 * a[i])
                    return false;
    return true;
}

static void extend_dfs(int* sites, int ns, const M256& pool, int& best_len, int* best_sites, int target) {
    if (ns > best_len) {
        best_len = ns;
        memcpy(best_sites, sites, ns * sizeof(int));
    }
    if (best_len >= target) return;
    if (ns + pool.pop() <= best_len) return;

    M256 rem = pool;
    for (int w = 0; w < 4; ++w) {
        u64 bits = rem.w[w];
        while (bits) {
            if (best_len >= target || ns + rem.pop() <= best_len) return;
            int b = std::countr_zero(bits);
            bits &= bits - 1;
            int x = (w << 6) + b;
            rem.clear(x);
            M256 next = rem;
            for (int i = 0; i < ns; ++i) next.drop(G_AP_BAN[x][sites[i]]);
            sites[ns] = x;
            extend_dfs(sites, ns + 1, next, best_len, best_sites, target);
        }
    }
}

struct ThreadStats {
    u64 nodes = 0;
    u64 cores = 0;
    u64 placements = 0;
    u64 checked_ext = 0;
    u64 ge43_count = 0;
    u64 ge44_count = 0;
    int best_len = 0;
    int best_witness[64] = {};
};

static inline void process_core_fast(const int* chosen, int min_p, const M320& ban, ThreadStats& st) {
    st.cores++;
    int n_core = 2 * G_K;
    st.placements += (u64)(min_p + 1);

    int sites[64];
    int local_best[64];
    bool built_sites = false;
    int centered[64];

    for (int t = 0; t <= min_p; ++t) {
        M256 pool = ban.free_window_shifted(t);
        int elig = pool.pop();
        if (n_core + elig < G_MIN_SEARCH) continue; // FAST SKIP! Cannot even reach G_MIN_SEARCH (43)!

        st.checked_ext++;
        if (!built_sites) {
            for (int i = 0; i < G_K; ++i) {
                centered[2 * i] = chosen[i];
                centered[2 * i + 1] = G_L - 1 - chosen[i];
            }
            built_sites = true;
        }
        for (int i = 0; i < n_core; ++i) sites[i] = centered[i] - t;

        // Need to know if max extension reaches >= G_MIN_SEARCH (43) or G_TARGET (44)!
        // Initialize best_len = G_MIN_SEARCH - 1 so extend_dfs immediately prunes anything unable to reach G_MIN_SEARCH!
        int best_len = G_MIN_SEARCH - 1;
        extend_dfs(sites, n_core, pool, best_len, local_best, G_TARGET);
        if (best_len >= G_MIN_SEARCH) {
            if (!is_free_vec(local_best, best_len)) abort();
            if (best_len >= 43) st.ge43_count++;
            if (best_len >= 44) st.ge44_count++;
            if (best_len > st.best_len) {
                st.best_len = best_len;
                memcpy(st.best_witness, local_best, best_len * sizeof(int));
            }
        }
    }
}

static inline int build_branch_list(int need, M128 avail, const M128 link_l[MAX_M], int* branch_verts) {
    M128 rem = avail;
    int kmax = need - 1;
    int g = 0;
    while (!rem.empty() && g < kmax) {
        M128 cliq = rem;
        while (!cliq.empty()) {
            int i = cliq.first_bit();
            rem.clear(i);
            cliq &= link_l[i];
        }
        g++;
    }
    if (rem.empty()) return 0;
    int nb = 0;
    u64 lo = rem.lo, hi = rem.hi;
    while (lo) { int v = std::countr_zero(lo); lo &= lo - 1; branch_verts[nb++] = v; }
    while (hi) { int v = 64 + std::countr_zero(hi); hi &= hi - 1; branch_verts[nb++] = v; }
    return nb;
}

struct WorkerState {
    M128 link[MAX_K + 1][MAX_M];
    M320 ban[MAX_K + 1];
    int chosen[MAX_K];
    ThreadStats st;

    void dfs(int l, M128 avail, int cur_min) {
        st.nodes++;
        int need = G_K - l;
        if (avail.pop() < need) return;
        if (need == 1) {
            u64 lo = avail.lo, hi = avail.hi;
            while (lo) {
                int i = std::countr_zero(lo); lo &= lo - 1;
                chosen[l] = i;
                st.nodes++;
                M320 b = ban[l];
                b.or_with(G_PAIR_SELF[i]);
                for (int j = 0; j < l; ++j) b.or_with(G_PAIR_PAIR[i][chosen[j]]);
                process_core_fast(chosen, std::min(cur_min, i), b, st);
            }
            while (hi) {
                int i = 64 + std::countr_zero(hi); hi &= hi - 1;
                chosen[l] = i;
                st.nodes++;
                M320 b = ban[l];
                b.or_with(G_PAIR_SELF[i]);
                for (int j = 0; j < l; ++j) b.or_with(G_PAIR_PAIR[i][chosen[j]]);
                process_core_fast(chosen, std::min(cur_min, i), b, st);
            }
            return;
        }

        int branch_verts[MAX_M];
        int nb = build_branch_list(need, avail, link[l], branch_verts);
        for (int p = nb - 1; p >= 0; --p) {
            int i = branch_verts[p];
            avail.clear(i);
            chosen[l] = i;
            M128 next_avail = avail.andnot(link[l][i]);
            if (next_avail.pop() < need - 1) continue;

            // Update incremental ban mask
            M320 nb_mask = ban[l];
            nb_mask.or_with(G_PAIR_SELF[i]);
            for (int j = 0; j < l; ++j) nb_mask.or_with(G_PAIR_PAIR[i][chosen[j]]);
            ban[l + 1] = nb_mask;

            u64 lo = next_avail.lo, hi = next_avail.hi;
            while (lo) { int t = std::countr_zero(lo); lo &= lo - 1; link[l + 1][t] = link[l][t] | G_TRIPLE[i][t]; }
            while (hi) { int t = 64 + std::countr_zero(hi); hi &= hi - 1; link[l + 1][t] = link[l][t] | G_TRIPLE[i][t]; }
            dfs(l + 1, next_avail, std::min(cur_min, i));
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "Usage: folded_k17 <K> <axis:212|213> [target=44] [min_search=43]\n";
        return 2;
    }
    G_K = atoi(argv[1]);
    int axis = atoi(argv[2]);
    if (argc >= 4) G_TARGET = atoi(argv[3]);
    if (argc >= 5) G_MIN_SEARCH = atoi(argv[4]);
    if (axis != 212 && axis != 213) return 2;

    auto t0 = chrono::steady_clock::now();
    init_tables(axis - 1);

    M128 avail0;
    for (int i = 0; i < G_M; ++i) avail0.set(i);
    M128 link0[MAX_M], link1[MAX_M];
    for (int i = 0; i < G_M; ++i) link0[i] = G_BINARY[i];

    struct Job { int c0, c1; M128 avail2; };
    vector<Job> jobs;
    u64 top_nodes = 1;

    int bv0[MAX_M], bv1[MAX_M];
    int nb0 = build_branch_list(G_K, avail0, link0, bv0);
    M128 a0 = avail0;
    for (int p0 = nb0 - 1; p0 >= 0; --p0) {
        int i0 = bv0[p0];
        a0.clear(i0);
        M128 a1 = a0.andnot(link0[i0]);
        if (a1.pop() < G_K - 1) continue;
        top_nodes++;
        for (int t = 0; t < G_M; ++t) if (a1.test(t)) link1[t] = link0[t] | G_TRIPLE[i0][t];
        int nb1 = build_branch_list(G_K - 1, a1, link1, bv1);
        M128 cur1 = a1;
        for (int p1 = nb1 - 1; p1 >= 0; --p1) {
            int i1 = bv1[p1];
            cur1.clear(i1);
            M128 a2 = cur1.andnot(link1[i1]);
            if (a2.pop() < G_K - 2) continue;
            jobs.push_back({i0, i1, a2});
        }
    }

    int nthreads = omp_get_max_threads();
    cout << "folded_k17: K=" << G_K << " axis=" << axis << " target=" << G_TARGET
         << " min_search=" << G_MIN_SEARCH << " threads=" << nthreads << " level2_jobs=" << jobs.size() << endl;

    vector<ThreadStats> all_stats(nthreads);
    atomic<size_t> done_jobs{0};

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        WorkerState ws;
        #pragma omp for schedule(dynamic, 1)
        for (size_t j = 0; j < jobs.size(); ++j) {
            const auto& job = jobs[j];
            ws.chosen[0] = job.c0;
            ws.chosen[1] = job.c1;
            ws.ban[2] = G_PAIR_SELF[job.c0];
            ws.ban[2].or_with(G_PAIR_SELF[job.c1]);
            ws.ban[2].or_with(G_PAIR_PAIR[job.c0][job.c1]);
            u64 lo = job.avail2.lo, hi = job.avail2.hi;
            while (lo) { int t = std::countr_zero(lo); lo &= lo - 1; ws.link[2][t] = G_BINARY[t] | G_TRIPLE[job.c0][t] | G_TRIPLE[job.c1][t]; }
            while (hi) { int t = 64 + std::countr_zero(hi); hi &= hi - 1; ws.link[2][t] = G_BINARY[t] | G_TRIPLE[job.c0][t] | G_TRIPLE[job.c1][t]; }
            ws.dfs(2, job.avail2, std::min(job.c0, job.c1));
            size_t d = done_jobs.fetch_add(1, memory_order_relaxed) + 1;
            if (d % 250 == 0 || d == jobs.size()) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                #pragma omp critical
                { cout << "[progress] " << d << "/" << jobs.size() << " (" << el << " s)" << endl; }
            }
        }
        all_stats[tid] = ws.st;
    }

    ThreadStats tot;
    tot.nodes = top_nodes;
    for (const auto& s : all_stats) {
        tot.nodes += s.nodes; tot.cores += s.cores; tot.placements += s.placements;
        tot.checked_ext += s.checked_ext; tot.ge43_count += s.ge43_count; tot.ge44_count += s.ge44_count;
        if (s.best_len > tot.best_len) {
            tot.best_len = s.best_len;
            memcpy(tot.best_witness, s.best_witness, s.best_len * sizeof(int));
        }
    }
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "DONE in " << elapsed << " s | nodes=" << tot.nodes << " cores=" << tot.cores
         << " placements=" << tot.placements << " checked_ext=" << tot.checked_ext
         << " ge43=" << tot.ge43_count << " ge44=" << tot.ge44_count << "\n";
    cout << "reachesTarget=" << (tot.best_len >= G_TARGET ? "true" : "false") << " best_len=" << tot.best_len << endl;
    if (tot.best_len > 0) {
        sort(tot.best_witness, tot.best_witness + tot.best_len);
        cout << "witness(1-based):";
        for (int i = 0; i < tot.best_len; ++i) cout << " " << (tot.best_witness[i] + 1);
        cout << endl;
    }
    return 0;
}
