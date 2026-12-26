// Point 32: BBMCX / Tomita-ReNUMBER 24-Core C++20/OpenMP Reflection-Core Solver for r_3(212) >= 44
// Exact 100% sound & complete enumeration of all K-pair reflection cores + exhaustive [0, 211] extensions.
// Compile: g++ -O3 -std=c++20 -march=native -fopenmp -o folded_fast.exe folded_fast.cpp
// Usage: folded_fast.exe <K> <axis:212|213> [target=44] [perm:0..3] [recolor:0|1]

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
    inline void set(int i) {
        if (i < 64) lo |= (u64(1) << i);
        else hi |= (u64(1) << (i - 64));
    }
    inline void clear(int i) {
        if (i < 64) lo &= ~(u64(1) << i);
        else hi &= ~(u64(1) << (i - 64));
    }
    inline bool test(int i) const {
        return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL);
    }
    inline int first_bit() const {
        return lo ? std::countr_zero(lo) : (64 + std::countr_zero(hi));
    }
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
    inline void drop(const M256& o) {
        w[0] &= ~o.w[0]; w[1] &= ~o.w[1]; w[2] &= ~o.w[2]; w[3] &= ~o.w[3];
    }
    inline void or_with(const M256& o) {
        w[0] |= o.w[0]; w[1] |= o.w[1]; w[2] |= o.w[2]; w[3] |= o.w[3];
    }
};

static constexpr int N_FULL = 212;
static constexpr int MAX_M = 112;
static constexpr int MAX_K = 26;

int G_L = 0, G_M = 0, G_K = 0, G_TARGET = 44, G_PERM = 0, G_RECOLOR = 1;
int PERM_TO_ORIG[MAX_M];
int ORIG_TO_PERM[MAX_M];

M128 G_BINARY[MAX_M];
M128 G_TRIPLE[MAX_M][MAX_M];
M256 G_AP_BAN[N_FULL][N_FULL];

static void init_tables(int L, int perm_mode) {
    G_L = L;
    G_M = L / 2;
    M128 raw_bin[MAX_M];
    int tri_deg[MAX_M] = {};
    int bin_deg[MAX_M] = {};

    auto fold = [L](int x) { return std::min(x, L - 1 - x); };
    struct Tri { int i, j, k; };
    vector<Tri> tris;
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
                raw_bin[uniq[0]].set(uniq[1]);
                raw_bin[uniq[1]].set(uniq[0]);
            } else if (nu == 3) {
                tris.push_back({uniq[0], uniq[1], uniq[2]});
                tri_deg[uniq[0]]++; tri_deg[uniq[1]]++; tri_deg[uniq[2]]++;
            } else abort();
        }
    }
    for (int i = 0; i < G_M; ++i) bin_deg[i] = raw_bin[i].pop();

    vector<int> order(G_M);
    for (int i = 0; i < G_M; ++i) order[i] = i;
    if (perm_mode == 1) {
        reverse(order.begin(), order.end());
    } else if (perm_mode == 2) {
        // High conflict degree first (goes into early cliques!)
        sort(order.begin(), order.end(), [&](int a, int b) {
            int sa = bin_deg[a] * 1000 + tri_deg[a];
            int sb = bin_deg[b] * 1000 + tri_deg[b];
            return sa != sb ? sa > sb : a < b;
        });
    } else if (perm_mode == 3) {
        // Low conflict degree first (high degree vertices branched on first!)
        sort(order.begin(), order.end(), [&](int a, int b) {
            int sa = bin_deg[a] * 1000 + tri_deg[a];
            int sb = bin_deg[b] * 1000 + tri_deg[b];
            return sa != sb ? sa < sb : a < b;
        });
    }
    for (int p = 0; p < G_M; ++p) {
        PERM_TO_ORIG[p] = order[p];
        ORIG_TO_PERM[order[p]] = p;
    }

    memset(G_BINARY, 0, sizeof(G_BINARY));
    memset(G_TRIPLE, 0, sizeof(G_TRIPLE));
    for (int i = 0; i < G_M; ++i) {
        for (int j = 0; j < G_M; ++j) {
            if (raw_bin[i].test(j)) {
                G_BINARY[ORIG_TO_PERM[i]].set(ORIG_TO_PERM[j]);
            }
        }
    }
    for (const auto& t : tris) {
        int i = ORIG_TO_PERM[t.i], j = ORIG_TO_PERM[t.j], k = ORIG_TO_PERM[t.k];
        G_TRIPLE[i][j].set(k); G_TRIPLE[i][k].set(j);
        G_TRIPLE[j][i].set(k); G_TRIPLE[j][k].set(i);
        G_TRIPLE[k][i].set(j); G_TRIPLE[k][j].set(i);
    }

    memset(G_AP_BAN, 0, sizeof(G_AP_BAN));
    for (int x = 0; x < N_FULL; ++x) {
        for (int y = 0; y < N_FULL; ++y) {
            if (x == y) continue;
            int z1 = 2 * x - y;
            if (0 <= z1 && z1 < N_FULL) G_AP_BAN[x][y].set(z1);
            int z2 = 2 * y - x;
            if (0 <= z2 && z2 < N_FULL) G_AP_BAN[x][y].set(z2);
            if (((x + y) & 1) == 0) G_AP_BAN[x][y].set((x + y) >> 1);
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
    u64 max_hist[64] = {};
    u64 elig_hist[256] = {};
    int best_len = 0;
    int best_witness[64] = {};
};

static void process_core(const int* chosen, ThreadStats& st) {
    st.cores++;
    int centered[64];
    int n_core = 2 * G_K;
    for (int i = 0; i < G_K; ++i) {
        int orig = PERM_TO_ORIG[chosen[i]];
        centered[2 * i] = orig;
        centered[2 * i + 1] = G_L - 1 - orig;
    }
    sort(centered, centered + n_core);
    int max_shift = centered[0];

    int sites[64];
    int local_best[64];
    for (int t = 0; t <= max_shift; ++t) {
        st.placements++;
        M256 forbidden;
        for (int i = 0; i < n_core; ++i) {
            sites[i] = centered[i] - t;
            forbidden.set(sites[i]);
        }
        for (int i = 0; i < n_core; ++i) {
            for (int j = 0; j < i; ++j) {
                forbidden.or_with(G_AP_BAN[sites[i]][sites[j]]);
            }
        }
        M256 pool;
        pool.w[0] = ~forbidden.w[0];
        pool.w[1] = ~forbidden.w[1];
        pool.w[2] = ~forbidden.w[2];
        pool.w[3] = (~forbidden.w[3]) & ((u64(1) << (N_FULL - 192)) - 1);

        int elig = pool.pop();
        if (elig < 256) st.elig_hist[elig]++;

        int best_len = n_core;
        memcpy(local_best, sites, n_core * sizeof(int));
        if (elig > 0) {
            extend_dfs(sites, n_core, pool, best_len, local_best, G_TARGET);
        }
        if (best_len < 64) st.max_hist[best_len]++;
        if (best_len > st.best_len) {
            if (!is_free_vec(local_best, best_len)) abort();
            st.best_len = best_len;
            memcpy(st.best_witness, local_best, best_len * sizeof(int));
        }
    }
}

// Build `need - 1` cliques (with optional Tomita 1-step Re-NUMBER repair) and return remaining vertices to branch on
static inline int build_branch_list(int need, M128 avail, const M128 link_l[MAX_M], int* branch_verts) {
    M128 rem = avail;
    M128 cliques[MAX_K];
    int kmax = need - 1;
    int g = 0;
    while (!rem.empty() && g < kmax) {
        M128 cliq = rem;
        M128 cset;
        while (!cliq.empty()) {
            int i = cliq.first_bit();
            rem.clear(i);
            cset.set(i);
            cliq &= link_l[i];
        }
        cliques[g++] = cset;
    }
    if (rem.empty()) return 0; // PRUNED! avail covered by <= need - 1 cliques!

    // Optional Tomita Re-NUMBER repair: try to absorb vertices of `rem` into cliques[0..kmax-1]
    if (G_RECOLOR && kmax >= 2) {
        u64 lo = rem.lo, hi = rem.hi;
        auto try_absorb = [&](int v) {
            // Check if v has exactly 1 non-neighbor w in some clique c < kmax - 1,
            // and w is adjacent to ALL vertices in some clique d > c (or d != c).
            const M128& lv = link_l[v];
            for (int c = 0; c < kmax; ++c) {
                M128 diff = cliques[c].andnot(lv);
                if (diff.empty()) {
                    // v is already adjacent to all of cliques[c]! (Can happen after previous swaps)
                    cliques[c].set(v);
                    rem.clear(v);
                    return;
                }
                if (diff.pop() == 1) {
                    int w = diff.first_bit();
                    const M128& lw = link_l[w];
                    for (int d = 0; d < kmax; ++d) {
                        if (d == c) continue;
                        if (cliques[d].andnot(lw).empty()) {
                            cliques[c].clear(w);
                            cliques[d].set(w);
                            cliques[c].set(v);
                            rem.clear(v);
                            return;
                        }
                    }
                }
            }
        };
        while (lo) { int v = std::countr_zero(lo); lo &= lo - 1; try_absorb(v); }
        while (hi) { int v = 64 + std::countr_zero(hi); hi &= hi - 1; try_absorb(v); }
        if (rem.empty()) return 0;
    }

    // Collect remaining vertices (order: descending bit index, matching folded.mjs popping from end!)
    int nb = 0;
    u64 lo = rem.lo, hi = rem.hi;
    while (lo) { int v = std::countr_zero(lo); lo &= lo - 1; branch_verts[nb++] = v; }
    while (hi) { int v = 64 + std::countr_zero(hi); hi &= hi - 1; branch_verts[nb++] = v; }
    return nb;
}

struct WorkerState {
    M128 link[MAX_K + 1][MAX_M];
    int chosen[MAX_K];
    ThreadStats st;

    void dfs(int l, M128 avail) {
        st.nodes++;
        int need = G_K - l;
        if (need == 0) {
            process_core(chosen, st);
            return;
        }
        if (avail.pop() < need) return;
        if (need == 1) {
            // Every remaining vertex in avail gives a valid K-core!
            u64 lo = avail.lo, hi = avail.hi;
            while (lo) { int i = std::countr_zero(lo); lo &= lo - 1; chosen[l] = i; st.nodes++; process_core(chosen, st); }
            while (hi) { int i = 64 + std::countr_zero(hi); hi &= hi - 1; chosen[l] = i; st.nodes++; process_core(chosen, st); }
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

            u64 lo = next_avail.lo, hi = next_avail.hi;
            while (lo) {
                int t = std::countr_zero(lo); lo &= lo - 1;
                link[l + 1][t] = link[l][t] | G_TRIPLE[i][t];
            }
            while (hi) {
                int t = 64 + std::countr_zero(hi); hi &= hi - 1;
                link[l + 1][t] = link[l][t] | G_TRIPLE[i][t];
            }
            dfs(l + 1, next_avail);
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "Usage: folded_fast <K> <axis:212|213> [target=44] [perm:0..3] [recolor:0|1]\n";
        return 2;
    }
    G_K = atoi(argv[1]);
    int axis = atoi(argv[2]);
    if (argc >= 4) G_TARGET = atoi(argv[3]);
    if (argc >= 5) G_PERM = atoi(argv[4]);
    if (argc >= 6) G_RECOLOR = atoi(argv[5]);
    if (axis != 212 && axis != 213) { cerr << "axis must be 212 or 213\n"; return 2; }

    auto t0 = chrono::steady_clock::now();
    init_tables(axis - 1, G_PERM);

    M128 avail0;
    for (int i = 0; i < G_M; ++i) avail0.set(i);

    WorkerState root;
    for (int i = 0; i < G_M; ++i) root.link[0][i] = G_BINARY[i];

    struct Job { int c0, c1; M128 avail2; };
    vector<Job> jobs;
    u64 top_nodes = 1;

    int bv0[MAX_M], bv1[MAX_M];
    int nb0 = build_branch_list(G_K, avail0, root.link[0], bv0);
    M128 a0 = avail0;
    for (int p0 = nb0 - 1; p0 >= 0; --p0) {
        int i0 = bv0[p0];
        a0.clear(i0);
        M128 a1 = a0.andnot(root.link[0][i0]);
        if (a1.pop() < G_K - 1) continue;
        top_nodes++;
        for (int t = 0; t < G_M; ++t) if (a1.test(t)) root.link[1][t] = root.link[0][t] | G_TRIPLE[i0][t];
        int nb1 = build_branch_list(G_K - 1, a1, root.link[1], bv1);
        M128 cur1 = a1;
        for (int p1 = nb1 - 1; p1 >= 0; --p1) {
            int i1 = bv1[p1];
            cur1.clear(i1);
            M128 a2 = cur1.andnot(root.link[1][i1]);
            if (a2.pop() < G_K - 2) continue;
            jobs.push_back({i0, i1, a2});
        }
    }

    int nthreads = omp_get_max_threads();
    cout << "folded_fast: K=" << G_K << " axis=" << axis << " perm=" << G_PERM << " recolor=" << G_RECOLOR
         << " threads=" << nthreads << " level2_jobs=" << jobs.size() << endl;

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
            u64 lo = job.avail2.lo, hi = job.avail2.hi;
            while (lo) { int t = std::countr_zero(lo); lo &= lo - 1; ws.link[2][t] = G_BINARY[t] | G_TRIPLE[job.c0][t] | G_TRIPLE[job.c1][t]; }
            while (hi) { int t = 64 + std::countr_zero(hi); hi &= hi - 1; ws.link[2][t] = G_BINARY[t] | G_TRIPLE[job.c0][t] | G_TRIPLE[job.c1][t]; }
            ws.dfs(2, job.avail2);
            size_t d = done_jobs.fetch_add(1, memory_order_relaxed) + 1;
            if (d % 250 == 0 || d == jobs.size()) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                #pragma omp critical
                {
                    cout << "[progress] " << d << "/" << jobs.size() << " jobs (" << el << " s)" << endl;
                }
            }
        }
        all_stats[tid] = ws.st;
    }

    ThreadStats tot;
    tot.nodes = top_nodes;
    for (const auto& s : all_stats) {
        tot.nodes += s.nodes; tot.cores += s.cores; tot.placements += s.placements;
        for (int i = 0; i < 64; ++i) tot.max_hist[i] += s.max_hist[i];
        for (int i = 0; i < 256; ++i) tot.elig_hist[i] += s.elig_hist[i];
        if (s.best_len > tot.best_len) {
            tot.best_len = s.best_len;
            memcpy(tot.best_witness, s.best_witness, s.best_len * sizeof(int));
        }
    }

    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "DONE in " << elapsed << " s | nodes=" << tot.nodes << " cores=" << tot.cores << " placements=" << tot.placements << "\n";
    cout << "maxSizeHistogram:";
    for (int i = 0; i < 64; ++i) if (tot.max_hist[i]) cout << " " << i << ":" << tot.max_hist[i];
    cout << "\nreachesTarget=" << (tot.best_len >= G_TARGET ? "true" : "false") << " best_len=" << tot.best_len << endl;
    if (tot.best_len > 0) {
        cout << "witness(1-based):";
        for (int i = 0; i < tot.best_len; ++i) cout << " " << (tot.best_witness[i] + 1);
        cout << endl;
    }
    return 0;
}
