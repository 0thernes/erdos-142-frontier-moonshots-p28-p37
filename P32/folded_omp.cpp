// Point 32: 24-Core C++20/OpenMP Ultra-Fast Exact Reflection-Core Enumerator & Extender for r_3(212) >= 44
// Mathematically identical semantics to attack18/folded.mjs (all K-pair reflection cores in [0, L-1],
// unfolded and shifted left by all t in [0, centered[0]], extended exhaustively in [0, 211] up to target 44).
// Compile: g++ -O3 -std=c++20 -march=native -fopenmp -o folded_omp.exe folded_omp.cpp
// Usage: folded_omp.exe <K> <axis:212|213> [target=44] [opt_order:0|1]

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <mutex>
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
    inline bool empty() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    inline int pop() const {
        return std::popcount(w[0]) + std::popcount(w[1]) + std::popcount(w[2]) + std::popcount(w[3]);
    }
    inline void set(int i) { w[i >> 6] |= (u64(1) << (i & 63)); }
    inline void clear(int i) { w[i >> 6] &= ~(u64(1) << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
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

int G_L = 0;
int G_M = 0;
int G_K = 0;
int G_TARGET = 44;
int G_OPT_ORDER = 0;

// Conflict tables on folded pairs 0..G_M-1
M128 G_BINARY[MAX_M];
M128 G_TRIPLE[MAX_M][MAX_M];
// Precomputed site-level 3-AP exclusion table in [0, 211]: G_AP_BAN[x][y] = all z forming 3-AP with {x, y}
M256 G_AP_BAN[N_FULL][N_FULL];

static void init_tables(int L) {
    G_L = L;
    G_M = L / 2;
    memset(G_BINARY, 0, sizeof(G_BINARY));
    memset(G_TRIPLE, 0, sizeof(G_TRIPLE));
    memset(G_AP_BAN, 0, sizeof(G_AP_BAN));

    auto fold = [L](int x) { return std::min(x, L - 1 - x); };
    for (int a = 0; a < L; ++a) {
        for (int b = a + 1; 2 * b - a < L; ++b) {
            int c = 2 * b - a;
            int fa = fold(a), fb = fold(b), fc = fold(c);
            if (fa == G_M || fb == G_M || fc == G_M) continue; // odd L midpoint omitted
            int u[3] = {fa, fb, fc};
            sort(u, u + 3);
            int uniq[3], nu = 0;
            for (int t = 0; t < 3; ++t) {
                if (nu == 0 || u[t] != uniq[nu - 1]) uniq[nu++] = u[t];
            }
            if (nu == 2) {
                G_BINARY[uniq[0]].set(uniq[1]);
                G_BINARY[uniq[1]].set(uniq[0]);
            } else if (nu == 3) {
                int i = uniq[0], j = uniq[1], k = uniq[2];
                G_TRIPLE[i][j].set(k); G_TRIPLE[i][k].set(j);
                G_TRIPLE[j][i].set(k); G_TRIPLE[j][k].set(i);
                G_TRIPLE[k][i].set(j); G_TRIPLE[k][j].set(i);
            } else {
                abort();
            }
        }
    }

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

// Fast exact recursive extension of `sites[0..ns-1]` using candidates in `pool` up to `target`
static void extend_dfs(int* sites, int ns, const M256& pool, int& best_len, int* best_sites, int target) {
    if (ns > best_len) {
        best_len = ns;
        memcpy(best_sites, sites, ns * sizeof(int));
    }
    if (best_len >= target) return;
    int pcnt = pool.pop();
    if (ns + pcnt <= best_len) return;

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
        centered[2 * i] = chosen[i];
        centered[2 * i + 1] = G_L - 1 - chosen[i];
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
        if (n_core + elig > n_core) {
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

        int order[MAX_M], color[MAX_M];
        int p = 0, groups = 0;

        if (!G_OPT_ORDER) {
            // Exact folded.mjs ascending greedy clique cover
            M128 rem = avail;
            while (!rem.empty()) {
                M128 cliq = rem;
                groups++;
                while (!cliq.empty()) {
                    int i = cliq.first_bit();
                    rem.clear(i);
                    cliq &= link[l][i];
                    order[p] = i;
                    color[p++] = groups;
                }
            }
        } else {
            // Degree-descending greedy clique cover (picks highest-degree vertices inside avail first -> tighter upper bound!)
            int verts[MAX_M], deg[MAX_M], nv = 0;
            u64 lo = avail.lo, hi = avail.hi;
            while (lo) { int i = std::countr_zero(lo); lo &= lo - 1; verts[nv] = i; deg[nv++] = (link[l][i] & avail).pop(); }
            while (hi) { int i = 64 + std::countr_zero(hi); hi &= hi - 1; verts[nv] = i; deg[nv++] = (link[l][i] & avail).pop(); }
            // Sort indices by descending degree (simple insertion sort on small nv <= 106 is super fast)
            for (int a = 1; a < nv; ++a) {
                int va = verts[a], da = deg[a], b = a - 1;
                while (b >= 0 && deg[b] < da) {
                    verts[b + 1] = verts[b];
                    deg[b + 1] = deg[b];
                    --b;
                }
                verts[b + 1] = va;
                deg[b + 1] = da;
            }
            M128 rem = avail;
            int idx_start = 0;
            while (!rem.empty()) {
                while (!rem.test(verts[idx_start])) idx_start++;
                M128 cliq = rem;
                groups++;
                for (int idx = idx_start; idx < nv && !cliq.empty(); ++idx) {
                    int i = verts[idx];
                    if (cliq.test(i)) {
                        rem.clear(i);
                        cliq &= link[l][i];
                        order[p] = i;
                        color[p++] = groups;
                    }
                }
            }
        }

        while (p > 0 && color[--p] >= need) {
            int i = order[p];
            avail.clear(i);
            chosen[l] = i;
            M128 next_avail = avail.andnot(link[l][i]);
            if (next_avail.pop() < need - 1) continue;

            // Rebuild link rows ONLY for surviving vertices in next_avail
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

struct RootTask {
    int c0, c1;
    M128 avail2;
    M128 link1_snapshot[MAX_M]; // wait, we can recompute link[2] from G_BINARY | G_TRIPLE[c0] | G_TRIPLE[c1]!
};

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "Usage: folded_omp <K> <axis:212|213> [target=44] [opt_order:0|1]\n";
        return 2;
    }
    G_K = atoi(argv[1]);
    int axis = atoi(argv[2]);
    if (argc >= 4) G_TARGET = atoi(argv[3]);
    if (argc >= 5) G_OPT_ORDER = atoi(argv[4]);
    if (axis != 212 && axis != 213) { cerr << "axis must be 212 or 213\n"; return 2; }

    auto t0 = chrono::steady_clock::now();
    init_tables(axis - 1);

    // Build exact top-2 levels sequentially to create thousands of balanced parallel tasks!
    // Level 0
    M128 avail0;
    for (int i = 0; i < G_M; ++i) avail0.set(i);

    WorkerState root;
    for (int i = 0; i < G_M; ++i) root.link[0][i] = G_BINARY[i];

    // Generate level-0 order
    auto make_order = [&](int l, M128 avail, const M128 link_l[MAX_M], vector<pair<int,int>>& oc) {
        oc.clear();
        int groups = 0;
        if (!G_OPT_ORDER) {
            M128 rem = avail;
            while (!rem.empty()) {
                M128 cliq = rem;
                groups++;
                while (!cliq.empty()) {
                    int i = cliq.first_bit();
                    rem.clear(i);
                    cliq &= link_l[i];
                    oc.push_back({i, groups});
                }
            }
        } else {
            int verts[MAX_M], deg[MAX_M], nv = 0;
            u64 lo = avail.lo, hi = avail.hi;
            while (lo) { int i = std::countr_zero(lo); lo &= lo - 1; verts[nv] = i; deg[nv++] = (link_l[i] & avail).pop(); }
            while (hi) { int i = 64 + std::countr_zero(hi); hi &= hi - 1; verts[nv] = i; deg[nv++] = (link_l[i] & avail).pop(); }
            for (int a = 1; a < nv; ++a) {
                int va = verts[a], da = deg[a], b = a - 1;
                while (b >= 0 && deg[b] < da) { verts[b + 1] = verts[b]; deg[b + 1] = deg[b]; --b; }
                verts[b + 1] = va; deg[b + 1] = da;
            }
            M128 rem = avail;
            int idx_start = 0;
            while (!rem.empty()) {
                while (!rem.test(verts[idx_start])) idx_start++;
                M128 cliq = rem;
                groups++;
                for (int idx = idx_start; idx < nv && !cliq.empty(); ++idx) {
                    int i = verts[idx];
                    if (cliq.test(i)) {
                        rem.clear(i);
                        cliq &= link_l[i];
                        oc.push_back({i, groups});
                    }
                }
            }
        }
    };

    struct Job { int c0, c1; M128 avail2; };
    vector<Job> jobs;
    u64 top_nodes = 1;

    vector<pair<int,int>> oc0, oc1;
    make_order(0, avail0, root.link[0], oc0);
    M128 a0 = avail0;
    for (int p0 = (int)oc0.size() - 1; p0 >= 0 && oc0[p0].second >= G_K; --p0) {
        int i0 = oc0[p0].first;
        a0.clear(i0);
        M128 a1 = a0.andnot(root.link[0][i0]);
        if (a1.pop() < G_K - 1) continue;
        top_nodes++;
        for (int t = 0; t < G_M; ++t) {
            if (a1.test(t)) root.link[1][t] = root.link[0][t] | G_TRIPLE[i0][t];
        }
        make_order(1, a1, root.link[1], oc1);
        M128 cur1 = a1;
        for (int p1 = (int)oc1.size() - 1; p1 >= 0 && oc1[p1].second >= G_K - 1; --p1) {
            int i1 = oc1[p1].first;
            cur1.clear(i1);
            M128 a2 = cur1.andnot(root.link[1][i1]);
            if (a2.pop() < G_K - 2) continue;
            jobs.push_back({i0, i1, a2});
        }
    }

    int nthreads = omp_get_max_threads();
    cout << "folded_omp: K=" << G_K << " axis=" << axis << " (L=" << G_L << ", M=" << G_M
         << ") target=" << G_TARGET << " opt_order=" << G_OPT_ORDER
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
            while (lo) {
                int t = std::countr_zero(lo); lo &= lo - 1;
                ws.link[2][t] = G_BINARY[t] | G_TRIPLE[job.c0][t] | G_TRIPLE[job.c1][t];
            }
            while (hi) {
                int t = 64 + std::countr_zero(hi); hi &= hi - 1;
                ws.link[2][t] = G_BINARY[t] | G_TRIPLE[job.c0][t] | G_TRIPLE[job.c1][t];
            }
            ws.dfs(2, job.avail2);
            done_jobs.fetch_add(1, memory_order_relaxed);
        }
        all_stats[tid] = ws.st;
    }

    ThreadStats tot;
    tot.nodes = top_nodes;
    for (const auto& s : all_stats) {
        tot.nodes += s.nodes;
        tot.cores += s.cores;
        tot.placements += s.placements;
        for (int i = 0; i < 64; ++i) tot.max_hist[i] += s.max_hist[i];
        for (int i = 0; i < 256; ++i) tot.elig_hist[i] += s.elig_hist[i];
        if (s.best_len > tot.best_len) {
            tot.best_len = s.best_len;
            memcpy(tot.best_witness, s.best_witness, s.best_len * sizeof(int));
        }
    }

    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "DONE in " << elapsed << " s\n";
    cout << "nodes=" << tot.nodes << " cores=" << tot.cores << " placements=" << tot.placements << "\n";
    cout << "maxSizeHistogram:";
    for (int i = 0; i < 64; ++i) if (tot.max_hist[i]) cout << " " << i << ":" << tot.max_hist[i];
    cout << "\neligibleHistogram:";
    for (int i = 0; i < 256; ++i) if (tot.elig_hist[i]) cout << " " << i << ":" << tot.elig_hist[i];
    cout << "\nreachesTarget=" << (tot.best_len >= G_TARGET ? "true" : "false")
         << " best_len=" << tot.best_len << "\nwitness(1-based):";
    for (int i = 0; i < tot.best_len; ++i) cout << " " << (tot.best_witness[i] + 1);
    cout << endl;
    return 0;
}
