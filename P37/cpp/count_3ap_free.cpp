#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <iostream>
#include <iomanip>
#include <chrono>
#include <cmath>
#ifdef _OPENMP
#include <omp.h>
#endif

struct State {
    uint64_t rev_chosen;
    uint64_t forbidden;
    int sz;
};

static constexpr int MAXN = 62;

static inline void dfs(int i, int nmax, uint64_t rev_chosen, uint64_t forbidden, int sz,
                       uint64_t added[MAXN][MAXN + 1]) {
    if (i == nmax) return;
    // Skip i
    dfs(i + 1, nmax, rev_chosen, forbidden, sz, added);
    // Include i if not forbidden
    if (!((forbidden >> i) & 1ULL)) {
        int nsz = sz + 1;
        added[i][nsz]++;
        uint64_t new_forb;
        if (2 * i <= 63) {
            new_forb = forbidden | (rev_chosen >> (63 - 2 * i));
        } else {
            new_forb = forbidden | (rev_chosen << (2 * i - 63));
        }
        uint64_t new_rev = rev_chosen | (1ULL << (63 - i));
        dfs(i + 1, nmax, new_rev, new_forb, nsz, added);
    }
}

static void collect_prefix(int i, int split, uint64_t rev_chosen, uint64_t forbidden, int sz,
                           uint64_t added[MAXN][MAXN + 1], std::vector<State>& out) {
    if (i == split) {
        out.push_back({rev_chosen, forbidden, sz});
        return;
    }
    collect_prefix(i + 1, split, rev_chosen, forbidden, sz, added, out);
    if (!((forbidden >> i) & 1ULL)) {
        int nsz = sz + 1;
        added[i][nsz]++;
        uint64_t new_forb;
        if (2 * i <= 63) {
            new_forb = forbidden | (rev_chosen >> (63 - 2 * i));
        } else {
            new_forb = forbidden | (rev_chosen << (2 * i - 63));
        }
        uint64_t new_rev = rev_chosen | (1ULL << (63 - i));
        collect_prefix(i + 1, split, new_rev, new_forb, nsz, added, out);
    }
}

int main(int argc, char** argv) {
    int nmax = 28;
    if (argc >= 2) {
        nmax = std::atoi(argv[1]);
    }
    if (nmax < 1 || nmax > MAXN) {
        std::cerr << "nmax must be in [1, " << MAXN << "]\n";
        return 1;
    }

    auto t0 = std::chrono::steady_clock::now();

    uint64_t total_added[MAXN][MAXN + 1];
    std::memset(total_added, 0, sizeof(total_added));

    int split = (nmax > 14) ? 14 : nmax;
    std::vector<State> frontier;
    collect_prefix(0, split, 0ULL, 0ULL, 0, total_added, frontier);

    if (split < nmax) {
        int nfront = static_cast<int>(frontier.size());
        #pragma omp parallel
        {
            uint64_t local_added[MAXN][MAXN + 1];
            std::memset(local_added, 0, sizeof(local_added));
            #pragma omp for schedule(dynamic, 4)
            for (int idx = 0; idx < nfront; ++idx) {
                dfs(split, nmax, frontier[idx].rev_chosen, frontier[idx].forbidden,
                    frontier[idx].sz, local_added);
            }
            #pragma omp critical
            {
                for (int i = split; i < nmax; ++i) {
                    for (int s = 0; s <= nmax; ++s) {
                        total_added[i][s] += local_added[i][s];
                    }
                }
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    uint64_t cum[MAXN + 1];
    std::memset(cum, 0, sizeof(cum));
    cum[0] = 1; // empty set

    std::cout << "n,r3,I3,M3,log2_I3_over_r3,I3_over_2r3\n";
    for (int n = 1; n <= nmax; ++n) {
        int idx = n - 1;
        for (int s = 1; s <= n; ++s) {
            cum[s] += total_added[idx][s];
        }
        uint64_t I3 = 0;
        int r3 = 0;
        uint64_t M3 = 0;
        for (int s = 0; s <= n; ++s) {
            I3 += cum[s];
            if (cum[s] > 0) {
                r3 = s;
                M3 = cum[s];
            }
        }
        double log2_ratio = std::log2(static_cast<double>(I3)) / static_cast<double>(r3);
        double excess = static_cast<double>(I3) / static_cast<double>(1ULL << r3);
        std::cout << n << "," << r3 << "," << I3 << "," << M3 << ","
                  << std::fixed << std::setprecision(10) << log2_ratio << ","
                  << std::fixed << std::setprecision(10) << excess << "\n";
    }
    std::cerr << "Elapsed: " << std::fixed << std::setprecision(4) << elapsed << " s\n";
    return 0;
}
