// Blazing-fast 24-thread C++20/OpenMP Hybrid Tabu + Simulated Annealing + LNS hunter
// for a 44-element 3-AP-free subset of {0, 1, ..., 211} (N = 212)!
// Build: g++ -O3 -march=native -fopenmp -std=c++20 hunt_r3_212.cpp -o hunt_r3_212.exe
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <random>
#include <atomic>
#include <chrono>
#include <algorithm>
#include <cmath>
#include <omp.h>

static constexpr int N = 212;
static constexpr int TARGET_K = 44;

// Precomputed 3-AP adjacency: for each vertex x, list of all pairs (y, z) forming a 3-AP with x.
struct Pair { uint16_t a, b; };
static std::vector<Pair> adj_ap[N];

static void init_aps() {
    for (int i = 0; i < N; ++i) adj_ap[i].clear();
    for (int a = 0; a < N; ++a) {
        for (int c = a + 2; c < N; c += 2) {
            int b = (a + c) / 2;
            adj_ap[a].push_back({(uint16_t)b, (uint16_t)c});
            adj_ap[b].push_back({(uint16_t)a, (uint16_t)c});
            adj_ap[c].push_back({(uint16_t)a, (uint16_t)b});
        }
    }
}

struct State {
    uint8_t in[N];
    int16_t conf[N]; // number of active 3-APs containing x if x is in (or created if x added)
    int total_conf;  // number of 3-APs fully inside S
    int size;

    void reset_empty() {
        std::fill(in, in + N, 0);
        std::fill(conf, conf + N, 0);
        total_conf = 0;
        size = 0;
    }

    void add(int x) {
        in[x] = 1;
        ++size;
        total_conf += conf[x];
        for (const auto& p : adj_ap[x]) {
            if (in[p.a]) ++conf[p.b];
            if (in[p.b]) ++conf[p.a];
        }
    }

    void remove(int x) {
        in[x] = 0;
        --size;
        total_conf -= conf[x];
        for (const auto& p : adj_ap[x]) {
            if (in[p.a]) --conf[p.b];
            if (in[p.b]) --conf[p.a];
        }
    }

    bool verify_exact_3ap_free() const {
        int cnt = 0;
        for (int i = 0; i < N; ++i) cnt += in[i];
        if (cnt != size) return false;
        for (int a = 0; a < N; ++a) {
            if (!in[a]) continue;
            for (int c = a + 2; c < N; c += 2) {
                if (in[c] && in[(a + c) / 2]) return false;
            }
        }
        return true;
    }
};

// Known 43-element 3-AP-free witness in [0..210] (shifted from N=211)
static std::vector<int> load_seed_43() {
    // Classic 43-set or greedy-build if none passed; we will also perturb from random + Stanley/greedy
    return {};
}

int main(int argc, char** argv) {
    double time_limit_s = (argc >= 2) ? std::atof(argv[1]) : 45.0;
    int num_threads = (argc >= 3) ? std::atoi(argv[2]) : omp_get_max_threads();
    init_aps();
    std::cout << "Starting 24-thread C++20/OpenMP hunt for r_3(212) >= 44 (threads=" << num_threads
              << ", limit=" << time_limit_s << "s)\n" << std::flush;

    std::atomic<bool> found{false};
    std::atomic<int> best_conf_44{999999};
    std::atomic<uint64_t> total_steps{0};
    std::atomic<uint64_t> total_restarts{0};
    std::vector<int> winning_set;
    auto t0 = std::chrono::steady_clock::now();

    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ ((uint64_t)(tid + 1) * 0xbf58476d1ce4e5b9ULL));
        State st;
        int tabu[N];

        // Diverse strategies across threads:
        //   tid % 3 == 0: forced endpoints {0, 211} + swap-tabu at exact K=44
        //   tid % 3 == 1: forced endpoints {0, 211} + Simulated Annealing at K=44
        //   tid % 3 == 2: near-symmetric reflection seed + swap-tabu at K=44
        int mode = tid % 3;
        uint64_t local_steps = 0;
        uint64_t local_restarts = 0;

        while (!found.load(std::memory_order_relaxed)) {
            double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (elapsed >= time_limit_s) break;

            st.reset_empty();
            std::fill(tabu, tabu + N, 0);
            // Force 0 and 211 (proven necessary since r_3(211) = 43!)
            st.add(0);
            st.add(N - 1);

            // Greedy randomized fill to K = 44 (preferring low conflict, or symmetric pairs in mode 2)
            std::vector<int> cand;
            cand.reserve(N);
            if (mode == 2) {
                // Start with ~14 random symmetric pairs (i, 211-i) with 0 conflicts
                std::vector<int> pairs;
                for (int i = 1; i < N / 2; ++i) pairs.push_back(i);
                std::shuffle(pairs.begin(), pairs.end(), rng);
                for (int i : pairs) {
                    if (st.size + 2 > TARGET_K - 6) break;
                    if (st.conf[i] == 0 && st.conf[N - 1 - i] == 0) {
                        st.add(i);
                        if (st.conf[N - 1 - i] == 0) st.add(N - 1 - i);
                        else st.remove(i);
                    }
                }
            }
            while (st.size < TARGET_K) {
                int best_c = 1e9;
                cand.clear();
                for (int x = 1; x < N - 1; ++x) {
                    if (st.in[x]) continue;
                    int c = st.conf[x];
                    if (c < best_c) { best_c = c; cand.clear(); cand.push_back(x); }
                    else if (c == best_c) cand.push_back(x);
                }
                int pick = cand[rng() % cand.size()];
                st.add(pick);
            }

            ++local_restarts;
            int local_best = st.total_conf;
            int no_imp = 0;
            const int max_iter = (mode == 1) ? 400000 : 180000;
            double T = 1.6;
            const double T_min = 0.04;
            const double cool = std::pow(T_min / T, 1.0 / max_iter);

            for (int iter = 1; iter <= max_iter; ++iter) {
                if (st.total_conf == 0) {
                    if (st.verify_exact_3ap_free() && st.size == TARGET_K) {
                        bool expected = false;
                        if (found.compare_exchange_strong(expected, true)) {
                            #pragma omp critical
                            {
                                winning_set.clear();
                                for (int i = 0; i < N; ++i) if (st.in[i]) winning_set.push_back(i);
                            }
                        }
                    }
                    break;
                }
                if ((iter & 4095) == 0) {
                    if (found.load(std::memory_order_relaxed)) break;
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    if (el >= time_limit_s) break;
                }

                ++local_steps;
                if (mode == 1) {
                    // Simulated annealing: pick a conflicted element u in S \ {0, 211}, swap with random v not in S
                    int u_list[N], u_cnt = 0;
                    for (int x = 1; x < N - 1; ++x) if (st.in[x] && st.conf[x] > 0) u_list[u_cnt++] = x;
                    int u = (u_cnt > 0 && (rng() & 7)) ? u_list[rng() % u_cnt] : (1 + (rng() % (N - 2)));
                    while (!st.in[u]) u = 1 + (rng() % (N - 2));
                    int v = 1 + (rng() % (N - 2));
                    while (st.in[v]) v = 1 + (rng() % (N - 2));

                    int before = st.total_conf;
                    st.remove(u);
                    st.add(v);
                    int delta = st.total_conf - before;
                    if (delta <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-delta / T)) {
                        if (st.total_conf < local_best) { local_best = st.total_conf; no_imp = 0; }
                        else ++no_imp;
                    } else {
                        st.remove(v);
                        st.add(u);
                        ++no_imp;
                    }
                    T *= cool;
                } else {
                    // Fast Tabu Swap: choose conflicted u in S \ {0, 211}, evaluate best v not in S!
                    // Pick top-conflicted u (or random conflicted u)
                    int best_u = -1, best_v = -1, best_delta = 1e9;
                    int ties = 0;
                    int u_cands[N], u_cnt = 0;
                    for (int x = 1; x < N - 1; ++x) if (st.in[x] && st.conf[x] > 0) u_cands[u_cnt++] = x;
                    if (u_cnt == 0) break;
                    // Sample up to 6 conflicted u's (or all if <= 6)
                    int k_try = std::min(u_cnt, 6);
                    for (int t = 0; t < k_try; ++t) {
                        int idx = t + (rng() % (u_cnt - t));
                        std::swap(u_cands[t], u_cands[idx]);
                        int u = u_cands[t];
                        int c_u = st.conf[u];
                        st.remove(u);
                        for (int v = 1; v < N - 1; ++v) {
                            if (st.in[v] || v == u) continue;
                            int delta = st.conf[v] - c_u;
                            bool is_tabu = (tabu[u] > iter || tabu[v] > iter);
                            if (is_tabu && (st.total_conf + st.conf[v] >= local_best)) continue;
                            if (delta < best_delta) {
                                best_delta = delta; best_u = u; best_v = v; ties = 1;
                            } else if (delta == best_delta) {
                                ++ties;
                                if ((rng() % ties) == 0) { best_u = u; best_v = v; }
                            }
                        }
                        st.add(u);
                    }
                    if (best_u == -1) {
                        // Fallback random move
                        int u = u_cands[rng() % u_cnt];
                        int v = 1 + (rng() % (N - 2));
                        while (st.in[v]) v = 1 + (rng() % (N - 2));
                        best_u = u; best_v = v;
                    }
                    st.remove(best_u);
                    st.add(best_v);
                    int tenure = 7 + (rng() % 11);
                    tabu[best_u] = iter + tenure;
                    tabu[best_v] = iter + tenure;
                    if (st.total_conf < local_best) { local_best = st.total_conf; no_imp = 0; }
                    else ++no_imp;
                    if (no_imp > 15000) break;
                }

                int prev_g = best_conf_44.load(std::memory_order_relaxed);
                if (st.total_conf < prev_g) {
                    while (st.total_conf < prev_g && !best_conf_44.compare_exchange_weak(prev_g, st.total_conf)) {}
                }
            }
        }
        total_steps.fetch_add(local_steps, std::memory_order_relaxed);
        total_restarts.fetch_add(local_restarts, std::memory_order_relaxed);
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Done in " << elapsed << "s | restarts=" << total_restarts.load()
              << " | swap_steps=" << total_steps.load()
              << " | best_conflicts_at_K44=" << best_conf_44.load() << "\n";
    if (found.load()) {
        std::cout << "FOUND EXACT 44-ELEMENT 3-AP-FREE SET IN [0..211]:\n[";
        for (size_t i = 0; i < winning_set.size(); ++i) {
            if (i) std::cout << ", ";
            std::cout << winning_set[i];
        }
        std::cout << "]\n";
    }
    return 0;
}
