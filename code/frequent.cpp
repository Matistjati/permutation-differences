// C++17. Same input and output as modulargame.cpp.
// --stats reports the width, sampled steps and types of update.
#define MODULARGAME_NO_MAIN
#include "modulargame.cpp"
#include "frequent.hpp"

namespace modular {
template<bool audit = false, class Generator>
std::vector<int> solve_frequent(const std::vector<int>& x, Generator& rng,
                                frequent_detail::Stats& stats) {
    stats = {};
    assert(!x.empty() && x.size() <= frequent_detail::max_n);
    if (std::accumulate(x.begin(), x.end(), i64(0)) % x.size()) return {};
    Matching matching(x);
    frequent_detail::Constructor<Generator,audit> constructor(x, rng, stats);
    constructor.finish(matching);
    return matching.first_permutation();
}
}

#ifndef MODULAR_FREQUENT_NO_MAIN
int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool chairs = false, stats = false;
    for (int j = 1; j < argc; ++j) {
        std::string flag(argv[j]);
        if (flag == "--chairs") chairs = true;
        else if (flag == "--stats") stats = true;
        else return 1;
    }
    std::mt19937_64 rng(std::random_device{}());
    int tests;
    if (!(std::cin >> tests) || tests < 0) return 1;
    while (tests--) {
        int n;
        if (!(std::cin >> n) || n < 1 || n > modular::frequent_detail::max_n) return 1;
        std::vector<int> x(n);
        for (int& v : x) {
            std::int64_t z;
            if (!(std::cin >> z)) return 1;
            v = int(z % n);
            if (v < 0) v += n;
        }

        modular::frequent_detail::Stats st;
        auto a = modular::solve_frequent(x, rng, st);
        if (stats) {
            std::cerr << "n=" << n << " J=" << st.width
                      << " phases=" << st.phases << " trials=" << st.trials
                      << " inspected=" << st.work << " cycles=" << st.cycles
                      << " splits=" << st.split << " open=" << st.opened
                      << " cuts=" << st.cuts << " direct=" << st.direct
                      << " updated=" << st.updated << " final=" << st.holes
                      << '\n';
        }
        if (a.empty()) {
            std::cout << "NO\n";
            continue;
        }
        std::vector<int> b(n);
        for (int i = 0; i < n; ++i) {
            int d = x[i] - a[i];
            if (d < 0) d += n;
            if (chairs) b[d ? n-d : 0] = x[i] ? x[i] : n;
            else b[i] = d;
        }
        auto print = [&](const std::vector<int>& row) {
            for (int i = 0; i < n; ++i)
                std::cout << row[i] << (i+1 == n ? '\n' : ' ');
        };
        std::cout << "YES\n";
        if (!chairs) print(a);
        print(b);
    }
}
#endif
