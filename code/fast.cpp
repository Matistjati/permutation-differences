// C++17 with GMP. Same input and output as modulargame.cpp.
// --chairs prints the cyclic arrangement, --stats prints counters on stderr.
// --quick accepts existing holes when their energy bounds already suffice.
#include "fast.hpp"
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool chairs = false, quick = false, stats = false;
    for (int j = 1; j < argc; ++j) {
        std::string flag(argv[j]);
        if (flag == "--chairs") chairs = true;
        else if (flag == "--quick") quick = true;
        else if (flag == "--stats") stats = true;
        else return 1;
    }
    int tests;
    if (!(std::cin >> tests) || tests < 0) return 1;
    while (tests--) {
        int n;
        if (!(std::cin >> n) || n < 1 || n > modular::fast_detail::max_n) return 1;
        std::vector<int> x(n);
        for (int& v : x) {
            std::int64_t z;
            if (!(std::cin >> z)) return 1;
            v = int(z % n);
            if (v < 0) v += n;
        }
        modular::fast_detail::Stats count;
        auto a = modular::solve_fast(x, quick, &count);
        if (stats) {
            std::cerr << "n=" << n << " dense=" << count.dense
                      << " endgame=" << count.endgame << " blend=" << count.blend
                      << " repairs=" << count.repairs << " rounds=" << count.rounds
                      << " chunks=" << count.chunks << " flips=" << count.flips
                      << " sparse=" << count.sparse << " path_steps=" << count.path_steps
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
