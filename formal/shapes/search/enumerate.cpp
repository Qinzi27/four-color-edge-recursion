// Geometric front end for check_e2.py. Cells have zero-based (row,column)
// coordinates, and column zero is the least significant bit of each row.
// A charged H by W corner has an uncharged row H and column W as input.
// All sizes, cut rules and budgets are selected by the Python driver.

#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <string>

namespace {

constexpr int impossible = 100;

template<int H, int W>
class Search {
    using Box = std::array<int, H>;
    std::array<int, H+1> rows{};
    std::array<std::set<int>, H+1> allowed;
    std::map<Box, int> results;
    int budget;
    bool cuts;

    // The true top and left boundaries have no tree points outside them.
    int bit(int y, int x) const {
        return y < 0 || x < 0 ? 0 : (rows[y] >> x) & 1;
    }

    // At this point all nine cells of the local stencil have been assigned.
    int charge(int y, int x) const {
        const int l = bit(y,x-1), r = bit(y,x+1);
        const int u = bit(y-1,x), d = bit(y+1,x);
        const int h = l+r, v = u+d;
        const int bends = l*u*bit(y-1,x-1) + r*u*bit(y-1,x+1)
                         + l*d*bit(y+1,x-1) + r*d*bit(y+1,x+1);
        if (bit(y,x)) {
            // A bend here would close a four-cycle in the tree.
            if (bends || (!h && !v)) return impossible;
            return int(!x || !y) + 2-h-v+h*v;
        }
        if (!h && !v) return 2;
        if (bends > h+v-1) return impossible;
        return h+v-1-bends;
    }

    // The right neighbour is known, the lower neighbour is still unknown.
    // For h=1 the surplus is 1 for every v. For h=0 and no upper neighbour,
    // non-isolation requires v=1. A pending fee is never carried into the
    // next row, where the full charge will be computed instead.
    int pending(int y, int x) const {
        if (y == H || !bit(y,x)) return 0;
        const int h = bit(y,x-1) + bit(y,x+1);
        return int(!x || !y) + int(h == 1 || (!h && !bit(y-1,x)));
    }

    // Five non-tree points on a true side over five tree points exclude
    // the middle tree point on the third line. Test only completed strips.
    bool fork(int y) const {
        if (y == 2) {
            for (int j = 2; j+2 <= W; ++j) {
                const int mask = 31 << (j-2);
                if (!(rows[0]&mask) && (rows[1]&mask) == mask && bit(2,j))
                    return true;
            }
        }
        if (y < 4 || !bit(y-2,2)) return false;
        for (int r = y-4; r <= y; ++r)
            if (bit(r,0) || !bit(r,1)) return false;
        return true;
    }

    // The costly end must cross all eight cuts from column 2 through
    // column 10, including the middle seam. The input row is uncharged.
    bool covers() const {
        int seen = 0;
        for (int y = 0; y < H; ++y) seen |= rows[y] & (rows[y] >> 1);
        return (seen & 510) == 510;
    }

    // Every branch sets the next bit to each permitted value. Both passes
    // charge all H*W sites exactly once, with different column orders.
    template<bool reverse>
    void visit(int y, int step, int paid, int lower, int seam) {
        if (paid + lower > budget) return;
        if (step == W+1) {
            if (fork(y)) return;
            if (y == H) {
                if (cuts && !covers()) return;
                Box box;
                std::copy_n(rows.begin(), H, box.begin());
                // Keep one witnessing input row for a separate Python check.
                results.emplace(box, rows[H]);
                return;
            }
            seam = 4*seam + (rows[y] >> (W-1));
            if (!allowed[H].empty() && !allowed[y+1].count(seam)) return;
            visit<reverse>(y+1, 0, paid, 0, seam);
            return;
        }
        const int x = reverse ? W-step : step;
        for (int t = 0; t < 2; ++t) {
            if (x == 0 && y == 0 && t) continue; // repeated frame colour
            if (cuts && y == H-1 && x%3 == 1 && !t) continue;
            if (cuts && y == H && t != int(x%3 == 1)) continue;
            rows[y] |= t << x;
            if constexpr (reverse) {
                // No pending-fee pruning. The final two centres in each
                // row both become known when the leftmost bit is set.
                int total = paid;
                if (y && x+1 < W) total += charge(y-1,x+1);
                if (y && x == 0) total += charge(y-1,0);
                visit<true>(y, step+1, total, 0, seam);
            } else {
                // The lower right bit completes (y-1,x-1).
                const int cost = x && y ? charge(y-1,x-1) : 0;
                const int bound = x ? pending(y,x-1) : 0;
                visit<false>(y, step+1, paid+cost, lower+bound, seam);
            }
            rows[y] ^= t << x;
        }
    }

public:
    Search(int cap, bool expensive) : budget(cap), cuts(expensive) {}

    int run() {
        // With no input every seam is allowed. Otherwise each supplied
        // base-four word describes the two shared columns on all H rows.
        int word;
        while (std::cin >> word) {
            if (word < 0 || word >= (1 << (2*H))) return 2;
            for (int i = H; i > 0; --i) {
                allowed[i].insert(word);
                word /= 4;
            }
        }
        if (!std::cin.eof()) return 2;
        visit<false>(0, 0, 0, 0, 0);
        std::map<Box, int> forward;
        forward.swap(results);
        visit<true>(0, 0, 0, 0, 0);
        // The projection may choose different input-row witnesses.
        if (forward.size() != results.size()) return 4;
        for (const auto& [box, witness] : forward) {
            if (!results.count(box)) return 4;
            for (int row : box) std::cout << row << ' ';
            std::cout << witness << '\n';
        }
        return std::cout ? 0 : 3;
    }
};

} // namespace

int main(int argc, char** argv) {
    if (argc != 3 || std::string(argv[2]).size() != 1) return 2;
    const int cap = argv[2][0] - '0';
    if (cap < 0 || cap > 9) return 2;
    const std::string mode = argv[1];
    if (mode == "A" || mode == "B") return Search<11,9>(cap, mode == "B").run();
    // Reduced windows exercise the same DFS against exhaustive enumeration.
    if (mode == "square") return Search<3,3>(cap, false).run();
    if (mode == "wide") return Search<2,4>(cap, false).run();
    if (mode == "tall") return Search<4,2>(cap, false).run();
    return 2;
}
