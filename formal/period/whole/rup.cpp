// Independent checker for the positive-hint text LRAT produced by
// the pinned solver. Each new clause is justified by unit propagation
// against active, earlier clauses, starting from its negation.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;

static void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

class Line {
    const char* p;
    const char* end;
    void spaces() {
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
    }
public:
    explicit Line(const std::string& s) : p(s.data()), end(p+s.size()) {}
    int number() {
        spaces();
        int n = 0;
        auto q = std::from_chars(p, end, n);
        require(q.ec == std::errc() && n >= -2147483647, "bad integer");
        p = q.ptr;
        require(p == end || *p == ' ' || *p == '\r' || *p == '\t', "bad separator");
        return n;
    }
    bool deletion() {
        spaces();
        if (p == end || *p != 'd') return false;
        ++p;
        require(p != end && *p == ' ', "bad deletion");
        return true;
    }
    void finish() {
        spaces();
        require(p == end, "extra tokens");
    }
};

struct Check {
    std::vector<Clause> db{Clause{}};
    std::vector<signed char> val;
    std::vector<int> touched;
    int n = 0, base = 0;
    std::uint64_t additions = 0, deletions = 0, hints = 0;
    bool empty = false, status = false;

    Clause read(Line& s) const {
        Clause out;
        while (int x = s.number()) {
            require(std::abs(x) <= n, "literal out of bounds");
            out.push_back(x);
        }
        return out;
    }

    void load(const char* file) {
        std::ifstream input(file);
        std::string text;
        require(bool(std::getline(input, text)) && text.compare(0, 6, "p cnf ") == 0, "bad CNF header");
        text.erase(0, 6);
        Line header(text);
        n = header.number();
        base = header.number();
        header.finish();
        require(n > 0 && base > 0 && n < 1000000 && base < 5000000, "bad dimensions");
        val.assign(n+1, 0);
        db.reserve(base+100000);
        for (int i = 1; i <= base; ++i) {
            require(bool(std::getline(input, text)), "short input");
            Line s(text);
            db.push_back(read(s));
            require(!db.back().empty(), "unexpected empty input clause");
            s.finish();
        }
        require(!std::getline(input, text) && input.eof(), "extra CNF data");
    }

    void assign(int lit) {
        int id = std::abs(lit);
        signed char sign = lit > 0 ? 1 : -1;
        require(val[id] == 0 || val[id] == sign, "contradictory assumptions");
        val[id] = sign;
        touched.push_back(id);
    }

    Clause& active(int id) {
        require(id > 0 && std::size_t(id) < db.size() && !db[id].empty(), "inactive clause");
        return db[id];
    }

    void step(const std::string& text) {
        require(!status, "data after status");
        if (text == "s UNSATISFIABLE") {
            require(empty, "missing empty clause");
            status = true;
            return;
        }
        require(!empty, "proof data after contradiction");
        Line s(text);
        int id = s.number();
        if (s.deletion()) {
            require(id > 0 && std::size_t(id) == db.size()-1, "bad deletion position");
            while (int d = s.number()) {
                Clause().swap(active(d));
                ++deletions;
            }
            s.finish();
            return;
        }
        require(id > 0 && std::size_t(id) == db.size(), "nonconsecutive identifier");
        Clause conclusion = read(s);
        for (int lit : conclusion) assign(-lit);
        bool conflict = false;
        while (int h = s.number()) {
            require(!conflict, "hint after conflict");
            const Clause& reason = active(h);
            ++hints;
            int unit = 0;
            bool satisfied = false;
            for (int lit : reason) {
                int v = val[std::abs(lit)];
                if (!v) {
                    require(!unit || unit == lit, "nonunit reason");
                    unit = lit;
                } else if ((v > 0) == (lit > 0)) {
                    satisfied = true;
                    break;
                }
            }
            if (satisfied) continue;
            if (unit) assign(unit);
            else conflict = true;
        }
        s.finish();
        require(conflict, "no propagation conflict");
        for (int id : touched) val[id] = 0;
        touched.clear();
        empty = conclusion.empty();
        db.push_back(std::move(conclusion));
        ++additions;
    }

    void run() {
        std::string line;
        while (std::getline(std::cin, line)) step(line);
        require(std::cin.eof() && empty && status, "incomplete refutation");
        std::cout << "{\"variables\":" << n << ",\"clauses\":" << base
                  << ",\"additions\":" << additions << ",\"deletions\":" << deletions
                  << ",\"hints\":" << hints << "}\n";
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Check check;
    try {
        require(argc == 2, "expected the CNF file");
        check.load(argv[1]);
        check.run();
        return 0;
    } catch (const std::exception& err) {
        std::cerr << "Rejected near addition " << check.additions + 1 << " (" << err.what() << ")\n";
        return 1;
    }
}
