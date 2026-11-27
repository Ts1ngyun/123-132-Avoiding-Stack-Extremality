#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Word = std::array<int, 10>;
using Code = uint64_t;
using std::vector;

Word identity(int n) {
    Word w{};
    std::iota(w.begin(), w.begin() + n, 1);
    return w;
}

// Stored bottom to top. Check ALL triples in the proposed stack in reading
// order, using the two strict, classical inequalities on three distinct ranks.
bool contains_forbidden(const Word& stack, int size) {
    for (int i = size - 1; i >= 2; --i) {
        for (int j = i - 1; j >= 1; --j) {
            for (int l = j - 1; l >= 0; --l) {
                int x = stack[i], y = stack[j], z = stack[l];
                if ((x < y && y < z) || (x < z && z < y)) return true;
            }
        }
    }
    return false;
}

Word ordinary_pass(const Word& w, int n) {
    Word stack{}, out{};
    int size = 0, used = 0;
    for (int i = 0; i < n; ++i) {
        stack[size] = w[i];
        while (contains_forbidden(stack, size + 1)) {
            out[used++] = stack[--size];
            stack[size] = w[i];
        }
        ++size;
    }
    while (size > 0) out[used++] = stack[--size];
    return out;
}

int lex_rank(const Word& w, int n) {
    int rank = 0;
    for (int i = 0; i < n; ++i) {
        int smaller = 0;
        for (int j = i + 1; j < n; ++j) smaller += (w[j] < w[i]);
        rank = rank * (n - i) + smaller;
    }
    return rank;
}

Word project(Word w, int n, int k) {
    for (int i = 0; i < n; ++i) w[i] = std::min(w[i], k + 1);
    return w;
}

Code encode(const Word& w, int n) {
    Code code = 0;
    for (int i = 0; i < n; ++i) code = (code << 4) | static_cast<Code>(w[i]);
    return code;
}

// Repeated high letters count separately.
Word quotient_pass(const Word& w, int n) {
    Word stack{}, out{};
    int size = 0, used = 0;
    for (int i = 0; i < n; ++i) {
        while (std::count_if(stack.begin(), stack.begin() + size,
                             [&](int v){ return v > w[i]; }) >= 2) {
            out[used++] = stack[--size];
        }
        stack[size++] = w[i];
    }
    while (size > 0) out[used++] = stack[--size];
    return out;
}

bool at_target(const Word& w, int n, int k) {
    for (int j = 1; j <= k; ++j) if (w[n - 2*j] != j) return false;
    return true;
}

int first_target(Word w, int n, int k) {
    std::set<Code> visited;
    while (!at_target(w, n, k)) {
        if (!visited.insert(encode(w, n)).second) return -1;
        w = quotient_pass(w, n);
    }
    return static_cast<int>(visited.size());
}

bool structure(const Word& w, int n) {
    auto cyclic = [&](int one_based) { return w[((one_based - 1) % n + n) % n]; };
    int cut = (n + 1)/2;
    int one = n - (n % 2 ? 2 : 3);
    if (w[0] < cut || cyclic(one) != 1) return false;
    for (int i = one + 1; i <= n; ++i) if (cyclic(i) < cut) return false;
    return true;
}

struct Quotient {
    Code successor;
    int first;
    int lifts = 0;
};

int main() {
    int f[11] = {1};
    for (int n = 1; n <= 10; ++n) f[n] = n * f[n-1];
    vector<uint8_t> last_extreme;
    bool ok = true;
    std::cout << "n\tpermutations\tdmax\tmaximizers\tperiodic_points\tcycles\tcycle_period_min\tcycle_period_max\tquotients\tlifts_each\tprojection_errors\tfirst_target_errors\ttarget_periodic_errors\tlift_errors\tappend_errors_even\tstructure_failures_among_max\tdepth_histogram_0_up\n";
    for (int n = 1; n <= 10; ++n) {
        int k = (n-1)/2, total = f[n];
        Word w = identity(n);
        vector<int> next(total), indegree(total);
        std::unordered_map<Code, Quotient> classes;
        int count = 0, projection_errors = 0;
        do {
            if (lex_rank(w,n) != count) throw std::logic_error("permutation indexing");
            Word out = ordinary_pass(w,n), q = project(w,n,k);
            int dest = lex_rank(out,n);
            next[count++] = dest;
            ++indegree.at(dest);
            Code code = encode(q,n);
            auto it = classes.find(code);
            if (it == classes.end()) {
                it = classes.emplace(code, Quotient{encode(quotient_pass(q,n),n), first_target(q,n,k)}).first;
            }
            ++it->second.lifts;
            projection_errors += (encode(project(out,n,k),n) != it->second.successor);
        } while (std::next_permutation(w.begin(), w.begin()+n));
        if (count != total) throw std::logic_error("coverage");

        // Strip all zero-indegree vertices, leaving exactly the cycles.
        vector<int> queue;
        for (int i = 0; i < total; ++i) if (indegree[i] == 0) queue.push_back(i);
        for (size_t cur = 0; cur < queue.size(); ++cur) {
            int j = next[queue[cur]];
            if (--indegree[j] == 0) queue.push_back(j);
        }
        vector<int> depth(total,-1);
        int cycles = 0, periodic = 0, shortest = total, longest = 0;
        for (int i = 0; i < total; ++i) {
            if (!indegree[i] || depth[i] == 0) continue;
            ++cycles;
            int len = 0, j = i;
            do {
                depth[j] = 0;
                j = next[j];
                ++len;
            } while (j != i);
            periodic += len;
            shortest = std::min(shortest,len);
            longest = std::max(longest,len);
        }
        for (auto it = queue.rbegin(); it != queue.rend(); ++it) depth[*it] = depth[next[*it]] + 1;
        if (*std::min_element(depth.begin(),depth.end()) < 0) throw std::logic_error("graph coverage");
        int max_depth = *std::max_element(depth.begin(),depth.end());
        vector<int> hist(max_depth+1);
        vector<uint8_t> ext(total);
        int target_time_errors = 0, periodic_errors = 0, append_errors = 0, shape_fail = 0;
        for (int i = 0; i < total; ++i) {
            Word q = project(w,n,k);
            int d = depth[i];
            ++hist[d];
            ext[i] = d == max_depth;
            target_time_errors += (d != classes.at(encode(q,n)).first);
            periodic_errors += ((d == 0) != at_target(q,n,k));
            if (ext[i] && !structure(w,n)) ++shape_fail;
            if (!(n % 2)) {
                // Relative order of the first n-1 letters suffices for their Lehmer rank.
                bool by_deletion = (w[n-1] >= n/2) && last_extreme.at(lex_rank(w,n-1));
                append_errors += (by_deletion != static_cast<bool>(ext[i]));
            }
            std::next_permutation(w.begin(),w.begin()+n);
        }
        last_extreme.swap(ext);
        int lift_errors = 0;
        for (auto& item : classes) lift_errors += (item.second.lifts != f[n-k]);
        ok &= classes.size() == size_t(total/f[n-k]) && shortest == n-k && longest == n-k;
        ok &= max_depth == 2*k && !lift_errors && !projection_errors && !target_time_errors && !periodic_errors && !append_errors;
        ok &= ((shape_fail > 0) == (2 <= n && n <= 4));
        std::cout << n << '\t' << total << '\t' << max_depth << '\t' << hist.back() << '\t' << periodic << '\t' << cycles
                  << '\t' << shortest << '\t' << longest << '\t' << classes.size() << '\t' << f[n-k]
                  << '\t' << projection_errors << '\t' << target_time_errors << '\t' << periodic_errors << '\t' << lift_errors
                  << '\t' << (n % 2 ? "-" : std::to_string(append_errors)) << '\t' << shape_fail << '\t';
        for (int d = 0; d <= max_depth; ++d) std::cout << (d ? "," : "") << hist[d];
        std::cout << std::endl;
    }
    return ok ? EXIT_SUCCESS : EXIT_FAILURE;
}
