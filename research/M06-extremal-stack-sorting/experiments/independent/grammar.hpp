#pragma once
#include <algorithm>
#include <array>
#include <cassert>

// Finite census alphabet: distinct lows 1,...,k followed in rank by H=8.
// The caller generates valid input multisets, with n at most 16 and k at most 7.
namespace census_grammar {
constexpr unsigned char high = 8;

// Append the F-image of [first,last) by minimum-tree postorder.
// Every minimum below H is unique. The all-H case includes repeated minima.
inline unsigned char* postorder(const unsigned char* first, const unsigned char* last,
                                unsigned char* out) {
    if (first == last) return out;
    const auto* root = std::min_element(first, last);
    if (*root == high) return std::copy(first, last, out);
    out = postorder(first, root, out);
    out = postorder(root + 1, last, out);
    *out++ = *root;
    return out;
}

// Retain the original ranks: least is the symbol that would be 1 after rebasing.
inline bool recognize(const unsigned char* word, int n, int count, unsigned char least) {
    if (count == 0) return true;
    if (count == 1) return word[0] == least;
    if (word[0] != high) return false;
    const auto* pivot = std::find(word + 1, word + n, least);
    assert(pivot != word + n);
    std::array<unsigned char, 16> child;
    auto* middle = postorder(word + 1, pivot, child.data());
    postorder(pivot + 1, word + n, middle);
    return recognize(child.data(), n - 2, count - 1, least + 1);
}
}

inline bool grammar(const unsigned char* word, int n, int k) {
    assert(n >= 1 && n <= 16 && k >= 0 && k < census_grammar::high);
    return census_grammar::recognize(word, n, k, 1);
}
