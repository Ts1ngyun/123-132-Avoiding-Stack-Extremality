#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
using Word = std::array<int,16>;

// On an ordinary legal stack only a triple beginning at the proposed top can be new.
Word ordinaryPass(const Word &w, int n) {
    Word out{}, stack{};
    int used=0, written=0;
    for (int i=0;i<n;++i) {
        while (used>=2) {
            int larger=0;
            for (int j=0;j<used;++j) larger+=(stack[j]>w[i]);
            if (larger<2) break;
            out[written++]=stack[--used];
        }
        stack[used++]=w[i];
    }
    while (used) out[written++]=stack[--used];
    return out;
}

int main() {
    std::cout<<"n\thighs\ttarget_lifts\trotation_errors\n";
    for (int n=1;n<=16;++n) {
        const int k=(n-1)/2, h=n-k;
        Word ranks{}, base{};
        for (int j=1;j<=k;++j) base[n-2*j]=j;
        std::iota(ranks.begin(),ranks.begin()+h,k+1);
        int total=0, errors=0;
        do {
            Word w=base, expected=base;
            int used=0;
            for (int i=0;i<n;++i) {
                if (base[i]) continue;
                w[i]=ranks[used];
                expected[i]=ranks[(used+1)%h];
                ++used;
            }
            ++total;
            errors+=(ordinaryPass(w,n)!=expected);
        } while (std::next_permutation(ranks.begin(),ranks.begin()+h));
        std::cout << n << '\t' << h << '\t' << total << '\t' << errors << '\n';
        if (errors) throw std::runtime_error("target rotation mismatch");
    }
}
