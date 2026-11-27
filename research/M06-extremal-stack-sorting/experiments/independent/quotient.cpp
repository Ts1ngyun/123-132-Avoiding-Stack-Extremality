#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>
#include "grammar.hpp"

using Byte = unsigned char;
using Word = std::array<Byte,16>;
constexpr Byte H = 8;
using ID = uint32_t;

void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}

class Alphabet {
public:
    int n, k;
    std::vector<int> masks, maskNumber;
    std::vector<Word> orders;
    std::vector<int> orderNumber;

    Alphabet(int length, int lows):
        n(length), k(lows), maskNumber(1 << n, -1), orderNumber(1 << (3*k), -1) {
        for (int mask = 0; mask < (1 << n); ++mask) {
            if (__builtin_popcount(static_cast<unsigned>(mask)) == k) {
                maskNumber[mask] = masks.size();
                masks.push_back(mask);
            }
        }
        Word order{};
        std::iota(order.begin(), order.begin()+k, 1);
        do {
            int packed = 0;
            for (int i=0; i<k; ++i) packed = (packed<<3) | order[i];
            require(orderNumber[packed] < 0, "repeated low order");
            orderNumber[packed] = orders.size();
            orders.push_back(order);
        } while (std::next_permutation(order.begin(), order.begin()+k));
    }

    ID size() const { return masks.size()*orders.size(); }

    // Within a given mask, number the k! orders lexicographically.
    template<class Visit>
    void visit(Visit visitWord) const {
        ID id=0;
        Word word{};
        for (int mask : masks) {
            Word positions{};
            int j=0;
            for (int i=0; i<n; ++i) if ((mask>>i)&1) positions[j++]=i;
            word.fill(H);
            for (const auto& order : orders) {
                for (int i=0; i<k; ++i) word[positions[i]]=order[i];
                visitWord(id++,word);
            }
        }
        require(id==size(), "visit cardinality");
    }

    ID encode(const Word& w) const {
        int mask=0, packed=0;
        for (int i=0; i<n; ++i) {
            if (w[i]==H) continue;
            mask |= 1<<i;
            packed = (packed<<3) | w[i];
        }
        int m=maskNumber[mask], p=orderNumber.at(packed);
        require(m>=0 && p>=0, "successor outside alphabet");
        return m*orders.size()+p;
    }

    bool startsWithK(ID id) const {
        return (masks[id/orders.size()] & 1) && orders[id%orders.size()][0]==k;
    }
};

// Save the two largest entries for each stack height, retaining ties.
Word onePass(const Word& in, int n) {
    Word stack{}, out{};
    std::array<Byte,17> largest{}, second{};
    int top=0, written=0;
    for (int i=0; i<n; ++i) {
        const Byte x=in[i];
        while (second[top]>x) out[written++]=stack[--top];
        stack[top]=x;
        second[top+1]=std::max(second[top],std::min(largest[top],x));
        largest[top+1]=std::max(largest[top],x);
        ++top;
    }
    while (top) out[written++]=stack[--top];
    require(written==n,"output length");
    return out;
}

// Follow as-yet unknown paths. Mark a detected cycle zero then assign
// distances backwards, without assuming which states will be periodic.
std::vector<int> distances(const std::vector<ID>& next) {
    std::vector<int> d(next.size(),-1);
    std::vector<ID> path;
    for (ID start=0; start<next.size(); ++start) {
        if (d[start]>=0) continue;
        ID x=start;
        path.clear();
        while (d[x]==-1) {
            d[x]=-2;
            path.push_back(x);
            x=next[x];
        }
        if (d[x]==-2) {
            ID c=x;
            do {
                d[c]=0;
                c=next[c];
            } while (c!=x);
        }
        for (auto it=path.rbegin(); it!=path.rend(); ++it) {
            if (d[*it]<0) d[*it]=d[next[*it]]+1;
        }
    }
    return d;
}

int main() {
    std::vector<Byte> oddMax;
    std::cout << "n\tk\twords\tperiodic\tmax_depth\tmax_words\tlifts_each\tordinary_max\tgrammar_err\tmidpoint_err\ttail_err\thead_err\tappend_err\n";
    std::cerr << "n\tcounts_at_depth_0_through_max\n";
    for (int n=1; n<=16; ++n) {
        int k=(n-1)/2;
        Alphabet a(n,k);
        uint64_t expected=1,lifts=1;
        for (int i=0;i<k;++i) expected*=n-i;
        for (int i=1;i<=n-k;++i) lifts*=i;
        require(a.size()==expected,"wrong universe");
        Word target;
        target.fill(H);
        for (int j=1; j<=k; ++j) target[n-2*j]=j;
        ID targetId=a.encode(target);
        std::vector<ID> next(a.size());
        a.visit([&](ID id,const Word& w){
            require(a.encode(w)==id,"encoding is not invertible");
            next[id]=a.encode(onePass(w,n));
        });
        auto depth=distances(next);
        int maxDepth=*std::max_element(depth.begin(),depth.end());
        std::vector<uint64_t> hist(maxDepth+1);
        uint64_t gramErr=0,midErr=0,tailErr=0,headErr=0,appendErr=0;
        if (n%2==1) oddMax.resize(a.size());
        a.visit([&](ID id,const Word& w) {
            int d=depth[id];
            require((d==0)==(id==targetId),"periodic set differs from target");
            ++hist[d];
            bool extreme=d==maxDepth;
            gramErr+=(grammar(w.data(),n,k)!=extreme);
            if (k>0) {
                ID mid=id;
                for (int i=1; i<k; ++i) mid=next[mid];
                midErr+=(a.startsWithK(mid)!=extreme);
                if (extreme) {
                    int startTail=2*k-2;  // zero-based position of 1
                    bool tail=w[startTail]==1;
                    for (int i=startTail+1; i<n; ++i) tail=tail && w[i]==H;
                    tailErr+=!tail;
                    headErr+=(k>=2 && w[0]!=H);
                }
            }
            if (n%2==1) oddMax[id]=extreme;
            else {
                // Masks missing bit n-1 form the identical initial ID interval.
                bool parentExtreme=w[n-1]==H && oddMax.at(id);
                appendErr+=(parentExtreme!=extreme);
            }
        });
        std::cout << n << '\t' << k << '\t' << a.size() << '\t' << hist[0] << '\t' << maxDepth
                  << '\t' << hist.back() << '\t' << lifts << '\t' << lifts*hist.back()
                  << '\t' << gramErr << '\t' << midErr << '\t' << tailErr << '\t' << headErr
                  << '\t' << appendErr << std::endl;
        std::cerr << n;
        for (auto count : hist) std::cerr << '\t' << count;
        std::cerr << std::endl;
        require(!(gramErr || midErr || tailErr || headErr || appendErr),"census discrepancy");
    }
}
