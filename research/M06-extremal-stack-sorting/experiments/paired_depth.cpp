// Independent classical (123,132) stack census, including the proposed append map.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::array<int, 10>;

int rank_word(const Word& w, int n) {
    int unused = (1<<n)-1, rank=0;
    for (int i=0; i<n; ++i) {
        int bit=1<<w[i];
        rank = rank*(n-i) + __builtin_popcount(unused & (bit-1));
        unused ^= bit;
    }
    return rank;
}

Word pass(const Word& w, int n) {
    Word stack{}, out{};
    int height=0, used=0, mask=0;
    for (int i=0; i<n; ++i) {
        int x=w[i];
        while (__builtin_popcount(mask >> (x+1))>=2) {
            int y=stack[--height];
            out[used++]=y;
            mask ^= 1<<y;
        }
        stack[height++]=x;
        mask |= 1<<x;
    }
    while (height) out[used++]=stack[--height];
    return out;
}

int main() {
    std::vector<int8_t> previous;
    int state_count=1;
    std::cout<<"n,inputs,maximum_depth,maximizers,append_equivalence_failures\n";
    for (int n=1; n<=10; ++n) {
        state_count *= n;
        Word w{};
        for(int i=0; i<n; ++i) w[i]=i;
        std::vector<int> next(state_count);
        int index=0;
        do {next[index++] = rank_word(pass(w,n),n);}
        while(std::next_permutation(w.begin(),w.begin()+n));
        std::vector<int8_t> depth(state_count, -1);
        std::vector<int> path;
        for(int i=0; i<state_count; ++i) {
            if(depth[i]>=0) continue;
            path.clear();
            int v=i;
            while(depth[v]==-1) { path.push_back(v); depth[v]=-2; v=next[v]; }
            if(depth[v]==-2) {
                int member=v;
                do {depth[member]=0; member=next[member];} while(member!=v);
            }
            for(auto it=path.rbegin(); it!=path.rend(); ++it)
                if(depth[*it]<0) depth[*it]=depth[next[*it]]+1;
        }
        int maximum=*std::max_element(depth.begin(),depth.end());
        int count=std::count(depth.begin(),depth.end(),maximum), failures=0;
        if(n%2==0) {
            int prev_max=*std::max_element(previous.begin(),previous.end());
            index=0;
            do {
                Word prefix=w;
                for(int j=0;j<n-1;++j) prefix[j]-=(prefix[j]>w[n-1]);
                bool expected = w[n-1]+1>=n/2 &&
                                previous[rank_word(prefix,n-1)]==prev_max;
                failures+= expected != (depth[index++]==maximum);
            } while(std::next_permutation(w.begin(),w.begin()+n));
        }
        std::cout<<n<<","<<state_count<<","<<maximum<<","<<count<<",";
        if(n%2==0) std::cout<<failures;
        std::cout<<"\n";
        previous.swap(depth);
    }
}
