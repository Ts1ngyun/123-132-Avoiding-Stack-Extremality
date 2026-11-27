// Compare actual (123,132)-stack first-entry times with the recursive language.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using Word=std::array<unsigned char,20>;
int N,K;
std::vector<int8_t> depths;

uint32_t indexOf(const Word& w){
    int pos[12]={};unsigned used=0;uint32_t index=0;
    for(int j=0;j<N;j++)if(w[j]<K)pos[w[j]]=j;
    for(int i=0;i<K;i++){
        unsigned bit=1u<<pos[i];index=index*(N-i)+__builtin_popcount((bit-1)&~used);used|=bit;
    }
    return index;
}
bool fixed(const Word& w){
    for(int i=0;i<K;i++)if(w[N-2*(i+1)]!=i)return false;
    return true;
}
Word transform(const Word& w){
    Word s{},v{};int hs=0,out=0,hi=0;unsigned low=0;
    for(int j=0;j<N;j++){
        unsigned x=w[j];
        if(x<unsigned(K)){
            while(hi+__builtin_popcount(low>>(x+1))>1){
                unsigned y=s[--hs];v[out++]=y;
                if(y==unsigned(K))hi--;else low^=1u<<y;
            }
            low|=1u<<x;
        }else hi++;
        s[hs++]=x;
    }
    while(hs)v[out++]=s[--hs];
    return v;
}
int dist(const Word& w){
    auto &ref=depths[indexOf(w)];if(ref>=0)return ref;
    if(ref==-2)throw std::logic_error("unexpected cycle");
    ref=-2;return ref=fixed(w)?0:1+dist(transform(w));
}
bool grammar(Word w){
    int length=N;
    for(int small=0;small<K-1;small++){
        if(w[0]!=K)return false;
        int pivot=1;while(w[pivot]!=small)pivot++;
        // This check is not needed for correctness of the recursion. We leave
        // it out so that this independent census tests the suffix theorem.
        Word v{},s{};int height=0,out=0;
        for(int i=1;i<length;i++){
            if(i==pivot){while(height)v[out++]=s[--height];continue;}
            while(height&&s[height-1]>w[i])v[out++]=s[--height];
            s[height++]=w[i];
        }
        while(height)v[out++]=s[--height];
        w=v;length-=2;
    }
    return w[0]==K-1;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    K=std::atoi(argv[1]);N=std::atoi(argv[2]);
    if(K<1||K>9||N>20||N<2*K+1)return 2;
    uint64_t states=1;for(int j=0;j<K;j++)states*=N-j;
    if(states>220000000ULL)throw std::runtime_error("requested census exceeds configured memory");
    depths.assign(states,-1);
    Word w{};for(int j=0;j<N;j++)w[j]=std::min(j,K);
    uint64_t count=0,maxima=0,fails=0,suffixFails=0;
    int maximum=0;
    do{
        int d=dist(w);maximum=std::max(d,maximum);count++;maxima+=d==2*K;
        if(grammar(w)!=(d==2*K))fails++;
        if(d==2*K){
            bool ok=w[2*K-2]==0;
            for(int j=2*K-1;j<N;j++)ok&=w[j]==K;
            suffixFails+=!ok;
        }
    }while(std::next_permutation(w.begin(),w.begin()+N));
    if(count!=states)throw std::logic_error("count");
    std::cout<<K<<" "<<N<<" "<<count<<" "<<maximum<<" "<<maxima<<" "<<fails<<" "<<suffixFails<<"\n";
}
