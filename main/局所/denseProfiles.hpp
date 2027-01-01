// In a full 0-neighbourhood every 1-neighbourhood is a 5-cycle in
// colours 2 and 3. The same ordered cycle is present in the 1-table
// of the corresponding row whenever that row is high in colour 1.
#pragma once
#include <unordered_map>
#include <unordered_set>
#include <numeric>
namespace dense {
using Mask=unsigned;
using Label=array<unsigned,5>;
inline int bc(unsigned v){return __builtin_popcount(v);}
inline int first(unsigned v){assert(v);return __builtin_ctz(v);}
inline bool isLong(const Row&r){return bc(r.mask[0])==5;}
inline Mask bothBits(Mask m){return m|(m<<14);}
inline Mask encode(const Row&r){
    return (r.mask[1]|r.mask[3])|((r.mask[2]|r.mask[3])<<14);
}
struct Cycle {
    int t,a[5],left;
};
vector<Cycle>base;
void findCycle(int t,int d,Mask used,int*p){
    if(d==5){
        Cycle z;z.t=t;copy_n(p,5,z.a);z.left=65535^used;base.push_back(z);return;
    }
    for(unsigned v=65535^used;v;v&=v-1){
        int a=first(v),i=0;p[d]=a;
        while(i<d&&X[t].a[p[i]][a]==(d-i==1||d-i==4?2:3))i++;
        if(i!=d)continue;
        bool keep=true;
        for(auto &g:autos_[t]){
            int j=0;while(j<=d&&p[j]==g[p[j]])j++;
            if(j<=d&&g[p[j]]<p[j]){keep=false;break;}
        }
        if(keep)findCycle(t,d+1,used|(1u<<a),p);
    }
}
void prepareBase(){
    read_tables();
    assert(base.empty());
    for(int t=0;t<2;t++){
        Perm p;groups(t,p,0,0);
        int a[5];findCycle(t,0,0,a);
    }
    assert(base.size()==6);
}
struct Profile {
    int positions[14],image[14],count;
    Mask am;
    vector<Label> allowed;
    unordered_set<unsigned> one;
    void enumerate(const Cycle&b,Mask left,int d){
        const Col&K=Ys[653+b.t];
        if(d==count){
            Label z{};
            for(int j=0;j<5;j++)for(int m=0;m<count;m++){
                int c=K.a[b.a[j]][image[m]];
                assert(c!=1);
                if(c&1)z[j]|=1u<<positions[m];
                if(c&2)z[j]|=1u<<(positions[m]+14);
            }
            allowed.push_back(z);
            for(auto w:z)one.insert(w);
            return;
        }
        for(Mask v=left;v;v&=v-1){
            int u=first(v),j=0;
            while(j<d&&K.a[u][image[j]]==Y.a[positions[d]][positions[j]])j++;
            if(j==d){image[d]=u;enumerate(b,left^(1u<<u),d+1);}
        }
    }
    void fill(Mask s){
        count=0;am=bothBits(s);
        for(;s;s&=s-1)positions[count++]=first(s);
        for(auto&b:base)enumerate(b,b.left,0);
    }
};
unordered_map<int,Profile> dictionary;
struct Piece {
    Profile* f;
    Mask code;
    int type;
};
vector<Piece> pcs;
void rows(int id,bool show){
    Y=Ys[id];prepare();setStates();
    R.clear();build(0,0);
    int len=R.size();
    shortWords(0,0);
    int before=R.size();
    int high[15]{},low[15]{},both[15]{};
    dictionary.clear();
    pcs.clear();
    int out=0;
    for(auto &w:R){
        auto it=dictionary.try_emplace(w.mask[1]);
        Profile&h=it.first->second;
        if(it.second)h.fill(w.mask[1]);
        bool lo=isLong(w),hi=!h.allowed.empty();
        int t=w.weight;
        if(!hi&&!lo)continue;
        if(!hi)low[t]++;
        else if(!lo)high[t]++;
        else both[t]++;
        R[out++]=w;
        pcs.push_back({&h,encode(w),int(hi)+2*int(lo)});
    }
    R.resize(out);
    if(show){
        printf("%d %d %d %d %zu",id,len,before,out,dictionary.size());
        for(auto ar:{high,low,both})for(int m=0;m<12;m++)printf(" %d",ar[m]);
        puts("");fflush(stdout);
    }
}
}
