// Independently reconstruct level 1 of denseRectangle from the row words
// and the five-label lists. No domain update, arc rule or recursion is used.
// The stored counts can distinguish ordinary and STRONG_FOUR root rules.
#define AS_COMMON_LIB
#include "commonRows.cpp"
#include "denseProfiles.hpp"
#include <bitset>
#include <sstream>
namespace firstDense {
using dense::Label;
using dense::pcs;
using dense::isLong;
using dense::Profile;
using Tables=map<unsigned,bitset<4096>>;
using Move=array<int,5>;
vector<Move> actions[2];
using Vec=vector<u64>;
using Key=pair<int,char>;
struct Count { long long strong=0,ordinary=0; };
void init(){
    dense::prepareBase();
    for(int h=0;h<2;h++){
        const auto&A=X[h].a;
        vector<int> q;
        for(int j=0;j<16;j++)if(A[0][j]==1)q.push_back(j);
        assert(q.size()==5);
        while(true){
            bool cycle=true;
            for(int j=0;j<5;++j)cycle&=A[q[j]][q[(j+1)%5]]==2;
            if(cycle)break;
            assert(next_permutation(q.begin(),q.end()));
        }
        set<int> group;
        for(auto& f:autos_[h]){
            group.insert(f[0]);
            if(f[0])continue;
            Move p;
            for(int j=0;j<5;j++){
                int i=find(q.begin(),q.end(),f[q[j]])-q.begin();
                assert(i<5);p[i]=j; // inverse, also in the stabilizer
            }
            actions[h].push_back(p);
        }
        assert(group.size()==16&&actions[h].size()==(h?2u:10u));
    }
}
bool low(int h,const Label& z){
    for(auto&p:actions[h]){
        Label v;
        for(int i=0;i<5;i++)v[i]=z[p[i]];
        if(v<z)return false;
    }
    return true;
}
int bucket(unsigned x){return (uint32_t)(uint64_t(x)*2654435769u)>>20;}
bool pairOK(int i,int j,int c){
    const Row &a=R[i],&b=R[j];
    if(a.mask[c]&b.mask[c])return false;
    unsigned shared=a.mask[0]&b.mask[0];
    while(shared){
        int k=__builtin_ctz(shared);shared&=shared-1;
        if(!(law[k]->between[b.code[k]][a.code[k]]&(1<<c)))return false;
    }
    return true;
}
void compute(int id,Count *t){
    dense::rows(id,false);
    int m=R.size(),blocks=(m+63)/64;
    vector<pair<int,int>> order;
    vector<bool> light(m),covered(m);
    vector<bitset<4096>*> filt(m,nullptr);
    map<Profile*,bitset<4096>> pool;
    unordered_map<unsigned,int> words;
    Vec noOne[14];
    for(auto &u:noOne)u.resize(blocks);
    for(int i=0;i<m;i++){
        auto f=pcs[i].f;
        light[i]=R[i].weight<4||(R[i].weight==4&&isLong(R[i]));
        int group=R[i].weight<4?0:(isLong(R[i])?1:2);
        int score=group*1000000+R[i].weight*10000+(isLong(R[i])?15000:12000)-int(f->allowed.size());
        assert(f->count==R[i].weight);
        order.push_back({-score,i});
        assert(words.emplace(pcs[i].code,i).second);
        if(!isLong(R[i])){
            auto [it,fresh]=pool.try_emplace(f);
            if(fresh)for(auto&v:f->allowed)for(auto x:v)it->second.set(bucket(x));
            filt[i]=&it->second;
        }
    }
    sort(order.begin(),order.end());
    int border=0;
    for(int j=0;j<m;j++){
        int i=order[j].second;
        if(!light[i]){assert(border==j);border++;}
        for(int y=0;y<14;y++)if(!(R[i].mask[1]>>y&1))noOne[y][j/64]|=u64(1)<<(j%64);
    }
    symY.clear();Perm st{};getY(0,st,0);assert(!symY.empty());
    for(int at=0;at<m;at++){
        int i=order[at].second;
        if(R[i].weight<4)break;
        if(covered[i])continue;
        for(const auto&g:symY){
            unsigned w=0;
            for(int k=0;k<14;k++){
                int v=g[k],c=0;while(c<4&&!(R[i].mask[c]>>k&1))c++;
                assert(c<4);w|=(c&1)<<v;w|=(c/2)<<(14+v);
            }
            int im=words.at(w);
            covered[im]=true;
        }
        unsigned am=pcs[i].f->am;
        bool regular=true,strict=true;
        int threshold=min(at,border);
        for(int c:{2,3}){
            int k=at;
            while(k<m&&!pairOK(i,order[k].second,c))k++;
            if(k==m){
                regular=false;
                k=threshold;
                while(k<at&&!pairOK(i,order[k].second,c))k++;
                if(k==at)strict=false;
            }
        }
        if(!strict)continue;
        bool basic=at<border&&isLong(R[i]); // long with at least five ones
        bool plain=false;
        unordered_set<unsigned> present;
        for(int b=threshold/64;b<blocks;b++){
            u64 w=~u64(0);
            if(b==threshold/64)w<<=(threshold%64);
            for(int k=0;k<14&&w;k++)if(R[i].mask[1]>>k&1)w&=noOne[k][b];
            for(;w;w&=w-1){
                int jpos=64*b+__builtin_ctzll(w),j=order[jpos].second;
                unsigned code=pcs[j].code&am;
                if(filt[i]&&!filt[i]->test(bucket(code)))continue;
                if(filt[j]&&!filt[j]->test(bucket(pcs[i].code&pcs[j].f->am)))continue;
                if(!pairOK(i,j,1))continue;
                if(jpos>=at)plain=true;
                if(basic)break;
                present.insert(code);
            }
            if(basic&&plain)break;
        }
        for(int h=0;h<2;h++){
            if(isLong(R[i])&&regular&&plain)t[h].ordinary++;
            if(basic){if(regular&&plain)t[h].strong++;continue;}
            for(auto &v:pcs[i].f->allowed){
                bool ok=true;
                for(unsigned u:v)if(!present.count(u)){ok=false;break;}
                if(ok&&low(h,v)){
                    t[h].strong++;
                    if(!isLong(R[i]))t[h].ordinary++;
                }
            }
        }
    }
}
}
int main(int argc,char**argv){
    using namespace firstDense;
    assert(argc>1);
    init();
    for(int j=1;j<argc;j++){
        int id=stoi(argv[j]);assert(id>=0&&id<651);
        Count t[2];
        compute(id,t);
        printf("%d %zu %lld %lld %lld %lld\n",id,R.size(),t[0].ordinary,t[1].ordinary,t[0].strong,t[1].strong);
        fflush(stdout);
    }
}
