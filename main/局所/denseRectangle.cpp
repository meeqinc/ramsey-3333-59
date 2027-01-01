// Pilot for the two-solo-colour fork, centered at a P0.
// X=N0(r), |X|=16; Y=N1(r), |Y|=14.  All of X and Y are high
// in 0, and a vertex low in 1 must be full in 0.  In particular
// any row with four zeros must be high in 1.
#define AS_COMMON_LIB
#include "commonRows.cpp"
#include "denseProfiles.hpp"
namespace dense {
using Vec=vector<u64>;
constexpr int WIDE=64;
#ifdef STRONG_FOUR
#if !defined(ROOT_MAP) || !defined(SORT_FOUR)
#error strong requires ROOT_MAP and SORT_FOUR
#endif
int firstLight;
#endif
struct Hash{
    u64 m[WIDE]{};
    static Mask key(Mask z){return (z*0x9E3779B9u)>>20;}
    void add(Mask x){int j=key(x);m[j>>6]|=u64(1)<<(j&63);}
    bool maybe(Mask x)const{int j=key(x);return (m[j>>6]>>(j&63))&1;}
};
void arrange(){
    n=R.size();banks=(n+63)/64;assert(n>0);
    vector<int> idx(n);
    iota(idx.begin(),idx.end(),0);
    vector<int> score(n);
    for(int i=0;i<n;i++){
        auto&f=*pcs[i].f;
        // Total order for the symmetry reduction. Small domains first.
        score[i]=f.count*10000+bc(R[i].mask[0])*3000-int(f.allowed.size());
#ifdef ROOT_MAP
#ifdef SORT_FOUR
        if(R[i].weight>=4){
            score[i]+=1000000;
            if(!isLong(R[i]))score[i]+=1000000;
        }
#else
        if(!isLong(R[i]))score[i]+=1000000;
#endif
#endif
    }
    stable_sort(idx.begin(),idx.end(),[&](int a,int b){return score[a]>score[b];});
    auto s=R;auto p=pcs;
    for(int i=0;i<n;i++){R[i]=s[idx[i]];pcs[i]=p[idx[i]];}
#ifdef SORT_FOUR
    for(int i=1;i<n;i++)if(R[i-1].weight<4)assert(R[i].weight<4);
#ifdef STRONG_FOUR
    firstLight=n;
    for(int i=0;i<n;i++){
        if(R[i].weight>4||(R[i].weight==4&&!isLong(R[i])))assert(firstLight==n);
        else if(firstLight==n)firstLight=i;
    }
#endif
#endif
}
void compile(){
    Vec cell[14][4],pos[14][243],ac[14][3][243];
    map<Profile*,Hash> filters;vector<const Hash*> ptr(n,nullptr);
    for(int y=0;y<14;y++)for(auto&v:cell[y])v.resize(banks);
    for(int i=0;i<n;i++){
        auto&r=R[i];
        for(int y=0;y<14;y++){
            u64 bit=u64(1)<<(i&63);
            int c=colorY(i,y);cell[y][c][i>>6]|=bit;
            if(!c){
                auto&v=pos[y][r.code[y]];
                if(v.empty())v.resize(banks);
                v[i>>6]|=bit;
            }
        }
        if(!isLong(r)){
            auto [it,newly]=filters.try_emplace(pcs[i].f);
            if(newly)for(auto a:pcs[i].f->one)it->second.add(a);
            ptr[i]=&it->second;
        }
    }
    for(int y=0;y<14;y++)for(int u=0;u<243;u++)if(!pos[y][u].empty()){
        for(int c=1;c<=3;c++){
            auto&v=ac[y][c-1][u];
            v.resize(banks);
            for(int j=0;j<banks;j++)v[j]=~cell[y][0][j];
            for(int t=0;t<243;t++)if(!pos[y][t].empty()&&(law[y]->between[u][t]>>c&1))
                for(int j=0;j<banks;j++)v[j]|=pos[y][t][j];
        }
    }
    B.resize((size_t)n*3*banks);
    for(int i=0;i<n;i++){
        const Row&r=R[i];
        for(int c=1;c<=3;c++){
            auto a=bits(i,c);
            fill_n(a,banks,~u64(0));
            if(n%64)a[banks-1]=(u64(1)<<(n%64))-1;
            for(Mask m=r.mask[c];m;m&=m-1){
                auto&v=cell[first(m)][c];for(int j=0;j<banks;j++)a[j]&=~v[j];
            }
            for(Mask m=r.mask[0];m;m&=m-1){
                int y=first(m);
                auto&v=ac[y][c-1][r.code[y]];
                for(int j=0;j<banks;j++)a[j]&=v[j];
            }
            if(c==1&&ptr[i]){
                auto f=ptr[i];Mask am=pcs[i].f->am;
                for(int j=0;j<banks;j++){
                    u64 v=a[j];
                    for(u64 b=v;b;b&=b-1){
                        int x=j*64+__builtin_ctzll(b);
                        if(!f->maybe(pcs[x].code&am))v^=b&-b;
                    }
                    a[j]=v;
                }
            }
        }
    }
    for(int i=0;i<n;i++){
        auto a=bits(i,1);
        for(int j=0;j<banks;j++){
            u64 v=a[j];
            for(u64 b=v;b;b&=b-1){
                int x=j*64+__builtin_ctzll(b);
                if(!(bits(x,1)[i>>6]>>(i&63)&1))v^=b&-b;
            }
            a[j]=v;
        }
    }
#ifdef DENSE_VERIFY
    for(int i=0;i<n;i++)for(int j=0;j<n;j+=max(1,n/225)){
        int a=link(R[i],R[j]);
        if((!isLong(R[i])&&!pcs[i].f->one.count(pcs[j].code&pcs[i].f->am))
          ||(!isLong(R[j])&&!pcs[j].f->one.count(pcs[i].code&pcs[j].f->am)))a&=~2;
        for(int c=1;c<=3;c++){
            bool ok=bits(i,c)[j>>6]>>(j&63)&1;
            if(c==1)assert(!(a&2)||ok);else assert(ok==bool(a>>c&1));
        }
    }
#endif
}
bool highAt(int h,Mask used){
    auto &p=pcs[put[h]];
    auto &f=*p.f;
    Mask a=used&atX[h][1];
    if(f.allowed.empty())return false;
    if(!a)return true;
    if(!(a&(a-1)))return f.one.count(pcs[put[first(a)]].code&f.am);
    int ix[5],n1=0;
    Mask z[5];
    for(int j=0;j<5;j++){
        int y=ringX[h][1][j];
        if(a>>y&1){ix[n1]=j;z[n1++]=pcs[put[y]].code&f.am;}
    }
    for(auto&L:f.allowed){
        int k=0;while(k<n1&&z[k]==L[ix[k]])k++;
        if(k==n1)return true;
    }
    return false;
}
int col1[17][14],forceP[17];
int maxP=5;
bool sideCheck(int d,int x,int i,Mask rest){
    Mask used=65535^rest,bad=forceP[d];
    for(Mask v=((atX[x][1]|(1<<x))&used)&~bad;v;v&=v-1){
        int h=first(v);
        if(!highAt(h,used)){
            if(!isLong(R[put[h]]))return false;
            bad|=1u<<h;
        }
    }
    if(bc(bad)>maxP)return false;
    forceP[d+1]=bad;
    int poor=0;
    for(int j=0;j<14;j++){
        int m=col1[d][j]+(R[i].mask[1]>>j&1);
        if(m>5||m+15-d<3)return false;
        poor+=m+15-d<4;
        col1[d+1][j]=m;
    }
    return poor<=maxP&&(bc(bad)<5||poor<=2)&&(poor<5||bc(bad)<=2);
}
long long steps[17],links;
#ifdef ROOT_MAP
bool star=false;
vector<array<int,5>> moves;
static void setupRoot(int k){
    moves.clear();
    int h=chain[0];
    auto&q=ringX[h][1];
    for(auto &a:autos_[k])if(a[h]==h){
        array<int,5> m;
        for(int j=0;j<5;j++){
            int x=find(q,q+5,a[q[j]])-q;assert(x<5);
            m[j]=x;
        }
        moves.push_back(m);
    }
}
static bool least(const Label&z){
    for(auto&g:moves){
        int i=0;while(i<5&&z[i]==z[g[i]])i++;
        if(i<5&&z[g[i]]<z[i])return false;
    }
    return true;
}
struct Branch{
    Opt D;int start=-1;
    void add(int j){
        if(start<0){start=j>>6;D.init(false);}
        D.count++;
        D.t[j>>6]|=u64(1)<<(j&63);
    }
};
int run(const Col&K,int d,Mask todo,int begin);
#ifdef LAZY_DOMAINS
#include "denseLazy.hpp"
#endif
int starsAt(const Col&K,int x,int i,Mask left,int b,int minimum){
    (void)minimum;
    auto&Q=ringX[x][1];auto &f=*pcs[i].f;
#ifdef CACHE_PATH
    PieceDomain::memo.resize(2*n);
    ++PieceDomain::stamp;
#endif
    unordered_map<unsigned,Branch> occ;
    for(int j=b;j<banks;j++)for(u64 a=opt[1][Q[0]].t[j];a;a&=a-1){
        int t=j*64+__builtin_ctzll(a);
        occ[pcs[t].code&f.am].add(t);
    }
    for(auto&z:f.allowed){
        if(!least(z))continue;
        const Branch*p[5];int j=0;
        for(;j<5;j++){
            auto it=occ.find(z[j]);
            if(it==occ.end())break;
            p[j]=&it->second;
        }
        if(j<5)continue;
#ifdef LAZY_DOMAINS
        for(int j=0;j<5;j++)restD[1][Q[j]].start(p[j]->D,p[j]->start);
        int r=lazy(K,1,left,atX[x][1],minimum);
#else
        for(int j=0;j<5;j++)opt[1][Q[j]]=p[j]->D;
        int r=run(K,1,left,b);
#endif
        if(r)return r;
    }
    return 0;
}
#endif
int run(const Col&K,int d,Mask todo,int begin){
    ++steps[d];
    if(++nodes>limit)return -1;
    if(!todo)return 1;
    int x=first(todo),orbit=0;
    if(d<2
#ifdef ROOT_MAP
       &&(!d||!star)
#endif
       ){x=chain[d];orbit=maskOrder[d];}
    else for(Mask v=todo;v;v&=v-1){
        int u=first(v);
        if(opt[d][u].count<opt[d][x].count)x=u;
    }
    Mask left=todo^(1u<<x);
    int order[16],l=0;
    for(Mask v=left;v;v&=v-1)order[l++]=first(v);
    sort(order,order+l,[&](int a,int b){
        return opt[d][a].count*(K.a[x][a]==1?1:5)<opt[d][b].count*(K.a[x][b]==1?1:5);
    });
    for(int b=begin;b<banks;b++)for(u64 t=opt[d][x].t[b];t;t&=t-1){
        int i=b*64+__builtin_ctzll(t);
#ifdef SORT_FOUR
        // At least 14*4 - 5 = 51 ones across 16 rows.
        if(!d&&R[i].weight<4)return 0;
#endif
        int lower=i;
#ifdef STRONG_FOUR
        if(!d&&i>=firstLight){
            // No short row of weight >=4, and no long row of weight
            // >=5. A high-in-1 long row of weight 4 must exist at a
            // suitable centre. Earlier long rows of weight 4 remain
            // possible at every other site.
            assert(isLong(R[i])&&R[i].weight==4);
            if(pcs[i].f->allowed.empty())continue;
            lower=firstLight;
        }
#endif
        ++links;
#ifdef ROOT_STATS
        if(d==0) {
            static long long past=0;
            if(i==0||links-past>=3000000){
                fprintf(stderr,"row %d/%d len %d weight %d opt %d nodes %lld links %lld time %.3f\n",i,n,bc(R[i].mask[0]),R[i].weight,int(pcs[i].f->allowed.size()),nodes,links,clock()*1./CLOCKS_PER_SEC);
                past=links;
            }
        }
#endif
        bool ok=true;
        if(d>=2)for(int j=0;j<min(5,l);j++){
            int v=order[j];
            if(!testNonempty(opt[d][v],bits(i,K.a[x][v]),begin)){ok=false;break;}
        }
        if(!ok)continue;
        if(!update(K,d,x,i)||!sideCheck(d,x,i,left))continue;
        for(int j=0;j<l;j++){
            int v=order[j];
            int m=(orbit>>v&1)?lower:begin*64;
            if(!tailCut(opt[d+1][v],opt[d][v],bits(i,K.a[x][v]),m,d?begin:(lower>>6))){ok=false;break;}
        }
        if(!ok)continue;
#ifdef ROOT_MAP
        if(!d){
            #ifdef STAR_THREE
            star=!isLong(R[i])&&R[i].weight>=3;
#else
            star=!isLong(R[i])&&R[i].weight>=4;
#endif
#ifdef STRONG_FOUR
            if(i>=firstLight)star=true;
#endif
            if(star){
                int r=starsAt(K,x,i,left,lower>>6,lower);if(r)return r;
                continue;
            }
        }
#endif
        int r=run(K,d+1,left,d?begin:b);
        if(r)return r;
    }
    return 0;
}
int test(int k){
    orderRows(k,16);
    initRowChecks(X[k],16);
    fill_n(allowed[0],16,255);fill_n(seen[0],16,0);
    fill_n(steps,17,0LL);nodes=0;links=0;
    for(int d=0;d<=16;d++)for(int u=0;u<16;u++)opt[d][u].init(!d);
    cheapFirst();
#ifdef ROOT_MAP
    setupRoot(k);
#endif
    int result=run(X[k],0,65535,0);
    return result;
}
}
int main(int argc,char**argv){
    assert(argc>=4);
    limit=atoll(argv[1]);int mode=atoi(argv[2]);
    dense::prepareBase();
    for(int j=3;j<argc;j++){
        int a=atoi(argv[j]);double t=clock();
        dense::rows(a,false);dense::arrange();
        double t1=clock();dense::compile();
#ifdef ARC_PAIR
        dense::prepareArc();
#endif
        double t2=clock();
        for(int k=0;k<2;k++)if(mode==2||mode==k){
            double q=clock();
            int res=dense::test(k);
            printf("%d %c %s %d %lld %lld %.3f %.3f %.3f",a,"UT"[k],res==1?"LIVE":res?"LIMIT":"NO",n,nodes,dense::links,(t1-t)/CLOCKS_PER_SEC,(t2-t1)/CLOCKS_PER_SEC,(clock()-q)/CLOCKS_PER_SEC);
            for(auto x:dense::steps)printf(" %lld",x);
            puts("");fflush(stdout);
        }
    }
}
