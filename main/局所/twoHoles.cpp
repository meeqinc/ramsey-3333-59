// Delete one or two unknown rows of the 16 by 14 rectangle.
// Group of X acts on all 16 positions. A dropped row is ordered after
// every word. Any row chosen to be least in a nontrivial orbit is thus
// present unless its whole orbit consists of holes.
#define EXTRA_ROWS
#define LIGHT_FIRST
#define JOINT_AS_LIB
#include "joint14.cpp"
#include "smaller14.hpp"
int ignoreOthers=0;
#define OMIT_OTHER_HOLES
#ifdef FINAL_ONE
#include "oneHole.hpp"
#endif
#include "endRow.hpp"
int target,holeMask,forceEnd;
long long checkedEnds,removedEarly;
#ifdef JOINT_END
#include "fillPair.hpp"
#endif
bool tests(const Col&K,int holes){
#ifdef JOINT_END
    checkedEnds++;return twoMissing(K,holes);
#endif
    if(!forceEnd)return true;
    for(int r=holes;r;r&=r-1){
        int h=__builtin_ctz(r);ignoreOthers=holes^(1<<h);
        ++checkedEnds;
        if(!fillEnd(K,h))return false;
    }
    return true;
}
int expand(const Col&K,int d,unsigned todo,int holes,int begin){
    if(++nodes>limit)return -1;
    ++depthN[d];
    if(d==target){
        unsigned all=todo|holes;assert(__builtin_popcount(all)==16-target);
        if(!tests(K,all))return 0;
        holeMask=all;return 1;
    }
    int needed=target-d,gaps=__builtin_popcount(todo)-needed;
    assert(gaps>=0 && !(holes&todo));
    int x;
    int orbit=0;
    if(d==0||(d==1&&!(holes&maskOrder[1]))){
        x=chain[d];orbit=maskOrder[d];
        assert((todo&orbit)==(unsigned)orbit);
    }else{
        x=__builtin_ctz(todo);
        for(int b=todo;b;b&=b-1){
            int i=__builtin_ctz(b);
            if(opt[d][i].count<opt[d][x].count)x=i;
        }
    }
    assert(todo>>x&1);
    unsigned rest=todo^(1<<x);
    int remove=orbit?orbit:1<<x;
    if(gaps>=__builtin_popcount(remove)){
        int r=expand(K,d,todo^remove,holes|remove,begin);
        if(r)return r;
    }
    if(!opt[d][x].count)return 0;
    int nOther=0,idx[16];
    for(int v=rest;v;v&=v-1)idx[nOther++]=__builtin_ctz(v);
    sort(idx,idx+nOther,[&](int u,int v){
        return opt[d][u].count*(K.a[x][u]==1?2:3)<opt[d][v].count*(K.a[x][v]==1?2:3);});
    for(int b=begin;b<banks;b++)for(u64 mask=opt[d][x].t[b];mask;mask&=mask-1){
        int i=b*64+__builtin_ctzll(mask);
        if(d>=2){
            int empty=0;
            for(int z=0;z<min(6,nOther)&&empty<=gaps;z++){
                int a=idx[z];
                empty+=!testNonempty(opt[d][a],bits(i,K.a[x][a]),begin);
            }
            if(empty>gaps)continue;
        }
        int drop=0,cnt=0;
        for(int z=0;z<nOther;z++){
            int a=idx[z];
            int low=(orbit>>a&1)?i:begin*64;
            if(!tailCut(opt[d+1][a],opt[d][a],bits(i,K.a[x][a]),low,d?begin:b)){
                drop|=1<<a;
                if(++cnt>gaps)break;
            }
        }
        if(cnt>gaps)continue;
        // At depth zero the orbit reduction at depth one needs the
        // full remaining set. Carry zero-sized domains until it starts.
        if(d==0&&drop){
            for(int v=drop;v;v&=v-1)opt[1][__builtin_ctz(v)].count=0;
            drop=0;
        }
        if(!update(K,d,x,i))continue;
        unsigned unknown=rest|holes;
        if(badLimit<target&&!trial(d,x,unknown,put))continue;
        int r=expand(K,d+1,rest^drop,holes|drop,d?begin:b);
        if(r)return r;
    }
    return 0;
}
int main(int argc,char**argv){
    assert(argc>=6);
    target=atoi(argv[1]);badLimit=atoi(argv[2]);forceEnd=atoi(argv[3]);
    assert(target==14||target==15);assert(badLimit>=0&&badLimit<=target);
    limit=atoll(argv[4]);
    read_tables();
    for(int h=0;h<2;h++){
        Perm p;groups(h,p,0,0);assert(autos_[h].size()==(h?32u:160u));
    }
    if(badLimit<target)precompute();
    for(int a=5;a<argc;a++){
        int i=atoi(argv[a]);assert(i>=0&&i<651);
        Y=Ys[i];prepare();setStates();matrix();
#ifdef FINAL_ONE
        assert(target==15&&badLimit<target&&forceEnd);
        assert(int(R.size())==n);
        R.emplace_back();
#endif
#ifdef JOINT_END
        assert(target==14&&badLimit<target&&forceEnd);
        for(int j=0;j<2;j++){baseWord[j]=R.size();R.emplace_back();}
#endif
        for(int h=0;h<2;h++){
#ifdef ONLY_SHAPE
            static_assert(ONLY_SHAPE==0||ONLY_SHAPE==1);
            if(h!=ONLY_SHAPE)continue;
#endif
            orderRows(h,16);
            if(badLimit<target)initRowChecks(X[h],16);
            assert(chain[0]==0&&maskOrder[0]==65535);
            opt[0][chain[0]].init(true);cheapFirst();
            fill_n(allowed[0],16,255);fill_n(seen[0],16,0);
            fill_n(depthN,17,0LL);nodes=checkedEnds=endTrials=endLeaves=endNodes=0;
#ifdef JOINT_END
            pairStep=pairRows=pairReady=0;
#endif
            double start=clock();
            int q=expand(X[h],0,65535,0,0);
#ifdef JOINT_END
            endNodes=pairStep;
#endif
            printf("%d %c %s %d %d %d %d %lld %.4f %lld %lld %lld",i,"UT"[h],q<0?"LIMIT":q?"LIVE":"NO",target,badLimit,forceEnd,n,nodes,(clock()-start)/CLOCKS_PER_SEC,checkedEnds,endLeaves,endNodes);
            for(int j=0;j<=target;j++)printf(" %lld",depthN[j]);
            putchar('\n');
#ifdef JOINT_END
            if(q==1){
                fprintf(stderr,"ending %u %u ",hpos[0],hpos[1]);
                for(int j:added)fprintf(stderr,"%02d ",j);
                fprintf(stderr,"\n");
            }
#endif
            if(q==1){
                for(int j=0;j<16;j++){
                    if(holeMask>>j&1){printf("- ");continue;}
                    for(int k=0;k<14;k++)printf("%d",colorY(put[j],k));
                    putchar(' ');
                }
                putchar('\n');
            }
            fflush(stdout);
        }
    }
}
