// Completing a fifteenth-long-row test on X=N_0(p), Y=N_1(p).
// Here all vertices are high in 0. Each row with degree 14 in all
// nonzero colours has to pass three K14 projections at once.
#include "lowExtensions.hpp"
LowLookup oneK;
bool finalOne(const Col& K,int h,const int *last){
    Row word;
    for(int y=0;y<14;y++){
        int c=last[y],o=c==1;
        word.mask[c]|=1<<y;
        for(int x=0;x<16;x++)if(x!=h)o+=R[put[x]].mask[1]>>y&1;
        // d1(y) >= 13, including p. The two other classes of p each
        // account for at most five 1-neighbours of y.
#ifdef FREE_COLUMNS
        // No lower bound in the common-colour test before mark removal.
        // A common neighbour of colours 0 and 1 lies in a two-colour set.
        if(o>5)return false;
#else
        if(o<2||o>5)return false;
#endif
        if(c)continue;
        int code=0;
        for(int t:W[y])code=3*code+last[t]-1;
        word.code[y]=code;
    }
    bool small=__builtin_popcount(word.mask[0])==4;
    if(small){
        int ends=0;
        for(int y=0;y<14;y++)if(!last[y]){
            int m=0;
            for(int t=0;t<14;t++)m+=!last[t]&&Y.a[t][y]==2;
            if(m<1||m>2)return false;
            ends+=m==1;
        }
        if(ends!=2)return false;
    }
    R[n]=word;
    if(!update(K,15,h,n)||!trial(15,h,0,put))return false;
    unsigned bad=rowBad[16]|(small?1u<<h:0);
    if(__builtin_popcount(bad)>badLimit)return false;
    auto edge=[&](int a,int b){
        if(a>=16&&b>=16)return int(Y.a[a-16][b-16]);
        if(b>=16)return colorY(put[a],b-16);
        if(a>=16)return colorY(put[b],a-16);
        return int(K.a[a][b]);
    };
    for(int x=0;x<16;x++)if(!(bad>>x&1)){
        for(int c=1;c<=3;c++){
            int v[19],m=0;
            for(int a=0;a<16;a++)if(K.a[x][a]==c)v[m++]=a;
            assert(m==5);
            for(int a=0;a<14;a++)if(colorY(put[x],a)==c)v[m++]=16+a;
            if(!oneK.maybe(m,v,c,edge)){
                bad|=1u<<x;
                if(__builtin_popcount(bad)>badLimit)return false;
                break;
            }
        }
    }
    fprintf(stderr,"remaining %d bad=%04x short=%d h=%d ",n,bad,int(small),h);
    for(int j=0;j<14;j++)fprintf(stderr,"%d",last[j]);
    fprintf(stderr,"\n");
    return true;
}
