// Both missing rows must have four zeros after the 15-long case has
// been excluded. Each such row belongs to a vertex with degree 15 in
// 0, so all three other colours have degrees >=14 in the common case.
// Under the hypothesis that at most two vertices among X have any
// degree <14, any induced fragment through a pentagon of X must fit in
// a K14 for all the other vertices. Test these statements jointly.
unsigned flex[2][14],seqH[2][14],usedH[2],hpos[2],doneH;
int valuesH[2][14],cntOne[14],added[14];
long long pairStep, pairRows, pairReady;
int baseWord[2];
bool tryHole(const Col&K,int h,int b,int d,int z){
    ++pairStep;
    if(z>4||14-d+z<4)return false;
    if(d<14){
        int y=seqH[b][d];
        unsigned mask=flex[b][y];
        if(b&&(valuesH[0][y]==K.a[hpos[0]][h]))mask&=~(1u<<valuesH[0][y]);
        int cur=cntOne[y]+(b&&valuesH[0][y]==1);
        if(cur>=5)mask&=~2u;
        if(cur<1+b)mask&=2;
        for(int j=0;j<d;j++){
            int t=seqH[b][j],v=valuesH[b][t];
            if(Y.a[t][y]==v)mask&=~(1u<<v);
        }
        for(;mask;mask&=mask-1){
            int c=__builtin_ctz(mask);
            valuesH[b][y]=c;
            if(tryHole(K,h,b,d+1,z+(c==0)))return true;
        }
        return false;
    }
    ++pairRows;
    int ends=0;
    Row word;
    for(int y=0;y<14;y++){
        int c=valuesH[b][y];
        word.mask[c]|=1<<y;
        if(c)continue;
        int m=0;
        for(int t=0;t<14;t++)m+=!valuesH[b][t]&&Y.a[y][t]==2;
        if(!m||m>2)return false;
        ends+=m==1;
        int sig=0;
        for(int t:W[y])sig=3*sig+valuesH[b][t]-1;
        if(!law[y]->individual[sig])return false;
        word.code[y]=sig;
        for(int j=0;j<16;j++)if((usedH[b]>>j&1)&&(R[put[j]].mask[0]>>y&1)){
            if(!(law[y]->between[sig][R[put[j]].code[y]]>>K.a[h][j]&1))return false;
        }
    }
    if(ends!=2)return false;
    ++pairReady;
    int q=baseWord[b];
    R[q]=word;
    if(!update(K,14+b,h,q))return false;
    unsigned rest=b?0:1u<<hpos[1];
    if(!trial(14+b,h,rest,put))return false;
    if(rowBad[15+b]&(1u<<h))return false;
    if(!b)return tryHole(K,hpos[1],1,0,0);
    if(rowBad[16]&(1u<<hpos[0]))return false;
    for(int j=0;j<14;j++)added[j]=valuesH[0][j]+10*valuesH[1][j];
    return true;
}
bool twoMissing(const Col&K,unsigned holes){
    assert(__builtin_popcount(holes)==2&&target==14&&badLimit<14);
    ++endTrials;
    hpos[0]=__builtin_ctz(holes);hpos[1]=__builtin_ctz(holes&(holes-1));
    usedH[0]=65535^holes;usedH[1]=usedH[0]|(1<<hpos[0]);
    for(int b=0;b<2;b++){
        for(int y=0;y<14;y++){
            unsigned mask=15;
            int cnt=0;
            for(int r=usedH[0];r;r&=r-1){
                int x=__builtin_ctz(r),c=K.a[x][hpos[b]];
                mask&=~(unsigned((R[put[x]].mask[c]>>y)&1)<<c);
                cnt+=(R[put[x]].mask[1]>>y)&1;
            }
            cntOne[y]=cnt;
            if(cnt>5)return false;
            if(cnt==5)mask&=~2u;
            if(!cnt)mask&=2;
            if(!mask)return false;
            flex[b][y]=mask;seqH[b][y]=y;
        }
        sort(seqH[b],seqH[b]+14,[b](int i,int j){
            return __builtin_popcount(flex[b][i])<__builtin_popcount(flex[b][j]);});
    }
    ++endLeaves;
    return tryHole(K,hpos[0],0,0,0);
}
