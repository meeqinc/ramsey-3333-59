#ifdef OMIT_OTHER_HOLES
inline bool discarded(int x,int h){return x==h||(ignoreOthers>>x&1);}
#else
inline bool discarded(int x,int h){return x==h;}
#endif
// Necessities for the row dropped from the 16-by-14 rectangle.
// The common high condition implies 4 or 5 entries of colour zero.
// For each such leaf try all entries against all X and Y triangles.
// No extension property of the four remaining zero-neighbours is used.
long long endTrials=0, endLeaves=0, endNodes=0;
unsigned availableEnd[14];
int orderEnd[14],lastVal[14];
bool admitLast(const Col& K,int h){
    for(int y=0;y<14;y++)if(lastVal[y]==0){
        int code=0;
        for(int a:W[y]){assert(lastVal[a]!=0);code=3*code+lastVal[a]-1;}
        if(!law[y]->individual[code])return false;
#ifndef SINGLE_LAST
        for(int x=0;x<16;x++)if(!discarded(x,h) && (R[put[x]].mask[0]>>y&1)){
            if(!(law[y]->between[code][R[put[x]].code[y]]>>K.a[x][h]&1))return false;
        }
#endif
    }
#ifdef FINAL_ONE
    return finalOne(K,h,lastVal);
#else
    return true;
#endif
}
bool placeEnd(const Col& K,int h,int d,int z){
    ++endNodes;
    if(z>5||z+14-d<4)return false;
    if(d==14)return admitLast(K,h);
    int y=orderEnd[d];unsigned avail=availableEnd[y];
    for(int i=0;i<d;i++){
        int t=orderEnd[i],a=lastVal[t];
        if(Y.a[t][y]==a)avail&=~(1u<<a);
    }
    for(;avail;avail&=avail-1){
        int c=__builtin_ctz(avail);lastVal[y]=c;
        if(placeEnd(K,h,d+1,z+(c==0)))return true;
    }
    return false;
}
bool fillEnd(const Col& K,int h){
    ++endTrials;
    assert(Y.n==14 && K.n==16);
    int forced=0;
    for(int j=0;j<14;j++){
        unsigned avail=15;
        for(int x=0;x<16;x++)if(!discarded(x,h)){
            int b=K.a[h][x];assert(b>=1&&b<=3);
            if((R[put[x]].mask[b]>>j)&1)avail&=~(1u<<b);
        }
        availableEnd[j]=avail;orderEnd[j]=j;
        if(avail==1)++forced;
    }
    if(forced>5)return false;
    ++endLeaves;
    sort(orderEnd,orderEnd+14,[](int a,int b){
        return __builtin_popcount(availableEnd[a]) < __builtin_popcount(availableEnd[b]);});
    return placeEnd(K,h,0,0);
}
