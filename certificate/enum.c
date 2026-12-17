/* Independent enumeration for [5]^4: all ORDERED 4-tuples of columns (no coordinate-permutation reduction).
   A column = restricted growth string of length 5 (colour of box a in that coordinate, up to relabelling colours).
   For each configuration of 5 boxes: profile n_j (# points in exactly j boxes), |M| (points in >=2 boxes),
   d = 256 - max over all 625 boxes B of |B & M|.  Output distinct (profile, |M|, d). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#define NP 625
#define W 10
static uint64_t BX[NP][W];
static int cols[64][5], nc=0;
static void rgs(int *pre,int len,int mx){ if(len==5){memcpy(cols[nc++],pre,5*sizeof(int));return;}
  for(int v=0; v<=mx+1 && v<5; v++){pre[len]=v; rgs(pre,len+1, v>mx?v:mx);} }
int pt[NP][4];
typedef struct {int n[6]; int msz; int d;} Row;
Row rows[200000]; int nr=0;
#define HS (1<<20)
static int ht[HS];
static unsigned hsh(Row*r){unsigned h=2166136261u; int*v=(int*)r; for(int i=0;i<8;i++){h^=v[i]; h*=16777619u;} return h&(HS-1);}
int main(){
  int pre[5]; pre[0]=0; rgs(pre,1,0); fprintf(stderr,"%d columns\n",nc);
  for(int x=0;x<NP;x++){int t=x; for(int i=3;i>=0;i--){pt[x][i]=t%5;t/=5;}}
  memset(BX,0,sizeof BX);
  for(int p=0;p<NP;p++) for(int x=0;x<NP;x++){int in=1; for(int i=0;i<4;i++) if(pt[x][i]==pt[p][i]) in=0; if(in) BX[p][x>>6]|=1ULL<<(x&63);}
  long cnt=0;
  for(int c0=0;c0<nc;c0++)for(int c1=0;c1<nc;c1++)for(int c2=0;c2<nc;c2++)for(int c3=0;c3<nc;c3++){
    int P[5][4]; for(int a=0;a<5;a++){P[a][0]=cols[c0][a];P[a][1]=cols[c1][a];P[a][2]=cols[c2][a];P[a][3]=cols[c3][a];}
    int bi[5]; for(int a=0;a<5;a++) bi[a]=((P[a][0]*5+P[a][1])*5+P[a][2])*5+P[a][3];
    Row r; memset(&r,0,sizeof r);
    uint64_t M[W];
    for(int w=0;w<W;w++){ uint64_t t=0; for(int a=0;a<5;a++)for(int b=a+1;b<5;b++) t|=BX[bi[a]][w]&BX[bi[b]][w]; M[w]=t; }
    /* profile by direct count */
    for(int x=0;x<NP;x++){int j=0; for(int a=0;a<5;a++) j+=(BX[bi[a]][x>>6]>>(x&63))&1; r.n[j]++;}
    for(int w=0;w<W;w++) r.msz+=__builtin_popcountll(M[w]);
    int mx=0; for(int p=0;p<NP;p++){int s=0; for(int w=0;w<W;w++) s+=__builtin_popcountll(BX[p][w]&M[w]); if(s>mx)mx=s;}
    r.d=256-mx;
    unsigned h=hsh(&r); while(ht[h]){ if(!memcmp(&rows[ht[h]-1],&r,sizeof r)) break; h=(h+1)&(HS-1);} if(!ht[h]){rows[nr]=r; ht[h]=++nr;}
    cnt++;
  }
  fprintf(stderr,"%ld configurations, %d distinct rows\n",cnt,nr);
  for(int k=0;k<nr;k++) printf("%d %d %d %d %d %d %d %d\n",rows[k].n[0],rows[k].n[1],rows[k].n[2],rows[k].n[3],rows[k].n[4],rows[k].n[5],rows[k].msz,rows[k].d);
}
