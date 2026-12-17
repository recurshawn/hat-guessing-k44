#include <stdio.h>
#include <stdint.h>
#include <string.h>
#define NP 625
#define W 10
static uint64_t BX[NP][W]; static int cols[64][5], nc=0, pt[NP][4];
static void rgs(int *pre,int len,int mx){ if(len==5){memcpy(cols[nc++],pre,5*sizeof(int));return;}
  for(int v=0; v<=mx+1 && v<5; v++){pre[len]=v; rgs(pre,len+1, v>mx?v:mx);} }
int defic(int s,uint64_t*M){int c=0; for(int w=0;w<W;w++) c+=__builtin_popcountll(BX[s][w]&~M[w]); return c;}
int main(){
  int pre[5]; pre[0]=0; rgs(pre,1,0);
  for(int x=0;x<NP;x++){int t=x; for(int i=3;i>=0;i--){pt[x][i]=t%5;t/=5;}}
  for(int p=0;p<NP;p++) for(int x=0;x<NP;x++){int in=1; for(int i=0;i<4;i++) if(pt[x][i]==pt[p][i]) in=0; if(in) BX[p][x>>6]|=1ULL<<(x&63);}
  long n=0,fa=0,fb=0,fc=0; FILE*fo=fopen("rows_rule.txt","w"); FILE*fo2=fopen("rows_cfg.txt","w");
  for(int c0=0;c0<nc;c0++)for(int c1=c0;c1<nc;c1++)for(int c2=c1;c2<nc;c2++)for(int c3=c2;c3<nc;c3++){
    int bi[5]; for(int a=0;a<5;a++) bi[a]=((cols[c0][a]*5+cols[c1][a])*5+cols[c2][a])*5+cols[c3][a];
    uint64_t M[W]; for(int w=0;w<W;w++){uint64_t t=0; for(int a=0;a<5;a++)for(int b=a+1;b<5;b++) t|=BX[bi[a]][w]&BX[bi[b]][w]; M[w]=t;}
    int best=999; for(int s=0;s<NP;s++){int d=defic(s,M); if(d<best)best=d;}
    int da=999; for(int a=0;a<5;a++){int d=defic(bi[a],M); if(d<da)da=d;}
    int cnt[4][5]; memset(cnt,0,sizeof cnt);
    for(int x=0;x<NP;x++) if(M[x>>6]>>(x&63)&1) for(int i=0;i<4;i++) cnt[i][pt[x][i]]++;
    int s=0; for(int i=0;i<4;i++){int bv=0; for(int v=1;v<5;v++) if(cnt[i][v]>cnt[i][bv]) bv=v; s=s*5+bv;} /* box avoids its own value: x_i != s_i, so choose s_i = MOST frequent? no: least */
    int s2=0; for(int i=0;i<4;i++){int bv=0; for(int v=1;v<5;v++) if(cnt[i][v]<cnt[i][bv]) bv=v; s2=s2*5+bv;}
    int db=defic(s2,M); int dc=da<db?da:db;
    {int nn[6]={0}; for(int x=0;x<NP;x++){int j=0; for(int a=0;a<5;a++) j+=(BX[bi[a]][x>>6]>>(x&63))&1; nn[j]++;} int ms=nn[2]+nn[3]+nn[4]+nn[5]; fprintf(fo,"%d %d %d %d %d %d %d %d\n",nn[0],nn[1],nn[2],nn[3],nn[4],nn[5],ms,dc); fprintf(fo2,"%d %d %d %d %d %d %d %d\n",nn[0],nn[1],nn[2],nn[3],nn[4],nn[5],ms,da);}
    n++; if(da!=best)fa++; if(db!=best)fb++; if(dc!=best)fc++;
  }
  printf("configs %ld  config-box rule fails %ld  least-frequent rule fails %ld  combined fails %ld\n",n,fa,fb,fc);
}
