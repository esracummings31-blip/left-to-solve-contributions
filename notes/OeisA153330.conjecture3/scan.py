import sys
N=20_000_000
st=[0]*(N+2); st[1]=0
for n in range(2,N+2):
    m=n;c=0
    while m>=n:
        m = m//2 if m%2==0 else 3*m+1; c+=1
    st[n]=c+st[m]
rep=set(5*x+8*y for x in range(60) for y in range(40))
bad={}
for n in range(1,N+1):
    v=st[n+1]-st[n]
    if v in (1,3,6): continue
    if abs(v) not in rep:
        bad.setdefault(v,n)
print(sorted(bad.items())[:30])
from collections import Counter
c=Counter(st[n+1]-st[n] for n in range(1,N+1))
print(sorted(c.items(), key=lambda t:-t[1])[:12]); print('min',min(c),'max',max(c))
