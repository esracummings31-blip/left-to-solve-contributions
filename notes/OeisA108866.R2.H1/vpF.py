# v_p(num F(p)) for primes p, where F(p) = -2/p + sum_{k=1}^p 2^k/k  (capped at 6)
import sys
def primerange(a,b):
    sv=bytearray([1])*b; sv[0:2]=b'\x00\x00'
    for i in range(2,int(b**.5)+1):
        if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
    return [i for i in range(a,b) if sv[i]]
N=int(sys.argv[1]) if len(sys.argv)>1 else 5000
hist={}
for p in primerange(5,N):
    M=p**7
    s=(pow(2,p,M*p)-2)//p % M        # (2^p-2)/p, exact
    t=1
    for k in range(1,p):
        t=t*2%M
        s=(s+t*pow(k,-1,M))%M
    v=0
    while v<7 and s%p==0: s//=p; v+=1
    hist[v]=hist.get(v,0)+1
    if v>=3: print('p',p,'v',v)
print(N,hist)
