# for m in (1, M], primes 5<=p<=P with p∤m: report p^2 and p^3 | num F(m)
from fractions import Fraction
import sys
M=int(sys.argv[1]); P=int(sys.argv[2])
sv=bytearray([1])*(P+1); sv[0:2]=b'\x00\x00'
for i in range(2,int(P**.5)+1):
    if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
primes=[i for i in range(5,P+1) if sv[i]]
S=Fraction(0); h2=[]; h3=[]
for m in range(1,M+1):
    S+=Fraction(2**m,m)
    if m<2: continue
    N=abs((S-Fraction(2,m)).numerator)
    for p in primes:
        if m%p==0: continue
        if N%(p*p)==0:
            h2.append((m,p))
            if N%(p**3)==0: h3.append((m,p))
print('M',M,'P',P,'p^2 hits',len(h2),h2[:40]); print('p^3 hits',h3)
