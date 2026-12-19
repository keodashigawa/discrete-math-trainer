from lib import *
R=random.Random(137)
def mk(t,d,q,c,ws,e,**k):
    """q,e: (en,ru); options: str or (en,ru)"""
    W=[];key=lambda o:o if isinstance(o,str) else o[0]
    for w in ws:
        if key(w)!=key(c) and key(w) not in [key(x) for x in W]: W.append(w)
    assert len(W)>=3,(q,c,W)
    return dict(t=t,d=d,q=list(q),a=c,w=W[:3],e=[e,e] if isinstance(e,str) else list(e),**k)
TF={True:('True','Истина'),False:('False','Ложь')}
T={True:'T',False:'F'}
def truth(f,p,q,r,steps):
    v=run1(f,p,q,r)
    sub=[(s,run1(s,p,q,r)) for s in steps]
    n=sum(tt(f));ev=dict(p=p,q=q,r=r)
    others=[g for g in ['(p ∧ q) → r','p → (q ∧ ¬r)','(p ∨ q) ∧ r','¬p ∨ (q → r)','(p ⊕ q) → r','p ↔ (q ∨ r)','¬(p ∧ r) ∧ q','(p → q) ∧ (q → r)','¬p ∧ (q ∨ r)','p ∧ ¬q ∧ r','p ∨ (q ∧ r)','¬p ∨ ¬q','(p ∧ r) ∨ q','¬q ∧ (p ∨ r)','p → ¬r','(q ⊕ r) ∧ p','¬p ↔ r','q → (p ∧ r)'] if run1(g,p,q,r)!=v and g!=f]
    R.shuffle(others)
    h=f'p = {T[p]}, q = {T[q]}, r = {T[r]}. '
    good=f
    L=lambda g:f'{g} = {T[run1(g,p,q,r)]}'
    return mk(1,'M',(h+f'Which formula is {"true" if v else "false"}?',h+f'Какая формула {"истинна" if v else "ложна"}?'),good,others[:3],' // '.join([', '.join(f'{s} = {T[x]}' for s,x in sub)]+[L(good)]+[L(o) for o in others[:3]]))
def run1(f,p,q,r):
    i=list(itertools.product([True,False],repeat=3)).index((p,q,r));return tt(f)[i]
def trows(f,en,ru,var='pq'):
    n=sum(run(f,LO,var));N=2**len(var)
    return mk(1,'M',(f'In how many rows of its truth table is {f} true?',f'В скольких строках таблицы истинности формула {f} истинна?'),str(n),[str(N-n),str(n+1),str(n-1),str(n+2),str(N)],(f'The table has 2^{len(var)} = {N} rows. // {en}',f'В таблице 2^{len(var)} = {N} строк. // {ru}'))
# predicates on a finite domain
def quant(D,true,ids):
    S={'a':('∀x ∃y (x + y = 5)',lambda x,y:x+y==5,'AE'),'b':('∃y ∀x (x ≤ y)',lambda x,y:x<=y,'EA'),'c':('∀x ∃y (x < y)',lambda x,y:x<y,'AE'),'d':('∃y ∀x (x + y = 5)',lambda x,y:x+y==5,'EA'),'e':('∀x ∀y (x + y > 2)',lambda x,y:x+y>2,'AA'),'f':('∃x ∀y (x ≤ y)',lambda x,y:x<=y,'EAx'),'g':('∃x ∃y (x + y = 8)',lambda x,y:x+y==8,'EE'),'h':('∀x ∀y (x · y ≥ x)',lambda x,y:x*y>=x,'AA'),'i':('∃y ∀x (x · y = x)',lambda x,y:x*y==x,'EA'),'j':('∀x ∃y (y = x + 1)',lambda x,y:y==x+1,'AE'),'k':('∃x ∃y (x · y = 7)',lambda x,y:x*y==7,'EE'),'l':('∀x ∃y (x · y = 4)',lambda x,y:x*y==4,'AE')}
    def ev(i):
        s,f,k=S[i]
        if k=='AE':
            bad=[x for x in D if not any(f(x,y) for y in D)]
            if bad: return False,f'x = {bad[0]}: no y fits',f'x = {bad[0]}: подходящего y нет'
            return True,*[', '.join(f'x = {x}: y = {[y for y in D if f(x,y)][0]}' for x in D)]*2
        if k in('EA','EAx'):
            g=f if k=='EA' else (lambda a,b:f(b,a));n='y' if k=='EA' else 'x';o='x' if k=='EA' else 'y'
            ok=[y for y in D if all(g(x,y) for x in D)]
            return (True,f'{n} = {ok[0]} works for every {o}',f'{n} = {ok[0]} подходит для всех {o}') if ok else (False,f'no single {n} works for every {o}',f'нет одного {n} для всех {o}')
        P=[(x,y) for x in D for y in D]
        if k=='AA':
            bad=[p for p in P if not f(*p)]
            return (False,'counterexample x = %d, y = %d'%bad[0],'контрпример x = %d, y = %d'%bad[0]) if bad else (True,'all pairs work','подходят все пары')
        ok=[p for p in P if f(*p)]
        return (True,'x = %d, y = %d'%ok[0],'x = %d, y = %d'%ok[0]) if ok else (False,'no pair works','такой пары нет')
    r={i:ev(i) for i in ids};c=[i for i in ids if r[i][0]==true];assert len(c)==1,(ids,r)
    w=[i for i in ids if i!=c[0]];dom=ms(D)
    ln=lambda z:' // '.join(f'{S[i][0]} — {TF[r[i][0]][z].lower()}: {r[i][1+z]}.' for i in c+w)
    return mk(2,'M',(f'The domain of x and y is {dom}. Which statement is {"true" if true else "FALSE"}?',f'Область для x и y: {dom}. Какое утверждение {"истинно" if true else "ЛОЖНО"}?'),S[c[0]][0],[S[i][0] for i in w],(ln(0),ln(1)))
# sets
def setop(expr,A,B,C,N=10,v=0,order=None):
    U=set(range(1,N+1));ns=dict(A=A,B=B,C=C)
    def val(e):
        f=P(e,SO,0,'ABC').ex();return {x for x in U if f({k:x in s for k,s in ns.items()})}
    sub=order or [];c=val(expr)
    near=[e for e in ['A \\ B','(A \\ B) ∩ C^c','A ∩ B','A ∪ C^c','(A ∪ B) \\ C','A △ C','(A ∩ B) ∪ C','A \\ C','B \\ A','(A △ B) \\ C','A ∪ B','B ∩ C^c','(B \\ A) ∪ C']]
    ws=[ms(val(e)) for e in near];R.shuffle(ws)
    cs=[sorted(c)]
    ws=[ms(c^{R.choice(sorted(A|B))})]+ws
    h=f'U = {{1, 2, …, {N}}}, A = {ms(A)}, B = {ms(B)}, C = {ms(C)}. '
    return mk(3,'M',(h+f'Find {expr}, where C^c = U \\ C.',h+f'Найди {expr}, где C^c = U \\ C.') if 'C^c' in expr else (h+f'Find {expr}.',h+f'Найди {expr}.'),ms(c),ws,' // '.join(f'{e} = {ms(val(e))}' for e in sub+[expr]),v=v)
def card(kind,a,b=0):
    if kind=='pow': return mk(3,'E',(f'|A| = {a}. How many elements does P(A) have?',f'|A| = {a}. Сколько элементов в P(A)?'),str(2**a),[str(2**a-1),str(2*a),str(a*a),str(2**(a-1))],(f'|P(A)| = 2^n = 2^{a} = {2**a}. // Each element is either in the subset or not.',f'|P(A)| = 2^n = 2^{a} = {2**a}. // Каждый элемент либо входит в подмножество, либо нет.'))
    if kind=='prod': return mk(3,'E',(f'|A| = {a}, |B| = {b}. What is |A × B|?',f'|A| = {a}, |B| = {b}. Чему равно |A × B|?'),str(a*b),[str(a+b),str(2**a*1 if 2**a!=a*b else 2**b),str(a**b),str(2**(a*b) if a*b<11 else a*b-1)],(f'|A × B| = |A| · |B| = {a} · {b} = {a*b}.',)*2)
    if kind=='powprod': return mk(3,'M',(f'|A| = {a}, |B| = {b}. What is |P(A × B)|?',f'|A| = {a}, |B| = {b}. Чему равно |P(A × B)|?'),f'2^{{{a*b}}}',[f'2^{{{a+b}}}',str(a*b),f'{a*b}^2' if a*b!=8 else '2^{16}',f'2^{{{a}}}'],(f'|A × B| = {a} · {b} = {a*b}. // |P(X)| = 2^{{|X|}}, so the answer is 2^{{{a*b}}}.',f'|A × B| = {a} · {b} = {a*b}. // |P(X)| = 2^{{|X|}}, значит, ответ 2^{{{a*b}}}.'))
    if kind=='nonempty': return mk(3,'M',(f'|A| = {a}. How many nonempty subsets does A have?',f'|A| = {a}. Сколько непустых подмножеств у A?'),str(2**a-1),[str(2**a),str(2**a-2),str(2*a-1),str(2**(a-1))],(f'There are 2^{a} = {2**a} subsets. Remove ∅: {2**a} − 1 = {2**a-1}.',f'Всего подмножеств 2^{a} = {2**a}. Убираем ∅: {2**a} − 1 = {2**a-1}.'))
# functions
def lin(a,b,v='x'):
    s=(v if a==1 else f'{a}{v}') if a else '';return s+(f' + {b}' if b>0 else f' − {-b}' if b<0 else '')
def inv(a,b):
    sg=f'x − {b}' if b>0 else f'x + {-b}';op=f'x + {b}' if b>0 else f'x − {-b}'
    y=sg.replace('x','y')
    return mk(4,'E',(f'f : ℝ → ℝ, f(x) = {lin(a,b)}. Find f^{{−1}}(x).',f'f : ℝ → ℝ, f(x) = {lin(a,b)}. Найди f^{{−1}}(x).'),f'({sg}) / {a}',[f'({op}) / {a}',f'x / {a} {"−" if b>0 else "+"} {abs(b)}',f'1 / ({lin(a,b)})'],(f'y = {lin(a,b)} // {y} = {a}x // x = ({y}) / {a} // Rename y to x: f^{{−1}}(x) = ({sg}) / {a}.',f'y = {lin(a,b)} // {y} = {a}x // x = ({y}) / {a} // Меняем y на x: f^{{−1}}(x) = ({sg}) / {a}.'))
def comp(a,b,c,d):
    r=lin(a*c,a*d+b);return mk(4,'M',(f'f(x) = {lin(a,b)}, g(x) = {lin(c,d)}. Find (f ∘ g)(x).',f'f(x) = {lin(a,b)}, g(x) = {lin(c,d)}. Найди (f ∘ g)(x).'),r,[lin(a*c,c*b+d),lin(a*c,b+d),lin(a+c,b+d),lin(a*c,b*d)],(f'(f ∘ g)(x) = f(g(x)) = {a}({lin(c,d)}) {"+" if b>0 else "−"} {abs(b)} = {r}. // Do g first, then f.',f'(f ∘ g)(x) = f(g(x)) = {a}({lin(c,d)}) {"+" if b>0 else "−"} {abs(b)} = {r}. // Сначала g, потом f.'))
KF={(1,1):('Bijective','Биективна'),(1,0):('One-to-one, but not onto','Инъективна, но не сюръективна'),(0,1):('Onto, but not one-to-one','Сюръективна, но не инъективна'),(0,0):('Neither one-to-one nor onto','Не инъективна и не сюръективна')}
def finf(A,B,im):
    I=len(set(im))==len(im);S=set(im)==set(B);m=', '.join(f'f({a}) = {b}' for a,b in zip(A,im))
    dup=[b for b in B if im.count(b)>1];miss=[b for b in B if b not in im]
    e=((f'{dup[0]} is the image of two elements: not one-to-one.' if dup else 'All images are different: one-to-one.')+' // '+(f'{miss[0]} is not an image: not onto.' if miss else 'Every element of B is an image: onto.'),(f'{dup[0]} — образ двух элементов: не инъективна.' if dup else 'Все образы разные: инъективна.')+' // '+(f'{miss[0]} не является образом: не сюръективна.' if miss else 'Каждый элемент B — образ: сюръективна.'))
    h=f'A = {{{", ".join(map(str,A))}}}, B = {{{", ".join(B)}}}, f : A → B, {m}. '
    return mk(4,'E',(h+'Which statement is true?',h+'Какое утверждение верно?'),KF[(int(I),int(S))],[v for v in KF.values()],e)
# relations
NM=[('reflexive','рефлексивно'),('symmetric','симметрично'),('antisymmetric','антисимметрично'),('transitive','транзитивно')]
def props(r,A=(1,2,3)):
    r=set(r);p=(refl(r,A),sym(r),anti(r),trans(r))
    def name(p,z):
        s=[NM[i][z] for i in range(4) if p[i]];t=', '.join(s);return t[0].upper()+t[1:] if s else ('None of the four','Ни одного из четырёх')[z]
    cand=[q for q in itertools.product([True,False],repeat=4) if q!=p and 1<=sum(q)<=3 and sum(a!=b for a,b in zip(p,q))<=2];R.shuffle(cand)
    cand.sort(key=lambda q:sum(a!=b for a,b in zip(p,q)))
    e=[[],[]]
    m=[a for a in A if (a,a) not in r];s=[(a,b) for a,b in sorted(r) if (b,a) not in r];n=[(a,b) for a,b in sorted(r) if a<b and (b,a) in r];t=[(a,b,d) for a,b in sorted(r) for c,d in sorted(r) if b==c and (a,d) not in r]
    f=lambda x:f'({x[0]}, {x[1]})'
    e[0]+=[f'Reflexive: {"no, ("+str(m[0])+", "+str(m[0])+") is missing" if m else "yes, all (a, a) are present"}.',f'Symmetric: {"no, "+f(s[0])+" is present, "+f(s[0][::-1])+" is not" if s else "yes"}.',f'Antisymmetric: {"no, "+f(n[0])+" and "+f(n[0][::-1])+" are both present" if n else "yes"}.',f'Transitive: {"no, "+f(t[0][:2])+" and "+f(t[0][1:])+" are present, ("+str(t[0][0])+", "+str(t[0][2])+") is not" if t else "yes"}.']
    e[1]+=[f'Рефлексивно: {"нет, нет пары ("+str(m[0])+", "+str(m[0])+")" if m else "да, есть все (a, a)"}.',f'Симметрично: {"нет, "+f(s[0])+" есть, а "+f(s[0][::-1])+" нет" if s else "да"}.',f'Антисимметрично: {"нет, есть и "+f(n[0])+", и "+f(n[0][::-1]) if n else "да"}.',f'Транзитивно: {"нет, "+f(t[0][:2])+" и "+f(t[0][1:])+" есть, а ("+str(t[0][0])+", "+str(t[0][2])+") нет" if t else "да"}.']
    h=f'A = {ms(A)}, R = {pairs(r)}. '
    return mk(5,'M',(h+'Which of the four properties does R have? (reflexive, symmetric, antisymmetric, transitive)',h+'Какие из четырёх свойств есть у R? (рефлексивность, симметричность, антисимметричность, транзитивность)'),(name(p,0),name(p,1)),[(name(q,0),name(q,1)) for q in cand],(' // '.join(e[0]),' // '.join(e[1])))
def pl(r): return '{'+', '.join(f'({a}, {b})' for a,b in sorted(r))+'}'
def compr(r,s):
    f=lambda r,s:{(a,d) for a,b in r for c,d in s if b==c}
    c=f(r,s);w=[c-{sorted(c)[-1]},c|{(1,'w')} if 0 else {(b,a) for a,b in c},c-{sorted(c)[0]},{(a,d) for a,b in r for c2,d in s if b!=c2}]
    st=' // '.join(f'{a} → {b} → {d}: ({a}, {d})' for a,b in sorted(r) for c2,d in sorted(s) if b==c2)
    h=f'R = {pl(r)}, S = {pl(s)}. '
    return mk(5,'M',(h+'Find S ∘ R.',h+'Найди S ∘ R.'),pl(c),[pl(x) for x in w if x],(f'First R, then S: // {st}',f'Сначала R, потом S: // {st}'))
def countr(k,n):
    N=n*n
    if k=='all': return mk(5,'M',(f'|A| = {n}. How many binary relations are there on A?',f'|A| = {n}. Сколько бинарных отношений на A?'),f'2^{{{N}}}',[f'2^{{{2*n}}}' if 2*n!=N else '2^{3}',str(N),f'2^{{{N-n}}}' if N!=4 else '2^{8}',f'{N}^2'],(f'A × A has {n} · {n} = {N} pairs, and every subset is a relation: 2^{{{N}}}.',f'В A × A {n} · {n} = {N} пар, и любое подмножество — отношение: 2^{{{N}}}.'))
    return mk(5,'H',(f'|A| = {n}. How many reflexive relations are there on A?',f'|A| = {n}. Сколько рефлексивных отношений на A?'),f'2^{{{N-n}}}',[f'2^{{{N}}}',f'2^{{{n}}}',str(N-n),f'2^{{{N-1}}}'],(f'{n} diagonal pairs must be present. The other {N} − {n} = {N-n} pairs are free: 2^{{{N-n}}}.',f'{n} диагональные пары обязательны. Остальные {N} − {n} = {N-n} пар свободны: 2^{{{N-n}}}.'))
def matrix(r,n=3):
    r=set(r);M=lambda s:' / '.join(''.join('1' if (i,j) in s else '0' for j in range(1,n+1)) for i in range(1,n+1))
    T_={(b,a) for a,b in r};D=r|{(i,i) for i in range(1,n+1)};C={(i,j) for i in range(1,n+1) for j in range(1,n+1)}-r
    ex=sorted(r)[-1]
    return mk(5,'E',(f'R = {pairs(r)} on {{1, 2, 3}}. Which matrix represents R? (Rows are separated by /.)',f'R = {pairs(r)} на {{1, 2, 3}}. Какая матрица задаёт R? (Строки разделены знаком /.)'),M(r),[M(T_),M(C),M(D),M(r-{ex})],(f'The entry in row i and column j is 1 if (i, j) ∈ R. // For example, ({ex[0]}, {ex[1]}): row {ex[0]}, column {ex[1]}.',f'В строке i и столбце j стоит 1, если (i, j) ∈ R. // Например, ({ex[0]}, {ex[1]}): строка {ex[0]}, столбец {ex[1]}.'))
# equivalence
def ecl(m,a,n):
    c=[x for x in range(1,n+1) if (x-a)%m==0];o=[[x for x in range(1,n+1) if (x-b)%m==0] for b in range(m) if (b-a)%m]
    R.shuffle(o);ws=[ms(c[1:]),ms([x for x in range(1,n+1) if x%a==0] if a>1 else c[:-1])]+[ms(x) for x in o]
    h=(f'On A = {{1, 2, …, {n}}}: a ∼ b if {m} ∣ (a − b). What is the class [{a}]?',f'На A = {{1, 2, …, {n}}}: a ∼ b, если {m} ∣ (a − b). Чему равен класс [{a}]?')
    return mk(6,'E',h,ms(c),ws,(f'The remainder of {a} modulo {m} is {a%m}. // Numbers of A with remainder {a%m}: {ms(c)}.',f'Остаток {a} по модулю {m} равен {a%m}. // Числа из A с остатком {a%m}: {ms(c)}.'))
def epairs(parts):
    z=[len(p) for p in parts];n=sum(x*x for x in z);A=sorted(x for p in parts for x in p)
    h=', '.join(ms(p) for p in parts);s=' + '.join(f'{x}^2' for x in z)
    return mk(6,'M',(f'The partition {{{h}}} of {ms(A)} defines an equivalence relation. How many pairs does it contain?',f'Разбиение {{{h}}} множества {ms(A)} задаёт отношение эквивалентности. Сколько в нём пар?'),str(n),[str(sum(z)),str(sum(z)**2),str(n-sum(z)),str(n+2)],(f'A part with k elements gives k^2 pairs: {s} = {n}. // Pairs (a, a) count too.',f'Часть из k элементов даёт k^2 пар: {s} = {n}. // Пары (a, a) тоже считаются.'))
# posets
def dv(a,b): return b%a==0
def elems(A,k):
    mn=[a for a in A if not any(b!=a and dv(b,a) for b in A)];mx=[a for a in A if not any(b!=a and dv(a,b) for b in A)]
    L=[a for a in A if all(dv(a,b) for b in A)];G=[a for a in A if all(dv(b,a) for b in A)]
    f=lambda s:', '.join(map(str,s));h=f'A = {ms(A)}, ordered by divisibility. ';hr=f'A = {ms(A)}, порядок — делимость. '
    no=('There is none','Его нет')
    e=(f'Minimal (nothing in A divides them): {f(mn)}. Maximal: {f(mx)}. // Least: {f(L) or "none"}. Greatest: {f(G) or "none"}.',f'Минимальные (их никто из A не делит): {f(mn)}. Максимальные: {f(mx)}. // Наименьший: {f(L) or "нет"}. Наибольший: {f(G) or "нет"}.')
    if k=='max': return mk(7,'M',(h+'Find all maximal elements.',hr+'Найди все максимальные элементы.'),f(mx),[f(mn),f([max(A)]),f(sorted(A)[-2:]),f(sorted(set(mx[1:]+mn[:1]))),f(mx[:-1]+[A[1]])],e)
    if k=='min': return mk(7,'M',(h+'Find all minimal elements.',hr+'Найди все минимальные элементы.'),f(mn),[f([min(A)]),f(mx),f(sorted(A)[:len(mn)+1]),f(sorted(mn+mx[:1]))],e)
    S,nm=(L,('least','наименьший')) if k=='least' else (G,('greatest','наибольший'));c=f(S) if S else no
    ws=([no] if S else [])+[f([x]) for x in ([min(A),max(A)] if k=='least' else [max(A),min(A)])+sorted(A)[1:-1]]
    return mk(7,'M',(h+f'What is the {nm[0]} element?',hr+f'Какой элемент {nm[1]}?'),c,ws,e)
def hasse(n):
    D=[d for d in range(1,n+1) if n%d==0];C=[(a,b) for a in D for b in D if a<b and dv(a,b) and not any(a<c<b and dv(a,c) and dv(c,b) for c in D)]
    allp=sum(a<b and dv(a,b) for a in D for b in D)
    return mk(7,'H',(f'How many edges does the Hasse diagram of the divisors of {n} have? D = {ms(D)}',f'Сколько рёбер в диаграмме Хассе для делителей числа {n}? D = {ms(D)}'),str(len(C)),[str(allp),str(len(D)),str(len(C)+1),str(len(C)-1)],(f'Only cover pairs are edges: {", ".join(f"{a}–{b}" for a,b in C)}. // There are {len(C)} of them. All strict pairs would be {allp}.',f'Рёбра — только соседние пары: {", ".join(f"{a}–{b}" for a,b in C)}. // Их {len(C)}. Всех строгих пар было бы {allp}.'))
def bound(n,S,k):
    a,b=S;g=gcd(a,b);l=a*b//g;c=l if k=='sup' else g;D=[d for d in range(1,n+1) if n%d==0]
    nm={'sup':('least upper bound','точная верхняя грань'),'inf':('greatest lower bound','точная нижняя грань')}[k]
    w=[str(g if k=='sup' else l),str(n),'1',str(a*b),str(b),str(a)];w=[x for x in w if x!=str(c)]
    return mk(7,'M',(f'D is the set of divisors of {n}, ordered by divisibility. What is {k} {{{a}, {b}}} ({nm[0]})?',f'D — делители числа {n}, порядок — делимость. Чему равно {k} {{{a}, {b}}} ({nm[1]})?'),str(c),w,(f'Under divisibility {"sup is the lcm" if k=="sup" else "inf is the gcd"}: {"lcm" if k=="sup" else "gcd"}({a}, {b}) = {c}.',f'По делимости {"sup — это НОК (lcm)" if k=="sup" else "inf — это НОД (gcd)"}: {"lcm" if k=="sup" else "gcd"}({a}, {b}) = {c}.'))
# number theory
def euc(a,b):
    s=[]
    while b: s.append((a,b,a//b,a%b));a,b=b,a%b
    return s,a
def eg(a,b):
    if b==0: return a,1,0
    g,x,y=eg(b,a%b);return g,y,x-a//b*y
def qgcd(a,b,k='gcd'):
    s,g=euc(a,b);st=' // '.join(f'{x} = {q} · {y} + {r}' for x,y,q,r in s);l=a*b//g
    if k=='gcd':
        w=[str(x) for x in (g*2,g//2 if g%2==0 and g>2 else g*3,1,s[-1][0] if len(s)>1 else g+1,b-a%b if a%b else 2,g+2) if x!=g]
        return mk(8,'E',(f'Find gcd({a}, {b}) with the Euclidean algorithm.',f'Найди gcd({a}, {b}) алгоритмом Евклида.'),str(g),w,(st+f' // The last nonzero remainder is {g}.',st+f' // Последний ненулевой остаток: {g}.'))
    return mk(8,'M',(f'Find lcm({a}, {b}).',f'Найди lcm({a}, {b}) (НОК).'),str(l),[str(g),str(a*b),str(l*2),str(l//2)],f'gcd({a}, {b}) = {g} // lcm = {a} · {b} / {g} = {l}')
def qinv(a,m):
    i=pow(a,-1,m);g,x,y=eg(a,m);assert (a*x+m*y)==1
    n=lambda z:str(z) if z>=0 else f'(−{-z})'
    s,_=euc(m,a);st=' // '.join(f'{p} = {q} · {r} + {t}' for p,r,q,t in s if t)
    w=[str(v) for v in (m-i,(i+1)%m,a,(i+2)%m,(i-1)%m,(i*2)%m) if v>0 and a*v%m!=1]
    return mk(8,'M',(f'Find the inverse of {a} modulo {m}.',f'Найди обратный к {a} по модулю {m}.'),str(i),w,(f'{st} // Back substitution: 1 = {n(x)} · {a} + {n(y)} · {m}. // So {a}^{{−1}} ≡ {n(x)} ≡ {i}. Check: {a} · {i} = {a*i} = {a*i//m} · {m} + 1.',f'{st} // Обратный ход: 1 = {n(x)} · {a} + {n(y)} · {m}. // Значит, {a}^{{−1}} ≡ {n(x)} ≡ {i}. Проверка: {a} · {i} = {a*i} = {a*i//m} · {m} + 1.'))
def qcong(a,b,m):
    d=gcd(a,m);S=[x for x in range(m) if (a*x-b)%m==0];f=lambda s:'x ≡ '+', '.join(map(str,s))+f' (mod {m})'
    no=('No solutions','Решений нет')
    if not S: return mk(8,'M',(f'Solve {a}x ≡ {b} (mod {m}).',f'Реши {a}x ≡ {b} (mod {m}).'),no,[f([b//d]),f([b//d,b//d+m//d]),f([b%m])],(f'd = gcd({a}, {m}) = {d}. {d} ∤ {b}, so there are no solutions.',f'd = gcd({a}, {m}) = {d}. {d} ∤ {b}, поэтому решений нет.'))
    a1,b1,m1=a//d,b//d,m//d;i=pow(a1,-1,m1)
    o=[(x+1)%m for x in S];w=[f(sorted(o)),f(S[:1]) if d>1 else f([(S[0]+2)%m]),no,f([b%m])]
    if d>1: e=(f'd = gcd({a}, {m}) = {d}, and {d} ∣ {b}: there are {d} solutions modulo {m}. // Divide everything by {d}: {a1}x ≡ {b1} (mod {m1}). // {a1}^{{−1}} ≡ {i}, x ≡ {i} · {b1} = {i*b1} ≡ {i*b1%m1} (mod {m1}). // Modulo {m}: {", ".join(map(str,S))}.',f'd = gcd({a}, {m}) = {d}, и {d} ∣ {b}: решений по модулю {m} ровно {d}. // Делим всё на {d}: {a1}x ≡ {b1} (mod {m1}). // {a1}^{{−1}} ≡ {i}, x ≡ {i} · {b1} = {i*b1} ≡ {i*b1%m1} (mod {m1}). // По модулю {m}: {", ".join(map(str,S))}.')
    else: e=(f'gcd({a}, {m}) = 1: exactly one solution. // {a}^{{−1}} ≡ {i} (mod {m}), because {a} · {i} = {a*i} ≡ 1. // x ≡ {i} · {b} = {i*b} ≡ {S[0]} (mod {m}).',f'gcd({a}, {m}) = 1: решение одно. // {a}^{{−1}} ≡ {i} (mod {m}), потому что {a} · {i} = {a*i} ≡ 1. // x ≡ {i} · {b} = {i*b} ≡ {S[0]} (mod {m}).')
    return mk(8,'M' if d==1 else 'H',(f'Solve {a}x ≡ {b} (mod {m}).',f'Реши {a}x ≡ {b} (mod {m}).'),f(S),w,e)
def phi(n): return sum(gcd(i,n)==1 for i in range(1,n+1))
def qpow(a,n,m):
    pr_=all(m%i for i in range(2,m));ph=phi(m);assert gcd(a,m)==1;q,r=divmod(n,ph);c=pow(a,n,m)
    th=('Fermat','Ферма') if pr_ else ('Euler','Эйлер');w=[str(x) for x in (1,a,(c+1)%m,m-c,(c*a)%m,r,(c+2)%m) if x!=c]
    base=f'{a}^{{{ph}}} ≡ 1 (mod {m})';t=f'{n} = {q} · {ph} + {r}';en=f'{a}^{{{n}}} ≡ {a}^{{{r}}} = {a**r} ≡ {c} (mod {m})'
    k=(f'{m} is prime' if pr_ else f'φ({m}) = {ph}',f'{m} простое' if pr_ else f'φ({m}) = {ph}')
    return mk(8,'M',(f'Find {a}^{{{n}}} mod {m}.',f'Найди {a}^{{{n}}} mod {m}.'),str(c),w,(f'{th[0]}: {k[0]}, so {base}. // {t} // {en}',f'{th[1]}: {k[1]}, поэтому {base}. // {t} // {en}'))
def qmod(a,m):
    q,r=divmod(a,m);n=lambda z:str(z) if z>=0 else f'−{-z}'
    return mk(8,'E',(f'What is the remainder when {n(a)} is divided by {m}?',f'Какой остаток при делении {n(a)} на {m}?'),str(r),[n(-((-a)%m)),str((-a)%m),str((r+1)%m),str(m)],(f'{n(a)} = {m} · ({n(q)}) + {r}, and 0 ≤ {r} < {m}.',f'{n(a)} = {m} · ({n(q)}) + {r}, и 0 ≤ {r} < {m}.'))
def qphi(n,fac):
    c=phi(n);s=''.join(f'(1 − 1/{p})' for p in fac)
    return mk(8,'M',(f'Find φ({n}).',f'Найди φ({n}).'),str(c),[str(n-1),str(c+2),str(n//fac[0]),str(c*2),str(c-1)],(f'The distinct prime divisors are {", ".join(map(str,fac))}. // φ({n}) = {n}{s} = {c}',f'Различные простые делители: {", ".join(map(str,fac))}. // φ({n}) = {n}{s} = {c}'))
def qexpr(a,b,c,m):
    x=(a*b+c)%m;return mk(8,'M',(f'Find ({a} · {b} + {c}) mod {m}.',f'Найди ({a} · {b} + {c}) mod {m}.'),str(x),[str((x+1)%m),str((x+2)%m),str((x+m-1)%m),str((x+3)%m)],(f'{a} ≡ {a%m}, {b} ≡ {b%m}, {c} ≡ {c%m} (mod {m}). // {a%m} · {b%m} + {c%m} = {(a%m)*(b%m)+c%m} ≡ {x} (mod {m}).',)*2)
def qcrt(a,m,b,n):
    x=next(x for x in range(m*n) if x%m==a and x%n==b);i=pow(m,-1,n);t=(b-a)*i%n
    w=[y for y in (x+m,x+n,a*b%(m*n),x-1,x+1) if not(y%m==a and y%n==b)];f=lambda y:f'x ≡ {y%(m*n)} (mod {m*n})'
    return mk(8,'M',(f'Solve the system x ≡ {a} (mod {m}), x ≡ {b} (mod {n}).',f'Реши систему x ≡ {a} (mod {m}), x ≡ {b} (mod {n}).'),f(x),[f'x ≡ {x} (mod {m+n})' if x<m+n else f(x+2)]+[f(y) for y in w],(f'x = {a} + {m}t. // {a} + {m}t ≡ {b} (mod {n}), so t ≡ {t} (mod {n}). // x = {a} + {m} · {t} = {x}, modulus {m} · {n} = {m*n}. // Check: {x} mod {m} = {a}, {x} mod {n} = {b}.',f'x = {a} + {m}t. // {a} + {m}t ≡ {b} (mod {n}), значит, t ≡ {t} (mod {n}). // x = {a} + {m} · {t} = {x}, модуль {m} · {n} = {m*n}. // Проверка: {x} mod {m} = {a}, {x} mod {n} = {b}.'),x=1)
# boolean
def bq(expr,c,ws,e,d='M',k='s'):
    assert beq(expr,c) and not any(beq(expr,w) for w in ws),(expr,[w for w in ws if beq(expr,w)])
    return mk(9,d,(f'Simplify {expr}.',f'Упрости {expr}.'),c,ws,e)
BX=['~x~','x'],['~y~','y'],['~z~','z']
def minterm(i):
    b=[i>>2&1,i>>1&1,i&1];t=lambda s:' · '.join(BX[j][s[j]] for j in range(3));c=t(b)
    assert [bv(c,*[k>>2&1,k>>1&1,k&1]) for k in range(8)]==[k==i for k in range(8)]
    n=[1-x for x in b];s=''.join(map(str,b))
    return mk(9,'M',(f'Variable order x, y, z. Which minterm is equal to 1 only for the input {s}?',f'Порядок переменных x, y, z. Какой минтерм равен 1 только на наборе {s}?'),c,[t(n),' + '.join(BX[j][b[j]] for j in range(3)),t([b[0],b[1],n[2]]),t([n[0],b[1],b[2]])],(f'0 gets a bar, 1 stays without a bar: {s} → {c}.',f'0 получает черту, 1 остаётся без черты: {s} → {c}.'))
def kmap(S,c,ws,en,ru):
    f=[k in S for k in range(8)];assert [bool(v) for v in bt(c)]==f,(S,c);assert not any([bool(v) for v in bt(w)]==f for w in ws)
    return mk(9,'H',(f'Simplify f(x, y, z) = Σm({", ".join(map(str,S))}).',f'Упрости f(x, y, z) = Σm({", ".join(map(str,S))}).'),c,ws,(en,ru))
def adder(x,y,c):
    s=(x+y+c)%2;o=(x+y+c)//2;f=lambda a,b:f's = {a}, c_{{out}} = {b}'
    return mk(9,'E',(f'A full adder has the inputs x = {x}, y = {y}, c_{{in}} = {c}. What are the outputs?',f'На входах полного сумматора x = {x}, y = {y}, c_{{in}} = {c}. Что на выходах?'),f(s,o),[f(a,b) for a in (0,1) for b in (0,1)],(f'{x} + {y} + {c} = {x+y+c} = ({o}{s})_2. // The right bit is s = {s}, the left bit is c_{{out}} = {o}.',f'{x} + {y} + {c} = {x+y+c} = ({o}{s})_2. // Правый бит s = {s}, левый бит c_{{out}} = {o}.'))
def nfun(n): return mk(9,'M',(f'How many Boolean functions of {n} variables are there?',f'Сколько существует булевых функций от {n} переменных?'),str(2**2**n),[str(2**n),str(n**2 if n**2!=2**n else 2*n+1),str(2**(n*2) if n!=2 else 8),str(2**n*2),str((2**n)**2)],(f'There are 2^{n} = {2**n} inputs, and each output is 0 or 1: 2^{{{2**n}}} = {2**2**n}.',f'Наборов 2^{n} = {2**n}, и на каждом значение 0 или 1: 2^{{{2**n}}} = {2**2**n}.'))
# cryptography
def sh(w,f): return ''.join(AL[f(AL.index(c))%26] for c in w)
def caesar(w,k,dec=0):
    s=-k if dec else k;c=sh(w,lambda x:x+s);assert sh(c,lambda x:x-s)==w
    st=' // '.join(f'{a} = {AL.index(a)}: {AL.index(a)} {"−" if dec else "+"} {k} = {str(AL.index(a)+s).replace("-","−")}'+(f' ≡ {(AL.index(a)+s)%26}' if not 0<=AL.index(a)+s<26 else '')+f' → {b}' for a,b in zip(w,c))
    ws=[sh(w,lambda x:x-s),sh(w,lambda x:x+s+1),sh(w,lambda x:x+s-1),c[:-1]+AL[(AL.index(c[-1])+1)%26]]
    q=(f'The word {w} was encrypted with the Caesar cipher, k = {k}. Decrypt it.',f'Слово {w} зашифровано шифром Цезаря, k = {k}. Расшифруй.') if dec else (f'Encrypt {w} with the Caesar cipher, k = {k}.',f'Зашифруй {w} шифром Цезаря, k = {k}.')
    return mk(10,'M' if dec else 'E',q,c,ws,st)
def affine(w,a,b,dec=0):
    i=pow(a,-1,26);N=lambda z:str(z).replace('-','−')
    if not dec:
        c=sh(w,lambda x:a*x+b);st=' // '.join(f'{p} = {AL.index(p)}: {a} · {AL.index(p)} + {b} = {a*AL.index(p)+b} ≡ {(a*AL.index(p)+b)%26} → {q}' for p,q in zip(w,c))
        ws=[sh(w,lambda x:a*(x+b)),sh(w,lambda x:a*x),sh(w,lambda x:a*x+b+1),sh(w,lambda x:a*x-b)]
        return mk(10,'M',(f'Encrypt {w} with the affine cipher E(x) = {a}x + {b} (mod 26).',f'Зашифруй {w} аффинным шифром E(x) = {a}x + {b} (mod 26).'),c,ws,st)
    c=sh(w,lambda x:i*(x-b));assert sh(c,lambda x:a*x+b)==w
    L=lambda z:f'{a}^{{−1}} ≡ {i} (mod 26), '+('because' if z==0 else 'потому что')+f' {a} · {i} = {a*i} = {a*i//26} · 26 + 1. // '+' // '.join(f'{p} = {AL.index(p)}: {i} · ({AL.index(p)} − {b}) = {N(i*(AL.index(p)-b))} ≡ {i*(AL.index(p)-b)%26} → {q}' for p,q in zip(w,c))
    ws=[sh(w,lambda x:a*(x-b)),sh(w,lambda x:i*x-b),sh(w,lambda x:i*(x+b)),sh(w,lambda x:x-b)]
    return mk(10,'H',(f'{w} was encrypted with E(x) = {a}x + {b} (mod 26). Find the plaintext.',f'{w} получено шифром E(x) = {a}x + {b} (mod 26). Найди исходный текст.'),c,ws,(L(0),L(1)))
def findk(p,c):
    k=(AL.index(c)-AL.index(p))%26;a,b=AL.index(p),AL.index(c)
    return mk(10,'M',(f'In a Caesar cipher the letter {p} became {c}. What is the key k?',f'В шифре Цезаря буква {p} превратилась в {c}. Чему равен ключ k?'),str(k),[str(26-k),str(k+1),str(k-1),str(a+b)],(f'k = C − P = {b} − {a} = {str(b-a).replace("-","−")}'+(f' ≡ {k}' if b<a else '')+' (mod 26).',)*2)
B4=lambda v,n=4:format(v,f'0{n}b')
def xor(a,b):
    n=len(a);A,B=int(a,2),int(b,2)
    return mk(10,'E',(f'Find {a} ⊕ {b}.',f'Найди {a} ⊕ {b}.'),B4(A^B,n),[B4(A|B,n),B4(A&B,n),B4((A+B)%2**n,n),B4(~(A^B)%2**n,n)],(f'Equal bits give 0, different bits give 1: {B4(A^B,n)}. There is no carry.',f'Одинаковые биты дают 0, разные — 1: {B4(A^B,n)}. Переноса нет.'))
def feistel(l,r,k):
    a,b,c=int(l,2),int(r,2),int(k,2);F=b^c;n=a^F;f=lambda x,y:f'L_1 = {B4(x)}, R_1 = {B4(y)}'
    h=f'L_0 = {l}, R_0 = {r}, K = {k}, F(R, K) = R ⊕ K. '
    return mk(10,'H',(h+'Find L_1 and R_1 after one Feistel round.',h+'Найди L_1 и R_1 после одного раунда Фейстеля.'),f(b,n),[f(n,b),f(b,F),f(a,n),f(a,F),f(b,a)],(f'L_1 = R_0 = {r} // F = {r} ⊕ {k} = {B4(F)} // R_1 = L_0 ⊕ F = {l} ⊕ {B4(F)} = {B4(n)}',)*2)
def sbox(s):
    r=int(s[0]+s[5],2);c=int(s[1:5],2);f=lambda a,b:(f'row {a}, column {b}',f'строка {a}, столбец {b}')
    return mk(10,'M',(f'Which row and column does the S-box input {s} give?',f'Какую строку и столбец S-блока задаёт вход {s}?'),f(r,c),[f(int(s[:2],2),int(s[2:],2)),f(c%4 if c%4!=r else (r+1)%4,c),f(r,c+1),f(int(s[4:],2),int(s[:4],2)),f((r+2)%4,c)],(f'Row: the first and last bits, {s[0]}{s[5]} = {r}. // Column: the middle bits, {s[1:5]} = {c}.',f'Строка: первый и последний биты, {s[0]}{s[5]} = {r}. // Столбец: средние биты, {s[1:5]} = {c}.'))
# RSA (extra)
def rsad(p,q,e):
    n,f=p*q,(p-1)*(q-1);d=pow(e,-1,f);dn=pow(e,-1,n) if gcd(e,n)==1 else d+2
    return mk(10,'M',(f'RSA: p = {p}, q = {q}, e = {e}. Find the private exponent d.',f'RSA: p = {p}, q = {q}, e = {e}. Найди закрытый показатель d.'),str(d),[str(x) for x in (dn,f-d,d+2,d-2,n-d) if x>1 and e*x%f!=1],(f'φ(n) = ({p} − 1)({q} − 1) = {f} // {e}d ≡ 1 (mod {f}) // {e} · {d} = {e*d} = {e*d//f} · {f} + 1, so d = {d}. // The modulus here is φ(n), not n = {n}.',f'φ(n) = ({p} − 1)({q} − 1) = {f} // {e}d ≡ 1 (mod {f}) // {e} · {d} = {e*d} = {e*d//f} · {f} + 1, значит, d = {d}. // Модуль здесь φ(n), а не n = {n}.'),x=1)
def rsac(p,q,e,m):
    n=p*q;c=pow(m,e,n);f=(p-1)*(q-1)
    return mk(10,'M',(f'RSA: the public key is n = {n}, e = {e}. Encrypt m = {m}.',f'RSA: открытый ключ n = {n}, e = {e}. Зашифруй m = {m}.'),str(c),[str(x) for x in (m*e%n,m**e%f,(c+1)%n,(c+n-2)%n,n-c) if x!=c],f'c = m^e mod n = {m}^{e} mod {n} // {m}^{e} = {m**e} = {m**e//n} · {n} + {c} // c = {c}',x=1)
def rsam(p,q,e,m):
    n=p*q;f=(p-1)*(q-1);d=pow(e,-1,f);c=pow(m,e,n);assert pow(c,d,n)==m
    return mk(10,'H',(f'RSA: n = {n}, d = {d}. Decrypt c = {c}.',f'RSA: n = {n}, d = {d}. Расшифруй c = {c}.'),str(m),[str(x) for x in (c*d%n,(m+1)%n,(m+3)%n,n-m) if x!=m],(f'm = c^d mod n = {c}^{d} mod {n} // '+' // '.join(f'{c}^{{{j}}} ≡ {pow(c,j,n)}' for j in [2**i for i in range(d.bit_length())])+f' // {d} = {" + ".join(str(2**i) for i in reversed(range(d.bit_length())) if d>>i&1)}, '+f'm ≡ {" · ".join(str(pow(c,2**i,n)) for i in reversed(range(d.bit_length())) if d>>i&1)} ≡ {m} (mod {n})',)*2,x=1)
def rsae(p,q):
    f=(p-1)*(q-1);good=[e for e in range(3,f) if gcd(e,f)==1][1];bad=[e for e in range(3,f) if gcd(e,f)>1 and e%2][:1]+[4,6,f//2,10]
    return mk(10,'M',(f'RSA: p = {p}, q = {q}. Which e may be chosen?',f'RSA: p = {p}, q = {q}. Какое e можно выбрать?'),str(good),[str(x) for x in bad if gcd(x,f)>1],(f'φ(n) = {f}. We need gcd(e, {f}) = 1, and only {good} fits.',f'φ(n) = {f}. Нужно gcd(e, {f}) = 1, подходит только {good}.'),x=1)
