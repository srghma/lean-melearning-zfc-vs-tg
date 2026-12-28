# CardOrdReal: the structures in mathematical notation

Each section states what the Lean code defines. $\mathcal{U}_u$ denotes `Type u`. Intended meanings (ordinal values, ranges such as $\alpha<\Gamma_0$, limits of sequences) are standard mathematical readings and are not proved in Lean unless marked **Proved**.

---

## 1. Cardinals

### 1.1 Cardinals as a quotient (`Cardinals/MiniMathlib`)

```math
\alpha \approx \beta \iff \exists\, e:\alpha \xrightarrow{\ \sim\ } \beta, \qquad \mathsf{Card}_u := \mathcal{U}_u/\!\approx\ :\ \mathcal{U}_{u+1}, \qquad \#\alpha := [\alpha]
```

```math
0=\#\varnothing,\quad 1=\#\mathbf{1},\quad 2=\#\mathsf{Bool},\quad \aleph_0=\#\mathbb{N}
```

```math
\#\alpha+\#\beta=\#(\alpha\sqcup\beta),\qquad \#\alpha\cdot\#\beta=\#(\alpha\times\beta),\qquad \#\alpha^{\#\beta}=\#(\beta\to\alpha)
```

```math
\sum_{i:\iota} f(i)=\#\Big(\Sigma_{i:\iota} f(i)\Big),\qquad \prod_{i:\iota} f(i)=\#\Big(\Pi_{i:\iota} f(i)\Big)
```

```math
\#\alpha\le\#\beta \iff \exists f:\alpha\hookrightarrow\beta,\qquad a<b \iff a\le b \wedge \neg(b\le a)
```

```math
\mathrm{lift}_v:\mathsf{Card}_u\to\mathsf{Card}_{\max(u,v)},\qquad \#\alpha\mapsto\#(\mathrm{ULift}_v\,\alpha)
```

**Proved:** commutativity of $+$ and $\cdot$, $a+0=0+a=a$, and Cantor's theorem: there is no surjection $\alpha\twoheadrightarrow(\alpha\to\mathsf{Prop})$.

### 1.2 Finite cardinality (`Cardinals/FiniteCardinality`)

```math
\mathrm{HasCard}(\alpha,n) \iff \exists\, e:\alpha\simeq\mathrm{Fin}\,n
```

- Pigeonhole: $f:\mathrm{Fin}\,m\hookrightarrow\mathrm{Fin}\,n \Rightarrow m\le n$.
- Uniqueness: $\mathrm{HasCard}(\alpha,m)\wedge\mathrm{HasCard}(\alpha,n)\Rightarrow m=n$.
- Sum: $\mathrm{HasCard}(\alpha,m)\wedge\mathrm{HasCard}(\beta,n)\Rightarrow\mathrm{HasCard}(\alpha\sqcup\beta,m+n)$.

### 1.3 Large cardinals (`Cardinals/LargeCardinals`)

A model is $M=(V,\in)$. Formulas are built from

```math
\varphi ::= x_i=x_j \mid x_i\in x_j \mid \neg\varphi \mid \varphi\wedge\varphi \mid \exists x\,\varphi
```

A nontrivial elementary embedding on a domain $D\subseteq V$ is a map $j:V\to V$ with $j[D]\subseteq D$ such that

```math
\forall\varphi\ \forall\bar{a}\in D^n:\ (D,\in)\models\varphi(j\bar{a}) \iff (D,\in)\models\varphi(\bar{a}), \qquad \exists x\in D:\ j(x)\ne x
```

$\mathrm{Ord}(\alpha)$: $\alpha$ is transitive, $\in$ is a strict linear order on its elements, and each element is $\in$-accessible.

```math
\mathrm{crit}(j)=\kappa \iff \kappa\in D \wedge \mathrm{Ord}(\kappa)\wedge j(\kappa)\ne\kappa\wedge\forall\alpha\in\kappa,\ j(\alpha)=\alpha
```

```math
\mathrm{Reinhardt}(M)\iff\exists\, j:V\prec V\ \exists\kappa,\ \mathrm{crit}(j)=\kappa
```

```math
\mathrm{Berkeley}(\delta)\iff\mathrm{Ord}(\delta)\wedge\forall T\ni\delta\ \text{transitive}\ \forall\alpha\in\delta\ \exists\, j:T\prec T,\ \alpha\in\mathrm{crit}(j)\in\delta
```

Here $j$ is an external map. This matches the set-theoretic notion when $M$ has full replacement.

**Kunen (stated, not proved).** $\mathsf{ZFC}$ is not formalised: it stands for the predicate parameter `SatisfiesZFC`.

```math
\mathsf{ZFC}(M)\wedge\mathrm{FullReplacement}(M)\Rightarrow\neg\,\mathrm{Reinhardt}(M)
```

```math
\mathrm{FullReplacement}(M)\iff\forall F:V\to V\ \forall a\ \exists b\ \forall y\,\big(y\in b\leftrightarrow\exists x\in a,\ F(x)=y\big)
```

---

## 2. Ordinals

### 2.1 Order types (`Ordinals/MiniMathlib`)

```math
\mathrm{WellOrder}_u=\{(\alpha,\prec)\ :\ \prec \text{ irreflexive, transitive, trichotomous, well-founded}\}
```

```math
\mathsf{Ord}_u := \mathrm{WellOrder}_u/\cong
```

```math
0=\mathrm{ot}(\varnothing),\quad 1=\mathrm{ot}(\mathbf{1}),\quad \omega=\mathrm{ot}(\mathbb{N},<),\quad \mathrm{succ}(a)=a+1
```

$a+b$ is the order type of $\alpha\sqcup\beta$ with every element of $\alpha$ below every element of $\beta$.

```math
a\le b\iff\exists f:\alpha\to\beta \text{ order-preserving and reflecting, with downward-closed range}
```

**Proved:** $a+0=0+a=a$ and $1+\omega=\omega$.

### 2.2 Tree ordinals (`Ordinals/Inductive`)

The constructor (named `sup` in Lean) is a strict supremum, written $\mathrm{ssup}$ here:

```math
\mathrm{ssup}:\prod_{\iota:\mathcal{U}_u}(\iota\to\mathrm{POrd})\to\mathrm{POrd},\qquad \mathrm{ssup}_{i}f_i \text{ denotes the ordinal } \sup_i(f_i+1)
```

```math
\mathrm{ssup}_{i\in I} f_i\le\mathrm{ssup}_{j\in J}g_j\iff\forall i\,\exists j,\ f_i\le g_j \qquad a<\mathrm{ssup}_j g_j\iff\exists j,\ a\le g_j
```

```math
0=\mathrm{ssup}\,\varnothing,\quad \mathrm{succ}(a)=\mathrm{ssup}\{a\},\quad \omega=\mathrm{ssup}_{n\in\mathbb{N}}\,n
```

```math
a+\mathrm{ssup}_{i\in I}f_i=\mathrm{ssup}\big(\{a_k\}_{k}\cup\{a+f_i\}_{i\in I}\big)\quad\text{where } a=\mathrm{ssup}_k a_k
```

```math
\mathsf{Ord}_u=\mathrm{POrd}/(a\le b\wedge b\le a)
```

### 2.3 Brouwer ordinals (`Ordinals/BrouwerOrdinal`)

```math
\mathcal{O} ::= 0 \mid \mathrm{S}(a)\mid\lim f\quad(f:\mathbb{N}\to\mathcal{O})
```

| Operation | $b=0$ | $b=\mathrm{S}(c)$ | $b=\lim f$ |
|---|---|---|---|
| $a+b$ | $a$ | $\mathrm{S}(a+c)$ | $\lim_n (a+f_n)$ |
| $a\cdot b$ | $0$ | $a\cdot c+a$ | $\lim_n (a\cdot f_n)$ |
| $a^b$ | $1$ | $a^c\cdot a$ | $\lim_n a^{f_n}$ |

The power table gives the usual result for $a\ge1$.

```math
\frac{}{0\le b}\qquad\frac{a\le b}{\mathrm{S}a\le\mathrm{S}b}\qquad\frac{\mathrm{S}a\le f_n}{\mathrm{S}a\le\lim f}\qquad\frac{\forall n,\ f_n\le b}{\lim f\le b}\qquad a<b\iff \mathrm{S}a\le b
```

```math
\varepsilon_0=\lim(\omega,\ \omega^\omega,\ \omega^{\omega^\omega},\dots)
```

### 2.4 Cantor normal form (`Ordinals/Cantor`)

```math
\alpha=0\ \mid\ \omega^{e}\cdot n+t,\qquad n>0,\quad t<\omega^e
```

Terms are compared lexicographically on $(e,n,t)$, with $0$ least. For $a=\omega^{e_1}n_1+t_1$ and $b=\omega^{e_2}n_2+t_2$:

```math
a+b=\begin{cases}b & e_1<e_2\\ \omega^{e_1}(n_1+n_2)+t_2 & e_1=e_2\\ \omega^{e_1}n_1+(t_1+b) & e_1>e_2\end{cases}
```

and $0+b=b$, $a+0=a$. Range: all $\alpha<\varepsilon_0$.

### 2.5 Veblen notation (`Ordinals/VeblenOrdinal`)

```math
\alpha=0\ \mid\ \varphi(a,b)\cdot n+c,\qquad n>0,\quad b<\varphi(a,b),\quad c<\varphi(a,b)
```

```math
\varphi(0,b)=\omega^b,\quad\varphi(1,b)=\varepsilon_b,\quad\varphi(2,b)=\zeta_b
```

```math
\varphi(a_1,b_1)\lessgtr\varphi(a_2,b_2)\ \text{ is decided by }\ \begin{cases}b_1\lessgtr b_2 & a_1=a_2\\ b_1\lessgtr\varphi(a_2,b_2) & a_1<a_2\\ \varphi(a_1,b_1)\lessgtr b_2 & a_1>a_2\end{cases}
```

Ties are broken by $n$, then $c$. Addition follows the pattern of §2.4 with $\varphi(a,b)$ in place of $\omega^e$. Range: all $\alpha<\Gamma_0$.

### 2.6 Buchholz notation (`Ordinals/BuchholzOrdinal`)

```math
\alpha = 0 \mid \psi_v(b)+t,\qquad v\in\mathbb{N}
```

```math
1=\psi_0(0),\quad\omega=\psi_0(1),\quad\Omega_{n+1}=\psi_{n+1}(0),\quad\varepsilon_0=\psi_0(\Omega_1)
```

Principal terms are ordered lexicographically on $(v,b)$, then by the tail $t$. In a sum, a smaller left summand is absorbed by a larger right one.

The coefficient sets are

```math
G_u(0)=\varnothing,\qquad G_u(\psi_v(b)+t)=G_u(t)\cup\begin{cases}\{b\}\cup G_u(b)&u\le v\\ \varnothing&v<u\end{cases}
```

and $\psi_v(b)+t$ is in normal form iff $b,t$ are, $G_v(b)<b$, and the leading term of $t$ is at most $\psi_v(b)$.

### 2.7 Bashicu matrices (`Ordinals/BMSOrdinal`)

A matrix is a list of columns $M=C_0C_1\cdots C_{k-1}$.

```math
P_0(i)=\max\{j<i: M_{j,0}<M_{i,0}\}
```

```math
P_{r+1}(i)=\text{first } j \text{ in } P_r(i),\,P_r^2(i),\dots\ \text{ with } M_{j,r+1}<M_{i,r+1}
```

**1-row expansion only.** Write $M=X\,c$, where $c$ is the last column:

```math
M[n]=\begin{cases}\varnothing & M=\varnothing\\ X & c_0=0 \text{ or } c \text{ has no parent}\\ G\,B^{n} & \text{otherwise}\end{cases}
```

Here $X=G\,B$ and $B$ begins at column $P_0(c)$. Multi-row expansion is not implemented.

---

## 3. Reals and ordered fields

### 3.1 Cauchy reals (`Reals/MiniMathlib`)

```math
\mathcal{C}=\{f:\mathbb{N}\to\mathbb{Q}\ :\ \forall\varepsilon>0\,\exists N\,\forall n\ge N,\ \lvert f_n-f_N\rvert<\varepsilon\}
```

```math
f\sim g\iff\lim_{n}(f_n-g_n)=0,\qquad\mathbb{R}=\mathcal{C}/\!\sim
```

```math
[f]+[g]=[f+g],\qquad-[f]=[-f]
```

```math
\mathrm{Pos}[f]\iff\exists\varepsilon>0\,\exists N\,\forall n\ge N,\ f_n>\varepsilon,\qquad x<y\iff\mathrm{Pos}(y-x),\qquad x\le y\iff\neg\,\mathrm{Pos}(x-y)
```

Multiplication is not implemented.

### 3.2 Dedekind cuts (`Reals/Dedekind`)

A real is a set $L\subseteq\mathbb{Q}$ that is nonempty, proper, downward closed and has no maximum.

```math
\hat{r}=\{p: p<r\},\qquad x\le y\iff L_x\subseteq L_y,\qquad x<y\iff\exists q\in L_y\setminus L_x
```

```math
L_{x+y}=\{p+q: p\in L_x,\ q\in L_y\},\qquad L_{\sup S}=\bigcup_{x\in S}L_x
```

where $S$ is nonempty and bounded above. Negation and multiplication are not implemented.

### 3.3 Regular sequences (`Reals/Computable`)

```math
x:\mathbb{N}\to\mathbb{Q},\qquad n\le m\Rightarrow\lvert x_n-x_m\rvert\le 2^{-n}
```

```math
(-x)_n=-x_n,\qquad(x+y)_n=x_{n+1}+y_{n+1},\qquad x\equiv y\iff\forall n,\ \lvert x_n-y_n\rvert\le 2^{1-n}
```

The file also iterates $r_0=1,\ r_{n+1}=\tfrac{1}{2}(r_n+2/r_n)$ in $\mathbb{Q}$.

### 3.4 Regular sequences with LPO (`Reals/LPOReal`)

```math
\mathsf{LPO}:\ \forall f:\mathbb{N}\to\mathsf{Bool},\ (\exists n,\ f_n=\top)\vee(\forall n,\ f_n=\bot)
```

```math
\mathrm{Apart}_n(x)\iff\lvert x_{n+1}\rvert>\frac{1}{n+1}
```

```math
\mathsf{LPO}\Rightarrow\big(\forall n,\neg\mathrm{Apart}_n(x)\big)\vee\big(\exists n,\ \mathrm{Apart}_n(x)\big)
```

In the second case, Lean splits on whether $x_{n+1}<0$. That this is the sign of the limit follows from regularity, but is not proved in the file.

### 3.5 Binary cuts (`Reals/BinNatReal`)

```math
\mathbb{P} ::= 1 \mid 2p \mid 2p+1,\qquad \mathbb{F}=\mathbb{P}\times\mathbb{P}\ \ (a/b)
```

```math
\frac{a}{b}\le\frac{c}{d}\iff ad\le cb,\qquad\frac{a}{b}+\frac{c}{d}=\frac{ad+cb}{bd}
```

`HReal` is a proper lower set $L\subseteq\mathbb{F}$ with no maximum (it may be empty, giving $0$). A signed real is a pair $(p,n)$, read as $p-n$:

```math
(p_1,n_1)\approx_{\oplus}(p_2,n_2)\iff p_1\oplus n_2=p_2\oplus n_1,\qquad-(p,n)=(n,p)
```

The addition $\oplus$ on `HReal` is a parameter and is not implemented.

### 3.6 Eudoxus reals (`Reals/EudoxusReal`)

```math
f:\mathbb{Z}\to\mathbb{Z},\qquad\exists C\,\forall m,n,\ \lvert f(m+n)-f(m)-f(n)\rvert\le C
```

```math
f\sim g\iff\sup_n\lvert f(n)-g(n)\rvert<\infty,\qquad\mathbb{R}_E=\{\text{almost homomorphisms}\}/\!\sim
```

```math
(f+g)(n)=f(n)+g(n),\quad(-f)(n)=-f(n),\quad(f\cdot g)(n)=f(g(n))
```

```math
f\le g\iff\exists C\ge0\,\forall n\ge0,\ f(n)-g(n)\le C
```

Addition and order are defined on the quotient. Negation and multiplication are defined on representatives only.

### 3.7 Signed digits (`Reals/SignedDigitReal`)

Lean defines the partial sums $S_n$ and $\equiv$; the value $\mathrm{val}$ is only the intended meaning.

```math
d:\mathbb{N}\to\{-1,0,1\},\qquad\mathrm{val}(d)=\sum_{k\ge0}\frac{d_k}{2^{k+1}}\in[-1,1]
```

```math
S_n(d)=\sum_{k<n}\frac{d_k}{2^{k+1}},\qquad d\equiv e\iff\forall n,\ \lvert S_n(d)-S_n(e)\rvert\le 2^{1-n},\qquad(-d)_k=-d_k
```

### 3.8 Real closed fields (`Reals/RealClosedField`)

A totally ordered field $K$ such that:

```math
\forall a\ge0\ \exists y,\ y^2=a
```

```math
\forall c_0,\dots,c_{d-1}\ (d \text{ odd})\ \exists r,\ r^d+c_{d-1}r^{d-1}+\dots+c_0=0
```

**Proved:** $a^2\ge0$.

---

## 4. Surreal numbers (`Surreal`)

```math
x=\{x^L\mid x^R\},\quad\text{with option families indexed by types in }\mathcal{U}_u
```

```math
x\le y\iff\big(\forall x^L,\ \neg(y\le x^L)\big)\wedge\big(\forall y^R,\ \neg(y^R\le x)\big)
```

```math
x<y\iff x\le y\wedge\neg(y\le x),\qquad x\equiv y\iff x\le y\wedge y\le x
```

```math
\mathrm{Numeric}(x)\iff\big(\forall x^L,x^R:\ x^L<x^R\big)\wedge\text{every option is numeric}
```

```math
-x=\{-x^R\mid-x^L\}
```

```math
0=\{\mid\},\quad 1=\{0\mid\},\quad -1=\{\mid0\},\quad\tfrac{1}{2}=\{0\mid1\}
```

```math
\omega=\{0,1,2,\dots\mid\},\qquad\varepsilon=\{0\mid1,\tfrac{1}{2},\tfrac{1}{4},\dots\}
```

Addition and multiplication are not implemented.
