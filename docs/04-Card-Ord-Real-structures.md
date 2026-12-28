# 🧮 CardOrdReal: the structures in mathematical notation

Each section states what the Lean code defines. $\mathcal{U}_u$ denotes `Type u`. Intended meanings (ordinal values, ranges such as $\alpha<\Gamma_0$, limits of sequences) are standard mathematical readings and are not proved in Lean unless marked **Proved**.

---

## 🔢 1. Cardinals

### 1.1 Cardinals as a quotient (`Cardinals/MiniMathlib`)

```math
\alpha \approx \beta \iff \exists\, e:\alpha \xrightarrow{\ \sim\ } \beta, \qquad \mathsf{Card}_u := \mathcal{U}_u/\!\approx\ :\ \mathcal{U}_{u+1}, \qquad \#\alpha := [\alpha]
```
> 💡 **Meaning:** Two types have the same "size" ($\alpha \approx \beta$) if there is a bijection between them. Cardinals at universe level $u$ are equivalence classes of types in $`\mathcal{U}_u`$, which live one universe higher ($`\mathcal{U}_{u+1}`$). $`\#\alpha`$ denotes the cardinality of $\alpha$.

```math
0=\#\varnothing,\quad 1=\#\mathbf{1},\quad 2=\#\mathsf{Bool},\quad \aleph_0=\#\mathbb{N}
```
> 💡 **Meaning:** The empty type has size $0$, the unit type $\mathbf{1}$ has size $1$, `Bool` has size $2$, and the natural numbers $\mathbb{N}$ define the first infinite cardinal $\aleph_0$.

```math
\#\alpha+\#\beta=\#(\alpha\sqcup\beta),\qquad \#\alpha\cdot\#\beta=\#(\alpha\times\beta),\qquad \#\alpha^{\#\beta}=\#(\beta\to\alpha)
```

> 💡 **Meaning:** Cardinal arithmetic lifts type constructors: addition is disjoint union ($\sqcup$), multiplication is Cartesian product ($\times$), and exponentiation $`\#\alpha^{\#\beta}`$ is the type of functions from $\beta$ to $\alpha$.

```math
\sum_{i:\iota} f(i)=\#\Big(\Sigma_{i:\iota} f(i)\Big),\qquad \prod_{i:\iota} f(i)=\#\Big(\Pi_{i:\iota} f(i)\Big)
```
> 💡 **Meaning:** Generalizes finite sums and products to arbitrary index types $\iota$: a cardinal sum is the size of a dependent pair type ($\Sigma$), and a cardinal product is the size of a dependent function type ($\Pi$).

```math
\#\alpha\le\#\beta \iff \exists f:\alpha\hookrightarrow\beta,\qquad a<b \iff a\le b \wedge \neg(b\le a)
```
> 💡 **Meaning:** One cardinal is $\le$ another if there is an injection from a representative of the first into the second. Strict inequality means $\le$ holds in one direction but not the reverse.

```math
\mathrm{lift}_v:\mathsf{Card}_u\to\mathsf{Card}_{\max(u,v)},\qquad \#\alpha\mapsto\#(\mathrm{ULift}_v\,\alpha)
```
> 💡 **Meaning:** Because Lean stratifies types into universes, `lift` moves a cardinal into a higher universe without changing its size, allowing cardinals from different universes to be compared.

✅ **Proved:** commutativity of $+$ and $\cdot$, $a+0=0+a=a$, and Cantor's theorem: there is no surjection $\alpha\twoheadrightarrow(\alpha\to\mathsf{Prop})$.

### 1.2 Finite cardinality (`Cardinals/FiniteCardinality`)

```math
\mathrm{HasCard}(\alpha,n) \iff \exists\, e:\alpha\simeq\mathrm{Fin}\,n
```
> 💡 **Meaning:** A type $\alpha$ has finite cardinality $n$ if it is in bijection with $\mathrm{Fin}\,n = \{0, 1, \dots, n-1\}$.

- 🕳️ **Pigeonhole:** $f:\mathrm{Fin}\,m\hookrightarrow\mathrm{Fin}\,n \Rightarrow m\le n$. *(You cannot injectively fit $m$ pigeons into $n$ holes unless $m \le n$.)*
- 🆔 **Uniqueness:** $\mathrm{HasCard}(\alpha,m)\wedge\mathrm{HasCard}(\alpha,n)\Rightarrow m=n$. *(A finite type has at most one natural-number size.)*
- ➕ **Sum:** $\mathrm{HasCard}(\alpha,m)\wedge\mathrm{HasCard}(\beta,n)\Rightarrow\mathrm{HasCard}(\alpha\sqcup\beta,m+n)$. *(Disjoint union adds finite sizes.)*

### 1.3 Large cardinals (`Cardinals/LargeCardinals`)

A model is $M=(V,\in)$. Formulas are built from

```math
\varphi ::= x_i=x_j \mid x_i\in x_j \mid \neg\varphi \mid \varphi\wedge\varphi \mid \exists x\,\varphi
```
> 💡 **Meaning:** The syntax of first-order logic in the language of set theory, with equality ($=$), membership ($\in$), negation, conjunction, and existential quantification. (Other connectives like $\vee, \to, \forall$ are definable from these.)

A nontrivial elementary embedding on a domain $D\subseteq V$ is a map $j:V\to V$ with $j[D]\subseteq D$ such that

```math
\forall\varphi\ \forall\bar{a}\in D^n:\ (D,\in)\models\varphi(j\bar{a}) \iff (D,\in)\models\varphi(\bar{a}), \qquad \exists x\in D:\ j(x)\ne x
```
> 💡 **Meaning:** The map $j$ preserves the truth of *all* first-order formulas (elementarity) while still moving at least one element of $D$ (nontriviality).

$\mathrm{Ord}(\alpha)$: $\alpha$ is transitive, $\in$ is a strict linear order on its elements, and each element is $\in$-accessible.
> 💡 **Meaning:** The von Neumann definition of an ordinal: every element of $\alpha$ is also a subset of $\alpha$, $\in$ totally orders its elements, and there are no infinite descending $\in$-chains.

```math
\mathrm{crit}(j)=\kappa \iff \kappa\in D \wedge \mathrm{Ord}(\kappa)\wedge j(\kappa)\ne\kappa\wedge\forall\alpha\in\kappa,\ j(\alpha)=\alpha
```
> 💡 **Meaning:** The *critical point* $\kappa$ is the smallest ordinal moved by $j$: it fixes every ordinal below $\kappa$, but changes $\kappa$ itself.

```math
\mathrm{Reinhardt}(M)\iff\exists\, j:V\prec V\ \exists\kappa,\ \mathrm{crit}(j)=\kappa
```
> 💡 **Meaning:** $M$ satisfies a Reinhardt cardinal axiom if there is a nontrivial elementary embedding of the *entire* universe $V$ into itself with a critical point $\kappa$.

```math
\mathrm{Berkeley}(\delta)\iff\mathrm{Ord}(\delta)\wedge\forall T\ni\delta\ \text{transitive}\ \forall\alpha\in\delta\ \exists\, j:T\prec T,\ \alpha\in\mathrm{crit}(j)\in\delta
```
> 💡 **Meaning:** An ordinal $\delta$ is Berkeley if, for every transitive set $T$ containing $\delta$, there are elementary embeddings $j:T\prec T$ whose critical points occur arbitrarily high below $\delta$. This is even stronger than a Reinhardt cardinal.

Here $j$ is an external map. This matches the set-theoretic notion when $M$ has full replacement.

⚠️ **Kunen (stated, not proved).** $\mathsf{ZFC}$ is not formalised: it stands for the predicate parameter `SatisfiesZFC`.

```math
\mathsf{ZFC}(M)\wedge\mathrm{FullReplacement}(M)\Rightarrow\neg\,\mathrm{Reinhardt}(M)
```
> 💡 **Meaning:** Kunen's inconsistency theorem: under $\mathsf{ZFC}$ (specifically with full replacement, which rules out proper-class embeddings escaping the model), no Reinhardt cardinal can exist.

```math
\mathrm{FullReplacement}(M)\iff\forall F:V\to V\ \forall a\ \exists b\ \forall y\,\big(y\in b\leftrightarrow\exists x\in a,\ F(x)=y\big)
```
> 💡 **Meaning:** Every external class function $F:V\to V$ maps every set $a$ to a set $b = F[a]$ inside the model.

---

## ♾️ 2. Ordinals

### 2.1 Order types (`Ordinals/MiniMathlib`)

```math
\mathrm{WellOrder}_u=\{(\alpha,\prec)\ :\ \prec \text{ irreflexive, transitive, trichotomous, well-founded}\}
```
> 💡 **Meaning:** A well-order is a type $\alpha$ equipped with a strict total order $\prec$ that has no infinite descending chains (every nonempty subset has a least element).

```math
\mathsf{Ord}_u := \mathrm{WellOrder}_u/\cong
```
> 💡 **Meaning:** Ordinals are isomorphism classes (order types) of well-orders: two well-orders represent the same ordinal iff there is an order-preserving bijection between them.

```math
0=\mathrm{ot}(\varnothing),\quad 1=\mathrm{ot}(\mathbf{1}),\quad \omega=\mathrm{ot}(\mathbb{N},<),\quad \mathrm{succ}(a)=a+1
```
> 💡 **Meaning:** The basic ordinals: $0$ is the empty order, $1$ is a singleton, $\omega$ is the order type of the natural numbers, and the successor adds a single new top element.

$a+b$ is the order type of $\alpha\sqcup\beta$ with every element of $\alpha$ below every element of $\beta$.
> 💡 **Meaning:** Ordinal addition concatenates two well-orders end to end. Because order matters, it is **not** commutative: $1+\omega=\omega \ne \omega+1$.

```math
a\le b\iff\exists f:\alpha\to\beta \text{ order-preserving and reflecting, with downward-closed range}
```
> 💡 **Meaning:** $a \le b$ iff $\alpha$ is isomorphic to an *initial segment* of $\beta$ (if $y \in \mathrm{range}(f)$ and $z \prec y$, then $z \in \mathrm{range}(f)$).

✅ **Proved:** $a+0=0+a=a$ and $1+\omega=\omega$.

### 2.2 Tree ordinals (`Ordinals/Inductive`)

The constructor (named `sup` in Lean) is a strict supremum, written $\mathrm{ssup}$ here:

```math
\mathrm{ssup}:\prod_{\iota:\mathcal{U}_u}(\iota\to\mathrm{POrd})\to\mathrm{POrd},\qquad \mathrm{ssup}_{i}f_i \text{ denotes the ordinal } \sup_i(f_i+1)
```
> 💡 **Meaning:** A pre-ordinal is inductively built as a well-founded branching tree. `ssup` returns the smallest ordinal *strictly greater* than every $f_i$ (equivalently, $\sup_i (f_i + 1)$).

```math
\mathrm{ssup}_{i\in I} f_i\le\mathrm{ssup}_{j\in J}g_j\iff\forall i\,\exists j,\ f_i\le g_j \qquad a<\mathrm{ssup}_j g_j\iff\exists j,\ a\le g_j
```
> 💡 **Meaning:** Because $\mathrm{ssup}_j g_j$ is strictly above every $g_j$, an ordinal $a$ is strictly below it iff $a \le g_j$ for some branch $j$. Therefore one tree is $\le$ another iff every branch of the left is $\le$ some branch of the right.

```math
0=\mathrm{ssup}\,\varnothing,\quad \mathrm{succ}(a)=\mathrm{ssup}\{a\},\quad \omega=\mathrm{ssup}_{n\in\mathbb{N}}\,n
```
> 💡 **Meaning:** With no branches we get $0$; with one branch $a$ we get $a+1$; with branches for every natural number $n$ we get $\sup_n(n+1) = \omega$.

```math
a+\mathrm{ssup}_{i\in I}f_i=\mathrm{ssup}\big(\{a_k\}_{k}\cup\{a+f_i\}_{i\in I}\big)\quad\text{where } a=\mathrm{ssup}_k a_k
```
> 💡 **Meaning:** Recursively shifts every branch $f_i$ of the right operand up by $a$, while keeping $a$'s own branches $\{a_k\}$ so that $a + 0 = a$.

```math
\mathsf{Ord}_u=\mathrm{POrd}/(a\le b\wedge b\le a)
```
> 💡 **Meaning:** Different trees can denote the same ordinal (e.g. different cofinal sequences for $\omega$), so $\mathsf{Ord}_u$ quotients pre-ordinals by mutual inequality ($\le$ and $\ge$).

### 2.3 Brouwer ordinals (`Ordinals/BrouwerOrdinal`)

```math
\mathcal{O} ::= 0 \mid \mathrm{S}(a)\mid\lim f\quad(f:\mathbb{N}\to\mathcal{O})
```
> 💡 **Meaning:** Countable ordinal notations built from zero, successor $\mathrm{S}(a)$, and countable limits $\lim f$ of $\mathbb{N}$-indexed sequences (Kleene's ordinal notation tree).

| Operation | $b=0$ | $b=\mathrm{S}(c)$ | $b=\lim f$ |
|---|---|---|---|
| $a+b$ | $a$ | $\mathrm{S}(a+c)$ | $\lim_n (a+f_n)$ |
| $a\cdot b$ | $0$ | $a\cdot c+a$ | $\lim_n (a\cdot f_n)$ |
| $a^b$ | $1$ | $a^c\cdot a$ | $\lim_n a^{f_n}$ |

> 💡 **Meaning:** All three operations are defined by transfinite recursion on the *right* argument $b$: base case $0$, successor case $\mathrm{S}(c)$, and taking pointwise limits at $\lim f$.

The power table gives the usual result for $a\ge1$.

```math
\frac{}{0\le b}\qquad\frac{a\le b}{\mathrm{S}a\le\mathrm{S}b}\qquad\frac{\mathrm{S}a\le f_n}{\mathrm{S}a\le\lim f}\qquad\frac{\forall n,\ f_n\le b}{\lim f\le b}\qquad a<b\iff \mathrm{S}a\le b
```
> 💡 **Meaning:** Inductive inference rules for $\le$: $0$ is least; $\mathrm{S}$ preserves $\le$; a successor $\mathrm{S}a$ is $\le \lim f$ if it is bounded by *some* term $f_n$; a limit $\lim f$ is $\le b$ if *every* term $f_n$ is $\le b$. Strict order is defined via $\mathrm{S}a \le b$.

```math
\varepsilon_0=\lim(\omega,\ \omega^\omega,\ \omega^{\omega^\omega},\dots)
```
> 💡 **Meaning:** $\varepsilon_0$ is the first ordinal satisfying $\omega^{\varepsilon_0} = \varepsilon_0$, reached as the limit of the power tower of $\omega$'s.

### 2.4 Cantor normal form (`Ordinals/Cantor`)

```math
\alpha=0\ \mid\ \omega^{e}\cdot n+t,\qquad n>0,\quad t<\omega^e
```
> 💡 **Meaning:** Every ordinal below $\varepsilon_0$ has a unique base-$\omega$ polynomial representation in strictly decreasing exponents, where $n$ is a positive finite coefficient and the tail $t$ is strictly smaller than $\omega^e$.

Terms are compared lexicographically on $(e,n,t)$, with $0$ least. For $a=\omega^{e_1}n_1+t_1$ and $b=\omega^{e_2}n_2+t_2$:

```math
a+b=\begin{cases}b & e_1<e_2\\ \omega^{e_1}(n_1+n_2)+t_2 & e_1=e_2\\ \omega^{e_1}n_1+(t_1+b) & e_1>e_2\end{cases}
```
> 💡 **Meaning:** Ordinal addition absorbs smaller leading terms on the left ($e_1 < e_2 \implies b$), adds coefficients when exponents match ($e_1 = e_2$), and recurses into the tail when the left exponent dominates ($e_1 > e_2$).

and $0+b=b$, $a+0=a$. Range: all $\alpha<\varepsilon_0$.

### 2.5 Veblen notation (`Ordinals/VeblenOrdinal`)

```math
\alpha=0\ \mid\ \varphi(a,b)\cdot n+c,\qquad n>0,\quad b<\varphi(a,b),\quad c<\varphi(a,b)
```
> 💡 **Meaning:** Generalizes Cantor normal form by replacing $\omega^b$ with the binary Veblen function $\varphi(a,b)$. The condition $b < \varphi(a,b)$ rules out redundant fixed points so representations stay canonical.

```math
\varphi(0,b)=\omega^b,\quad\varphi(1,b)=\varepsilon_b,\quad\varphi(2,b)=\zeta_b
```
> 💡 **Meaning:** Each row $\varphi(a,\cdot)$ enumerates the fixed points of all earlier rows: $\varepsilon_b$ are the fixed points of $\omega^x = x$, and $\zeta_b$ are the fixed points of $\varepsilon_x = x$.

```math
\varphi(a_1,b_1)\lessgtr\varphi(a_2,b_2)\ \text{ is decided by }\ \begin{cases}b_1\lessgtr b_2 & a_1=a_2\\ b_1\lessgtr\varphi(a_2,b_2) & a_1<a_2\\ \varphi(a_1,b_1)\lessgtr b_2 & a_1>a_2\end{cases}
```
> 💡 **Meaning:** If the first arguments match, compare the second arguments. If $a_1 < a_2$, then $\varphi(a_2,b_2)$ is a fixed point of $\varphi(a_1,\cdot)$, so comparing $\varphi(a_1,b_1)$ against it reduces to comparing $b_1$ against $\varphi(a_2,b_2)$ (and symmetrically when $a_1 > a_2$).

Ties are broken by $n$, then $c$. Addition follows the pattern of §2.4 with $\varphi(a,b)$ in place of $\omega^e$. Range: all $\alpha<\Gamma_0$.

### 2.6 Buchholz notation (`Ordinals/BuchholzOrdinal`)

```math
\alpha = 0 \mid \psi_v(b)+t,\qquad v\in\mathbb{N}
```
> 💡 **Meaning:** Ordinal collapsing notation built from additively principal terms $\psi_v(b)$ indexed by level $v \in \mathbb{N}$ and tail $t$.

```math
1=\psi_0(0),\quad\omega=\psi_0(1),\quad\Omega_{n+1}=\psi_{n+1}(0),\quad\varepsilon_0=\psi_0(\Omega_1)
```
> 💡 **Meaning:** $\psi_0$ collapses large ordinals down into countable ordinals, while $\Omega_{n+1} = \psi_{n+1}(0)$ represents uncountable regular cardinals $\aleph_{n+1}$ used as stepping stones to name much larger countable ordinals.

Principal terms are ordered lexicographically on $(v,b)$, then by the tail $t$. In a sum, a smaller left summand is absorbed by a larger right one.

The coefficient sets are

```math
G_u(0)=\varnothing,\qquad G_u(\psi_v(b)+t)=G_u(t)\cup\begin{cases}\lbrace b\rbrace\cup G_u(b) & u\le v \cr \varnothing & v\lt u\end{cases}
```
> 💡 **Meaning:** $G_u(\alpha)$ collects all arguments appearing inside $\psi_v(\cdot)$ at level $v \ge u$ within $\alpha$. It tracks whether an argument $b$ could have been generated using smaller ordinals at level $u$.

and $\psi_v(b)+t$ is in normal form iff $b,t$ are, $G_v(b)<b$, and the leading term of $t$ is at most $\psi_v(b)$.

### 2.7 Bashicu matrices (`Ordinals/BMSOrdinal`)

A matrix is a list of columns $M=C_0C_1\cdots C_{k-1}$.

```math
P_0(i)=\max\{j<i: M_{j,0}<M_{i,0}\}
```
> 💡 **Meaning:** The row-0 parent of column $i$ is the rightmost earlier column whose row-0 entry is strictly smaller than column $i$'s row-0 entry.

```math
P_{r+1}(i)=\text{first } j \text{ in } P_r(i),\,P_r^2(i),\dots\ \text{ with } M_{j,r+1}<M_{i,r+1}
```
> 💡 **Meaning:** To find the parent at row $r+1$, walk backward along the ancestor chain of row $r$ until reaching the first column with a strictly smaller entry in row $r+1$.

**1-row expansion only.** Write $M=X\,c$, where $c$ is the last column:

```math
M[n]=\begin{cases}\varnothing & M=\varnothing\\ X & c_0=0 \text{ or } c \text{ has no parent}\\ G\,B^{n} & \text{otherwise}\end{cases}
```
> 💡 **Meaning:** Defines the $n$-th element of the fundamental sequence for a 1-row matrix: empty stays empty; a column with $0$ or no parent is simply dropped (successor step); otherwise the "bad part" $B$ is repeated $n$ times after the "good part" $G$ (limit step).

Here $X=G\,B$ and $B$ begins at column $P_0(c)$. Multi-row expansion is not implemented.

---

## 📈 3. Reals and ordered fields

### 3.1 Cauchy reals (`Reals/MiniMathlib`)

```math
\mathcal{C}=\{f:\mathbb{N}\to\mathbb{Q}\ :\ \forall\varepsilon>0\,\exists N\,\forall n\ge N,\ \lvert f_n-f_N\rvert<\varepsilon\}
```
> 💡 **Meaning:** A Cauchy sequence of rationals is one whose terms eventually cluster arbitrarily close together (within any $\varepsilon > 0$ after some index $N$).

```math
f\sim g\iff\lim_{n}(f_n-g_n)=0,\qquad\mathbb{R}=\mathcal{C}/\!\sim
```
> 💡 **Meaning:** Two Cauchy sequences represent the same real number if their difference converges to $0$.

```math
[f]+[g]=[f+g],\qquad-[f]=[-f]
```
> 💡 **Meaning:** Addition and negation are performed pointwise on sequences and lifted to equivalence classes.

```math
\mathrm{Pos}[f]\iff\exists\varepsilon>0\,\exists N\,\forall n\ge N,\ f_n>\varepsilon,\qquad x<y\iff\mathrm{Pos}(y-x),\qquad x\le y\iff\neg\,\mathrm{Pos}(x-y)
```
> 💡 **Meaning:** A real is strictly positive if its sequence eventually stays strictly bounded away from $0$ by some fixed $\varepsilon > 0$. This defines $<$ directly, and $\le$ as its dual negation.

⚠️ Multiplication is not implemented.

### 3.2 Dedekind cuts (`Reals/Dedekind`)

A real is a set $L\subseteq\mathbb{Q}$ that is nonempty, proper, downward closed and has no maximum.
> 💡 **Meaning:** A Dedekind cut identifies a real number with the set of all rationals strictly smaller than it (the lower cut).

```math
\hat{r}=\{p: p<r\},\qquad x\le y\iff L_x\subseteq L_y,\qquad x<y\iff\exists q\in L_y\setminus L_x
```
> 💡 **Meaning:** A rational $r$ embeds as all rationals below $r$. Ordering is simply subset inclusion on lower cuts, and strict inequality means there is a rational witness separating the two cuts.

```math
L_{x+y}=\{p+q: p\in L_x,\ q\in L_y\},\qquad L_{\sup S}=\bigcup_{x\in S}L_x
```
> 💡 **Meaning:** Addition takes all pairwise sums of elements from the two cuts. Least upper bounds (completeness!) are effortless for Dedekind cuts: just take the set-theoretic union.

where $S$ is nonempty and bounded above. ⚠️ Negation and multiplication are not implemented.

### 3.3 Regular sequences (`Reals/Computable`)

```math
x:\mathbb{N}\to\mathbb{Q},\qquad n\le m\Rightarrow\lvert x_n-x_m\rvert\le 2^{-n}
```
> 💡 **Meaning:** Bishop's constructive reals: a Cauchy sequence with a fixed, explicit convergence rate of $2^{-n}$ instead of an existential modulus.

```math
(-x)_n=-x_n,\qquad(x+y)_n=x_{n+1}+y_{n+1},\qquad x\equiv y\iff\forall n,\ \lvert x_n-y_n\rvert\le 2^{1-n}
```
> 💡 **Meaning:** Negation is pointwise. Addition shifts the index by $+1$ so the two errors $2^{-(n+1)} + 2^{-(n+1)}$ sum to $2^{-n}$, preserving regularity. Two regular sequences denote the same real iff they stay within $2\cdot 2^{-n} = 2^{1-n}$ at every index.

The file also iterates $r_0=1,\ r_{n+1}=\tfrac{1}{2}(r_n+2/r_n)$ in $\mathbb{Q}$. *(Newton's / Heron's method converging quadratically to $\sqrt{2}$.)*

### 3.4 Regular sequences with LPO (`Reals/LPOReal`)

```math
\mathsf{LPO}:\ \forall f:\mathbb{N}\to\mathsf{Bool},\ (\exists n,\ f_n=\top)\vee(\forall n,\ f_n=\bot)
```
> 💡 **Meaning:** The *Limited Principle of Omniscience*—a weak classical principle asserting that you can decide whether a decidable binary sequence ever outputs `true`.

```math
\mathrm{Apart}_n(x)\iff\lvert x_{n+1}\rvert>\frac{1}{n+1}
```
> 💡 **Meaning:** Certifies that $x$ is *apart from $0$* at step $n$. Because regularity bounds the remaining error by $2^{-(n+1)} < \frac{1}{n+1}$, $x_{n+1}$ already determines the true sign of the limit.

```math
\mathsf{LPO}\Rightarrow\big(\forall n,\neg\mathrm{Apart}_n(x)\big)\vee\big(\exists n,\ \mathrm{Apart}_n(x)\big)
```
> 💡 **Meaning:** Applying $\mathsf{LPO}$ to the decidable predicate $\mathrm{Apart}_n(x)$ yields trichotomy: either $x$ is never apart from $0$ (so $x=0$), or there is a witness $n$ proving $x \ne 0$.

In the second case, Lean splits on whether $x_{n+1}<0$. That this is the sign of the limit follows from regularity, but is not proved in the file.

### 3.5 Binary cuts (`Reals/BinNatReal`)

```math
\mathbb{P} ::= 1 \mid 2p \mid 2p+1,\qquad \mathbb{F}=\mathbb{P}\times\mathbb{P}\ \ (a/b)
```
> 💡 **Meaning:** Positive integers $\mathbb{P}$ in binary representation (guaranteed nonzero by construction), used to form strictly positive fractions $\mathbb{F}$ as pairs $(a,b)$ standing for $a/b$.

```math
\frac{a}{b}\le\frac{c}{d}\iff ad\le cb,\qquad\frac{a}{b}+\frac{c}{d}=\frac{ad+cb}{bd}
```
> 💡 **Meaning:** Cross-multiplication comparison and fraction addition in $\mathbb{F}$—valid without sign checks since all elements of $\mathbb{P}$ are strictly positive.

`HReal` is a proper lower set $L\subseteq\mathbb{F}$ with no maximum (it may be empty, giving $0$). A signed real is a pair $(p,n)$, read as $p-n$:

```math
(p_1,n_1)\approx_{\oplus}(p_2,n_2)\iff p_1\oplus n_2=p_2\oplus n_1,\qquad-(p,n)=(n,p)
```
> 💡 **Meaning:** The Grothendieck construction extending nonnegative reals (`HReal`) to signed reals: two differences $p_1 - n_1$ and $p_2 - n_2$ are equal iff $p_1 \oplus n_2 = p_2 \oplus n_1$, and negation swaps the pair.

⚠️ The addition $\oplus$ on `HReal` is a parameter and is not implemented.

### 3.6 Eudoxus reals (`Reals/EudoxusReal`)

```math
f:\mathbb{Z}\to\mathbb{Z},\qquad\exists C\,\forall m,n,\ \lvert f(m+n)-f(m)-f(n)\rvert\le C
```
> 💡 **Meaning:** An *almost homomorphism* (quasimorphism) of $\mathbb{Z}$: a function $f$ that behaves like $n \mapsto \lfloor r \cdot n \rfloor$ up to a bounded constant error $C$, encoding the real slope $r = \lim_{n\to\infty} f(n)/n$.

```math
f\sim g\iff\sup_n\lvert f(n)-g(n)\rvert<\infty,\qquad\mathbb{R}_E=\{\text{almost homomorphisms}\}/\!\sim
```
> 💡 **Meaning:** Two almost homomorphisms represent the same real number if they stay within a bounded vertical distance of each other for all $n$ (so they share the same asymptotic slope).

```math
(f+g)(n)=f(n)+g(n),\quad(-f)(n)=-f(n),\quad(f\cdot g)(n)=f(g(n))
```
> 💡 **Meaning:** Remarkably, Eudoxus reals require no rationals at all: addition is pointwise, negation is pointwise, and multiplication is simply **function composition**!

```math
f\le g\iff\exists C\ge0\,\forall n\ge0,\ f(n)-g(n)\le C
```
> 💡 **Meaning:** $f \le g$ iff $f$ never exceeds $g$ by more than a fixed constant $C$ on nonnegative inputs, meaning the slope of $f$ is at most the slope of $g$.

Addition and order are defined on the quotient. Negation and multiplication are defined on representatives only.

### 3.7 Signed digits (`Reals/SignedDigitReal`)

Lean defines the partial sums $S_n$ and $\equiv$; the value $\mathrm{val}$ is only the intended meaning.

```math
d:\mathbb{N}\to\{-1,0,1\},\qquad\mathrm{val}(d)=\sum_{k\ge0}\frac{d_k}{2^{k+1}}\in[-1,1]
```
> 💡 **Meaning:** Redundant binary representation of real numbers in $[-1,1]$ using digits $\{-1,0,1\}$. Redundancy avoids the classic computability trap where adding $0.111\ldots$ and $0.000\ldots$ requires infinite lookahead.

```math
S_n(d)=\sum_{k\lt n}\frac{d_k}{2^{k+1}},\qquad d\equiv e\iff\forall n,\ \lvert S_n(d)-S_n(e)\rvert\le 2^{1-n},\qquad(-d)_k=-d_k
```
> 💡 **Meaning:** $S_n(d)$ is the $n$-th partial sum. Since the remaining tail is bounded in magnitude by $\sum_{k\ge n} 2^{-(k+1)} = 2^{-n}$, two streams represent the same real iff their partial sums stay within $2^{1-n}$. Negation simply flips the sign of every digit.

### 3.8 Real closed fields (`Reals/RealClosedField`)

A totally ordered field $K$ such that:

```math
\forall a\ge0\ \exists y,\ y^2=a
```
> 💡 **Meaning:** Every nonnegative element has a square root in $K$.

```math
\forall c_0,\dots,c_{d-1}\ (d \text{ odd})\ \exists r,\ r^d+c_{d-1}r^{d-1}+\dots+c_0=0
```
> 💡 **Meaning:** Every odd-degree monic polynomial has a root in $K$. Together with square roots and a total order, these two axioms capture the entire first-order theory of $\mathbb{R}$.

✅ **Proved:** $a^2\ge0$.

---

## 🌌 4. Surreal numbers (`Surreal`)

```math
x=\{x^L\mid x^R\},\quad\text{with option families indexed by types in }\mathcal{U}_u
```
> 💡 **Meaning:** A Conway game / pre-surreal is inductively defined by a family of *left options* $x^L$ and *right options* $x^R$. Intuitively, $x$ sits strictly between every $x^L$ and every $x^R$.

```math
x\le y\iff\big(\forall x^L,\ \neg(y\le x^L)\big)\wedge\big(\forall y^R,\ \neg(y^R\le x)\big)
```
> 💡 **Meaning:** Conway's recursive definition of $\le$: $x \le y$ iff no left option of $x$ is $\ge y$, and no right option of $y$ is $\le x$.

```math
x<y\iff x\le y\wedge\neg(y\le x),\qquad x\equiv y\iff x\le y\wedge y\le x
```
> 💡 **Meaning:** Strict inequality and equivalence (equality of surreal numbers) are derived directly from the preorder $\le$.

```math
\mathrm{Numeric}(x)\iff\big(\forall x^L,x^R:\ x^L<x^R\big)\wedge\text{every option is numeric}
```
> 💡 **Meaning:** Filters games down to *surreal numbers*: every left option must be strictly less than every right option, and the same must hold recursively for all options.

```math
-x=\{-x^R\mid-x^L\}
```
> 💡 **Meaning:** Negation recursively negates all options and swaps left and right (reversing the order).

```math
0=\{\mid\},\quad 1=\{0\mid\},\quad -1=\{\mid0\},\quad\tfrac{1}{2}=\{0\mid1\}
```
> 💡 **Meaning:** The simplest surreals by "birthday": $0$ is born on day $0$ with no options; $1$ and $-1$ on day $1$; $\frac{1}{2}$ on day $2$ as the simplest number between $0$ and $1$.

```math
\omega=\{0,1,2,\dots\mid\},\qquad\varepsilon=\{0\mid1,\tfrac{1}{2},\tfrac{1}{4},\dots\}
```
> 💡 **Meaning:** Infinite and infinitesimal numbers arise naturally: $\omega$ is the simplest number larger than every natural number, and $\varepsilon$ is the simplest positive number smaller than every positive dyadic fraction $2^{-n}$.

⚠️ Addition and multiplication are not implemented.
