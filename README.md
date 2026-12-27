# lean-melearning-zfc-vs-tg

# 🏛️ All axioms

### 📝 Notation shorthand
* **Subset:** $x \subseteq y \iff \forall z\,(z \in x \to z \in y)$
* **Unordered pair:** $p = \{a, b\} \iff \forall z\,(z \in p \leftrightarrow z = a \lor z = b)$
* **Ordered pair (Kuratowski):** $(a, b) = \{\{a\}, \{a, b\}\}$
* **Union:** $u = \bigcup x \iff \forall z\,(z \in u \leftrightarrow \exists y \in x\,(z \in y))$
* **Powerset:** $p = \mathcal{P}(x) \iff \forall y\,(y \in p \leftrightarrow y \subseteq x)$
* **Function:** $f : x \to y$ is a set of ordered pairs $(a, b)$ with $a \in x$, $b \in y$, and exactly one $b$ for each $a \in x$
* **Equinumerous:** $x \approx y$ means there exists a bijection $f : x \to y$
* **Grothendieck universe:** $\mathrm{GU}(u)$ means "A set $u$ is a **Grothendieck universe** if":
    1. 🔄 **Transitive:**
      $$\forall x \in u\,\forall y \in x\,(y \in u)$$

    2. 👯 **Closed under pairing:**
      $$\forall a, b \in u\,\exists p \in u\,(p = \{a, b\})$$

    3. 📦 **Closed under powersets:**
      $$\forall x \in u\,\exists p \in u\,(p = \mathcal{P}(x))$$

    4. 🧺 **Closed under indexed unions:**
      $$\forall I \in u\,\forall f : I \to u\,\exists w \in u\,\Big(w = \bigcup_{i \in I} f(i)\Big)$$

        > The Lean code uses this set-function form (`IsFamUnionClosedFO`): for every $A \in U$ and every set $f$ such that
        > - $\forall p \in f\,\exists a \in A\,\exists b \in U\,(p = (a, b))$
        > - $\forall a \in A\,\exists b \in U\,\exists p \in f\,(p = (a, b))$
        > - $\forall a, b_1, b_2, p_1, p_2\,\big(p_1 \in f \land p_2 \in f \land p_1 = (a, b_1) \land p_2 = (a, b_2) \to b_1 = b_2\big)$
        >
        > there exists $W \in U$ such that
        > $$\forall w\,\big(w \in W \leftrightarrow \exists a \in A\,\exists X \in U\,(\exists p \in f\,(p = (a, X)) \land w \in X)\big)$$

---

### 🧱 Core axioms
1. 🪞 **Extensionality**
   $$\forall x, y\,\big(\forall z\,(z \in x \leftrightarrow z \in y) \to x = y\big)$$

2. 🚫 **Regularity (Foundation)**
   $$\forall x\,\big(\exists y\,(y \in x) \to \exists y \in x\,\forall z \in x\,(z \notin y)\big)$$

3. 👯 **Pairing**
   $$\forall a, b\,\exists p\,\forall z\,(z \in p \leftrightarrow z = a \lor z = b)$$

4. 🧺 **Union**
   $$\forall x\,\exists u\,\forall z\,\big(z \in u \leftrightarrow \exists y \in x\,(z \in y)\big)$$

5. 🔄 **Replacement** (schema over formulas $\varphi$, which may have extra parameters; $b$ is not free in $\varphi$)
   $$\forall x, y_1, y_2\,\big(\varphi(x, y_1) \land \varphi(x, y_2) \to y_1 = y_2\big) \to \forall a\,\exists b\,\forall y\,\big(y \in b \leftrightarrow \exists x \in a\,\varphi(x, y)\big)$$

### 📐 Additional ZFC axioms
6. 🕳️ **Empty Set**
   $$\exists e\,\forall z\,(z \notin e)$$

7. 📦 **Powerset**
   $$\forall x\,\exists p\,\forall y\,(y \in p \leftrightarrow y \subseteq x)$$

8. ♾️ **Infinity**
   $$\exists x\,\Big(\emptyset \in x \land \forall y \in x\,(y \cup \{y\} \in x)\Big)$$

9. ☝️ **Choice (AC)**
   $$\forall X\,\Big(\big(\forall x \in X\,\exists y\,(y \in x)\big) \to \exists f\,\text{a choice function on } X\Big)$$
   (i.e. $f$ is a set of ordered pairs such that for each $x \in X$ there is exactly one pair $(x, y) \in f$, and that $y$ belongs to $x$.)

### 🪐 Universe axioms
10. 🌟 **Tarski's Axiom**: for every set $s$, there exists a set $u$ such that:
      1. 📍 **Contains $s$:**
        $$s \in u$$

      2. 📂 **Closed under subsets of members:**
        $$\forall x \in u\,\forall y\,(y \subseteq x \to y \in u)$$

      3. 📦 **Closed under powersets of members:**
        $$\forall x \in u\,\exists p\,(p = \mathcal{P}(x) \land p \in u)$$

      4. 📏 **Small subsets of $u$ belong to $u$:**
        $$\forall x\,(x \subseteq u \to x \approx u \lor x \in u)$$

11. 🌌 **Grothendieck's Universe Axiom**
    $$\forall s\,\exists u\,\big(s \in u \land \mathrm{GU}(u)\big)$$

---

# 🛠️ How to create

* 🧱 **CoreZF** = Extensionality + Regularity + Pairing + Union + Replacement
* 📐 **ZFC** = CoreZF + Empty Set + Powerset + Infinity + Choice

Then there are 3 equivalent set theories (assuming a nonempty domain):

* The one based on the axiom Tarski published in 1938 while studying inaccessible cardinals:

  🪐 **Tarski–Grothendieck (TG)** = CoreZF + Tarski's Axiom
  *(Empty Set, Powerset, Infinity, and Choice are all theorems.)*

* The one using the universes that Grothendieck introduced independently in the 1950s–60s <sub>while developing category theory and algebraic geometry (in *SGA 4*), to talk cleanly about "large" collections—like the category of all sets, groups, or sheaves—as objects inside a bigger universe, avoiding size paradoxes</sub>:

  📚 **Standard ZFCU** = ZFC + Grothendieck's Universe Axiom
  *(The standard textbook presentation.)*

* And because Standard ZFCU has redundant axioms, we can reduce it to:

  🌌 **Grothendieck (Minimal ZFCU)** = Extensionality + Regularity + Replacement + Choice + Grothendieck's Universe Axiom
  *(Empty Set, Pairing, Union, Powerset, and Infinity are theorems.)*
