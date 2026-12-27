# lean-melearning-zfc-vs-tg

# 🏛️ All axioms

### 📝 Notation shorthand
* **Subset:** $x \subseteq y \iff \forall z\,(z \in x \to z \in y)$
* **Unordered pair:** $p = \{a, b\} \iff \forall z\,(z \in p \leftrightarrow z = a \lor z = b)$
* **Union:** $u = \bigcup x \iff \forall z\,(z \in u \leftrightarrow \exists y \in x\,(z \in y))$
* **Powerset:** $p = \mathcal{P}(x) \iff \forall y\,(y \in p \leftrightarrow y \subseteq x)$
* **Equinumerous:** $x \approx y$ means there exists a bijection $f : x \to y$
* **Grothendieck universe:** $\mathrm{GU}(u)$ means "A set $u$ is a **Grothendieck universe** if":
    1. 🔄 **Transitive:**
      $$\forall x \in u\,\forall y \in x\,(y \in u)$$

    2. 👯 **Closed under pairing:**
      $$\forall a, b \in u\,\exists p \in u\,(p = \{a, b\})$$

    3. 📦 **Closed under powersets:**
      $$\forall x \in u\,\exists p \in u\,(p = \mathcal{P}(x))$$

    4. 🧺 **Closed under indexed unions** (for any functional formula $\varphi$):
      $$\forall i, y_1, y_2\,(\varphi(i, y_1) \land \varphi(i, y_2) \to y_1 = y_2)$$
      $$\to \forall I \in u\,\Big((\forall i \in I\,\exists y \in u\,\varphi(i, y)) \to \exists w \in u\,\forall z\,\big(z \in w \leftrightarrow \exists i \in I\,\exists y\,(\varphi(i, y) \land z \in y)\big)\Big)$$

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

5. 🔄 **Replacement** (schema over functional formulas $\varphi$)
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
   (i.e. $f$ is a set of ordered pairs $(x, y)$ with exactly one $y \in x$ for each $x \in X$.)

### 🪐 Universe axioms
10. 🌟 **Tarski's Axiom** — for every set $s$, there exists a set $u$ such that:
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
* 🪐 **Tarski–Grothendieck (TG)** = CoreZF + Tarski's Axiom
  *(Empty Set, Powerset, Infinity, and Choice are all theorems — assuming a nonempty domain for Empty Set.)*
* 🌌 **Grothendieck (Minimal ZFCU)** = CoreZF + Choice + Grothendieck's Universe Axiom
  *(Empty Set, Powerset, and Infinity are theorems — assuming a nonempty domain — while Choice is still needed.)*
* 📚 **Standard ZFCU** = ZFC + Grothendieck's Universe Axiom
  *(Equivalent to TG and Minimal ZFCU; just the standard textbook presentation.)*
