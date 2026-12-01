# Even cycle decompositions of odd-order circulant graphs

This note gives a self-contained mathematical proof of the results formalized in Lean 4 (`v4.35.0`) in this repository. Each definition, lemma, and theorem lists its corresponding Lean declaration in the `CirculantEvenCycles` namespace.

---

## 1. Statements and context

Let $G$ be a finite simple graph on vertex set $V$. The **active vertex set** (`CirculantEvenCycles.activeVerts`) of a subgraph $C \le G$ is $V_{\mathrm{act}}(C) := \{v \in V : \exists w,\; C.\mathrm{Adj}(v, w)\}$. A subgraph $C$ is an **even cycle** (`CirculantEvenCycles.IsEvenCycle`) if $V_{\mathrm{act}}(C)$ is nonempty of even cardinality, every vertex in $V_{\mathrm{act}}(C)$ has degree $2$ in $C$, and any two vertices in $V_{\mathrm{act}}(C)$ are reachable from one another in $C$.

An **even cycle decomposition (ecd)** of $G$ (`CirculantEvenCycles.HasEcd`) is a finite family $C_0, \dots, C_{m-1}$ of even cycle subgraphs of $G$ that partition the edge set of $G$. A **$k$-ecd** (`CirculantEvenCycles.HasKEcd`) is an ecd equipped with a class assignment $\mathrm{cls} : \{0, \dots, m - 1\} \to \{0, \dots, k - 1\}$ such that cycles in the same class have disjoint active vertex sets. The **ecd index** (`CirculantEvenCycles.ecdIndex`) is
$$\mathrm{ecdIndex}(G) := \inf \{k \in \mathbb{N} : G \text{ admits a } k\text{-ecd}\} \in \mathbb{N}\cup\{\infty\}.$$

For $n \ge 1$ and $S \subseteq \mathbb{Z}/n\mathbb{Z}$, the **circulant graph** $\mathrm{Circ}_n(S)$ (`CirculantEvenCycles.circulantGraph`) has vertex set $\mathbb{Z}/n\mathbb{Z}$ and edges $\{u, v\}$ ($u \neq v$) whenever $v - u \in S$ or $u - v \in S$. For $a, b \in \mathbb{N}$, write $C_n(a, b) := \mathrm{Circ}_n(\{a \bmod n, b \bmod n\})$ (`CirculantEvenCycles.circulantFour`, via `CirculantEvenCycles.circulantFourZ`).

In Section 8 of *Even cycle decompositions of small regular graphs* (`arXiv:2611.41240v1`, November 2026), Alex Diko and Jan Mazak prove the odd-order parity table (Proposition 18) and pose Conjecture 5: for every $r \ge 1$, every connected simple $4r$-regular circulant graph of odd order has ecd index $2r + 1$, except $K_5$ which has no ecd. For $r = 1$, their paper proves only the same-parity invertible case (Theorem 19) and the two families $C_n(1, 2)$ and $C_n(1, 3)$ (Theorem 20).

**Theorem 1 (Connectivity of 4-regular circulants)** (`CirculantEvenCycles.circulantFour_connected_iff_gcd_eq_one`).
*For $0 < a < b$ and $2b < n$, the circulant graph $C_n(a, b)$ is connected if and only if $\gcd(n, \gcd(a, b)) = 1$.*

**Theorem 2 (Complete $r = 1$ resolution of Conjecture 5)** (`CirculantEvenCycles.circulantFour_odd_complete_classification`, `CirculantEvenCycles.circulantFour_odd_ecdIndex_eq_three`, `CirculantEvenCycles.circulantFour_odd_connected_ecdIndex_eq_three`).
*Every connected simple 4-regular circulant graph $C_n(a, b)$ of odd order ($0 < a < b$, $2b < n$) is either $C_5(1, 2) \cong K_5$ with $\mathrm{ecdIndex} = \infty$, or satisfies $n \ge 7$ and $\mathrm{ecdIndex}(C_n(a, b)) = 3$.*

**Theorem 3 (Odd-order parity obstructions, Proposition 18)** (`CirculantEvenCycles.circulant_odd_four_r_plus_two_not_hasEcd`, `CirculantEvenCycles.circulant_odd_four_r_ecdIndex_ge`).
*Let $n$ be odd and let $S \subseteq \{1, \dots, \lfloor (n-1)/2 \rfloor\}$.*
1. *If $|S| = 2r + 1$, then $\mathrm{Circ}_n(S)$ admits no ecd.*
2. *If $|S| = 2r$ with $r \ge 1$, then $\mathrm{ecdIndex}(\mathrm{Circ}_n(S)) \ge 2r + 1$.*

**Theorem 4 ($4r$-regular invertible and prime-order circulants)** (`CirculantEvenCycles.circulant_four_r_invertible_large_ecdIndex`, `CirculantEvenCycles.circulant_four_r_prime_large_ecdIndex`).
*Let $r \ge 1$, let $n \ge 7$ be odd with $64(r - 1) < n$, and let $S \subseteq \{1, \dots, \lfloor (n-1)/2 \rfloor\}$ have $|S| = 2r$. If every $x \in S$ satisfies $\gcd(x, n) = 1$ (in particular, if $n = p \ge 7$ is prime), then $\mathrm{ecdIndex}(\mathrm{Circ}_n(S)) = 2r + 1$.*

---

## 2. Local $k$-ecd colourings and odd-order obstructions

This section summarizes `CirculantEvenCycles/Defs.lean` and the first part of `CirculantEvenCycles/PathColoring.lean`.

### 2.1 Sufficiency of local $k$-ecd colourings (Proposition 2)

A **local $k$-ecd colouring** of $G$ (`CirculantEvenCycles.IsKEcdColoring`) is an edge colouring $f : E(G) \to \{0, \dots, 2k - 1\}$ such that for every vertex $v$ and every colour class $i \in \{0, \dots, k - 1\}$, either no edge incident to $v$ receives colour $2i$ or $2i + 1$, or $v$ is incident to a unique edge of colour $2i$ and a unique edge of colour $2i + 1$. The **support** of colour class $i$ (`CirculantEvenCycles.classSupport`) is the set of vertices incident to at least one edge of colour $2i$ or $2i + 1$.

**Proposition 2.1** (`CirculantEvenCycles.isKEcdColoring_imp_hasKEcd`).
*If a finite simple graph $G$ admits a local $k$-ecd colouring $f$, then $G$ admits a $k$-ecd.*

*Proof.* For each class $i \in \{0, \dots, k - 1\}$, let $H_i$ be the spanning subgraph formed by edges of colours $2i$ and $2i + 1$. Every active connected component $C$ of $H_i$ is connected on its active vertices and 2-regular there. Restricting to the edges of colour $2i$ defines a fixed-point-free involution $g$ on $V_{\mathrm{act}}(C)$, because each active vertex has a unique incident edge of colour $2i$ and $G$ is loopless. Pairing each vertex with $g(v)$ proves $|V_{\mathrm{act}}(C)|$ is even. Collecting all active components across $i = 0, \dots, k - 1$ partitions $E(G)$ into even cycles grouped into $k$ vertex-disjoint classes. $\square$

For a 4-regular graph $G$ whose edges are generated by two bijections $\sigma_1, \sigma_2 : V \to V$ (such that each $v$ has four distinct neighbours $\sigma_1(v), \sigma_1^{-1}(v), \sigma_2(v), \sigma_2^{-1}(v)$), specifying edge colours by two functions $f_1, f_2 : V \to \{0, \dots, 5\}$ (colouring $\{u, \sigma_j(u)\}$ by $f_j(u)$) produces a local 3-ecd colouring whenever the 4-tuple $(f_1(\sigma_1^{-1}(v)), f_1(v), f_2(\sigma_2^{-1}(v)), f_2(v))$ satisfies `ValidFourTuple` at every $v \in V$ (`CirculantEvenCycles.exists_isKEcdColoring_three_of_stepBijs`). Furthermore, the support of colour class $2$ (colours $4$ and $5$) is precisely the set of vertices where at least one of those four colours is $\ge 4$.

### 2.2 Parity obstructions and $K_5$

For any even cycle $C$, $4 \le |V_{\mathrm{act}}(C)|$ (`isEvenCycle_four_le_card`) and $|E(C)| = |V_{\mathrm{act}}(C)|$ is even (`isEvenCycle_edge_card_eq_active_card`).

- **Odd-order $(4r + 2)$-regular graphs** (`odd_order_four_r_plus_two_not_hasEcd`). By handshaking, $|E(G)| = |V|(2r + 1)$ is odd, whereas any ecd partitions $E(G)$ into even-sized edge sets.
- **Odd-order $2k$-regular lower bound** (`odd_order_two_k_regular_not_hasKEcd`, `odd_order_two_k_regular_ecdIndex_ge`, Proposition 4). In a $k$-ecd of a $2k$-regular graph, each colour class contributes degree at most $2$ at each vertex, so every colour class must cover all $|V|$ vertices. Because each cycle has even size, $|V|$ must be even, contradicting odd $|V|$. Thus $\mathrm{ecdIndex}(G) \ge k + 1$.
- **Non-existence for $K_5$** (`k5_not_hasEcd`, `k5_ecdIndex_eq_top`, `circulantFour_five_iso_top`). In $K_5$, every even cycle has length $4$, so an ecd would give $10 = |E(K_5)| = 4m$, impossible. Since $C_5(1, 2) \cong K_5$, $\mathrm{ecdIndex}(C_5(1, 2)) = \infty$.

Applying `circulantGraph_regular` to $S \subseteq \{1, \dots, \lfloor (n-1)/2 \rfloor\}$ immediately yields Theorem 3.

### 2.3 Connectivity characterization (Theorem 1)

Let $g = \gcd(n, \gcd(a, b))$. If $C_n(a, b)$ is connected, reducing a walk from $0$ to $1$ modulo $g$ maps every step $\pm a, \pm b$ to $0 \in \mathbb{Z}/g\mathbb{Z}$, forcing $0 \equiv 1 \pmod g$ and hence $g = 1$. Conversely, when $g = 1$, Bezout's identity yields $z_A, z_B \in \mathbb{Z}/n\mathbb{Z}$ with $z_A a + z_B b = 1$. Any vertex $v \in \mathbb{Z}/n\mathbb{Z}$ is then reachable from $0$ by taking $(v z_A).\mathrm{val}$ steps of $+a$ followed by $(v z_B).\mathrm{val}$ steps of $+b$ (`circulantFour_connected_iff_gcd_eq_one`).

---

## 3. Invertible 4-regular circulants with third-class support at most 8

This section summarizes `CirculantEvenCycles/Invertible.lean`.

**Theorem 3.1** (`CirculantEvenCycles.circulantFour_invertible_hasThreeEcd_support_le_eight`).
*Every simple 4-regular circulant $C_n(a, b)$ of odd order $n \ge 7$ with $\gcd(a, n) = \gcd(b, n) = 1$ admits a local 3-ecd colouring whose third colour class has vertex support of cardinality at most $8$.*

*Proof outline.* Multiplying $\mathbb{Z}/n\mathbb{Z}$ by the unit $a^{-1}$ (`circulantFourZ_mul_unit`) and reflecting $b$ to $-b$ if needed (`circulantFourZ_neg_right`) gives an isomorphism $C_n(a, b) \cong C_n(1, S)$ with $2 \le S < n / 2$ and $\gcd(S, n) = 1$. Let $T \in \{2, \dots, n - 2\}$ satisfy $ST \equiv 1 \pmod n$. Colour step $+1$ edges with even colours $\{0, 2, 4\}$ (function $f_1(u)$) and step $+S$ edges with odd colours $\{1, 3, 5\}$ (function $f_S(u) = \tilde{f}_S(Tu \bmod n)$). Three explicit closed-form constructions cover all cases:

1. **`rectOneColoring` (third-class support $\le 4$).** Applicable whenever $S \equiv T \pmod 2$. Places a single 4-cycle $\{0, 1, S, S + 1\}$ in class 2, dividing the remaining $+1$-edges and $+S$-edges into alternating even/odd runs of classes 0 and 1. This recovers the support size 4 of Theorem 19 of `arXiv:2611.41240v1`.
2. **`rectTwoColoring` (third-class support $\le 6$).** Applicable whenever $3 \le S < n / 2$ and $((2T) \bmod n) \equiv S + 1 \pmod 2$. Places a $1 \times 2$ rectangle of 6 vertices in class 2. By symmetry:
   - If $S = 2$ (so $n \ge 9$), rescaling by $2$ maps $C_n(1, (n - 1)/2)$ onto $C_n(1, 2)$, where $S' = (n - 1)/2 \ge 3$ and $T' = n - 2$ satisfy the `rectTwoColoring` parity condition.
   - If $S \ge 4$ is even and $T$ is odd with $2T < n$, rescaling swaps $(S, T)$ to $(T, S)$ and applies `rectTwoColoring`.
   - If $S \ge 4$ is even and $n < 2T$, or if $S$ is odd and $T$ is even with $2T < n$, `rectTwoColoring` applies directly to $(S, T)$.
3. **`twoQuadsColoring` (third-class support $\le 8$).** Covers the sole remaining case: $S$ odd, $T$ even, and $n < 2T$. Here $S \neq 3$ (otherwise $3(n - T) + 1 \equiv 0 \pmod n$ contradicts parity and size bounds), so $S \ge 5$ and $u = n - T$ is odd with $u \ge 5$. Placing two vertex-disjoint 4-cycles in class 2 gives a local 3-ecd colouring with third-class support of size at most $8$.

Combining all branches proves `circulantFour_one_S_hasThreeEcd_support_le_eight`, and transporting along the rescaling isomorphism yields Theorem 3.1 (and `circulantFour_invertible_hasThreeEcd`). $\square$

---

## 4. Non-invertible 4-regular circulants via twisted tori

This section summarizes the twisted-torus isomorphism in `CirculantEvenCycles/PathColoring.lean` and the five regime constructions in `CirculantEvenCycles/TwistedTorus.lean`.

### 4.1 The twisted-torus isomorphism

For odd integers $L, d \ge 3$ and twist $0 \le s < L$, define the **twisted torus** $T(L, d, s)$ (`CirculantEvenCycles.twistedTorusGraph`) on $\mathrm{Fin}\,L \times \mathrm{Fin}\,d$ with edges generated by two bijections:
- `horizStep`: $(x, y) \mapsto ((x + 1) \bmod L, y)$;
- `vertStep`: $(x, y) \mapsto (x, y + 1)$ for $y + 1 < d$, and $(x, d - 1) \mapsto ((x + s) \bmod L, 0)$.

Suppose $C_n(a, b)$ is a connected non-invertible 4-regular circulant of odd order $n$. Swapping $a$ and $b$ if needed (`circulantFour_symm`), assume $\gcd(b, n) \le \gcd(a, n)$ and set $d := \gcd(a, n)$ and $L := n / d$. Then $d, L \ge 3$ are odd, and connectivity $\gcd(n, \gcd(a, b)) = 1$ forces $\gcd(b, d) = 1$ and $\gcd(b, n) < d$. By `exists_twist_param`, there exists a unique $s < L$ satisfying $db \equiv sa \pmod n$, and it satisfies $\gcd(s, L) = \gcd(b, n) < d$. The map $(x, y) \mapsto xa + yb \pmod n$ defines a graph isomorphism (`circulantFourEquivTwistedTorus`):
$$C_n(a, b) \cong T(L, d, s).$$

Moreover, replacing $b$ by $n - b$ (which leaves $C_n(a, b)$ unchanged) replaces $s$ by $L - s$ when $0 < s < L$. Thus every connected non-invertible odd-order $C_n(a, b)$ reduces to $T(L, d, s)$ in one of five regimes:

1. **Untwisted grid** (`twistedTorus_untwisted_hasThreeEcd`): $s = 0$ and $3 \le L < d$ (since $\gcd(0, L) = L < d$).
2. **Unit-predecessor twist** (`twistedTorus_unitPred_hasThreeEcd`): $s = L - 1$ (covering both $s = 1$ after sign flip and $s = L - 1$).
3. **Width-five twist** (`twistedTorus_widthFive_hasThreeEcd`): $L = 5$, $s = 2$, and odd $d \ge 3$.
4. **Coprime twist** (`twistedTorus_coprime_hasThreeEcd`): odd $L \ge 7$, odd $d \ge 3$, $2 \le s < L / 2$, and $\gcd(s, L) = 1$.
5. **Composite twist** (`twistedTorus_composite_hasThreeEcd`): odd $L, d$, $0 < s < L / 2$, and $3 \le \gcd(s, L) < d$.

In each regime, `TwistedTorus.lean` gives closed-form class functions for horizontal and vertical edges (assigning even colours $\{0, 2, 4\}$ to horizontal edges and odd colours $\{1, 3, 5\}$ to vertical edges) and verifies the `ValidFourTuple` condition at every vertex $(x, y) \in \mathrm{Fin}\,L \times \mathrm{Fin}\,d$ (`hasThreeEcd_twistedTorus_of_classes`). Transporting the resulting 3-ecd back along `circulantFourEquivTwistedTorus` proves `circulantFour_noninvertible_hasThreeEcd`.

Combining `circulantFour_invertible_hasThreeEcd` and `circulantFour_noninvertible_hasThreeEcd` proves `circulantFour_odd_hasThreeEcd`, and combining with the lower bound `odd_order_two_k_regular_ecdIndex_ge` and the $n = 5$ classification (`circulantFour_five_ecdIndex_eq_top`) completes the proof of Theorem 2 (`circulantFour_odd_complete_classification`).

---

## 5. Rotation merging and $4r$-regular circulants

This section summarizes `CirculantEvenCycles/PairPacking.lean` and the final section of `CirculantEvenCycles/MainTheorems.lean`.

### 5.1 Disjoint translates in $\mathbb{Z}/n\mathbb{Z}$

**Lemma 5.1** (`CirculantEvenCycles.exists_disjoint_translate_single`, `CirculantEvenCycles.exists_disjoint_translates`).
*For subsets $U, S \subseteq \mathbb{Z}/n\mathbb{Z}$ with $|S| \cdot |U| < n$, there exists $\delta \in \mathbb{Z}/n\mathbb{Z}$ such that $U \cap (S + \delta) = \emptyset$. Iterating by induction, if $S_0, \dots, S_{r-1} \subseteq \mathbb{Z}/n\mathbb{Z}$ satisfy $|S_i| \sum_{j < i} |S_j| < n$ for every $i$, then there exist shifts $\delta_0, \dots, \delta_{r-1} \in \mathbb{Z}/n\mathbb{Z}$ making the translates $S_i + \delta_i$ pairwise disjoint.*

*Proof.* Every bad shift $\delta$ satisfies $\delta = u - s$ for some $(u, s) \in U \times S$, so at most $|U| \cdot |S| < n$ shifts are bad. $\square$

### 5.2 Colouring form of rotation merging (Lemma 21)

Translating vertices by $\delta \in \mathbb{Z}/n\mathbb{Z}$ is an automorphism of every circulant graph (`circulantGraph_translate_iso`) and translates the support of each colour class by $+\delta$ (`isKEcdColoring_translate_circulant`).

**Theorem 5.2 (Rotation merging)** (`CirculantEvenCycles.circulant_rotation_merging`).
*Let $T_0, \dots, T_{r-1} \subseteq \mathbb{Z}/n\mathbb{Z}$ generate edge-disjoint circulant graphs $G_i = \mathrm{Circ}_n(T_i)$. Suppose each $G_i$ admits a local $k_i$-ecd colouring $f_i$ with a designated class $c_i$ whose support $S_i$ satisfies $|S_i| \sum_{j < i} |S_j| < n$ for all $i$. Then $\mathrm{Circ}_n(\bigcup_i T_i)$ admits a $(1 + \sum_i (k_i - 1))$-ecd.*

*Proof.* Choose shifts $\delta_i$ via Lemma 5.1 so the translated supports $S_i + \delta_i$ are pairwise disjoint, and replace each $f_i$ by its $\delta_i$-translate. Remap all designated classes $c_i$ into a single shared class $0$ (preserving the local degree-2 condition because their supports are disjoint) and remap the remaining $k_i - 1$ classes of each factor $G_i$ into disjoint contiguous class blocks. The combined colouring satisfies `IsKEcdColoring` for $1 + \sum_i (k_i - 1)$ classes, so Proposition 2.1 produces the desired ecd. $\square$

### 5.3 Paired small-support packing and Theorem 4

Given $S \subseteq \{1, \dots, \lfloor (n - 1)/2 \rfloor\}$ of cardinality $2r$ ($r \ge 1$) for odd $n$, sort $S$ into $r$ disjoint generator pairs $(a_t, b_t)$ with $a_t < b_t$. If each pair $C_n(a_t, b_t)$ admits a local 3-ecd colouring with third-class support at most $B$ and $B^2 (r - 1) < n$, then for every $i < r$,
$$|S_i| \sum_{j < i} |S_j| \le B \cdot (i B) \le B^2 (r - 1) < n,$$
so Theorem 5.2 yields a $(1 + 2r)$-ecd (`circulant_four_r_paired_small_support_ecdIndex`, `circulant_four_r_gen_list_ecdIndex`, `circulant_four_r_finset_ecdIndex`). Matching this upper bound against the lower bound of Theorem 3 gives $\mathrm{ecdIndex}(\mathrm{Circ}_n(S)) = 2r + 1$.

Setting $B = 8$ and supplying the bounded-support colourings from Theorem 3.1 proves `circulant_four_r_invertible_large_ecdIndex` whenever $64(r - 1) < n$. When $n = p \ge 7$ is prime, every $x$ with $0 < x < p$ is coprime to $p$, yielding `circulant_four_r_prime_large_ecdIndex`. $\blacksquare$

---

## 6. Cross-reference table

| Mathematical result | Lean file | Declaration (`CirculantEvenCycles.*`) |
|---|---|---|
| Core definitions (`activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`, `circulantGraph`, `circulantFour`) | `Challenge.lean`, `CirculantEvenCycles/ChallengeDefs.lean` | `activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`, `circulantGraph`, `circulantFourZ`, `circulantFour` |
| Proposition 2.1 (local $k$-ecd colouring sufficiency, Prop. 2) | `CirculantEvenCycles/Defs.lean` | `IsKEcdColoring`, `classSupport`, `isKEcdColoring_imp_hasKEcd`, `isKEcdColoring_of_iso`, `classSupport_of_iso` |
| Odd-order obstructions and $K_5$ (Prop. 4) | `CirculantEvenCycles/Defs.lean` | `isEvenCycle_four_le_card`, `isEvenCycle_edge_card_eq_active_card`, `odd_order_four_r_plus_two_not_hasEcd`, `odd_order_two_k_regular_not_hasKEcd`, `odd_order_two_k_regular_ecdIndex_ge`, `k5_not_hasEcd`, `k5_ecdIndex_eq_top` |
| Circulant symmetries, regularity, $C_5(1, 2) \cong K_5$, step-bijection criterion | `CirculantEvenCycles/PathColoring.lean` | `circulantFourZ_symm`, `circulantFourZ_neg_right`, `circulantFourZ_mul_unit`, `circulantGraph_regular`, `circulantFour_regular`, `circulantFour_five_iso_top`, `circulantFour_five_ecdIndex_eq_top`, `ValidFourTuple`, `exists_isKEcdColoring_three_of_stepBijs` |
| Twisted torus and isomorphism $C_n(a, b) \cong T(L, d, s)$ | `CirculantEvenCycles/PathColoring.lean` | `horizStep`, `vertStep`, `twistedTorusGraph`, `exists_isKEcdColoring_three_twistedTorus`, `exists_twist_param`, `circulantFourEquivTwistedTorus` |
| Theorem 3.1 (invertible 4-regular support $\le 8$) | `CirculantEvenCycles/Invertible.lean` | `rectOneColoring`, `rectTwoColoring`, `twoQuadsColoring`, `circulantFour_one_S_hasThreeEcd_support_le_eight`, `circulantFour_invertible_hasThreeEcd_support_le_eight`, `circulantFour_invertible_hasThreeEcd` |
| Non-invertible 4-regular 3-ecd via five twisted-torus regimes | `CirculantEvenCycles/TwistedTorus.lean` | `twistedTorus_unitPred_hasThreeEcd`, `twistedTorus_widthFive_hasThreeEcd`, `twistedTorus_untwisted_hasThreeEcd`, `twistedTorus_coprime_hasThreeEcd`, `twistedTorus_composite_hasThreeEcd`, `circulantFour_noninvertible_hasThreeEcd` |
| Lemma 5.1, Theorem 5.2 (Lemma 21), paired packing (generalizing Cor. 24) | `CirculantEvenCycles/PairPacking.lean` | `exists_disjoint_translate_single`, `exists_disjoint_translates`, `circulantGraph_translate_iso`, `isKEcdColoring_translate_circulant`, `circulant_rotation_merging`, `circulant_four_r_paired_small_support_ecdIndex`, `circulant_four_r_gen_list_ecdIndex`, `circulant_four_r_finset_ecdIndex` |
| Theorem 1 (connectivity of $C_n(a, b)$) | `Challenge.lean`, `CirculantEvenCycles/MainTheorems.lean` | `circulantFour_connected_iff_gcd_eq_one` |
| Theorem 2 (complete $r = 1$ resolution of Conjecture 5) | `Challenge.lean`, `CirculantEvenCycles/MainTheorems.lean` | `circulantFour_odd_hasThreeEcd`, `circulantFour_odd_ecdIndex_eq_three`, `circulantFour_odd_connected_ecdIndex_eq_three`, `circulantFour_odd_complete_classification` |
| Theorem 3 (odd-order circulant obstructions, Prop. 18) | `Challenge.lean`, `CirculantEvenCycles/MainTheorems.lean` | `circulant_odd_four_r_plus_two_not_hasEcd`, `circulant_odd_four_r_ecdIndex_ge` |
| Theorem 4 ($4r$-regular invertible and prime-order theorems) | `Challenge.lean`, `CirculantEvenCycles/MainTheorems.lean` | `circulant_four_r_invertible_large_ecdIndex`, `circulant_four_r_prime_large_ecdIndex` |

---

## 7. References and verification note

- A. Diko and J. Mazak, *Even cycle decompositions of small regular graphs*, `arXiv:2611.41240v1` (November 2026). [arXiv:2611.41240v1](https://arxiv.org/abs/2611.41240v1)

**Verification and disclosure.** The formalization in `Challenge.lean`, `Solution.lean`, and `CirculantEvenCycles/*.lean` compiles sorry-free under Lean `v4.35.0` using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with automated assistance under human supervision and audited against `arXiv:2611.41240v1`; no independent human peer review has been performed yet.
