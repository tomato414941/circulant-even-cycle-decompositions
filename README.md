# Circulant even cycle decompositions (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization of even cycle decompositions (ecds) and the ecd index of odd-order circulant graphs. It resolves the `r = 1` case of Conjecture 5 of Alex Diko and Jan Mazak, *Even cycle decompositions of small regular graphs* ([`arXiv:2611.41240v1`](https://arxiv.org/abs/2611.41240v1), November 2026), proves the odd-order parity obstructions of Proposition 18, and establishes `4r`-regular invertible and prime-order theorems via a universal bounded-support construction and rotation merging.

## Main statements

An even cycle decomposition (`HasEcd G`) of a finite simple graph `G` is an edge-disjoint partition of `G` into cycles of even length (`IsEvenCycle`). A `k`-ecd (`HasKEcd G k`) groups those cycles into `k` classes of pairwise vertex-disjoint cycles. The ecd index `ecdIndex G : ℕ∞` is the infimum of all `k : ℕ` for which `G` admits a `k`-ecd, or `⊤` when `G` admits no ecd.

For `n : ℕ` and a connection set `S : Finset (ZMod n)`, `circulantGraph n S` is the simple circulant graph on `ZMod n` where distinct vertices `u` and `v` are adjacent whenever `v - u ∈ S` or `u - v ∈ S`. For generators `a, b : ℕ`, `circulantFour n a b` is `circulantGraph n {(a : ZMod n), (b : ZMod n)}`.

In Section 8 of `arXiv:2611.41240v1`, Diko and Mazak state Conjecture 5: for every `r ≥ 1`, every connected simple `4r`-regular circulant graph of odd order has ecd index `2r + 1`, with the sole exception of `K_5`, which has no ecd. For `r = 1`, the paper established only the same-parity invertible case (Theorem 19) and the two families `C_n(1, 2)` and `C_n(1, 3)` (Theorem 20).

The eight compared theorems in `comparator.json` are:

1. `CirculantEvenCycles.circulantFour_connected_iff_gcd_eq_one`. A simple 4-regular circulant `C_n(a, b)` with `0 < a < b` and `2 * b < n` is connected if and only if `Nat.gcd n (Nat.gcd a b) = 1`.
2. `CirculantEvenCycles.circulantFour_odd_complete_classification`. Complete `r = 1` case of Conjecture 5. Every connected simple 4-regular circulant `C_n(a, b)` of odd order is either `C_5(1, 2)` (isomorphic to `K_5`, with `ecdIndex = ⊤`) or satisfies `7 ≤ n` and `ecdIndex (circulantFour n a b) = 3`.
3. `CirculantEvenCycles.circulantFour_odd_ecdIndex_eq_three`. Direct arithmetic connectivity form (`Nat.gcd n (Nat.gcd a b) = 1`) giving `ecdIndex (circulantFour n a b) = 3` for odd `n ≥ 7`.
4. `CirculantEvenCycles.circulantFour_odd_connected_ecdIndex_eq_three`. Graph connectivity form (`(circulantFour n a b).Connected`) giving `ecdIndex (circulantFour n a b) = 3` for odd `n ≥ 7`.
5. `CirculantEvenCycles.circulant_odd_four_r_plus_two_not_hasEcd`. Proposition 18 odd-order non-existence. Every simple `(4r + 2)`-regular circulant of odd order has an odd edge count and admits no ecd.
6. `CirculantEvenCycles.circulant_odd_four_r_ecdIndex_ge`. Proposition 4 and Proposition 18 lower bound. Every simple `4r`-regular circulant of odd order with `1 ≤ r` has `ecdIndex ≥ 2r + 1`.
7. `CirculantEvenCycles.circulant_four_r_invertible_large_ecdIndex`. Every simple `4r`-regular circulant of odd order `n ≥ 7` with `64 * (r - 1) < n` and all `2r` generators coprime to `n` has `ecdIndex = 2r + 1`.
8. `CirculantEvenCycles.circulant_four_r_prime_large_ecdIndex`. Every simple `4r`-regular circulant of prime order `p ≥ 7` with `64 * (r - 1) < p` has `ecdIndex = 2r + 1`.

### Scope and remaining open problems

Full Conjecture 5 for arbitrary connected simple `4r`-regular odd-order circulants with `r ≥ 2` remains open, including small orders `n ≤ 64 * (r - 1)` and circulants with non-invertible generators. Whether a universal constant bounds the minimum third-class vertex support across all connected simple 4-regular odd-order circulants `C_n(a, b)` with `n ≥ 7`, including non-invertible pairs, also remains open.

## Repository layout

- `Challenge.lean`. Minimal Mathlib-only statement module defining `activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`, `circulantGraph`, `circulantFourZ`, `circulantFour`, and the eight compared theorems with `sorry`.
- `Solution.lean`. Imports `CirculantEvenCycles` and provides sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `CirculantEvenCycles.lean`. Root library module re-exporting all seven submodules.
- `CirculantEvenCycles/ChallengeDefs.lean`. Shared core definitions kept byte-identical to `Challenge.lean` with identical minimal imports.
- `CirculantEvenCycles/Defs.lean`. Properties of `HasEcd`, `HasKEcd`, and `ecdIndex`, graph isomorphism invariance, the sufficiency direction of the local `k`-ecd colouring characterization (`IsKEcdColoring`, `isKEcdColoring_imp_hasKEcd`, Proposition 2), `classSupport`, general odd-order parity obstructions (`odd_order_four_r_plus_two_not_hasEcd`, `odd_order_two_k_regular_ecdIndex_ge`, Proposition 4), and `k5_ecdIndex_eq_top`.
- `CirculantEvenCycles/PathColoring.lean`. Symmetries and regularity of circulant graphs, `C_5(1, 2) ≃g K_5`, the step-bijection local 4-tuple criterion (`ValidFourTuple`, `exists_isKEcdColoring_three_of_stepBijs`), and the twisted-torus isomorphism (`circulantFourEquivTwistedTorus`).
- `CirculantEvenCycles/Invertible.lean`. Normalization of invertible pairs `C_n(a, b)` to `C_n(1, S)` and three closed-form 3-ecd colourings (`rectOneColoring`, `rectTwoColoring`, `twoQuadsColoring`) proving `circulantFour_invertible_hasThreeEcd_support_le_eight` and `circulantFour_invertible_hasThreeEcd`.
- `CirculantEvenCycles/TwistedTorus.lean`. Closed-form 3-ecd colourings for all five twisted-torus regimes (`twistedTorus_unitPred_hasThreeEcd`, `twistedTorus_widthFive_hasThreeEcd`, `twistedTorus_untwisted_hasThreeEcd`, `twistedTorus_coprime_hasThreeEcd`, `twistedTorus_composite_hasThreeEcd`) proving `circulantFour_noninvertible_hasThreeEcd`.
- `CirculantEvenCycles/PairPacking.lean`. Disjoint-translate pigeonhole lemmas in `ZMod n`, translation action on `classSupport`, the colouring form of rotation merging (`circulant_rotation_merging`, Lemma 21), and paired small-support packing (`circulant_four_r_paired_small_support_ecdIndex`, `circulant_four_r_gen_list_ecdIndex`, `circulant_four_r_finset_ecdIndex`).
- `CirculantEvenCycles/MainTheorems.lean`. Proof of `circulantFour_connected_iff_gcd_eq_one` and all eight exported theorems.
- `comparator.json`. Palomar Comparator configuration.
- `formalization.yaml`. Structured provenance, scope, automation, and review metadata (`v0.4`).
- `PROOF.md`. Self-contained mathematical proof note with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for a full mathematical exposition with Lean declaration links.

1. **Local colouring criterion and parity obstructions (`CirculantEvenCycles/Defs.lean`, `CirculantEvenCycles/PathColoring.lean`).** A `2k`-edge colouring satisfying `IsKEcdColoring` partitions each colour class into connected components of degree 2 that admit a fixed-point-free involution, so every component is an even cycle (`isKEcdColoring_imp_hasKEcd`). For degree-4 graphs generated by two step bijections, checking `ValidFourTuple` at every vertex suffices (`exists_isKEcdColoring_three_of_stepBijs`). Counting edges modulo 2 rules out ecds for odd-order `(4r + 2)`-regular graphs and `K_5`, and vertex-parity counting in any colour class yields the `2r + 1` lower bound for odd-order `4r`-regular graphs.
2. **Invertible 4-regular circulants with third-class support at most 8 (`CirculantEvenCycles/Invertible.lean`).** Unit rescaling and sign reflection reduce any odd-order invertible pair `C_n(a, b)` with `n ≥ 7` to `C_n(1, S)` with `2 ≤ S < n / 2` and modular inverse `T`. Three closed-form step-bijection colourings cover every `(S, T)` parity and half-range case (`rectOneColoring` with support at most 4, `rectTwoColoring` with support at most 6, and `twoQuadsColoring` with support at most 8).
3. **Non-invertible 4-regular circulants via twisted tori (`CirculantEvenCycles/TwistedTorus.lean`).** Ordering generators so `d = gcd(a, n) ≥ gcd(b, n)` with `d ≥ 3` and `L = n / d ≥ 3` odd, `circulantFourEquivTwistedTorus` identifies `C_n(a, b)` with the twisted torus `T(L, d, s)` where `s < L` and `gcd(s, L) = gcd(b, n) < d`. Five explicit closed-form 3-ecd colourings resolve every regime (`s = 0`, `s ∈ {1, L - 1}`, `(L, s) = (5, 2)`, coprime `2 ≤ s < L / 2` with `L ≥ 7`, and composite `3 ≤ gcd(s, L) < d`).
4. **Rotation merging for `4r`-regular circulants (`CirculantEvenCycles/PairPacking.lean`, `CirculantEvenCycles/MainTheorems.lean`).** Pairing the `2r` generators into `r` invertible 4-regular factors each with third-class support at most 8, the `ZMod n` disjoint-translate pigeonhole lemma (`exists_disjoint_translates`) shifts their third colour classes onto pairwise disjoint vertex sets whenever `64 * (r - 1) < n`. Merging all `r` shifted third classes into one colour class produces a `(2r + 1)`-ecd, matching the lower bound.

## Prior art and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/c4a4252442c272b6810f2bbac597b44b30040621/TruthMines/CirculantEvenCycles) (commit `c4a4252442c272b6810f2bbac597b44b30040621`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Alex Diko and Jan Mazak ([`arXiv:2611.41240v1`](https://arxiv.org/abs/2611.41240v1), November 2026) introduced the ecd index, proved Propositions 2, 4, and 18, Theorems 19 and 20, Lemma 21, and Corollary 24, and stated Conjecture 5.
- A prior-art check on 2026-12-01 across 8 venues (arXiv, OpenAlex, Palomar, LeftToSolve, GitHub issues, GitHub repositories, GitHub code, and upstream PRs/issues) returned `arXiv:2611.41240v1` and unrelated entries, finding no prior proof or Lean 4 formalization of the full `r = 1` case of Conjecture 5 or the invertible and prime-order `4r`-regular theorems. A search across indexed venues does not establish global novelty beyond those venues and query date.
- An automated audit reviewed definitions, theorem statements, and proof steps against `arXiv:2611.41240v1`. No independent human peer review has been performed yet.

## Building and verifying

Run these commands from the repository root:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```
