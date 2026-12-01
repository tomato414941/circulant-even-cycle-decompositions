module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Even Cycle Decompositions of Odd-Order Circulant Graphs

An even cycle decomposition (ecd) of a finite simple graph `G` is an edge-disjoint partition
of `G` into cycles of even length (`HasEcd`). A `k`-ecd (`HasKEcd`) groups those even cycles
into `k` classes of pairwise vertex-disjoint cycles, and the ecd index `ecdIndex G : ℕ∞` is
the minimum `k` for which `G` admits a `k`-ecd (or `⊤` if `G` admits no ecd).

This challenge states eight theorems on odd-order circulant graphs `circulantGraph` and
4-regular circulant graphs `circulantFour`, resolving the complete `r = 1` case of Conjecture 5
of Alex Diko and Ján Mazák, "Even cycle decompositions of small regular graphs"
(`arXiv:2611.41240v1`, November 2026), together with the odd-order parity obstructions
(Proposition 18) and `4r`-regular invertible and prime-order rotation-merging theorems:

1. `circulantFour_connected_iff_gcd_eq_one`
2. `circulantFour_odd_complete_classification`
3. `circulantFour_odd_ecdIndex_eq_three`
4. `circulantFour_odd_connected_ecdIndex_eq_three`
5. `circulant_odd_four_r_plus_two_not_hasEcd`
6. `circulant_odd_four_r_ecdIndex_ge`
7. `circulant_four_r_invertible_large_ecdIndex`
8. `circulant_four_r_prime_large_ecdIndex`
-/

set_option autoImplicit false

@[expose] public section

namespace CirculantEvenCycles

open SimpleGraph

/-- The set of vertices incident to at least one edge of `G`. -/
def activeVerts {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | ∃ w, G.Adj v w}

open Classical in
/-- A subgraph `C` is an even cycle if its active vertex set is nonempty and of even size,
every active vertex has degree `2` in `C`, and any two active vertices are connected in `C`. -/
def IsEvenCycle {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop :=
  (activeVerts C).Nonempty ∧
  Even (Finset.univ.filter (fun v => v ∈ activeVerts C)).card ∧
  (∀ v ∈ activeVerts C, (C.neighborFinset v).card = 2) ∧
  (∀ u ∈ activeVerts C, ∀ w ∈ activeVerts C, C.Reachable u w)

/-- `G` admits an even cycle decomposition: an edge-disjoint partition into even cycles. -/
def HasEcd {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (C : Fin m → SimpleGraph V),
    (∀ j, C j ≤ G ∧ IsEvenCycle (C j)) ∧
    (∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v)

/-- `G` admits a `k`-ecd: an even cycle decomposition whose cycles are partitioned into `k`
classes of pairwise vertex-disjoint cycles. -/
def HasKEcd {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → SimpleGraph V) (cls : Fin m → Fin k),
    (∀ j, C j ≤ G ∧ IsEvenCycle (C j)) ∧
    (∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → cls j₁ = cls j₂ →
      Disjoint (activeVerts (C j₁)) (activeVerts (C j₂)))

/-- The ecd index of `G`: the least `k : ℕ` such that `G` admits a `k`-ecd, or `⊤` if `G`
admits no even cycle decomposition. -/
noncomputable def ecdIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasKEcd G n}

/-- The circulant graph on `ZMod n` with connection set `S`. -/
def circulantGraph (n : ℕ) (S : Finset (ZMod n)) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (v - u ∈ S ∨ u - v ∈ S)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The 4-regular-type circulant graph on `ZMod n` with generators `a, b : ZMod n`. -/
def circulantFourZ (n : ℕ) (a b : ZMod n) : SimpleGraph (ZMod n) :=
  circulantGraph n {a, b}

/-- The circulant graph `C_n(a, b)` on `ZMod n` with natural-number generators `a, b`. -/
def circulantFour (n a b : ℕ) : SimpleGraph (ZMod n) :=
  circulantFourZ n (a : ZMod n) (b : ZMod n)

/-- A 4-regular simple circulant graph `C_n(a, b)` with `0 < a < b` and `2 * b < n` is connected
if and only if `Nat.gcd n (Nat.gcd a b) = 1`. -/
theorem circulantFour_connected_iff_gcd_eq_one {n a b : ℕ} [NeZero n]
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n) :
    (circulantFour n a b).Connected ↔ Nat.gcd n (Nat.gcd a b) = 1 := by
  sorry

/-- Complete `r = 1` classification for Conjecture 5 of Diko and Mazák (`arXiv:2611.41240v1`):
every connected simple 4-regular circulant graph `C_n(a, b)` of odd order is either `C_5(1, 2)`
(isomorphic to `K_5`, which has no ecd and ecd index `⊤`) or has `n ≥ 7` and ecd index `3`. -/
theorem circulantFour_odd_complete_classification {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : (circulantFour n a b).Connected) :
    (n = 5 ∧ a = 1 ∧ b = 2 ∧ ecdIndex (circulantFour n a b) = ⊤) ∨
    (7 ≤ n ∧ ecdIndex (circulantFour n a b) = (3 : ℕ)) := by
  sorry

/-- Every connected simple 4-regular circulant graph `C_n(a, b)` of odd order `n ≥ 7`
has ecd index `3`. -/
theorem circulantFour_odd_ecdIndex_eq_three {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) :
    ecdIndex (circulantFour n a b) = (3 : ℕ) := by
  sorry

/-- Graph-connectivity form of `circulantFour_odd_ecdIndex_eq_three`. -/
theorem circulantFour_odd_connected_ecdIndex_eq_three {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : (circulantFour n a b).Connected) :
    ecdIndex (circulantFour n a b) = (3 : ℕ) := by
  sorry

/-- Every simple `(4r + 2)`-regular circulant graph of odd order has an odd number of edges
and therefore admits no even cycle decomposition (Proposition 18 of `arXiv:2611.41240v1`). -/
theorem circulant_odd_four_r_plus_two_not_hasEcd {n r : ℕ} [NeZero n]
    (hodd : Odd n) (S : Finset ℕ) (hcard : S.card = 2 * r + 1)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n) :
    ¬ HasEcd (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) := by
  sorry

/-- Every simple `4r`-regular circulant graph of odd order has ecd index at least `2r + 1`
(Proposition 4 and Proposition 18 of `arXiv:2611.41240v1`). -/
theorem circulant_odd_four_r_ecdIndex_ge {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n) :
    ((2 * r + 1 : ℕ) : ℕ∞) ≤
      ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) := by
  sorry

/-- Every simple `4r`-regular circulant graph of odd order `n ≥ 7` with `64 * (r - 1) < n`
whose `2r` generators are all invertible modulo `n` has ecd index `2r + 1`. -/
theorem circulant_four_r_invertible_large_ecdIndex {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hn : 7 ≤ n) (hnr : 64 * (r - 1) < n)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) :
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  sorry

/-- Every simple `4r`-regular circulant graph of prime order `p ≥ 7` with `64 * (r - 1) < p`
has ecd index `2r + 1`. -/
theorem circulant_four_r_prime_large_ecdIndex {p r : ℕ} [NeZero p]
    (hr : 1 ≤ r) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hpr : 64 * (r - 1) < p)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < p) :
    ecdIndex (circulantGraph p (S.image (fun x : ℕ => (x : ZMod p)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  sorry

end CirculantEvenCycles
