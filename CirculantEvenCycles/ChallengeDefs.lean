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
# Shared Core Definitions for Circulant Even Cycle Decompositions

Core definitions for even cycle decompositions (`activeVerts`, `IsEvenCycle`, `HasEcd`,
`HasKEcd`, `ecdIndex`) and circulant graphs (`circulantGraph`, `circulantFourZ`,
`circulantFour`). Kept with minimal imports and byte-identical declarations matching
`Challenge.lean`.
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

end CirculantEvenCycles
