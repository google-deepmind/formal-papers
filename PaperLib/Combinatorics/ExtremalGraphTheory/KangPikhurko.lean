module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Non-Bipartite Triangle-Free Graphs (Erdős–Gallai, Andrásfai, Kang–Pikhurko)

This module characterizes the extremal family of finite non-bipartite triangle-free simple graphs
achieving the Erdős–Gallai / Andrásfai edge bound `⌊(n - 1)² / 4⌋ + 1`, following the
characterization of Kang and Pikhurko (2005).

Every such extremal graph on `n ≥ 5` vertices arises from the bipartite Turán graph `T(n - 1, 2)`
with balanced bipartition `(A, B)` (`|A| + |B| = n - 1`, `||A| - |B|| ≤ 1`) by choosing a vertex
`a₁ ∈ A` and a nontrivial partition `B = B' ⊔ B''` (`B'`, `B''` nonempty), deleting all edges
between `a₁` and `B'`, and adjoining a new vertex `a₂` with neighborhood `{a₁} ∪ B'`.
Equivalently, it is a complete blow-up of the 5-cycle `C₅` with part sizes
`(|A₀|, |B'|, 1, 1, |B''|)` satisfying `A₀, B', B''` nonempty and
`|(|A₀| + 1) - (|B'| + |B''|)| ≤ 1`.

## Main declarations

- `SimpleGraph.IsKangPikhurkoGraph`: predicate defining the Kang–Pikhurko extremal graph family.
- `SimpleGraph.isKangPikhurkoGraph_def`, `SimpleGraph.isKangPikhurkoGraph_iff`: definitional and
  logical unfolding lemmas.
- `SimpleGraph.isKangPikhurkoGraph_iff_from_turan`: equivalence with the construction from
  `SimpleGraph.turanGraph (Fintype.card V - 1) 2`.
- `SimpleGraph.IsKangPikhurkoGraph.five_le_card`,
  `SimpleGraph.IsKangPikhurkoGraph.cliqueFree_three`,
  `SimpleGraph.IsKangPikhurkoGraph.not_isBipartite`,
  `SimpleGraph.IsKangPikhurkoGraph.card_edgeFinset_eq`,
  `SimpleGraph.Iso.isKangPikhurkoGraph_iff`: structural properties and isomorphism invariance.
- `SimpleGraph.isKangPikhurkoGraph_cycleGraph_five`: non-vacuity witness on `C₅`.
- `SimpleGraph.five_le_card_of_not_isBipartite_of_cliqueFree_three`: every non-bipartite
  triangle-free finite simple graph has at least `5` vertices.
- `SimpleGraph.card_edgeFinset_le_of_not_isBipartite_cliqueFree_three`: exact natural-number
  Erdős–Gallai / Andrásfai bound `G.edgeFinset.card ≤ (n - 1) ^ 2 / 4 + 1`.
- `SimpleGraph.card_edgeFinset_eq_iff_isKangPikhurkoGraph`: Kang–Pikhurko (2005) characterization
  of equality in the non-bipartite triangle-free edge bound.

## References

- P. Erdős, *On a theorem of Rademacher–Turán*, Illinois J. Math. **6** (1962), 122–127.
- B. Andrásfai, *Über ein Extremalproblem der Graphentheorie*, Acta Math. Acad. Sci. Hungar.
  **13** (1962), 443–455.
- M. Kang and O. Pikhurko, *Maximum $K_{r+1}$-free graphs which are not $r$-partite*,
  Mat. Stud. **24** (2005), 12–20.
* Zhen He, Nika Salia, Casey Tompkins, Xiutao Zhu, *Turán-Type Extremal Results for Distance-$k$
  Graphs*, arXiv:2604.28060 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. The Kang–Pikhurko Extremal Family and Structural API -/

/-- A finite simple graph `G` on `V` is a **Kang–Pikhurko graph** if `V` partitions into two
distinct vertices `a₁, a₂` and three nonempty pairwise disjoint subsets `A₀, B', B''` satisfying
the balance condition `|(|A₀| + 1) - (|B'| + |B''|)| ≤ 1` (written in `ℕ` as
`A₀.card ≤ B'.card + B''.card ∧ B'.card + B''.card ≤ A₀.card + 2`) such that the edges of `G` are
precisely those between `A₀` and `B' ∪ B''`, between `a₁` and `B''`, and between `a₂` and
`{a₁} ∪ B'`. -/
def IsKangPikhurkoGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (a₁ a₂ : V) (A₀ B' B'' : Finset V),
    a₁ ≠ a₂ ∧
    a₁ ∉ A₀ ∧ a₁ ∉ B' ∧ a₁ ∉ B'' ∧
    a₂ ∉ A₀ ∧ a₂ ∉ B' ∧ a₂ ∉ B'' ∧
    Disjoint A₀ B' ∧ Disjoint A₀ B'' ∧ Disjoint B' B'' ∧
    A₀.card + B'.card + B''.card + 2 = Fintype.card V ∧
    A₀.Nonempty ∧ B'.Nonempty ∧ B''.Nonempty ∧
    A₀.card ≤ B'.card + B''.card ∧ B'.card + B''.card ≤ A₀.card + 2 ∧
    ∀ u w : V, G.Adj u w ↔
      (u ∈ A₀ ∧ (w ∈ B' ∨ w ∈ B'')) ∨
      ((u ∈ B' ∨ u ∈ B'') ∧ w ∈ A₀) ∨
      (u = a₁ ∧ w ∈ B'') ∨
      (u ∈ B'' ∧ w = a₁) ∨
      (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
      ((u = a₁ ∨ u ∈ B') ∧ w = a₂)

/-- Definitional expansion of `SimpleGraph.IsKangPikhurkoGraph`. -/
theorem isKangPikhurkoGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsKangPikhurkoGraph =
      (∃ (a₁ a₂ : V) (A₀ B' B'' : Finset V),
        a₁ ≠ a₂ ∧
        a₁ ∉ A₀ ∧ a₁ ∉ B' ∧ a₁ ∉ B'' ∧
        a₂ ∉ A₀ ∧ a₂ ∉ B' ∧ a₂ ∉ B'' ∧
        Disjoint A₀ B' ∧ Disjoint A₀ B'' ∧ Disjoint B' B'' ∧
        A₀.card + B'.card + B''.card + 2 = Fintype.card V ∧
        A₀.Nonempty ∧ B'.Nonempty ∧ B''.Nonempty ∧
        A₀.card ≤ B'.card + B''.card ∧ B'.card + B''.card ≤ A₀.card + 2 ∧
        ∀ u w : V, G.Adj u w ↔
          (u ∈ A₀ ∧ (w ∈ B' ∨ w ∈ B'')) ∨
          ((u ∈ B' ∨ u ∈ B'') ∧ w ∈ A₀) ∨
          (u = a₁ ∧ w ∈ B'') ∨
          (u ∈ B'' ∧ w = a₁) ∨
          (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
          ((u = a₁ ∨ u ∈ B') ∧ w = a₂)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsKangPikhurkoGraph`. -/
theorem isKangPikhurkoGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsKangPikhurkoGraph ↔
      ∃ (a₁ a₂ : V) (A₀ B' B'' : Finset V),
        a₁ ≠ a₂ ∧
        a₁ ∉ A₀ ∧ a₁ ∉ B' ∧ a₁ ∉ B'' ∧
        a₂ ∉ A₀ ∧ a₂ ∉ B' ∧ a₂ ∉ B'' ∧
        Disjoint A₀ B' ∧ Disjoint A₀ B'' ∧ Disjoint B' B'' ∧
        A₀.card + B'.card + B''.card + 2 = Fintype.card V ∧
        A₀.Nonempty ∧ B'.Nonempty ∧ B''.Nonempty ∧
        A₀.card ≤ B'.card + B''.card ∧ B'.card + B''.card ≤ A₀.card + 2 ∧
        ∀ u w : V, G.Adj u w ↔
          (u ∈ A₀ ∧ (w ∈ B' ∨ w ∈ B'')) ∨
          ((u ∈ B' ∨ u ∈ B'') ∧ w ∈ A₀) ∨
          (u = a₁ ∧ w ∈ B'') ∨
          (u ∈ B'' ∧ w = a₁) ∨
          (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
          ((u = a₁ ∨ u ∈ B') ∧ w = a₂) :=
  Iff.rfl

private lemma mul_eq_sq_div_four_iff {p q : ℕ} :
    p * q = (p + q) ^ 2 / 4 ↔ p ≤ q + 1 ∧ q ≤ p + 1 := by
  constructor
  · intro h
    have h4 : (p + q) ^ 2 ≤ 4 * (p * q) + 3 := by omega
    have hsq : ((p : ℤ) - q) ^ 2 ≤ 3 := by
      have : ((p : ℤ) + q) ^ 2 ≤ 4 * ((p : ℤ) * q) + 3 := by exact_mod_cast h4
      nlinarith
    have hdiff : (p : ℤ) - q ≤ 1 ∧ (q : ℤ) - p ≤ 1 := by
      constructor <;> nlinarith
    omega
  · rintro ⟨h1, h2⟩
    rcases (show p = q ∨ p = q + 1 ∨ q = p + 1 by omega) with rfl | rfl | rfl
    · have : (p + p) ^ 2 = (p * p) * 4 := by ring
      rw [this, Nat.mul_div_cancel _ (by omega)]
    · have : (q + 1 + q) ^ 2 = 1 + ((q + 1) * q) * 4 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by omega)]
      omega
    · have : (p + (p + 1)) ^ 2 = 1 + (p * (p + 1)) * 4 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by omega)]
      omega

private lemma mem_kp_partition_iff {V : Type*} [Fintype V]
    {a₁ a₂ : V} {A₀ B' B'' : Finset V}
    (hne : a₁ ≠ a₂) (ha₁A : a₁ ∉ A₀) (ha₁B' : a₁ ∉ B') (ha₁B'' : a₁ ∉ B'')
    (ha₂A : a₂ ∉ A₀) (ha₂B' : a₂ ∉ B') (ha₂B'' : a₂ ∉ B'')
    (hdAB' : Disjoint A₀ B') (hdAB'' : Disjoint A₀ B'') (hdB'B'' : Disjoint B' B'') :
    A₀.card + B'.card + B''.card + 2 = Fintype.card V ↔
      ∀ v : V, v ∈ A₀ ∨ v ∈ B' ∨ v ∈ B'' ∨ v = a₁ ∨ v = a₂ := by
  classical
  let U : Finset V := A₀ ∪ B' ∪ B'' ∪ {a₁, a₂}
  have hdisj1 : Disjoint (A₀ ∪ B') B'' := Finset.disjoint_union_left.mpr ⟨hdAB'', hdB'B''⟩
  have hdisj2 : Disjoint (A₀ ∪ B' ∪ B'') {a₁, a₂} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'']
  have hU_card : U.card = A₀.card + B'.card + B''.card + 2 := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdAB', Finset.card_pair hne]
  rw [← hU_card, Finset.card_eq_iff_eq_univ, Finset.ext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
    iff_true, or_assoc]

/-- Every Kang–Pikhurko graph has at least `5` vertices. -/
theorem IsKangPikhurkoGraph.five_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsKangPikhurkoGraph) : 5 ≤ Fintype.card V := by
  obtain ⟨_, _, A₀, B', B'', _, _, _, _, _, _, _, _, _, _, hcard, hA₀, hB', hB'', _⟩ := hG
  have := hA₀.card_pos
  have := hB'.card_pos
  have := hB''.card_pos
  omega

/-- Every Kang–Pikhurko graph is triangle-free. -/
theorem IsKangPikhurkoGraph.cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsKangPikhurkoGraph) : G.CliqueFree 3 := by
  classical
  obtain ⟨a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
    hdAB', hdAB'', hdB'B'', -, -, -, -, -, -, hadj⟩ := hG
  let φ : V → Fin 5 := fun v ↦
    if v ∈ A₀ then 0 else if v ∈ B' then 1 else if v = a₂ then 2 else if v = a₁ then 3 else 4
  have hφ_adj : ∀ u w : V, G.Adj u w → (cycleGraph 5).Adj (φ u) (φ w) := by
    intro u w huw
    have hdisj : ∀ x, (x ∈ A₀ → x ∉ B' ∧ x ≠ a₂ ∧ x ≠ a₁) ∧
        (x ∈ B' → x ∉ A₀ ∧ x ≠ a₂ ∧ x ≠ a₁) ∧
        (x ∈ B'' → x ∉ A₀ ∧ x ∉ B' ∧ x ≠ a₂ ∧ x ≠ a₁) := fun x ↦
      ⟨fun h ↦ ⟨Finset.disjoint_left.mp hdAB' h,
          fun h2 ↦ ha₂A (h2 ▸ h), fun h1 ↦ ha₁A (h1 ▸ h)⟩,
       fun h ↦ ⟨Finset.disjoint_right.mp hdAB' h,
          fun h2 ↦ ha₂B' (h2 ▸ h), fun h1 ↦ ha₁B' (h1 ▸ h)⟩,
       fun h ↦ ⟨Finset.disjoint_right.mp hdAB'' h, Finset.disjoint_right.mp hdB'B'' h,
          fun h2 ↦ ha₂B'' (h2 ▸ h), fun h1 ↦ ha₁B'' (h1 ▸ h)⟩⟩
    rw [hadj] at huw
    rcases huw with ⟨hu, hw | hw⟩ | ⟨hu | hu, hw⟩ | ⟨rfl, hw⟩ | ⟨hu, rfl⟩ |
        ⟨rfl, rfl | hw⟩ | ⟨rfl | hu, rfl⟩
    · simp only [φ, hu, hw, (hdisj w).2.1 hw, ↓reduceIte]; decide
    · simp only [φ, hu, (hdisj w).2.2 hw, ↓reduceIte]; decide
    · simp only [φ, hu, hw, (hdisj u).2.1 hu, ↓reduceIte]; decide
    · simp only [φ, hw, (hdisj u).2.2 hu, ↓reduceIte]; decide
    · simp only [φ, ha₁A, ha₁B', hne, (hdisj w).2.2 hw, ↓reduceIte]; decide
    · simp only [φ, ha₁A, ha₁B', hne, (hdisj u).2.2 hu, ↓reduceIte]; decide
    · simp only [φ, ha₁A, ha₁B', ha₂A, ha₂B', hne, ↓reduceIte]; decide
    · simp only [φ, ha₂A, ha₂B', hw, (hdisj w).2.1 hw, ↓reduceIte]; decide
    · simp only [φ, ha₁A, ha₁B', ha₂A, ha₂B', hne, ↓reduceIte]; decide
    · simp only [φ, ha₂A, ha₂B', hu, (hdisj u).2.1 hu, ↓reduceIte]; decide
  have hc5_tf : ∀ i j k : Fin 5,
      (cycleGraph 5).Adj i j → (cycleGraph 5).Adj j k → ¬ (cycleGraph 5).Adj i k := by decide
  intro s hs
  obtain ⟨hcl, hcard⟩ := G.isNClique_iff.mp hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  exact hc5_tf (φ x) (φ y) (φ z)
    (hφ_adj x y (hcl (by simp) (by simp) hxy))
    (hφ_adj y z (hcl (by simp) (by simp) hyz))
    (hφ_adj x z (hcl (by simp) (by simp) hxz))

/-- Every Kang–Pikhurko graph is non-bipartite (it contains an induced 5-cycle). -/
theorem IsKangPikhurkoGraph.not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsKangPikhurkoGraph) : ¬ G.IsBipartite := by
  obtain ⟨a₁, a₂, A₀, B', B'', -, -, -, -, -, -, -, -, -, -, -,
    ⟨a₀, ha₀⟩, ⟨b', hb'⟩, ⟨b'', hb''⟩, -, -, hadj⟩ := hG
  have h01 : G.Adj a₀ b' := (hadj _ _).mpr (Or.inl ⟨ha₀, Or.inl hb'⟩)
  have h12 : G.Adj b' a₂ := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨Or.inr hb', rfl⟩)))))
  have h23 : G.Adj a₂ a₁ := (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨rfl, Or.inl rfl⟩)))))
  have h34 : G.Adj a₁ b'' := (hadj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hb''⟩)))
  have h40 : G.Adj b'' a₀ := (hadj _ _).mpr (Or.inr (Or.inl ⟨Or.inr hb'', ha₀⟩))
  rintro ⟨f⟩
  have c01 : (f a₀).val ≠ (f b').val := fun h ↦ f.valid h01 (Fin.ext h)
  have c12 : (f b').val ≠ (f a₂).val := fun h ↦ f.valid h12 (Fin.ext h)
  have c23 : (f a₂).val ≠ (f a₁).val := fun h ↦ f.valid h23 (Fin.ext h)
  have c34 : (f a₁).val ≠ (f b'').val := fun h ↦ f.valid h34 (Fin.ext h)
  have c40 : (f b'').val ≠ (f a₀).val := fun h ↦ f.valid h40 (Fin.ext h)
  omega

/-- Every Kang–Pikhurko graph on `n` vertices has exactly `(n - 1) ^ 2 / 4 + 1` edges. -/
theorem IsKangPikhurkoGraph.card_edgeFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsKangPikhurkoGraph) :
    G.edgeFinset.card = (Fintype.card V - 1) ^ 2 / 4 + 1 := by
  classical
  obtain ⟨a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
    hdAB', hdAB'', hdB'B'', hcard, -, -, -, hbal1, hbal2, hadj⟩ := hG
  have hdisj : ∀ x, (x ∈ A₀ → x ∉ B' ∧ x ∉ B'' ∧ x ≠ a₁ ∧ x ≠ a₂) ∧
      (x ∈ B' → x ∉ A₀ ∧ x ∉ B'' ∧ x ≠ a₁ ∧ x ≠ a₂) ∧
      (x ∈ B'' → x ∉ A₀ ∧ x ∉ B' ∧ x ≠ a₁ ∧ x ≠ a₂) := fun x ↦
    ⟨fun h ↦ ⟨Finset.disjoint_left.mp hdAB' h, Finset.disjoint_left.mp hdAB'' h,
        fun h1 ↦ ha₁A (h1 ▸ h), fun h2 ↦ ha₂A (h2 ▸ h)⟩,
     fun h ↦ ⟨Finset.disjoint_right.mp hdAB' h, Finset.disjoint_left.mp hdB'B'' h,
        fun h1 ↦ ha₁B' (h1 ▸ h), fun h2 ↦ ha₂B' (h2 ▸ h)⟩,
     fun h ↦ ⟨Finset.disjoint_right.mp hdAB'' h, Finset.disjoint_right.mp hdB'B'' h,
        fun h1 ↦ ha₁B'' (h1 ▸ h), fun h2 ↦ ha₂B'' (h2 ▸ h)⟩⟩
  have hdegA₀ : ∀ v ∈ A₀, G.degree v = B'.card + B''.card := fun v hv ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdB'B'']
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, hadj, hv, (hdisj v).1 hv,
      false_and, or_false, true_and]
  have hdegB' : ∀ v ∈ B', G.degree v = A₀.card + 1 := fun v hv ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_insert_of_notMem ha₂A]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj, hv, (hdisj v).2.1 hv,
      false_and, false_or, or_false, true_and, or_true]
    exact or_comm
  have hdegB'' : ∀ v ∈ B'', G.degree v = A₀.card + 1 := fun v hv ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_insert_of_notMem ha₁A]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj, hv, (hdisj v).2.2 hv,
      false_and, false_or, or_false, true_and, or_true]
    exact or_comm
  have hdega₁ : G.degree a₁ = B''.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_insert_of_notMem ha₂B'']
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj, ha₁A, ha₁B', ha₁B'', hne,
      false_and, false_or, or_false, true_and]
    exact or_comm
  have hdega₂ : G.degree a₂ = B'.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_insert_of_notMem ha₁B']
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj, ha₂A, ha₂B', ha₂B'',
      hne.symm, false_and, false_or, or_false, true_and]
  have hpart := (mem_kp_partition_iff hne ha₁A ha₁B' ha₁B'' ha₂A ha₂B' ha₂B''
    hdAB' hdAB'' hdB'B'').mp hcard
  have huniv : A₀ ∪ B' ∪ B'' ∪ {a₁, a₂} = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true, or_assoc]; exact hpart v
  have hd1 : Disjoint (A₀ ∪ B') B'' := Finset.disjoint_union_left.mpr ⟨hdAB'', hdB'B''⟩
  have hd2 : Disjoint (A₀ ∪ B' ∪ B'') {a₁, a₂} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'']
  have hsum : 2 * G.edgeFinset.card = 2 * ((A₀.card + 1) * (B'.card + B''.card) + 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← huniv, Finset.sum_union hd2,
      Finset.sum_union hd1, Finset.sum_union hdAB', Finset.sum_pair hne,
      Finset.sum_congr rfl hdegA₀, Finset.sum_congr rfl hdegB', Finset.sum_congr rfl hdegB'',
      hdega₁, hdega₂, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hprod : (A₀.card + 1) * (B'.card + B''.card) =
      ((A₀.card + 1) + (B'.card + B''.card)) ^ 2 / 4 :=
    mul_eq_sq_div_four_iff.mpr ⟨by omega, by omega⟩
  have hn1 : Fintype.card V - 1 = (A₀.card + 1) + (B'.card + B''.card) := by omega
  rw [hn1, ← hprod]
  omega

private lemma IsKangPikhurkoGraph.map_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : G.IsKangPikhurkoGraph) :
    H.IsKangPikhurkoGraph := by
  obtain ⟨a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
    hdAB', hdAB'', hdB'B'', hcard, hA₀, hB', hB'', hbal1, hbal2, hadj⟩ := hG
  let emb : V ↪ W := e.toEquiv.toEmbedding
  have hmem : ∀ (s : Finset V) (x : V), e x ∈ s.map emb ↔ x ∈ s := fun s x ↦
    ⟨fun h ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h; exact e.injective hyx ▸ hy,
     fun h ↦ Finset.mem_map.mpr ⟨x, h, rfl⟩⟩
  refine ⟨e a₁, e a₂, A₀.map emb, B'.map emb, B''.map emb,
    e.injective.ne hne,
    (hmem A₀ a₁).not.mpr ha₁A, (hmem B' a₁).not.mpr ha₁B', (hmem B'' a₁).not.mpr ha₁B'',
    (hmem A₀ a₂).not.mpr ha₂A, (hmem B' a₂).not.mpr ha₂B', (hmem B'' a₂).not.mpr ha₂B'',
    Finset.disjoint_map emb |>.mpr hdAB', Finset.disjoint_map emb |>.mpr hdAB'',
    Finset.disjoint_map emb |>.mpr hdB'B'',
    by simpa [e.card_eq] using hcard,
    hA₀.map (f := emb), hB'.map (f := emb), hB''.map (f := emb),
    by simpa using hbal1, by simpa using hbal2, fun u w ↦ ?_⟩
  obtain ⟨u', rfl⟩ := e.surjective u
  obtain ⟨w', rfl⟩ := e.surjective w
  rw [e.map_rel_iff, hadj]
  simp only [hmem, e.injective.eq_iff]

/-- Graph isomorphisms preserve `SimpleGraph.IsKangPikhurkoGraph`. -/
theorem Iso.isKangPikhurkoGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsKangPikhurkoGraph ↔ H.IsKangPikhurkoGraph :=
  ⟨fun h ↦ h.map_iso e, fun h ↦ h.map_iso e.symm⟩

private lemma completeBipartite_turan_iff {V : Type*} [Fintype V] {a₂ : V} {A B : Finset V}
    (hdAB : Disjoint A B) (ha₂A : a₂ ∉ A) (ha₂B : a₂ ∉ B)
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v = a₂)
    (H : SimpleGraph {v : V // v ≠ a₂})
    (hH : ∀ x y : {v : V // v ≠ a₂}, H.Adj x y ↔
        (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) :
    Nonempty (H ≃g turanGraph (Fintype.card V - 1) 2) ↔
      A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by
  classical
  let emb : {v : V // v ≠ a₂} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A' : Finset {v : V // v ≠ a₂} := Finset.univ.filter fun x ↦ x.val ∈ A
  let B' : Finset {v : V // v ≠ a₂} := Finset.univ.filter fun x ↦ x.val ∈ B
  have hA'_card : A'.card = A.card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
    exact ⟨⟨v, fun h ↦ ha₂A (h ▸ hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hB'_card : B'.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
    exact ⟨⟨v, fun h ↦ ha₂B (h ▸ hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hdA'B' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.mp hdAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
  have huniv' : A' ∪ B' = Finset.univ := by
    ext x
    simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hcov x.val).imp_right fun h ↦ h.resolve_right x.property
  have hcardW : Fintype.card {v : V // v ≠ a₂} = Fintype.card V - 1 := by
    have h1 : Fintype.card {x : V // x = a₂} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1]
  have hAB_sum : A.card + B.card = Fintype.card V - 1 := by
    rw [← hA'_card, ← hB'_card, ← Finset.card_union_of_disjoint hdA'B', huniv', Finset.card_univ,
      hcardW]
  have hH_edges : H.edgeFinset.card = A.card * B.card := by
    have hdegA : ∀ x ∈ A', H.degree x = B'.card := fun x hx ↦ by
      have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
      have hxB : x.val ∉ B := Finset.disjoint_left.mp hdAB hxA
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, hH, hxA, hxB, true_and, false_and, or_false,
        B', Finset.mem_filter, Finset.mem_univ]
    have hdegB : ∀ x ∈ B', H.degree x = A'.card := fun x hx ↦ by
      have hxB : x.val ∈ B := (Finset.mem_filter.mp hx).2
      have hxA : x.val ∉ A := Finset.disjoint_right.mp hdAB hxB
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, hH, hxA, hxB, true_and, false_and, false_or,
        A', Finset.mem_filter, Finset.mem_univ]
    have hsum : 2 * H.edgeFinset.card = 2 * (A.card * B.card) := by
      rw [← H.sum_degrees_eq_twice_card_edges, ← huniv', Finset.sum_union hdA'B',
        Finset.sum_congr rfl hdegA, Finset.sum_congr rfl hdegB, Finset.sum_const,
        Finset.sum_const, smul_eq_mul, smul_eq_mul, hA'_card, hB'_card]
      ring
    omega
  have hH_tf : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨hcl, hcard⟩ := H.isNClique_iff.mp hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 := (hH x y).mp (hcl (by simp) (by simp) hxy)
    have h2 := (hH y z).mp (hcl (by simp) (by simp) hyz)
    have h3 := (hH x z).mp (hcl (by simp) (by simp) hxz)
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases h2 with ⟨hy', hz⟩ | ⟨hy', hz⟩ <;>
      rcases h3 with ⟨hx', hz'⟩ | ⟨hx', hz'⟩
    all_goals first
      | exact Finset.disjoint_left.mp hdAB hy' hy
      | exact Finset.disjoint_left.mp hdAB hx hx'
      | exact Finset.disjoint_left.mp hdAB hx' hx
      | exact Finset.disjoint_left.mp hdAB hy hy'
      | exact Finset.disjoint_left.mp hdAB hz hz'
      | exact Finset.disjoint_left.mp hdAB hz' hz
  constructor
  · rintro ⟨e⟩
    have heq := e.card_edgeFinset_eq
    change H.edgeFinset.card = turanNumber (Fintype.card V - 1) 2 at heq
    rw [turanNumber_two, hH_edges, ← hAB_sum] at heq
    exact mul_eq_sq_div_four_iff.mp heq
  · intro hbal
    have hmax : H.IsTuranMaximal 2 := by
      refine ⟨hH_tf, fun K _ hK ↦ ?_⟩
      have hle := hK.card_edgeFinset_le (r := 2)
      rw [hcardW, turanNumber_two, ← hAB_sum, ← mul_eq_sq_div_four_iff.mpr hbal,
        ← hH_edges] at hle
      exact hle
    have ⟨e⟩ := (isTuranMaximal_iff_nonempty_iso_turanGraph (G := H) (by omega : 0 < 2)).mp hmax
    rw [hcardW] at e
    exact ⟨e⟩

private lemma kp_adj_iff_turan_adj {V : Type*} {a₁ a₂ u w : V} {A₀ A B B' B'' : Finset V}
    (h1 : ∀ x y, (x ∈ A₀ ∧ (y ∈ B' ∨ y ∈ B'')) ∨ (x = a₁ ∧ y ∈ B'') ↔
      x ∈ A ∧ y ∈ B ∧ ¬(x = a₁ ∧ y ∈ B'))
    (hAB_not : ∀ x y, x ∈ A → y ∈ B → ¬(x ∈ B' ∧ y = a₁)) :
    ((u ∈ A₀ ∧ (w ∈ B' ∨ w ∈ B'')) ∨
      ((u ∈ B' ∨ u ∈ B'') ∧ w ∈ A₀) ∨
      (u = a₁ ∧ w ∈ B'') ∨
      (u ∈ B'' ∧ w = a₁) ∨
      (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
      ((u = a₁ ∨ u ∈ B') ∧ w = a₂)) ↔
    ((((u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)) ∧
        ¬(u = a₁ ∧ w ∈ B') ∧ ¬(u ∈ B' ∧ w = a₁)) ∨
      (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
      ((u = a₁ ∨ u ∈ B') ∧ w = a₂)) := by
  constructor
  · rintro (h | h | h | h | h | h)
    · obtain ⟨huA, hwB, hn1⟩ := (h1 u w).mp (Or.inl h)
      exact Or.inl ⟨Or.inl ⟨huA, hwB⟩, hn1, hAB_not u w huA hwB⟩
    · obtain ⟨hwA, huB, hn2⟩ := (h1 w u).mp (Or.inl h.symm)
      exact Or.inl ⟨Or.inr ⟨huB, hwA⟩,
        fun ⟨h1', h2'⟩ ↦ hAB_not w u hwA huB ⟨h2', h1'⟩, fun ⟨h1', h2'⟩ ↦ hn2 ⟨h2', h1'⟩⟩
    · obtain ⟨huA, hwB, hn1⟩ := (h1 u w).mp (Or.inr h)
      exact Or.inl ⟨Or.inl ⟨huA, hwB⟩, hn1, hAB_not u w huA hwB⟩
    · obtain ⟨hwA, huB, hn2⟩ := (h1 w u).mp (Or.inr h.symm)
      exact Or.inl ⟨Or.inr ⟨huB, hwA⟩,
        fun ⟨h1', h2'⟩ ↦ hAB_not w u hwA huB ⟨h2', h1'⟩, fun ⟨h1', h2'⟩ ↦ hn2 ⟨h2', h1'⟩⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨⟨huA, hwB⟩ | ⟨huB, hwA⟩, hn1, hn2⟩ | h | h)
    · rcases (h1 u w).mpr ⟨huA, hwB, hn1⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases (h1 w u).mpr ⟨hwA, huB, fun ⟨h1', h2'⟩ ↦ hn2 ⟨h2', h1'⟩⟩ with h | h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Equivalence of `SimpleGraph.IsKangPikhurkoGraph` with the construction from the bipartite
Turán graph `turanGraph (n - 1) 2`: for `n ≥ 5`, `G` is a Kang–Pikhurko graph iff `V \ {a₂}` splits
into a balanced bipartition `(A, B)` whose complete bipartite graph is isomorphic to
`turanGraph (n - 1) 2`, with `a₁ ∈ A` and a nontrivial partition `B = B' ⊔ B''`, such that `G` is
obtained by removing edges between `a₁` and `B'` and giving `a₂` neighborhood `{a₁} ∪ B'`. -/
theorem isKangPikhurkoGraph_iff_from_turan {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsKangPikhurkoGraph ↔
      5 ≤ Fintype.card V ∧
      ∃ (a₁ a₂ : V) (A B B' B'' : Finset V),
        Disjoint A B ∧ a₂ ∉ A ∧ a₂ ∉ B ∧
        (∀ v : V, v ∈ A ∨ v ∈ B ∨ v = a₂) ∧
        a₁ ∈ A ∧ Disjoint B' B'' ∧
        (∀ v : V, v ∈ B ↔ v ∈ B' ∨ v ∈ B'') ∧
        B'.Nonempty ∧ B''.Nonempty ∧
        (∃ H : SimpleGraph {v : V // v ≠ a₂},
          Nonempty (H ≃g turanGraph (Fintype.card V - 1) 2) ∧
          (∀ x y : {v : V // v ≠ a₂},
            H.Adj x y ↔ (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))) ∧
        ∀ u w : V, G.Adj u w ↔
          (((u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)) ∧
            ¬(u = a₁ ∧ w ∈ B') ∧ ¬(u ∈ B' ∧ w = a₁)) ∨
          (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
          ((u = a₁ ∨ u ∈ B') ∧ w = a₂) := by
  classical
  constructor
  · intro hG
    have h5 := hG.five_le_card
    obtain ⟨a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
      hdAB', hdAB'', hdB'B'', hcard, -, hB', hB'', hbal1, hbal2, hadj⟩ := hG
    let A : Finset V := insert a₁ A₀
    let B : Finset V := B' ∪ B''
    have hdAB : Disjoint A B := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_union_right]
      exact ⟨by simp [B, ha₁B', ha₁B''], hdAB', hdAB''⟩
    have ha₂A' : a₂ ∉ A := by simp [A, hne.symm, ha₂A]
    have ha₂B : a₂ ∉ B := by simp [B, ha₂B', ha₂B'']
    have hpart := (mem_kp_partition_iff hne ha₁A ha₁B' ha₁B'' ha₂A ha₂B' ha₂B''
      hdAB' hdAB'' hdB'B'').mp hcard
    have hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v = a₂ := fun v ↦ by
      rcases hpart v with h | h | h | rfl | rfl
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr (Or.inl (Finset.mem_union_left _ h))
      · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (Or.inr rfl)
    let H : SimpleGraph {v : V // v ≠ a₂} :=
      { Adj := fun x y ↦ (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun x h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdAB h1 h2)
          (fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdAB h2 h1)⟩ }
    have hA_card : A.card = A₀.card + 1 := Finset.card_insert_of_notMem ha₁A
    have hB_card : B.card = B'.card + B''.card := Finset.card_union_of_disjoint hdB'B''
    have hH_iso : Nonempty (H ≃g turanGraph (Fintype.card V - 1) 2) :=
      (completeBipartite_turan_iff hdAB ha₂A' ha₂B hcov H (fun _ _ ↦ Iff.rfl)).mpr
        ⟨by omega, by omega⟩
    refine ⟨h5, a₁, a₂, A, B, B', B'', hdAB, ha₂A', ha₂B, hcov, Finset.mem_insert_self _ _,
      hdB'B'', fun v ↦ Finset.mem_union, hB', hB'', ⟨H, hH_iso, fun _ _ ↦ Iff.rfl⟩, fun u w ↦ ?_⟩
    rw [hadj]
    have h1 : ∀ x y, (x ∈ A₀ ∧ (y ∈ B' ∨ y ∈ B'')) ∨ (x = a₁ ∧ y ∈ B'') ↔
        x ∈ A ∧ y ∈ B ∧ ¬(x = a₁ ∧ y ∈ B') := fun x y ↦ by
      simp only [A, B, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨rfl, hy⟩)
        · exact ⟨Or.inr hx, hy, fun ⟨h, _⟩ ↦ ha₁A (h ▸ hx)⟩
        · exact ⟨Or.inl rfl, Or.inr hy, fun ⟨_, h⟩ ↦ Finset.disjoint_left.mp hdB'B'' h hy⟩
      · rintro ⟨rfl | hx, hy | hy, hnot⟩
        · exact (hnot ⟨rfl, hy⟩).elim
        · exact Or.inr ⟨rfl, hy⟩
        · exact Or.inl ⟨hx, Or.inl hy⟩
        · exact Or.inl ⟨hx, Or.inr hy⟩
    have hAB_not : ∀ x y, x ∈ A → y ∈ B → ¬(x ∈ B' ∧ y = a₁) := fun x _ hx _ ⟨hxB', _⟩ ↦
      Finset.disjoint_left.mp hdAB hx (Finset.mem_union_left _ hxB')
    exact kp_adj_iff_turan_adj h1 hAB_not
  · rintro ⟨h5, a₁, a₂, A, B, B', B'', hdAB, ha₂A, ha₂B, hcov, ha₁A, hdB'B'', hB_mem,
      hB', hB'', ⟨H, hH_iso, hH_adj⟩, hadj⟩
    have hbal := (completeBipartite_turan_iff hdAB ha₂A ha₂B hcov H hH_adj).mp hH_iso
    let A₀ : Finset V := A.erase a₁
    have hne : a₁ ≠ a₂ := fun h ↦ ha₂A (h ▸ ha₁A)
    have ha₁B : a₁ ∉ B := Finset.disjoint_left.mp hdAB ha₁A
    have ha₁B' : a₁ ∉ B' := fun h ↦ ha₁B ((hB_mem a₁).mpr (Or.inl h))
    have ha₁B'' : a₁ ∉ B'' := fun h ↦ ha₁B ((hB_mem a₁).mpr (Or.inr h))
    have ha₂A₀ : a₂ ∉ A₀ := fun h ↦ ha₂A (Finset.mem_of_mem_erase h)
    have ha₂B' : a₂ ∉ B' := fun h ↦ ha₂B ((hB_mem a₂).mpr (Or.inl h))
    have ha₂B'' : a₂ ∉ B'' := fun h ↦ ha₂B ((hB_mem a₂).mpr (Or.inr h))
    have hdA₀B' : Disjoint A₀ B' := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      Finset.disjoint_left.mp hdAB (Finset.mem_of_mem_erase hx1) ((hB_mem x).mpr (Or.inl hx2))
    have hdA₀B'' : Disjoint A₀ B'' := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      Finset.disjoint_left.mp hdAB (Finset.mem_of_mem_erase hx1) ((hB_mem x).mpr (Or.inr hx2))
    have hpart : ∀ v : V, v ∈ A₀ ∨ v ∈ B' ∨ v ∈ B'' ∨ v = a₁ ∨ v = a₂ := fun v ↦ by
      rcases hcov v with hv | hv | rfl
      · by_cases h : v = a₁
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl (Finset.mem_erase.mpr ⟨h, hv⟩)
      · rcases (hB_mem v).mp hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hcard : A₀.card + B'.card + B''.card + 2 = Fintype.card V :=
      (mem_kp_partition_iff hne (Finset.notMem_erase a₁ A) ha₁B' ha₁B''
        ha₂A₀ ha₂B' ha₂B'' hdA₀B' hdA₀B'' hdB'B'').mpr hpart
    have hA_card : A.card = A₀.card + 1 := (Finset.card_erase_add_one ha₁A).symm
    have hB_eq : B = B' ∪ B'' := by ext v; simp [hB_mem]
    have hB_card : B.card = B'.card + B''.card := by
      rw [hB_eq, Finset.card_union_of_disjoint hdB'B'']
    have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨a₁, a₂, A₀, B', B'', hne, Finset.notMem_erase a₁ A, ha₁B', ha₁B'',
      ha₂A₀, ha₂B', ha₂B'', hdA₀B', hdA₀B'', hdB'B'', hcard, hA₀_ne, hB', hB'',
      by omega, by omega, fun u w ↦ ?_⟩
    rw [hadj]
    have hA_mem : ∀ x, x ∈ A ↔ x = a₁ ∨ x ∈ A₀ := fun x ↦ by
      simp only [A₀, Finset.mem_erase]
      exact ⟨fun hx ↦ by by_cases h : x = a₁ <;> [exact Or.inl h; exact Or.inr ⟨h, hx⟩],
        fun h ↦ h.elim (fun hx ↦ hx ▸ ha₁A) And.right⟩
    have h1 : ∀ x y, (x ∈ A₀ ∧ (y ∈ B' ∨ y ∈ B'')) ∨ (x = a₁ ∧ y ∈ B'') ↔
        x ∈ A ∧ y ∈ B ∧ ¬(x = a₁ ∧ y ∈ B') := fun x y ↦ by
      rw [hA_mem x, hB_mem y]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨rfl, hy⟩)
        · exact ⟨Or.inr hx, hy, fun ⟨h, _⟩ ↦ (Finset.mem_erase.mp hx).1 h⟩
        · exact ⟨Or.inl rfl, Or.inr hy, fun ⟨_, h⟩ ↦ Finset.disjoint_left.mp hdB'B'' h hy⟩
      · rintro ⟨rfl | hx, hy | hy, hnot⟩
        · exact (hnot ⟨rfl, hy⟩).elim
        · exact Or.inr ⟨rfl, hy⟩
        · exact Or.inl ⟨hx, Or.inl hy⟩
        · exact Or.inl ⟨hx, Or.inr hy⟩
    have hAB_not : ∀ x y, x ∈ A → y ∈ B → ¬(x ∈ B' ∧ y = a₁) := fun x _ hx _ ⟨hxB', _⟩ ↦
      Finset.disjoint_left.mp hdAB hx ((hB_mem x).mpr (Or.inl hxB'))
    exact (kp_adj_iff_turan_adj h1 hAB_not).symm

/-- The 5-cycle `cycleGraph 5` is a Kang–Pikhurko graph (non-vacuity witness). -/
theorem isKangPikhurkoGraph_cycleGraph_five : (cycleGraph 5).IsKangPikhurkoGraph := by
  refine ⟨3, 2, {0}, {1}, {4}, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ⟨0, by simp⟩, ⟨1, by simp⟩,
    ⟨4, by simp⟩, by decide, by decide, fun u w ↦ ?_⟩
  revert u w; decide

/-! ### 2. Shortest Odd Cycle Lemma and Exact Natural-Number Edge Bound -/

private lemma exists_min_odd_cycle {V : Type*} (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) :
    ∃ (k : ℕ) (c : ℕ → V),
      k % 2 = 1 ∧ (∀ n, c (n + k) = c n) ∧ (∀ n, G.Adj (c n) (c (n + 1))) ∧
      ∀ L : ℕ, L % 2 = 1 →
        (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L := by
  classical
  have h_odd : ∃ m : ℕ, ∃ c : ℕ → V,
      (∀ n, c (n + (2 * m + 1)) = c n) ∧ (∀ n, G.Adj (c n) (c (n + 1))) := by
    by_contra h_no
    let base : V → V := fun u ↦ Classical.choose (show ∃ w, G.Reachable u w from ⟨u, .refl u⟩)
    have hbase_reach : ∀ u, G.Reachable u (base u) := fun u ↦
      Classical.choose_spec (show ∃ w, G.Reachable u w from ⟨u, .refl u⟩)
    have hbase_eq : ∀ {u v : V}, G.Adj u v → base u = base v := by
      intro u v hadj
      have hpred : (fun w ↦ G.Reachable u w) = (fun w ↦ G.Reachable v w) := by
        ext w
        exact ⟨fun h ↦ hadj.symm.reachable.trans h, fun h ↦ hadj.reachable.trans h⟩
      dsimp only [base]; congr 1
    apply hnb
    refine ⟨⟨fun u ↦ ⟨(hbase_reach u).some.length % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
    intro u v hadj hcol
    have hlen_mod : (hbase_reach u).some.length % 2 = (hbase_reach v).some.length % 2 :=
      congrArg Fin.val hcol
    let p : G.Walk u (base u) := (hbase_reach u).some
    let q : G.Walk v (base u) := (hbase_reach v).some.copy rfl (hbase_eq hadj).symm
    have hq_len : q.length = (hbase_reach v).some.length := Walk.length_copy _ _ _
    let w : G.Walk u u := Walk.cons hadj (q.append p.reverse)
    have hw_len : w.length = 1 + (q.length + p.length) := by simp [w]; omega
    have hw_odd : w.length % 2 = 1 := by dsimp only [p] at hw_len; omega
    refine h_no ⟨w.length / 2, fun n ↦ w.getVert (n % w.length), ?_, ?_⟩
    · intro n; dsimp only
      rw [show 2 * (w.length / 2) + 1 = w.length by omega, Nat.add_mod_right]
    · intro n; dsimp only
      have hlt : n % w.length < w.length := Nat.mod_lt n (by omega)
      have hadj_step := w.adj_getVert_succ hlt
      by_cases hsucc : n % w.length + 1 < w.length
      · rw [show (n + 1) % w.length = n % w.length + 1 by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hsucc]]
        exact hadj_step
      · have heq_len : n % w.length + 1 = w.length := by omega
        rw [show (n + 1) % w.length = 0 by rw [← Nat.mod_add_mod, heq_len, Nat.mod_self],
          Walk.getVert_zero]
        rwa [heq_len, Walk.getVert_length] at hadj_step
  let m₀ := Nat.find h_odd
  obtain ⟨c, hc_per, hc_adj⟩ := Nat.find_spec h_odd
  refine ⟨2 * m₀ + 1, c, by omega, hc_per, hc_adj, fun L hL hEx ↦ ?_⟩
  rw [← show 2 * (L / 2) + 1 = L by omega] at hEx
  have hle : m₀ ≤ L / 2 := Nat.find_min' h_odd hEx
  omega

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  intro hvw
  apply hG {u, v, w}
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact huv | exact huv.symm
      | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

private lemma min_odd_cycle_props {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_tri : G.CliqueFree 3) {k : ℕ} {c : ℕ → V}
    (hk_odd : k % 2 = 1) (hk_per : ∀ n, c (n + k) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1)))
    (hk_min : ∀ L : ℕ, L % 2 = 1 →
      (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L) :
    5 ≤ k ∧ Function.Injective (fun i : Fin k ↦ c i.val) ∧
      ∀ u : V, (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card ≤ 2 := by
  have hk_ge_5 : 5 ≤ k := by
    by_contra hk_lt
    rcases (show k = 1 ∨ k = 3 by omega) with rfl | rfl
    · exact G.loopless.irrefl (c 0) ((by simpa using hk_per 0 : c 1 = c 0) ▸ hc_adj 0)
    · exact not_adj_of_cliqueFree_three h_tri (hc_adj 0)
        ((by simpa using hk_per 0 : c 3 = c 0) ▸ hc_adj 2).symm (hc_adj 1)
  have hshortcut : ∀ (a L : ℕ), 1 ≤ L → c (a + L) = c a →
      ∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
    intro a L hL heq
    refine ⟨fun n ↦ c (a + n % L), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
    dsimp only
    have hlt : n % L < L := Nat.mod_lt n (by omega)
    by_cases hs : n % L + 1 < L
    · rw [show (n + 1) % L = n % L + 1 by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hs], ← add_assoc]
      exact hc_adj (a + n % L)
    · have heqL : n % L + 1 = L := by omega
      rw [show (n + 1) % L = 0 by rw [← Nat.mod_add_mod, heqL, Nat.mod_self], add_zero, ← heq,
        ← show a + n % L + 1 = a + L by omega]
      exact hc_adj (a + n % L)
  have hinj : Function.Injective (fun i : Fin k ↦ c i.val) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    let d := j.val - i.val
    have h1 : c (i.val + d) = c i.val := by rw [show i.val + d = j.val by omega]; exact hij.symm
    have h2 : c (j.val + (k - d)) = c j.val := by
      rw [show j.val + (k - d) = i.val + k by omega, hk_per i.val]; exact hij
    by_cases hpar : d % 2 = 1
    · have := hk_min d hpar (hshortcut i.val d (by omega) h1); omega
    · have := hk_min (k - d) (by omega) (hshortcut j.val (k - d) (by omega) h2); omega
  have hchord : ∀ (u : V) (a L : ℕ), 1 ≤ L → G.Adj u (c a) → G.Adj u (c (a + L)) →
      ∃ c' : ℕ → V, (∀ n, c' (n + (L + 2)) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
    intro u a L hL hu1 hu2
    let f : ℕ → V := fun r ↦ if r = 0 then u else c (a + r - 1)
    refine ⟨fun n ↦ f (n % (L + 2)), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
    dsimp only
    have hlt : n % (L + 2) < L + 2 := Nat.mod_lt n (by omega)
    by_cases hr0 : n % (L + 2) = 0
    · rw [hr0, show (n + 1) % (L + 2) = 1 by
        rw [← Nat.mod_add_mod, hr0]; exact Nat.mod_eq_of_lt (by omega)]
      simpa [f] using hu1
    · by_cases hrL : n % (L + 2) = L + 1
      · rw [hrL, show (n + 1) % (L + 2) = 0 by rw [← Nat.mod_add_mod, hrL, Nat.mod_self]]
        simpa [f] using hu2.symm
      · rw [show (n + 1) % (L + 2) = n % (L + 2) + 1 by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]]
        simp only [f, hr0, show n % (L + 2) + 1 ≠ 0 by omega, ↓reduceIte]
        rw [show a + (n % (L + 2) + 1) - 1 = (a + n % (L + 2) - 1) + 1 by omega]
        exact hc_adj _
  have hpair : ∀ (u : V) (i j : ℕ), i < j → j < k → G.Adj u (c i) → G.Adj u (c j) →
      ((j - i) % 2 = 1 → k ≤ j - i + 2) ∧ ((j - i) % 2 = 0 → j - i ≤ 2) := by
    intro u i j hij hjk hui huj
    refine ⟨fun hodd ↦ hk_min (j - i + 2) (by omega)
      (hchord u i (j - i) (by omega) hui (by rwa [show i + (j - i) = j by omega])),
      fun heven ↦ ?_⟩
    have hmin := hk_min (k - (j - i) + 2) (by omega)
      (hchord u j (k - (j - i)) (by omega) huj
        (by rw [show j + (k - (j - i)) = i + k by omega, hk_per i]; exact hui))
    omega
  have htriple : ∀ (u : V) (x y z : ℕ), x < y → y < z → z < k →
      G.Adj u (c x) → G.Adj u (c y) → G.Adj u (c z) → False := by
    intro u x y z hxy hyz hzk hx hy hz
    have h1 := hpair u x y hxy (by omega) hx hy
    have h2 := hpair u y z hyz hzk hy hz
    have h3 := hpair u x z (by omega) hzk hx hz
    omega
  refine ⟨hk_ge_5, hinj, fun u ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
  have hne_ab : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hne_ad : a.val ≠ d.val := fun h ↦ had (Fin.ext h)
  have hne_bd : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_ab with h1 | h1
  · rcases Nat.lt_or_gt_of_ne hne_bd with h2 | h2
    · exact htriple u a.val b.val d.val h1 h2 d.isLt ha hb hd
    · rcases Nat.lt_or_gt_of_ne hne_ad with h3 | h3
      · exact htriple u a.val d.val b.val h3 h2 b.isLt ha hd hb
      · exact htriple u d.val a.val b.val h3 h1 b.isLt hd ha hb
  · rcases Nat.lt_or_gt_of_ne hne_bd with h2 | h2
    · rcases Nat.lt_or_gt_of_ne hne_ad with h3 | h3
      · exact htriple u b.val a.val d.val h1 h3 d.isLt hb ha hd
      · exact htriple u b.val d.val a.val h2 h3 a.isLt hb hd ha
    · exact htriple u d.val b.val a.val h2 h1 a.isLt hd hb ha

/-- Every finite non-bipartite triangle-free simple graph has at least `5` vertices. -/
theorem five_le_card_of_not_isBipartite_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h_nonbip : ¬ G.IsBipartite) (h_tri : G.CliqueFree 3) :
    5 ≤ Fintype.card V := by
  classical
  obtain ⟨k, c, hk_odd, hk_per, hc_adj, hk_min⟩ := exists_min_odd_cycle G h_nonbip
  obtain ⟨hk_ge_5, hc_inj, -⟩ := min_odd_cycle_props h_tri hk_odd hk_per hc_adj hk_min
  have hle : k ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hc_inj
  omega

/-- **Erdős–Gallai / Andrásfai bound (exact `ℕ` floor form).** Every finite non-bipartite
triangle-free simple graph on `n` vertices has at most `(n - 1) ^ 2 / 4 + 1` edges. -/
theorem card_edgeFinset_le_of_not_isBipartite_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_nonbip : ¬ G.IsBipartite) (h_tri : G.CliqueFree 3) :
    G.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 1 := by
  have h5 := five_le_card_of_not_isBipartite_of_cliqueFree_three G h_nonbip h_tri
  have hreal := card_edgeFinset_le_of_not_isBipartite_of_cliqueFree_three G h_nonbip h_tri
  have hn1 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ Fintype.card V)
  rw [← hn1] at hreal
  have h4 : (4 * G.edgeFinset.card : ℕ) ≤ (Fintype.card V - 1) ^ 2 + 4 := by
    have : ((4 * G.edgeFinset.card : ℕ) : ℝ) ≤ (((Fintype.card V - 1) ^ 2 + 4 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

/-! ### 3. Kang–Pikhurko Characterization of Extremal Graphs -/

private lemma turan_bipartition_of_card_edgeFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h_tri : H.CliqueFree 3) (h_eq : H.edgeFinset.card = Fintype.card W ^ 2 / 4) :
    ∃ P Q : Finset W,
      Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      P.card ≤ Q.card + 1 ∧ Q.card ≤ P.card + 1 ∧
      ∀ x y : W, H.Adj x y ↔ (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P) := by
  have hmax : H.IsTuranMaximal 2 := by
    refine ⟨h_tri, fun K _ hK ↦ ?_⟩
    have hle := hK.card_edgeFinset_le (r := 2)
    rw [turanNumber_two, ← h_eq] at hle
    exact hle
  obtain ⟨φ⟩ := (isTuranMaximal_iff_nonempty_iso_turanGraph (G := H) (by omega : 0 < 2)).mp hmax
  let P : Finset W := Finset.univ.filter fun x ↦ (φ x).val % 2 = 0
  let Q : Finset W := Finset.univ.filter fun x ↦ (φ x).val % 2 = 1
  have hdPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro x hxP hxQ
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ; omega
  have huniv : P ∪ Q = Finset.univ := by
    ext x; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; omega
  have hadj : ∀ x y : W, H.Adj x y ↔ (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P) := fun x y ↦ by
    rw [← φ.map_rel_iff, turanGraph_adj]
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdegP : ∀ x ∈ P, H.degree x = Q.card := fun x hx ↦ by
    have hxQ : x ∉ Q := Finset.disjoint_left.mp hdPQ hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, hadj, hx, hxQ]
  have hdegQ : ∀ x ∈ Q, H.degree x = P.card := fun x hx ↦ by
    have hxP : x ∉ P := Finset.disjoint_right.mp hdPQ hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, hadj, hx, hxP]
  have hprod : P.card * Q.card = H.edgeFinset.card := by
    have hsum : 2 * H.edgeFinset.card = 2 * (P.card * Q.card) := by
      rw [← H.sum_degrees_eq_twice_card_edges, ← huniv, Finset.sum_union hdPQ,
        Finset.sum_congr rfl hdegP, Finset.sum_congr rfl hdegQ, Finset.sum_const,
        Finset.sum_const, smul_eq_mul, smul_eq_mul]
      ring
    omega
  have hcard : P.card + Q.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdPQ, huniv, Finset.card_univ]
  have hbal : P.card ≤ Q.card + 1 ∧ Q.card ≤ P.card + 1 :=
    mul_eq_sq_div_four_iff.mp (by rw [hprod, h_eq, hcard])
  exact ⟨P, Q, hdPQ, huniv, hbal.1, hbal.2, hadj⟩

private lemma exists_rotated_bipartition_fin5 {V : Type*} [DecidableEq V]
    {R P Q : Finset V} {cls : V → Fin 5}
    (hdPQ : Disjoint P Q) (hPQ_union : P ∪ Q = R)
    (hbal1 : P.card ≤ Q.card + 1) (hbal2 : Q.card ≤ P.card + 1)
    (hcls_adj : ∀ u ∈ P, ∀ w ∈ Q, cls w = cls u + 1 ∨ cls w = cls u - 1) :
    ∃ (r : Fin 5) (X Y : Finset V),
      Disjoint X Y ∧ X ∪ Y = R ∧
      X.card ≤ Y.card + 1 ∧ Y.card ≤ X.card + 1 ∧
      ((X = P ∧ Y = Q) ∨ (X = Q ∧ Y = P)) ∧
      (∀ u ∈ X, cls u = r) ∧
      (∀ w ∈ Y, cls w = r + 1 ∨ cls w = r - 1) := by
  have hfin5_uniq : ∀ i j k₁ k₂ : Fin 5, i ≠ j →
      (k₁ = i + 1 ∨ k₁ = i - 1) → (k₁ = j + 1 ∨ k₁ = j - 1) →
      (k₂ = i + 1 ∨ k₂ = i - 1) → (k₂ = j + 1 ∨ k₂ = j - 1) → k₁ = k₂ := by decide
  have hfin5_symm : ∀ a b : Fin 5, (b = a + 1 ∨ b = a - 1) → (a = b + 1 ∨ a = b - 1) := by decide
  by_cases hP : P = ∅
  · subst hP
    rcases Q.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact ⟨0, ∅, ∅, hdPQ, hPQ_union, hbal1, hbal2, Or.inl ⟨rfl, rfl⟩, by simp, by simp⟩
    · have hQ1 : Q.card = 1 := by
        have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
        have hle : Q.card ≤ 1 := by simpa [Finset.card_empty] using hbal2
        omega
      obtain ⟨w₁, rfl⟩ := Finset.card_eq_one.mp hQ1
      exact ⟨cls w₁, {w₁}, ∅, hdPQ.symm, by simpa [Finset.union_comm] using hPQ_union,
        hbal2, hbal1, Or.inr ⟨rfl, rfl⟩, by simp, by simp⟩
  · obtain ⟨u₀, hu₀⟩ := Finset.ne_empty_iff_nonempty.mp hP
    by_cases hQ : Q = ∅
    · subst hQ
      have hP1 : P.card = 1 := by
        have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
        have hle : P.card ≤ 1 := by simpa [Finset.card_empty] using hbal1
        omega
      obtain ⟨u₁, rfl⟩ := Finset.card_eq_one.mp hP1
      exact ⟨cls u₁, {u₁}, ∅, hdPQ, hPQ_union, hbal1, hbal2, Or.inl ⟨rfl, rfl⟩, by simp, by simp⟩
    · obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hQ
      by_cases hallP : ∀ u ∈ P, cls u = cls u₀
      · exact ⟨cls u₀, P, Q, hdPQ, hPQ_union, hbal1, hbal2, Or.inl ⟨rfl, rfl⟩, hallP,
          fun w hw ↦ hcls_adj u₀ hu₀ w hw⟩
      · push Not at hallP
        obtain ⟨u₁, hu₁, hne⟩ := hallP
        refine ⟨cls w₀, Q, P, hdPQ.symm, by simpa [Finset.union_comm] using hPQ_union,
          hbal2, hbal1, Or.inr ⟨rfl, rfl⟩, fun w hw ↦ ?_,
          fun u hu ↦ hfin5_symm (cls u) (cls w₀) (hcls_adj u hu w₀ hw₀)⟩
        exact hfin5_uniq (cls u₀) (cls u₁) (cls w) (cls w₀) (Ne.symm hne)
          (hcls_adj u₀ hu₀ w hw) (hcls_adj u₁ hu₁ w hw)
          (hcls_adj u₀ hu₀ w₀ hw₀) (hcls_adj u₁ hu₁ w₀ hw₀)

/-- **Kang–Pikhurko (2005) characterization.** A finite non-bipartite triangle-free simple graph
`G` on `n` vertices achieves the Erdős–Gallai / Andrásfai edge bound `(n - 1) ^ 2 / 4 + 1` if and
only if `G` is a Kang–Pikhurko graph. -/
theorem card_edgeFinset_eq_iff_isKangPikhurkoGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h_nonbip : ¬ G.IsBipartite) (h_tri : G.CliqueFree 3) :
    G.edgeFinset.card = (Fintype.card V - 1) ^ 2 / 4 + 1 ↔ G.IsKangPikhurkoGraph := by
  refine ⟨fun h_eq ↦ ?_, fun h ↦ h.card_edgeFinset_eq⟩
  classical
  obtain ⟨k, c, hk_odd, hk_per, hc_adj, hk_min⟩ := exists_min_odd_cycle G h_nonbip
  obtain ⟨hk_ge_5, hc_inj, hle2⟩ := min_odd_cycle_props h_tri hk_odd hk_per hc_adj hk_min
  let S : Finset V := Finset.univ.image fun i : Fin k ↦ c i.val
  let R : Finset V := Finset.univ \ S
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hR_card : S.card + R.card = Fintype.card V := by
    have h : R.card + S.card = (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h
    omega
  have h_adj_S : ∀ u : V, (S.filter (G.Adj u)).card =
      (Finset.univ.filter fun i : Fin k ↦ G.Adj u (c i.val)).card := fun u ↦ by
    refine (Finset.card_bij (fun i _ ↦ c i.val) ?_ (fun _ _ _ _ h ↦ hc_inj h) ?_).symm
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2⟩
    · intro v hv
      obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvS
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
  let A : V → V → ℕ := fun u v ↦ if G.Adj u v then 1 else 0
  have h2E : 2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, A u v := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  have hsplit : ∑ u : V, ∑ v : V, A u v =
      (∑ u ∈ S, ∑ v ∈ S, A u v) + 2 * (∑ u ∈ R, ∑ v ∈ S, A u v) + (∑ u ∈ R, ∑ v ∈ R, A u v) := by
    have hdisj : Disjoint S R := disjoint_sdiff_self_right
    have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have houter : ∀ f : V → ℕ, ∑ u : V, f u = ∑ u ∈ S, f u + ∑ u ∈ R, f u := fun f ↦ by
      rw [← Finset.sum_union hdisj, hunion]
    have hSR : ∑ u ∈ S, ∑ v ∈ R, A u v = ∑ u ∈ R, ∑ v ∈ S, A u v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [A, G.adj_comm]
    rw [houter]; simp_rw [houter (A _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSR]; ring
  have hSS : ∑ u ∈ S, ∑ v ∈ S, A u v ≤ 2 * k := by
    calc ∑ u ∈ S, ∑ v ∈ S, A u v
        = ∑ u ∈ S, (S.filter (G.Adj u)).card :=
          Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]
      _ ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum fun u _ ↦ (h_adj_S u).trans_le (hle2 u)
      _ = 2 * k := by rw [Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
  have hRS_eq_sum : ∑ u ∈ R, ∑ v ∈ S, A u v = ∑ u ∈ R, (S.filter (G.Adj u)).card :=
    Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]
  have hRS : ∑ u ∈ R, (S.filter (G.Adj u)).card ≤ 2 * R.card := by
    calc ∑ u ∈ R, (S.filter (G.Adj u)).card
        ≤ ∑ _u ∈ R, 2 := Finset.sum_le_sum fun u _ ↦ (h_adj_S u).trans_le (hle2 u)
      _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let GR := G.induce (R : Set V)
  have hGR_tri : GR.CliqueFree 3 := fun s hs ↦ by
    refine h_tri (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact hs.isClique ha hb (fun hab ↦ hxy (congrArg Subtype.val hab))
  have hcardR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
  have hGR_le : GR.edgeFinset.card ≤ R.card ^ 2 / 4 := by
    have := hGR_tri.card_edgeFinset_le (r := 2)
    rwa [hcardR, turanNumber_two] at this
  have hRR : ∑ u ∈ R, ∑ v ∈ R, A u v = 2 * GR.edgeFinset.card := by
    rw [← GR.sum_degrees_eq_twice_card_edges, ← Finset.sum_attach R]
    have h1 : ∀ u : {x // x ∈ R}, (∑ v ∈ R, A u.val v) = GR.degree u := fun u ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
      refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩)
        (fun v hv ↦ (GR.mem_neighborFinset u _).mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
        (fun v hv ↦ ⟨v.val, Finset.mem_filter.mpr ⟨v.property,
            (GR.mem_neighborFinset u v).mp hv⟩, rfl⟩)
    simp_rw [h1]; rw [← Finset.univ_eq_attach]; rfl
  let d := (k - 5) / 2
  have hk_d : k = 5 + 2 * d := by omega
  have hdiv : (Fintype.card V - 1) ^ 2 / 4 = R.card ^ 2 / 4 + R.card * (d + 2) + (d + 2) ^ 2 := by
    have h1 : Fintype.card V - 1 = R.card + 2 * (d + 2) := by omega
    have h2 : (R.card + 2 * (d + 2)) ^ 2 =
        R.card ^ 2 + (R.card * (d + 2) + (d + 2) ^ 2) * 4 := by ring
    rw [h1, h2, Nat.add_mul_div_right _ _ (by omega)]; ring
  have hd0 : d = 0 := by
    have : R.card * d + d ^ 2 + 2 * d = 0 := by nlinarith
    nlinarith
  have hk5 : k = 5 := by omega
  have hRS_tight : ∑ u ∈ R, (S.filter (G.Adj u)).card = 2 * R.card := by
    rw [hd0] at hdiv; omega
  have hGR_eq : GR.edgeFinset.card = Fintype.card (R : Set V) ^ 2 / 4 := by
    rw [hcardR]; rw [hd0] at hdiv; omega
  have hdegS_eq : ∀ u ∈ R, (Finset.univ.filter fun i : Fin 5 ↦ G.Adj u (c i.val)).card = 2 := by
    have hall : ∀ u ∈ R, (S.filter (G.Adj u)).card = 2 := by
      have hsum_eq : ∑ u ∈ R, (S.filter (G.Adj u)).card = ∑ _u ∈ R, 2 := by
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hRS_tight
      exact (Finset.sum_eq_sum_iff_of_le fun u _ ↦ (h_adj_S u).trans_le (hle2 u)).mp hsum_eq
    intro u hu
    have h2 := hall u hu
    rw [h_adj_S u] at h2
    subst hk5; exact h2
  subst hk5
  let c₅ : Fin 5 → V := fun i ↦ c i.val
  have hc₅_inj : Function.Injective c₅ := hc_inj
  have hc₅_adj : ∀ i : Fin 5, G.Adj (c₅ i) (c₅ (i + 1)) := fun i ↦ by
    change G.Adj (c i.val) (c (i + 1).val)
    by_cases h4 : i.val < 4
    · rw [show (i + 1).val = i.val + 1 by simp [Fin.val_add]; omega]; exact hc_adj i.val
    · have hi4 : i.val = 4 := by omega
      rw [hi4, show (i + 1).val = 0 by simp [Fin.val_add, hi4], ← hk_per 0]
      exact hc_adj 4
  have hc₅_adj_iff : ∀ i j : Fin 5, G.Adj (c₅ i) (c₅ j) ↔ j = i + 1 ∨ j = i - 1 := fun i j ↦ by
    constructor
    · intro hij
      by_contra hnot
      have hcases : j = i ∨ j = i + 2 ∨ j = i - 2 := by
        have hdec : ∀ a b : Fin 5,
            ¬(b = a + 1 ∨ b = a - 1) → b = a ∨ b = a + 2 ∨ b = a - 2 := by decide
        exact hdec i j hnot
      rcases hcases with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hij
      · exact not_adj_of_cliqueFree_three h_tri (hc₅_adj i) hij
          (by simpa [add_assoc] using hc₅_adj (i + 1))
      · have h1 : i - 2 + 1 = i - 1 := (show ∀ x : Fin 5, x - 2 + 1 = x - 1 by decide) i
        have h2 : i - 1 + 1 = i := sub_add_cancel i 1
        have h3 : G.Adj (c₅ (i - 1)) (c₅ i) := by
          have h := hc₅_adj (i - 1); rw [h2] at h; exact h
        exact not_adj_of_cliqueFree_three h_tri (hc₅_adj (i - 2)) hij.symm
          (by rw [h1]; exact h3)
    · rintro (rfl | rfl)
      · exact hc₅_adj i
      · have h := hc₅_adj (i - 1)
        rw [sub_add_cancel] at h
        exact h.symm
  have hpair5 : ∀ j₁ j₂ : Fin 5, j₁ ≠ j₂ → j₂ ≠ j₁ + 1 → j₂ ≠ j₁ - 1 →
      ∃ i : Fin 5, ∀ j : Fin 5, (j = j₁ ∨ j = j₂) ↔ (j = i - 1 ∨ j = i + 1) := by decide
  have hex_cls : ∀ u : V, ∃ i : Fin 5, ∀ j : Fin 5, G.Adj u (c₅ j) ↔ j = i - 1 ∨ j = i + 1 := by
    intro u
    by_cases huS : u ∈ S
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS
      exact ⟨i, fun j ↦ (hc₅_adj_iff i j).trans or_comm⟩
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huS⟩
      obtain ⟨j₁, j₂, hjne, hset⟩ := Finset.card_eq_two.mp (hdegS_eq u huR)
      have hj1 : G.Adj u (c₅ j₁) := by
        have h : j₁ ∈ Finset.univ.filter (fun i : Fin 5 ↦ G.Adj u (c i.val)) := by rw [hset]; simp
        exact (Finset.mem_filter.mp h).2
      have hj2 : G.Adj u (c₅ j₂) := by
        have h : j₂ ∈ Finset.univ.filter (fun i : Fin 5 ↦ G.Adj u (c i.val)) := by rw [hset]; simp
        exact (Finset.mem_filter.mp h).2
      have hna : ¬ G.Adj (c₅ j₁) (c₅ j₂) := not_adj_of_cliqueFree_three h_tri hj1 hj2
      rw [hc₅_adj_iff] at hna
      push Not at hna
      obtain ⟨i, hi⟩ := hpair5 j₁ j₂ hjne hna.1 hna.2
      refine ⟨i, fun j ↦ ?_⟩
      have hmem : G.Adj u (c₅ j) ↔ j = j₁ ∨ j = j₂ := by
        have := Finset.ext_iff.mp hset j
        simpa using this
      exact hmem.trans (hi j)
  let cls : V → Fin 5 := fun u ↦ Classical.choose (hex_cls u)
  have hcls : ∀ u : V, ∀ j : Fin 5, G.Adj u (c₅ j) ↔ j = cls u - 1 ∨ j = cls u + 1 :=
    fun u ↦ Classical.choose_spec (hex_cls u)
  have hcls_c₅ : ∀ i : Fin 5, cls (c₅ i) = i := fun i ↦ by
    have huniq : ∀ a b : Fin 5, (∀ j : Fin 5, (j = a - 1 ∨ j = a + 1) ↔
        (j = b - 1 ∨ j = b + 1)) → a = b := by decide
    exact huniq (cls (c₅ i)) i fun j ↦ by
      rw [← hcls (c₅ i) j, hc₅_adj_iff, or_comm]
  have hcls_adj : ∀ u w : V, G.Adj u w → cls w = cls u + 1 ∨ cls w = cls u - 1 := fun u w huw ↦ by
    have hcommon : ∀ a b : Fin 5, ¬(b = a + 1 ∨ b = a - 1) →
        ∃ j : Fin 5, (j = a - 1 ∨ j = a + 1) ∧ (j = b - 1 ∨ j = b + 1) := by decide
    by_contra hnot
    obtain ⟨j, hj1, hj2⟩ := hcommon (cls u) (cls w) hnot
    exact not_adj_of_cliqueFree_three h_tri huw ((hcls u j).mpr hj1) ((hcls w j).mpr hj2)
  obtain ⟨P', Q', hdP'Q', hunivR, hbal1', hbal2', hGR_adj⟩ :=
    turan_bipartition_of_card_edgeFinset GR hGR_tri hGR_eq
  let embR : {x : V // x ∈ R} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let P : Finset V := P'.map embR
  let Q : Finset V := Q'.map embR
  have hdPQ : Disjoint P Q := (Finset.disjoint_map embR).mpr hdP'Q'
  have hPQ_union : P ∪ Q = R := by
    ext v
    simp only [P, Q, Finset.mem_union, Finset.mem_map, embR, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩); exacts [x.property, x.property]
    · intro hv
      have hmem : (⟨v, hv⟩ : {x : V // x ∈ R}) ∈ P' ∪ Q' := by
        rw [hunivR]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl ⟨⟨v, hv⟩, h, rfl⟩
      · exact Or.inr ⟨⟨v, hv⟩, h, rfl⟩
  have hmem_mapR : ∀ (T : Finset {x : V // x ∈ R}) (x : V) (hx : x ∈ R),
      x ∈ T.map embR ↔ ⟨x, hx⟩ ∈ T := fun T x hx ↦
    ⟨fun h ↦ by obtain ⟨⟨y, hy⟩, hyT, rfl⟩ := Finset.mem_map.mp h; exact hyT,
     fun h ↦ Finset.mem_map.mpr ⟨⟨x, hx⟩, h, rfl⟩⟩
  have hPQ_adj : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w ↔ (u ∈ P ∧ w ∈ Q) ∨ (u ∈ Q ∧ w ∈ P) :=
    fun u hu w hw ↦ by
      rw [hmem_mapR P' u hu, hmem_mapR Q' u hu, hmem_mapR P' w hw, hmem_mapR Q' w hw]
      exact hGR_adj ⟨u, hu⟩ ⟨w, hw⟩
  obtain ⟨r, X, Y, hdXY, hXY_union, hbalX, hbalY, hXY_eq, hclsX, hclsY⟩ :=
    exists_rotated_bipartition_fin5 hdPQ hPQ_union (by simpa [P, Q] using hbal1')
      (by simpa [P, Q] using hbal2') (fun u hu w hw ↦ hcls_adj u w ((hPQ_adj u
        (hPQ_union ▸ Finset.mem_union_left _ hu) w
        (hPQ_union ▸ Finset.mem_union_right _ hw)).mpr (Or.inl ⟨hu, hw⟩)))
  have hXY_adj : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w ↔ (u ∈ X ∧ w ∈ Y) ∨ (u ∈ Y ∧ w ∈ X) := by
    intro u hu w hw
    rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPQ_adj u hu w hw
    · exact (hPQ_adj u hu w hw).trans or_comm
  let Y₁ : Finset V := Y.filter fun w ↦ cls w = r + 1
  let Y₄ : Finset V := Y.filter fun w ↦ cls w = r - 1
  let a₁ : V := c₅ (r + 3)
  let a₂ : V := c₅ (r + 2)
  let A₀ : Finset V := insert (c₅ r) X
  let B' : Finset V := insert (c₅ (r + 1)) Y₁
  let B'' : Finset V := insert (c₅ (r - 1)) Y₄
  have hc₅_notR : ∀ i : Fin 5, c₅ i ∉ R := fun i h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hX_sub : X ⊆ R := hXY_union ▸ Finset.subset_union_left
  have hY_sub : Y ⊆ R := hXY_union ▸ Finset.subset_union_right
  have hc₅_notX : ∀ i : Fin 5, c₅ i ∉ X := fun i h ↦ hc₅_notR i (hX_sub h)
  have hc₅_notY₁ : ∀ i : Fin 5, c₅ i ∉ Y₁ := fun i h ↦
    hc₅_notR i (hY_sub (Finset.mem_of_mem_filter _ h))
  have hc₅_notY₄ : ∀ i : Fin 5, c₅ i ∉ Y₄ := fun i h ↦
    hc₅_notR i (hY_sub (Finset.mem_of_mem_filter _ h))
  have hfin5_ne : (r + 3 ≠ r + 2) ∧ (r + 3 ≠ r) ∧ (r + 3 ≠ r + 1) ∧ (r + 3 ≠ r - 1) ∧
      (r + 2 ≠ r) ∧ (r + 2 ≠ r + 1) ∧ (r + 2 ≠ r - 1) ∧
      (r ≠ r + 1) ∧ (r ≠ r - 1) ∧ (r + 1 ≠ r - 1) :=
    (show ∀ x : Fin 5, (x + 3 ≠ x + 2) ∧ (x + 3 ≠ x) ∧ (x + 3 ≠ x + 1) ∧ (x + 3 ≠ x - 1) ∧
        (x + 2 ≠ x) ∧ (x + 2 ≠ x + 1) ∧ (x + 2 ≠ x - 1) ∧
        (x ≠ x + 1) ∧ (x ≠ x - 1) ∧ (x + 1 ≠ x - 1) by decide) r
  have hdY₁Y₄ : Disjoint Y₁ Y₄ := Finset.disjoint_left.mpr fun x h1 h4 ↦
    hfin5_ne.2.2.2.2.2.2.2.2.2
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h4).2)
  have hY₁Y₄_union : Y₁ ∪ Y₄ = Y := by
    ext w; simp only [Y₁, Y₄, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hw ↦ (hclsY w hw).imp (And.intro hw) (And.intro hw)⟩
  have hY_card : Y₁.card + Y₄.card = Y.card := by
    rw [← Finset.card_union_of_disjoint hdY₁Y₄, hY₁Y₄_union]
  have hdAB' : Disjoint A₀ B' := by
    dsimp only [A₀, B']
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
    exact ⟨⟨fun h ↦ hfin5_ne.2.2.2.2.2.2.2.1 (hc₅_inj h), hc₅_notY₁ r⟩,
      hc₅_notX (r + 1), Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdXY⟩
  have hdAB'' : Disjoint A₀ B'' := by
    dsimp only [A₀, B'']
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
    exact ⟨⟨fun h ↦ hfin5_ne.2.2.2.2.2.2.2.2.1 (hc₅_inj h), hc₅_notY₄ r⟩,
      hc₅_notX (r - 1), Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdXY⟩
  have hdB'B'' : Disjoint B' B'' := by
    dsimp only [B', B'']
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
    exact ⟨⟨fun h ↦ hfin5_ne.2.2.2.2.2.2.2.2.2 (hc₅_inj h), hc₅_notY₄ (r + 1)⟩,
      hc₅_notY₁ (r - 1), hdY₁Y₄⟩
  have hA₀_card : A₀.card = X.card + 1 := Finset.card_insert_of_notMem (hc₅_notX r)
  have hB'_card : B'.card = Y₁.card + 1 := Finset.card_insert_of_notMem (hc₅_notY₁ (r + 1))
  have hB''_card : B''.card = Y₄.card + 1 := Finset.card_insert_of_notMem (hc₅_notY₄ (r - 1))
  have hXY_card : X.card + Y.card = R.card := by
    rw [← Finset.card_union_of_disjoint hdXY, hXY_union]
  have hpart_iff : ∀ u : V,
      (u ∈ A₀ ↔ cls u = r) ∧ (u ∈ B' ↔ cls u = r + 1) ∧ (u = a₂ ↔ cls u = r + 2) ∧
      (u = a₁ ↔ cls u = r + 3) ∧ (u ∈ B'' ↔ cls u = r - 1) := fun u ↦ by
    have hmem_S_or_R : (∃ i : Fin 5, u = c₅ i) ∨ u ∈ R := by
      by_cases huS : u ∈ S
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS; exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huS⟩)
    rcases hmem_S_or_R with ⟨i, rfl⟩ | huR
    · simp only [A₀, B', B'', a₁, a₂, Finset.mem_insert, hc₅_notX, hc₅_notY₁, hc₅_notY₄, or_false,
        hc₅_inj.eq_iff, hcls_c₅, iff_self, and_self]
    · have hne_c₅ : ∀ i : Fin 5, u ≠ c₅ i := fun i h ↦ hc₅_notR i (h ▸ huR)
      simp only [A₀, B', B'', Y₁, Y₄, a₁, a₂, Finset.mem_insert, Finset.mem_filter, hne_c₅,
        false_or]
      have huXY : u ∈ X ∨ u ∈ Y := Finset.mem_union.mp (hXY_union.symm ▸ huR)
      rcases huXY with huX | huY
      · have hcu := hclsX u huX
        have huY : u ∉ Y := Finset.disjoint_left.mp hdXY huX
        simp only [huX, huY, hcu, false_and, false_iff, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
          first | exact hfin5_ne.2.2.2.2.2.2.2.1 h | exact hfin5_ne.2.2.2.2.1 h.symm
                | exact hfin5_ne.2.1 h.symm | exact hfin5_ne.2.2.2.2.2.2.2.2.1 h
      · have huX : u ∉ X := Finset.disjoint_right.mp hdXY huY
        rcases hclsY u huY with hcu | hcu
        · simp only [huX, huY, hcu, true_and, false_iff, iff_self, and_true, true_and]
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
            first | exact hfin5_ne.2.2.2.2.2.2.2.1 h.symm
                  | exact hfin5_ne.2.2.2.2.2.1 h.symm
                  | exact hfin5_ne.2.2.1 h.symm
        · simp only [huX, huY, hcu, true_and, false_iff, iff_self, and_true, true_and]
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
            first | exact hfin5_ne.2.2.2.2.2.2.2.2.1 h.symm
                  | exact hfin5_ne.2.2.2.2.2.2.1 h.symm
                  | exact hfin5_ne.2.2.2.1 h.symm
  have hadj_cls : ∀ u w : V, G.Adj u w ↔ cls w = cls u + 1 ∨ cls w = cls u - 1 := fun u w ↦ by
    refine ⟨hcls_adj u w, fun hcw ↦ ?_⟩
    by_cases hwS : w ∈ S
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwS
      have hcj : cls (c j.val) = j := hcls_c₅ j
      rw [hcj] at hcw
      exact (hcls u j).mpr hcw.symm
    · by_cases huS : u ∈ S
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS
        have hci : cls (c i.val) = i := hcls_c₅ i
        rw [hci] at hcw
        have hsym : ∀ a b : Fin 5, (b = a + 1 ∨ b = a - 1) → (a = b - 1 ∨ a = b + 1) := by decide
        exact ((hcls w i).mpr (hsym i (cls w) hcw)).symm
      · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huS⟩
        have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩
        rw [hXY_adj u huR w hwR]
        rcases Finset.mem_union.mp (hXY_union.symm ▸ huR) with huX | huY
        · have hcu := hclsX u huX
          have hwY : w ∈ Y := by
            rcases Finset.mem_union.mp (hXY_union.symm ▸ hwR) with hwX | hwY
            · exfalso; have := hclsX w hwX; rw [hcu, this] at hcw
              exact hcw.elim (fun h ↦ hfin5_ne.2.2.2.2.2.2.2.1 h)
                (fun h ↦ hfin5_ne.2.2.2.2.2.2.2.2.1 h)
            · exact hwY
          exact Or.inl ⟨huX, hwY⟩
        · have hwX : w ∈ X := by
            rcases Finset.mem_union.mp (hXY_union.symm ▸ hwR) with hwX | hwY
            · exact hwX
            · exfalso
              have hno : ∀ p q r0 : Fin 5, (p = r0 + 1 ∨ p = r0 - 1) →
                  (q = r0 + 1 ∨ q = r0 - 1) → ¬(q = p + 1 ∨ q = p - 1) := by decide
              exact hno (cls u) (cls w) r (hclsY u huY) (hclsY w hwY) hcw
          exact Or.inr ⟨huY, hwX⟩
  have hfin5_kp : ∀ a b r0 : Fin 5, (b = a + 1 ∨ b = a - 1) ↔
      (a = r0 ∧ (b = r0 + 1 ∨ b = r0 - 1)) ∨
      ((a = r0 + 1 ∨ a = r0 - 1) ∧ b = r0) ∨
      (a = r0 + 3 ∧ b = r0 - 1) ∨
      (a = r0 - 1 ∧ b = r0 + 3) ∨
      (a = r0 + 2 ∧ (b = r0 + 3 ∨ b = r0 + 1)) ∨
      ((a = r0 + 3 ∨ a = r0 + 1) ∧ b = r0 + 2) := by decide
  refine ⟨a₁, a₂, A₀, B', B'',
    fun h ↦ hfin5_ne.1 (hc₅_inj h),
    by simp [A₀, a₁, hc₅_inj.eq_iff, hfin5_ne.2.1, hc₅_notX],
    by simp [B', a₁, hc₅_inj.eq_iff, hfin5_ne.2.2.1, hc₅_notY₁],
    by simp [B'', a₁, hc₅_inj.eq_iff, hfin5_ne.2.2.2.1, hc₅_notY₄],
    by simp [A₀, a₂, hc₅_inj.eq_iff, hfin5_ne.2.2.2.2.1, hc₅_notX],
    by simp [B', a₂, hc₅_inj.eq_iff, hfin5_ne.2.2.2.2.2.1, hc₅_notY₁],
    by simp [B'', a₂, hc₅_inj.eq_iff, hfin5_ne.2.2.2.2.2.2.1, hc₅_notY₄],
    hdAB', hdAB'', hdB'B'', by omega,
    ⟨c₅ r, Finset.mem_insert_self _ _⟩, ⟨c₅ (r + 1), Finset.mem_insert_self _ _⟩,
    ⟨c₅ (r - 1), Finset.mem_insert_self _ _⟩, by omega, by omega, fun u w ↦ ?_⟩
  rw [hadj_cls, hfin5_kp (cls u) (cls w) r]
  simp only [hpart_iff]

end SimpleGraph
