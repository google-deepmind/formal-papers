module

public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.Lie.Killing

/-!
# Bianchi Classification of 3D Unimodular Real Lie Algebras and Milnor-Basis Derivations

Complete Lie-algebra isomorphism classification of three-dimensional unimodular real Lie algebras
into the six Bianchi--Milnor classes ($\mathbb{R}^3$, $\mathfrak{heis}_3$, $\mathfrak{e}(2)$,
$\mathfrak{e}(1, 1)$, $\mathfrak{sl}(2, \mathbb{R})$, and $\mathfrak{su}(2)$), explicit Killing
form and derived-ideal invariants on `LieAlgebra.Milnor3`, and diagonal Lie derivations and
automorphisms in a Milnor basis.

## Main declarations

* `LieAlgebra.UnimodularBianchiType`, `LieAlgebra.bianchiType`, `LieAlgebra.stdBianchiCoeffs`,
  `LieAlgebra.bianchiType_stdBianchiCoeffs`, `LieAlgebra.bianchiType_neg`,
  `LieAlgebra.bianchiType_comp_equiv`, `LieAlgebra.bianchiType_smul`,
  `LieAlgebra.bianchiType_eq_*_iff`.
* `LieAlgebra.IsMilnorBasis.toMilnor3LieEquiv`,
  `LieAlgebra.IsMilnorBasis.toMilnor3LinearIsometryEquiv`.
* `LieAlgebra.Milnor3.killingForm_apply`,
  `LieAlgebra.Milnor3.killingForm_orthonormalBasis_{eq_zero_of_ne,zero,one,two}`,
  `LieAlgebra.Milnor3.finrank_derivedSeries_one`.
* `LieAlgebra.Milnor3.nonempty_lieEquiv_stdBianchiCoeffs`,
  `LieAlgebra.Milnor3.nonempty_lieEquiv_iff`, `LieAlgebra.IsMilnorBasis.nonempty_lieEquiv_iff`.
* `LieAlgebra.IsMilnorBasis.lieDerivation_diag_relation`,
  `LieAlgebra.IsMilnorBasis.diagLieDerivation`, `LieAlgebra.IsMilnorBasis.diagLieEquiv`,
  `LieAlgebra.IsMilnorBasis.expDiagLieEquiv`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-! ### Unimodular Bianchi Classification Types and Sign Invariant -/

/-- The six Lie-algebra isomorphism classes of three-dimensional unimodular real Lie algebras:
abelian ($\mathbb{R}^3$), Heisenberg ($\mathfrak{heis}_3$), Euclidean plane ($\mathfrak{e}(2)$),
Poincaré plane ($\mathfrak{e}(1, 1)$), $\mathfrak{sl}(2, \mathbb{R})$, and $\mathfrak{su}(2)$. -/
inductive UnimodularBianchiType
  | abelian | heisenberg | euclideanPlane | poincarePlane | sl2 | su2
  deriving DecidableEq, Repr

/-- The unimodular Bianchi type associated to Milnor structure constants `a : Fin 3 → ℝ`,
determined by the unordered counts of positive and negative entries up to overall negation. -/
def bianchiType (a : Fin 3 → ℝ) : UnimodularBianchiType :=
  let p := Nat.card {i : Fin 3 // 0 < a i}
  let n := Nat.card {i : Fin 3 // a i < 0}
  match max p n, min p n with
  | 0, 0 => .abelian | 1, 0 => .heisenberg | 2, 0 => .euclideanPlane
  | 1, 1 => .poincarePlane | 2, 1 => .sl2 | _, _ => .su2

/-- Definitional unfolding of `LieAlgebra.bianchiType`. -/
theorem bianchiType_def (a : Fin 3 → ℝ) :
    bianchiType a =
      match max (Nat.card {i : Fin 3 // 0 < a i}) (Nat.card {i : Fin 3 // a i < 0}),
            min (Nat.card {i : Fin 3 // 0 < a i}) (Nat.card {i : Fin 3 // a i < 0}) with
      | 0, 0 => .abelian | 1, 0 => .heisenberg | 2, 0 => .euclideanPlane
      | 1, 1 => .poincarePlane | 2, 1 => .sl2 | _, _ => .su2 := rfl

private theorem card_pos_add_neg_eq (a : Fin 3 → ℝ) :
    Nat.card {i : Fin 3 // 0 < a i} + Nat.card {i : Fin 3 // a i < 0} =
      Nat.card {i : Fin 3 // a i ≠ 0} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_iff_lt_or_gt,
      or_comm]
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith

private theorem card_subtype_eq_zero_iff (P : Fin 3 → Prop) :
    Nat.card {i : Fin 3 // P i} = 0 ↔ ∀ i : Fin 3, ¬ P i := by
  classical simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_eq_empty_iff]

private theorem card_subtype_pos_iff (P : Fin 3 → Prop) :
    0 < Nat.card {i : Fin 3 // P i} ↔ ∃ i : Fin 3, P i := by
  classical simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_pos, Finset.Nonempty]

private theorem card_subtype_eq_one_iff (P : Fin 3 → Prop) :
    Nat.card {i : Fin 3 // P i} = 1 ↔ ∃! i : Fin 3, P i := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_one]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp (hi.symm ▸ Finset.mem_singleton_self i)).2,
      fun j hj ↦ Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩,
    fun ⟨i, hi, huniq⟩ ↦ ⟨i, by ext j; simpa using ⟨huniq j, fun h ↦ h ▸ hi⟩⟩⟩

private theorem card_subtype_eq_two_iff (P : Fin 3 → Prop) :
    Nat.card {i : Fin 3 // P i} = 2 ↔ ∃ i : Fin 3, ¬ P i ∧ P (i + 1) ∧ P (i + 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_three]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, h1, h2⟩ ↦ by fin_cases i <;> simp_all⟩
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2
  all_goals simp only [h0, h1, h2, ite_true, ite_false] at h
  all_goals first | omega | exact ⟨2, h2, h0, h1⟩ | exact ⟨1, h1, h2, h0⟩ | exact ⟨0, h0, h1, h2⟩

private theorem card_subtype_eq_three_iff (P : Fin 3 → Prop) :
    Nat.card {i : Fin 3 // P i} = 3 ↔ ∀ i : Fin 3, P i := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter P).card = Fintype.card (Fin 3) ↔ _
  rw [Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]; simp

/-- Negating all three structure constants preserves `bianchiType`. -/
@[simp]
theorem bianchiType_neg (a : Fin 3 → ℝ) : bianchiType (-a) = bianchiType a := by
  have hp : Nat.card {i : Fin 3 // 0 < (-a) i} = Nat.card {i : Fin 3 // a i < 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp [Pi.neg_apply])
  have hn : Nat.card {i : Fin 3 // (-a) i < 0} = Nat.card {i : Fin 3 // 0 < a i} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp [Pi.neg_apply])
  rw [bianchiType_def, bianchiType_def, hp, hn, max_comm, min_comm]

/-- Permuting the three structure constants preserves `bianchiType`. -/
@[simp]
theorem bianchiType_comp_equiv (a : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    bianchiType (a ∘ σ) = bianchiType a := by
  have hp : Nat.card {i : Fin 3 // 0 < (a ∘ σ) i} = Nat.card {i : Fin 3 // 0 < a i} :=
    Nat.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  have hn : Nat.card {i : Fin 3 // (a ∘ σ) i < 0} = Nat.card {i : Fin 3 // a i < 0} :=
    Nat.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  rw [bianchiType_def, bianchiType_def, hp, hn]

/-- Scaling all three structure constants by any nonzero real scalar preserves `bianchiType`. -/
theorem bianchiType_smul {c : ℝ} (hc : c ≠ 0) (a : Fin 3 → ℝ) :
    bianchiType (c • a) = bianchiType a := by
  have hpos {d : ℝ} (hd : 0 < d) (x : Fin 3 → ℝ) : bianchiType (d • x) = bianchiType x := by
    have hp : Nat.card {i : Fin 3 // 0 < (d • x) i} = Nat.card {i : Fin 3 // 0 < x i} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ mul_pos_iff_of_pos_left hd)
    have hn : Nat.card {i : Fin 3 // (d • x) i < 0} = Nat.card {i : Fin 3 // x i < 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun i ↦
        ⟨fun h ↦ by nlinarith [show (d • x) i = d * x i from rfl],
         fun h ↦ by nlinarith [show (d • x) i = d * x i from rfl]⟩)
    rw [bianchiType_def, bianchiType_def, hp, hn]
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · rw [show c • a = (-c) • (-a) by rw [smul_neg, neg_smul, neg_neg],
      hpos (neg_pos.mpr hc'), bianchiType_neg]
  · exact hpos hc' a

private theorem bianchiType_eq_iff_counts (a : Fin 3 → ℝ) :
    let p := Nat.card {i : Fin 3 // 0 < a i}
    let n := Nat.card {i : Fin 3 // a i < 0}
    (bianchiType a = .abelian ↔ p + n = 0) ∧
    (bianchiType a = .heisenberg ↔ p + n = 1) ∧
    (bianchiType a = .euclideanPlane ↔ (p = 2 ∧ n = 0) ∨ (p = 0 ∧ n = 2)) ∧
    (bianchiType a = .poincarePlane ↔ p = 1 ∧ n = 1) ∧
    (bianchiType a = .sl2 ↔ p + n = 3 ∧ 0 < p ∧ 0 < n) ∧
    (bianchiType a = .su2 ↔ p = 3 ∨ n = 3) := by
  have hle : Nat.card {i : Fin 3 // 0 < a i} + Nat.card {i : Fin 3 // a i < 0} ≤ 3 := by
    classical
    rw [card_pos_add_neg_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_univ _).trans_eq (by decide)
  generalize hp : Nat.card {i : Fin 3 // 0 < a i} = p at hle ⊢
  generalize hn : Nat.card {i : Fin 3 // a i < 0} = n at hle ⊢
  rw [bianchiType_def, hp, hn]
  have hp3 : p ≤ 3 := by omega
  have hn3 : n ≤ 3 := by omega
  interval_cases p <;> interval_cases n <;> simp_all

/-- `bianchiType a = .abelian` if and only if all three structure constants vanish. -/
theorem bianchiType_eq_abelian_iff (a : Fin 3 → ℝ) :
    bianchiType a = .abelian ↔ ∀ i : Fin 3, a i = 0 := by
  rw [(bianchiType_eq_iff_counts a).1, card_pos_add_neg_eq, card_subtype_eq_zero_iff]; simp

/-- `bianchiType a = .heisenberg` if and only if exactly one structure constant is nonzero. -/
theorem bianchiType_eq_heisenberg_iff (a : Fin 3 → ℝ) :
    bianchiType a = .heisenberg ↔ ∃! i : Fin 3, a i ≠ 0 := by
  rw [(bianchiType_eq_iff_counts a).2.1, card_pos_add_neg_eq, card_subtype_eq_one_iff]

/-- `bianchiType a = .euclideanPlane` if and only if one structure constant vanishes and the other
two have the same nonzero sign. -/
theorem bianchiType_eq_euclideanPlane_iff (a : Fin 3 → ℝ) :
    bianchiType a = .euclideanPlane ↔ ∃ i : Fin 3, a i = 0 ∧ 0 < a (i + 1) * a (i + 2) := by
  rw [(bianchiType_eq_iff_counts a).2.2.1, card_subtype_eq_two_iff, card_subtype_eq_zero_iff,
    card_subtype_eq_zero_iff, card_subtype_eq_two_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hmul⟩ ↦ ?_⟩
  · rcases h with ⟨⟨i, hi, h1, h2⟩, hno⟩ | ⟨hno, ⟨i, hi, h1, h2⟩⟩
    · exact ⟨i, le_antisymm (not_lt.mp hi) (not_lt.mp (hno i)), mul_pos h1 h2⟩
    · exact ⟨i, le_antisymm (not_lt.mp (hno i)) (not_lt.mp hi), mul_pos_of_neg_of_neg h1 h2⟩
  · rcases mul_pos_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨i, by linarith, h1, h2⟩, fun j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp at hi h1 h2 ⊢ <;> linarith⟩
    · exact Or.inr ⟨fun j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp at hi h1 h2 ⊢ <;> linarith, ⟨i, by linarith, h1, h2⟩⟩

/-- `bianchiType a = .poincarePlane` if and only if one structure constant vanishes and the other
two have opposite signs. -/
theorem bianchiType_eq_poincarePlane_iff (a : Fin 3 → ℝ) :
    bianchiType a = .poincarePlane ↔ ∃ i : Fin 3, a i = 0 ∧ a (i + 1) * a (i + 2) < 0 := by
  rw [(bianchiType_eq_iff_counts a).2.2.2.1, card_subtype_eq_one_iff, card_subtype_eq_one_iff]
  refine ⟨fun ⟨⟨p, hp, hpu⟩, ⟨n, hn, hnu⟩⟩ ↦ ?_, fun ⟨i, hi, hmul⟩ ↦ ?_⟩
  · have hne : p ≠ n := fun h ↦ by linarith [h ▸ hp]
    have htriple : ∃ k : Fin 3,
        k ≠ p ∧ k ≠ n ∧ ((k + 1 = p ∧ k + 2 = n) ∨ (k + 1 = n ∧ k + 2 = p)) := by
      fin_cases p <;> fin_cases n <;> first | exact absurd rfl hne | decide
    obtain ⟨k, hkp, hkn, hord⟩ := htriple
    refine ⟨k, ?_, ?_⟩
    · rcases lt_trichotomy (a k) 0 with h | h | h
      · exact absurd (hnu k h) hkn
      · exact h
      · exact absurd (hpu k h) hkp
    · rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact mul_neg_of_pos_of_neg hp hn
      · rw [h1, h2]; exact mul_neg_of_neg_of_pos hn hp
  · rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨⟨i + 1, h1, fun j hj ↦ ?_⟩, ⟨i + 2, h2, fun j hj ↦ ?_⟩⟩ <;>
        (fin_cases i <;> fin_cases j <;> dsimp at hi h1 h2 hj ⊢ <;> linarith)
    · refine ⟨⟨i + 2, h2, fun j hj ↦ ?_⟩, ⟨i + 1, h1, fun j hj ↦ ?_⟩⟩ <;>
        (fin_cases i <;> fin_cases j <;> dsimp at hi h1 h2 hj ⊢ <;> linarith)

/-- `bianchiType a = .sl2` if and only if all three structure constants are nonzero and both
signs occur. -/
theorem bianchiType_eq_sl2_iff (a : Fin 3 → ℝ) :
    bianchiType a = .sl2 ↔
      (∀ i : Fin 3, a i ≠ 0) ∧ (∃ i : Fin 3, 0 < a i) ∧ (∃ j : Fin 3, a j < 0) := by
  rw [(bianchiType_eq_iff_counts a).2.2.2.2.1, card_pos_add_neg_eq, card_subtype_eq_three_iff,
    card_subtype_pos_iff, card_subtype_pos_iff]

/-- `bianchiType a = .su2` if and only if all three structure constants are strictly positive or
all three are strictly negative. -/
theorem bianchiType_eq_su2_iff (a : Fin 3 → ℝ) :
    bianchiType a = .su2 ↔ (∀ i : Fin 3, 0 < a i) ∨ (∀ i : Fin 3, a i < 0) := by
  rw [(bianchiType_eq_iff_counts a).2.2.2.2.2, card_subtype_eq_three_iff,
    card_subtype_eq_three_iff]

/-- Canonical Milnor structure constants representing each of the six unimodular Bianchi classes. -/
def stdBianchiCoeffs : UnimodularBianchiType → (Fin 3 → ℝ)
  | .abelian => ![0, 0, 0] | .heisenberg => ![1, 0, 0] | .euclideanPlane => ![1, 1, 0]
  | .poincarePlane => ![1, 0, -1] | .sl2 => ![1, 1, -1] | .su2 => ![1, 1, 1]

@[simp] theorem stdBianchiCoeffs_abelian : stdBianchiCoeffs .abelian = ![0, 0, 0] := rfl

@[simp] theorem stdBianchiCoeffs_heisenberg : stdBianchiCoeffs .heisenberg = ![1, 0, 0] := rfl

@[simp] theorem stdBianchiCoeffs_euclideanPlane :
    stdBianchiCoeffs .euclideanPlane = ![1, 1, 0] := rfl

@[simp] theorem stdBianchiCoeffs_poincarePlane :
    stdBianchiCoeffs .poincarePlane = ![1, 0, -1] := rfl

@[simp] theorem stdBianchiCoeffs_sl2 : stdBianchiCoeffs .sl2 = ![1, 1, -1] := rfl

@[simp] theorem stdBianchiCoeffs_su2 : stdBianchiCoeffs .su2 = ![1, 1, 1] := rfl

/-- Each canonical representative `stdBianchiCoeffs t` realizes Bianchi type `t`. -/
@[simp]
theorem bianchiType_stdBianchiCoeffs (t : UnimodularBianchiType) :
    bianchiType (stdBianchiCoeffs t) = t := by
  cases t
  · rw [bianchiType_eq_abelian_iff]; intro i; fin_cases i <;> rfl
  · rw [bianchiType_eq_heisenberg_iff]
    exact ⟨0, by norm_num, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · rw [bianchiType_eq_euclideanPlane_iff]; exact ⟨2, by norm_num, by norm_num⟩
  · rw [bianchiType_eq_poincarePlane_iff]; exact ⟨1, by norm_num, by norm_num⟩
  · rw [bianchiType_eq_sl2_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · rw [bianchiType_eq_su2_iff]; exact Or.inl fun i ↦ by fin_cases i <;> norm_num

/-! ### Canonical Isomorphism from a Milnor Basis to `Milnor3` -/

namespace IsMilnorBasis

section ToMilnor3

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {e : OrthonormalBasis (Fin 3) ℝ L} {l₁ l₂ l₃ : ℝ}

/-- Cyclic bracket relation $[e_{i+1}, e_{i+2}] = a_i e_i$ in a Milnor basis. -/
theorem lie_cyclic {a : Fin 3 → ℝ} (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (i : Fin 3) :
    ⁅e (i + 1), e (i + 2)⁆ = a i • e i := by
  fin_cases i
  · exact h.lie_one_two
  · exact h.lie_two_zero
  · exact h.lie_zero_one

/-- Canonical Lie algebra isomorphism from a metric Lie algebra equipped with a Milnor basis to
`Milnor3 l₁ l₂ l₃`, sending `e i` to `Milnor3.orthonormalBasis l₁ l₂ l₃ i`. -/
def toMilnor3LieEquiv (h : IsMilnorBasis e l₁ l₂ l₃) : L ≃ₗ⁅ℝ⁆ Milnor3 l₁ l₂ l₃ :=
  let φ : L ≃ₗ[ℝ] Milnor3 l₁ l₂ l₃ :=
    e.repr.toLinearEquiv.trans (Milnor3.euclideanEquiv l₁ l₂ l₃).symm.toLinearEquiv
  { φ with
    map_lie' := fun {x y} ↦ by
      have hcoord (u : L) (i : Fin 3) : (φ u).toEuclidean i = ⟪e i, u⟫ := e.repr_apply_apply u i
      have hexp (u : L) : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
        simpa only [Fin.sum_univ_three] using e.sum_repr' u
      refine Milnor3.ext fun i ↦ ?_
      change (φ ⁅x, y⁆).toEuclidean i = ⁅φ x, φ y⁆.toEuclidean i
      rw [hcoord ⁅x, y⁆ i]
      conv_lhs => rw [← hexp x, ← hexp y]
      fin_cases i <;>
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
          h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two, h.lie_two_zero,
          h.lie_two_one, inner_add_right, real_inner_smul_right, e.inner_eq_ite] <;>
        norm_num <;> rw [hcoord, hcoord, hcoord, hcoord] <;> ring }

/-- Canonical linear isometry equivalence from a metric Lie algebra equipped with a Milnor basis
to `Milnor3 l₁ l₂ l₃`, underlying `IsMilnorBasis.toMilnor3LieEquiv`. -/
def toMilnor3LinearIsometryEquiv (h : IsMilnorBasis e l₁ l₂ l₃) : L ≃ₗᵢ[ℝ] Milnor3 l₁ l₂ l₃ :=
  h.toMilnor3LieEquiv.toLinearEquiv.isometryOfInner fun x y ↦ by
    change ⟪(Milnor3.euclideanEquiv l₁ l₂ l₃).symm (e.repr x),
      (Milnor3.euclideanEquiv l₁ l₂ l₃).symm (e.repr y)⟫ = ⟪x, y⟫
    rw [(Milnor3.euclideanEquiv l₁ l₂ l₃).symm.inner_map_map, e.repr.inner_map_map]

/-- `toMilnor3LinearIsometryEquiv` and `toMilnor3LieEquiv` have the same underlying function. -/
theorem toMilnor3LinearIsometryEquiv_eq_toMilnor3LieEquiv (h : IsMilnorBasis e l₁ l₂ l₃) (x : L) :
    h.toMilnor3LinearIsometryEquiv x = h.toMilnor3LieEquiv x := rfl

@[simp]
theorem toMilnor3LieEquiv_apply_basis (h : IsMilnorBasis e l₁ l₂ l₃) (i : Fin 3) :
    h.toMilnor3LieEquiv (e i) = Milnor3.orthonormalBasis l₁ l₂ l₃ i := by
  refine Milnor3.ext fun j ↦ ?_
  change (e.repr (e i)) j = (Milnor3.orthonormalBasis l₁ l₂ l₃ i).toEuclidean j
  rw [e.repr_apply_apply, e.inner_eq_ite, Milnor3.toEuclidean_orthonormalBasis]

@[simp]
theorem toMilnor3LieEquiv_symm_apply_basis (h : IsMilnorBasis e l₁ l₂ l₃) (i : Fin 3) :
    h.toMilnor3LieEquiv.symm (Milnor3.orthonormalBasis l₁ l₂ l₃ i) = e i := by
  rw [← h.toMilnor3LieEquiv_apply_basis i, LieEquiv.symm_apply_apply]

@[simp]
theorem toMilnor3LinearIsometryEquiv_apply_basis (h : IsMilnorBasis e l₁ l₂ l₃) (i : Fin 3) :
    h.toMilnor3LinearIsometryEquiv (e i) = Milnor3.orthonormalBasis l₁ l₂ l₃ i :=
  h.toMilnor3LieEquiv_apply_basis i

@[simp]
theorem toMilnor3LinearIsometryEquiv_symm_apply_basis (h : IsMilnorBasis e l₁ l₂ l₃) (i : Fin 3) :
    h.toMilnor3LinearIsometryEquiv.symm (Milnor3.orthonormalBasis l₁ l₂ l₃ i) = e i :=
  h.toMilnor3LieEquiv_symm_apply_basis i

end ToMilnor3

end IsMilnorBasis

/-! ### Killing Form, Derived Ideal, and Complete Bianchi Classification on `Milnor3` -/

namespace Milnor3

section Invariants

variable {l₁ l₂ l₃ : ℝ}

/-- Explicit coordinate formula for the Killing form of `Milnor3 l₁ l₂ l₃`. -/
theorem killingForm_apply (u v : Milnor3 l₁ l₂ l₃) :
    killingForm ℝ (Milnor3 l₁ l₂ l₃) u v =
      -2 * l₂ * l₃ * (u.toEuclidean 0 * v.toEuclidean 0)
      - 2 * l₃ * l₁ * (u.toEuclidean 1 * v.toEuclidean 1)
      - 2 * l₁ * l₂ * (u.toEuclidean 2 * v.toEuclidean 2) := by
  let b := orthonormalBasis l₁ l₂ l₃
  rw [killingForm_apply_apply, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three]
  have hinner (i : Fin 3) (w : Milnor3 l₁ l₂ l₃) : ⟪b i, w⟫ = w.toEuclidean i := by
    change ⟪(b i).toEuclidean, w.toEuclidean⟫ = w.toEuclidean i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [b]
  simp only [LinearMap.comp_apply, ad_apply, hinner, toEuclidean_lie_zero, toEuclidean_lie_one,
    toEuclidean_lie_two, b, toEuclidean_orthonormalBasis]
  norm_num; ring

/-- The standard Milnor basis diagonalizes the Killing form of `Milnor3 l₁ l₂ l₃`. -/
theorem killingForm_orthonormalBasis_eq_zero_of_ne {i j : Fin 3} (hij : i ≠ j) :
    killingForm ℝ (Milnor3 l₁ l₂ l₃)
      (orthonormalBasis l₁ l₂ l₃ i) (orthonormalBasis l₁ l₂ l₃ j) = 0 := by
  rw [killingForm_apply]; fin_cases i <;> fin_cases j <;> simp_all

/-- First diagonal Killing form entry on `Milnor3 l₁ l₂ l₃`: $\kappa(e_0, e_0) = -2 l_2 l_3$. -/
theorem killingForm_orthonormalBasis_zero (l₁ l₂ l₃ : ℝ) :
    killingForm ℝ (Milnor3 l₁ l₂ l₃)
      (orthonormalBasis l₁ l₂ l₃ 0) (orthonormalBasis l₁ l₂ l₃ 0) = -2 * l₂ * l₃ := by
  rw [killingForm_apply]; simp

/-- Second diagonal Killing form entry on `Milnor3 l₁ l₂ l₃`: $\kappa(e_1, e_1) = -2 l_3 l_1$. -/
theorem killingForm_orthonormalBasis_one (l₁ l₂ l₃ : ℝ) :
    killingForm ℝ (Milnor3 l₁ l₂ l₃)
      (orthonormalBasis l₁ l₂ l₃ 1) (orthonormalBasis l₁ l₂ l₃ 1) = -2 * l₃ * l₁ := by
  rw [killingForm_apply]; simp

/-- Third diagonal Killing form entry on `Milnor3 l₁ l₂ l₃`: $\kappa(e_2, e_2) = -2 l_1 l_2$. -/
theorem killingForm_orthonormalBasis_two (l₁ l₂ l₃ : ℝ) :
    killingForm ℝ (Milnor3 l₁ l₂ l₃)
      (orthonormalBasis l₁ l₂ l₃ 2) (orthonormalBasis l₁ l₂ l₃ 2) = -2 * l₁ * l₂ := by
  rw [killingForm_apply]; simp

private theorem toEuclidean_sum_smul {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (idx : ι → Fin 3) (j : Fin 3) :
    (∑ i ∈ s, f i • orthonormalBasis l₁ l₂ l₃ (idx i)).toEuclidean j =
      ∑ i ∈ s, f i * (orthonormalBasis l₁ l₂ l₃ (idx i)).toEuclidean j := by
  let φ : Milnor3 l₁ l₂ l₃ →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj j).toLinearMap.comp (euclideanEquiv l₁ l₂ l₃).toLinearMap
  change φ (∑ i ∈ s, f i • orthonormalBasis l₁ l₂ l₃ (idx i)) = _
  simp only [map_sum, map_smul, smul_eq_mul]; rfl

private theorem mem_derivedSeries_one_iff (a : Fin 3 → ℝ) (x : Milnor3 (a 0) (a 1) (a 2)) :
    x ∈ derivedSeries ℝ (Milnor3 (a 0) (a 1) (a 2)) 1 ↔
      ∀ i : Fin 3, a i = 0 → x.toEuclidean i = 0 := by
  let M := Milnor3 (a 0) (a 1) (a 2)
  let b := orthonormalBasis (a 0) (a 1) (a 2)
  refine ⟨fun hx i hai ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : (derivedSeries ℝ M 1).toSubmodule ≤
        LinearMap.ker ((EuclideanSpace.proj i).toLinearMap.comp
          (euclideanEquiv (a 0) (a 1) (a 2)).toLinearMap) := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      fin_cases i <;> dsimp at hai
      · change (⁅u, v⁆ : M).toEuclidean 0 = 0; rw [toEuclidean_lie_zero, hai, zero_mul]
      · change (⁅u, v⁆ : M).toEuclidean 1 = 0; rw [toEuclidean_lie_one, hai, zero_mul]
      · change (⁅u, v⁆ : M).toEuclidean 2 = 0; rw [toEuclidean_lie_two, hai, zero_mul]
    exact hsub hx
  · have hexp : x = ∑ i : Fin 3, x.toEuclidean i • b i := by
      refine ext fun j ↦ ?_; rw [toEuclidean_sum_smul, Fin.sum_univ_three]; fin_cases j <;> simp
    rw [hexp]
    refine Submodule.sum_mem (derivedSeries ℝ M 1).toSubmodule fun i _ ↦ ?_
    by_cases hai : a i = 0
    · rw [hx i hai, zero_smul]; exact Submodule.zero_mem _
    · have hlie : ⁅b (i + 1), b (i + 2)⁆ ∈ derivedSeries ℝ M 1 := by
        change ⁅b (i + 1), b (i + 2)⁆ ∈ (derivedSeries ℝ M 1).toSubmodule
        rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
        exact Submodule.subset_span ⟨b (i + 1), b (i + 2), rfl⟩
      have hsmul := (derivedSeries ℝ M 1).smul_mem (x.toEuclidean i * (a i)⁻¹) hlie
      rwa [(isMilnorBasis (a 0) (a 1) (a 2)).lie_cyclic (a := a) i, smul_smul,
        mul_assoc, inv_mul_cancel₀ hai, mul_one] at hsmul

/-- The dimension of the derived ideal $[L, L]$ of `Milnor3 (a 0) (a 1) (a 2)` equals the number
of nonzero structure constants among `a 0`, `a 1`, `a 2`. -/
theorem finrank_derivedSeries_one (a : Fin 3 → ℝ) :
    Module.finrank ℝ (derivedSeries ℝ (Milnor3 (a 0) (a 1) (a 2)) 1) =
      Nat.card {i : Fin 3 // a i ≠ 0} := by
  let M := Milnor3 (a 0) (a 1) (a 2)
  let b := orthonormalBasis (a 0) (a 1) (a 2)
  let ι := {i : Fin 3 // a i ≠ 0}
  classical
  have hcoord (f : ι → ℝ) (j : Fin 3) :
      (∑ i : ι, f i • b i.val).toEuclidean j = if hj : a j ≠ 0 then f ⟨j, hj⟩ else 0 := by
    rw [toEuclidean_sum_smul]
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hne; have hji : j ≠ i.val := fun h ↦ hne (Subtype.ext h.symm); simp [hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun i _ ↦ by
        have hji : j ≠ i.val := fun h ↦ hj (h ▸ i.property); simp [hji]
  let e : derivedSeries ℝ M 1 ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i ↦ x.val.toEuclidean i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨∑ i : ι, f i • b i.val, by
        rw [mem_derivedSeries_one_iff]; intro j hj; simp [hcoord, hj]⟩
      left_inv := fun x ↦ by
        ext j; change (∑ i : ι, x.val.toEuclidean i.val • b i.val).toEuclidean j =
          x.val.toEuclidean j
        rw [hcoord]; split_ifs with hj
        · rfl
        · exact ((mem_derivedSeries_one_iff a x.val).mp x.property j (not_not.mp hj)).symm
      right_inv := fun f ↦ by
        ext ⟨j, hj⟩; change (∑ i : ι, f i • b i.val).toEuclidean j = f ⟨j, hj⟩; simp [hcoord, hj] }
  rw [e.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

end Invariants

/-! ### Elementary Lie Equivalences and Complete Bianchi Classification -/

section Classification

private def diagScaleEquiv {l₁ l₂ l₃ l₁' l₂' l₃' : ℝ} (c : Fin 3 → ℝ)
    (hc : ∀ i, c i ≠ 0) (h0 : c 0 * l₁ = l₁' * (c 1 * c 2))
    (h1 : c 1 * l₂ = l₂' * (c 2 * c 0)) (h2 : c 2 * l₃ = l₃' * (c 0 * c 1)) :
    Milnor3 l₁ l₂ l₃ ≃ₗ⁅ℝ⁆ Milnor3 l₁' l₂' l₃' where
  toFun u := ofEuclidean <| WithLp.toLp 2 fun i ↦ c i * u.toEuclidean i
  invFun v := ofEuclidean <| WithLp.toLp 2 fun i ↦ (c i)⁻¹ * v.toEuclidean i
  left_inv u := ext fun i ↦ by
    change (c i)⁻¹ * (c i * u.toEuclidean i) = u.toEuclidean i; field_simp [hc i]
  right_inv v := ext fun i ↦ by
    change c i * ((c i)⁻¹ * v.toEuclidean i) = v.toEuclidean i; field_simp [hc i]
  map_add' u v := ext fun i ↦ by
    change c i * (u.toEuclidean i + v.toEuclidean i) =
      c i * u.toEuclidean i + c i * v.toEuclidean i; ring
  map_smul' r u := ext fun i ↦ by
    change c i * (r * u.toEuclidean i) = r * (c i * u.toEuclidean i); ring
  map_lie' {u v} := ext fun i ↦ by
    fin_cases i
    · change c 0 * (l₁ * (u.toEuclidean 1 * v.toEuclidean 2 - u.toEuclidean 2 * v.toEuclidean 1)) =
        l₁' * ((c 1 * u.toEuclidean 1) * (c 2 * v.toEuclidean 2) -
          (c 2 * u.toEuclidean 2) * (c 1 * v.toEuclidean 1))
      linear_combination (u.toEuclidean 1 * v.toEuclidean 2 - u.toEuclidean 2 * v.toEuclidean 1) *
        h0
    · change c 1 * (l₂ * (u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2)) =
        l₂' * ((c 2 * u.toEuclidean 2) * (c 0 * v.toEuclidean 0) -
          (c 0 * u.toEuclidean 0) * (c 2 * v.toEuclidean 2))
      linear_combination (u.toEuclidean 2 * v.toEuclidean 0 - u.toEuclidean 0 * v.toEuclidean 2) *
        h1
    · change c 2 * (l₃ * (u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0)) =
        l₃' * ((c 0 * u.toEuclidean 0) * (c 1 * v.toEuclidean 1) -
          (c 1 * u.toEuclidean 1) * (c 0 * v.toEuclidean 0))
      linear_combination (u.toEuclidean 0 * v.toEuclidean 1 - u.toEuclidean 1 * v.toEuclidean 0) *
        h2

private def cycleEquiv (l₁ l₂ l₃ : ℝ) : Milnor3 l₁ l₂ l₃ ≃ₗ⁅ℝ⁆ Milnor3 l₂ l₃ l₁ where
  toFun u := ofEuclidean <| WithLp.toLp 2 ![u.toEuclidean 1, u.toEuclidean 2, u.toEuclidean 0]
  invFun v := ofEuclidean <| WithLp.toLp 2 ![v.toEuclidean 2, v.toEuclidean 0, v.toEuclidean 1]
  left_inv _ := ext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := ext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := ext fun i ↦ by fin_cases i <;> rfl
  map_lie' {_ _} := ext fun i ↦ by fin_cases i <;> rfl

private theorem nonempty_equiv_of_neg {l₁ l₂ l₃ a b c : ℝ}
    (h : Nonempty (Milnor3 (-l₁) (-l₂) (-l₃) ≃ₗ⁅ℝ⁆ Milnor3 a b c)) :
    Nonempty (Milnor3 l₁ l₂ l₃ ≃ₗ⁅ℝ⁆ Milnor3 a b c) :=
  h.map fun e ↦ (diagScaleEquiv (fun _ ↦ -1) (fun _ ↦ by norm_num)
    (by ring) (by ring) (by ring)).trans e

private theorem nonempty_equiv_of_neg_zero {l₁ l₂ a b c : ℝ}
    (h : Nonempty (Milnor3 (-l₁) (-l₂) 0 ≃ₗ⁅ℝ⁆ Milnor3 a b c)) :
    Nonempty (Milnor3 l₁ l₂ 0 ≃ₗ⁅ℝ⁆ Milnor3 a b c) :=
  h.map fun e ↦ (diagScaleEquiv (fun _ ↦ -1) (fun _ ↦ by norm_num)
    (by ring) (by ring) (by ring)).trans e

private theorem nonempty_equiv_of_cycle {l₁ l₂ l₃ a b c : ℝ}
    (h : Nonempty (Milnor3 l₂ l₃ l₁ ≃ₗ⁅ℝ⁆ Milnor3 a b c)) :
    Nonempty (Milnor3 l₁ l₂ l₃ ≃ₗ⁅ℝ⁆ Milnor3 a b c) :=
  h.map fun e ↦ (cycleEquiv l₁ l₂ l₃).trans e

private theorem nonempty_equiv_cycle_to_two {a : Fin 3 → ℝ} {b₀ b₁ b₂ : ℝ} (i : Fin 3)
    (h : Nonempty (Milnor3 (a (i + 1)) (a (i + 2)) (a i) ≃ₗ⁅ℝ⁆ Milnor3 b₀ b₁ b₂)) :
    Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 b₀ b₁ b₂) := by
  fin_cases i
  · exact nonempty_equiv_of_cycle h
  · exact nonempty_equiv_of_cycle (nonempty_equiv_of_cycle h)
  · exact h

private theorem nonempty_equiv_two_ne_zero {l₁ l₂ s₁ s₂ : ℝ}
    (h1 : 0 < s₁ * l₁) (h2 : 0 < s₂ * l₂) (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1) :
    Nonempty (Milnor3 l₁ l₂ 0 ≃ₗ⁅ℝ⁆ Milnor3 s₁ s₂ 0) :=
  ⟨diagScaleEquiv ![Real.sqrt (s₂ * l₂), Real.sqrt (s₁ * l₁), Real.sqrt ((s₁ * l₁) * (s₂ * l₂))]
    (fun i ↦ by fin_cases i <;> exact Real.sqrt_ne_zero'.mpr (by positivity))
    (by dsimp; rw [Real.sqrt_mul h1.le]
        linear_combination -Real.sqrt (s₂ * l₂) * (l₁ * hs1 + s₁ * Real.mul_self_sqrt h1.le))
    (by dsimp; rw [Real.sqrt_mul h1.le]
        linear_combination -Real.sqrt (s₁ * l₁) * (l₂ * hs2 + s₂ * Real.mul_self_sqrt h2.le))
    (by dsimp; ring)⟩

private theorem nonempty_equiv_all_ne_zero {l₁ l₂ l₃ s₁ s₂ s₃ : ℝ}
    (h1 : 0 < s₁ * l₁) (h2 : 0 < s₂ * l₂) (h3 : 0 < s₃ * l₃)
    (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1) (hs3 : s₃ ^ 2 = 1) :
    Nonempty (Milnor3 l₁ l₂ l₃ ≃ₗ⁅ℝ⁆ Milnor3 s₁ s₂ s₃) :=
  ⟨diagScaleEquiv
    ![Real.sqrt ((s₂ * l₂) * (s₃ * l₃)), Real.sqrt ((s₃ * l₃) * (s₁ * l₁)),
      Real.sqrt ((s₁ * l₁) * (s₂ * l₂))]
    (fun i ↦ by fin_cases i <;> exact Real.sqrt_ne_zero'.mpr (by positivity))
    (by dsimp; rw [Real.sqrt_mul h3.le, Real.sqrt_mul h1.le, Real.sqrt_mul h2.le]
        linear_combination -Real.sqrt (s₂ * l₂) * Real.sqrt (s₃ * l₃) *
          (l₁ * hs1 + s₁ * Real.mul_self_sqrt h1.le))
    (by dsimp; rw [Real.sqrt_mul h3.le, Real.sqrt_mul h1.le, Real.sqrt_mul h2.le]
        linear_combination -Real.sqrt (s₃ * l₃) * Real.sqrt (s₁ * l₁) *
          (l₂ * hs2 + s₂ * Real.mul_self_sqrt h2.le))
    (by dsimp; rw [Real.sqrt_mul h3.le, Real.sqrt_mul h1.le, Real.sqrt_mul h2.le]
        linear_combination -Real.sqrt (s₁ * l₁) * Real.sqrt (s₂ * l₂) *
          (l₃ * hs3 + s₃ * Real.mul_self_sqrt h3.le))⟩

/-- Every `Milnor3 (a 0) (a 1) (a 2)` is isomorphic as a real Lie algebra to the canonical
representative of its Bianchi type `bianchiType a`. -/
theorem nonempty_lieEquiv_stdBianchiCoeffs (a : Fin 3 → ℝ) :
    Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆
      Milnor3 (stdBianchiCoeffs (bianchiType a) 0)
        (stdBianchiCoeffs (bianchiType a) 1)
        (stdBianchiCoeffs (bianchiType a) 2)) := by
  cases ht : bianchiType a
  · change Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 0 0 0)
    have h0 := (bianchiType_eq_abelian_iff a).mp ht
    rw [h0 0, h0 1, h0 2]; exact ⟨LieEquiv.refl⟩
  · change Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 1 0 0)
    obtain ⟨i, hi, huniq⟩ := (bianchiType_eq_heisenberg_iff a).mp ht
    have hz (j : Fin 3) (hji : j ≠ i) : a j = 0 := by_contra fun h ↦ hji (huniq j h)
    refine nonempty_equiv_cycle_to_two (i + 2) ?_
    have hi1 : i + 2 + 1 = i := by fin_cases i <;> decide
    have hne1 : i + 2 + 2 ≠ i := by fin_cases i <;> decide
    have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
    rw [hi1, hz _ hne1, hz _ hne2]
    exact ⟨diagScaleEquiv ![(a i)⁻¹, 1, 1]
      (fun j ↦ by fin_cases j <;> simp [hi]) (by dsimp; field_simp) (by dsimp; ring)
      (by dsimp; ring)⟩
  · change Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 1 1 0)
    obtain ⟨i, hi, hmul⟩ := (bianchiType_eq_euclideanPlane_iff a).mp ht
    refine nonempty_equiv_cycle_to_two i ?_; rw [hi]
    rcases mul_pos_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact nonempty_equiv_two_ne_zero (by linarith) (by linarith) (by norm_num) (by norm_num)
    · exact nonempty_equiv_of_neg_zero (nonempty_equiv_two_ne_zero (s₁ := 1) (s₂ := 1)
        (by linarith) (by linarith) (by norm_num) (by norm_num))
  · change Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 1 0 (-1))
    obtain ⟨i, hi, hmul⟩ := (bianchiType_eq_poincarePlane_iff a).mp ht
    refine nonempty_equiv_cycle_to_two i ?_; rw [hi]
    have hrot : Milnor3 (-1) 1 0 ≃ₗ⁅ℝ⁆ Milnor3 1 0 (-1) := cycleEquiv (-1) 1 0
    rcases mul_neg_iff.mp hmul with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact nonempty_equiv_of_neg_zero ((nonempty_equiv_two_ne_zero (s₁ := -1) (s₂ := 1)
        (by linarith) (by linarith) (by norm_num) (by norm_num)).map (·.trans hrot))
    · exact (nonempty_equiv_two_ne_zero (s₁ := -1) (s₂ := 1)
        (by linarith) (by linarith) (by norm_num) (by norm_num)).map (·.trans hrot)
  · change Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 1 1 (-1))
    obtain ⟨hne, ⟨i, hi⟩, ⟨j, hj⟩⟩ := (bianchiType_eq_sl2_iff a).mp ht
    have hsl (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : z < 0) :
        Nonempty (Milnor3 x y z ≃ₗ⁅ℝ⁆ Milnor3 1 1 (-1)) :=
      nonempty_equiv_all_ne_zero (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by norm_num)
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;>
      rcases lt_or_gt_of_ne (hne 1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne 2) with h2 | h2
    · fin_cases i <;> dsimp at hi <;> linarith
    · exact nonempty_equiv_of_neg (hsl (-a 0) (-a 1) (-a 2) (by linarith) (by linarith)
        (by linarith))
    · exact nonempty_equiv_cycle_to_two 1 (nonempty_equiv_of_neg
        (hsl (-a 2) (-a 0) (-a 1) (by linarith) (by linarith) (by linarith)))
    · exact nonempty_equiv_cycle_to_two 0 (hsl (a 1) (a 2) (a 0) h1 h2 h0)
    · exact nonempty_equiv_cycle_to_two 0 (nonempty_equiv_of_neg
        (hsl (-a 1) (-a 2) (-a 0) (by linarith) (by linarith) (by linarith)))
    · exact nonempty_equiv_cycle_to_two 1 (hsl (a 2) (a 0) (a 1) h2 h0 h1)
    · exact hsl (a 0) (a 1) (a 2) h0 h1 h2
    · fin_cases j <;> dsimp at hj <;> linarith
  · change Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 1 1 1)
    have hsu (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
        Nonempty (Milnor3 x y z ≃ₗ⁅ℝ⁆ Milnor3 1 1 1) :=
      nonempty_equiv_all_ne_zero (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by norm_num)
    rcases (bianchiType_eq_su2_iff a).mp ht with hpos | hneg
    · exact hsu _ _ _ (hpos 0) (hpos 1) (hpos 2)
    · exact nonempty_equiv_of_neg (hsu _ _ _ (by linarith [hneg 0]) (by linarith [hneg 1])
        (by linarith [hneg 2]))

private theorem finrank_derivedSeries_one_eq_of_lieEquiv {L₁ L₂ : Type*}
    [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    Module.finrank ℝ (derivedSeries ℝ L₁ 1) = Module.finrank ℝ (derivedSeries ℝ L₂ 1) :=
  ({ toFun := fun x ↦ ⟨e x.val,
       (LieIdeal.derivedSeries_map_le (f := e.toLieHom) 1) (LieIdeal.mem_map x.property)⟩
     invFun := fun y ↦ ⟨e.symm y.val,
       (LieIdeal.derivedSeries_map_le (f := e.symm.toLieHom) 1) (LieIdeal.mem_map y.property)⟩
     left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
     right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
     map_add' := fun x y ↦ Subtype.ext (e.map_add x.val y.val)
     map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.val) } :
    derivedSeries ℝ L₁ 1 ≃ₗ[ℝ] derivedSeries ℝ L₂ 1).finrank_eq

private theorem finrank_derivedSeries_one_stdBianchi (t : UnimodularBianchiType) :
    Module.finrank ℝ (derivedSeries ℝ
      (Milnor3 (stdBianchiCoeffs t 0) (stdBianchiCoeffs t 1) (stdBianchiCoeffs t 2)) 1) =
      match t with
      | .abelian => 0 | .heisenberg => 1 | .euclideanPlane => 2
      | .poincarePlane => 2 | .sl2 => 3 | .su2 => 3 := by
  classical
  rw [finrank_derivedSeries_one, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_three]
  cases t <;> simp [stdBianchiCoeffs]

private theorem exists_pos_killingForm_stdBianchi (t : UnimodularBianchiType) :
    (∃ x : Milnor3 (stdBianchiCoeffs t 0) (stdBianchiCoeffs t 1) (stdBianchiCoeffs t 2),
      0 < killingForm ℝ _ x x) ↔ (t = .poincarePlane ∨ t = .sl2) := by
  cases t
  · change (∃ x : Milnor3 0 0 0, 0 < killingForm ℝ _ x x) ↔ _
    simp [killingForm_apply]
  · change (∃ x : Milnor3 1 0 0, 0 < killingForm ℝ _ x x) ↔ _
    simp [killingForm_apply]
  · change (∃ x : Milnor3 1 1 0, 0 < killingForm ℝ _ x x) ↔ _
    simp only [reduceCtorEq, or_self, iff_false, not_exists]
    intro x; rw [killingForm_apply]; nlinarith [sq_nonneg (x.toEuclidean 2)]
  · change (∃ x : Milnor3 1 0 (-1), 0 < killingForm ℝ _ x x) ↔ _
    exact iff_of_true ⟨orthonormalBasis 1 0 (-1) 1,
      by rw [killingForm_orthonormalBasis_one]; norm_num⟩ (Or.inl rfl)
  · change (∃ x : Milnor3 1 1 (-1), 0 < killingForm ℝ _ x x) ↔ _
    exact iff_of_true ⟨orthonormalBasis 1 1 (-1) 0,
      by rw [killingForm_orthonormalBasis_zero]; norm_num⟩ (Or.inr rfl)
  · change (∃ x : Milnor3 1 1 1, 0 < killingForm ℝ _ x x) ↔ _
    simp only [reduceCtorEq, or_self, iff_false, not_exists]
    intro x; rw [killingForm_apply]
    nlinarith [sq_nonneg (x.toEuclidean 0), sq_nonneg (x.toEuclidean 1),
      sq_nonneg (x.toEuclidean 2)]

/-- **Complete Bianchi classification on `Milnor3`.** Two canonical 3D unimodular Lie algebras
`Milnor3 (a 0) (a 1) (a 2)` and `Milnor3 (b 0) (b 1) (b 2)` are isomorphic if and only if they
have the same Bianchi type. -/
theorem nonempty_lieEquiv_iff (a b : Fin 3 → ℝ) :
    Nonempty (Milnor3 (a 0) (a 1) (a 2) ≃ₗ⁅ℝ⁆ Milnor3 (b 0) (b 1) (b 2)) ↔
      bianchiType a = bianchiType b := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨ea⟩ := nonempty_lieEquiv_stdBianchiCoeffs a
    obtain ⟨eb⟩ := nonempty_lieEquiv_stdBianchiCoeffs b
    let eStd := (ea.symm.trans e).trans eb
    have hdim := finrank_derivedSeries_one_eq_of_lieEquiv eStd
    rw [finrank_derivedSeries_one_stdBianchi, finrank_derivedSeries_one_stdBianchi] at hdim
    have hkill : (∃ x, 0 < killingForm ℝ _ x x) ↔ (∃ y, 0 < killingForm ℝ _ y y) :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨eStd x, by rwa [killingForm_of_equiv_apply]⟩,
       fun ⟨y, hy⟩ ↦ ⟨eStd.symm y, by rwa [killingForm_of_equiv_apply]⟩⟩
    rw [exists_pos_killingForm_stdBianchi, exists_pos_killingForm_stdBianchi] at hkill
    cases ha : bianchiType a <;> cases hb : bianchiType b <;> simp_all
  · obtain ⟨ea⟩ := nonempty_lieEquiv_stdBianchiCoeffs a
    obtain ⟨eb⟩ := nonempty_lieEquiv_stdBianchiCoeffs b
    rw [hab] at ea; exact ⟨ea.trans eb.symm⟩

end Classification

end Milnor3

namespace IsMilnorBasis

/-- **Complete Bianchi isomorphism classification in terms of Milnor bases.** Two real metric Lie
algebras admitting Milnor bases with structure constants `a` and `b` are isomorphic as real Lie
algebras if and only if `bianchiType a = bianchiType b`. -/
theorem nonempty_lieEquiv_iff {L₁ L₂ : Type*}
    [PaperLib.NormedLieRing L₁] [InnerProductLieAlgebra ℝ L₁]
    [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    {e₁ : OrthonormalBasis (Fin 3) ℝ L₁} {e₂ : OrthonormalBasis (Fin 3) ℝ L₂}
    {a b : Fin 3 → ℝ} (h₁ : IsMilnorBasis e₁ (a 0) (a 1) (a 2))
    (h₂ : IsMilnorBasis e₂ (b 0) (b 1) (b 2)) :
    Nonempty (L₁ ≃ₗ⁅ℝ⁆ L₂) ↔ bianchiType a = bianchiType b := by
  rw [← Milnor3.nonempty_lieEquiv_iff a b]
  exact ⟨fun ⟨e⟩ ↦ ⟨(h₁.toMilnor3LieEquiv.symm.trans e).trans h₂.toMilnor3LieEquiv⟩,
    fun ⟨e⟩ ↦ ⟨(h₁.toMilnor3LieEquiv.trans e).trans h₂.toMilnor3LieEquiv.symm⟩⟩

/-! ### Diagonal Lie Derivations and Automorphisms in a Milnor Basis -/

section DiagDerivAut

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {e : OrthonormalBasis (Fin 3) ℝ L} {a : Fin 3 → ℝ}

private theorem diagSum_add (e : OrthonormalBasis (Fin 3) ℝ L) (w : Fin 3 → ℝ) (x y : L) :
    (∑ i : Fin 3, (w i * ⟪e i, x + y⟫) • e i) =
      (∑ i : Fin 3, (w i * ⟪e i, x⟫) • e i) + ∑ i : Fin 3, (w i * ⟪e i, y⟫) • e i := by
  simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]

private theorem diagSum_smul (e : OrthonormalBasis (Fin 3) ℝ L) (w : Fin 3 → ℝ) (c : ℝ) (x : L) :
    (∑ i : Fin 3, (w i * ⟪e i, c • x⟫) • e i) = c • ∑ i : Fin 3, (w i * ⟪e i, x⟫) • e i := by
  simp only [real_inner_smul_right, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

private theorem diagSum_basis (e : OrthonormalBasis (Fin 3) ℝ L) (w : Fin 3 → ℝ) (i : Fin 3) :
    (∑ k : Fin 3, (w k * ⟪e k, e i⟫) • e k) = w i • e i := by
  rw [Finset.sum_eq_single i]
  · rw [e.inner_eq_one, mul_one]
  · intro k _ hki; rw [e.inner_eq_zero hki, mul_zero, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem inner_diagSum (e : OrthonormalBasis (Fin 3) ℝ L) (w : Fin 3 → ℝ) (x : L)
    (i : Fin 3) : ⟪e i, ∑ j : Fin 3, (w j * ⟪e j, x⟫) • e j⟫ = w i * ⟪e i, x⟫ := by
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, e.inner_eq_one, mul_one]
  · intro j _ hji; rw [real_inner_smul_right, e.inner_eq_zero (Ne.symm hji), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [InnerProductLieAlgebra ℝ L] in
private theorem fin3_sum_lie (f g : Fin 3 → L) :
    ⁅∑ i : Fin 3, f i, ∑ j : Fin 3, g j⁆ = ∑ i : Fin 3, ∑ j : Fin 3, ⁅f i, g j⁆ := by
  simp only [Fin.sum_univ_three, add_lie, lie_add]; abel

private theorem fin3_all_of_cyclic {P : Fin 3 → Fin 3 → Prop}
    (hdiag : ∀ i, P i i) (hsym : ∀ i j, P i j → P j i)
    (hcyc : ∀ i : Fin 3, P (i + 1) (i + 2)) (j k : Fin 3) : P j k := by
  fin_cases j <;> fin_cases k
  · exact hdiag 0
  · exact hcyc 2
  · exact hsym 2 0 (hcyc 1)
  · exact hsym 0 1 (hcyc 2)
  · exact hdiag 1
  · exact hcyc 0
  · exact hcyc 1
  · exact hsym 1 2 (hcyc 0)
  · exact hdiag 2

/-- Diagonal constraint for any Lie derivation in a Milnor basis:
for each $i \in \mathrm{Fin}\,3$,
$a_i (\langle D e_{i+1}, e_{i+1} \rangle + \langle D e_{i+2}, e_{i+2} \rangle -
\langle D e_i, e_i \rangle) = 0$. -/
theorem lieDerivation_diag_relation (h : IsMilnorBasis e (a 0) (a 1) (a 2))
    (D : LieDerivation ℝ L L) (i : Fin 3) :
    a i * (⟪D (e (i + 1)), e (i + 1)⟫ + ⟪D (e (i + 2)), e (i + 2)⟫ - ⟪D (e i), e i⟫) = 0 := by
  have hleib := D.apply_lie_eq_add (e (i + 1)) (e (i + 2))
  rw [h.lie_cyclic i, map_smul] at hleib
  have hinner := congrArg (fun w ↦ ⟪w, e i⟫) hleib
  rw [real_inner_smul_left, inner_add_left] at hinner
  have hexp (u : L) : ⟪e 0, u⟫ • e 0 + ⟪e 1, u⟫ • e 1 + ⟪e 2, u⟫ • e 2 = u := by
    simpa only [Fin.sum_univ_three] using e.sum_repr' u
  have h1 : ⟪⁅D (e (i + 1)), e (i + 2)⁆, e i⟫ = a i * ⟪D (e (i + 1)), e (i + 1)⟫ := by
    conv_lhs => rw [← hexp (D (e (i + 1)))]
    fin_cases i <;> dsimp <;>
      simp only [add_lie, smul_lie, lie_self, smul_zero, add_zero, zero_add,
        h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two, h.lie_two_zero,
        h.lie_two_one, inner_add_left, real_inner_smul_left, e.inner_eq_ite] <;>
      norm_num <;> rw [real_inner_comm] <;> ring
  have h2 : ⟪⁅e (i + 1), D (e (i + 2))⁆, e i⟫ = a i * ⟪D (e (i + 2)), e (i + 2)⟫ := by
    conv_lhs => rw [← hexp (D (e (i + 2)))]
    fin_cases i <;> dsimp <;>
      simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, zero_add,
        h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two, h.lie_two_zero,
        h.lie_two_one, inner_add_left, real_inner_smul_left, e.inner_eq_ite] <;>
      norm_num <;> rw [real_inner_comm] <;> ring
  rw [h1, h2] at hinner; linarith

/-- The diagonal Lie derivation in a Milnor basis sending $e_i \mapsto d_i e_i$, given the
compatibility condition $a_i (d_{i+1} + d_{i+2} - d_i) = 0$ for all $i \in \mathrm{Fin}\,3$. -/
def diagLieDerivation (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) : LieDerivation ℝ L L where
  toFun x := ∑ i : Fin 3, (d i * ⟪e i, x⟫) • e i
  map_add' x y := by exact diagSum_add e d x y
  map_smul' c x := by exact diagSum_smul e d c x
  leibniz' x y := by
    let f : L →ₗ[ℝ] L :=
      ⟨⟨fun u ↦ ∑ i : Fin 3, (d i * ⟪e i, u⟫) • e i, diagSum_add e d⟩, diagSum_smul e d⟩
    change f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆
    have hf (j : Fin 3) : f (e j) = d j • e j := diagSum_basis e d j
    have hpair (j k : Fin 3) : f ⁅e j, e k⁆ = ⁅e j, f (e k)⁆ - ⁅e k, f (e j)⁆ :=
      fin3_all_of_cyclic (P := fun j k ↦ f ⁅e j, e k⁆ = ⁅e j, f (e k)⁆ - ⁅e k, f (e j)⁆)
        (fun i ↦ by simp)
        (fun i l hil ↦ by rw [← lie_skew (e l) (e i), map_neg, hil]; abel)
        (fun i ↦ by
          rw [h.lie_cyclic i, map_smul, hf, hf, hf, lie_smul, lie_smul,
            ← lie_skew (e (i + 2)) (e (i + 1)), h.lie_cyclic i, smul_neg, sub_neg_eq_add,
            smul_smul, smul_smul, smul_smul, ← add_smul]
          congr 1; linarith [hd i]) j k
    rw [← e.sum_repr' x, ← e.sum_repr' y]
    simp only [fin3_sum_lie, map_sum, map_smul, smul_lie, lie_smul]
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpair j k, smul_sub, smul_sub]
    conv_rhs => rhs; rw [smul_comm]

/-- Explicit expansion of `IsMilnorBasis.diagLieDerivation`. -/
theorem diagLieDerivation_apply (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (x : L) :
    h.diagLieDerivation d hd x = ∑ i : Fin 3, (d i * ⟪e i, x⟫) • e i := rfl

@[simp]
theorem diagLieDerivation_apply_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (i : Fin 3) :
    h.diagLieDerivation d hd (e i) = d i • e i := diagSum_basis e d i

/-- The diagonal Lie algebra automorphism in a Milnor basis sending $e_i \mapsto s_i e_i$,
given nonzero scalars $s_i \ne 0$ satisfying $a_i (s_{i+1} s_{i+2} - s_i) = 0$ for all
$i \in \mathrm{Fin}\,3$. -/
def diagLieEquiv (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (s : Fin 3 → ℝ)
    (hs : ∀ i : Fin 3, s i ≠ 0)
    (hrel : ∀ i : Fin 3, a i * (s (i + 1) * s (i + 2) - s i) = 0) : L ≃ₗ⁅ℝ⁆ L where
  toFun x := ∑ i : Fin 3, (s i * ⟪e i, x⟫) • e i
  invFun x := ∑ i : Fin 3, ((s i)⁻¹ * ⟪e i, x⟫) • e i
  left_inv x := by
    calc ∑ i : Fin 3, ((s i)⁻¹ * ⟪e i, ∑ j : Fin 3, (s j * ⟪e j, x⟫) • e j⟫) • e i
        = ∑ i : Fin 3, ⟪e i, x⟫ • e i := Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_diagSum, ← mul_assoc, inv_mul_cancel₀ (hs i), one_mul]
      _ = x := e.sum_repr' x
  right_inv x := by
    calc ∑ i : Fin 3, (s i * ⟪e i, ∑ j : Fin 3, ((s j)⁻¹ * ⟪e j, x⟫) • e j⟫) • e i
        = ∑ i : Fin 3, ⟪e i, x⟫ • e i := Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_diagSum, ← mul_assoc, mul_inv_cancel₀ (hs i), one_mul]
      _ = x := e.sum_repr' x
  map_add' x y := by exact diagSum_add e s x y
  map_smul' c x := by exact diagSum_smul e s c x
  map_lie' {x y} := by
    let f : L →ₗ[ℝ] L :=
      ⟨⟨fun u ↦ ∑ i : Fin 3, (s i * ⟪e i, u⟫) • e i, diagSum_add e s⟩, diagSum_smul e s⟩
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    have hf (j : Fin 3) : f (e j) = s j • e j := diagSum_basis e s j
    have hpair (j k : Fin 3) : f ⁅e j, e k⁆ = ⁅f (e j), f (e k)⁆ :=
      fin3_all_of_cyclic (P := fun j k ↦ f ⁅e j, e k⁆ = ⁅f (e j), f (e k)⁆)
        (fun i ↦ by simp)
        (fun i l hil ↦ by rw [← lie_skew (e l) (e i), map_neg, hil, lie_skew])
        (fun i ↦ by
          rw [h.lie_cyclic i, map_smul, hf, hf, hf, smul_lie, lie_smul, h.lie_cyclic i,
            smul_smul, smul_smul, smul_smul]
          congr 1; linarith [hrel i]) j k
    rw [← e.sum_repr' x, ← e.sum_repr' y]
    simp only [fin3_sum_lie, map_sum, map_smul, smul_lie, lie_smul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hpair j k]

/-- Explicit expansion of `IsMilnorBasis.diagLieEquiv`. -/
theorem diagLieEquiv_apply (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (s : Fin 3 → ℝ)
    (hs : ∀ i : Fin 3, s i ≠ 0)
    (hrel : ∀ i : Fin 3, a i * (s (i + 1) * s (i + 2) - s i) = 0) (x : L) :
    h.diagLieEquiv s hs hrel x = ∑ i : Fin 3, (s i * ⟪e i, x⟫) • e i := rfl

/-- Explicit expansion of the inverse of `IsMilnorBasis.diagLieEquiv`. -/
theorem diagLieEquiv_symm_apply (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (s : Fin 3 → ℝ)
    (hs : ∀ i : Fin 3, s i ≠ 0)
    (hrel : ∀ i : Fin 3, a i * (s (i + 1) * s (i + 2) - s i) = 0) (x : L) :
    (h.diagLieEquiv s hs hrel).symm x = ∑ i : Fin 3, ((s i)⁻¹ * ⟪e i, x⟫) • e i := rfl

@[simp]
theorem diagLieEquiv_apply_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (s : Fin 3 → ℝ)
    (hs : ∀ i : Fin 3, s i ≠ 0)
    (hrel : ∀ i : Fin 3, a i * (s (i + 1) * s (i + 2) - s i) = 0) (i : Fin 3) :
    h.diagLieEquiv s hs hrel (e i) = s i • e i := diagSum_basis e s i

@[simp]
theorem diagLieEquiv_symm_apply_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (s : Fin 3 → ℝ)
    (hs : ∀ i : Fin 3, s i ≠ 0)
    (hrel : ∀ i : Fin 3, a i * (s (i + 1) * s (i + 2) - s i) = 0) (i : Fin 3) :
    (h.diagLieEquiv s hs hrel).symm (e i) = (s i)⁻¹ • e i :=
  diagSum_basis e (fun j ↦ (s j)⁻¹) i

/-- The one-parameter family of diagonal Lie algebra automorphisms $\exp(t D)$ associated to a
diagonal derivation `d : Fin 3 → ℝ` in a Milnor basis, sending $e_i \mapsto e^{t d_i} e_i$. -/
def expDiagLieEquiv (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (t : ℝ) : L ≃ₗ⁅ℝ⁆ L :=
  h.diagLieEquiv (fun i ↦ Real.exp (t * d i)) (fun _ ↦ Real.exp_ne_zero _) fun i ↦ by
    by_cases hai : a i = 0
    · rw [hai, zero_mul]
    · have hsum : d (i + 1) + d (i + 2) = d i := by
        rcases mul_eq_zero.mp (hd i) with h0 | h0
        · exact absurd h0 hai
        · linarith
      rw [← Real.exp_add, ← mul_add, hsum, sub_self, mul_zero]

/-- Explicit expansion of `IsMilnorBasis.expDiagLieEquiv`. -/
theorem expDiagLieEquiv_apply (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (t : ℝ) (x : L) :
    h.expDiagLieEquiv d hd t x = ∑ i : Fin 3, (Real.exp (t * d i) * ⟪e i, x⟫) • e i := rfl

@[simp]
theorem expDiagLieEquiv_apply_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (t : ℝ) (i : Fin 3) :
    h.expDiagLieEquiv d hd t (e i) = Real.exp (t * d i) • e i :=
  h.diagLieEquiv_apply_basis _ _ _ i

@[simp]
theorem expDiagLieEquiv_symm_apply_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (t : ℝ) (i : Fin 3) :
    (h.expDiagLieEquiv d hd t).symm (e i) = Real.exp (-(t * d i)) • e i := by
  rw [expDiagLieEquiv, diagLieEquiv_symm_apply_basis, Real.exp_neg]

/-- At $t = 0$, the exponential diagonal automorphism is the identity. -/
@[simp]
theorem expDiagLieEquiv_zero (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) :
    h.expDiagLieEquiv d hd 0 = LieEquiv.refl := by
  ext x; rw [expDiagLieEquiv_apply]
  simpa only [zero_mul, Real.exp_zero, one_mul, LieEquiv.refl_apply] using e.sum_repr' x

/-- One-parameter group law for `IsMilnorBasis.expDiagLieEquiv`. -/
theorem expDiagLieEquiv_add (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (t s : ℝ) (x : L) :
    h.expDiagLieEquiv d hd (t + s) x =
      h.expDiagLieEquiv d hd t (h.expDiagLieEquiv d hd s x) := by
  rw [← e.sum_repr' x]
  simp only [map_sum, map_smul, expDiagLieEquiv_apply_basis, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_mul, Real.exp_add]; ring_nf

end DiagDerivAut

end IsMilnorBasis

end LieAlgebra
