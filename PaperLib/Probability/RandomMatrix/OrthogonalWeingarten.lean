module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import PaperLib.RepresentationTheory.InvariantTheory.OrthogonalTrace.FirstFundamental
import Mathlib.MeasureTheory.Group.Integral

/-!
# Orthogonal Haar Integration and the Weingarten Calculus

Polynomial matrix-entry integration against `MeasureTheory.orthogonalHaarProbMeasure d` on
`Matrix.orthogonalGroup (Fin d) ℝ` via the Collins–Matsumoto orthogonal Weingarten calculus:
combinatorial pairing Kronecker invariants (`Matrix.pairingDelta`), alternating loop counts
(`Matrix.pairingLoopCount`), pairing Gram matrices (`Matrix.pairingGram`), nonsingular and
Moore–Penrose Weingarten matrices (`Matrix.orthWeingarten`, `Matrix.orthWeingartenPinv`),
stable-range positive definiteness (`k ≤ d`), odd vanishing, unconditional Moore–Penrose and
stable-range nonsingular Haar integration formulas, explicit `k = 1` and `k = 2` evaluations, and
the `d = 1, k = 2` singular sharpness witness.

## Main declarations

- `Matrix.pairingDelta`, `Matrix.pairingLoopCount`, `Matrix.pairingGram`,
  `Matrix.orthWeingarten`, `Matrix.orthWeingartenPinv`, `Matrix.two_mul_pairingLoopCount`,
  `Matrix.sum_pairingDelta_mul`, `Matrix.pairingGram_eq_delta_transpose_mul`
- `Matrix.posDef_pairingGram_of_le`, `Matrix.det_pairingGram_pos_of_le`,
  `Matrix.isUnit_det_pairingGram_of_le`, `Matrix.orthWeingarten_eq_orthWeingartenPinv_of_le`
- `Matrix.integral_prod_odd_orthogonalHaarProbMeasure`,
  `Matrix.integral_prod_orthogonalHaarProbMeasure_pinv`,
  `Matrix.integral_prod_orthogonalHaarProbMeasure`, `Matrix.orthWeingartenPinv_one`,
  `Matrix.orthWeingarten_one`, `Matrix.integral_two_orthogonalHaarProbMeasure`,
  `Matrix.orthWeingarten_two`, `Matrix.integral_four_orthogonalHaarProbMeasure`,
  `Matrix.integral_pow_four_orthogonalHaarProbMeasure`, `Matrix.pairingGram_one_two_det_zero`,
  `Matrix.orthWeingarten_one_two`, `Matrix.orthWeingartenPinv_one_two`,
  `Matrix.integral_pow_four_orthogonalHaarProbMeasure_one`

## References

* Rahul Trivedi, *Gradient descent globally solves average-case non-resonant physical design
  problems*, arXiv:2111.02978 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Pairing Kronecker Invariants, Loop Count, Gram Matrix, and Weingarten Matrices -/

section DefsAndGram

/-- Pairing Kronecker invariant `δ_p(i)` of `p : TauCeti.PerfectMatching (Fin (2 * k))` at
`i : Fin (2 * k) → Fin d`, equal to `1` when `∀ r, i (p.val r) = i r` and `0` otherwise. -/
def pairingDelta {d k : ℕ} (p : TauCeti.PerfectMatching (Fin (2 * k)))
    (i : Fin (2 * k) → Fin d) : ℝ :=
  if ∀ r : Fin (2 * k), i (p.val r) = i r then 1 else 0

/-- Definitional unfolding of `Matrix.pairingDelta`. -/
theorem pairingDelta_def {d k : ℕ} (p : TauCeti.PerfectMatching (Fin (2 * k)))
    (i : Fin (2 * k) → Fin d) :
    pairingDelta p i = if ∀ r : Fin (2 * k), i (p.val r) = i r then 1 else 0 := rfl

@[simp, grind =] theorem pairingDelta_eq_one_iff {d k : ℕ}
    {p : TauCeti.PerfectMatching (Fin (2 * k))} {i : Fin (2 * k) → Fin d} :
    pairingDelta p i = 1 ↔ ∀ r : Fin (2 * k), i (p.val r) = i r := by
  rw [pairingDelta_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem pairingDelta_eq_zero_iff {d k : ℕ}
    {p : TauCeti.PerfectMatching (Fin (2 * k))} {i : Fin (2 * k) → Fin d} :
    pairingDelta p i = 0 ↔ ¬ ∀ r : Fin (2 * k), i (p.val r) = i r := by
  rw [pairingDelta_def]; split_ifs with h <;> simp [h]

/-- If `i` is constant on every arc of `p`, then `pairingDelta p i = 1`. -/
theorem pairingDelta_of_forall {d k : ℕ} {p : TauCeti.PerfectMatching (Fin (2 * k))}
    {i : Fin (2 * k) → Fin d} (h : ∀ r : Fin (2 * k), i (p.val r) = i r) :
    pairingDelta p i = 1 := pairingDelta_eq_one_iff.mpr h

/-- If `i` fails to be constant on some arc of `p`, then `pairingDelta p i = 0`. -/
theorem pairingDelta_of_not_forall {d k : ℕ} {p : TauCeti.PerfectMatching (Fin (2 * k))}
    {i : Fin (2 * k) → Fin d} (h : ¬ ∀ r : Fin (2 * k), i (p.val r) = i r) :
    pairingDelta p i = 0 := pairingDelta_eq_zero_iff.mpr h

@[simp, grind =] theorem pairingDelta_mul_self {d k : ℕ}
    (p : TauCeti.PerfectMatching (Fin (2 * k))) (i : Fin (2 * k) → Fin d) :
    pairingDelta p i * pairingDelta p i = pairingDelta p i := by
  rw [pairingDelta_def]; split_ifs <;> ring

/-- `pairingDelta p i` is nonnegative. -/
theorem pairingDelta_nonneg {d k : ℕ} (p : TauCeti.PerfectMatching (Fin (2 * k)))
    (i : Fin (2 * k) → Fin d) : 0 ≤ pairingDelta p i := by
  rw [pairingDelta_def]; split_ifs <;> norm_num

/-- Number of alternating loops formed by the union of two perfect matchings `p₁, p₂` of
`Fin (2 * k)`, defined as the quotient cardinality of `b = p₂.val a ∨ b = p₁.val a`. -/
def pairingLoopCount {k : ℕ} (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) : ℕ :=
  Nat.card
    (Quotient (Relation.EqvGen.setoid fun a b : Fin (2 * k) ↦ b = p₂.val a ∨ b = p₁.val a))

/-- Definitional unfolding of `Matrix.pairingLoopCount`. -/
theorem pairingLoopCount_def {k : ℕ} (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) :
    pairingLoopCount p₁ p₂ =
      Nat.card (Quotient
        (Relation.EqvGen.setoid fun a b : Fin (2 * k) ↦ b = p₂.val a ∨ b = p₁.val a)) := rfl

/-- **Cycle-reversal loop identity**: twice `pairingLoopCount p₁ p₂` equals `TauCeti.orbitCount`
of `p₁.val * p₂.val`. -/
theorem two_mul_pairingLoopCount {k : ℕ} (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) :
    2 * pairingLoopCount p₁ p₂ = TauCeti.orbitCount (p₁.val * p₂.val) :=
  p₁.prop.two_mul_card_quotient_eqvGen p₂.prop

/-- Symmetry of `Matrix.pairingLoopCount`. -/
theorem pairingLoopCount_comm {k : ℕ} (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) :
    pairingLoopCount p₁ p₂ = pairingLoopCount p₂ p₁ := by
  have hrel : (fun a b : Fin (2 * k) ↦ b = p₂.val a ∨ b = p₁.val a) =
      fun a b : Fin (2 * k) ↦ b = p₁.val a ∨ b = p₂.val a :=
    funext fun _ ↦ funext fun _ ↦ propext or_comm
  rw [pairingLoopCount_def, pairingLoopCount_def, hrel]

@[simp, grind =] theorem pairingLoopCount_self {k : ℕ}
    (p : TauCeti.PerfectMatching (Fin (2 * k))) : pairingLoopCount p p = k := by
  have hmul : p.val * p.val = 1 := Equiv.ext p.apply_apply
  have h2 := two_mul_pairingLoopCount p p
  rw [hmul, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin] at h2; omega

/-- Combinatorial pairing Gram matrix `G_{d, k}(p₁, p₂) = d ^ pairingLoopCount p₁ p₂`. -/
def pairingGram (d k : ℕ) :
    Matrix (TauCeti.PerfectMatching (Fin (2 * k))) (TauCeti.PerfectMatching (Fin (2 * k))) ℝ :=
  Matrix.of fun p₁ p₂ ↦ (d : ℝ) ^ pairingLoopCount p₁ p₂

/-- Definitional unfolding of `Matrix.pairingGram`. -/
theorem pairingGram_def (d k : ℕ) :
    pairingGram d k =
      Matrix.of fun p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k)) ↦
        (d : ℝ) ^ pairingLoopCount p₁ p₂ := rfl

@[simp, grind =] theorem pairingGram_apply (d k : ℕ)
    (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) :
    pairingGram d k p₁ p₂ = (d : ℝ) ^ pairingLoopCount p₁ p₂ := rfl

@[simp, grind =] theorem pairingGram_transpose (d k : ℕ) : (pairingGram d k)ᵀ = pairingGram d k :=
  Matrix.ext fun _ _ ↦ by simp only [transpose_apply, pairingGram_apply, pairingLoopCount_comm]

/-- `Matrix.pairingGram d k` is Hermitian over `ℝ`. -/
theorem isHermitian_pairingGram (d k : ℕ) : (pairingGram d k).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, pairingGram_transpose]

/-- Nonsingular orthogonal Weingarten matrix `(pairingGram d k)⁻¹`. -/
def orthWeingarten (d k : ℕ) :
    Matrix (TauCeti.PerfectMatching (Fin (2 * k))) (TauCeti.PerfectMatching (Fin (2 * k))) ℝ :=
  (pairingGram d k)⁻¹

/-- Definitional unfolding of `Matrix.orthWeingarten`. -/
theorem orthWeingarten_def (d k : ℕ) : orthWeingarten d k = (pairingGram d k)⁻¹ := rfl

@[simp, grind =] theorem orthWeingarten_transpose (d k : ℕ) :
    (orthWeingarten d k)ᵀ = orthWeingarten d k := by
  rw [orthWeingarten_def, transpose_nonsing_inv, pairingGram_transpose]

/-- Moore–Penrose orthogonal Weingarten matrix `(pairingGram d k).pinv`. -/
def orthWeingartenPinv (d k : ℕ) :
    Matrix (TauCeti.PerfectMatching (Fin (2 * k))) (TauCeti.PerfectMatching (Fin (2 * k))) ℝ :=
  (pairingGram d k).pinv

/-- Definitional unfolding of `Matrix.orthWeingartenPinv`. -/
theorem orthWeingartenPinv_def (d k : ℕ) : orthWeingartenPinv d k = (pairingGram d k).pinv := rfl

@[simp, grind =] theorem orthWeingartenPinv_transpose (d k : ℕ) :
    (orthWeingartenPinv d k)ᵀ = orthWeingartenPinv d k := by
  rw [orthWeingartenPinv_def, ← conjTranspose_eq_transpose_of_trivial, ← pinv_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, pairingGram_transpose]

private lemma forall_arc_eq_iff_eqvGen {d k : ℕ}
    (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) (i : Fin (2 * k) → Fin d) :
    ((∀ r : Fin (2 * k), i (p₁.val r) = i r) ∧ (∀ r : Fin (2 * k), i (p₂.val r) = i r)) ↔
      ∀ a b : Fin (2 * k),
        Relation.EqvGen (fun x y : Fin (2 * k) ↦ y = p₂.val x ∨ y = p₁.val x) a b → i a = i b := by
  refine ⟨fun ⟨h₁, h₂⟩ a b hab ↦ ?_, fun h ↦
    ⟨fun r ↦ (h r (p₁.val r) (.rel _ _ (.inr rfl))).symm,
     fun r ↦ (h r (p₂.val r) (.rel _ _ (.inl rfl))).symm⟩⟩
  induction hab with
  | rel x y hxy => rcases hxy with rfl | rfl; exacts [(h₂ x).symm, (h₁ x).symm]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Pairing contraction identity**: summing `pairingDelta p₁ i * pairingDelta p₂ i` over all
`i : Fin (2 * k) → Fin d` yields `(d : ℝ) ^ pairingLoopCount p₁ p₂`. -/
theorem sum_pairingDelta_mul {d k : ℕ} (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * k))) :
    ∑ i : Fin (2 * k) → Fin d, pairingDelta p₁ i * pairingDelta p₂ i =
      (d : ℝ) ^ pairingLoopCount p₁ p₂ := by
  classical
  let S := Relation.EqvGen.setoid fun a b : Fin (2 * k) ↦ b = p₂.val a ∨ b = p₁.val a
  let Q := Quotient S
  let P : (Fin (2 * k) → Fin d) → Prop := fun i ↦
    (∀ r : Fin (2 * k), i (p₁.val r) = i r) ∧ (∀ r : Fin (2 * k), i (p₂.val r) = i r)
  have hterm : ∀ i : Fin (2 * k) → Fin d,
      pairingDelta p₁ i * pairingDelta p₂ i = if P i then 1 else 0 := fun i ↦ by
    simp only [pairingDelta_def, P]
    by_cases h₁ : ∀ r, i (p₁.val r) = i r <;> by_cases h₂ : ∀ r, i (p₂.val r) = i r <;>
      simp [h₁, h₂]
  let e : (Q → Fin d) ≃ {i : Fin (2 * k) → Fin d // P i} :=
    { toFun := fun f ↦ ⟨fun r ↦ f (Quotient.mk S r),
        (forall_arc_eq_iff_eqvGen p₁ p₂ _).mpr fun a b hab ↦ congrArg f (Quotient.sound hab)⟩
      invFun := fun i ↦ Quotient.lift i.val ((forall_arc_eq_iff_eqvGen p₁ p₂ i.val).mp i.property)
      left_inv := fun f ↦ funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  simp_rw [hterm]
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin, ← Nat.card_eq_fintype_card (α := Q), Nat.cast_pow]; rfl

/-- **Pairing Gram factorization**: `pairingGram d k = Δᵀ * Δ` for the pairing incidence matrix
`Δ(i, p) = pairingDelta p i`. -/
theorem pairingGram_eq_delta_transpose_mul (d k : ℕ) :
    pairingGram d k =
      (Matrix.of fun (i : Fin (2 * k) → Fin d) (p : TauCeti.PerfectMatching (Fin (2 * k))) ↦
          pairingDelta p i)ᵀ *
        Matrix.of fun (i : Fin (2 * k) → Fin d) (p : TauCeti.PerfectMatching (Fin (2 * k))) ↦
          pairingDelta p i := by
  ext p₁ p₂; simp only [pairingGram_apply, Matrix.mul_apply, transpose_apply, of_apply]
  exact (sum_pairingDelta_mul p₁ p₂).symm

end DefsAndGram

/-! ### 2. Positive Definiteness and Nonsingularity in the Stable Range (`k ≤ d`) -/

section StableRangePosDef

private lemma min_arc_lt_apply {k : ℕ} (p : TauCeti.PerfectMatching (Fin (2 * k)))
    (r : Fin (2 * k)) : min r (p.val r) < p.val (min r (p.val r)) := by
  rcases lt_or_gt_of_ne (p.apply_ne r) with hlt | hgt
  · rw [min_eq_right hlt.le, p.apply_apply]; exact hlt
  · rw [min_eq_left hgt.le]; exact hgt

private lemma card_upperArcs {k : ℕ} (p : TauCeti.PerfectMatching (Fin (2 * k))) :
    Fintype.card {x : Fin (2 * k) // x < p.val x} = k := by
  let e : {x : Fin (2 * k) // x < p.val x} ≃ {x : Fin (2 * k) // ¬ x < p.val x} :=
    { toFun := fun x ↦ ⟨p.val x.val, by rw [p.apply_apply]; exact not_lt.mpr x.property.le⟩
      invFun := fun y ↦ ⟨p.val y.val, by
        rw [p.apply_apply]; exact lt_of_le_of_ne (not_lt.mp y.property) (p.apply_ne y.val)⟩
      left_inv := fun x ↦ Subtype.ext (p.apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (p.apply_apply y.val) }
  have hcompl := Fintype.card_subtype_compl (fun x : Fin (2 * k) ↦ x < p.val x)
  have heq := Fintype.card_congr e; rw [Fintype.card_fin] at hcompl; omega

private lemma exists_separating_multiIndex {d k : ℕ} (hkd : k ≤ d)
    (p : TauCeti.PerfectMatching (Fin (2 * k))) :
    ∃ i : Fin (2 * k) → Fin d, ∀ q : TauCeti.PerfectMatching (Fin (2 * k)),
      pairingDelta q i = if q = p then 1 else 0 := by
  let U := {x : Fin (2 * k) // x < p.val x}
  let e : U ≃ Fin k := Fintype.equivFinOfCardEq (card_upperArcs p)
  let canon : Fin (2 * k) → U := fun r ↦ ⟨min r (p.val r), min_arc_lt_apply p r⟩
  refine ⟨fun r ↦ Fin.castLE hkd (e (canon r)), fun q ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; rw [ite_eq_left rfl]; refine pairingDelta_of_forall fun r ↦ ?_
    rw [show canon (q.val r) = canon r from
      Subtype.ext (by dsimp only [canon]; rw [q.apply_apply, min_comm])]
  · rw [ite_eq_right hqp]
    refine pairingDelta_of_not_forall fun hall ↦ hqp (Subtype.ext (Equiv.ext fun r ↦ ?_))
    have hmin : min (q.val r) (p.val (q.val r)) = min r (p.val r) :=
      congrArg Subtype.val (e.injective ((Fin.castLE_injective hkd) (hall r)))
    rcases min_choice (q.val r) (p.val (q.val r)) with h1 | h1 <;>
      rcases min_choice r (p.val r) with h2 | h2
    · exact absurd (h1.symm.trans (hmin.trans h2)) (q.apply_ne r)
    · exact h1.symm.trans (hmin.trans h2)
    · exact ((congrArg p.val (h1.symm.trans (hmin.trans h2))).symm.trans
        (p.apply_apply (q.val r))).symm
    · exact absurd (p.val.injective (h1.symm.trans (hmin.trans h2))) (q.apply_ne r)

/-- **Positive definiteness of `Matrix.pairingGram` for `k ≤ d`**: whenever `k ≤ d` (including
`k = 0, d = 0`), `pairingGram d k` is symmetric positive definite. -/
theorem posDef_pairingGram_of_le {d k : ℕ} (hkd : k ≤ d) : (pairingGram d k).PosDef := by
  let Δ : Matrix (Fin (2 * k) → Fin d) (TauCeti.PerfectMatching (Fin (2 * k))) ℝ :=
    Matrix.of fun i p ↦ pairingDelta p i
  have hinj : Function.Injective Δ.mulVec := fun c₁ c₂ hc ↦ by
    funext p; obtain ⟨i, hi⟩ := exists_separating_multiIndex hkd p
    have hrow := congrFun hc i; simp only [mulVec, dotProduct, of_apply, Δ, hi] at hrow
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      using hrow
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨isHermitian_pairingGram d k, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (show Δ *ᵥ x ≠ 0 from
    fun h0 ↦ hx (hinj (by rw [h0, mulVec_zero])))
  have hquad : star x ⬝ᵥ (pairingGram d k *ᵥ x) = ∑ i : Fin (2 * k) → Fin d, (Δ *ᵥ x) i ^ 2 := by
    rw [star_trivial, pairingGram_eq_delta_transpose_mul d k, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]; simp only [dotProduct, sq, Δ]
  rw [hquad]
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ((Δ *ᵥ x) i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- For `k ≤ d`, `pairingGram d k` has strictly positive determinant. -/
theorem det_pairingGram_pos_of_le {d k : ℕ} (hkd : k ≤ d) : 0 < (pairingGram d k).det :=
  (posDef_pairingGram_of_le hkd).det_pos

/-- For `k ≤ d`, `(pairingGram d k).det` is a unit in `ℝ`. -/
theorem isUnit_det_pairingGram_of_le {d k : ℕ} (hkd : k ≤ d) : IsUnit (pairingGram d k).det :=
  isUnit_iff_ne_zero.mpr (det_pairingGram_pos_of_le hkd).ne'

/-- For `k ≤ d`, `pairingGram d k` is invertible (`IsUnit`). -/
theorem isUnit_pairingGram_of_le {d k : ℕ} (hkd : k ≤ d) : IsUnit (pairingGram d k) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_pairingGram_of_le hkd)

/-- In the stable range `k ≤ d`, `orthWeingarten d k = orthWeingartenPinv d k`. -/
theorem orthWeingarten_eq_orthWeingartenPinv_of_le {d k : ℕ} (hkd : k ≤ d) :
    orthWeingarten d k = orthWeingartenPinv d k := by
  rw [orthWeingarten_def, orthWeingartenPinv_def,
    (IsUnit.pinv_eq_inv (isUnit_pairingGram_of_le hkd)).symm]

end StableRangePosDef

/-! ### 3. Collins–Matsumoto Orthogonal Haar Weingarten Integration -/

section HaarWeingarten

private lemma continuous_prod_entry_orthogonalGroup {d m : ℕ} (i j : Fin m → Fin d) :
    Continuous fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r : Fin m, (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) := by
  suffices ∀ s : Finset (Fin m), Continuous fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r ∈ s, (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) from this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert r s hr ih =>
    simp_rw [Finset.prod_insert hr]
    exact (((continuous_apply (j r)).comp ((continuous_apply (i r)).comp
      (continuous_subtypeVal : Continuous
        (Subtype.val : Matrix.orthogonalGroup (Fin d) ℝ → Fin d → Fin d → ℝ)))).mul ih)

private lemma integrable_prod_entry_orthogonalHaarProbMeasure {d m : ℕ} (i j : Fin m → Fin d) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r : Fin m, (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r))
      (MeasureTheory.orthogonalHaarProbMeasure d) :=
  (continuous_prod_entry_orthogonalGroup i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Odd-degree orthogonal Haar vanishing**: for any `d, k : ℕ` and
`i, j : Fin (2 * k + 1) → Fin d`, the Haar expectation of a product of `2 * k + 1` matrix entries
of `R ∈ O(d)` is `0`. -/
theorem integral_prod_odd_orthogonalHaarProbMeasure {d k : ℕ}
    (i j : Fin (2 * k + 1) → Fin d) :
    ∫ R, (∏ r : Fin (2 * k + 1), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r))
        ∂MeasureTheory.orthogonalHaarProbMeasure d = 0 := by
  let μ := MeasureTheory.orthogonalHaarProbMeasure d
  let g : Matrix.orthogonalGroup (Fin d) ℝ := ⟨-1, by rw [mem_orthogonalGroup_iff]; simp⟩
  let f : Matrix.orthogonalGroup (Fin d) ℝ → ℝ :=
    fun R ↦ ∏ r : Fin (2 * k + 1), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r)
  have hmul : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ, f (g * R) = -f R := fun R ↦ by
    have hentry : ∀ r : Fin (2 * k + 1),
        ((g * R : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) =
          (-1 : ℝ) * (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) := fun r ↦ by
      change ((-1 : Matrix (Fin d) (Fin d) ℝ) * (R : Matrix (Fin d) (Fin d) ℝ)) (i r) (j r) = _
      simp
    simp only [f, hentry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
  have hinv : ∫ R, f (g * R) ∂μ = ∫ R, f R ∂μ := integral_mul_left_eq_self f g
  simp_rw [hmul, integral_neg] at hinv; linarith

private def stdAdjPerfectMatching (k : ℕ) : TauCeti.PerfectMatching (Fin (2 * k)) :=
  let adj : Fin (2 * k) → Fin (2 * k) := fun x ↦ ⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩
  have hadj : ∀ x, adj (adj x) = x := fun x ↦ Fin.ext (by dsimp only [adj]; omega)
  ⟨{ toFun := adj, invFun := adj, left_inv := hadj, right_inv := hadj },
    TauCeti.isPerfectMatching_iff.mpr ⟨hadj, fun x hx ↦ by
      have hv : (adj x).val = x.val := congrArg Fin.val hx; dsimp only [adj] at hv; omega⟩⟩

private lemma stdAdjPerfectMatching_val {k : ℕ} (x : Fin (2 * k)) :
    ((stdAdjPerfectMatching k).val x).val = 2 * (x.val / 2) + (1 - x.val % 2) := rfl

private lemma pairingMultilinear_single_eq_pairingDelta {d k : ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k) → Fin d) :
    pairingMultilinear d k σ (fun r ↦ Pi.single (i r) (1 : ℝ)) =
      pairingDelta (TauCeti.PerfectMatching.congr σ (stdAdjPerfectMatching k)) i := by
  let p := TauCeti.PerfectMatching.congr σ (stdAdjPerfectMatching k)
  have hdot : ∀ a b : Fin d,
      dotProduct (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) = if a = b then 1 else 0 :=
    fun a b ↦ by simp [dotProduct, Pi.single_apply, eq_comm]
  have hp_even : ∀ r : Fin k,
      p.val (σ ⟨2 * r.val, by omega⟩) = σ ⟨2 * r.val + 1, by omega⟩ := fun r ↦ by
    rw [TauCeti.PerfectMatching.congr_val_apply_apply]
    exact congrArg σ (Fin.ext (by rw [stdAdjPerfectMatching_val]; dsimp only; omega))
  rw [pairingMultilinear_apply]; simp_rw [hdot]
  by_cases hall : ∀ s : Fin (2 * k), i (p.val s) = i s
  · rw [pairingDelta_of_forall hall]
    exact Finset.prod_eq_one fun r _ ↦
      ite_eq_left (by rw [← hall (σ ⟨2 * r.val, by omega⟩), hp_even])
  · rw [pairingDelta_of_not_forall hall]
    have hex : ∃ r : Fin k, i (σ ⟨2 * r.val, by omega⟩) ≠ i (σ ⟨2 * r.val + 1, by omega⟩) := by
      by_contra hno; push Not at hno; refine hall fun s ↦ ?_
      let t := σ.symm s; have hts : σ t = s := σ.apply_symm_apply s
      let r : Fin k := ⟨t.val / 2, by omega⟩
      by_cases hmod : t.val % 2 = 0
      · rw [← hts, show t = ⟨2 * r.val, by omega⟩ from Fin.ext (by simp [r]; omega), hp_even, hno r]
      · rw [← hts, show t = ⟨2 * r.val + 1, by omega⟩ from Fin.ext (by simp [r]; omega),
          p.apply_eq_of_apply_eq (hp_even r), hno r]
    obtain ⟨r₀, hr₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)

private def kroneckerOrth {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin m → Fin d) (Fin m → Fin d) ℝ := Matrix.of fun i j ↦ ∏ r : Fin m, A (i r) (j r)

private lemma kroneckerOrth_mul {d m : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    kroneckerOrth (m := m) (A * B) = kroneckerOrth A * kroneckerOrth B := by
  ext i l; simp only [kroneckerOrth, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib

private def splitArcEquiv {k : ℕ} (p : TauCeti.PerfectMatching (Fin (2 * k))) :
    {x : Fin (2 * k) // x < p.val x} ⊕ {x : Fin (2 * k) // x < p.val x} ≃ Fin (2 * k) where
  toFun | Sum.inl x => x.val | Sum.inr x => p.val x.val
  invFun r := if hr : r < p.val r then Sum.inl ⟨r, hr⟩
    else Sum.inr ⟨p.val r, by
      rw [p.apply_apply]; exact lt_of_le_of_ne (not_lt.mp hr) (p.apply_ne r)⟩
  left_inv
    | Sum.inl x => by
        dsimp only; split_ifs with hr
        · rfl
        · exact absurd x.property hr
    | Sum.inr x => by
        dsimp only
        have hnot : ¬ p.val x.val < p.val (p.val x.val) := by
          rw [p.apply_apply]; exact not_lt.mpr x.property.le
        split_ifs; exact congrArg Sum.inr (Subtype.ext (p.apply_apply x.val))
  right_inv r := by
    dsimp only; split_ifs
    · rfl
    · exact p.apply_apply r

private lemma kroneckerOrth_mul_pairingDelta {d k : ℕ}
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : TauCeti.PerfectMatching (Fin (2 * k)))
    (i : Fin (2 * k) → Fin d) :
    ∑ j : Fin (2 * k) → Fin d,
        (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j r)) * pairingDelta p j =
      pairingDelta p i := by
  let U := {x : Fin (2 * k) // x < p.val x}
  let canon : Fin (2 * k) → U := fun r ↦ ⟨min r (p.val r), min_arc_lt_apply p r⟩
  have hcanon_inv : ∀ r, canon (p.val r) = canon r := fun r ↦
    Subtype.ext (by dsimp only [canon]; rw [p.apply_apply, min_comm])
  let eu : (U → Fin d) ≃ {j : Fin (2 * k) → Fin d // ∀ r, j (p.val r) = j r} :=
    { toFun := fun u ↦ ⟨fun r ↦ u (canon r), fun r ↦ congrArg u (hcanon_inv r)⟩
      invFun := fun j x ↦ j.val x.val
      left_inv := fun u ↦ funext fun x ↦ congrArg u (Subtype.ext (min_eq_left x.property.le))
      right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (funext fun r ↦ by
        dsimp only [canon]; rcases min_choice r (p.val r) with h | h
        · rw [h]
        · rw [h]; exact hj r) }
  have hprod_split : ∀ u : U → Fin d,
      (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (u (canon r))) =
        ∏ x : U, ((g : Matrix (Fin d) (Fin d) ℝ) (i x.val) (u x) *
          (g : Matrix (Fin d) (Fin d) ℝ) (i (p.val x.val)) (u x)) := fun u ↦ by
    rw [← Fintype.prod_equiv (splitArcEquiv p)
      (fun z ↦ (g : Matrix (Fin d) (Fin d) ℝ) (i (splitArcEquiv p z))
        (u (canon (splitArcEquiv p z))))
      (fun r ↦ (g : Matrix (Fin d) (Fin d) ℝ) (i r) (u (canon r))) (fun _ ↦ rfl),
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hc1 : canon x.val = x := Subtype.ext (min_eq_left x.property.le)
    have hc2 : canon (p.val x.val) = x := (hcanon_inv x.val).trans hc1
    change (g : Matrix (Fin d) (Fin d) ℝ) (i x.val) (u (canon x.val)) *
      (g : Matrix (Fin d) (Fin d) ℝ) (i (p.val x.val)) (u (canon (p.val x.val))) = _
    rw [hc1, hc2]
  have hgg : (g : Matrix (Fin d) (Fin d) ℝ) * (g : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin d) ℝ).mp g.property
  have hsub_sum : ∑ j : Fin (2 * k) → Fin d,
        (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j r)) * pairingDelta p j =
      ∑ j : {j : Fin (2 * k) → Fin d // ∀ r, j (p.val r) = j r},
        ∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j.val r) := by
    simp_rw [pairingDelta_def, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      _
  have hsum : ∑ j : Fin (2 * k) → Fin d,
        (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j r)) * pairingDelta p j =
      ∏ x : U, (if i x.val = i (p.val x.val) then (1 : ℝ) else 0) := by
    rw [hsub_sum, ← Fintype.sum_equiv eu
      (fun u ↦ ∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (u (canon r)))
      (fun j ↦ ∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j.val r)) (fun _ ↦ rfl)]
    simp_rw [hprod_split]
    rw [← Fintype.prod_sum (fun (x : U) (a : Fin d) ↦
      (g : Matrix (Fin d) (Fin d) ℝ) (i x.val) a * (g : Matrix (Fin d) (Fin d) ℝ) (i
          (p.val x.val)) a)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hent := Matrix.ext_iff.mpr hgg (i x.val) (i (p.val x.val))
    rwa [Matrix.mul_apply, Matrix.one_apply] at hent
  rw [hsum]
  by_cases hall : ∀ r : Fin (2 * k), i (p.val r) = i r
  · rw [pairingDelta_of_forall hall]
    exact Finset.prod_eq_one fun x _ ↦ ite_eq_left (hall x.val).symm
  · rw [pairingDelta_of_not_forall hall]
    have hex : ∃ x : U, i x.val ≠ i (p.val x.val) := by
      by_contra hno; push Not at hno; refine hall fun r ↦ ?_
      rcases lt_or_gt_of_ne (p.apply_ne r) with hlt | hgt
      · simpa only [p.apply_apply] using hno ⟨p.val r, by rw [p.apply_apply]; exact hlt⟩
      · exact (hno ⟨r, hgt⟩).symm
    obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx₀)

private lemma prod_erase_update {d m : ℕ} [DecidableEq (Fin m)]
    (v : Fin m → Fin d → ℝ) (r₀ : Fin m) (z : Fin d → ℝ) (i : Fin m → Fin d) :
    (∏ r ∈ Finset.univ.erase r₀, Function.update v r₀ z r (i r)) =
      ∏ r ∈ Finset.univ.erase r₀, v r (i r) :=
  Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

private def tensorMultilinear {d m : ℕ} (x : (Fin m → Fin d) → ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ Fin d → ℝ) ℝ where
  toFun v := ∑ i : Fin m → Fin d, (∏ r : Fin m, v r (i r)) * x i
  map_update_add' := fun {_} v r₀ u w ↦ by
    simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
    simp only [Function.update_self, Pi.add_apply, prod_erase_update]; ring
  map_update_smul' := fun {_} v r₀ c u ↦ by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, prod_erase_update]; ring

private lemma tensorMultilinear_single {d m : ℕ} (x : (Fin m → Fin d) → ℝ) (i : Fin m → Fin d) :
    tensorMultilinear x (fun r ↦ Pi.single (i r) (1 : ℝ)) = x i := by
  classical
  change ∑ j : Fin m → Fin d, (∏ r : Fin m, (Pi.single (i r) (1 : ℝ) : Fin d → ℝ) (j r)) * x j =
    x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hji
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_delta_comb_of_kroneckerOrth_invariant {d k : ℕ}
    {x : (Fin (2 * k) → Fin d) → ℝ}
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      kroneckerOrth (g : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = x) :
    ∃ c : TauCeti.PerfectMatching (Fin (2 * k)) → ℝ,
      ∀ i : Fin (2 * k) → Fin d,
        x i = ∑ p : TauCeti.PerfectMatching (Fin (2 * k)), pairingDelta p i * c p := by
  classical
  have hT_inv : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) (v : Fin (2 * k) → Fin d → ℝ),
      tensorMultilinear x (fun r ↦ (g : Matrix (Fin d) (Fin d) ℝ) *ᵥ v r) =
        tensorMultilinear x v := fun g v ↦ by
    change ∑ i, (∏ r, ∑ a, (g : Matrix (Fin d) (Fin d) ℝ) (i r) a * v r a) * x i =
      ∑ j, (∏ r, v r (j r)) * x j
    simp_rw [Fintype.prod_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hginv : (g⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).val = (g : Matrix (Fin d) (Fin d) ℝ)ᵀ :=
      rfl
    have hgx := congrFun (hinv g⁻¹) j
    simp only [kroneckerOrth, mulVec, dotProduct, of_apply, hginv, transpose_apply] at hgx
    calc ∑ i : Fin (2 * k) → Fin d,
          (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) * v r (j r)) * x i
        = (∏ r : Fin (2 * k), v r (j r)) * ∑ i : Fin (2 * k) → Fin d,
            (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (i r) (j r)) * x i := by
          simp_rw [Finset.prod_mul_distrib]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∏ r : Fin (2 * k), v r (j r)) * x j := by rw [hgx]
  have hmem := (multilinearMap_mem_span_pairingMultilinear_iff d k (tensorMultilinear x)).mpr hT_inv
  let S : Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * k) ↦ Fin d → ℝ) ℝ) :=
    {T | ∃ c : TauCeti.PerfectMatching (Fin (2 * k)) → ℝ, ∀ i : Fin (2 * k) → Fin d,
      T (fun r ↦ Pi.single (i r) (1 : ℝ)) =
        ∑ p : TauCeti.PerfectMatching (Fin (2 * k)), pairingDelta p i * c p}
  have hsub : tensorMultilinear x ∈ Submodule.span ℝ S := by
    refine Submodule.span_mono ?_ hmem; rintro _ ⟨σ, rfl⟩
    let p₀ := TauCeti.PerfectMatching.congr σ (stdAdjPerfectMatching k)
    refine ⟨Pi.single p₀ 1, fun i ↦ ?_⟩
    rw [pairingMultilinear_single_eq_pairingDelta, Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro p _ hp; simp [hp]
    · intro hp; exact absurd (Finset.mem_univ p₀) hp
  obtain ⟨c, hc⟩ : ∃ c : TauCeti.PerfectMatching (Fin (2 * k)) → ℝ, ∀ i : Fin (2 * k) → Fin d,
      tensorMultilinear x (fun r ↦ Pi.single (i r) (1 : ℝ)) =
        ∑ p : TauCeti.PerfectMatching (Fin (2 * k)), pairingDelta p i * c p :=
    Submodule.span_induction
      (p := fun T _ ↦ ∃ c : TauCeti.PerfectMatching (Fin (2 * k)) → ℝ,
        ∀ i : Fin (2 * k) → Fin d, T (fun r ↦ Pi.single (i r) (1 : ℝ)) =
          ∑ p : TauCeti.PerfectMatching (Fin (2 * k)), pairingDelta p i * c p)
      (fun _ hc ↦ hc) ⟨0, fun _ ↦ by simp⟩
      (fun _ _ _ _ ih₁ ih₂ ↦ by
        rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, fun i ↦ by
          simp only [_root_.add_apply, hc₁ i, hc₂ i, Pi.add_apply, mul_add,
            Finset.sum_add_distrib]⟩)
      (fun r _ _ ih ↦ by
        rcases ih with ⟨c, hc⟩
        exact ⟨r • c, fun i ↦ by
          simp only [_root_.smul_apply, hc i, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩) hsub
  exact ⟨c, fun i ↦ (tensorMultilinear_single x i).symm.trans (hc i)⟩

/-- **Collins–Matsumoto orthogonal Haar Weingarten integration (Moore–Penrose form)**: for *all*
`d, k : ℕ` and `i, j : Fin (2 * k) → Fin d`, the orthogonal Haar integral of
`∏ r, R (i r) (j r)` equals the bilinear pairing contraction against `orthWeingartenPinv d k`. -/
theorem integral_prod_orthogonalHaarProbMeasure_pinv {d k : ℕ} (i j : Fin (2 * k) → Fin d) :
    ∫ R, (∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r))
        ∂MeasureTheory.orthogonalHaarProbMeasure d =
      ∑ p₁ : TauCeti.PerfectMatching (Fin (2 * k)), ∑ p₂ : TauCeti.PerfectMatching (Fin (2 * k)),
        orthWeingartenPinv d k p₁ p₂ * pairingDelta p₁ i * pairingDelta p₂ j := by
  let μ := MeasureTheory.orthogonalHaarProbMeasure d
  let Δ : Matrix (Fin (2 * k) → Fin d) (TauCeti.PerfectMatching (Fin (2 * k))) ℝ :=
    Matrix.of fun a p ↦ pairingDelta p a
  let M : Matrix (Fin (2 * k) → Fin d) (Fin (2 * k) → Fin d) ℝ :=
    Matrix.of fun a b ↦ ∫ R, (∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (a r) (b r)) ∂μ
  have hM_left : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      kroneckerOrth (g : Matrix (Fin d) (Fin d) ℝ) * M = M := fun g ↦ by
    ext a b; simp only [Matrix.mul_apply, kroneckerOrth, M, of_apply]
    have hint : ∀ l : Fin (2 * k) → Fin d, Integrable (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (a r) (l r)) *
          ∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (l r) (b r)) μ :=
      fun l ↦ (integrable_prod_entry_orthogonalHaarProbMeasure l b).const_mul _
    simp_rw [← integral_const_mul]; rw [← integral_finsetSum _ fun l _ ↦ hint l]
    have hmul : (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦ ∑ l : Fin (2 * k) → Fin d,
        (∏ r : Fin (2 * k), (g : Matrix (Fin d) (Fin d) ℝ) (a r) (l r)) *
          ∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (l r) (b r)) =
        fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          ∏ r : Fin (2 * k), ((g * R : Matrix.orthogonalGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ) (a r) (b r) := funext fun R ↦ by
      have hkr := congrArg (fun X : Matrix _ _ ℝ ↦ X a b)
        (kroneckerOrth_mul (m := 2 * k) (g : Matrix (Fin d) (Fin d) ℝ)
          (R : Matrix (Fin d) (Fin d) ℝ))
      rw [Matrix.mul_apply] at hkr; dsimp only [kroneckerOrth, of_apply] at hkr; exact hkr.symm
    rw [hmul]; exact integral_mul_left_eq_self (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (a r) (b r)) g
  have hM_symm : Mᵀ = M := by
    ext a b; simp only [transpose_apply, M, of_apply]
    exact integral_inv_eq_self (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (a r) (b r)) μ
  have hM_delta : M * Δ = Δ := by
    ext a p; simp only [Matrix.mul_apply, M, Δ, of_apply]
    have hint : ∀ l : Fin (2 * k) → Fin d, Integrable (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (a r) (l r)) * pairingDelta p l) μ :=
      fun l ↦ (integrable_prod_entry_orthogonalHaarProbMeasure a l).mul_const _
    simp_rw [← integral_mul_const]; rw [← integral_finsetSum _ fun l _ ↦ hint l]
    simp_rw [kroneckerOrth_mul_pairingDelta _ p a]; simp [μ]
  choose colC hcolC using fun b : Fin (2 * k) → Fin d ↦
    exists_delta_comb_of_kroneckerOrth_invariant (x := fun a ↦ M a b) fun g ↦ funext fun a ↦ by
      simpa only [Matrix.mul_apply, mulVec, dotProduct] using
        congrArg (fun X : Matrix _ _ ℝ ↦ X a b) (hM_left g)
  let C : Matrix (TauCeti.PerfectMatching (Fin (2 * k))) (Fin (2 * k) → Fin d) ℝ :=
    Matrix.of fun p b ↦ colC b p
  have hMC : M = Δ * C := by ext a b; simp only [Matrix.mul_apply, Δ, C, of_apply, hcolC b a]
  have hG : pairingGram d k = Δᵀ * Δ := pairingGram_eq_delta_transpose_mul d k
  let P := Δ * orthWeingartenPinv d k * Δᵀ
  have hP_symm : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, orthWeingartenPinv_transpose,
      Matrix.mul_assoc]
  have hΔ_factor : (Δ.pinv)ᵀ * pairingGram d k = Δ := by
    have ht := congrArg transpose (conjTranspose_mul_self_mul_pinv Δ)
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← hG,
      pairingGram_transpose] at ht
  have hP_delta : P * Δ = Δ := by
    calc P * Δ = (Δ * (pairingGram d k).pinv) * (Δᵀ * Δ) := by
          dsimp only [P]; rw [orthWeingartenPinv_def, Matrix.mul_assoc]
      _ = ((Δ.pinv)ᵀ * pairingGram d k) * (pairingGram d k).pinv * pairingGram d k := by
          rw [← hG, hΔ_factor]
      _ = (Δ.pinv)ᵀ * (pairingGram d k * (pairingGram d k).pinv * pairingGram d k) := by
          simp only [Matrix.mul_assoc]
      _ = Δ := by rw [mul_pinv_mul_self, hΔ_factor]
  have hPM : P * M = M := by rw [hMC, ← Matrix.mul_assoc, hP_delta]
  have hMP_eq_M : M * P = M := by rw [← hM_symm, ← hP_symm, ← transpose_mul P M, hPM, hM_symm]
  have hMP_eq_P : M * P = P := by
    calc M * P = (M * Δ) * (orthWeingartenPinv d k * Δᵀ) := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hM_delta, ← Matrix.mul_assoc]
  have hij := congrArg (fun X : Matrix _ _ ℝ ↦ X i j) (hMP_eq_M.symm.trans hMP_eq_P)
  simp only [M, P, Δ, Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul] at hij
  rw [hij, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Collins–Matsumoto orthogonal Haar Weingarten integration** (`k ≤ d`): when `k ≤ d`, the Haar
expectation of `∏ r : Fin (2 * k), R (i r) (j r)` contracts against `Matrix.orthWeingarten d k`. -/
theorem integral_prod_orthogonalHaarProbMeasure {d k : ℕ} (hkd : k ≤ d)
    (i j : Fin (2 * k) → Fin d) :
    ∫ R, (∏ r : Fin (2 * k), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r))
        ∂MeasureTheory.orthogonalHaarProbMeasure d =
      ∑ p₁ : TauCeti.PerfectMatching (Fin (2 * k)), ∑ p₂ : TauCeti.PerfectMatching (Fin (2 * k)),
        orthWeingarten d k p₁ p₂ * pairingDelta p₁ i * pairingDelta p₂ j := by
  rw [integral_prod_orthogonalHaarProbMeasure_pinv,
    ← orthWeingarten_eq_orthWeingartenPinv_of_le hkd]

end HaarWeingarten

/-! ### 4. Explicit `k = 1` and `k = 2` Closed Forms and `d = 1, k = 2` Sharpness Witness -/

section LowDegreeAndSharpness

private instance instUniquePerfectMatchingFinTwo :
    Unique (TauCeti.PerfectMatching (Fin (2 * 1))) where
  default := stdAdjPerfectMatching 1
  uniq p := by
    refine Subtype.ext (Equiv.ext fun x ↦ ?_); have hne := p.apply_ne x
    fin_cases x <;>
      (revert hne; generalize p.val _ = y;
       fin_cases y <;> intro hne <;> first | exact absurd rfl hne | decide)

/-- Unconditional `k = 1` Moore–Penrose Weingarten evaluation: for every `d : ℕ` (including `d = 0`
via `(0 : ℝ)⁻¹ = 0`), `orthWeingartenPinv d 1 p₁ p₂ = (d : ℝ)⁻¹`. -/
theorem orthWeingartenPinv_one (d : ℕ) (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * 1))) :
    orthWeingartenPinv d 1 p₁ p₂ = (d : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hG0 : pairingGram 0 1 = 0 := by
      ext q₁ q₂; rw [Subsingleton.elim q₁ q₂, pairingGram_apply, pairingLoopCount_self]; simp
    rw [orthWeingartenPinv_def, hG0, pinv_zero]; simp
  · rw [← orthWeingarten_eq_orthWeingartenPinv_of_le hd, orthWeingarten_def]
    let B : Matrix (TauCeti.PerfectMatching (Fin (2 * 1)))
        (TauCeti.PerfectMatching (Fin (2 * 1))) ℝ := Matrix.of fun _ _ ↦ (d : ℝ)⁻¹
    have hmul : pairingGram d 1 * B = 1 := by
      ext q₁ q₂; rw [Unique.eq_default q₁, Unique.eq_default q₂]
      simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, pairingGram_apply,
        pairingLoopCount_self, pow_one, B, of_apply, one_apply_eq]
      exact mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hd.ne')
    rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- Explicit `k = 1` orthogonal Weingarten formula: for `1 ≤ d`,
`orthWeingarten d 1 p₁ p₂ = (d : ℝ)⁻¹`. -/
theorem orthWeingarten_one {d : ℕ} (hd : 1 ≤ d)
    (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * 1))) : orthWeingarten d 1 p₁ p₂ = (d : ℝ)⁻¹ := by
  rw [orthWeingarten_eq_orthWeingartenPinv_of_le hd, orthWeingartenPinv_one]

/-- **Quadratic orthogonal Haar moment formula (`k = 1`)**: for every `d : ℕ` and
`i₁, i₂, j₁, j₂ : Fin d`,
`∫ R, R i₁ j₁ * R i₂ j₂ ∂orthogonalHaarProbMeasure d = if i₁ = i₂ ∧ j₁ = j₂ then d⁻¹ else 0`. -/
theorem integral_two_orthogonalHaarProbMeasure {d : ℕ} (i₁ i₂ j₁ j₂ : Fin d) :
    ∫ R, (R : Matrix (Fin d) (Fin d) ℝ) i₁ j₁ * (R : Matrix (Fin d) (Fin d) ℝ) i₂ j₂
        ∂MeasureTheory.orthogonalHaarProbMeasure d =
      if i₁ = i₂ ∧ j₁ = j₂ then (d : ℝ)⁻¹ else 0 := by
  let i : Fin (2 * 1) → Fin d := ![i₁, i₂]; let j : Fin (2 * 1) → Fin d := ![j₁, j₂]
  have hprod : (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (R : Matrix (Fin d) (Fin d) ℝ) i₁ j₁ * (R : Matrix (Fin d) (Fin d) ℝ) i₂ j₂) =
      fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        ∏ r : Fin (2 * 1), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) :=
    funext fun R ↦
      (Fin.prod_univ_two fun r : Fin 2 ↦ (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r)).symm
  have hdelta : ∀ a₁ a₂ : Fin d,
      pairingDelta (default : TauCeti.PerfectMatching (Fin (2 * 1))) ![a₁, a₂] =
        if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
    have h0 : (default : TauCeti.PerfectMatching (Fin (2 * 1))).val 0 = 1 := by decide
    have h1 : (default : TauCeti.PerfectMatching (Fin (2 * 1))).val 1 = 0 := by decide
    have hiff : (∀ r : Fin (2 * 1), (![a₁, a₂] : Fin 2 → Fin d)
          ((default : TauCeti.PerfectMatching (Fin (2 * 1))).val r) = ![a₁, a₂] r) ↔
        a₁ = a₂ := by rw [Fin.forall_fin_two, h0, h1]; simp [eq_comm]
    rw [pairingDelta_def]; split_ifs with hc1 hc2 hc2
    exacts [rfl, absurd (hiff.mp hc1) hc2, absurd (hiff.mpr hc2) hc1, rfl]
  rw [hprod, integral_prod_orthogonalHaarProbMeasure_pinv]
  simp only [Finset.univ_unique, Finset.sum_singleton, orthWeingartenPinv_one, i, j, hdelta]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private lemma pairingLoopCount_fin_four (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * 2))) :
    pairingLoopCount p₁ p₂ = if p₁ = p₂ then 2 else 1 := by
  have h2 := two_mul_pairingLoopCount p₁ p₂; have horb := p₁.prop.orbitCount_mul_fin_four p₂.prop
  have heq : (p₁.val = p₂.val) ↔ (p₁ = p₂) := Subtype.ext_iff.symm
  simp only [horb, heq] at h2; split_ifs at h2 ⊢ <;> omega

private lemma card_perfectMatching_fin_four :
    Fintype.card (TauCeti.PerfectMatching (Fin (2 * 2))) = 3 := by
  simpa using TauCeti.card_perfectMatching (Fin 4) (m := 2) (Fintype.card_fin 4)

/-- Explicit `k = 2` orthogonal Weingarten formula: for `1 < d`, `orthWeingarten d 2 p₁ p₂` equals
`(d + 1) / (d * (d - 1) * (d + 2))` if `p₁ = p₂` and `-1 / (d * (d - 1) * (d + 2))` otherwise. -/
theorem orthWeingarten_two {d : ℕ} (hd : 1 < d)
    (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * 2))) :
    orthWeingarten d 2 p₁ p₂ = if p₁ = p₂ then ((d : ℝ) + 1) / (d * (d - 1) * (d + 2))
      else -1 / (d * (d - 1) * (d + 2)) := by
  let D : ℝ := (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2)
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD_ne : D ≠ 0 := (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne'
  let W : Matrix (TauCeti.PerfectMatching (Fin (2 * 2)))
      (TauCeti.PerfectMatching (Fin (2 * 2))) ℝ :=
    Matrix.of fun q₁ q₂ ↦ if q₁ = q₂ then ((d : ℝ) + 1) / D else -1 / D
  have hmul : pairingGram d 2 * W = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, pairingGram_apply, pairingLoopCount_fin_four, W, of_apply]
    by_cases hq : q₁ = q₂
    · subst hq; rw [one_apply_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]
      have hrest : ∑ q ∈ Finset.univ.erase q₁,
          (d : ℝ) ^ (if q₁ = q then 2 else 1) * (if q = q₁ then ((d : ℝ) + 1) / D else -1 / D) =
          ∑ _q ∈ Finset.univ.erase q₁, (d : ℝ) * (-1 / D) :=
        Finset.sum_congr rfl fun q hmem ↦ by
          have hne : q ≠ q₁ := Finset.ne_of_mem_erase hmem; simp [hne, hne.symm]
      have hc1 : (Finset.univ.erase q₁).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ,
          card_perfectMatching_fin_four]
      rw [hrest, Finset.sum_const, hc1]
      simp only [↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [D]; field_simp; ring
    · have hq' : q₂ ≠ q₁ := Ne.symm hq
      rw [one_apply_ne hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq', Finset.mem_univ q₂⟩)]
      have hc2 : ((Finset.univ.erase q₁).erase q₂).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq', Finset.mem_univ q₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ,
          card_perfectMatching_fin_four]
      have hrest2 : ∑ q ∈ (Finset.univ.erase q₁).erase q₂,
          (d : ℝ) ^ (if q₁ = q then 2 else 1) * (if q = q₂ then ((d : ℝ) + 1) / D else -1 / D) =
          ∑ _q ∈ (Finset.univ.erase q₁).erase q₂, (d : ℝ) * (-1 / D) :=
        Finset.sum_congr rfl fun q hmem ↦ by
          have hne2 : q ≠ q₂ := (Finset.mem_erase.mp hmem).1
          have hne1 : q ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          simp [hne1.symm, hne2]
      rw [hrest2, Finset.sum_const, hc2]
      simp only [↓reduceIte, hq, one_smul, pow_one]; dsimp only [D]; field_simp; ring
  rw [orthWeingarten_def, Matrix.inv_eq_right_inv hmul]; rfl

private def pmFinFour₁ : TauCeti.PerfectMatching (Fin (2 * 2)) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, (TauCeti.isPerfectMatching_fin_four_iff _).mpr (Or.inl rfl)⟩

private def pmFinFour₂ : TauCeti.PerfectMatching (Fin (2 * 2)) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3,
    (TauCeti.isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inl rfl))⟩

private def pmFinFour₃ : TauCeti.PerfectMatching (Fin (2 * 2)) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2,
    (TauCeti.isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inr rfl))⟩

private lemma ne_pmFinFour₁₂ : pmFinFour₁ ≠ pmFinFour₂ :=
  fun h ↦ by have h0 := Equiv.congr_fun (congrArg Subtype.val h) 0; revert h0; decide

private lemma ne_pmFinFour₁₃ : pmFinFour₁ ≠ pmFinFour₃ :=
  fun h ↦ by have h0 := Equiv.congr_fun (congrArg Subtype.val h) 0; revert h0; decide

private lemma ne_pmFinFour₂₃ : pmFinFour₂ ≠ pmFinFour₃ :=
  fun h ↦ by have h0 := Equiv.congr_fun (congrArg Subtype.val h) 0; revert h0; decide

private lemma univ_perfectMatching_fin_four :
    (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * 2)))) =
      {pmFinFour₁, pmFinFour₂, pmFinFour₃} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases (TauCeti.isPerfectMatching_fin_four_iff p.val).mp p.prop with h | h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr (Subtype.ext h))]

private lemma pairingDelta_fin_four_eq {d : ℕ}
    (p : TauCeti.PerfectMatching (Fin (2 * 2))) (a₁ a₂ a₃ a₄ : Fin d) {Q : Prop} [Decidable Q]
    (hQ : ((![a₁, a₂, a₃, a₄] : Fin 4 → Fin d) (p.val 0) = a₁ ∧
      (![a₁, a₂, a₃, a₄] : Fin 4 → Fin d) (p.val 1) = a₂ ∧
      (![a₁, a₂, a₃, a₄] : Fin 4 → Fin d) (p.val 2) = a₃ ∧
      (![a₁, a₂, a₃, a₄] : Fin 4 → Fin d) (p.val 3) = a₄) ↔ Q) :
    pairingDelta p ![a₁, a₂, a₃, a₄] = if Q then 1 else 0 := by
  have hiff : (∀ r : Fin 4,
      (![a₁, a₂, a₃, a₄] : Fin 4 → Fin d) (p.val r) = ![a₁, a₂, a₃, a₄] r) ↔ Q :=
    ⟨fun h ↦ hQ.mp ⟨h 0, h 1, h 2, h 3⟩, fun hq r ↦ by
      rcases hQ.mpr hq with ⟨h0, h1, h2, h3⟩; fin_cases r <;> assumption⟩
  rw [pairingDelta_def]
  change (if ∀ r : Fin 4, (![a₁, a₂, a₃, a₄] : Fin 4 → Fin d) (p.val r) =
      ![a₁, a₂, a₃, a₄] r then (1 : ℝ) else 0) = _
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (hiff.mp h1) h2, absurd (hiff.mpr h2) h1, rfl]

private lemma pairingDelta_pmFinFour {d : ℕ} (a₁ a₂ a₃ a₄ : Fin d) :
    pairingDelta pmFinFour₁ ![a₁, a₂, a₃, a₄] = (if a₁ = a₂ ∧ a₃ = a₄ then 1 else 0) ∧
    pairingDelta pmFinFour₂ ![a₁, a₂, a₃, a₄] = (if a₁ = a₃ ∧ a₂ = a₄ then 1 else 0) ∧
    pairingDelta pmFinFour₃ ![a₁, a₂, a₃, a₄] = (if a₁ = a₄ ∧ a₂ = a₃ then 1 else 0) := by
  refine ⟨pairingDelta_fin_four_eq pmFinFour₁ a₁ a₂ a₃ a₄ ?_,
    pairingDelta_fin_four_eq pmFinFour₂ a₁ a₂ a₃ a₄ ?_,
    pairingDelta_fin_four_eq pmFinFour₃ a₁ a₂ a₃ a₄ ?_⟩
  · rw [show pmFinFour₁.val 0 = 1 by decide, show pmFinFour₁.val 1 = 0 by decide,
      show pmFinFour₁.val 2 = 3 by decide, show pmFinFour₁.val 3 = 2 by decide]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; tauto
  · rw [show pmFinFour₂.val 0 = 2 by decide, show pmFinFour₂.val 1 = 3 by decide,
      show pmFinFour₂.val 2 = 0 by decide, show pmFinFour₂.val 3 = 1 by decide]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; tauto
  · rw [show pmFinFour₃.val 0 = 3 by decide, show pmFinFour₃.val 1 = 2 by decide,
      show pmFinFour₃.val 2 = 1 by decide, show pmFinFour₃.val 3 = 0 by decide]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; tauto

/-- **Quartic orthogonal Haar moment formula (`k = 2`)**: for `1 < d` and any
`i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄ : Fin d`, the Haar expectation of
`R i₁ j₁ * R i₂ j₂ * R i₃ j₃ * R i₄ j₄` expands over the three pairings of four elements. -/
theorem integral_four_orthogonalHaarProbMeasure {d : ℕ} (hd : 1 < d)
    (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Fin d) :
    ∫ R, (R : Matrix (Fin d) (Fin d) ℝ) i₁ j₁ * (R : Matrix (Fin d) (Fin d) ℝ) i₂ j₂ *
        (R : Matrix (Fin d) (Fin d) ℝ) i₃ j₃ * (R : Matrix (Fin d) (Fin d) ℝ) i₄ j₄
        ∂MeasureTheory.orthogonalHaarProbMeasure d =
      (((d : ℝ) + 1) *
          ((if i₁ = i₂ ∧ i₃ = i₄ then 1 else 0) * (if j₁ = j₂ ∧ j₃ = j₄ then 1 else 0) +
           (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) * (if j₁ = j₃ ∧ j₂ = j₄ then 1 else 0) +
           (if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0) * (if j₁ = j₄ ∧ j₂ = j₃ then 1 else 0)) -
        ((if i₁ = i₂ ∧ i₃ = i₄ then 1 else 0) *
            ((if j₁ = j₃ ∧ j₂ = j₄ then 1 else 0) + (if j₁ = j₄ ∧ j₂ = j₃ then 1 else 0)) +
         (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) *
            ((if j₁ = j₂ ∧ j₃ = j₄ then 1 else 0) + (if j₁ = j₄ ∧ j₂ = j₃ then 1 else 0)) +
         (if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0) *
            ((if j₁ = j₂ ∧ j₃ = j₄ then 1 else 0) + (if j₁ = j₃ ∧ j₂ = j₄ then 1 else 0)))) /
        (d * (d - 1) * (d + 2)) := by
  let i : Fin (2 * 2) → Fin d := ![i₁, i₂, i₃, i₄]; let j : Fin (2 * 2) → Fin d := ![j₁, j₂, j₃, j₄]
  have hprod : (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (R : Matrix (Fin d) (Fin d) ℝ) i₁ j₁ * (R : Matrix (Fin d) (Fin d) ℝ) i₂ j₂ *
          (R : Matrix (Fin d) (Fin d) ℝ) i₃ j₃ * (R : Matrix (Fin d) (Fin d) ℝ) i₄ j₄) =
      fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        ∏ r : Fin (2 * 2), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) := by
    funext R
    rw [show ∏ r : Fin (2 * 2), (R : Matrix (Fin d) (Fin d) ℝ) (i r) (j r) =
        ∏ r : Fin 4, (R : Matrix (Fin d) (Fin d) ℝ) (![i₁, i₂, i₃, i₄] r) (![j₁, j₂, j₃, j₄] r)
      from rfl, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hprod, integral_prod_orthogonalHaarProbMeasure (Nat.succ_le_of_lt hd)]
  change ∑ p₁ ∈ (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * 2)))),
      ∑ p₂ ∈ (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * 2)))),
        orthWeingarten d 2 p₁ p₂ * pairingDelta p₁ i * pairingDelta p₂ j = _
  rw [univ_perfectMatching_fin_four]
  have h123 : pmFinFour₁ ∉ ({pmFinFour₂, pmFinFour₃} :
      Finset (TauCeti.PerfectMatching (Fin (2 * 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_pmFinFour₁₂, ne_pmFinFour₁₃⟩
  have h23 : pmFinFour₂ ∉ ({pmFinFour₃} : Finset (TauCeti.PerfectMatching (Fin (2 * 2)))) :=
    Finset.notMem_singleton.mpr ne_pmFinFour₂₃
  obtain ⟨hi₁, hi₂, hi₃⟩ := pairingDelta_pmFinFour i₁ i₂ i₃ i₄
  obtain ⟨hj₁, hj₂, hj₃⟩ := pairingDelta_pmFinFour j₁ j₂ j₃ j₄
  simp only [Finset.sum_insert h123, Finset.sum_insert h23, Finset.sum_singleton,
    orthWeingarten_two hd, ↓reduceIte, ne_pmFinFour₁₂, ne_pmFinFour₁₂.symm, ne_pmFinFour₁₃,
    ne_pmFinFour₁₃.symm, ne_pmFinFour₂₃, ne_pmFinFour₂₃.symm, i, j,
    hi₁, hi₂, hi₃, hj₁, hj₂, hj₃]; ring

/-- On `O(1)`, the fourth moment of the unique entry `R 0 0` equals `1`. -/
theorem integral_pow_four_orthogonalHaarProbMeasure_one :
    ∫ R, ((R : Matrix (Fin 1) (Fin 1) ℝ) 0 0) ^ 4
        ∂MeasureTheory.orthogonalHaarProbMeasure 1 = 1 := by
  have hentry : ∀ R : Matrix.orthogonalGroup (Fin 1) ℝ,
      ((R : Matrix (Fin 1) (Fin 1) ℝ) 0 0) ^ 4 = 1 := fun R ↦ by
    let A : Matrix (Fin 1) (Fin 1) ℝ := R.val
    have horth := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      ((mem_orthogonalGroup_iff (Fin 1) ℝ).mp R.property)
    change (A * Aᵀ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at horth
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      transpose_apply, one_apply_eq] at horth
    calc A 0 0 ^ 4 = (A 0 0 * A 0 0) ^ 2 := by ring
      _ = 1 := by rw [horth, one_pow]
  simp [hentry]

/-- Fourth moment of any single matrix entry `R a b` (`a, b : Fin d`) under
`orthogonalHaarProbMeasure d`, equal to `3 / (d * (d + 2))` for all `d : ℕ`. -/
theorem integral_pow_four_orthogonalHaarProbMeasure {d : ℕ} (a b : Fin d) :
    ∫ R, ((R : Matrix (Fin d) (Fin d) ℝ) a b) ^ 4
        ∂MeasureTheory.orthogonalHaarProbMeasure d = 3 / ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hd_pos : 0 < d := a.pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd_gt1
  · subst hd1
    rw [Fin.eq_zero a, Fin.eq_zero b, integral_pow_four_orthogonalHaarProbMeasure_one]; norm_num
  · have hpow : (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          ((R : Matrix (Fin d) (Fin d) ℝ) a b) ^ 4) =
        fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          (R : Matrix (Fin d) (Fin d) ℝ) a b * (R : Matrix (Fin d) (Fin d) ℝ) a b *
            (R : Matrix (Fin d) (Fin d) ℝ) a b * (R : Matrix (Fin d) (Fin d) ℝ) a b :=
      funext fun _ ↦ by ring
    have hd_sub : ((d : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt1
      linarith
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_ne_zero (R := ℝ)).mpr hd_pos.ne'
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    rw [hpow, integral_four_orthogonalHaarProbMeasure hd_gt1]
    simp only [and_self, ↓reduceIte]; field_simp; ring

/-- **Singular boundary at `d = 1, k = 2`**: `(pairingGram 1 2).det = 0`, showing that `k ≤ d` in
`Matrix.isUnit_det_pairingGram_of_le` is sharp. -/
theorem pairingGram_one_two_det_zero : (pairingGram 1 2).det = 0 :=
  det_zero_of_row_eq ne_pmFinFour₁₂ (funext fun _ ↦ by simp)

/-- At `d = 1, k = 2`, the nonsingular orthogonal Weingarten matrix `orthWeingarten 1 2` is `0`. -/
@[simp] theorem orthWeingarten_one_two : orthWeingarten 1 2 = 0 := by
  rw [orthWeingarten_def]
  exact nonsing_inv_apply_not_isUnit (pairingGram 1 2)
    (by rw [pairingGram_one_two_det_zero]; exact not_isUnit_zero)

private lemma mul_const_fin_four (c₁ c₂ : ℝ) :
    (Matrix.of fun _ _ : TauCeti.PerfectMatching (Fin (2 * 2)) ↦ c₁) *
      (Matrix.of fun _ _ : TauCeti.PerfectMatching (Fin (2 * 2)) ↦ c₂) =
    Matrix.of fun _ _ ↦ 3 * c₁ * c₂ := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    card_perfectMatching_fin_four, nsmul_eq_mul]; ring

/-- **Moore–Penrose Weingarten evaluation at `d = 1, k = 2`**: every entry of
`orthWeingartenPinv 1 2` equals `1 / 9`, recovering
`∫ R, R 0 0 ^ 4 ∂orthogonalHaarProbMeasure 1 = 1` via
`integral_prod_orthogonalHaarProbMeasure_pinv` where `orthWeingarten 1 2 = 0` fails. -/
theorem orthWeingartenPinv_one_two (p₁ p₂ : TauCeti.PerfectMatching (Fin (2 * 2))) :
    orthWeingartenPinv 1 2 p₁ p₂ = 1 / 9 := by
  have hG1 : pairingGram 1 2 = Matrix.of fun _ _ ↦ (1 : ℝ) := by ext; simp
  let W : Matrix (TauCeti.PerfectMatching (Fin (2 * 2)))
      (TauCeti.PerfectMatching (Fin (2 * 2))) ℝ := Matrix.of fun _ _ ↦ (1 / 9 : ℝ)
  have hMP : IsMoorePenroseInverse (pairingGram 1 2) W := by
    rw [isMoorePenroseInverse_def, hG1]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_const_fin_four, mul_const_fin_four]; ext; norm_num
    · rw [mul_const_fin_four, mul_const_fin_four]; ext; dsimp only [W, of_apply]; norm_num
    · rw [mul_const_fin_four, IsHermitian, conjTranspose_eq_transpose_of_trivial]; ext; rfl
    · rw [mul_const_fin_four, IsHermitian, conjTranspose_eq_transpose_of_trivial]; ext; rfl
  have hpinv : orthWeingartenPinv 1 2 = W := by
    rw [orthWeingartenPinv_def]; exact pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  rw [hpinv]; rfl

end LowDegreeAndSharpness

end Matrix
