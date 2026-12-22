module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Polynomial.Armendariz

import Mathlib.RingTheory.Polynomial.Opposites

/-!
# McCoy Rings, Central Armendariz Rings, and Central Peirce Decompositions

Noncommutative theory of McCoy semirings and rings (McCoy 1942; Nielsen 2006; Lei–Chen–Ying 2007),
central Armendariz semirings and rings (Agayev–Güngöroğlu–Harmanci–Halicioğlu 2011),
Kronecker-substitution polynomial permanence, and central-idempotent Peirce product decompositions.

## Main declarations

* `Ring.IsRightMcCoy`, `Ring.IsLeftMcCoy`, `Ring.IsMcCoy`, `Ring.isRightMcCoy_iff`,
  `Ring.isLeftMcCoy_iff`, `Ring.isMcCoy_iff_left_and_right`,
  `Ring.isLeftMcCoy_iff_isRightMcCoy_mop`, `Ring.isRightMcCoy_iff_isLeftMcCoy_mop`,
  `Ring.isMcCoy_iff_isMcCoy_mop`, `RingEquiv.isRightMcCoy_iff`, `RingEquiv.isLeftMcCoy_iff`,
  `RingEquiv.isMcCoy_iff`, `Ring.isRightMcCoy_iff_polynomial`, `Ring.isLeftMcCoy_iff_polynomial`,
  `Ring.isRightMcCoy_iff_polynomial_mul_C`, `Ring.isLeftMcCoy_iff_polynomial_C_mul`.
* `Ring.IsReversible.isMcCoy`, `Ring.IsMcCoy.of_nonUnitalCommSemiring`, `Ring.IsMcCoy.of_commRing`,
  `Ring.IsArmendariz.isMcCoy`, `Ring.IsMcCoy.of_isReduced`.
* `Ring.IsCentralArmendariz`, `Ring.isCentralArmendariz_iff_polynomial`,
  `RingEquiv.isCentralArmendariz_iff`, `Ring.isCentralArmendariz_mop_iff`,
  `Ring.IsArmendariz.isCentralArmendariz`, `Ring.IsCentralArmendariz.isIdempotentCentral`.
* `Polynomial.kroneckerEval`, `Polynomial.kroneckerEval_coeff`, `Polynomial.kroneckerEval_ne_zero`,
  `Polynomial.mem_center_iff`, `Polynomial.C_add_C_mul_X_mul_C_sub_C_mul_X_eq_zero`,
  `Polynomial.isRightMcCoy_iff`, `Polynomial.isLeftMcCoy_iff`, `Polynomial.isMcCoy_iff`,
  `Polynomial.isCentralArmendariz_iff`.
* `IsIdempotentElem.ringEquivCornerProd`, `CompleteOrthogonalIdempotents.ringEquivPiCorner`.
* `Ring.isMcCoy_int`, `Ring.isCentralArmendariz_int`, `Matrix.not_isRightMcCoy_fin_two`,
  `Matrix.not_isLeftMcCoy_fin_two`, `Matrix.not_isCentralArmendariz_fin_two`.
-/

@[expose] public section

open Polynomial

/-! ### 1. McCoy Semirings and Rings -/

namespace Ring

section NonUnitalMcCoy
variable (R : Type*) [NonUnitalSemiring R]

/-- A nonunital associative semiring `R` is *right McCoy* if whenever two nonzero finitely
supported sequences `f, g : ℕ →₀ R` have vanishing Cauchy product, there exists a nonzero `r : R`
right-annihilating every coefficient of `f`. -/
def IsRightMcCoy : Prop :=
  ∀ f g : ℕ →₀ R, f ≠ 0 → g ≠ 0 →
    (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
    ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, f n * r = 0

/-- A nonunital associative semiring `R` is *left McCoy* if whenever two nonzero finitely supported
sequences `f, g : ℕ →₀ R` have vanishing Cauchy product, there exists a nonzero `r : R`
left-annihilating every coefficient of `g`. -/
def IsLeftMcCoy : Prop :=
  ∀ f g : ℕ →₀ R, f ≠ 0 → g ≠ 0 →
    (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
    ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, r * g n = 0

/-- A nonunital associative semiring `R` is *McCoy* if it is both left McCoy and right McCoy. -/
def IsMcCoy : Prop := IsLeftMcCoy R ∧ IsRightMcCoy R

/-- Definitional unfolding of `Ring.IsRightMcCoy`. -/
theorem isRightMcCoy_def :
    IsRightMcCoy R =
      (∀ f g : ℕ →₀ R, f ≠ 0 → g ≠ 0 →
        (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
        ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, f n * r = 0) := rfl

/-- Definitional unfolding of `Ring.IsLeftMcCoy`. -/
theorem isLeftMcCoy_def :
    IsLeftMcCoy R =
      (∀ f g : ℕ →₀ R, f ≠ 0 → g ≠ 0 →
        (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
        ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, r * g n = 0) := rfl

/-- Definitional unfolding of `Ring.IsMcCoy`. -/
theorem isMcCoy_def : IsMcCoy R = (IsLeftMcCoy R ∧ IsRightMcCoy R) := rfl
end NonUnitalMcCoy

section NonUnitalMcCoyAPI
variable {R : Type*} [NonUnitalSemiring R]

/-- Unfolding equivalence for `Ring.IsRightMcCoy`. -/
@[simp, grind =] theorem isRightMcCoy_iff :
    IsRightMcCoy R ↔
      ∀ f g : ℕ →₀ R, f ≠ 0 → g ≠ 0 →
        (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
        ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, f n * r = 0 := Iff.rfl

/-- Unfolding equivalence for `Ring.IsLeftMcCoy`. -/
@[simp, grind =] theorem isLeftMcCoy_iff :
    IsLeftMcCoy R ↔
      ∀ f g : ℕ →₀ R, f ≠ 0 → g ≠ 0 →
        (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
        ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, r * g n = 0 := Iff.rfl

/-- A nonunital semiring `R` is McCoy iff it is both left McCoy and right McCoy. -/
@[grind =] theorem isMcCoy_iff_left_and_right :
    IsMcCoy R ↔ IsLeftMcCoy R ∧ IsRightMcCoy R := Iff.rfl

/-- A McCoy nonunital semiring is left McCoy. -/
theorem IsMcCoy.isLeftMcCoy (h : IsMcCoy R) : IsLeftMcCoy R := h.1

/-- A McCoy nonunital semiring is right McCoy. -/
theorem IsMcCoy.isRightMcCoy (h : IsMcCoy R) : IsRightMcCoy R := h.2

/-- A nonunital semiring that is both left and right McCoy is McCoy. -/
theorem IsMcCoy.of_left_of_right (hl : IsLeftMcCoy R) (hr : IsRightMcCoy R) : IsMcCoy R := ⟨hl, hr⟩

/-- Every subsingleton nonunital semiring is vacuously right McCoy. -/
theorem IsRightMcCoy.of_subsingleton [Subsingleton R] : IsRightMcCoy R :=
  fun _ _ hf _ _ ↦ absurd (Subsingleton.elim _ _) hf

/-- Every subsingleton nonunital semiring is vacuously left McCoy. -/
theorem IsLeftMcCoy.of_subsingleton [Subsingleton R] : IsLeftMcCoy R :=
  fun _ _ hf _ _ ↦ absurd (Subsingleton.elim _ _) hf

/-- Every subsingleton nonunital semiring is vacuously McCoy. -/
theorem IsMcCoy.of_subsingleton [Subsingleton R] : IsMcCoy R :=
  ⟨IsLeftMcCoy.of_subsingleton, IsRightMcCoy.of_subsingleton⟩

private theorem op_eq_zero_iff {x : R} : MulOpposite.op x = 0 ↔ x = 0 :=
  ⟨fun h ↦ MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm),
    fun h ↦ h ▸ MulOpposite.op_zero⟩

private theorem unop_eq_zero_iff {x : Rᵐᵒᵖ} : MulOpposite.unop x = 0 ↔ x = 0 :=
  ⟨fun h ↦ MulOpposite.unop_injective (h.trans MulOpposite.unop_zero.symm),
    fun h ↦ h ▸ MulOpposite.unop_zero⟩

private theorem cauchy_mulOpposite_iff {f g : ℕ →₀ R} :
    (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k,
        g.mapRange MulOpposite.op MulOpposite.op_zero p.1 *
          f.mapRange MulOpposite.op MulOpposite.op_zero p.2 = 0) ↔
      ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0 := by
  refine forall_congr' fun k ↦ ?_
  have hsum : (∑ p ∈ Finset.antidiagonal k,
        g.mapRange MulOpposite.op MulOpposite.op_zero p.1 *
          f.mapRange MulOpposite.op MulOpposite.op_zero p.2) =
      MulOpposite.op (∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) := by
    calc _ = ∑ p ∈ Finset.antidiagonal k, MulOpposite.opAddEquiv (f p.2 * g p.1) := by
            simp only [Finsupp.mapRange_apply, ← MulOpposite.op_mul]; rfl
      _ = MulOpposite.op (∑ p ∈ Finset.antidiagonal k, f p.2 * g p.1) :=
            (map_sum MulOpposite.opAddEquiv _ _).symm
      _ = MulOpposite.op (∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) := by
            congr 1; exact Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ ↦ f p.1 * g p.2)
  rw [hsum, op_eq_zero_iff]

private theorem mapRange_op_ne_zero_iff {f : ℕ →₀ R} :
    f.mapRange MulOpposite.op MulOpposite.op_zero ≠ 0 ↔ f ≠ 0 :=
  ⟨fun h h0 ↦ h (by ext n; simp [h0]), fun h h0 ↦ h (by
    ext n; exact op_eq_zero_iff.mp (by simpa using DFunLike.congr_fun h0 n))⟩

private theorem isRightMcCoy_mop_of_isLeftMcCoy (h : IsLeftMcCoy R) : IsRightMcCoy Rᵐᵒᵖ := by
  intro F G hF hG hFG
  let f : ℕ →₀ R := G.mapRange MulOpposite.unop MulOpposite.unop_zero
  let g : ℕ →₀ R := F.mapRange MulOpposite.unop MulOpposite.unop_zero
  have hf_map : f.mapRange MulOpposite.op MulOpposite.op_zero = G := by ext n; simp [f]
  have hg_map : g.mapRange MulOpposite.op MulOpposite.op_zero = F := by ext n; simp [g]
  obtain ⟨r, hr0, hr⟩ := h f g (mapRange_op_ne_zero_iff.mp (hf_map.symm ▸ hG))
    (mapRange_op_ne_zero_iff.mp (hg_map.symm ▸ hF))
    (cauchy_mulOpposite_iff.mp (by simpa only [hf_map, hg_map] using hFG))
  refine ⟨MulOpposite.op r, fun h0 ↦ hr0 (op_eq_zero_iff.mp h0), fun n ↦ ?_⟩
  rw [show F n = MulOpposite.op (g n) by simp [g], ← MulOpposite.op_mul, hr n, MulOpposite.op_zero]

private theorem isLeftMcCoy_of_isRightMcCoy_mop (h : IsRightMcCoy Rᵐᵒᵖ) : IsLeftMcCoy R := by
  intro f g hf hg hfg
  obtain ⟨r, hr0, hr⟩ := h (g.mapRange MulOpposite.op MulOpposite.op_zero)
    (f.mapRange MulOpposite.op MulOpposite.op_zero) (mapRange_op_ne_zero_iff.mpr hg)
    (mapRange_op_ne_zero_iff.mpr hf) (cauchy_mulOpposite_iff.mpr hfg)
  refine ⟨MulOpposite.unop r, fun h0 ↦ hr0 (unop_eq_zero_iff.mp h0), fun n ↦ ?_⟩
  have hn := hr n
  rw [Finsupp.mapRange_apply, ← MulOpposite.op_unop r, ← MulOpposite.op_mul, op_eq_zero_iff] at hn
  exact hn

/-- **Opposite Duality**: `R` is left McCoy iff `Rᵐᵒᵖ` is right McCoy. -/
theorem isLeftMcCoy_iff_isRightMcCoy_mop : IsLeftMcCoy R ↔ IsRightMcCoy Rᵐᵒᵖ :=
  ⟨isRightMcCoy_mop_of_isLeftMcCoy, isLeftMcCoy_of_isRightMcCoy_mop⟩

private theorem isRightMcCoy_of_ringEquiv {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S)
    (h : IsRightMcCoy R) : IsRightMcCoy S := by
  intro F G hF hG hFG
  let f : ℕ →₀ R := F.mapRange e.symm (map_zero e.symm)
  let g : ℕ →₀ R := G.mapRange e.symm (map_zero e.symm)
  have hf : f ≠ 0 := fun h0 ↦ hF <| by
    ext n; exact e.symm.injective (by simpa [f] using DFunLike.congr_fun h0 n)
  have hg : g ≠ 0 := fun h0 ↦ hG <| by
    ext n; exact e.symm.injective (by simpa [g] using DFunLike.congr_fun h0 n)
  have hfg : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0 := fun k ↦ by
    simpa only [map_sum, map_mul, map_zero, f, g, Finsupp.mapRange_apply] using
      congrArg e.symm (hFG k)
  obtain ⟨r, hr0, hr⟩ := h f g hf hg hfg
  refine ⟨e r, fun h0 ↦ hr0 (e.injective (h0.trans (map_zero e).symm)), fun n ↦ ?_⟩
  simpa only [map_mul, map_zero, f, Finsupp.mapRange_apply, e.apply_symm_apply] using
    congrArg e (hr n)

/-- Ring isomorphisms preserve and reflect the right McCoy property. -/
theorem _root_.RingEquiv.isRightMcCoy_iff {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S) :
    IsRightMcCoy R ↔ IsRightMcCoy S :=
  ⟨isRightMcCoy_of_ringEquiv e, isRightMcCoy_of_ringEquiv e.symm⟩

/-- Ring isomorphisms preserve the right McCoy property. -/
theorem _root_.RingEquiv.isRightMcCoy {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S)
    (h : IsRightMcCoy R) : IsRightMcCoy S := e.isRightMcCoy_iff.mp h

/-- **Opposite Duality**: `R` is right McCoy iff `Rᵐᵒᵖ` is left McCoy. -/
theorem isRightMcCoy_iff_isLeftMcCoy_mop : IsRightMcCoy R ↔ IsLeftMcCoy Rᵐᵒᵖ :=
  (RingEquiv.opOp R).isRightMcCoy_iff.trans (isLeftMcCoy_iff_isRightMcCoy_mop (R := Rᵐᵒᵖ)).symm

/-- **Opposite Duality**: `R` is McCoy iff `Rᵐᵒᵖ` is McCoy. -/
theorem isMcCoy_iff_isMcCoy_mop : IsMcCoy R ↔ IsMcCoy Rᵐᵒᵖ :=
  ⟨fun ⟨hl, hr⟩ ↦
      ⟨isRightMcCoy_iff_isLeftMcCoy_mop.mp hr, isLeftMcCoy_iff_isRightMcCoy_mop.mp hl⟩,
   fun ⟨hl, hr⟩ ↦
      ⟨isLeftMcCoy_iff_isRightMcCoy_mop.mpr hr, isRightMcCoy_iff_isLeftMcCoy_mop.mpr hl⟩⟩

/-- Ring isomorphisms preserve and reflect the left McCoy property. -/
theorem _root_.RingEquiv.isLeftMcCoy_iff {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S) :
    IsLeftMcCoy R ↔ IsLeftMcCoy S := by
  rw [isLeftMcCoy_iff_isRightMcCoy_mop, isLeftMcCoy_iff_isRightMcCoy_mop]
  exact e.op.isRightMcCoy_iff

/-- Ring isomorphisms preserve the left McCoy property. -/
theorem _root_.RingEquiv.isLeftMcCoy {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S)
    (h : IsLeftMcCoy R) : IsLeftMcCoy S := e.isLeftMcCoy_iff.mp h

/-- Ring isomorphisms preserve and reflect the two-sided McCoy property. -/
theorem _root_.RingEquiv.isMcCoy_iff {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S) :
    IsMcCoy R ↔ IsMcCoy S := by
  rw [isMcCoy_iff_left_and_right, isMcCoy_iff_left_and_right, e.isLeftMcCoy_iff,
    e.isRightMcCoy_iff]

/-- Ring isomorphisms preserve the two-sided McCoy property. -/
theorem _root_.RingEquiv.isMcCoy {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S)
    (h : IsMcCoy R) : IsMcCoy S := e.isMcCoy_iff.mp h
end NonUnitalMcCoyAPI

section PolynomialMcCoy
variable {R : Type*} [Semiring R]

private theorem poly_of_finsupp_ne_zero_iff {u : ℕ →₀ R} :
    (AddMonoidAlgebra.ofCoeff u : R[X]) ≠ 0 ↔ u ≠ 0 :=
  ⟨fun h h0 ↦ h (by simp [h0]),
   fun h h0 ↦ h (Finsupp.ext fun n ↦ by
      simpa only [AddMonoidAlgebra.coeff_ofCoeff, coeff_zero, FunLike.coe_zero, Pi.zero_apply] using
        congrArg (fun p : R[X] ↦ p.coeff n) h0)⟩

private theorem toFinsupp_coeff_ne_zero_iff {f : R[X]} : f.coeff ≠ 0 ↔ f ≠ 0 :=
  ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h (AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
    simpa only [FunLike.coe_zero, Pi.zero_apply, coeff_zero] using
      DFunLike.congr_fun h0 n)⟩

private theorem mul_eq_zero_iff_cauchy_finsupp {f g : R[X]} :
    f * g = 0 ↔
      ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f.coeff p.1 * g.coeff p.2 = 0 := by
  simp only [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, coeff_mul, coeff_zero]

private theorem ofFinsupp_mul_eq_zero {f g : ℕ →₀ R}
    (hfg : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) :
    (AddMonoidAlgebra.ofCoeff f : R[X]) * AddMonoidAlgebra.ofCoeff g = 0 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    simpa only [coeff_mul, coeff_zero, AddMonoidAlgebra.coeff_ofCoeff] using hfg k

/-- Over a unital semiring `R`, `Ring.IsRightMcCoy R` holds iff every zero product `f * g = 0` of
nonzero `f, g : R[X]` admits `r ≠ 0` with `∀ n, f.coeff n * r = 0`. -/
theorem isRightMcCoy_iff_polynomial :
    IsRightMcCoy R ↔
      ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, f.coeff n * r = 0 := by
  refine ⟨fun h f g hf hg hfg ↦ ?_, fun h f g hf hg hfg ↦ ?_⟩
  · obtain ⟨r, hr0, hr⟩ := h f.coeff g.coeff
      (toFinsupp_coeff_ne_zero_iff.mpr hf) (toFinsupp_coeff_ne_zero_iff.mpr hg)
      (mul_eq_zero_iff_cauchy_finsupp.mp hfg)
    exact ⟨r, hr0, hr⟩
  · obtain ⟨r, hr0, hr⟩ := h _ _ (poly_of_finsupp_ne_zero_iff.mpr hf)
      (poly_of_finsupp_ne_zero_iff.mpr hg) (ofFinsupp_mul_eq_zero hfg)
    exact ⟨r, hr0, fun n ↦ by simpa only [AddMonoidAlgebra.coeff_ofCoeff] using hr n⟩

/-- Over a unital semiring `R`, `Ring.IsLeftMcCoy R` holds iff every zero product `f * g = 0` of
nonzero `f, g : R[X]` admits `r ≠ 0` with `∀ n, r * g.coeff n = 0`. -/
theorem isLeftMcCoy_iff_polynomial :
    IsLeftMcCoy R ↔
      ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, r * g.coeff n = 0 := by
  refine ⟨fun h f g hf hg hfg ↦ ?_, fun h f g hf hg hfg ↦ ?_⟩
  · obtain ⟨r, hr0, hr⟩ := h f.coeff g.coeff
      (toFinsupp_coeff_ne_zero_iff.mpr hf) (toFinsupp_coeff_ne_zero_iff.mpr hg)
      (mul_eq_zero_iff_cauchy_finsupp.mp hfg)
    exact ⟨r, hr0, hr⟩
  · obtain ⟨r, hr0, hr⟩ := h _ _ (poly_of_finsupp_ne_zero_iff.mpr hf)
      (poly_of_finsupp_ne_zero_iff.mpr hg) (ofFinsupp_mul_eq_zero hfg)
    exact ⟨r, hr0, fun n ↦ by simpa only [AddMonoidAlgebra.coeff_ofCoeff] using hr n⟩

/-- Polynomial characterization of `Ring.IsMcCoy` over a unital semiring `R`. -/
theorem isMcCoy_iff_polynomial :
    IsMcCoy R ↔
      (∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, r * g.coeff n = 0) ∧
      (∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ ∀ n : ℕ, f.coeff n * r = 0) := by
  rw [isMcCoy_iff_left_and_right, isLeftMcCoy_iff_polynomial, isRightMcCoy_iff_polynomial]

/-- Constant-polynomial multiplication form of `Ring.IsRightMcCoy` over a unital semiring `R`. -/
theorem isRightMcCoy_iff_polynomial_mul_C :
    IsRightMcCoy R ↔
      ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ f * C r = 0 := by
  rw [isRightMcCoy_iff_polynomial]
  simp only [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, coeff_mul_C, coeff_zero]

/-- Constant-polynomial multiplication form of `Ring.IsLeftMcCoy` over a unital semiring `R`. -/
theorem isLeftMcCoy_iff_polynomial_C_mul :
    IsLeftMcCoy R ↔
      ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ C r * g = 0 := by
  rw [isLeftMcCoy_iff_polynomial]
  simp only [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, coeff_C_mul, coeff_zero]
end PolynomialMcCoy

/-! ### 2. Hierarchy Theorems: Reversible, Commutative, Armendariz, and Reduced Rings -/

section McCoyHierarchy

private theorem isRightMcCoy_reversible_aux {R : Type*} [NonUnitalSemiring R]
    [Ring.IsReversible R] :
    ∀ (N : ℕ) (f g : ℕ →₀ R), f.support.card + g.support.card = N → g ≠ 0 →
      (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
      ∃ r : R, r ≠ 0 ∧ (∀ i : ℕ, f i * r = 0) ∧
        (∀ x : R, (∀ j : ℕ, x * g j = 0) → x * r = 0) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f g hN hg hfg
    by_cases hf : f = 0
    · obtain ⟨j, hj⟩ : ∃ j, g j ≠ 0 := by
        by_contra h; push Not at h; exact hg (Finsupp.ext h)
      exact ⟨g j, hj, fun i ↦ by simp [hf], fun x hx ↦ hx j⟩
    · have hf_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
      have hg_ne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
      let m : ℕ := f.support.max' hf_ne
      let n : ℕ := g.support.max' hg_ne
      have hfmgn : f m * g n = 0 := by
        have hk := hfg (m + n)
        rw [Finset.sum_eq_single (m, n)] at hk
        · exact hk
        · intro p hp hne
          have hsum : p.1 + p.2 = m + n := Finset.mem_antidiagonal.mp hp
          rcases lt_trichotomy p.1 m with hlt | heq | hgt
          · have hgp : g p.2 = 0 := by
              by_contra hnz
              have := Finset.le_max' g.support p.2 (Finsupp.mem_support_iff.mpr hnz); omega
            rw [hgp, mul_zero]
          · exfalso; apply hne; ext <;> omega
          · have hfp : f p.1 = 0 := by
              by_contra hnz
              have := Finset.le_max' f.support p.1 (Finsupp.mem_support_iff.mpr hnz); omega
            rw [hfp, zero_mul]
        · exact fun hmem ↦
            absurd (Finset.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) hmem
      have hgnfm : g n * f m = 0 := Ring.IsReversible.mul_zero_comm hfmgn
      let g' : ℕ →₀ R := g.mapRange (· * f m) (zero_mul _)
      by_cases hg' : g' = 0
      · have hfm_g : ∀ j : ℕ, f m * g j = 0 := fun j ↦
          Ring.IsReversible.mul_zero_comm (by simpa [g'] using DFunLike.congr_fun hg' j)
        let f' : ℕ →₀ R := f.erase m
        have hf'_card : f'.support.card < f.support.card := by
          rw [Finsupp.support_erase]; exact Finset.card_erase_lt_of_mem (Finset.max'_mem _ hf_ne)
        have hfg' : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f' p.1 * g p.2 = 0 := fun k ↦ by
          rw [← hfg k]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hpm : p.1 = m
          · rw [hpm, Finsupp.erase_same, zero_mul, hfm_g p.2]
          · rw [Finsupp.erase_ne hpm]
        obtain ⟨r, hr0, hfr, hgr⟩ :=
          ih (f'.support.card + g.support.card) (by omega) f' g rfl hg hfg'
        refine ⟨r, hr0, fun i ↦ ?_, hgr⟩
        by_cases him : i = m
        · rw [him]; exact hgr (f m) hfm_g
        · simpa only [f', Finsupp.erase_ne him] using hfr i
      · have hg'_sub : g'.support ⊆ g.support.erase n := fun j hj ↦ by
          have hj_ne : g j * f m ≠ 0 := by simpa [g'] using Finsupp.mem_support_iff.mp hj
          exact Finset.mem_erase.mpr ⟨fun hjn ↦ hj_ne (hjn ▸ hgnfm),
            Finsupp.mem_support_iff.mpr fun hgj ↦ hj_ne (by rw [hgj, zero_mul])⟩
        have hg'_card : g'.support.card < g.support.card :=
          (Finset.card_le_card hg'_sub).trans_lt
            (Finset.card_erase_lt_of_mem (Finset.max'_mem _ hg_ne))
        have hfg' : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g' p.2 = 0 := fun k ↦ by
          calc ∑ p ∈ Finset.antidiagonal k, f p.1 * g' p.2
              = ∑ p ∈ Finset.antidiagonal k, (f p.1 * g p.2) * f m :=
                Finset.sum_congr rfl fun p _ ↦ by simp [g', mul_assoc]
            _ = (∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) * f m := (Finset.sum_mul ..).symm
            _ = 0 := by rw [hfg k, zero_mul]
        obtain ⟨r, hr0, hfr, hgr'⟩ :=
          ih (f.support.card + g'.support.card) (by omega) f g' rfl hg' hfg'
        refine ⟨r, hr0, hfr, fun x hx ↦ hgr' x fun j ↦ ?_⟩
        simp only [g', Finsupp.mapRange_apply, ← mul_assoc, hx j, zero_mul]

/-- **Nielsen's Theorem (2006, right McCoy)**: every reversible associative nonunital semiring (in
particular, every reversible ring) is right McCoy. -/
theorem IsReversible.isRightMcCoy {R : Type*} [NonUnitalSemiring R] [Ring.IsReversible R] :
    IsRightMcCoy R := fun f g _ hg hfg ↦ by
  obtain ⟨r, hr0, hfr, _⟩ := isRightMcCoy_reversible_aux (f.support.card + g.support.card) f g rfl
    hg hfg
  exact ⟨r, hr0, hfr⟩

/-- **Nielsen's Theorem (2006, left McCoy)**: every reversible associative nonunital semiring (in
particular, every reversible ring) is left McCoy. -/
theorem IsReversible.isLeftMcCoy {R : Type*} [NonUnitalSemiring R] [Ring.IsReversible R] :
    IsLeftMcCoy R := by
  have : Ring.IsReversible Rᵐᵒᵖ := ⟨fun {a b} hab ↦ by
    have h1 : b.unop * a.unop = 0 := op_eq_zero_iff.mp <| by
      simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using hab
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b, ← MulOpposite.op_mul,
      Ring.IsReversible.mul_zero_comm h1, MulOpposite.op_zero]⟩
  exact isLeftMcCoy_iff_isRightMcCoy_mop.mpr IsReversible.isRightMcCoy

/-- **Nielsen's Theorem (2006)**: every reversible associative nonunital semiring (in particular,
every reversible ring) is two-sided McCoy. -/
theorem IsReversible.isMcCoy {R : Type*} [NonUnitalSemiring R] [Ring.IsReversible R] : IsMcCoy R :=
  ⟨IsReversible.isLeftMcCoy, IsReversible.isRightMcCoy⟩

/-- **McCoy's Theorem (1942, right form)**: every commutative nonunital semiring is right McCoy. -/
theorem IsRightMcCoy.of_nonUnitalCommSemiring {R : Type*} [NonUnitalCommSemiring R] :
    IsRightMcCoy R := IsReversible.isRightMcCoy

/-- **McCoy's Theorem (1942, left form)**: every commutative nonunital semiring is left McCoy. -/
theorem IsLeftMcCoy.of_nonUnitalCommSemiring {R : Type*} [NonUnitalCommSemiring R] :
    IsLeftMcCoy R := IsReversible.isLeftMcCoy

/-- **McCoy's Theorem (1942)**: every commutative nonunital semiring is McCoy. -/
theorem IsMcCoy.of_nonUnitalCommSemiring {R : Type*} [NonUnitalCommSemiring R] : IsMcCoy R :=
  IsReversible.isMcCoy

/-- **McCoy's Theorem (1942, commutative ring specialization)**: every commutative ring is McCoy. -/
theorem IsMcCoy.of_commRing {R : Type*} [CommRing R] : IsMcCoy R :=
  IsMcCoy.of_nonUnitalCommSemiring

/-- Every Armendariz unital semiring is right McCoy. -/
theorem IsArmendariz.isRightMcCoy {R : Type*} [Semiring R] [Ring.IsArmendariz R] :
    IsRightMcCoy R :=
  isRightMcCoy_iff_polynomial.mpr fun f g _ hg hfg ↦ by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, g.coeff j ≠ 0 := by
      by_contra h; push Not at h
      exact hg (AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦ by simp [h j])
    exact ⟨g.coeff j, hj, fun i ↦ Ring.IsArmendariz.coeff_mul_eq_zero hfg i j⟩

/-- Every Armendariz unital semiring is left McCoy. -/
theorem IsArmendariz.isLeftMcCoy {R : Type*} [Semiring R] [Ring.IsArmendariz R] : IsLeftMcCoy R :=
  isLeftMcCoy_iff_polynomial.mpr fun f g hf _ hfg ↦ by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, f.coeff i ≠ 0 := by
      by_contra h; push Not at h
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ by simp [h i])
    exact ⟨f.coeff i, hi, fun j ↦ Ring.IsArmendariz.coeff_mul_eq_zero hfg i j⟩

/-- Every Armendariz unital semiring is two-sided McCoy. -/
theorem IsArmendariz.isMcCoy {R : Type*} [Semiring R] [Ring.IsArmendariz R] : IsMcCoy R :=
  ⟨IsArmendariz.isLeftMcCoy, IsArmendariz.isRightMcCoy⟩

/-- Every reduced unital semiring is McCoy (via `Ring.isArmendariz_of_isReduced`). -/
theorem IsMcCoy.of_isReduced {R : Type*} [Semiring R] [IsReduced R] : IsMcCoy R := by
  have := Ring.isArmendariz_of_isReduced R; exact IsArmendariz.isMcCoy
end McCoyHierarchy

/-! ### 3. Central Armendariz Semirings and Rings -/

section CentralArmendariz
variable (R : Type*) [NonUnitalSemiring R]

/-- A nonunital associative semiring `R` is *central Armendariz* if whenever two finitely supported
sequences `f, g : ℕ →₀ R` have vanishing Cauchy product, every pairwise coefficient product
`f i * g j` lies in `Set.center R`. -/
def IsCentralArmendariz : Prop :=
  ∀ f g : ℕ →₀ R, (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
    ∀ i j : ℕ, f i * g j ∈ Set.center R

/-- Definitional unfolding of `Ring.IsCentralArmendariz`. -/
theorem isCentralArmendariz_def :
    IsCentralArmendariz R =
      (∀ f g : ℕ →₀ R, (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
        ∀ i j : ℕ, f i * g j ∈ Set.center R) := rfl
end CentralArmendariz

section CentralArmendarizAPI
variable {R : Type*} [NonUnitalSemiring R]

/-- Unfolding equivalence for `Ring.IsCentralArmendariz`. -/
@[simp, grind =] theorem isCentralArmendariz_iff :
    IsCentralArmendariz R ↔
      ∀ f g : ℕ →₀ R, (∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0) →
        ∀ i j : ℕ, f i * g j ∈ Set.center R := Iff.rfl

/-- Every subsingleton nonunital semiring is central Armendariz. -/
theorem IsCentralArmendariz.of_subsingleton [Subsingleton R] : IsCentralArmendariz R :=
  fun _ _ _ _ _ ↦ Semigroup.mem_center_iff.mpr fun _ ↦ Subsingleton.elim _ _

/-- Every commutative nonunital semiring is central Armendariz. -/
theorem IsCentralArmendariz.of_nonUnitalCommSemiring {S : Type*} [NonUnitalCommSemiring S] :
    IsCentralArmendariz S :=
  fun _ _ _ _ _ ↦ Semigroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _

private theorem isCentralArmendariz_of_ringEquiv {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S)
    (h : IsCentralArmendariz R) : IsCentralArmendariz S := by
  intro F G hFG i j
  let f : ℕ →₀ R := F.mapRange e.symm (map_zero e.symm)
  let g : ℕ →₀ R := G.mapRange e.symm (map_zero e.symm)
  have hfg : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0 := fun k ↦ by
    simpa only [map_sum, map_mul, map_zero, f, g, Finsupp.mapRange_apply] using
      congrArg e.symm (hFG k)
  refine Semigroup.mem_center_iff.mpr fun s ↦ ?_
  simpa only [map_mul, f, g, Finsupp.mapRange_apply, e.apply_symm_apply] using
    congrArg e (Semigroup.mem_center_iff.mp (h f g hfg i j) (e.symm s))

/-- Ring isomorphisms preserve and reflect the central Armendariz property. -/
theorem _root_.RingEquiv.isCentralArmendariz_iff {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S) :
    IsCentralArmendariz R ↔ IsCentralArmendariz S :=
  ⟨isCentralArmendariz_of_ringEquiv e, isCentralArmendariz_of_ringEquiv e.symm⟩

/-- Ring isomorphisms preserve the central Armendariz property. -/
theorem _root_.RingEquiv.isCentralArmendariz {S : Type*} [NonUnitalSemiring S] (e : R ≃+* S)
    (h : IsCentralArmendariz R) : IsCentralArmendariz S := e.isCentralArmendariz_iff.mp h

private theorem mem_center_mop_iff {x : R} :
    MulOpposite.op x ∈ Set.center Rᵐᵒᵖ ↔ x ∈ Set.center R := by
  simp only [Semigroup.mem_center_iff]
  refine ⟨fun h r ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [← MulOpposite.op_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op r))).symm
  · rw [← MulOpposite.op_unop y, ← MulOpposite.op_mul, ← MulOpposite.op_mul, h y.unop]

private theorem isCentralArmendariz_mop_of (h : IsCentralArmendariz R) :
    IsCentralArmendariz Rᵐᵒᵖ := by
  intro F G hFG i j
  let f : ℕ →₀ R := G.mapRange MulOpposite.unop MulOpposite.unop_zero
  let g : ℕ →₀ R := F.mapRange MulOpposite.unop MulOpposite.unop_zero
  have hf_map : f.mapRange MulOpposite.op MulOpposite.op_zero = G := by ext n; simp [f]
  have hg_map : g.mapRange MulOpposite.op MulOpposite.op_zero = F := by ext n; simp [g]
  have hfg : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 = 0 :=
    cauchy_mulOpposite_iff.mp (by simpa only [hf_map, hg_map] using hFG)
  rw [show F i * G j = MulOpposite.op (f j * g i) by simp [f, g]]
  exact mem_center_mop_iff.mpr (h f g hfg j i)

/-- **Opposite Duality**: `Rᵐᵒᵖ` is central Armendariz iff `R` is central Armendariz. -/
theorem isCentralArmendariz_mop_iff : IsCentralArmendariz Rᵐᵒᵖ ↔ IsCentralArmendariz R :=
  ⟨fun h ↦ (RingEquiv.opOp R).symm.isCentralArmendariz (isCentralArmendariz_mop_of h),
    isCentralArmendariz_mop_of⟩

/-- Over a unital semiring `S`, `Ring.IsCentralArmendariz S` holds iff `f * g = 0` in `S[X]`
forces `f.coeff i * g.coeff j ∈ Set.center S` for all `i j : ℕ`. -/
theorem isCentralArmendariz_iff_polynomial {S : Type*} [Semiring S] :
    IsCentralArmendariz S ↔
      ∀ f g : S[X], f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j ∈ Set.center S := by
  refine ⟨fun h f g hfg i j ↦ ?_, fun h f g hfg i j ↦ ?_⟩
  · exact h f.coeff g.coeff (mul_eq_zero_iff_cauchy_finsupp.mp hfg) i j
  · simpa only [AddMonoidAlgebra.coeff_ofCoeff] using
      h _ _ (ofFinsupp_mul_eq_zero hfg) i j

/-- Every Armendariz unital semiring is central Armendariz. -/
theorem IsArmendariz.isCentralArmendariz {S : Type*} [Semiring S] [Ring.IsArmendariz S] :
    IsCentralArmendariz S :=
  isCentralArmendariz_iff_polynomial.mpr fun _ _ hfg i j ↦ by
    rw [Ring.IsArmendariz.coeff_mul_eq_zero hfg i j]; exact Set.zero_mem_center
end CentralArmendarizAPI
end Ring

/-! ### 4. Kronecker Substitution, Center Lemmas, and Polynomial Permanence -/

namespace Polynomial

private theorem linear_poly_mul_add_sub {R : Type*} [Ring R] (a b c d : R) :
    (C a + C c * X) * (C b - C d * X) =
      C (a * b) + C (c * b - a * d) * X - C (c * d) * X ^ 2 := by
  rw [add_mul, mul_sub, mul_sub, ← C_mul, mul_assoc (C c) X (C b), X_mul_C,
    ← mul_assoc (C c) (C b) X, ← C_mul, ← mul_assoc (C a) (C d) X, ← C_mul,
    mul_assoc (C c) X (C d * X), ← mul_assoc X (C d) X, X_mul_C, mul_assoc (C d) X X,
    ← mul_assoc (C c) (C d) (X * X), ← C_mul, ← sq, map_sub, sub_mul]
  abel

/-- Linear-polynomial orthogonality identity: in any associative ring `R`, if `a * b = 0`,
`c * b = a * c`, and `c * c = 0`, then `(C a + C c * X) * (C b - C c * X) = 0`. -/
theorem C_add_C_mul_X_mul_C_sub_C_mul_X_eq_zero {R : Type*} [Ring R] {a b c : R}
    (hab : a * b = 0) (hcb : c * b = a * c) (hcc : c * c = 0) :
    (C a + C c * X) * (C b - C c * X) = 0 := by
  rw [linear_poly_mul_add_sub, hab, hcb, sub_self, hcc, C_0, zero_mul, zero_mul, add_zero,
    sub_zero]

section KroneckerAndCenter
variable {R : Type*} [Semiring R]

/-- The **Kronecker evaluation** ring homomorphism `R[X][X] →+* R[X]` sending the outer
indeterminate to `X ^ B`. -/
noncomputable def kroneckerEval (B : ℕ) : R[X][X] →+* R[X] :=
  Polynomial.eval₂RingHom' (RingHom.id R[X]) (Polynomial.X ^ B) fun p ↦
    (Polynomial.commute_X_pow p B).symm

/-- Definitional unfolding of `Polynomial.kroneckerEval`. -/
theorem kroneckerEval_def (B : ℕ) :
    kroneckerEval (R := R) B =
      Polynomial.eval₂RingHom' (RingHom.id R[X]) (Polynomial.X ^ B) fun p ↦
        (Polynomial.commute_X_pow p B).symm := rfl

/-- `kroneckerEval B` acts as the identity on constant polynomials `C p : R[X][X]`. -/
@[simp, grind =] theorem kroneckerEval_C (B : ℕ) (p : R[X]) : kroneckerEval B (C p) = p := by
  rw [kroneckerEval_def, eval₂RingHom'_apply, eval₂_C, RingHom.id_apply]

/-- `kroneckerEval B` maps the outer indeterminate `X : R[X][X]` to `X ^ B : R[X]`. -/
@[simp, grind =] theorem kroneckerEval_X (B : ℕ) : kroneckerEval (R := R) B X = X ^ B := by
  rw [kroneckerEval_def, eval₂RingHom'_apply, eval₂_X]

private theorem kroneckerEval_coeff_off {B : ℕ} {F : R[X][X]}
    (hB : ∀ j ∈ F.support, (F.coeff j).natDegree < B) {j k p : ℕ} (hp : p < B)
    (hj : j ∈ F.support) (hjk : j ≠ k) :
    (F.coeff j * (X ^ B) ^ j).coeff (k * B + p) = 0 := by
  rw [← pow_mul, Nat.mul_comm B j, coeff_mul_X_pow']
  split_ifs with hle
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · refine coeff_eq_zero_of_natDegree_lt ((hB j hj).trans_le ?_)
      have h1 : (j + 1) * B ≤ k * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · exfalso
      have h1 : (k + 1) * B ≤ j * B := Nat.mul_le_mul_right B hgt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · rfl

/-- **Kronecker Coefficient Extraction**: if every nonzero coefficient polynomial of `F : R[X][X]`
has `natDegree < B`, then `(kroneckerEval B F).coeff (k * B + p) = (F.coeff k).coeff p` for all
`k : ℕ` and `p < B`. -/
theorem kroneckerEval_coeff {F : R[X][X]} {B k p : ℕ}
    (hB : ∀ j ∈ F.support, (F.coeff j).natDegree < B) (hp : p < B) :
    (kroneckerEval B F).coeff (k * B + p) = (F.coeff k).coeff p := by
  rw [kroneckerEval_def, eval₂RingHom'_apply, eval₂_eq_sum, coeff_sum, sum_def]
  simp only [RingHom.id_apply]
  by_cases hk : k ∈ F.support
  · rw [Finset.sum_eq_single k]
    · rw [← pow_mul, Nat.mul_comm B k, coeff_mul_X_pow']
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro j hj hjk; exact kroneckerEval_coeff_off hB hp hj hjk
    · intro hnk; exact absurd hk hnk
  · rw [notMem_support_iff.mp hk, coeff_zero]
    exact Finset.sum_eq_zero fun j hj ↦ kroneckerEval_coeff_off hB hp hj fun h ↦ hk (h ▸ hj)

/-- **Kronecker Nonvanishing**: if `F ≠ 0` and every nonzero coefficient polynomial of `F : R[X][X]`
has `natDegree < B`, then `kroneckerEval B F ≠ 0`. -/
theorem kroneckerEval_ne_zero {F : R[X][X]} {B : ℕ} (hF : F ≠ 0)
    (hB : ∀ j ∈ F.support, (F.coeff j).natDegree < B) : kroneckerEval B F ≠ 0 := by
  obtain ⟨k, hk⟩ : F.support.Nonempty := Polynomial.support_nonempty.mpr hF
  have hFk : F.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  intro hzero
  have hEq := congrArg (fun q : R[X] ↦ q.coeff (k * B + (F.coeff k).natDegree)) hzero
  rw [kroneckerEval_coeff hB (hB k hk), coeff_zero] at hEq
  exact Polynomial.leadingCoeff_ne_zero.mpr hFk hEq

/-- A polynomial `p : R[X]` belongs to `Set.center R[X]` iff every coefficient belongs to
`Set.center R`. -/
theorem mem_center_iff {p : R[X]} : p ∈ Set.center R[X] ↔ ∀ n : ℕ, p.coeff n ∈ Set.center R := by
  simp only [Semigroup.mem_center_iff]
  refine ⟨fun hp n r ↦ ?_, fun hp q ↦ ?_⟩
  · simpa only [coeff_C_mul, coeff_mul_C] using congrArg (fun f : R[X] ↦ f.coeff n) (hp (C r))
  · ext k; rw [coeff_mul, coeff_mul]
    calc ∑ x ∈ Finset.antidiagonal k, q.coeff x.1 * p.coeff x.2
        = ∑ x ∈ Finset.antidiagonal k, p.coeff x.2 * q.coeff x.1 :=
          Finset.sum_congr rfl fun x _ ↦ hp x.2 (q.coeff x.1)
      _ = ∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2 :=
          Finset.Nat.sum_antidiagonal_swap (f := fun x : ℕ × ℕ ↦ p.coeff x.1 * q.coeff x.2)

/-- `p * C r ∈ Set.center R[X]` iff `p.coeff n * r ∈ Set.center R` for all `n : ℕ`. -/
theorem mul_C_mem_center_iff {p : R[X]} {r : R} :
    p * C r ∈ Set.center R[X] ↔ ∀ n : ℕ, p.coeff n * r ∈ Set.center R := by
  simp only [mem_center_iff, coeff_mul_C]

/-- `C r * p ∈ Set.center R[X]` iff `r * p.coeff n ∈ Set.center R` for all `n : ℕ`. -/
theorem C_mul_mem_center_iff {r : R} {p : R[X]} :
    C r * p ∈ Set.center R[X] ↔ ∀ n : ℕ, r * p.coeff n ∈ Set.center R := by
  simp only [mem_center_iff, coeff_C_mul]

private noncomputable def kroneckerBound (F G : R[X][X]) : ℕ :=
  max (F.support.sup fun i ↦ (F.coeff i).natDegree)
      (G.support.sup fun j ↦ (G.coeff j).natDegree) + 1

private theorem natDegree_coeff_lt_kroneckerBound (F G : R[X][X]) :
    (∀ i, (F.coeff i).natDegree < kroneckerBound F G) ∧
      (∀ j, (G.coeff j).natDegree < kroneckerBound F G) := by
  have hle : ∀ (H : R[X][X]) (k : ℕ),
      (H.coeff k).natDegree ≤ H.support.sup fun i ↦ (H.coeff i).natDegree := fun H k ↦ by
    by_cases hk : k ∈ H.support
    · exact Finset.le_sup (f := fun i ↦ (H.coeff i).natDegree) hk
    · rw [notMem_support_iff.mp hk, natDegree_zero]; exact Nat.zero_le _
  exact ⟨fun i ↦ Nat.lt_succ_of_le ((hle F i).trans (le_max_left _ _)),
    fun j ↦ Nat.lt_succ_of_le ((hle G j).trans (le_max_right _ _))⟩

/-- **Lei–Chen–Ying Polynomial Permanence (right McCoy)**: `R[X]` is right McCoy iff `R` is right
McCoy. -/
theorem isRightMcCoy_iff : Ring.IsRightMcCoy R[X] ↔ Ring.IsRightMcCoy R := by
  rw [Ring.isRightMcCoy_iff_polynomial, Ring.isRightMcCoy_iff_polynomial]
  refine ⟨fun hRX f g hf hg hfg ↦ ?_, fun hR F G hF hG hFG ↦ ?_⟩
  · have hF : f.map (C : R →+* R[X]) ≠ 0 :=
      fun h0 ↦ hf <| Polynomial.map_injective C C_injective (by simpa using h0)
    have hG : g.map (C : R →+* R[X]) ≠ 0 :=
      fun h0 ↦ hg <| Polynomial.map_injective C C_injective (by simpa using h0)
    obtain ⟨q, hq0, hq⟩ := hRX _ _ hF hG (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q.coeff m ≠ 0 := by
      by_contra h; push Not at h
      exact hq0 (AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by simp [h m])
    exact ⟨q.coeff m, hm, fun n ↦ by
      simpa only [coeff_map, coeff_C_mul, coeff_zero] using
        congrArg (fun p : R[X] ↦ p.coeff m) (hq n)⟩
  · obtain ⟨hFB, hGB⟩ := natDegree_coeff_lt_kroneckerBound F G
    obtain ⟨r, hr0, hr⟩ := hR (kroneckerEval (kroneckerBound F G) F)
      (kroneckerEval (kroneckerBound F G) G) (kroneckerEval_ne_zero hF fun i _ ↦ hFB i)
      (kroneckerEval_ne_zero hG fun j _ ↦ hGB j) (by rw [← map_mul, hFG, map_zero])
    refine ⟨C r, C_ne_zero.mpr hr0, fun k ↦ ?_⟩
    ext p; rw [coeff_mul_C, coeff_zero]
    by_cases hp : p < kroneckerBound F G
    · rw [← kroneckerEval_coeff (fun i _ ↦ hFB i) hp]; exact hr (k * kroneckerBound F G + p)
    · rw [coeff_eq_zero_of_natDegree_lt ((hFB k).trans_le (not_lt.mp hp)), zero_mul]

/-- **Lei–Chen–Ying Polynomial Permanence (left McCoy)**: `R[X]` is left McCoy iff `R` is left
McCoy. -/
theorem isLeftMcCoy_iff : Ring.IsLeftMcCoy R[X] ↔ Ring.IsLeftMcCoy R := by
  rw [Ring.isLeftMcCoy_iff_isRightMcCoy_mop, Ring.isLeftMcCoy_iff_isRightMcCoy_mop,
    (Polynomial.opRingEquiv R).isRightMcCoy_iff, isRightMcCoy_iff]

/-- **Lei–Chen–Ying Polynomial Permanence (McCoy)**: `R[X]` is McCoy iff `R` is McCoy. -/
theorem isMcCoy_iff : Ring.IsMcCoy R[X] ↔ Ring.IsMcCoy R := by
  rw [Ring.isMcCoy_iff_left_and_right, Ring.isMcCoy_iff_left_and_right, isLeftMcCoy_iff,
    isRightMcCoy_iff]

/-- **Polynomial Permanence for Central Armendariz Semirings**: `R[X]` is central Armendariz iff
`R` is central Armendariz. -/
theorem isCentralArmendariz_iff : Ring.IsCentralArmendariz R[X] ↔ Ring.IsCentralArmendariz R := by
  rw [Ring.isCentralArmendariz_iff_polynomial, Ring.isCentralArmendariz_iff_polynomial]
  refine ⟨fun hRX f g hfg i j ↦ ?_, fun hR F G hFG i j ↦ ?_⟩
  · have hFG : f.map (C : R →+* R[X]) * g.map (C : R →+* R[X]) = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    simpa only [coeff_map, ← C_mul, coeff_C_zero] using mem_center_iff.mp (hRX _ _ hFG i j) 0
  · obtain ⟨hFB, hGB⟩ := natDegree_coeff_lt_kroneckerBound F G
    have hfg : kroneckerEval (kroneckerBound F G) F * kroneckerEval (kroneckerBound F G) G = 0 := by
      rw [← map_mul, hFG, map_zero]
    refine mem_center_iff.mpr fun n ↦ ?_; rw [coeff_mul]
    refine Subsemiring.sum_mem (Subsemiring.center R) fun x _ ↦ ?_
    change (F.coeff i).coeff x.1 * (G.coeff j).coeff x.2 ∈ Set.center R
    by_cases hx1 : x.1 < kroneckerBound F G
    · by_cases hx2 : x.2 < kroneckerBound F G
      · rw [← kroneckerEval_coeff (fun u _ ↦ hFB u) hx1,
          ← kroneckerEval_coeff (fun v _ ↦ hGB v) hx2]
        exact hR _ _ hfg (i * kroneckerBound F G + x.1) (j * kroneckerBound F G + x.2)
      · rw [coeff_eq_zero_of_natDegree_lt ((hGB j).trans_le (not_lt.mp hx2)), mul_zero]
        exact Set.zero_mem_center
    · rw [coeff_eq_zero_of_natDegree_lt ((hFB i).trans_le (not_lt.mp hx1)), zero_mul]
      exact Set.zero_mem_center
end KroneckerAndCenter
end Polynomial

namespace Ring
/-- **Abelianity of Central Armendariz Rings**: every central Armendariz associative unital ring
`R` is abelian (`Ring.IsIdempotentCentral R`). -/
theorem IsCentralArmendariz.isIdempotentCentral {R : Type*} [Ring R]
    (h : IsCentralArmendariz R) : Ring.IsIdempotentCentral R := by
  refine Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero.mpr fun e r he ↦ ?_
  let w : R := e * r * (1 - e)
  have hew : e * w = w := by simp only [w, ← mul_assoc, he.eq]
  have hw1e : w * (1 - e) = w := by simp only [w, mul_assoc, he.one_sub.eq]
  have hww : w * w = 0 := by
    calc w * w = e * r * ((1 - e) * e) * r * (1 - e) := by simp only [w, mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  have hfg : (C e + C w * X) * (C (1 - e) - C w * X) = 0 :=
    Polynomial.C_add_C_mul_X_mul_C_sub_C_mul_X_eq_zero he.mul_one_sub_self (hw1e.trans hew.symm) hww
  have hw_cent : w ∈ Set.center R := by
    have h10 := (isCentralArmendariz_iff_polynomial.mp h) _ _ hfg 1 0
    simpa [hw1e] using h10
  calc w = e * w := hew.symm
    _ = w * e := Semigroup.mem_center_iff.mp hw_cent e
    _ = e * r * ((1 - e) * e) := by simp only [w, mul_assoc]
    _ = 0 := by rw [he.one_sub_mul_self, mul_zero]
end Ring

/-! ### 5. Central Idempotent Peirce Product Decompositions -/

namespace IsIdempotentElem
section CentralPeirceProd
variable {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e) (hc : e ∈ Subring.center R)

/-- **Two-Factor Central Peirce Decomposition**: a central idempotent `e ∈ Subring.center R` splits
an associative ring `R` canonically as `he.Corner × he.one_sub.Corner` via
`x ↦ (he.compress x, he.one_sub.compress x)` with inverse `(a, b) ↦ a.1 + b.1`. -/
def ringEquivCornerProd : R ≃+* he.Corner × he.one_sub.Corner where
  toFun x := (he.compress x, he.one_sub.compress x)
  invFun p := p.1.val + p.2.val
  left_inv x := by
    have hce : x * e = e * x := Subring.mem_center_iff.mp hc x
    have hc1e : x * (1 - e) = (1 - e) * x :=
      Subring.mem_center_iff.mp (Subring.sub_mem _ (Subring.one_mem _) hc) x
    calc (he.compress x).val + (he.one_sub.compress x).val
        = e * (x * e) + (1 - e) * (x * (1 - e)) := by simp only [val_compress, mul_assoc]
      _ = (e * e) * x + ((1 - e) * (1 - e)) * x := by rw [hce, hc1e, mul_assoc, mul_assoc]
      _ = (e + (1 - e)) * x := by rw [he.eq, he.one_sub.eq, add_mul]
      _ = x := by rw [add_sub_cancel, one_mul]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have hb : e * p.2.val = 0 := by
        rw [← he.one_sub.mul_corner_val p.2, ← mul_assoc, he.mul_one_sub_self, zero_mul]
      simp only [val_compress, mul_add, he.mul_corner_val, he.corner_val_mul, hb, add_zero]
    · have ha : (1 - e) * p.1.val = 0 := by
        rw [← he.mul_corner_val p.1, ← mul_assoc, he.one_sub_mul_self, zero_mul]
      simp only [val_compress, mul_add, he.one_sub.mul_corner_val, he.one_sub.corner_val_mul, ha,
        zero_add]
  map_mul' x y := by
    have hmul : ∀ {u : R} (hu : IsIdempotentElem u), u ∈ Subring.center R →
        hu.compress (x * y) = hu.compress x * hu.compress y := fun {u} hu huc ↦ by
      apply Subtype.ext; simp only [val_compress, Corner.val_mul]
      have hcz (z : R) : u * z * u = u * z := by
        rw [mul_assoc, Subring.mem_center_iff.mp huc z, ← mul_assoc, hu.eq]
      rw [hcz, hcz, hcz]
      calc u * (x * y) = (u * u) * (x * y) := by rw [hu.eq]
        _ = u * (u * x) * y := by simp only [mul_assoc]
        _ = u * (x * u) * y := by rw [Subring.mem_center_iff.mp huc x]
        _ = (u * x) * (u * y) := by simp only [mul_assoc]
    exact Prod.ext (hmul he hc) (hmul he.one_sub (Subring.sub_mem _ (Subring.one_mem _) hc))
  map_add' x y := Prod.ext (he.compress_add x y) (he.one_sub.compress_add x y)

/-- Definitional evaluation formula for `IsIdempotentElem.ringEquivCornerProd`. -/
theorem ringEquivCornerProd_def (x : R) :
    he.ringEquivCornerProd hc x = (he.compress x, he.one_sub.compress x) := rfl

/-- First projection of `IsIdempotentElem.ringEquivCornerProd`. -/
@[simp, grind =] theorem ringEquivCornerProd_apply_fst (x : R) :
    (he.ringEquivCornerProd hc x).1 = he.compress x := rfl

/-- Second projection of `IsIdempotentElem.ringEquivCornerProd`. -/
@[simp, grind =] theorem ringEquivCornerProd_apply_snd (x : R) :
    (he.ringEquivCornerProd hc x).2 = he.one_sub.compress x := rfl

/-- Inverse evaluation formula for `IsIdempotentElem.ringEquivCornerProd`. -/
@[simp, grind =] theorem ringEquivCornerProd_symm_apply (p : he.Corner × he.one_sub.Corner) :
    (he.ringEquivCornerProd hc).symm p = p.1.val + p.2.val := rfl
end CentralPeirceProd
end IsIdempotentElem

namespace CompleteOrthogonalIdempotents
section CentralPeircePi
variable {R : Type*} [Ring R] {I : Type*} [Fintype I] {e : I → R}
  (he : CompleteOrthogonalIdempotents e) (hc : ∀ i, e i ∈ Subring.center R)

/-- **Finite Central Peirce Product Decomposition**: a finite complete orthogonal family of central
idempotents `e : I → R` splits `R` canonically as `∀ i, (he.idem i).Corner`. -/
def ringEquivPiCorner : R ≃+* ∀ i, (he.idem i).Corner :=
  he.ringEquivOfIsMulCentral fun i ↦ Semigroup.mem_center_iff.mpr (Subring.mem_center_iff.mp (hc i))

/-- Definitional identity for `CompleteOrthogonalIdempotents.ringEquivPiCorner`. -/
theorem ringEquivPiCorner_def :
    he.ringEquivPiCorner hc =
      he.ringEquivOfIsMulCentral fun i ↦
        Semigroup.mem_center_iff.mpr (Subring.mem_center_iff.mp (hc i)) := rfl

/-- Coordinate evaluation of `CompleteOrthogonalIdempotents.ringEquivPiCorner`. -/
@[simp, grind =] theorem ringEquivPiCorner_apply (x : R) (i : I) :
    he.ringEquivPiCorner hc x i = (he.idem i).compress x :=
  Subtype.ext ((he.idem i).val_compress x).symm

/-- Inverse evaluation of `CompleteOrthogonalIdempotents.ringEquivPiCorner`. -/
@[simp, grind =] theorem ringEquivPiCorner_symm_apply (f : ∀ i, (he.idem i).Corner) :
    (he.ringEquivPiCorner hc).symm f = ∑ i, (f i).val := rfl
end CentralPeircePi
end CompleteOrthogonalIdempotents

/-! ### 6. `[Nontrivial]` Positive and Negative Witnesses -/

namespace Ring
/-- `ℤ` is a `[Nontrivial]` right McCoy ring. -/
theorem isRightMcCoy_int : IsRightMcCoy ℤ := IsRightMcCoy.of_nonUnitalCommSemiring

/-- `ℤ` is a `[Nontrivial]` left McCoy ring. -/
theorem isLeftMcCoy_int : IsLeftMcCoy ℤ := IsLeftMcCoy.of_nonUnitalCommSemiring

/-- `ℤ` is a `[Nontrivial]` two-sided McCoy ring. -/
theorem isMcCoy_int : IsMcCoy ℤ := IsMcCoy.of_commRing

/-- `ℤ` is a `[Nontrivial]` central Armendariz ring. -/
theorem isCentralArmendariz_int : IsCentralArmendariz ℤ :=
  IsCentralArmendariz.of_nonUnitalCommSemiring
end Ring

namespace Matrix
section FinTwoUnits
variable {R : Type*} [Ring R]

private def eMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0

private theorem eMat_mul_eMat (i j k l : Fin 2) :
    (eMat (R := R) i j) * (eMat (R := R) k l) = if j = k then eMat i l else 0 := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    fin_cases r <;> fin_cases c <;> simp [eMat]

private theorem linear_add_ne_zero {a b : Matrix (Fin 2) (Fin 2) R} (ha : a ≠ 0) :
    C a + C b * X ≠ 0 := fun h0 ↦
  ha <| by simpa using congrArg (fun p : (Matrix (Fin 2) (Fin 2) R)[X] ↦ p.coeff 0) h0

private theorem linear_sub_ne_zero {a b : Matrix (Fin 2) (Fin 2) R} (ha : a ≠ 0) :
    C a - C b * X ≠ 0 := fun h0 ↦
  ha <| by simpa using congrArg (fun p : (Matrix (Fin 2) (Fin 2) R)[X] ↦ p.coeff 0) h0
end FinTwoUnits

section FinTwoCounterexamples
variable {R : Type*} [Ring R] [Nontrivial R]

private theorem eMat_ne_zero (i j : Fin 2) : (eMat (R := R) i j) ≠ 0 := fun h ↦ by
  have h1 := congrFun (congrFun h i) j; simp [eMat] at h1

/-- Over any nontrivial associative ring `R`, `Matrix (Fin 2) (Fin 2) R` is not right McCoy:
`(C E₀₀ + C E₀₁ * X) * (C E₁₀ - C E₀₀ * X) = 0`, yet no nonzero matrix right-annihilates both
`E₀₀` and `E₀₁`. -/
theorem not_isRightMcCoy_fin_two : ¬ Ring.IsRightMcCoy (Matrix (Fin 2) (Fin 2) R) := by
  rw [Ring.isRightMcCoy_iff_polynomial]; intro h
  let f : (Matrix (Fin 2) (Fin 2) R)[X] := C (eMat 0 0) + C (eMat 0 1) * X
  let g : (Matrix (Fin 2) (Fin 2) R)[X] := C (eMat 1 0) - C (eMat 0 0) * X
  have hfg : f * g = 0 := by
    dsimp only [f, g]
    rw [Polynomial.linear_poly_mul_add_sub, eMat_mul_eMat, eMat_mul_eMat, eMat_mul_eMat,
      eMat_mul_eMat]; simp
  obtain ⟨A, hA0, hA⟩ :=
    h f g (linear_add_ne_zero (eMat_ne_zero 0 0)) (linear_sub_ne_zero (eMat_ne_zero 1 0)) hfg
  have hA_row0 : eMat 0 0 * A = 0 := by simpa [f] using hA 0
  have hA_row1 : eMat 0 1 * A = 0 := by simpa [f] using hA 1
  apply hA0; ext i j; fin_cases i
  · have h0 := congrFun (congrFun hA_row0 0) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0; simpa [eMat] using h0
  · have h1 := congrFun (congrFun hA_row1 0) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1; simpa [eMat] using h1

/-- Over any nontrivial associative ring `R`, `Matrix (Fin 2) (Fin 2) R` is not left McCoy:
`(C E₀₁ - C E₀₀ * X) * (C E₀₀ + C E₁₀ * X) = 0`, yet no nonzero matrix left-annihilates both
`E₀₀` and `E₁₀`. -/
theorem not_isLeftMcCoy_fin_two : ¬ Ring.IsLeftMcCoy (Matrix (Fin 2) (Fin 2) R) := by
  rw [Ring.isLeftMcCoy_iff_polynomial]; intro h
  let f : (Matrix (Fin 2) (Fin 2) R)[X] := C (eMat 0 1) + C (-eMat 0 0) * X
  let g : (Matrix (Fin 2) (Fin 2) R)[X] := C (eMat 0 0) - C (-eMat 1 0) * X
  have hfg : f * g = 0 := by
    dsimp only [f, g]
    rw [Polynomial.linear_poly_mul_add_sub, neg_mul, mul_neg, neg_mul_neg, eMat_mul_eMat,
      eMat_mul_eMat, eMat_mul_eMat, eMat_mul_eMat]; simp
  obtain ⟨A, hA0, hA⟩ :=
    h f g (linear_add_ne_zero (eMat_ne_zero 0 1)) (linear_sub_ne_zero (eMat_ne_zero 0 0)) hfg
  have hA_col0 : A * eMat 0 0 = 0 := by simpa [g] using hA 0
  have hA_col1 : A * eMat 1 0 = 0 := by simpa [g] using hA 1
  apply hA0; ext i j; fin_cases j
  · have h0 := congrFun (congrFun hA_col0 i) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0; simpa [eMat] using h0
  · have h1 := congrFun (congrFun hA_col1 i) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1; simpa [eMat] using h1

/-- Over any nontrivial associative ring `R`, `Matrix (Fin 2) (Fin 2) R` is not McCoy. -/
theorem not_isMcCoy_fin_two : ¬ Ring.IsMcCoy (Matrix (Fin 2) (Fin 2) R) :=
  fun h ↦ not_isRightMcCoy_fin_two (R := R) h.isRightMcCoy

/-- Over any nontrivial associative ring `R`, `Matrix (Fin 2) (Fin 2) R` is not central Armendariz
(since `E₀₀` is a non-central idempotent). -/
theorem not_isCentralArmendariz_fin_two :
    ¬ Ring.IsCentralArmendariz (Matrix (Fin 2) (Fin 2) R) := by
  intro h
  have : Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) R) := h.isIdempotentCentral
  have he : IsIdempotentElem (eMat (R := R) 0 0) := by
    rw [IsIdempotentElem, eMat_mul_eMat]; simp
  have hcomm := (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he (eMat 0 1)).eq
  rw [eMat_mul_eMat, eMat_mul_eMat] at hcomm
  exact eMat_ne_zero (R := R) 0 1 (by simpa using hcomm)
end FinTwoCounterexamples

/-- `Matrix (Fin 2) (Fin 2) ℤ` is a `[Nontrivial]` ring that is not right McCoy. -/
theorem not_isRightMcCoy_fin_two_int : ¬ Ring.IsRightMcCoy (Matrix (Fin 2) (Fin 2) ℤ) :=
  not_isRightMcCoy_fin_two

/-- `Matrix (Fin 2) (Fin 2) ℤ` is a `[Nontrivial]` ring that is not left McCoy. -/
theorem not_isLeftMcCoy_fin_two_int : ¬ Ring.IsLeftMcCoy (Matrix (Fin 2) (Fin 2) ℤ) :=
  not_isLeftMcCoy_fin_two

/-- `Matrix (Fin 2) (Fin 2) ℤ` is a `[Nontrivial]` ring that is not McCoy. -/
theorem not_isMcCoy_fin_two_int : ¬ Ring.IsMcCoy (Matrix (Fin 2) (Fin 2) ℤ) :=
  not_isMcCoy_fin_two

/-- `Matrix (Fin 2) (Fin 2) ℤ` is a `[Nontrivial]` ring that is not central Armendariz. -/
theorem not_isCentralArmendariz_fin_two_int :
    ¬ Ring.IsCentralArmendariz (Matrix (Fin 2) (Fin 2) ℤ) :=
  not_isCentralArmendariz_fin_two
end Matrix
