module

public import PaperLib.RingTheory.Jacobian.PolyMap
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.Initial.Weight

/-!
# Global Łojasiewicz Exponents at Infinity for Polynomial Maps

This module defines the total degree `PaperLib.MvPolynomial.polyMapDeg` of a finite family of
multivariate polynomials, the global Łojasiewicz growth-at-infinity condition
`PaperLib.MvPolynomial.HasLojasiewiczInfBound`, and the global Łojasiewicz exponent at infinity
`PaperLib.MvPolynomial.lojasiewiczInfExponent`, and proves Płoski's exact formula for polynomially
invertible mappings over nontrivially normed fields.

Every theorem in this module is proved under standard Lean axioms.

## Main declarations

- `PaperLib.MvPolynomial.polyMapDeg`, `PaperLib.MvPolynomial.polyMapDeg_def`,
  `PaperLib.MvPolynomial.le_polyMapDeg`, `PaperLib.MvPolynomial.polyMapDeg_le_iff`,
  `PaperLib.MvPolynomial.exists_totalDegree_eq_polyMapDeg`: total degree of a finite polynomial
  family `F : ι → MvPolynomial σ K`.
- `PaperLib.MvPolynomial.HasLojasiewiczInfBound`,
  `PaperLib.MvPolynomial.hasLojasiewiczInfBound_def`,
  `PaperLib.MvPolynomial.HasLojasiewiczInfBound.mono`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent_def`: Łojasiewicz growth bounds at infinity and the
  global Łojasiewicz exponent at infinity with respect to the product sup norm on `σ → K` and
  `ι → K`.
- `PaperLib.MvPolynomial.norm_eval_le`, `PaperLib.MvPolynomial.norm_eval_polyMap_le`: polynomial
  growth upper bounds in terms of coefficient `ℓ¹` norms and `PaperLib.MvPolynomial.polyMapDeg`.
- `PaperLib.MvPolynomial.one_le_polyMapDeg_of_isPolyInverse`,
  `PaperLib.MvPolynomial.hasLojasiewiczInfBound_inv_polyMapDeg_of_isPolyInverse`,
  `PaperLib.MvPolynomial.le_inv_polyMapDeg_of_hasLojasiewiczInfBound`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent_eq_inv_polyMapDeg_of_isPolyInverse`,
  `PaperLib.MvPolynomial.hasLojasiewiczInfBound_iff_le_inv_polyMapDeg_of_isPolyInverse`: Płoski's
  formula `lojasiewiczInfExponent F = ((polyMapDeg G : ℝ))⁻¹` for mutually inverse polynomial maps
  `F, G : Fin n → MvPolynomial (Fin n) K` (`n ≥ 1`) over any nontrivially normed field `K`.
- `PaperLib.MvPolynomial.lojasiewiczInfExponent_C_mul_X`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent_X`,
  `PaperLib.MvPolynomial.not_hasLojasiewiczInfBound_zero`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent_zero_eq_zero`,
  `PaperLib.MvPolynomial.hasLojasiewiczInfBound_fin_zero`,
  `PaperLib.MvPolynomial.not_bddAbove_setOf_hasLojasiewiczInfBound_fin_zero`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent_shear_fin2`,
  `PaperLib.MvPolynomial.not_hasLojasiewiczInfBound_shear_fin2_one`,
  `PaperLib.MvPolynomial.isPolyInverse_triangular_fin3`,
  `PaperLib.MvPolynomial.polyMapDeg_triangular_fin3_inv_eq_four`,
  `PaperLib.MvPolynomial.lojasiewiczInfExponent_triangular_fin3`: base cases, zero-dimensional
  sharpness, quadratic shear witness, and degree-asymmetric triangular witness.

## References

* Jorge A. C. Huarcaya, Joe Palacios, *On polynomial automorphisms of Nagata type*,
  arXiv:2401.12523 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Total degree of a finite polynomial map -/

section PolyMapDeg

variable {K ι σ : Type*} [CommSemiring K] [Fintype ι]

/-- The total degree of a finite polynomial family `F : ι → MvPolynomial σ K`, defined as the
supremum of the total degrees `(F i).totalDegree` over `i : ι`. -/
@[expose]
def polyMapDeg (F : ι → MvPolynomial σ K) : ℕ :=
  Finset.univ.sup fun i ↦ (F i).totalDegree

/-- Definitional expansion of `PaperLib.MvPolynomial.polyMapDeg`. -/
theorem polyMapDeg_def (F : ι → MvPolynomial σ K) :
    polyMapDeg F = Finset.univ.sup fun i ↦ (F i).totalDegree := rfl

/-- Each component polynomial has total degree at most `polyMapDeg F`. -/
@[simp]
theorem le_polyMapDeg (F : ι → MvPolynomial σ K) (i : ι) :
    (F i).totalDegree ≤ polyMapDeg F :=
  Finset.le_sup (f := fun i ↦ (F i).totalDegree) (Finset.mem_univ i)

/-- A finite polynomial map has total degree at most `d` if and only if each component has total
degree at most `d`. -/
theorem polyMapDeg_le_iff (F : ι → MvPolynomial σ K) (d : ℕ) :
    polyMapDeg F ≤ d ↔ ∀ i, (F i).totalDegree ≤ d := by
  simp [polyMapDeg]

/-- The zero polynomial map has total degree `0`. -/
@[simp]
theorem polyMapDeg_zero : polyMapDeg (0 : ι → MvPolynomial σ K) = 0 := by
  simp [polyMapDeg]

/-- Any constant polynomial map `i ↦ C (c i)` has total degree `0`. -/
@[simp]
theorem polyMapDeg_C (c : ι → K) :
    polyMapDeg (fun i ↦ C (c i) : ι → MvPolynomial σ K) = 0 := by
  simp [polyMapDeg]

/-- Over a nontrivial semiring and nonempty index set, the identity polynomial map `X` has total
degree `1`. -/
@[simp]
theorem polyMapDeg_X [Nontrivial K] [Nonempty ι] :
    polyMapDeg (X : ι → MvPolynomial ι K) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (polyMapDeg_le_iff _ _).mpr fun i ↦ (totalDegree_X i).le
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact (totalDegree_X i).symm.le.trans (le_polyMapDeg _ i)

/-- Over an empty index type, every polynomial map has total degree `0`. -/
@[simp]
theorem polyMapDeg_isEmpty [IsEmpty ι] (F : ι → MvPolynomial σ K) :
    polyMapDeg F = 0 := by
  simp [polyMapDeg]

/-- The total degree of a sum of polynomial maps is at most the maximum of their total degrees. -/
theorem polyMapDeg_add_le (F G : ι → MvPolynomial σ K) :
    polyMapDeg (F + G) ≤ max (polyMapDeg F) (polyMapDeg G) := by
  refine (polyMapDeg_le_iff _ _).mpr fun i ↦ ?_
  exact (totalDegree_add _ _).trans (max_le_max (le_polyMapDeg F i) (le_polyMapDeg G i))

/-- When the target index type is nonempty, some coordinate attains `polyMapDeg F`. -/
theorem exists_totalDegree_eq_polyMapDeg [Nonempty ι] (F : ι → MvPolynomial σ K) :
    ∃ i : ι, (F i).totalDegree = polyMapDeg F := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i ↦ (F i).totalDegree
  exact ⟨i, hi.symm⟩

end PolyMapDeg

/-! ### 2. Global Łojasiewicz growth bounds and exponent at infinity -/

section LojasiewiczDef

variable {K ι σ : Type*} [NormedField K] [Fintype ι] [Fintype σ]

/-- A polynomial map `F : ι → MvPolynomial σ K` satisfies a global Łojasiewicz growth bound at
infinity with exponent `α : ℝ` if there exist `C > 0` and `R > 0` such that
`C * ‖z‖ ^ α ≤ ‖fun i ↦ eval z (F i)‖` whenever `R ≤ ‖z‖`. -/
def HasLojasiewiczInfBound (F : ι → MvPolynomial σ K) (α : ℝ) : Prop :=
  ∃ C > 0, ∃ R > 0, ∀ z : σ → K, R ≤ ‖z‖ → C * ‖z‖ ^ α ≤ ‖fun i ↦ eval z (F i)‖

/-- Definitional expansion of `PaperLib.MvPolynomial.HasLojasiewiczInfBound`. -/
theorem hasLojasiewiczInfBound_def (F : ι → MvPolynomial σ K) (α : ℝ) :
    HasLojasiewiczInfBound F α ↔
      ∃ C > 0, ∃ R > 0, ∀ z : σ → K, R ≤ ‖z‖ → C * ‖z‖ ^ α ≤ ‖fun i ↦ eval z (F i)‖ :=
  Iff.rfl

/-- Downward monotonicity of `PaperLib.MvPolynomial.HasLojasiewiczInfBound` in the exponent `α`: any
bound with exponent `α` implies a bound with exponent `β ≤ α` on `{z | max R 1 ≤ ‖z‖}`. -/
theorem HasLojasiewiczInfBound.mono {F : ι → MvPolynomial σ K} {α β : ℝ}
    (h : HasLojasiewiczInfBound F α) (hβα : β ≤ α) :
    HasLojasiewiczInfBound F β := by
  obtain ⟨C, hC, R, _, hbd⟩ := h
  refine ⟨C, hC, max R 1, lt_max_of_lt_right one_pos, fun z hz ↦ ?_⟩
  have hzR : R ≤ ‖z‖ := (le_max_left R 1).trans hz
  have hz1 : (1 : ℝ) ≤ ‖z‖ := (le_max_right R 1).trans hz
  have hrpow : ‖z‖ ^ β ≤ ‖z‖ ^ α := Real.rpow_le_rpow_of_exponent_le hz1 hβα
  exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans (hbd z hzR)

/-- The global Łojasiewicz exponent at infinity of a polynomial map `F : ι → MvPolynomial σ K`,
defined as the supremum of all exponents `α : ℝ` satisfying `HasLojasiewiczInfBound F α`. -/
@[expose]
noncomputable def lojasiewiczInfExponent (F : ι → MvPolynomial σ K) : ℝ :=
  sSup {α : ℝ | HasLojasiewiczInfBound F α}

/-- Definitional expansion of `PaperLib.MvPolynomial.lojasiewiczInfExponent`. -/
theorem lojasiewiczInfExponent_def (F : ι → MvPolynomial σ K) :
    lojasiewiczInfExponent F = sSup {α : ℝ | HasLojasiewiczInfBound F α} := rfl

end LojasiewiczDef

/-! ### 3. Polynomial growth upper bounds -/

section GrowthUpper

variable {K ι σ : Type*} [NormedField K] [Fintype σ]

/-- Pointwise polynomial growth upper bound: for any `P : MvPolynomial σ K` and `w : σ → K`,
`‖eval w P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * (max 1 ‖w‖) ^ P.totalDegree`. -/
theorem norm_eval_le (P : MvPolynomial σ K) (w : σ → K) :
    ‖eval w P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * (max 1 ‖w‖) ^ P.totalDegree := by
  simpa [l1Norm_def] using norm_eval_le_l1Norm_mul_max_one_pow P w

/-- Uniform growth upper bound for a finite polynomial family `G : ι → MvPolynomial σ K` in terms
of the supremum of its coordinate coefficient `ℓ¹` norms and `polyMapDeg G`. -/
theorem norm_eval_polyMap_le [Fintype ι] (G : ι → MvPolynomial σ K) (w : σ → K) :
    ‖fun i ↦ eval w (G i)‖ ≤
      (↑(Finset.univ.sup fun i ↦ ∑ m ∈ (G i).support, ‖(G i).coeff m‖₊) : ℝ) *
        (max 1 ‖w‖) ^ polyMapDeg G := by
  let Mnn : NNReal := Finset.univ.sup fun i ↦ ∑ m ∈ (G i).support, ‖(G i).coeff m‖₊
  have hM_nonneg : (0 : ℝ) ≤ (Mnn : ℝ) := Mnn.coe_nonneg
  have hpow_nonneg : 0 ≤ (max 1 ‖w‖) ^ polyMapDeg G :=
    pow_nonneg (le_trans zero_le_one (le_max_left 1 ‖w‖)) _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM_nonneg hpow_nonneg)).mpr fun i ↦ ?_
  have hcoeff : (G i).l1Norm ≤ (Mnn : ℝ) := by
    have hle : (∑ m ∈ (G i).support, ‖(G i).coeff m‖₊) ≤ Mnn :=
      Finset.le_sup (f := fun i ↦ ∑ m ∈ (G i).support, ‖(G i).coeff m‖₊) (Finset.mem_univ i)
    simpa [l1Norm_def, NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle
  have hdeg : (max 1 ‖w‖) ^ (G i).totalDegree ≤ (max 1 ‖w‖) ^ polyMapDeg G :=
    pow_le_pow_right₀ (le_max_left 1 ‖w‖) (le_polyMapDeg G i)
  calc
    ‖eval w (G i)‖
        ≤ (G i).l1Norm * (max 1 ‖w‖) ^ (G i).totalDegree :=
          norm_eval_le_l1Norm_mul_max_one_pow (G i) w
    _ ≤ (Mnn : ℝ) * (max 1 ‖w‖) ^ polyMapDeg G :=
          mul_le_mul hcoeff hdeg (pow_nonneg (le_trans zero_le_one (le_max_left 1 ‖w‖)) _)
            hM_nonneg

end GrowthUpper

/-! ### 4. Płoski's theorem for polynomially invertible mappings -/

section PloskiTheorem

/-- Any polynomial inverse `G` of a polynomial map `F` in nonzero dimension `n ≥ 1` over a
nontrivial commutative semiring has `polyMapDeg G ≥ 1`. -/
theorem one_le_polyMapDeg_of_isPolyInverse {K : Type*} [CommSemiring K] [Nontrivial K]
    {n : ℕ} [NeZero n] {F G : Fin n → MvPolynomial (Fin n) K} (hFG : IsPolyInverse F G) :
    1 ≤ polyMapDeg G := by
  obtain ⟨_, hFG_right⟩ := (isPolyInverse_def F G).mp hFG
  by_contra hlt
  have hdeg0 : polyMapDeg G = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
  have hC : ∀ j : Fin n, ∃ c : K, G j = C c := fun j ↦ by
    have hj0 : (G j).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((le_polyMapDeg G j).trans hdeg0.le)
    exact ⟨(G j).coeff 0, totalDegree_eq_zero_iff_eq_C.mp hj0⟩
  choose c hc using hC
  have heval : ∀ y : Fin n → K, (fun j ↦ eval y (G j)) = c := fun y ↦
    _root_.funext fun j ↦ by simp [hc j]
  have h0 : eval (fun _ : Fin n ↦ (0 : K)) (compPoly F G 0) = 0 := by
    rw [hFG_right, eval_X]
  have h1 : eval (fun _ : Fin n ↦ (1 : K)) (compPoly F G 0) = 1 := by
    rw [hFG_right, eval_X]
  have heq : eval (fun _ : Fin n ↦ (0 : K)) (compPoly F G 0) =
      eval (fun _ : Fin n ↦ (1 : K)) (compPoly F G 0) := by
    rw [eval_compPoly, eval_compPoly, heval, heval]
  exact zero_ne_one (h0.symm.trans (heq.trans h1))

/-- Lower growth bound in Płoski's theorem: if `IsPolyInverse F G` in dimension `n ≥ 1` over a
normed field, then `F` satisfies a global Łojasiewicz growth bound at infinity with exponent
`((polyMapDeg G : ℝ))⁻¹`. -/
theorem hasLojasiewiczInfBound_inv_polyMapDeg_of_isPolyInverse {K : Type*} [NormedField K]
    {n : ℕ} [NeZero n] {F G : Fin n → MvPolynomial (Fin n) K} (hFG : IsPolyInverse F G) :
    HasLojasiewiczInfBound F ((polyMapDeg G : ℝ))⁻¹ := by
  obtain ⟨hFG_left, _⟩ := (isPolyInverse_def F G).mp hFG
  let d : ℕ := polyMapDeg G
  have hd : 1 ≤ d := one_le_polyMapDeg_of_isPolyInverse hFG
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let Mnn : NNReal := Finset.univ.sup fun i ↦ ∑ m ∈ (G i).support, ‖(G i).coeff m‖₊
  let M : ℝ := (Mnn : ℝ)
  let B : ℝ := 1 + M
  have hM_nonneg : 0 ≤ M := Mnn.coe_nonneg
  have hB_pos : 0 < B := by positivity
  have hMB : M < B := by dsimp [B]; linarith
  refine ⟨B ^ (-((d : ℝ)⁻¹)), Real.rpow_pos_of_pos hB_pos _, B, hB_pos, fun z hz ↦ ?_⟩
  let w : Fin n → K := fun i ↦ eval z (F i)
  have hzw : (fun i ↦ eval w (G i)) = z := by
    refine _root_.funext fun i ↦ ?_
    rw [← eval_compPoly G F z i, hFG_left, eval_X]
  have hz_ub : ‖z‖ ≤ M * (max 1 ‖w‖) ^ d := by
    rw [← hzw]
    exact norm_eval_polyMap_le G w
  have hw_gt_one : 1 < ‖w‖ := by
    by_contra hw_le
    have hw1 : ‖w‖ ≤ 1 := not_lt.mp hw_le
    have hmax : max 1 ‖w‖ = 1 := max_eq_left hw1
    rw [hmax, one_pow, mul_one] at hz_ub
    linarith
  have hmax_w : max 1 ‖w‖ = ‖w‖ := max_eq_right hw_gt_one.le
  rw [hmax_w] at hz_ub
  have hz_ub' : ‖z‖ ≤ B * ‖w‖ ^ d :=
    hz_ub.trans (mul_le_mul_of_nonneg_right hMB.le (pow_nonneg (norm_nonneg w) d))
  have hdiv : B⁻¹ * ‖z‖ ≤ ‖w‖ ^ d := by
    rw [inv_mul_le_iff₀ hB_pos]
    exact hz_ub'
  have hrpow_le : (B⁻¹ * ‖z‖) ^ ((d : ℝ)⁻¹) ≤ (‖w‖ ^ d) ^ ((d : ℝ)⁻¹) :=
    Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hB_pos.le) (norm_nonneg z)) hdiv
      (inv_nonneg.mpr hd_pos.le)
  have hrhs : (‖w‖ ^ d) ^ ((d : ℝ)⁻¹) = ‖w‖ := by
    rw [← Real.rpow_natCast ‖w‖ d, ← Real.rpow_mul (norm_nonneg w),
      mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
  have hlhs : (B⁻¹ * ‖z‖) ^ ((d : ℝ)⁻¹) = B ^ (-((d : ℝ)⁻¹)) * ‖z‖ ^ ((d : ℝ)⁻¹) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hB_pos.le) (norm_nonneg z),
      ← Real.rpow_neg_eq_inv_rpow B ((d : ℝ)⁻¹)]
  rw [hlhs, hrhs] at hrpow_le
  exact hrpow_le

/-- Upper bound on admissible Łojasiewicz exponents in Płoski's theorem: over a nontrivially normed
field `K` in dimension `n ≥ 1`, if `IsPolyInverse F G` and `HasLojasiewiczInfBound F α`, then
`α ≤ ((polyMapDeg G : ℝ))⁻¹`. -/
theorem le_inv_polyMapDeg_of_hasLojasiewiczInfBound {K : Type*} [NontriviallyNormedField K]
    {n : ℕ} [NeZero n] {F G : Fin n → MvPolynomial (Fin n) K} (hFG : IsPolyInverse F G)
    {α : ℝ} (hα : HasLojasiewiczInfBound F α) :
    α ≤ ((polyMapDeg G : ℝ))⁻¹ := by
  obtain ⟨_, hFG_right⟩ := (isPolyInverse_def F G).mp hFG
  let d : ℕ := polyMapDeg G
  have hd : 1 ≤ d := one_le_polyMapDeg_of_isPolyInverse hFG
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases le_or_gt α 0 with hα_nonpos | hα_pos
  · exact hα_nonpos.trans (inv_nonneg.mpr hd_pos.le)
  obtain ⟨C, hC, R, _, hbd⟩ := hα
  obtain ⟨i, hi_deg⟩ := exists_totalDegree_eq_polyMapDeg G
  have hGi_ne : G i ≠ 0 := by
    intro h0
    simp [h0] at hi_deg
    omega
  let gtop : MvPolynomial (Fin n) K := weightInitialForm (1 : Fin n → ℕ) (G i)
  have hgtop_ne : gtop ≠ 0 :=
    (weightInitialForm_eq_zero_iff (1 : Fin n → ℕ) (G i)).not.mpr hGi_ne
  have hgtop_hom : gtop.IsHomogeneous d := by
    have hw := isWeightedHomogeneous_weightInitialForm (1 : Fin n → ℕ) (G i)
    rwa [weightedTotalDegree_one, hi_deg] at hw
  have hgtop_eq_hc : homogeneousComponent d (G i) = gtop := by
    dsimp [gtop]
    rw [weightInitialForm_def, weightedTotalDegree_one, hi_deg]
    rfl
  obtain ⟨u, hu⟩ : ∃ u : Fin n → K, eval u gtop ≠ 0 := by
    by_contra! hzero
    exact hgtop_ne (_root_.MvPolynomial.funext fun x ↦ by simp [hzero x])
  have hu_ne : u ≠ 0 := by
    intro h0
    subst h0
    have hconst : eval 0 gtop = constantCoeff gtop := by
      rw [_root_.MvPolynomial.eval_zero, constantCoeff_eq]
    rw [hconst, hgtop_hom.constantCoeff_eq_zero (Nat.ne_of_gt hd)] at hu
    exact hu rfl
  have hgtop_val_pos : 0 < ‖eval u gtop‖ := norm_pos_iff.mpr hu
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  let M₀ : ℝ := ∑ j ∈ Finset.range d, ‖eval u (homogeneousComponent j (G i))‖
  let c₁ : ℝ := ‖eval u gtop‖ / 2
  have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt (M₀ / c₁) ha
  obtain ⟨K₂, hK₂⟩ := pow_unbounded_of_one_lt (R / c₁) ha
  let K₀ : ℕ := max K₁ K₂
  have hGi_exp : ∀ k : ℕ, eval ((a ^ k) • u) (G i) =
      (a ^ k) ^ d * eval u gtop +
        ∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i)) := fun k ↦ by
    conv_lhs =>
      rw [← sum_homogeneousComponent (G i), hi_deg, Finset.sum_range_succ, hgtop_eq_hc]
    rw [map_add, map_sum, add_comm]
    congr 1
    · rw [hgtop_hom.eval_smul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(homogeneousComponent_isHomogeneous j (G i)).eval_smul]
  have h_lower : ∀ k : ℕ, K₀ ≤ k → c₁ * (‖a‖ ^ k) ^ d ≤ ‖eval ((a ^ k) • u) (G i)‖ := by
    intro k hk
    have ha_ge_one : 1 ≤ ‖a‖ := ha.le
    have hak_ge_one : 1 ≤ ‖a‖ ^ k := one_le_pow₀ ha_ge_one
    have hK₁k : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
    have hak_gt : M₀ / c₁ < ‖a‖ ^ k := hK₁.trans_le (pow_le_pow_right₀ ha_ge_one hK₁k)
    have hM₀_le : M₀ ≤ c₁ * ‖a‖ ^ k := by
      have hmul := mul_lt_mul_of_pos_left hak_gt hc₁_pos
      rw [mul_div_cancel₀ _ hc₁_pos.ne'] at hmul
      exact hmul.le
    have hrem : ‖∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖ ≤
        (‖a‖ ^ k) ^ (d - 1) * M₀ := by
      calc
        ‖∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖
            ≤ ∑ j ∈ Finset.range d,
                ‖(a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range d,
              (‖a‖ ^ k) ^ j * ‖eval u (homogeneousComponent j (G i))‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_pow, norm_pow]
        _ ≤ ∑ j ∈ Finset.range d,
              (‖a‖ ^ k) ^ (d - 1) * ‖eval u (homogeneousComponent j (G i))‖ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjd : j ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hak_ge_one hjd) (norm_nonneg _)
        _ = (‖a‖ ^ k) ^ (d - 1) * M₀ := by
            rw [← Finset.mul_sum]
    have hrem_half :
        ‖∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖ ≤
          c₁ * (‖a‖ ^ k) ^ d := by
      calc
        ‖∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖
            ≤ (‖a‖ ^ k) ^ (d - 1) * M₀ := hrem
        _ ≤ (‖a‖ ^ k) ^ (d - 1) * (c₁ * ‖a‖ ^ k) :=
            mul_le_mul_of_nonneg_left hM₀_le (pow_nonneg (pow_nonneg (norm_nonneg a) k) _)
        _ = c₁ * ((‖a‖ ^ k) ^ (d - 1) * ‖a‖ ^ k) := by ring
        _ = c₁ * (‖a‖ ^ k) ^ d := by
            congr 1
            rw [← pow_succ, Nat.sub_add_cancel hd]
    have hmain_norm : ‖(a ^ k) ^ d * eval u gtop‖ = 2 * c₁ * (‖a‖ ^ k) ^ d := by
      rw [norm_mul, norm_pow, norm_pow]
      dsimp [c₁]
      ring
    have htri : ‖(a ^ k) ^ d * eval u gtop‖ -
        ‖∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖ ≤
        ‖(a ^ k) ^ d * eval u gtop +
          ∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))‖ := by
      have := norm_sub_norm_le ((a ^ k) ^ d * eval u gtop)
        (-(∑ j ∈ Finset.range d, (a ^ k) ^ j * eval u (homogeneousComponent j (G i))))
      simpa [sub_neg_eq_add, norm_neg] using this
    rw [hGi_exp k]
    linarith
  have hz_bound : ∀ k : ℕ, K₀ ≤ k →
      C * c₁ ^ α * (‖a‖ ^ ((d : ℝ) * α)) ^ k ≤ ‖u‖ * ‖a‖ ^ k := by
    intro k hk
    let w : Fin n → K := (a ^ k) • u
    let z : Fin n → K := fun j ↦ eval w (G j)
    have ha_ge_one : 1 ≤ ‖a‖ := ha.le
    have hak_ge_one : 1 ≤ ‖a‖ ^ k := one_le_pow₀ ha_ge_one
    have hK₂k : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
    have hak_gt_R : R / c₁ < ‖a‖ ^ k := hK₂.trans_le (pow_le_pow_right₀ ha_ge_one hK₂k)
    have hR_le_c1a : R ≤ c₁ * ‖a‖ ^ k := by
      have hmul := mul_lt_mul_of_pos_left hak_gt_R hc₁_pos
      rw [mul_div_cancel₀ _ hc₁_pos.ne'] at hmul
      exact hmul.le
    have ha_pow_d : ‖a‖ ^ k ≤ (‖a‖ ^ k) ^ d :=
      le_self_pow₀ hak_ge_one (Nat.ne_of_gt hd)
    have hc1_le_zi : c₁ * (‖a‖ ^ k) ^ d ≤ ‖z‖ :=
      (h_lower k hk).trans (norm_le_pi_norm z i)
    have hR_le_z : R ≤ ‖z‖ :=
      hR_le_c1a.trans ((mul_le_mul_of_nonneg_left ha_pow_d hc₁_pos.le).trans hc1_le_zi)
    have hFz : (fun j ↦ eval z (F j)) = w := by
      refine _root_.funext fun j ↦ ?_
      rw [← eval_compPoly F G w j, hFG_right, eval_X]
    have hw_norm : ‖w‖ = ‖u‖ * ‖a‖ ^ k := by
      dsimp [w]
      rw [norm_smul, norm_pow, mul_comm]
    have hFbd : C * ‖z‖ ^ α ≤ ‖u‖ * ‖a‖ ^ k := by
      simpa [hFz, hw_norm] using hbd z hR_le_z
    have hpow_le : (c₁ * (‖a‖ ^ k) ^ d) ^ α ≤ ‖z‖ ^ α :=
      Real.rpow_le_rpow (mul_nonneg hc₁_pos.le (pow_nonneg (pow_nonneg (norm_nonneg a) k) d))
        hc1_le_zi hα_pos.le
    have hlhs_eq : C * (c₁ * (‖a‖ ^ k) ^ d) ^ α =
        C * c₁ ^ α * (‖a‖ ^ ((d : ℝ) * α)) ^ k := by
      have ha_pos : 0 < ‖a‖ := zero_lt_one.trans ha
      rw [Real.mul_rpow hc₁_pos.le (pow_nonneg (pow_nonneg ha_pos.le k) d)]
      rw [← Real.rpow_natCast (‖a‖ ^ k) d, ← Real.rpow_natCast ‖a‖ k]
      rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul ha_pos.le]
      rw [← Real.rpow_natCast (‖a‖ ^ ((d : ℝ) * α)) k, ← Real.rpow_mul ha_pos.le]
      ring_nf
    rw [← hlhs_eq]
    exact (mul_le_mul_of_nonneg_left hpow_le hC.le).trans hFbd
  by_contra! hgt
  have hexp_pos : 0 < (d : ℝ) * α - 1 := by
    have hmul : 1 < (d : ℝ) * α := by
      calc
        (1 : ℝ) = (d : ℝ) * ((d : ℝ)⁻¹) := (mul_inv_cancel₀ hd_pos.ne').symm
        _ < (d : ℝ) * α := mul_lt_mul_of_pos_left hgt hd_pos
    linarith
  have hr_gt_one : 1 < ‖a‖ ^ ((d : ℝ) * α - 1) := Real.one_lt_rpow ha hexp_pos
  have hD_pos : 0 < C * c₁ ^ α := mul_pos hC (Real.rpow_pos_of_pos hc₁_pos α)
  obtain ⟨k₃, hk₃⟩ := pow_unbounded_of_one_lt (‖u‖ / (C * c₁ ^ α)) hr_gt_one
  let k : ℕ := max K₀ k₃
  have hk0 : K₀ ≤ k := le_max_left K₀ k₃
  have hk3 : k₃ ≤ k := le_max_right K₀ k₃
  have hrk_gt : ‖u‖ / (C * c₁ ^ α) < (‖a‖ ^ ((d : ℝ) * α - 1)) ^ k :=
    hk₃.trans_le (pow_le_pow_right₀ hr_gt_one.le hk3)
  have ha_pos : 0 < ‖a‖ := zero_lt_one.trans ha
  have hexp : ‖a‖ ^ ((d : ℝ) * α) = ‖a‖ * ‖a‖ ^ ((d : ℝ) * α - 1) := by
    calc
      ‖a‖ ^ ((d : ℝ) * α) = ‖a‖ ^ (1 + ((d : ℝ) * α - 1)) := by ring_nf
      _ = ‖a‖ ^ (1 : ℝ) * ‖a‖ ^ ((d : ℝ) * α - 1) := Real.rpow_add ha_pos 1 _
      _ = ‖a‖ * ‖a‖ ^ ((d : ℝ) * α - 1) := by rw [Real.rpow_one]
  have h_le := hz_bound k hk0
  rw [hexp, mul_pow] at h_le
  have h_contra :
      C * c₁ ^ α * (‖a‖ ^ k * (‖a‖ ^ ((d : ℝ) * α - 1)) ^ k) > ‖u‖ * ‖a‖ ^ k := by
    have hmul := mul_lt_mul_of_pos_left hrk_gt hD_pos
    rw [mul_div_cancel₀ _ hD_pos.ne'] at hmul
    have hpowk_pos : 0 < ‖a‖ ^ k := pow_pos ha_pos k
    have hmul2 := mul_lt_mul_of_pos_right hmul hpowk_pos
    calc
      ‖u‖ * ‖a‖ ^ k < C * c₁ ^ α * (‖a‖ ^ ((d : ℝ) * α - 1)) ^ k * ‖a‖ ^ k := hmul2
      _ = C * c₁ ^ α * (‖a‖ ^ k * (‖a‖ ^ ((d : ℝ) * α - 1)) ^ k) := by ring
  linarith

/-- Characterization of admissible global Łojasiewicz exponents for polynomially invertible maps:
over a nontrivially normed field in dimension `n ≥ 1`, if `IsPolyInverse F G`, then
`HasLojasiewiczInfBound F α ↔ α ≤ ((polyMapDeg G : ℝ))⁻¹`. -/
theorem hasLojasiewiczInfBound_iff_le_inv_polyMapDeg_of_isPolyInverse {K : Type*}
    [NontriviallyNormedField K] {n : ℕ} [NeZero n]
    {F G : Fin n → MvPolynomial (Fin n) K} (hFG : IsPolyInverse F G) (α : ℝ) :
    HasLojasiewiczInfBound F α ↔ α ≤ ((polyMapDeg G : ℝ))⁻¹ :=
  ⟨le_inv_polyMapDeg_of_hasLojasiewiczInfBound hFG,
    (hasLojasiewiczInfBound_inv_polyMapDeg_of_isPolyInverse hFG).mono⟩

/-- **Płoski's Theorem (1985, (1.1)).** Over a nontrivially normed field `K` in nonzero dimension
`n ≥ 1`, if `F, G : Fin n → MvPolynomial (Fin n) K` are mutually inverse polynomial maps, then the
global Łojasiewicz exponent at infinity of `F` equals `(polyMapDeg G)⁻¹`. -/
theorem lojasiewiczInfExponent_eq_inv_polyMapDeg_of_isPolyInverse {K : Type*}
    [NontriviallyNormedField K] {n : ℕ} [NeZero n]
    {F G : Fin n → MvPolynomial (Fin n) K} (hFG : IsPolyInverse F G) :
    lojasiewiczInfExponent F = ((polyMapDeg G : ℝ))⁻¹ := by
  rw [lojasiewiczInfExponent_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨((polyMapDeg G : ℝ))⁻¹,
      hasLojasiewiczInfBound_inv_polyMapDeg_of_isPolyInverse hFG⟩ ?_
    intro α hα
    exact le_inv_polyMapDeg_of_hasLojasiewiczInfBound hFG hα
  · refine le_csSup ⟨((polyMapDeg G : ℝ))⁻¹, fun α hα ↦ ?_⟩ ?_
    · exact le_inv_polyMapDeg_of_hasLojasiewiczInfBound hFG hα
    · exact hasLojasiewiczInfBound_inv_polyMapDeg_of_isPolyInverse hFG

end PloskiTheorem

/-! ### 5. Base cases, sharpness, and concrete polynomial witnesses -/

section BaseAndSharpness

private lemma isPolyInverse_shear_fin2 {K : Type*} [CommRing K] :
    IsPolyInverse
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) K) else X 1 + X 0 ^ 2)
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) K) else X 1 - X 0 ^ 2) := by
  rw [isPolyInverse_def]
  refine ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
  · fin_cases i <;> simp [compPoly_apply]
  · fin_cases i <;> simp [compPoly_apply]

private lemma polyMapDeg_shear_inv_fin2 {K : Type*} [CommRing K] [Nontrivial K] :
    polyMapDeg
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) K) else X 1 - X 0 ^ 2) = 2 := by
  let G : Fin 2 → MvPolynomial (Fin 2) K :=
    fun i ↦ if i = 0 then X 0 else X 1 - X 0 ^ 2
  refine le_antisymm ?_ ?_
  · refine (polyMapDeg_le_iff G 2).mpr fun i ↦ ?_
    fin_cases i
    · simp [G]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [G, Fin.mk_one, hne, ↓reduceIte]
      exact (totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_pow _ 2).trans (by simp)))
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    have hG1 : G 1 = X 1 - X 0 ^ 2 := by simp [G, hne]
    let s : Fin 2 →₀ ℕ := Finsupp.single 0 2
    have hcoeff : (G 1).coeff s = -1 := by
      rw [hG1, AddMonoidAlgebra.coeff_sub_apply, coeff_X, ite_eq_right]
      · have hsq : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 = monomial s 1 := by
          rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
        rw [hsq, coeff_monomial, ite_eq_left rfl, zero_sub]
      · intro hs
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hs
        simp [s] at h1
    have hmem : s ∈ (G 1).support := by
      rw [mem_support_iff, hcoeff]
      exact neg_ne_zero.mpr one_ne_zero
    have h2 : 2 ≤ (G 1).totalDegree := by
      simpa [s] using le_totalDegree hmem
    exact h2.trans (le_polyMapDeg G 1)

/-- Base case: for any nonzero scalar `c : K` and `n ≥ 1`, the diagonal scaling map
`i ↦ C c * X i` has global Łojasiewicz exponent at infinity equal to `1`. -/
theorem lojasiewiczInfExponent_C_mul_X {K : Type*} [NontriviallyNormedField K]
    {n : ℕ} [NeZero n] {c : K} (hc : c ≠ 0) :
    lojasiewiczInfExponent (fun i : Fin n ↦ C c * X i) = 1 := by
  let F : Fin n → MvPolynomial (Fin n) K := fun i ↦ C c * X i
  let G : Fin n → MvPolynomial (Fin n) K := fun i ↦ C c⁻¹ * X i
  have hFG : IsPolyInverse F G := by
    rw [isPolyInverse_def]
    refine ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
    · simp only [F, G, compPoly_apply, map_mul, aeval_C, algebraMap_eq, aeval_X]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    · simp only [F, G, compPoly_apply, map_mul, aeval_C, algebraMap_eq, aeval_X]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hdegG : polyMapDeg G = 1 := by
    refine le_antisymm ?_ ?_
    · refine (polyMapDeg_le_iff G 1).mpr fun i ↦ ?_
      have hG : G i = monomial (Finsupp.single i 1) c⁻¹ := by
        dsimp [G]
        rw [X, C_mul_monomial, mul_one]
      rw [hG, totalDegree_monomial _ (inv_ne_zero hc)]
      simp
    · exact one_le_polyMapDeg_of_isPolyInverse hFG
  rw [lojasiewiczInfExponent_eq_inv_polyMapDeg_of_isPolyInverse hFG, hdegG]
  simp

/-- Base case: in nonzero dimension `n ≥ 1`, the identity map `X` has global Łojasiewicz exponent
at infinity equal to `1`. -/
theorem lojasiewiczInfExponent_X {K : Type*} [NontriviallyNormedField K]
    {n : ℕ} [NeZero n] :
    lojasiewiczInfExponent (X : Fin n → MvPolynomial (Fin n) K) = 1 := by
  simpa using lojasiewiczInfExponent_C_mul_X (K := K) (n := n) (c := 1) one_ne_zero

/-- Zero-map sharpness: in nonzero dimension `n ≥ 1` over a nontrivially normed field, the zero
polynomial map satisfies `HasLojasiewiczInfBound 0 α` for no exponent `α : ℝ`. -/
theorem not_hasLojasiewiczInfBound_zero {K : Type*} [NontriviallyNormedField K]
    {n : ℕ} [NeZero n] (α : ℝ) :
    ¬ HasLojasiewiczInfBound (0 : Fin n → MvPolynomial (Fin n) K) α := by
  rintro ⟨C, hC, R, hR, hbd⟩
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm K R
  let z : Fin n → K := fun _ ↦ x
  have hz : ‖z‖ = ‖x‖ := pi_norm_const x
  have hRz : R ≤ ‖z‖ := hz ▸ hx.le
  have hz_pos : 0 < ‖z‖ := hR.trans_le hRz
  have h_le := hbd z hRz
  have h0 : (fun i : Fin n ↦ eval z ((0 : Fin n → MvPolynomial (Fin n) K) i)) = 0 := by
    ext i
    simp
  rw [h0, norm_zero] at h_le
  have hpos : 0 < C * ‖z‖ ^ α := mul_pos hC (Real.rpow_pos_of_pos hz_pos α)
  linarith

/-- The zero polynomial map in nonzero dimension `n ≥ 1` has `lojasiewiczInfExponent 0 = 0`
because its set of admissible exponents is empty. -/
theorem lojasiewiczInfExponent_zero_eq_zero {K : Type*} [NontriviallyNormedField K]
    {n : ℕ} [NeZero n] :
    lojasiewiczInfExponent (0 : Fin n → MvPolynomial (Fin n) K) = 0 := by
  have hempty : {α : ℝ | HasLojasiewiczInfBound (0 : Fin n → MvPolynomial (Fin n) K) α} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun α ↦ not_hasLojasiewiczInfBound_zero α
  rw [lojasiewiczInfExponent_def, hempty, Real.sSup_empty]

/-- Dimension-zero vacuity: when `n = 0`, every `z : Fin 0 → K` has `‖z‖ = 0`, so every
polynomial map `F : Fin 0 → MvPolynomial (Fin 0) K` satisfies `HasLojasiewiczInfBound F α` for
every `α : ℝ`. -/
theorem hasLojasiewiczInfBound_fin_zero {K : Type*} [NormedField K]
    (F : Fin 0 → MvPolynomial (Fin 0) K) (α : ℝ) :
    HasLojasiewiczInfBound F α := by
  refine ⟨1, one_pos, 1, one_pos, fun z hz ↦ ?_⟩
  have hz0 : ‖z‖ = 0 := by
    rw [norm_eq_zero]
    exact Subsingleton.elim z 0
  rw [hz0] at hz
  linarith

/-- Sharpness of `[NeZero n]`: when `n = 0`, the admissible exponent set
`{α : ℝ | HasLojasiewiczInfBound F α}` equals `Set.univ` and is not bounded above. -/
theorem not_bddAbove_setOf_hasLojasiewiczInfBound_fin_zero {K : Type*} [NormedField K]
    (F : Fin 0 → MvPolynomial (Fin 0) K) :
    ¬ BddAbove {α : ℝ | HasLojasiewiczInfBound F α} := by
  rintro ⟨u, hu⟩
  have hmem : u + 1 ∈ {α : ℝ | HasLojasiewiczInfBound F α} :=
    hasLojasiewiczInfBound_fin_zero F (u + 1)
  have hle : u + 1 ≤ u := hu hmem
  linarith

/-- Positive nonlinear witness: the quadratic shear `F(X₀, X₁) = (X₀, X₁ + X₀^2)` over any
nontrivially normed field has global Łojasiewicz exponent at infinity equal to `1 / 2`. -/
theorem lojasiewiczInfExponent_shear_fin2 {K : Type*} [NontriviallyNormedField K] :
    lojasiewiczInfExponent
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) K) else X 1 + X 0 ^ 2) =
      (2 : ℝ)⁻¹ := by
  rw [lojasiewiczInfExponent_eq_inv_polyMapDeg_of_isPolyInverse isPolyInverse_shear_fin2,
    polyMapDeg_shear_inv_fin2]
  norm_num

/-- Sharpness witness for the quadratic shear: `F(X₀, X₁) = (X₀, X₁ + X₀^2)` does not satisfy a
global Łojasiewicz bound with exponent `1`. -/
theorem not_hasLojasiewiczInfBound_shear_fin2_one {K : Type*} [NontriviallyNormedField K] :
    ¬ HasLojasiewiczInfBound
      (fun i : Fin 2 ↦ if i = 0 then (X 0 : MvPolynomial (Fin 2) K) else X 1 + X 0 ^ 2) 1 := by
  intro h1
  have hle := le_inv_polyMapDeg_of_hasLojasiewiczInfBound isPolyInverse_shear_fin2 h1
  rw [polyMapDeg_shear_inv_fin2] at hle
  norm_num at hle

/-- Degree-asymmetric triangular polynomial map `F(X₀, X₁, X₂) = (X₀, X₁ + X₀^2, X₂ + X₁^2)` and
its degree-`4` inverse `G(Y₀, Y₁, Y₂) = (Y₀, Y₁ - Y₀^2, Y₂ - (Y₁ - Y₀^2)^2)` satisfy
`IsPolyInverse F G` over any commutative ring. -/
theorem isPolyInverse_triangular_fin3 {K : Type*} [CommRing K] :
    IsPolyInverse
      (fun i : Fin 3 ↦
        if i = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if i = 1 then X 1 + X 0 ^ 2 else X 2 + X 1 ^ 2)
      (fun i : Fin 3 ↦
        if i = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if i = 1 then X 1 - X 0 ^ 2 else X 2 - (X 1 - X 0 ^ 2) ^ 2) := by
  rw [isPolyInverse_def]
  refine ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
  · fin_cases i <;> simp [compPoly_apply]
  · fin_cases i <;> simp [compPoly_apply]

/-- The inverse map `G(Y₀, Y₁, Y₂) = (Y₀, Y₁ - Y₀^2, Y₂ - (Y₁ - Y₀^2)^2)` has total degree `4`,
strictly exceeding `polyMapDeg F = 2`. -/
theorem polyMapDeg_triangular_fin3_inv_eq_four {K : Type*} [CommRing K] [Nontrivial K] :
    polyMapDeg
      (fun i : Fin 3 ↦
        if i = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if i = 1 then X 1 - X 0 ^ 2 else X 2 - (X 1 - X 0 ^ 2) ^ 2) = 4 := by
  let G : Fin 3 → MvPolynomial (Fin 3) K :=
    fun i ↦ if i = 0 then X 0 else if i = 1 then X 1 - X 0 ^ 2 else X 2 - (X 1 - X 0 ^ 2) ^ 2
  refine le_antisymm ?_ ?_
  · refine (polyMapDeg_le_iff G 4).mpr fun i ↦ ?_
    fin_cases i
    · simp [G]
    · have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [G, Fin.mk_one, h10, ↓reduceIte]
      exact (totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_pow _ 2).trans (by simp)))
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [G, Fin.reduceFinMk, h20, h21, ↓reduceIte]
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_pow _ 2).trans ?_
      have hle2 : (X 1 - (X 0 : MvPolynomial (Fin 3) K) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ 2).trans (by simp)))
      omega
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have hG2 : G 2 = X 2 - X 1 ^ 2 + 2 * (X 1 * X 0 ^ 2) - X 0 ^ 4 := by
      simp only [G, h20, h21, ↓reduceIte]
      ring
    let s : Fin 3 →₀ ℕ := Finsupp.single 0 4
    have hcoeff : (G 2).coeff s = -1 := by
      have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).coeff s = 0 := by
        rw [coeff_X, ite_eq_right]
        intro hs
        have h2' := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hs
        simp [s] at h2'
      have hX1sq : ((X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2).coeff s = 0 := by
        have hsq : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2 =
            monomial (Finsupp.single 1 2) 1 := by
          rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
        rw [hsq, coeff_monomial, ite_eq_right]
        intro hs
        have h1' := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hs
        simp [s] at h1'
      have hcross : (2 * (X 1 * X 0 ^ 2 : MvPolynomial (Fin 3) K)).coeff s = 0 := by
        have hm : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) * X 0 ^ 2 =
            monomial (Finsupp.single 1 1 + Finsupp.single 0 2) 1 := by
          rw [sq, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
            ← Finsupp.single_add]
        have h2C : (2 : MvPolynomial (Fin 3) K) = C (2 : K) := by
          simp [map_ofNat]
        rw [h2C, hm, C_mul_monomial, coeff_monomial, ite_eq_right]
        intro hs
        have h1' := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hs
        simp [s] at h1'
      have hX0pow4 : ((X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 4).coeff s = 1 := by
        have hp : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 4 = monomial s 1 := by
          simp [s, X_pow_eq_monomial]
        rw [hp, coeff_monomial, ite_eq_left rfl]
      rw [← lcoeff_apply, hG2, map_sub, map_add, map_sub, lcoeff_apply, lcoeff_apply,
        lcoeff_apply, lcoeff_apply, hX2, hX1sq, hcross, hX0pow4]
      ring
    have hmem : s ∈ (G 2).support := by
      rw [mem_support_iff, hcoeff]
      exact neg_ne_zero.mpr one_ne_zero
    have h4 : 4 ≤ (G 2).totalDegree := by
      simpa [s] using le_totalDegree hmem
    exact h4.trans (le_polyMapDeg G 2)

/-- Witness that Płoski's formula depends on `polyMapDeg G` rather than `polyMapDeg F`:
the degree-`2` triangular automorphism `F(X₀, X₁, X₂) = (X₀, X₁ + X₀^2, X₂ + X₁^2)` has
`lojasiewiczInfExponent F = 1 / 4`. -/
theorem lojasiewiczInfExponent_triangular_fin3 {K : Type*} [NontriviallyNormedField K] :
    lojasiewiczInfExponent
      (fun i : Fin 3 ↦
        if i = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if i = 1 then X 1 + X 0 ^ 2 else X 2 + X 1 ^ 2) = (4 : ℝ)⁻¹ := by
  rw [lojasiewiczInfExponent_eq_inv_polyMapDeg_of_isPolyInverse isPolyInverse_triangular_fin3,
    polyMapDeg_triangular_fin3_inv_eq_four]
  norm_num

end BaseAndSharpness

end PaperLib.MvPolynomial
