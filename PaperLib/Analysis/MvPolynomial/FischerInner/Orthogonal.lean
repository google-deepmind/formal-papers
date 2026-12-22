module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Fischer Adjointness, Orthogonal Harmonic Splitting, Reproducing Kernel, and Orthogonal Invariance

This module develops the adjointness, harmonic splitting, reproducing kernel, and orthogonal
invariance theory of the Fischer–Bombieri pairing on `MvPolynomial`:
1. **Coordinate and Laplacian–`normSq` adjointness and orthogonal Fischer splitting**:
   `MvPolynomial.fischerBilin_X_mul_left`, `MvPolynomial.fischerInner_X_mul_left`,
   creation-annihilation norm identity `MvPolynomial.fischerNorm_X_mul_sq`,
   `MvPolynomial.fischerInner_normSq_mul_left`, Pythagorean norm identity, and unique orthogonal
   Fischer decomposition `P_{e+2} = H_{e+2} ⊕ r^2 P_e`
   (`MvPolynomial.existsUnique_harmonic_add_normSq_mul`).
2. **Homogeneous reproducing kernel and orthogonal invariance**:
   `MvPolynomial.fischerKernel`, reproducing property `⟨L_{y, d}, p⟩_F = eval y p`, Gram formula,
   pointwise evaluation bound `MvPolynomial.norm_eval_le_of_isHomogeneous`, and isometric invariance
   under real matrices `M` satisfying `Mᵀ * M = 1`
   (`MvPolynomial.fischerInner_linearSubst_of_transpose_mul_eq_one`).

## Main declarations

- `MvPolynomial.fischerBilin_X_mul_left`, `MvPolynomial.fischerBilin_pderiv_left`,
  `MvPolynomial.fischerBilin_normSq_mul_left`
- `MvPolynomial.fischerInner_X_mul_left`, `MvPolynomial.fischerInner_pderiv_left`,
  `MvPolynomial.fischerNorm_X_mul_sq`, `MvPolynomial.fischerInner_normSq_mul_left`,
  `MvPolynomial.fischerInner_laplacian_left`
- `MvPolynomial.fischerInner_normSq_mul_eq_zero_of_mem_harmonicSubmodule`,
  `MvPolynomial.fischerNorm_sq_eq_add_of_harmonic_add_normSq_mul`,
  `MvPolynomial.existsUnique_harmonic_add_normSq_mul`
- `MvPolynomial.fischerKernel`, `MvPolynomial.fischerInner_fischerKernel_left`,
  `MvPolynomial.fischerInner_fischerKernel_fischerKernel`,
  `MvPolynomial.fischerNorm_fischerKernel_sq`, `MvPolynomial.norm_eval_le_of_isHomogeneous`
- `MvPolynomial.fischerInner_linearSubst_of_transpose_mul_eq_one`,
  `MvPolynomial.fischerNorm_linearSubst_of_transpose_mul_eq_one`
-/

@[expose] public section

open Matrix

namespace MvPolynomial

/-! ### 4. Coordinate Adjointness, Laplacian Adjointness, and Orthogonal Fischer Splitting -/

section BilinearAdjoint
variable {σ R : Type*} [CommSemiring R]

/-- Coordinate adjointness for `fischerBilin`: `⟨X_i * p, q⟩_{F, R} = ⟨p, ∂_i q⟩_{F, R}`. -/
theorem fischerBilin_X_mul_left (i : σ) (p q : MvPolynomial σ R) :
    fischerBilin σ R (X i * p) q = fischerBilin σ R p (pderiv i q) := by
  rw [← constantCoeff_diffOp_eq_fischerBilin, ← constantCoeff_diffOp_eq_fischerBilin,
    mul_comm (X i) p, diffOp_mul, mul_apply_eq_comp, diffOp_X]; rfl

/-- Right coordinate adjointness for `fischerBilin`: `⟨∂_i p, q⟩_{F, R} = ⟨p, X_i * q⟩_{F, R}`. -/
theorem fischerBilin_pderiv_left (i : σ) (p q : MvPolynomial σ R) :
    fischerBilin σ R (pderiv i p) q = fischerBilin σ R p (X i * q) := by
  rw [fischerBilin_comm, ← fischerBilin_X_mul_left, fischerBilin_comm]

/-- Laplacian–`normSq` adjointness for `fischerBilin`: `⟨r^2 * p, q⟩_{F, R} = ⟨p, Δ q⟩_{F, R}`. -/
theorem fischerBilin_normSq_mul_left [Fintype σ] (p q : MvPolynomial σ R) :
    fischerBilin σ R (normSq σ R * p) q = fischerBilin σ R p (laplacian q) := by
  rw [normSq_def, Finset.sum_mul, map_sum, LinearMap.coe_sum, Finset.sum_apply,
    laplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [sq, mul_assoc, fischerBilin_X_mul_left, fischerBilin_X_mul_left]

end BilinearAdjoint

section SesquilinearAdjoint
variable {σ 𝕜 : Type*} [RCLike 𝕜]

/-- Coordinate multiplication is adjoint to formal partial differentiation:
`⟨X_i * p, q⟩_F = ⟨p, ∂_i q⟩_F`. -/
theorem fischerInner_X_mul_left (i : σ) (p q : MvPolynomial σ 𝕜) :
    fischerInner (X i * p) q = fischerInner p (pderiv i q) := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_mul, map_X,
    fischerBilin_X_mul_left, ← fischerInner_eq_fischerBilin_map_conj]

/-- Partial differentiation is adjoint to coordinate multiplication:
`⟨∂_i p, q⟩_F = ⟨p, X_i * q⟩_F`. -/
theorem fischerInner_pderiv_left (i : σ) (p q : MvPolynomial σ 𝕜) :
    fischerInner (pderiv i p) q = fischerInner p (X i * q) := by
  rw [← fischerInner_conj_symm, ← fischerInner_X_mul_left, fischerInner_conj_symm]

/-- **Creation-annihilation Fischer norm identity**:
`‖X_i * p‖_F ^ 2 = ‖∂_i p‖_F ^ 2 + ‖p‖_F ^ 2`. -/
theorem fischerNorm_X_mul_sq (i : σ) (p : MvPolynomial σ 𝕜) :
    fischerNorm (X i * p) ^ 2 = fischerNorm (pderiv i p) ^ 2 + fischerNorm p ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_add, ← fischerInner_self_eq_fischerNorm_sq,
    ← fischerInner_self_eq_fischerNorm_sq, ← fischerInner_self_eq_fischerNorm_sq,
    fischerInner_X_mul_left, pderiv_mul, pderiv_X_self, one_mul, fischerInner_add_right,
    ← fischerInner_pderiv_left, add_comm]

/-- Laplacian–`normSq` adjointness: `⟨r^2 * p, q⟩_F = ⟨p, Δ q⟩_F`. -/
theorem fischerInner_normSq_mul_left [Fintype σ] (p q : MvPolynomial σ 𝕜) :
    fischerInner (normSq σ 𝕜 * p) q = fischerInner p (laplacian q) := by
  have hmap : map (starRingEnd 𝕜) (normSq σ 𝕜) = normSq σ 𝕜 := by simp [normSq_def]
  rw [fischerInner_eq_fischerBilin_map_conj, map_mul, hmap,
    fischerBilin_normSq_mul_left, ← fischerInner_eq_fischerBilin_map_conj]

/-- Laplacian–`normSq` adjointness in the first slot: `⟨Δ p, q⟩_F = ⟨p, r^2 * q⟩_F`. -/
theorem fischerInner_laplacian_left [Fintype σ] (p q : MvPolynomial σ 𝕜) :
    fischerInner (laplacian p) q = fischerInner p (normSq σ 𝕜 * q) := by
  rw [← fischerInner_conj_symm, ← fischerInner_normSq_mul_left, fischerInner_conj_symm]

/-- Every polynomial divisible by `r^2` is Fischer-orthogonal to every harmonic polynomial. -/
theorem fischerInner_normSq_mul_eq_zero_of_mem_harmonicSubmodule [Fintype σ] {d : ℕ}
    (q : MvPolynomial σ 𝕜) {h : MvPolynomial σ 𝕜} (hh : h ∈ harmonicSubmodule σ 𝕜 d) :
    fischerInner (normSq σ 𝕜 * q) h = 0 := by
  rw [fischerInner_normSq_mul_left, (mem_harmonicSubmodule_iff.mp hh).2, fischerInner_zero_right]

/-- Symmetric form: every harmonic polynomial is Fischer-orthogonal to `r^2 * q`. -/
theorem fischerInner_eq_zero_of_mem_harmonicSubmodule_normSq_mul [Fintype σ] {d : ℕ}
    {h : MvPolynomial σ 𝕜} (hh : h ∈ harmonicSubmodule σ 𝕜 d) (q : MvPolynomial σ 𝕜) :
    fischerInner h (normSq σ 𝕜 * q) = 0 := by
  rw [← fischerInner_conj_symm,
    fischerInner_normSq_mul_eq_zero_of_mem_harmonicSubmodule q hh, star_zero]

/-- **Pythagorean Fischer norm identity** for `p = h + r^2 * q` with `h` harmonic. -/
theorem fischerNorm_sq_eq_add_of_harmonic_add_normSq_mul [Fintype σ] {d : ℕ}
    {h p : MvPolynomial σ 𝕜} (hh : h ∈ harmonicSubmodule σ 𝕜 d) (q : MvPolynomial σ 𝕜)
    (hp : p = h + normSq σ 𝕜 * q) :
    fischerNorm p ^ 2 = fischerNorm h ^ 2 + fischerNorm (normSq σ 𝕜 * q) ^ 2 := by
  rw [hp]
  simpa only [← FischerSpace.toFischer_add, FischerSpace.norm_toFischer, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (FischerSpace.toFischer h)
      (FischerSpace.toFischer (normSq σ 𝕜 * q))
      (fischerInner_eq_zero_of_mem_harmonicSubmodule_normSq_mul hh q)

/-- **Orthogonal Fischer decomposition**: for nonempty finite `σ`, every
`p ∈ homogeneousSubmodule σ 𝕜 (e + 2)` decomposes uniquely as `p = h + r^2 * q` with
`h ∈ harmonicSubmodule σ 𝕜 (e + 2)` and `q ∈ homogeneousSubmodule σ 𝕜 e`. -/
theorem existsUnique_harmonic_add_normSq_mul [Fintype σ] [Nonempty σ] {e : ℕ}
    {p : MvPolynomial σ 𝕜} (hp : p ∈ homogeneousSubmodule σ 𝕜 (e + 2)) :
    ∃! hq : MvPolynomial σ 𝕜 × MvPolynomial σ 𝕜,
      hq.1 ∈ harmonicSubmodule σ 𝕜 (e + 2) ∧
        hq.2 ∈ homogeneousSubmodule σ 𝕜 e ∧ p = hq.1 + normSq σ 𝕜 * hq.2 := by
  rw [← harmonicSubmodule_sup_map_mulLeft_normSq e] at hp
  obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hp
  rw [LinearMap.mulLeft_apply] at hsum
  refine ⟨(h, q), ⟨hh, hq, hsum.symm⟩, fun ⟨h', q'⟩ ⟨hh', hq', hp'⟩ ↦ ?_⟩
  dsimp only at hh' hq' hp'
  have hdiff : h' - h = normSq σ 𝕜 * (q - q') := by linear_combination hp'.symm.trans hsum.symm
  have hzero : h' - h = 0 := Submodule.disjoint_def.mp disjoint_ker_laplacian_range_mulLeft_normSq
    _ (mem_harmonicSubmodule_iff.mp (Submodule.sub_mem _ hh' hh)).2
    ⟨q - q', hdiff.symm⟩
  have hq_mul : normSq σ 𝕜 * (q - q') = 0 := by rw [← hdiff, hzero]
  exact Prod.ext (sub_eq_zero.mp hzero)
    (sub_eq_zero.mp ((mul_eq_zero.mp hq_mul).resolve_left (normSq_ne_zero σ 𝕜))).symm

/-! ### 5. Reproducing Kernel on Homogeneous Spaces and Orthogonal Invariance -/

section ReproducingKernel
variable [Fintype σ]

/-- Normalized linear-form power kernel `L_{y, d}(X) = (d!)⁻¹ • (∑ i, C (star (y i)) * X i) ^ d`. -/
noncomputable def fischerKernel (y : σ → 𝕜) (d : ℕ) : MvPolynomial σ 𝕜 :=
  ((d.factorial : 𝕜)⁻¹) • (∑ i, C (star (y i)) * X i) ^ d

/-- Definitional expansion of `fischerKernel` as a normalized `d`-th power of a linear form. -/
theorem fischerKernel_def (y : σ → 𝕜) (d : ℕ) :
    fischerKernel y d = ((d.factorial : 𝕜)⁻¹) • (∑ i, C (star (y i)) * X i) ^ d := rfl

/-- `fischerKernel y d` belongs to `homogeneousSubmodule σ 𝕜 d`. -/
theorem fischerKernel_mem_homogeneousSubmodule (y : σ → 𝕜) (d : ℕ) :
    fischerKernel y d ∈ homogeneousSubmodule σ 𝕜 d := by
  rw [fischerKernel_def, show (∑ i, C (star (y i)) * X i : MvPolynomial σ 𝕜) =
    ∑ i, star (y i) • X i from Finset.sum_congr rfl fun _ _ ↦ (smul_eq_C_mul _ _).symm]
  exact Submodule.smul_mem _ _ (TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule _ d)

/-- `fischerKernel y d` is homogeneous of degree `d`. -/
theorem isHomogeneous_fischerKernel (y : σ → 𝕜) (d : ℕ) :
    (fischerKernel y d).IsHomogeneous d :=
  (mem_homogeneousSubmodule d _).mp (fischerKernel_mem_homogeneousSubmodule y d)

/-- Explicit monomial coefficients of `fischerKernel y d` via the multinomial theorem. -/
theorem coeff_fischerKernel (y : σ → 𝕜) (d : ℕ) (α : σ →₀ ℕ) :
    (fischerKernel y d).coeff α =
      if α.sum (fun _ m ↦ m) = d then
        ((multiFactorial α : 𝕜)⁻¹) * α.prod (fun i m ↦ star (y i) ^ m)
      else 0 := by
  rw [fischerKernel_def, AddMonoidAlgebra.coeff_smul_apply,
    show (∑ i, C (star (y i)) * X i : MvPolynomial σ 𝕜) = ∑ i, star (y i) • X i from
      Finset.sum_congr rfl fun _ _ ↦ (smul_eq_C_mul _ _).symm,
    coeff_linearCombination_X_pow_of_fintype, smul_eq_mul]
  split_ifs with hdeg
  · have hspec : (multiFactorial α : 𝕜) * (α.multinomial : 𝕜) = (d.factorial : 𝕜) := by
      exact_mod_cast (show multiFactorial α * α.multinomial = d.factorial by
        rw [Finsupp.multinomial_eq, multiFactorial_def]
        simpa [Finsupp.prod, Finsupp.sum] using
          (Nat.multinomial_spec α.support α).trans (congrArg Nat.factorial hdeg))
    have hfac_ne : (d.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hm_ne : (multiFactorial α : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    rw [← mul_assoc]
    exact congrArg (· * _) ((inv_mul_eq_iff_eq_mul₀ hfac_ne).mpr (by rw [← hspec]; field_simp))
  · simp

/-- **Reproducing property** on `homogeneousSubmodule σ 𝕜 d`: `⟨L_{y, d}, p⟩_F = eval y p`. -/
theorem fischerInner_fischerKernel_left (y : σ → 𝕜) {d : ℕ} {p : MvPolynomial σ 𝕜}
    (hp : p.IsHomogeneous d) : fischerInner (fischerKernel y d) p = eval y p := by
  classical
  let s := (fischerKernel y d).support ∪ p.support
  rw [fischerInner_def,
    Finset.sum_subset (Finset.subset_union_left : (fischerKernel y d).support ⊆ s)
      (fun α _ hα ↦ by rw [notMem_support_iff.mp hα, star_zero, mul_zero, zero_mul]),
    eval_eq, Finset.sum_subset (Finset.subset_union_right : p.support ⊆ s)
      (fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul])]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hpα : p.coeff α = 0
  · simp [hpα]
  have hdeg : α.sum (fun _ m ↦ m) = d := by
    simpa [Finsupp.sum] using (hp.degree_eq_sum_deg_support (mem_support_iff.mpr hpα)).symm
  have hm_ne : (multiFactorial α : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [coeff_fischerKernel, ite_eq_left hdeg, star_mul', star_inv₀, star_natCast,
    ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, Finsupp.prod, star_prod]
  simp_rw [star_pow, star_star]; ring

/-- Reproducing kernel Gram evaluation:
`⟨L_{y, d}, L_{x, d}⟩_F = (d!)⁻¹ * (∑ i, star (x i) * y i) ^ d`. -/
@[simp, grind =] theorem fischerInner_fischerKernel_fischerKernel (y x : σ → 𝕜) (d : ℕ) :
    fischerInner (fischerKernel y d) (fischerKernel x d) =
      ((d.factorial : 𝕜)⁻¹) * (∑ i, star (x i) * y i) ^ d := by
  rw [fischerInner_fischerKernel_left y (isHomogeneous_fischerKernel x d),
    fischerKernel_def, smul_eq_C_mul]; simp

/-- Squared Fischer norm of `fischerKernel`: `‖L_{y, d}‖_F ^ 2 = (d!)⁻¹ * (∑ i, ‖y i‖ ^ 2) ^ d`. -/
theorem fischerNorm_fischerKernel_sq (y : σ → 𝕜) (d : ℕ) :
    fischerNorm (fischerKernel y d) ^ 2 = ((d.factorial : ℝ)⁻¹) * (∑ i, ‖y i‖ ^ 2) ^ d := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← fischerInner_self_eq_fischerNorm_sq, fischerInner_fischerKernel_fischerKernel,
    RCLike.ofReal_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast, RCLike.ofReal_pow,
    RCLike.ofReal_sum]
  exact congrArg _ (congrArg (· ^ d) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]))

/-- **Pointwise evaluation bound** on `homogeneousSubmodule σ 𝕜 d`:
`‖eval y p‖ ≤ (√(d!))⁻¹ * (√(∑ i, ‖y i‖ ^ 2)) ^ d * ‖p‖_F`. -/
theorem norm_eval_le_of_isHomogeneous (y : σ → 𝕜) {d : ℕ} {p : MvPolynomial σ 𝕜}
    (hp : p.IsHomogeneous d) :
    ‖eval y p‖ ≤
      (Real.sqrt (d.factorial : ℝ))⁻¹ * (Real.sqrt (∑ i, ‖y i‖ ^ 2)) ^ d * fischerNorm p := by
  have hcs := norm_fischerInner_le (fischerKernel y d) p
  have hnn : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpow (m : ℕ) : Real.sqrt ((∑ i, ‖y i‖ ^ 2) ^ m) = (Real.sqrt (∑ i, ‖y i‖ ^ 2)) ^ m := by
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hnn k), ih, pow_succ]
  rwa [fischerInner_fischerKernel_left y hp,
    ← Real.sqrt_sq (fischerNorm_nonneg (fischerKernel y d)), fischerNorm_fischerKernel_sq,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, hpow d] at hcs

/-- Pullback of `fischerKernel y d` under `M.map (algebraMap ℝ 𝕜)` shifts `y` by `Mᵀ`. -/
theorem linearSubst_fischerKernel (M : Matrix σ σ ℝ) (y : σ → 𝕜) (d : ℕ) :
    linearSubst (M.map (algebraMap ℝ 𝕜)) (fischerKernel y d) =
      fischerKernel (Mᵀ.map (algebraMap ℝ 𝕜) *ᵥ y) d := by
  rw [fischerKernel_def, fischerKernel_def, map_smul, map_pow]; congr 2; rw [map_sum]
  simp_rw [show ∀ i : σ, linearSubst (M.map (algebraMap ℝ 𝕜)) (C (star (y i)) * X i) =
    ∑ j, C (star (y i) * M.map (algebraMap ℝ 𝕜) i j) * X j from fun i ↦ by
      rw [map_mul, algHom_C, algebraMap_eq, linearSubst_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← C_mul]]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; congr 2
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, star_sum, star_mul',
    RCLike.algebraMap_eq_ofReal, RCLike.star_def, RCLike.conj_ofReal, mul_comm]

/-- **Orthogonal invariance** of `fischerInner` under real matrices `M` satisfying `Mᵀ * M = 1`. -/
theorem fischerInner_linearSubst_of_transpose_mul_eq_one [DecidableEq σ] {M : Matrix σ σ ℝ}
    (hM : Mᵀ * M = 1) (p q : MvPolynomial σ 𝕜) :
    fischerInner (linearSubst (M.map (algebraMap ℝ 𝕜)) p)
      (linearSubst (M.map (algebraMap ℝ 𝕜)) q) = fischerInner p q := by
  have hMMt : M * Mᵀ = 1 := mul_eq_one_comm.mpr hM
  set M𝕜 := M.map (algebraMap ℝ 𝕜)
  set M𝕜t := Mᵀ.map (algebraMap ℝ 𝕜)
  have hker (d : ℕ) (y x : σ → 𝕜) :
      fischerInner (linearSubst M𝕜 (fischerKernel y d)) (linearSubst M𝕜 (fischerKernel x d)) =
        fischerInner (fischerKernel y d) (fischerKernel x d) := by
    rw [linearSubst_fischerKernel, linearSubst_fischerKernel,
      fischerInner_fischerKernel_fischerKernel, fischerInner_fischerKernel_fischerKernel]; congr 2
    let a : σ → σ → 𝕜 := fun i j ↦ algebraMap ℝ 𝕜 (M i j)
    have hentry (i k : σ) : ∑ j, a i j * a k j = if i = k then 1 else 0 := by
      simpa [a, Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
        congrArg (algebraMap ℝ 𝕜) (congrFun (congrFun hMMt i) k)
    have hstar_a (i j : σ) : star (a i j) = a i j := by
      simp [a, RCLike.algebraMap_eq_ofReal, RCLike.star_def, RCLike.conj_ofReal]
    calc ∑ j, star ((M𝕜t *ᵥ x) j) * (M𝕜t *ᵥ y) j
        = ∑ j, (∑ i, star (x i) * a i j) * (∑ k, a k j * y k) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [M𝕜t, a, mulVec, dotProduct, transpose_apply, Matrix.map_apply, star_sum]
            exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ by
              rw [star_mul', hstar_a, mul_comm])
      _ = ∑ i, ∑ k, star (x i) * (∑ j, a i j * a k j) * y k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i, star (x i) * y i := by simp [hentry]
  have hspan (d : ℕ) :
      Submodule.span 𝕜 (Set.range fun y : σ → 𝕜 ↦ fischerKernel y d) =
        homogeneousSubmodule σ 𝕜 d := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨y, hy⟩ ↦
      hy ▸ fischerKernel_mem_homogeneousSubmodule y d) ?_
    rw [← TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule (K := 𝕜) Set.univ
      (fun r hr ↦ MvPolynomial.funext fun x ↦ by simpa using hr x trivial) d]
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, -, rfl⟩; dsimp only
    have hfac : (d.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [show (∑ i, x i • X i : MvPolynomial σ 𝕜) ^ d =
      (d.factorial : 𝕜) • fischerKernel (fun i ↦ star (x i)) d by
        rw [fischerKernel_def, smul_smul, mul_inv_cancel₀ hfac, one_smul]
        exact congrArg (· ^ d) (Finset.sum_congr rfl fun _ _ ↦ by rw [star_star, smul_eq_C_mul])]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i ↦ star (x i), rfl⟩)
  have hhom_same (d : ℕ) {u v : MvPolynomial σ 𝕜}
      (hu : u ∈ homogeneousSubmodule σ 𝕜 d) (hv : v ∈ homogeneousSubmodule σ 𝕜 d) :
      fischerInner (linearSubst M𝕜 u) (linearSubst M𝕜 v) = fischerInner u v := by
    rw [← hspan d] at hu hv
    refine Submodule.span_induction
      (p := fun u _ ↦ fischerInner (linearSubst M𝕜 u) (linearSubst M𝕜 v) = fischerInner u v)
      (fun _ hu_mem ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by simp [map_add, fischerInner_add_left, ih₁, ih₂])
      (fun _ _ _ ih ↦ by simp [map_smul, fischerInner_smul_left, ih]) hu
    rcases hu_mem with ⟨y, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ fischerInner (linearSubst M𝕜 (fischerKernel y d)) (linearSubst M𝕜 v) =
        fischerInner (fischerKernel y d) v)
      (fun _ hv_mem ↦ by rcases hv_mem with ⟨x, rfl⟩; exact hker d y x) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by simp [map_add, fischerInner_add_right, ih₁, ih₂])
      (fun _ _ _ ih ↦ by simp [map_smul, fischerInner_smul_right, ih]) hv
  conv_lhs => rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q]
  conv_rhs => rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q]
  have hsum_l {n : ℕ} (f : ℕ → MvPolynomial σ 𝕜) (r : MvPolynomial σ 𝕜) :
      fischerInner (∑ a ∈ Finset.range n, f a) r = ∑ a ∈ Finset.range n, fischerInner (f a) r := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, fischerInner_add_left, ih, Finset.sum_range_succ]
  have hsum_r {n : ℕ} (r : MvPolynomial σ 𝕜) (g : ℕ → MvPolynomial σ 𝕜) :
      fischerInner r (∑ b ∈ Finset.range n, g b) = ∑ b ∈ Finset.range n, fischerInner r (g b) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, fischerInner_add_right, ih, Finset.sum_range_succ]
  rw [map_sum, map_sum, hsum_l, hsum_l]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsum_r, hsum_r]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have ha := homogeneousComponent_isHomogeneous a p
  have hb := homogeneousComponent_isHomogeneous b q
  rcases eq_or_ne a b with rfl | hab
  · exact hhom_same a ((mem_homogeneousSubmodule a _).mpr ha)
      ((mem_homogeneousSubmodule a _).mpr hb)
  · rw [(ha.linearSubst M𝕜).fischerInner_eq_zero_of_ne (hb.linearSubst M𝕜) hab,
      ha.fischerInner_eq_zero_of_ne hb hab]

/-- Orthogonal invariance of `fischerNorm` under real matrices `M` with `Mᵀ * M = 1`. -/
theorem fischerNorm_linearSubst_of_transpose_mul_eq_one [DecidableEq σ] {M : Matrix σ σ ℝ}
    (hM : Mᵀ * M = 1) (p : MvPolynomial σ 𝕜) :
    fischerNorm (linearSubst (M.map (algebraMap ℝ 𝕜)) p) = fischerNorm p := by
  have hsq : fischerNorm (linearSubst (M.map (algebraMap ℝ 𝕜)) p) ^ 2 = fischerNorm p ^ 2 := by
    rw [fischerNorm_sq_eq_re_fischerInner, fischerNorm_sq_eq_re_fischerInner,
      fischerInner_linearSubst_of_transpose_mul_eq_one hM]
  nlinarith [fischerNorm_nonneg (linearSubst (M.map (algebraMap ℝ 𝕜)) p), fischerNorm_nonneg p]

end ReproducingKernel
end SesquilinearAdjoint
end MvPolynomial
