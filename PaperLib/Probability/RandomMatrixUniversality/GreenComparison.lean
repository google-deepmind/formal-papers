module

public import TauCeti.Analysis.Matrix.Resolvent.Derivative
public import TauCeti.Analysis.Matrix.Resolvent.Stability
public import TauCeti.Probability.Moments.Lindeberg
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Symmetric Perturbations, Resolvent Derivatives, and Four-Moment Green Comparison

Off the real axis, the resolvent `R(s) = (A + s • B - z • 1)⁻¹` along a Hermitian line is `C^∞`
with closed-form iterated derivatives `(-1)^k k! R(s) (B R(s))^k` and Euclidean operator-norm
bounds controlled solely by `|Im z|⁻¹` and `‖B‖`. Combining these bounds with multivariate
Lindeberg coordinate replacement yields general `r`-moment and four-moment (`r = 4`) Green
function entry and normalized-trace comparison inequalities.

## Main declarations

- `Matrix.symmElementary`, `Matrix.skewHermitianElementary`, `Matrix.perturbedResolvent`,
  `Matrix.perturbedResolventTrace`, `Matrix.linearMatrixEnsemble`: Hermitian elementary directions,
  perturbed resolvent and normalized-trace curves, and linear random matrix ensembles.
- `Matrix.contDiff_perturbedResolvent`, `Matrix.iteratedDeriv_perturbedResolvent`,
  `Matrix.norm_iteratedDeriv_perturbedResolvent_le`,
  `Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le`,
  `Matrix.norm_iteratedDeriv_perturbedResolventTrace_le`: `C^∞` regularity, exact `k`-th derivative
  formulas, and uniform operator-norm, entrywise, real/imaginary, and normalized-trace bounds.
- `ProbabilityTheory.norm_integral_green_entry_sub_le`,
  `ProbabilityTheory.norm_integral_stieltjes_sub_le`,
  `ProbabilityTheory.norm_integral_green_entry_sub_le_four_moment`,
  `ProbabilityTheory.norm_integral_stieltjes_sub_le_four_moment`,
  `ProbabilityTheory.tendsto_integral_green_entry_sub_four_moment`,
  `ProbabilityTheory.tendsto_integral_stieltjes_sub_four_moment`: `r`-moment and four-moment Green
  function and Stieltjes comparison theorems and asymptotic universality corollaries.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped ContDiff Matrix.Norms.L2Operator

/-- The real normed algebra structure on complex square matrices induced by the Euclidean `L^2`
operator norm. -/
local instance instNormedAlgebraRealMatrixComplex (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace Matrix

section ElementaryAndCurves

variable {n : Type*}

section Decidable

variable [DecidableEq n]

/-- Real symmetric elementary matrix `S_{ij} ∈ M_n(ℂ)`, equal to `E_{ii}` on the diagonal and
`E_{ij} + E_{ji}` off the diagonal. -/
def symmElementary (i j : n) : Matrix n n ℂ :=
  if i = j then Matrix.single i i 1 else Matrix.single i j 1 + Matrix.single j i 1

/-- Definitional expansion of `Matrix.symmElementary`. -/
theorem symmElementary_def (i j : n) : symmElementary i j =
    if i = j then Matrix.single i i 1 else Matrix.single i j 1 + Matrix.single j i 1 := (rfl)

/-- On the diagonal `i = j`, `Matrix.symmElementary i i` equals `Matrix.single i i 1`. -/
@[simp, grind =] theorem symmElementary_self (i : n) :
    symmElementary i i = Matrix.single i i 1 := by simp [symmElementary_def]

/-- Off the diagonal `i ≠ j`, `Matrix.symmElementary i j` equals `E_{ij} + E_{ji}`. -/
@[simp, grind =] theorem symmElementary_of_ne {i j : n} (hij : i ≠ j) :
    symmElementary i j = Matrix.single i j 1 + Matrix.single j i 1 := by
  simp [symmElementary_def, hij]

/-- `Matrix.symmElementary` is symmetric in `(i, j)`. -/
theorem symmElementary_comm (i j : n) : symmElementary i j = symmElementary j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [symmElementary_of_ne hij, symmElementary_of_ne (Ne.symm hij), add_comm]

/-- Every real symmetric elementary matrix `S_{ij}` is Hermitian. -/
theorem isHermitian_symmElementary (i j : n) : (symmElementary i j).IsHermitian := by
  by_cases hij : i = j
  · subst hij; simp [IsHermitian, conjTranspose_single]
  · rw [symmElementary_of_ne hij, IsHermitian, conjTranspose_add, conjTranspose_single,
      conjTranspose_single, star_one, add_comm]

/-- Imaginary Hermitian elementary matrix `A_{ij} ∈ M_n(ℂ)`, equal to `0` on the diagonal and
`i (E_{ij} - E_{ji})` off the diagonal. -/
def skewHermitianElementary (i j : n) : Matrix n n ℂ :=
  if i = j then 0 else Complex.I • (Matrix.single i j 1 - Matrix.single j i 1)

/-- Definitional expansion of `Matrix.skewHermitianElementary`. -/
theorem skewHermitianElementary_def (i j : n) : skewHermitianElementary i j =
    if i = j then 0 else Complex.I • (Matrix.single i j 1 - Matrix.single j i 1) := (rfl)

/-- On the diagonal `i = j`, `Matrix.skewHermitianElementary i i` vanishes. -/
@[simp, grind =] theorem skewHermitianElementary_self (i : n) :
    skewHermitianElementary i i = 0 := by simp [skewHermitianElementary_def]

/-- Off the diagonal `i ≠ j`, `Matrix.skewHermitianElementary i j` equals `i (E_{ij} - E_{ji})`. -/
@[simp, grind =] theorem skewHermitianElementary_of_ne {i j : n} (hij : i ≠ j) :
    skewHermitianElementary i j = Complex.I • (Matrix.single i j 1 - Matrix.single j i 1) := by
  simp [skewHermitianElementary_def, hij]

/-- Swapping `(i, j)` negates `Matrix.skewHermitianElementary`. -/
theorem skewHermitianElementary_swap (i j : n) :
    skewHermitianElementary j i = -skewHermitianElementary i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [skewHermitianElementary_of_ne (Ne.symm hij), skewHermitianElementary_of_ne hij,
      ← smul_neg, neg_sub]

/-- Every imaginary Hermitian elementary matrix `A_{ij}` is Hermitian. -/
theorem isHermitian_skewHermitianElementary (i j : n) :
    (skewHermitianElementary i j).IsHermitian := by
  by_cases hij : i = j
  · subst hij; simp [isHermitian_zero]
  · rw [skewHermitianElementary_of_ne hij, IsHermitian, conjTranspose_smul,
      conjTranspose_sub, conjTranspose_single, conjTranspose_single, star_one,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- Non-degeneracy witness on `Fin 2`: off-diagonal and diagonal real symmetric elementary matrices
are distinct, and the off-diagonal imaginary Hermitian elementary matrix is nonzero. -/
theorem symmElementary_fin_two_ne_and_skewHermitianElementary_ne_zero :
    symmElementary (0 : Fin 2) 1 ≠ symmElementary 0 0 ∧
      skewHermitianElementary (0 : Fin 2) 1 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 := congrFun (congrFun h 0) 1; simp at h01
  · have h01 := congrFun (congrFun h 0) 1; simp [Complex.I_ne_zero] at h01

end Decidable

section ResolventCurves

variable [Fintype n] [DecidableEq n]

/-- Perturbed resolvent curve `R_{A,B,z}(t) = (A + t • B - z • 1)⁻¹` along a Hermitian line. -/
def perturbedResolvent (A B : Matrix n n ℂ) (z : ℂ) (t : ℝ) : Matrix n n ℂ :=
  (A + t • B - z • 1)⁻¹

/-- Definitional expansion of `Matrix.perturbedResolvent`. -/
theorem perturbedResolvent_def (A B : Matrix n n ℂ) (z : ℂ) (t : ℝ) :
    perturbedResolvent A B z t = (A + t • B - z • 1)⁻¹ := (rfl)

/-- At `t = 0`, `Matrix.perturbedResolvent A B z 0` equals `(A - z • 1)⁻¹`. -/
@[simp, grind =] theorem perturbedResolvent_zero (A B : Matrix n n ℂ) (z : ℂ) :
    perturbedResolvent A B z 0 = (A - z • 1)⁻¹ := by simp [perturbedResolvent_def]

/-- Normalized trace curve `g_{A,B,z}(t) = (card n)⁻¹ * tr R_{A,B,z}(t)`, defaulting to `0` when
`n` is empty. -/
def perturbedResolventTrace (A B : Matrix n n ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  ((Fintype.card n : ℂ)⁻¹) * (perturbedResolvent A B z t).trace

/-- Definitional expansion of `Matrix.perturbedResolventTrace`. -/
theorem perturbedResolventTrace_def (A B : Matrix n n ℂ) (z : ℂ) (t : ℝ) :
    perturbedResolventTrace A B z t =
      ((Fintype.card n : ℂ)⁻¹) * (perturbedResolvent A B z t).trace := (rfl)

/-- At `t = 0`, `Matrix.perturbedResolventTrace A B z 0` is the normalized trace of
`(A - z • 1)⁻¹`. -/
@[simp, grind =] theorem perturbedResolventTrace_zero (A B : Matrix n n ℂ) (z : ℂ) :
    perturbedResolventTrace A B z 0 = ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace := by
  simp [perturbedResolventTrace_def]

end ResolventCurves

section LinearEnsemble

/-- Linear random matrix ensemble `W_{A₀, E}(x) = A₀ + ∑ u, x u • E u` indexed by a finite
coordinate set `ι`. -/
def linearMatrixEnsemble {ι : Type*} [Fintype ι]
    (A₀ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) (x : ι → ℝ) : Matrix n n ℂ :=
  A₀ + ∑ u, x u • E u

/-- Definitional expansion of `Matrix.linearMatrixEnsemble`. -/
theorem linearMatrixEnsemble_def {ι : Type*} [Fintype ι]
    (A₀ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) (x : ι → ℝ) :
    linearMatrixEnsemble A₀ E x = A₀ + ∑ u, x u • E u := (rfl)

/-- At the zero coordinate vector `x = 0`, `Matrix.linearMatrixEnsemble A₀ E 0` equals `A₀`. -/
@[simp, grind =] theorem linearMatrixEnsemble_zero {ι : Type*} [Fintype ι]
    (A₀ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) : linearMatrixEnsemble A₀ E 0 = A₀ := by
  simp [linearMatrixEnsemble_def]

/-- Updating a single coordinate `u` in `Matrix.linearMatrixEnsemble` splits off `s • E u`. -/
@[simp, grind =] theorem linearMatrixEnsemble_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) (x : ι → ℝ) (u : ι) (s : ℝ) :
    linearMatrixEnsemble A₀ E (Function.update x u s) =
      (A₀ + ∑ v ∈ Finset.univ.erase u, x v • E v) + s • E u := by
  rw [linearMatrixEnsemble_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    Function.update_self]
  have hsum : ∑ v ∈ Finset.univ.erase u, Function.update x u s v • E v =
      ∑ v ∈ Finset.univ.erase u, x v • E v :=
    Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hsum, add_comm (s • E u), add_assoc]

/-- If `A₀` and all coordinate directions `E u` are Hermitian, every realization of
`linearMatrixEnsemble A₀ E x` is Hermitian. -/
theorem isHermitian_linearMatrixEnsemble {ι : Type*} [Fintype ι]
    {A₀ : Matrix n n ℂ} {E : ι → Matrix n n ℂ}
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (x : ι → ℝ) :
    (linearMatrixEnsemble A₀ E x).IsHermitian := by
  rw [linearMatrixEnsemble_def]; refine hA₀.add ?_
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun u _ ↦ ((hE u).smul (by simp [IsSelfAdjoint])).eq

end LinearEnsemble

section ElementaryNorms

variable [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanCLM_single_add_le
    {i j : n} (hij : i ≠ j) (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1) :
    ‖c₁ • Matrix.single i j (1 : ℂ) + c₂ • Matrix.single j i (1 : ℂ)‖ ≤ 1 := by
  set M := c₁ • Matrix.single i j (1 : ℂ) + c₂ • Matrix.single j i (1 : ℂ)
  rw [← l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (n := n) (𝕜 := ℂ) M).opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hv_apply (k : n) : ((toEuclideanCLM (n := n) (𝕜 := ℂ) M v).ofLp k) =
      if k = i then c₁ * v.ofLp j else if k = j then c₂ * v.ofLp i else 0 := by
    rw [ofLp_toEuclideanCLM]
    simp only [M, add_mulVec, smul_mulVec, single_mulVec_eq, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M v).ofLp k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hv_apply]
      simp [(Finset.mem_erase.mp hk).1, Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2]
  have hi : ((toEuclideanCLM (n := n) (𝕜 := ℂ) M v).ofLp i) = c₁ * v.ofLp j := by
    rw [hv_apply]; simp
  have hj : ((toEuclideanCLM (n := n) (𝕜 := ℂ) M v).ofLp j) = c₂ * v.ofLp i := by
    rw [hv_apply]; simp [hij.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
    hrest, add_zero, hi, hj, norm_mul, hc₁, one_mul, norm_mul, hc₂, one_mul,
    ← Finset.sum_pair (f := fun k ↦ ‖v.ofLp k‖ ^ 2) (Ne.symm hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- The Euclidean `L^2` operator norm of `symmElementary i j` is at most `1`. -/
theorem l2_opNorm_symmElementary_le_one (i j : n) : ‖symmElementary i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij; rw [symmElementary_self, ← l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.single i i 1)).opNorm_le_bound
      zero_le_one fun v ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hv_apply (k : n) : ((toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.single i i 1) v).ofLp k) =
        if k = i then v.ofLp i else 0 := by
      rw [ofLp_toEuclideanCLM, single_mulVec_eq, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, one_mul]
    simp_rw [hv_apply]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, ‖if k = i then v.ofLp i else 0‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [show ‖if i = i then v.ofLp i else 0‖ ^ 2 = ‖v.ofLp i‖ ^ 2 by simp, hrest, add_zero]
    exact Finset.single_le_sum (f := fun k ↦ ‖v.ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · rw [symmElementary_of_ne hij]
    simpa using norm_toEuclideanCLM_single_add_le hij 1 1 norm_one norm_one

/-- The Euclidean `L^2` operator norm of `symmElementary i j` equals `1`. -/
@[simp] theorem l2_opNorm_symmElementary_eq_one (i j : n) : ‖symmElementary i j‖ = 1 := by
  refine le_antisymm (l2_opNorm_symmElementary_le_one i j) ?_
  calc (1 : ℝ) = ‖symmElementary i j i j‖ := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
    _ ≤ ‖symmElementary i j‖ := norm_apply_le_l2_opNorm (symmElementary i j) i j

/-- The Euclidean `L^2` operator norm of `skewHermitianElementary i j` is at most `1`. -/
theorem l2_opNorm_skewHermitianElementary_le_one (i j : n) :
    ‖skewHermitianElementary i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [skewHermitianElementary_of_ne hij, smul_sub, sub_eq_add_neg, ← neg_smul]
    exact norm_toEuclideanCLM_single_add_le hij Complex.I (-Complex.I) Complex.norm_I (by simp)

/-- Off the diagonal (`i ≠ j`), `skewHermitianElementary i j` has Euclidean `L^2` operator norm
equal to `1`. -/
theorem l2_opNorm_skewHermitianElementary_eq_one {i j : n} (hij : i ≠ j) :
    ‖skewHermitianElementary i j‖ = 1 := by
  refine le_antisymm (l2_opNorm_skewHermitianElementary_le_one i j) ?_
  calc (1 : ℝ) = ‖skewHermitianElementary i j i j‖ := by simp [hij, Ne.symm hij]
    _ ≤ ‖skewHermitianElementary i j‖ := norm_apply_le_l2_opNorm (skewHermitianElementary i j) i j

end ElementaryNorms

end ElementaryAndCurves

section IteratedDerivatives

private lemma isHermitian_add_smul {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : (A + t • B).IsHermitian :=
  hA.add (hB.smul (by simp [IsSelfAdjoint]))

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {z : ℂ}

private def entryCLM (p q : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  (entryLinearMap ℝ ℂ p q).toContinuousLinearMap

private def normalizedTraceCLM : Matrix n n ℂ →L[ℝ] ℂ :=
  (((Fintype.card n : ℂ)⁻¹ • traceLinearMap n ℝ ℂ)).toContinuousLinearMap

private lemma normalizedTraceCLM_comp_perturbedResolvent :
    normalizedTraceCLM ∘ perturbedResolvent A B z = perturbedResolventTrace A B z := by
  funext t; simp [normalizedTraceCLM, perturbedResolventTrace_def]

/-- Along a Hermitian line `t ↦ A + t • B` with `z.im ≠ 0`, the Euclidean operator norm of
`perturbedResolvent A B z t` is at most `|z.im|⁻¹`. -/
theorem l2_opNorm_perturbedResolvent_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (t : ℝ) : ‖perturbedResolvent A B z t‖ ≤ |z.im|⁻¹ := by
  rw [perturbedResolvent_def]; exact (isHermitian_add_smul hA hB t).l2_opNorm_inv_sub_smul_one_le hz

/-- First derivative of `perturbedResolvent A B z` along `t : ℝ`. -/
theorem hasDerivAt_perturbedResolvent (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (t : ℝ) :
    HasDerivAt (perturbedResolvent A B z)
      (-(perturbedResolvent A B z t * B * perturbedResolvent A B z t)) t := by
  rw [perturbedResolvent_def A B z t, funext (perturbedResolvent_def A B z)]
  exact hA.hasDerivAt_inv_add_smul_sub_smul_one hB t hz

/-- Off the real axis (`z.im ≠ 0`), `perturbedResolvent A B z` is `C^∞` on `ℝ`. -/
theorem contDiff_perturbedResolvent (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : z.im ≠ 0) :
    ContDiff ℝ ∞ (perturbedResolvent A B z) := by
  rw [contDiff_iff_contDiffAt]; intro t
  obtain ⟨u, hu⟩ := (isHermitian_add_smul hA hB t).isUnit_sub_smul_one_of_im_ne_zero hz
  have hsmul : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s • B) t :=
    ContDiffAt.smul (n := ∞) contDiffAt_id contDiffAt_const
  have hlin : ContDiffAt ℝ ∞ (fun s : ℝ ↦ A + s • B - z • (1 : Matrix n n ℂ)) t :=
    (contDiffAt_const.add hsmul).sub contDiffAt_const
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (A + t • B - z • (1 : Matrix n n ℂ)) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  have heq : (Ring.inverse ∘ fun s : ℝ ↦ A + s • B - z • (1 : Matrix n n ℂ)) =
      perturbedResolvent A B z := by
    funext s; rw [Function.comp_apply, perturbedResolvent_def, Matrix.nonsing_inv_eq_ringInverse]
  exact heq ▸ hinv.comp t hlin

/-- Every matrix entry `t ↦ perturbedResolvent A B z t p q` is `C^∞` on `ℝ` for `z.im ≠ 0`. -/
theorem contDiff_perturbedResolvent_apply (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (p q : n) : ContDiff ℝ ∞ (fun t ↦ perturbedResolvent A B z t p q) :=
  (entryCLM p q).contDiff.comp (contDiff_perturbedResolvent hA hB hz)

/-- The real part `t ↦ (perturbedResolvent A B z t p q).re` is `C^∞` on `ℝ` for `z.im ≠ 0`. -/
theorem contDiff_perturbedResolvent_apply_re (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (p q : n) : ContDiff ℝ ∞ (fun t ↦ (perturbedResolvent A B z t p q).re) :=
  Complex.reCLM.contDiff.comp (contDiff_perturbedResolvent_apply hA hB hz p q)

/-- The imaginary part `t ↦ (perturbedResolvent A B z t p q).im` is `C^∞` on `ℝ` for `z.im ≠ 0`. -/
theorem contDiff_perturbedResolvent_apply_im (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (p q : n) : ContDiff ℝ ∞ (fun t ↦ (perturbedResolvent A B z t p q).im) :=
  Complex.imCLM.contDiff.comp (contDiff_perturbedResolvent_apply hA hB hz p q)

/-- The normalized trace curve `perturbedResolventTrace A B z` is `C^∞` on `ℝ` for `z.im ≠ 0`. -/
theorem contDiff_perturbedResolventTrace (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) : ContDiff ℝ ∞ (perturbedResolventTrace A B z) := by
  rw [← normalizedTraceCLM_comp_perturbedResolvent]
  exact normalizedTraceCLM.contDiff.comp (contDiff_perturbedResolvent hA hB hz)

/-- The real part `t ↦ (perturbedResolventTrace A B z t).re` is `C^∞` on `ℝ` for `z.im ≠ 0`. -/
theorem contDiff_perturbedResolventTrace_re (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) : ContDiff ℝ ∞ (fun t ↦ (perturbedResolventTrace A B z t).re) :=
  Complex.reCLM.contDiff.comp (contDiff_perturbedResolventTrace hA hB hz)

/-- The imaginary part `t ↦ (perturbedResolventTrace A B z t).im` is `C^∞` on `ℝ` for `z.im ≠ 0`. -/
theorem contDiff_perturbedResolventTrace_im (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) : ContDiff ℝ ∞ (fun t ↦ (perturbedResolventTrace A B z t).im) :=
  Complex.imCLM.contDiff.comp (contDiff_perturbedResolventTrace hA hB hz)

private lemma hasDerivAt_mul_pow_resolvent (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun s ↦ perturbedResolvent A B z s * (B * perturbedResolvent A B z s) ^ k)
        (-((k + 1 : ℂ) •
          (perturbedResolvent A B z t * (B * perturbedResolvent A B z t) ^ (k + 1)))) t
  | 0, t => by simpa [pow_zero, pow_one, mul_assoc] using hasDerivAt_perturbedResolvent hA hB hz t
  | k + 1, t => by
    let R := perturbedResolvent A B z
    have hPk := hasDerivAt_mul_pow_resolvent hA hB hz k t
    have hBR : HasDerivAt (fun s ↦ B * R s) (-(B * R t * B * R t)) t := by
      simpa [R, mul_assoc] using (hasDerivAt_perturbedResolvent hA hB hz t).const_mul B
    have hprod := HasDerivAt.fun_mul hPk hBR
    have hfn : (fun s ↦ (R s * (B * R s) ^ k) * (B * R s)) =
        fun s ↦ R s * (B * R s) ^ (k + 1) := by funext s; rw [pow_succ, mul_assoc]
    have hval : (-((k + 1 : ℂ) • (R t * (B * R t) ^ (k + 1)))) * (B * R t) +
        (R t * (B * R t) ^ k) * (-(B * R t * B * R t)) =
        -(((k + 1 : ℕ) + 1 : ℂ) • (R t * (B * R t) ^ (k + 2))) := by
      have h1 : (-((k + 1 : ℂ) • (R t * (B * R t) ^ (k + 1)))) * (B * R t) =
          -((k + 1 : ℂ) • (R t * (B * R t) ^ (k + 2))) := by
        rw [neg_mul, smul_mul_assoc, mul_assoc, ← pow_succ]
      have h2 : (R t * (B * R t) ^ k) * (-(B * R t * B * R t)) =
          -((1 : ℂ) • (R t * (B * R t) ^ (k + 2))) := by
        rw [mul_neg, one_smul]; congr 1
        calc (R t * (B * R t) ^ k) * (B * R t * B * R t)
            = R t * (((B * R t) ^ k * (B * R t)) * (B * R t)) := by simp [mul_assoc]
          _ = R t * (B * R t) ^ (k + 2) := by rw [← pow_succ, ← pow_succ]
      rw [h1, h2, ← neg_add, ← add_smul, Nat.cast_add, Nat.cast_one]
    rw [hfn] at hprod; exact hprod.congr_deriv hval

/-- Exact `k`-th derivative formula for `perturbedResolvent A B z`:
`(d^k / dt^k) R(t) = (-1)^k k! R(t) (B R(t))^k`. -/
theorem iteratedDeriv_perturbedResolvent (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (perturbedResolvent A B z) t =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) •
        (perturbedResolvent A B z t * (B * perturbedResolvent A B z t) ^ k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (perturbedResolvent A B z) =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) •
        fun s ↦ perturbedResolvent A B z s * (B * perturbedResolvent A B z s) ^ k from funext ih]
    rw [((hasDerivAt_mul_pow_resolvent hA hB hz k t).const_smul
      ((-1 : ℂ) ^ k * (k.factorial : ℂ))).deriv, smul_neg, ← neg_smul, smul_smul]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Entrywise `k`-th derivative formula for `perturbedResolvent A B z`. -/
theorem iteratedDeriv_perturbedResolvent_apply (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) (p q : n) :
    iteratedDeriv k (fun s ↦ perturbedResolvent A B z s p q) t =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) *
        (perturbedResolvent A B z t * (B * perturbedResolvent A B z t) ^ k) p q := by
  have hc := (entryCLM p q).iteratedDeriv_comp_left
    ((contDiff_perturbedResolvent hA hB hz).contDiffAt (x := t)) (i := k) (by exact_mod_cast le_top)
  simpa [entryCLM, Function.comp_def, iteratedDeriv_perturbedResolvent hA hB hz k t] using hc

/-- Normalized-trace `k`-th derivative formula for `perturbedResolventTrace A B z`. -/
theorem iteratedDeriv_perturbedResolventTrace (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (perturbedResolventTrace A B z) t =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) *
        (((Fintype.card n : ℂ)⁻¹) *
          (perturbedResolvent A B z t * (B * perturbedResolvent A B z t) ^ k).trace) := by
  have hc := normalizedTraceCLM.iteratedDeriv_comp_left
    ((contDiff_perturbedResolvent hA hB hz).contDiffAt (x := t)) (i := k) (by exact_mod_cast le_top)
  rw [← normalizedTraceCLM_comp_perturbedResolvent, hc,
    iteratedDeriv_perturbedResolvent hA hB hz k t]
  simp [normalizedTraceCLM, mul_left_comm, mul_assoc]

private lemma norm_mul_pow_le (R M : Matrix n n ℂ) : ∀ k : ℕ, ‖R * M ^ k‖ ≤ ‖R‖ * ‖M‖ ^ k
  | 0 => by simp
  | k + 1 => by
    calc ‖R * M ^ (k + 1)‖ = ‖(R * M ^ k) * M‖ := by rw [pow_succ, mul_assoc]
      _ ≤ ‖R * M ^ k‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ (‖R‖ * ‖M‖ ^ k) * ‖M‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_pow_le R M k) (norm_nonneg M)
      _ = ‖R‖ * ‖M‖ ^ (k + 1) := by rw [pow_succ, mul_assoc]

/-- Uniform Euclidean operator-norm bound on the `k`-th derivative of `perturbedResolvent A B z`. -/
theorem norm_iteratedDeriv_perturbedResolvent_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (perturbedResolvent A B z) t‖ ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) := by
  rw [iteratedDeriv_perturbedResolvent hA hB hz k t, norm_smul,
    show ‖(-1 : ℂ) ^ k * (k.factorial : ℂ)‖ = (k.factorial : ℝ) by simp]
  have hR := l2_opNorm_perturbedResolvent_le hA hB hz t
  have hBR : ‖B * perturbedResolvent A B z t‖ ≤ ‖B‖ * |z.im|⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg B))
  calc (k.factorial : ℝ) * ‖perturbedResolvent A B z t * (B * perturbedResolvent A B z t) ^ k‖
      ≤ (k.factorial : ℝ) * (‖perturbedResolvent A B z t‖ * ‖B * perturbedResolvent A B z t‖ ^ k) :=
        by gcongr; exact norm_mul_pow_le _ _ k
    _ ≤ (k.factorial : ℝ) * (|z.im|⁻¹ * (‖B‖ * |z.im|⁻¹) ^ k) := by gcongr
    _ = (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) := by rw [mul_pow, pow_succ]; ring

/-- Uniform bound on the `k`-th derivative of each entry `(p, q)` of `perturbedResolvent A B z`. -/
theorem norm_iteratedDeriv_perturbedResolvent_apply_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) (p q : n) :
    ‖iteratedDeriv k (fun s ↦ perturbedResolvent A B z s p q) t‖ ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) := by
  have hc := (entryCLM p q).iteratedDeriv_comp_left
    ((contDiff_perturbedResolvent hA hB hz).contDiffAt (x := t)) (i := k) (by exact_mod_cast le_top)
  have heq : iteratedDeriv k (fun s ↦ perturbedResolvent A B z s p q) t =
      (iteratedDeriv k (perturbedResolvent A B z) t) p q := by
    simpa [entryCLM, Function.comp_def] using hc
  rw [heq]
  exact (norm_apply_le_l2_opNorm _ p q).trans
    (norm_iteratedDeriv_perturbedResolvent_le hA hB hz k t)

/-- Uniform bound on the `k`-th derivative of `perturbedResolventTrace A B z`. -/
theorem norm_iteratedDeriv_perturbedResolventTrace_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (perturbedResolventTrace A B z) t‖ ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) := by
  have hc := normalizedTraceCLM.iteratedDeriv_comp_left
    ((contDiff_perturbedResolvent hA hB hz).contDiffAt (x := t)) (i := k) (by exact_mod_cast le_top)
  rw [← normalizedTraceCLM_comp_perturbedResolvent, hc]
  exact (norm_normalized_trace_le_l2_opNorm _).trans
    (norm_iteratedDeriv_perturbedResolvent_le hA hB hz k t)

private lemma abs_iteratedDeriv_re_le_of_norm {g : ℝ → ℂ} {k : ℕ} {t B : ℝ}
    (hg : ContDiff ℝ ∞ g) (hnorm : ‖iteratedDeriv k g t‖ ≤ B) :
    |iteratedDeriv k (fun s ↦ (g s).re) t| ≤ B := by
  have hc := Complex.reCLM.iteratedDeriv_comp_left (hg.contDiffAt (x := t))
    (i := k) (by exact_mod_cast le_top)
  rw [show iteratedDeriv k (fun s ↦ (g s).re) t = (iteratedDeriv k g t).re by
    simpa [Function.comp_def] using hc]
  exact (Complex.abs_re_le_norm _).trans hnorm

private lemma abs_iteratedDeriv_im_le_of_norm {g : ℝ → ℂ} {k : ℕ} {t B : ℝ}
    (hg : ContDiff ℝ ∞ g) (hnorm : ‖iteratedDeriv k g t‖ ≤ B) :
    |iteratedDeriv k (fun s ↦ (g s).im) t| ≤ B := by
  have hc := Complex.imCLM.iteratedDeriv_comp_left (hg.contDiffAt (x := t))
    (i := k) (by exact_mod_cast le_top)
  rw [show iteratedDeriv k (fun s ↦ (g s).im) t = (iteratedDeriv k g t).im by
    simpa [Function.comp_def] using hc]
  exact (Complex.abs_im_le_norm _).trans hnorm

/-- Uniform bound on the `k`-th derivative of the real part of `perturbedResolvent A B z s p q`. -/
theorem abs_iteratedDeriv_perturbedResolvent_apply_re_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) (p q : n) :
    |iteratedDeriv k (fun s ↦ (perturbedResolvent A B z s p q).re) t| ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) :=
  abs_iteratedDeriv_re_le_of_norm (contDiff_perturbedResolvent_apply hA hB hz p q)
    (norm_iteratedDeriv_perturbedResolvent_apply_le hA hB hz k t p q)

/-- Uniform bound on the `k`-th derivative of the imaginary part of
`perturbedResolvent A B z s p q`. -/
theorem abs_iteratedDeriv_perturbedResolvent_apply_im_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) (p q : n) :
    |iteratedDeriv k (fun s ↦ (perturbedResolvent A B z s p q).im) t| ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) :=
  abs_iteratedDeriv_im_le_of_norm (contDiff_perturbedResolvent_apply hA hB hz p q)
    (norm_iteratedDeriv_perturbedResolvent_apply_le hA hB hz k t p q)

/-- Uniform bound on the `k`-th derivative of the real part of `perturbedResolventTrace A B z`. -/
theorem abs_iteratedDeriv_perturbedResolventTrace_re_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun s ↦ (perturbedResolventTrace A B z s).re) t| ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) :=
  abs_iteratedDeriv_re_le_of_norm (contDiff_perturbedResolventTrace hA hB hz)
    (norm_iteratedDeriv_perturbedResolventTrace_le hA hB hz k t)

/-- Uniform bound on the `k`-th derivative of the imaginary part of
`perturbedResolventTrace A B z`. -/
theorem abs_iteratedDeriv_perturbedResolventTrace_im_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun s ↦ (perturbedResolventTrace A B z s).im) t| ≤
      (k.factorial : ℝ) * ‖B‖ ^ k * |z.im|⁻¹ ^ (k + 1) :=
  abs_iteratedDeriv_im_le_of_norm (contDiff_perturbedResolventTrace hA hB hz)
    (norm_iteratedDeriv_perturbedResolventTrace_le hA hB hz k t)

end IteratedDerivatives

end Matrix

namespace ProbabilityTheory

section GreenComparison

private lemma isHermitian_erase_background {n : Type*} {m : ℕ}
    {A₀ : Matrix n n ℂ} {E : Fin m → Matrix n n ℂ}
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (x : Fin m → ℝ) (u : Fin m) :
    (A₀ + ∑ v ∈ Finset.univ.erase u, x v • E v).IsHermitian := by
  refine hA₀.add ?_; rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun v _ ↦ ((hE v).smul (by simp [IsSelfAdjoint])).eq

/-- Continuity of the linear random matrix ensemble map `x ↦ linearMatrixEnsemble A₀ E x`. -/
theorem continuous_linearMatrixEnsemble {n ι : Type*} [Fintype ι]
    {A₀ : Matrix n n ℂ} {E : ι → Matrix n n ℂ} :
    Continuous (fun x : ι → ℝ ↦ Matrix.linearMatrixEnsemble A₀ E x) := by
  simp only [Matrix.linearMatrixEnsemble_def]; fun_prop

variable {n : Type*} [Fintype n] [DecidableEq n]

section GeneralEnsemble

variable {ι : Type*} [Fintype ι] {A₀ : Matrix n n ℂ} {E : ι → Matrix n n ℂ} {z : ℂ}

/-- Off the real axis (`z.im ≠ 0`), `x ↦ (linearMatrixEnsemble A₀ E x - z • 1)⁻¹` is continuous. -/
theorem continuous_resolvent_linearMatrixEnsemble
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0) :
    Continuous (fun x : ι → ℝ ↦ (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  have hlin := (continuous_linearMatrixEnsemble (A₀ := A₀) (E := E)).continuousAt (x := x)
  rw [Metric.continuousAt_iff] at hlin
  obtain ⟨δ, hδ, hball⟩ := hlin (|z.im| ^ 2 * ε)
    (mul_pos (sq_pos_of_ne_zero (abs_ne_zero.mpr hz)) hε)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hxy := hball hy; rw [dist_eq_norm] at hxy ⊢
  have hstab := (Matrix.isHermitian_linearMatrixEnsemble hA₀ hE y)
    |>.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix
      (Matrix.isHermitian_linearMatrixEnsemble hA₀ hE x) hz
  have hipos : 0 < |z.im|⁻¹ * |z.im|⁻¹ :=
    mul_pos (inv_pos.mpr (abs_pos.mpr hz)) (inv_pos.mpr (abs_pos.mpr hz))
  calc ‖(Matrix.linearMatrixEnsemble A₀ E y - z • 1)⁻¹ -
        (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹‖
      ≤ |z.im|⁻¹ * ‖Matrix.linearMatrixEnsemble A₀ E x - Matrix.linearMatrixEnsemble A₀ E y‖ *
          |z.im|⁻¹ := by simpa using hstab
    _ = (|z.im|⁻¹ * |z.im|⁻¹) *
          ‖Matrix.linearMatrixEnsemble A₀ E y - Matrix.linearMatrixEnsemble A₀ E x‖ := by
        rw [norm_sub_rev (Matrix.linearMatrixEnsemble A₀ E x)]; ring
    _ < (|z.im|⁻¹ * |z.im|⁻¹) * (|z.im| ^ 2 * ε) := mul_lt_mul_of_pos_left hxy hipos
    _ = ε := by have hne : |z.im| ≠ 0 := abs_ne_zero.mpr hz; field_simp [hne]

/-- Continuity of each Green function entry `x ↦ (linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q`. -/
theorem continuous_green_entry
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0) (p q : n) :
    Continuous (fun x : ι → ℝ ↦ (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q) := by
  simpa [Function.comp_def] using
    ((Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap).continuous.comp
      (continuous_resolvent_linearMatrixEnsemble hA₀ hE hz)

/-- Continuity of the normalized resolvent trace of `linearMatrixEnsemble A₀ E`. -/
theorem continuous_stieltjes_linearMatrixEnsemble
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0) :
    Continuous (fun x : ι → ℝ ↦
      ((Fintype.card n : ℂ)⁻¹) * (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace) := by
  let L : Matrix n n ℂ →L[ℝ] ℂ :=
    (((Fintype.card n : ℂ)⁻¹ • Matrix.traceLinearMap n ℝ ℂ)).toContinuousLinearMap
  simpa [L, Function.comp_def] using
    L.continuous.comp (continuous_resolvent_linearMatrixEnsemble hA₀ hE hz)

/-- Uniform `|z.im|⁻¹` bound on every Green function entry of `linearMatrixEnsemble A₀ E`. -/
theorem norm_green_entry_le
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0)
    (x : ι → ℝ) (p q : n) :
    ‖(Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q‖ ≤ |z.im|⁻¹ :=
  (Matrix.norm_apply_le_l2_opNorm _ p q).trans
    ((Matrix.isHermitian_linearMatrixEnsemble hA₀ hE x).l2_opNorm_inv_sub_smul_one_le hz)

/-- Uniform `|z.im|⁻¹` bound on the normalized resolvent trace of `linearMatrixEnsemble A₀ E`. -/
theorem norm_stieltjes_linearMatrixEnsemble_le
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0) (x : ι → ℝ) :
    ‖((Fintype.card n : ℂ)⁻¹) * (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace‖ ≤
      |z.im|⁻¹ :=
  (Matrix.norm_normalized_trace_le_l2_opNorm (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹).trans
    ((Matrix.isHermitian_linearMatrixEnsemble hA₀ hE x).l2_opNorm_inv_sub_smul_one_le hz)

/-- Under any finite measure on `ι → ℝ`, every Green function entry is Bochner integrable. -/
theorem integrable_green_entry {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0) (p q : n) :
    Integrable (fun x : ι → ℝ ↦ (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q) P :=
  Integrable.of_bound (continuous_green_entry hA₀ hE hz p q).aestronglyMeasurable |z.im|⁻¹
    (Eventually.of_forall fun x ↦ norm_green_entry_le hA₀ hE hz x p q)

/-- Under any finite measure on `ι → ℝ`, the normalized resolvent trace is Bochner integrable. -/
theorem integrable_stieltjes_linearMatrixEnsemble {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0) :
    Integrable (fun x : ι → ℝ ↦
      ((Fintype.card n : ℂ)⁻¹) * (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace) P :=
  Integrable.of_bound (continuous_stieltjes_linearMatrixEnsemble hA₀ hE hz).aestronglyMeasurable
    |z.im|⁻¹ (Eventually.of_forall fun x ↦ norm_stieltjes_linearMatrixEnsemble_le hA₀ hE hz x)

end GeneralEnsemble

section LindebergComparison

variable {m r : ℕ} {A₀ : Matrix n n ℂ} {E : Fin m → Matrix n n ℂ} {z : ℂ}

private lemma update_resolvent_eq_perturbedResolvent (x : Fin m → ℝ) (u : Fin m) (s : ℝ) :
    (Matrix.linearMatrixEnsemble A₀ E (Function.update x u s) - z • 1)⁻¹ =
      Matrix.perturbedResolvent (A₀ + ∑ v ∈ Finset.univ.erase u, x v • E v) (E u) z s := by
  rw [Matrix.linearMatrixEnsemble_update, Matrix.perturbedResolvent_def]

private lemma update_stieltjes_eq_perturbedResolventTrace (x : Fin m → ℝ) (u : Fin m) (s : ℝ) :
    ((Fintype.card n : ℂ)⁻¹) *
        (Matrix.linearMatrixEnsemble A₀ E (Function.update x u s) - z • 1)⁻¹.trace =
      Matrix.perturbedResolventTrace (A₀ + ∑ v ∈ Finset.univ.erase u, x v • E v) (E u) z s := by
  rw [update_resolvent_eq_perturbedResolvent, Matrix.perturbedResolventTrace_def]

private lemma cancel_factorial_sum (μ ν : Fin m → Measure ℝ) :
    ∑ u : Fin m, (((r + 1).factorial : ℝ) * ‖E u‖ ^ (r + 1) * |z.im|⁻¹ ^ (r + 2)) /
        ((r + 1).factorial : ℝ) * (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) =
      |z.im|⁻¹ ^ (r + 2) * ∑ u : Fin m, ‖E u‖ ^ (r + 1) *
        (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) := by
  have hfac : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by field_simp [hfac]

private lemma abs_integral_pi_sub_le_of_coord_resolvent (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (ν u))
    (hmom : ∀ u, ∀ k ≤ r, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ |z.im|⁻¹)
    (hsm : ∀ x u, ContDiff ℝ ∞ fun t ↦ f (Function.update x u t))
    (hM : ∀ x u t, |iteratedDeriv (r + 1) (fun s ↦ f (Function.update x u s)) t| ≤
      ((r + 1).factorial : ℝ) * ‖E u‖ ^ (r + 1) * |z.im|⁻¹ ^ (r + 2)) :
    |∫ x, f x ∂Measure.pi μ - ∫ x, f x ∂Measure.pi ν| ≤
      |z.im|⁻¹ ^ (r + 2) * ∑ u : Fin m, ‖E u‖ ^ (r + 1) *
        (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) := by
  have hbound := TauCeti.Probability.abs_integral_pi_sub_integral_pi_le_of_bounded
    μ ν hμ hν hmom (f := f) (hf := hf) (C := |z.im|⁻¹) (hfb := hfb)
    (M := fun u ↦ ((r + 1).factorial : ℝ) * ‖E u‖ ^ (r + 1) * |z.im|⁻¹ ^ (r + 2))
    (hsm := fun x u ↦ (hsm x u).of_le (by exact_mod_cast le_top)) (hM := hM)
  rwa [cancel_factorial_sum] at hbound

/-- **General `r`-moment Green function comparison (real part).** -/
theorem abs_integral_re_green_entry_sub_le (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0)
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (ν u))
    (hmom : ∀ u, ∀ k ≤ r, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u) (p q : n) :
    |∫ x, ((Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q).re ∂Measure.pi μ -
        ∫ x, ((Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q).re ∂Measure.pi ν| ≤
      |z.im|⁻¹ ^ (r + 2) * ∑ u : Fin m, ‖E u‖ ^ (r + 1) *
        (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) :=
  abs_integral_pi_sub_le_of_coord_resolvent μ ν hμ hν hmom
    (Complex.continuous_re.comp (continuous_green_entry hA₀ hE hz p q))
    (fun x ↦ (Complex.abs_re_le_norm _).trans (norm_green_entry_le hA₀ hE hz x p q))
    (fun x u ↦ by
      simp_rw [update_resolvent_eq_perturbedResolvent]
      exact Matrix.contDiff_perturbedResolvent_apply_re
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz p q)
    (fun x u t ↦ by
      simp_rw [update_resolvent_eq_perturbedResolvent]
      exact Matrix.abs_iteratedDeriv_perturbedResolvent_apply_re_le
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz (r + 1) t p q)

/-- **General `r`-moment Green function comparison (imaginary part).** -/
theorem abs_integral_im_green_entry_sub_le (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0)
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (ν u))
    (hmom : ∀ u, ∀ k ≤ r, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u) (p q : n) :
    |∫ x, ((Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q).im ∂Measure.pi μ -
        ∫ x, ((Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q).im ∂Measure.pi ν| ≤
      |z.im|⁻¹ ^ (r + 2) * ∑ u : Fin m, ‖E u‖ ^ (r + 1) *
        (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) :=
  abs_integral_pi_sub_le_of_coord_resolvent μ ν hμ hν hmom
    (Complex.continuous_im.comp (continuous_green_entry hA₀ hE hz p q))
    (fun x ↦ (Complex.abs_im_le_norm _).trans (norm_green_entry_le hA₀ hE hz x p q))
    (fun x u ↦ by
      simp_rw [update_resolvent_eq_perturbedResolvent]
      exact Matrix.contDiff_perturbedResolvent_apply_im
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz p q)
    (fun x u t ↦ by
      simp_rw [update_resolvent_eq_perturbedResolvent]
      exact Matrix.abs_iteratedDeriv_perturbedResolvent_apply_im_le
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz (r + 1) t p q)

private lemma norm_integral_complex_sub_le_of_re_im {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {F : Ω → ℂ} (hFP : Integrable F P) (hFQ : Integrable F Q)
    {B : ℝ} (hre : |∫ x, (F x).re ∂P - ∫ x, (F x).re ∂Q| ≤ B)
    (him : |∫ x, (F x).im ∂P - ∫ x, (F x).im ∂Q| ≤ B) :
    ‖∫ x, F x ∂P - ∫ x, F x ∂Q‖ ≤ 2 * B := by
  have hreP : (∫ x, F x ∂P).re = ∫ x, (F x).re ∂P := (Complex.reCLM.integral_comp_comm hFP).symm
  have hreQ : (∫ x, F x ∂Q).re = ∫ x, (F x).re ∂Q := (Complex.reCLM.integral_comp_comm hFQ).symm
  have himP : (∫ x, F x ∂P).im = ∫ x, (F x).im ∂P := (Complex.imCLM.integral_comp_comm hFP).symm
  have himQ : (∫ x, F x ∂Q).im = ∫ x, (F x).im ∂Q := (Complex.imCLM.integral_comp_comm hFQ).symm
  calc ‖∫ x, F x ∂P - ∫ x, F x ∂Q‖
      ≤ |(∫ x, F x ∂P - ∫ x, F x ∂Q).re| + |(∫ x, F x ∂P - ∫ x, F x ∂Q).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |∫ x, (F x).re ∂P - ∫ x, (F x).re ∂Q| + |∫ x, (F x).im ∂P - ∫ x, (F x).im ∂Q| := by
        rw [Complex.sub_re, Complex.sub_im, hreP, hreQ, himP, himQ]
    _ ≤ B + B := add_le_add hre him
    _ = 2 * B := by ring

/-- **General `r`-moment Green function comparison (complex entry norm).** -/
theorem norm_integral_green_entry_sub_le (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0)
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (ν u))
    (hmom : ∀ u, ∀ k ≤ r, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u) (p q : n) :
    ‖∫ x, (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q ∂Measure.pi μ -
        ∫ x, (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q ∂Measure.pi ν‖ ≤
      2 * |z.im|⁻¹ ^ (r + 2) * ∑ u : Fin m, ‖E u‖ ^ (r + 1) *
        (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) := by
  rw [mul_assoc]
  exact norm_integral_complex_sub_le_of_re_im
    (integrable_green_entry hA₀ hE hz p q) (integrable_green_entry hA₀ hE hz p q)
    (abs_integral_re_green_entry_sub_le μ ν hA₀ hE hz hμ hν hmom p q)
    (abs_integral_im_green_entry_sub_le μ ν hA₀ hE hz hμ hν hmom p q)

/-- **General `r`-moment Stieltjes transform comparison.** -/
theorem norm_integral_stieltjes_sub_le (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian) (hz : z.im ≠ 0)
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ (r + 1)) (ν u))
    (hmom : ∀ u, ∀ k ≤ r, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u) :
    ‖∫ x, ((Fintype.card n : ℂ)⁻¹) *
          (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace ∂Measure.pi μ -
        ∫ x, ((Fintype.card n : ℂ)⁻¹) *
          (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace ∂Measure.pi ν‖ ≤
      2 * |z.im|⁻¹ ^ (r + 2) * ∑ u : Fin m, ‖E u‖ ^ (r + 1) *
        (∫ t, |t| ^ (r + 1) ∂μ u + ∫ t, |t| ^ (r + 1) ∂ν u) := by
  have hre := abs_integral_pi_sub_le_of_coord_resolvent (E := E) (z := z) μ ν hμ hν hmom
    (f := fun x ↦ (((Fintype.card n : ℂ)⁻¹) *
      (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace).re)
    (Complex.continuous_re.comp (continuous_stieltjes_linearMatrixEnsemble hA₀ hE hz))
    (fun x ↦ (Complex.abs_re_le_norm _).trans (norm_stieltjes_linearMatrixEnsemble_le hA₀ hE hz x))
    (fun x u ↦ by
      simp_rw [update_stieltjes_eq_perturbedResolventTrace]
      exact Matrix.contDiff_perturbedResolventTrace_re
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz)
    (fun x u t ↦ by
      simp_rw [update_stieltjes_eq_perturbedResolventTrace]
      exact Matrix.abs_iteratedDeriv_perturbedResolventTrace_re_le
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz (r + 1) t)
  have him := abs_integral_pi_sub_le_of_coord_resolvent (E := E) (z := z) μ ν hμ hν hmom
    (f := fun x ↦ (((Fintype.card n : ℂ)⁻¹) *
      (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace).im)
    (Complex.continuous_im.comp (continuous_stieltjes_linearMatrixEnsemble hA₀ hE hz))
    (fun x ↦ (Complex.abs_im_le_norm _).trans (norm_stieltjes_linearMatrixEnsemble_le hA₀ hE hz x))
    (fun x u ↦ by
      simp_rw [update_stieltjes_eq_perturbedResolventTrace]
      exact Matrix.contDiff_perturbedResolventTrace_im
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz)
    (fun x u t ↦ by
      simp_rw [update_stieltjes_eq_perturbedResolventTrace]
      exact Matrix.abs_iteratedDeriv_perturbedResolventTrace_im_le
        (isHermitian_erase_background hA₀ hE x u) (hE u) hz (r + 1) t)
  rw [mul_assoc]
  exact norm_integral_complex_sub_le_of_re_im
    (integrable_stieltjes_linearMatrixEnsemble hA₀ hE hz)
    (integrable_stieltjes_linearMatrixEnsemble hA₀ hE hz) hre him

end LindebergComparison

section FourMomentTheorem

private lemma nonneg_of_five_moment_bound {m : ℕ} {M₅ : ℝ} (μ ν : Fin m → Measure ℝ)
    (hM₅ : ∀ u, ∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u ≤ M₅) (hm_or_M₅ : 0 < m ∨ 0 ≤ M₅) :
    0 ≤ M₅ :=
  hm_or_M₅.elim (fun hm0 ↦ by
    obtain ⟨u⟩ := Fin.pos_iff_nonempty.mp hm0
    exact (add_nonneg (integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity)).trans (hM₅ u)) id

private lemma sum_five_moment_bound {m N : ℕ} {E : Fin m → Matrix n n ℂ} {z : ℂ} {M₅ : ℝ}
    (μ ν : Fin m → Measure ℝ)
    (hN : 0 < N) (hm : m ≤ N ^ 2) (hEnorm : ∀ u, ‖E u‖ ≤ (Real.sqrt N)⁻¹)
    (hM₅_nonneg : 0 ≤ M₅) (hM₅ : ∀ u, ∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u ≤ M₅) :
    2 * |z.im|⁻¹ ^ 6 * ∑ u : Fin m, ‖E u‖ ^ 5 * (∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u) ≤
      2 * M₅ * (Real.sqrt N)⁻¹ * |z.im|⁻¹ ^ 6 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hpow5 : ((Real.sqrt N)⁻¹) ^ 5 = ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ := by
    have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    rw [inv_pow, show Real.sqrt N ^ 5 = (Real.sqrt N ^ 2) ^ 2 * Real.sqrt N by ring, hsq, mul_inv]
  have hterm : ∀ u : Fin m, ‖E u‖ ^ 5 * (∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u) ≤
      ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ * M₅ := fun u ↦ by
    have hmom_nn : 0 ≤ ∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u :=
      add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
    calc ‖E u‖ ^ 5 * (∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u)
        ≤ ((Real.sqrt N)⁻¹) ^ 5 * M₅ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hEnorm u) 5) (hM₅ u) hmom_nn (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ * M₅ := by rw [hpow5]
  have hsum : ∑ u : Fin m, ‖E u‖ ^ 5 * (∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u) ≤
      M₅ * (Real.sqrt N)⁻¹ := by
    have hm_real : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    calc ∑ u : Fin m, ‖E u‖ ^ 5 * (∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u)
        ≤ ∑ _ : Fin m, ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ * M₅ :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (m : ℝ) * (((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ * M₅) := by simp
      _ ≤ (N : ℝ) ^ 2 * (((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ * M₅) :=
          mul_le_mul_of_nonneg_right hm_real (by positivity)
      _ = M₅ * (Real.sqrt N)⁻¹ := by field_simp [hN2]
  calc 2 * |z.im|⁻¹ ^ 6 * ∑ u : Fin m, ‖E u‖ ^ 5 * (∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u)
      ≤ 2 * |z.im|⁻¹ ^ 6 * (M₅ * (Real.sqrt N)⁻¹) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * M₅ * (Real.sqrt N)⁻¹ * |z.im|⁻¹ ^ 6 := by ring

/-- **Four-moment Green function entry bound (`r = 4`).** When `0 < m ≤ N^2`, nonnegativity of
`M₅` is automatic from the fifth absolute moment bound (`0 ≤ M₅` also covers `m = 0`). -/
theorem norm_integral_green_entry_sub_le_four_moment
    {m N : ℕ} {A₀ : Matrix n n ℂ} {E : Fin m → Matrix n n ℂ} {z : ℂ} {M₅ : ℝ}
    (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hN : 0 < N) (hm : m ≤ N ^ 2)
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian)
    (hEnorm : ∀ u, ‖E u‖ ≤ (Real.sqrt N)⁻¹) (hz : z.im ≠ 0)
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ 5) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ 5) (ν u))
    (hmom : ∀ u, ∀ k ≤ 4, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u)
    (hM₅ : ∀ u, ∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u ≤ M₅)
    (hm_or_M₅ : 0 < m ∨ 0 ≤ M₅) (p q : n) :
    ‖∫ x, (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q ∂Measure.pi μ -
        ∫ x, (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹ p q ∂Measure.pi ν‖ ≤
      2 * M₅ * (Real.sqrt N)⁻¹ * |z.im|⁻¹ ^ 6 :=
  (norm_integral_green_entry_sub_le (r := 4) μ ν hA₀ hE hz hμ hν hmom p q).trans
    (sum_five_moment_bound μ ν hN hm hEnorm (nonneg_of_five_moment_bound μ ν hM₅ hm_or_M₅) hM₅)

/-- **Four-moment Stieltjes transform bound (`r = 4`).** -/
theorem norm_integral_stieltjes_sub_le_four_moment
    {m N : ℕ} {A₀ : Matrix n n ℂ} {E : Fin m → Matrix n n ℂ} {z : ℂ} {M₅ : ℝ}
    (μ ν : Fin m → Measure ℝ)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)]
    (hN : 0 < N) (hm : m ≤ N ^ 2)
    (hA₀ : A₀.IsHermitian) (hE : ∀ u, (E u).IsHermitian)
    (hEnorm : ∀ u, ‖E u‖ ≤ (Real.sqrt N)⁻¹) (hz : z.im ≠ 0)
    (hμ : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ 5) (μ u))
    (hν : ∀ u, Integrable (fun t : ℝ ↦ |t| ^ 5) (ν u))
    (hmom : ∀ u, ∀ k ≤ 4, ∫ t, t ^ k ∂μ u = ∫ t, t ^ k ∂ν u)
    (hM₅ : ∀ u, ∫ t, |t| ^ 5 ∂μ u + ∫ t, |t| ^ 5 ∂ν u ≤ M₅)
    (hm_or_M₅ : 0 < m ∨ 0 ≤ M₅) :
    ‖∫ x, ((Fintype.card n : ℂ)⁻¹) *
          (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace ∂Measure.pi μ -
        ∫ x, ((Fintype.card n : ℂ)⁻¹) *
          (Matrix.linearMatrixEnsemble A₀ E x - z • 1)⁻¹.trace ∂Measure.pi ν‖ ≤
      2 * M₅ * (Real.sqrt N)⁻¹ * |z.im|⁻¹ ^ 6 :=
  (norm_integral_stieltjes_sub_le (r := 4) μ ν hA₀ hE hz hμ hν hmom).trans
    (sum_five_moment_bound μ ν hN hm hEnorm (nonneg_of_five_moment_bound μ ν hM₅ hm_or_M₅) hM₅)

end FourMomentTheorem

section AsymptoticUniversality

private lemma tendsto_zero_of_four_moment_scale {z : ℕ → ℂ} {M₅ : ℝ} {Δ : ℕ → ℂ}
    (hΔ : ∀ N, ‖Δ N‖ ≤ 2 * max M₅ 0 * (Real.sqrt (N + 1 : ℕ))⁻¹ * |(z N).im|⁻¹ ^ 6)
    (hscale : Tendsto (fun N : ℕ ↦ (Real.sqrt (N + 1 : ℝ))⁻¹ * |(z N).im|⁻¹ ^ 6) atTop (𝓝 0)) :
    Tendsto Δ atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero
    (g := fun N : ℕ ↦ 2 * max M₅ 0 * ((Real.sqrt (N + 1 : ℝ))⁻¹ * |(z N).im|⁻¹ ^ 6))
    (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hΔ N)
    (by simpa [mul_zero] using hscale.const_mul (2 * max M₅ 0))

/-- **Asymptotic four-moment universality for Green function entries.** -/
theorem tendsto_integral_green_entry_sub_four_moment {d m : ℕ → ℕ}
    (A₀ : ∀ N, Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (E : ∀ N, Fin (m N) → Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (μ ν : ∀ N, Fin (m N) → Measure ℝ)
    [∀ N u, IsProbabilityMeasure (μ N u)] [∀ N u, IsProbabilityMeasure (ν N u)]
    (z : ℕ → ℂ) (p q : ∀ N, Fin (d N)) {M₅ : ℝ}
    (hm : ∀ N, m N ≤ (N + 1) ^ 2) (hA₀ : ∀ N, (A₀ N).IsHermitian)
    (hE : ∀ N u, (E N u).IsHermitian) (hEnorm : ∀ N u, ‖E N u‖ ≤ (Real.sqrt (N + 1 : ℝ))⁻¹)
    (hz : ∀ N, (z N).im ≠ 0) (hμ : ∀ N u, Integrable (fun t : ℝ ↦ |t| ^ 5) (μ N u))
    (hν : ∀ N u, Integrable (fun t : ℝ ↦ |t| ^ 5) (ν N u))
    (hmom : ∀ N u, ∀ k ≤ 4, ∫ t, t ^ k ∂μ N u = ∫ t, t ^ k ∂ν N u)
    (hM₅ : ∀ N u, ∫ t, |t| ^ 5 ∂μ N u + ∫ t, |t| ^ 5 ∂ν N u ≤ M₅)
    (hscale : Tendsto (fun N : ℕ ↦ (Real.sqrt (N + 1 : ℝ))⁻¹ * |(z N).im|⁻¹ ^ 6) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      ∫ x, (Matrix.linearMatrixEnsemble (A₀ N) (E N) x - z N • 1)⁻¹ (p N) (q N) ∂Measure.pi (μ N) -
        ∫ x, (Matrix.linearMatrixEnsemble (A₀ N) (E N) x - z N • 1)⁻¹ (p N) (q N)
          ∂Measure.pi (ν N)) atTop (𝓝 0) :=
  tendsto_zero_of_four_moment_scale (fun N ↦ norm_integral_green_entry_sub_le_four_moment
    (N := N + 1) (M₅ := max M₅ 0) (μ N) (ν N) (Nat.succ_pos N) (hm N) (hA₀ N) (hE N)
    (by simpa [Nat.cast_add, Nat.cast_one] using hEnorm N) (hz N) (hμ N) (hν N) (hmom N)
    (fun u ↦ (hM₅ N u).trans (le_max_left M₅ 0)) (Or.inr (le_max_right M₅ 0)) (p N) (q N)) hscale

/-- **Asymptotic four-moment universality for Stieltjes transforms.** -/
theorem tendsto_integral_stieltjes_sub_four_moment {d m : ℕ → ℕ}
    (A₀ : ∀ N, Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (E : ∀ N, Fin (m N) → Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (μ ν : ∀ N, Fin (m N) → Measure ℝ)
    [∀ N u, IsProbabilityMeasure (μ N u)] [∀ N u, IsProbabilityMeasure (ν N u)]
    (z : ℕ → ℂ) {M₅ : ℝ}
    (hm : ∀ N, m N ≤ (N + 1) ^ 2) (hA₀ : ∀ N, (A₀ N).IsHermitian)
    (hE : ∀ N u, (E N u).IsHermitian) (hEnorm : ∀ N u, ‖E N u‖ ≤ (Real.sqrt (N + 1 : ℝ))⁻¹)
    (hz : ∀ N, (z N).im ≠ 0) (hμ : ∀ N u, Integrable (fun t : ℝ ↦ |t| ^ 5) (μ N u))
    (hν : ∀ N u, Integrable (fun t : ℝ ↦ |t| ^ 5) (ν N u))
    (hmom : ∀ N u, ∀ k ≤ 4, ∫ t, t ^ k ∂μ N u = ∫ t, t ^ k ∂ν N u)
    (hM₅ : ∀ N u, ∫ t, |t| ^ 5 ∂μ N u + ∫ t, |t| ^ 5 ∂ν N u ≤ M₅)
    (hscale : Tendsto (fun N : ℕ ↦ (Real.sqrt (N + 1 : ℝ))⁻¹ * |(z N).im|⁻¹ ^ 6) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      ∫ x, ((Fintype.card (Fin (d N)) : ℂ)⁻¹) *
          (Matrix.linearMatrixEnsemble (A₀ N) (E N) x - z N • 1)⁻¹.trace ∂Measure.pi (μ N) -
        ∫ x, ((Fintype.card (Fin (d N)) : ℂ)⁻¹) *
          (Matrix.linearMatrixEnsemble (A₀ N) (E N) x - z N • 1)⁻¹.trace ∂Measure.pi (ν N))
      atTop (𝓝 0) :=
  tendsto_zero_of_four_moment_scale (fun N ↦ norm_integral_stieltjes_sub_le_four_moment
    (N := N + 1) (M₅ := max M₅ 0) (μ N) (ν N) (Nat.succ_pos N) (hm N) (hA₀ N) (hE N)
    (by simpa [Nat.cast_add, Nat.cast_one] using hEnorm N) (hz N) (hμ N) (hν N) (hmom N)
    (fun u ↦ (hM₅ N u).trans (le_max_left M₅ 0)) (Or.inr (le_max_right M₅ 0))) hscale

end AsymptoticUniversality

end GreenComparison

end ProbabilityTheory
end
