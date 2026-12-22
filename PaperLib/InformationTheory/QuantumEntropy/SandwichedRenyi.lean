module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.PositiveMap
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex Spectral Powers and Sandwiched Rényi Divergence Data Processing

This module defines complex spectral powers `Matrix.spectralCpow` on Hermitian and positive
definite complex matrices, the sandwiched Rényi trace power `Matrix.sandwichedRenyiTrace`, and
the sandwiched Rényi divergence `Matrix.sandwichedRenyiDiv` (`α > 1`). It establishes the analytic
and algebraic properties of `spectralCpow` and proves Beigi's sandwiched Rényi data processing
inequality (`α > 1`) for arbitrary positive trace-preserving linear maps on complex matrix
algebras via vertical-strip complex interpolation (`TauCeti.PhragmenLindelof`) combined with
Russo–Dye operator-norm contraction and Schatten `1`-norm contraction from
`PaperLib.InformationTheory.QuantumEntropy.PositiveMap`.

## Main declarations

- `Matrix.spectralCpow`, `Matrix.spectralCpow_def`, `Matrix.PosDef.spectralCpow_zero`,
  `Matrix.PosDef.spectralCpow_one`, `Matrix.PosDef.spectralCpow_add`,
  `Matrix.PosDef.spectralCpow_conjTranspose`, `Matrix.PosDef.spectralCpow_ofReal`,
  `Matrix.PosDef.spectralCpow_pure_imag_unitary`, `Matrix.PosDef.continuous_spectralCpow`,
  `Matrix.PosDef.cfc_rpow_mul_cfc_rpow`.
- `Matrix.sandwichedRenyiTrace`, `Matrix.sandwichedRenyiTrace_def`,
  `Matrix.sandwichedRenyiDiv`, `Matrix.sandwichedRenyiDiv_def`,
  `Matrix.sandwichedRenyiTrace_posSemidef_inner`,
  `Matrix.sandwichedRenyiTrace_map_le_of_isPositive_isTracePreserving`,
  `Matrix.sandwichedRenyiDiv_map_le_of_isPositive_isTracePreserving`,
  `Matrix.exists_strict_sandwichedRenyiDiv_gap_fin_two`.

## References

* Eric A. Carlen, *A monotonicity version of a concavity theorem of Lieb*, arXiv:2203.02789
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Topology
open scoped ComplexOrder ComplexConjugate ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Section 1: Complex Spectral Powers on Positive Definite Matrices -/

section SpectralCpow

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex spectral power `spectralCpow A z` of a complex matrix `A`. When `A.IsHermitian`, it
equals `U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ z) * Uᴴ` in the eigenvector unitary `U` of
`A`; otherwise it returns `0`. For positive definite `A`, this is entire in `z : ℂ` and extends the
real functional calculus power `cfc (fun x : ℝ ↦ x ^ r) A`. -/
def spectralCpow (A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ) ^ z) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ)
  else 0

/-- Definitional expansion of `Matrix.spectralCpow` for Hermitian matrices. -/
theorem spectralCpow_def {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ) :
    spectralCpow A z =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ) ^ z) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  simp only [spectralCpow, hA, ↓reduceDIte]

private lemma spectralCpow_apply {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ) (a b : n) :
    spectralCpow A z a b =
      ∑ i : n, ((hA.eigenvalues i : ℝ) : ℂ) ^ z *
        ((hA.eigenvectorUnitary : Matrix n n ℂ) a i *
          star ((hA.eigenvectorUnitary : Matrix n n ℂ) b i)) := by
  rw [spectralCpow_def hA, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, star_apply]
  ring

/-- For a positive definite matrix `A`, `spectralCpow A 0 = 1`. -/
@[simp] theorem PosDef.spectralCpow_zero {A : Matrix n n ℂ} (hA : A.PosDef) :
    spectralCpow A 0 = 1 := by
  rw [spectralCpow_def hA.isHermitian]
  simp only [Complex.cpow_zero, diagonal_one, mul_one]
  exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary

/-- For a positive definite matrix `A`, `spectralCpow A 1 = A`. -/
@[simp] theorem PosDef.spectralCpow_one {A : Matrix n n ℂ} (hA : A.PosDef) :
    spectralCpow A 1 = A := by
  rw [spectralCpow_def hA.isHermitian]
  simp only [Complex.cpow_one]
  exact (Unitary.conjStarAlgAut_apply hA.isHermitian.eigenvectorUnitary
    (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues))).symm.trans
    hA.isHermitian.spectral_theorem.symm

/-- Multiplicative law for `spectralCpow` on positive definite matrices:
`spectralCpow A (z₁ + z₂) = spectralCpow A z₁ * spectralCpow A z₂`. -/
theorem PosDef.spectralCpow_add {A : Matrix n n ℂ} (hA : A.PosDef) (z₁ z₂ : ℂ) :
    spectralCpow A (z₁ + z₂) = spectralCpow A z₁ * spectralCpow A z₂ := by
  rw [spectralCpow_def hA.isHermitian, spectralCpow_def hA.isHermitian,
    spectralCpow_def hA.isHermitian]
  set U : Matrix n n ℂ := ↑hA.isHermitian.eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hdiag :
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ (z₁ + z₂)) =
        diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z₁) *
          diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z₂) := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne')
  calc U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ (z₁ + z₂)) * star U
      = U * (diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z₁) *
          (star U * U) *
          diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z₂)) * star U := by
        rw [hUU, mul_one, hdiag]
    _ = (U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z₁) * star U) *
          (U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z₂) * star U) := by
        simp only [Matrix.mul_assoc]

/-- Conjugate transpose of `spectralCpow A z`: `(spectralCpow A z)ᴴ = spectralCpow A (conj z)`. -/
theorem PosDef.spectralCpow_conjTranspose {A : Matrix n n ℂ} (hA : A.PosDef) (z : ℂ) :
    (spectralCpow A z)ᴴ = spectralCpow A (conj z) := by
  rw [spectralCpow_def hA.isHermitian, spectralCpow_def hA.isHermitian]
  rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hdiag :
      (diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z))ᴴ =
        diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ^ (conj z)) := by
    ext i j
    simp only [conjTranspose_apply, diagonal_apply]
    by_cases hij : j = i
    · subst hij
      have hpos : 0 ≤ hA.isHermitian.eigenvalues j := (hA.eigenvalues_pos j).le
      simp only [↓reduceIte, Complex.star_def, ← TauCeti.ofReal_cpow_conj hpos z]
    · have hij' : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hij']
  rw [hdiag, ← star_eq_conjTranspose, Matrix.mul_assoc]

/-- On real exponents `r : ℝ`, `spectralCpow A r` coincides with `cfc (fun x : ℝ ↦ x ^ r) A`. -/
theorem PosDef.spectralCpow_ofReal {A : Matrix n n ℂ} (hA : A.PosDef) (r : ℝ) :
    spectralCpow A (r : ℂ) = cfc (fun x : ℝ ↦ x ^ r) A := by
  rw [spectralCpow_def hA.isHermitian, hA.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  congr 2
  refine congrArg diagonal (funext fun i ↦ ?_)
  simp only [Function.comp_apply]
  exact (Complex.ofReal_cpow (hA.eigenvalues_pos i).le r).symm

/-- For real `t : ℝ`, `spectralCpow A (Complex.I * t)` is unitary. -/
theorem PosDef.spectralCpow_pure_imag_unitary {A : Matrix n n ℂ} (hA : A.PosDef) (t : ℝ) :
    spectralCpow A (Complex.I * t) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hconj : conj (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [Matrix.star_eq_conjTranspose, hA.spectralCpow_conjTranspose, hconj, ← hA.spectralCpow_add,
    neg_add_cancel, hA.spectralCpow_zero]

private lemma opNorm_unitary_le_one (U : Matrix.unitaryGroup n ℂ) :
    ‖(U : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (U : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_coe_unitary U).le

private lemma PosDef.spectralCpow_pure_imag_opNorm_le_one {A : Matrix n n ℂ} (hA : A.PosDef)
    (t : ℝ) : ‖spectralCpow A (Complex.I * t)‖ ≤ 1 :=
  opNorm_unitary_le_one ⟨spectralCpow A (Complex.I * t), hA.spectralCpow_pure_imag_unitary t⟩

/-- For a positive definite matrix `A`, `z ↦ spectralCpow A z` is continuous on `ℂ`. -/
theorem PosDef.continuous_spectralCpow {A : Matrix n n ℂ} (hA : A.PosDef) :
    Continuous (fun z : ℂ ↦ spectralCpow A z) := by
  change Continuous (fun z : ℂ ↦ (fun a b : n ↦ spectralCpow A z a b))
  rw [continuous_pi_iff]
  intro a
  rw [continuous_pi_iff]
  intro b
  simp_rw [spectralCpow_apply hA.isHermitian]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hmem : ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp [hA.eigenvalues_pos i])
  exact ((differentiable_const _).cpow differentiable_id fun _ ↦ hmem).continuous.mul
    continuous_const

/-- Real power multiplication law in the Hermitian functional calculus of a positive definite
matrix: `cfc (x ↦ x ^ s₁) A * cfc (x ↦ x ^ s₂) A = cfc (x ↦ x ^ (s₁ + s₂)) A`. -/
theorem PosDef.cfc_rpow_mul_cfc_rpow {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.PosDef) (s₁ s₂ : ℝ) :
    cfc (fun x : ℝ ↦ x ^ s₁) A * cfc (fun x : ℝ ↦ x ^ s₂) A =
      cfc (fun x : ℝ ↦ x ^ (s₁ + s₂)) A := by
  have hfin := A.finite_real_spectrum
  rw [← cfc_mul (fun x : ℝ ↦ x ^ s₁) (fun x : ℝ ↦ x ^ s₂) A (hfin.continuousOn _)
    (hfin.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (Real.rpow_add (hA.eigenvalues_pos i) s₁ s₂).symm

end SpectralCpow

/-! ### Section 2: Entrywise Holomorphy and Strip Boundedness Helpers -/

section EntrywiseHolomorphic

private def EntrywiseDiff {p q : Type*} (F : ℂ → Matrix p q ℂ) : Prop :=
  ∀ i j, Differentiable ℂ (fun z ↦ F z i j)

private def EntrywiseStripBdd {p q : Type*} (F : ℂ → Matrix p q ℂ) : Prop :=
  ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → ‖F z i j‖ ≤ C

private lemma entrywiseDiff_spectralCpow {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosDef) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    EntrywiseDiff (fun z ↦ spectralCpow A (g z)) := by
  intro a b
  simp_rw [spectralCpow_apply hA.isHermitian]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  have hmem : ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp [hA.eigenvalues_pos i])
  exact (Differentiable.cpow (differentiable_const _) hg (fun _ ↦ hmem)).mul_const _

private lemma entrywiseDiff_mul {p q r : Type*} [Fintype q]
    {A : ℂ → Matrix p q ℂ} {B : ℂ → Matrix q r ℂ}
    (hA : EntrywiseDiff A) (hB : EntrywiseDiff B) :
    EntrywiseDiff (fun z ↦ A z * B z) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma entrywiseDiff_linearMap {p q : Type*} [Finite p]
    (Ψ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) {F : ℂ → Matrix p p ℂ} (hF : EntrywiseDiff F) :
    EntrywiseDiff (fun z ↦ Ψ (F z)) := by
  classical
  let : Fintype p := Fintype.ofFinite p
  intro a b
  have h_eq (z : ℂ) :
      Ψ (F z) a b = ∑ i : p, ∑ j : p, F z i j * Ψ (Matrix.single i j 1) a b := by
    have hmat : F z = ∑ i : p, ∑ j : p, F z i j • Matrix.single i j (1 : ℂ) := by
      ext x y; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hmat, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [h_eq]
  exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
    (hF i j).mul_const _

private lemma differentiable_trace {p : Type*} [Fintype p] {F : ℂ → Matrix p p ℂ}
    (hF : EntrywiseDiff F) : Differentiable ℂ (fun z ↦ (F z).trace) :=
  Differentiable.fun_sum fun i _ ↦ hF i i

private lemma entrywiseStripBdd_spectralCpow {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosDef) {g : ℂ → ℂ} {lo hi : ℝ}
    (hre : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → (g z).re ∈ Set.Icc lo hi) :
    EntrywiseStripBdd (fun z ↦ spectralCpow A (g z)) := by
  intro a b
  let B : ℝ := ∑ i : p,
    max (hA.isHermitian.eigenvalues i ^ lo) (hA.isHermitian.eigenvalues i ^ hi) *
      ‖(hA.isHermitian.eigenvectorUnitary : Matrix p p ℂ) a i *
        star ((hA.isHermitian.eigenvectorUnitary : Matrix p p ℂ) b i)‖
  refine ⟨B, Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_max_of_le_left (Real.rpow_nonneg (hA.eigenvalues_pos i).le _))
      (norm_nonneg _), fun z hz ↦ ?_⟩
  change ‖spectralCpow A (g z) a b‖ ≤ B
  rw [spectralCpow_apply hA.isHermitian]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hpos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hbounds := hre z hz
  rcases le_total (hA.isHermitian.eigenvalues i) 1 with hle1 | hge1
  · exact (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hbounds.1).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le hge1 hbounds.2).trans (le_max_right _ _)

private lemma entrywiseStripBdd_mul {p q r : Type*} [Fintype q]
    {A : ℂ → Matrix p q ℂ} {B : ℂ → Matrix q r ℂ}
    (hA : EntrywiseStripBdd A) (hB : EntrywiseStripBdd B) :
    EntrywiseStripBdd (fun z ↦ A z * B z) := by
  intro i j
  choose CA hCA0 hCA using hA
  choose CB hCB0 hCB using hB
  refine ⟨∑ k : q, CA i k * CB k j,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCA0 i k) (hCB0 k j), fun z hz ↦ ?_⟩
  change ‖(A z * B z) i j‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hCA i k z hz) (hCB k j z hz) (norm_nonneg _) (hCA0 i k)

private lemma entrywiseStripBdd_linearMap {p q : Type*} [Finite p]
    (Ψ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) {F : ℂ → Matrix p p ℂ} (hF : EntrywiseStripBdd F) :
    EntrywiseStripBdd (fun z ↦ Ψ (F z)) := by
  classical
  let : Fintype p := Fintype.ofFinite p
  intro a b
  choose CF hCF0 hCF using hF
  refine ⟨∑ i : p, ∑ j : p, CF i j * ‖Ψ (Matrix.single i j 1) a b‖,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCF0 i j) (norm_nonneg _),
    fun z hz ↦ ?_⟩
  have hmat : F z = ∑ i : p, ∑ j : p, F z i j • Matrix.single i j (1 : ℂ) := by
    ext x y; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have h_eq : Ψ (F z) a b = ∑ i : p, ∑ j : p, F z i j * Ψ (Matrix.single i j 1) a b := by
    conv_lhs => rw [hmat, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change ‖Ψ (F z) a b‖ ≤ _
  rw [h_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hCF i j z hz) (norm_nonneg _)

private lemma stripBdd_trace {p : Type*} [Fintype p] {F : ℂ → Matrix p p ℂ}
    (hF : EntrywiseStripBdd F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → ‖(F z).trace‖ ≤ C := by
  choose CF hCF0 hCF using fun i : p ↦ hF i i
  refine ⟨∑ i : p, CF i, Finset.sum_nonneg fun i _ ↦ hCF0 i, fun z hz ↦ ?_⟩
  change ‖∑ i : p, F z i i‖ ≤ _
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hCF i z hz)

end EntrywiseHolomorphic

/-! ### Section 3: Sandwiched Rényi Divergence and Beigi Data Processing (`α > 1`) -/

section SandwichedRenyi

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The sandwiched Rényi trace power `Q̃_α(ρ ‖ σ) = Re Tr[(σ^{(1-α)/(2α)} ρ σ^{(1-α)/(2α)})^α]`,
evaluated via the Hermitian functional calculus. -/
def sandwichedRenyiTrace (α : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  let s := (1 - α) / (2 * α)
  let M := cfc (fun x : ℝ ↦ x ^ s) σ * ρ * cfc (fun x : ℝ ↦ x ^ s) σ
  RCLike.re (cfc (fun x : ℝ ↦ x ^ α) M).trace

/-- Definitional expansion of `Matrix.sandwichedRenyiTrace`. -/
theorem sandwichedRenyiTrace_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    sandwichedRenyiTrace α ρ σ =
      let s := (1 - α) / (2 * α)
      let M := cfc (fun x : ℝ ↦ x ^ s) σ * ρ * cfc (fun x : ℝ ↦ x ^ s) σ
      RCLike.re (cfc (fun x : ℝ ↦ x ^ α) M).trace := rfl

/-- The **sandwiched Rényi divergence** `D̃_α(ρ ‖ σ) = (α - 1)⁻¹ log Q̃_α(ρ ‖ σ)` in `EReal`
(for `α > 1`), returning `⊥` when `ρ = 0` and `⊤` when the support condition `ker σ ≤ ker ρ`
fails. -/
def sandwichedRenyiDiv' (α : ℝ) (ρ σ : Matrix n n 𝕜) : EReal :=
  @ite EReal (ρ = 0) (Classical.propDecidable _) ⊥
    (@ite EReal (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
      (Classical.propDecidable _)
      (((α - 1)⁻¹ * Real.log (sandwichedRenyiTrace α ρ σ) : ℝ) : EReal) ⊤)

/-- Definitional expansion of `Matrix.sandwichedRenyiDiv`. -/
theorem sandwichedRenyiDiv_def' (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    sandwichedRenyiDiv' α ρ σ =
      @ite EReal (ρ = 0) (Classical.propDecidable _) ⊥
        (@ite EReal (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
          (Classical.propDecidable _)
          (((α - 1)⁻¹ * Real.log (sandwichedRenyiTrace α ρ σ) : ℝ) : EReal) ⊤) := rfl

/-- For `ρ = 0`, `sandwichedRenyiDiv α 0 σ = ⊥`. -/
@[simp] theorem sandwichedRenyiDiv_zero_left (α : ℝ) (σ : Matrix n n 𝕜) :
    sandwichedRenyiDiv' α 0 σ = ⊥ := by
  rw [sandwichedRenyiDiv_def']; split_ifs <;> simp_all

/-- For nonzero `ρ` satisfying `ker σ ≤ ker ρ`, `sandwichedRenyiDiv` reduces to
`(α - 1)⁻¹ * log (sandwichedRenyiTrace α ρ σ)`. -/
theorem sandwichedRenyiDiv_of_ker_le' {α : ℝ} {ρ σ : Matrix n n 𝕜} (hρ : ρ ≠ 0)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    sandwichedRenyiDiv' α ρ σ =
      (((α - 1)⁻¹ * Real.log (sandwichedRenyiTrace α ρ σ) : ℝ) : EReal) := by
  rw [sandwichedRenyiDiv_def']; split_ifs <;> simp_all

/-- For nonzero `ρ` violating `ker σ ≤ ker ρ`, `sandwichedRenyiDiv α ρ σ = ⊤`. -/
private theorem sandwichedRenyiDiv_of_not_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜} (hρ : ρ ≠ 0)
    (hker : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    sandwichedRenyiDiv' α ρ σ = ⊤ := by
  rw [sandwichedRenyiDiv_def']; split_ifs <;> simp_all

omit [DecidableEq n] in
private lemma posSemidef_conj_hermitian {C A : Matrix n n 𝕜} (hC : C.IsHermitian)
    (hA : A.PosSemidef) : (C * A * C).PosSemidef := by
  simpa only [hC.eq] using hA.mul_mul_conjTranspose_same C

/-- The sandwiched operator `cfc (x ↦ x ^ s) σ * ρ * cfc (x ↦ x ^ s) σ` is positive
semidefinite whenever `ρ` is positive semidefinite. -/
theorem sandwichedRenyiTrace_posSemidef_inner {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (s : ℝ) :
    (cfc (fun x : ℝ ↦ x ^ s) σ * ρ * cfc (fun x : ℝ ↦ x ^ s) σ).PosSemidef :=
  posSemidef_conj_hermitian (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)) hρ

private lemma posSemidef_cfc_rpow_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    (cfc (fun x : ℝ ↦ x ^ r) A).PosSemidef := by
  refine posSemidef_cfc_of_nonneg fun t ht ↦ ?_
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact Real.rpow_nonneg (hA.eigenvalues_nonneg i) r

private lemma posDef_cfc_rpow_of_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) (r : ℝ) :
    (cfc (fun x : ℝ ↦ x ^ r) A).PosDef := by
  rw [hA.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  refine (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).mpr ?_
  rw [posDef_diagonal_iff]
  intro i
  exact RCLike.ofReal_pos.mpr (Real.rpow_pos_of_pos (hA.eigenvalues_pos i) r)

omit [DecidableEq n] in
private lemma posDef_conj_hermitian {C A : Matrix n n 𝕜} (hC : C.PosDef) (hA : A.PosDef) :
    (C * A * C).PosDef := by
  have hH : (C * A * C).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hC.isHermitian.eq, hA.isHermitian.eq,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hvec : star v ᵥ* C = star (C *ᵥ v) := by
    ext i
    simp only [vecMul, dotProduct, Pi.star_apply, mulVec, star_sum, star_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : C j i = star (C i j) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun hC.isHermitian.eq j) i).symm
    rw [hij, mul_comm]
  have hquad : star v ⬝ᵥ (C * A * C) *ᵥ v = star (C *ᵥ v) ⬝ᵥ A *ᵥ (C *ᵥ v) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  rw [hquad]
  have hCv : C *ᵥ v ≠ 0 := by simpa only [mulVec_zero] using hC.mulVec_injective.ne hv
  exact hA.dotProduct_mulVec_pos hCv

private lemma posDef_sandwiched_inner {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (s : ℝ) : (cfc (fun x : ℝ ↦ x ^ s) σ * ρ * cfc (fun x : ℝ ↦ x ^ s) σ).PosDef :=
  posDef_conj_hermitian (posDef_cfc_rpow_of_posDef hσ s) hρ

private lemma sandwichedRenyiTrace_nonneg {α : ℝ} {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    0 ≤ sandwichedRenyiTrace α ρ σ := by
  have hM := sandwichedRenyiTrace_posSemidef_inner (σ := σ) hρ ((1 - α) / (2 * α))
  exact (RCLike.nonneg_iff.mp
    (Matrix.PosSemidef.trace_nonneg (posSemidef_cfc_rpow_of_posSemidef hM α))).1

private lemma sandwichedRenyiTrace_pos {α : ℝ} {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hρ0 : ρ ≠ 0) (hσ : σ.PosDef) : 0 < sandwichedRenyiTrace α ρ σ := by
  set s := (1 - α) / (2 * α)
  set C := cfc (fun x : ℝ ↦ x ^ s) σ
  set M := C * ρ * C
  have hC : C.PosDef := posDef_cfc_rpow_of_posDef hσ s
  have hM_psd : M.PosSemidef := sandwichedRenyiTrace_posSemidef_inner (σ := σ) hρ s
  have hM_ne : M ≠ 0 := by
    intro hzero
    have hCinv : IsUnit C.det := hC.det_pos.ne'.isUnit
    have h1 : C⁻¹ * M * C⁻¹ = 0 := by rw [hzero, mul_zero, zero_mul]
    have h2 : C⁻¹ * (C * ρ * C) * C⁻¹ = ρ := by
      calc C⁻¹ * (C * ρ * C) * C⁻¹ = (C⁻¹ * C) * ρ * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [nonsing_inv_mul C hCinv, mul_nonsing_inv C hCinv, one_mul, mul_one]
    exact hρ0 (h2.symm.trans h1)
  have heig : ∃ i : n, 0 < hM_psd.isHermitian.eigenvalues i := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ i : n, hM_psd.isHermitian.eigenvalues i = 0 := fun i ↦
      le_antisymm (hnone i) (hM_psd.eigenvalues_nonneg i)
    apply hM_ne
    rw [hM_psd.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hdiag : diagonal (RCLike.ofReal ∘ hM_psd.isHermitian.eigenvalues) =
        (0 : Matrix n n 𝕜) := by
      ext i j; simp [diagonal_apply, hall]
    rw [hdiag, mul_zero, zero_mul]
  obtain ⟨i₀, hi₀⟩ := heig
  rw [sandwichedRenyiTrace_def]
  change 0 < RCLike.re (cfc (fun x : ℝ ↦ x ^ α) M).trace
  rw [hM_psd.isHermitian.trace_cfc, map_sum]
  have hterm :
      ∀ i ∈ Finset.univ, 0 ≤ RCLike.re (((hM_psd.isHermitian.eigenvalues i ^ α : ℝ) : 𝕜)) :=
    fun i _ ↦ by
      rw [RCLike.ofReal_re]
      exact Real.rpow_nonneg (hM_psd.eigenvalues_nonneg i) α
  have hterm_pos :
      0 < RCLike.re (((hM_psd.isHermitian.eigenvalues i₀ ^ α : ℝ) : 𝕜)) := by
    rw [RCLike.ofReal_re]; exact Real.rpow_pos_of_pos hi₀ α
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm (Finset.mem_univ i₀))

private lemma schattenNorm_one_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    schattenNorm 1 A = RCLike.re A.trace := by
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA, CFC.rpow_eq_cfc_real hA.nonneg]
  simp only [one_div, inv_one, Real.rpow_one]
  rw [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]

private lemma beigi_func_diff
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) {B : Matrix m m ℂ} (hB : B.PosDef)
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) {Ψσ : Matrix m m ℂ} (hΨσ : Ψσ.PosDef)
    {Y : Matrix n n ℂ} (hY : Y.PosDef) (θ α : ℝ) :
    Differentiable ℂ fun z : ℂ ↦
      (spectralCpow B ((θ⁻¹ : ℝ) * z) *
        spectralCpow Ψσ ((-2⁻¹ : ℝ) * z) *
        Ψ (spectralCpow σ ((2⁻¹ : ℝ) * z) *
          spectralCpow Y ((α : ℂ) * (1 - z)) *
          spectralCpow σ ((2⁻¹ : ℝ) * z)) *
        spectralCpow Ψσ ((-2⁻¹ : ℝ) * z)).trace := by
  have hd_B : EntrywiseDiff fun z ↦ spectralCpow B ((θ⁻¹ : ℝ) * z) :=
    entrywiseDiff_spectralCpow hB (differentiable_const _ |>.mul differentiable_id)
  have hd_Ψσ : EntrywiseDiff fun z ↦ spectralCpow Ψσ ((-2⁻¹ : ℝ) * z) :=
    entrywiseDiff_spectralCpow hΨσ (differentiable_const _ |>.mul differentiable_id)
  have hd_σ : EntrywiseDiff fun z ↦ spectralCpow σ ((2⁻¹ : ℝ) * z) :=
    entrywiseDiff_spectralCpow hσ (differentiable_const _ |>.mul differentiable_id)
  have hd_Y : EntrywiseDiff fun z ↦ spectralCpow Y ((α : ℂ) * (1 - z)) :=
    entrywiseDiff_spectralCpow hY
      (differentiable_const _ |>.mul (differentiable_const _ |>.sub differentiable_id))
  have hd_F1 : EntrywiseDiff fun z ↦
      spectralCpow σ ((2⁻¹ : ℝ) * z) * spectralCpow Y ((α : ℂ) * (1 - z)) *
        spectralCpow σ ((2⁻¹ : ℝ) * z) :=
    entrywiseDiff_mul (entrywiseDiff_mul hd_σ hd_Y) hd_σ
  exact differentiable_trace
    (entrywiseDiff_mul (entrywiseDiff_mul (entrywiseDiff_mul hd_B hd_Ψσ)
      (entrywiseDiff_linearMap Ψ hd_F1)) hd_Ψσ)

private lemma beigi_func_stripBdd
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) {B : Matrix m m ℂ} (hB : B.PosDef)
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) {Ψσ : Matrix m m ℂ} (hΨσ : Ψσ.PosDef)
    {Y : Matrix n n ℂ} (hY : Y.PosDef) {θ α : ℝ} (hθ_pos : 0 < θ) (hα : 1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 →
      ‖(spectralCpow B ((θ⁻¹ : ℝ) * z) *
          spectralCpow Ψσ ((-2⁻¹ : ℝ) * z) *
          Ψ (spectralCpow σ ((2⁻¹ : ℝ) * z) *
            spectralCpow Y ((α : ℂ) * (1 - z)) *
            spectralCpow σ ((2⁻¹ : ℝ) * z)) *
          spectralCpow Ψσ ((-2⁻¹ : ℝ) * z)).trace‖ ≤ C := by
  have hb_B : EntrywiseStripBdd fun z ↦ spectralCpow B ((θ⁻¹ : ℝ) * z) :=
    entrywiseStripBdd_spectralCpow hB (lo := 0) (hi := θ⁻¹) fun z hz ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact ⟨mul_nonneg (inv_nonneg.mpr hθ_pos.le) hz.1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr hθ_pos.le)⟩
  have hb_Ψσ : EntrywiseStripBdd fun z ↦ spectralCpow Ψσ ((-2⁻¹ : ℝ) * z) :=
    entrywiseStripBdd_spectralCpow hΨσ (lo := -2⁻¹) (hi := 0) fun z hz ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hb_σ : EntrywiseStripBdd fun z ↦ spectralCpow σ ((2⁻¹ : ℝ) * z) :=
    entrywiseStripBdd_spectralCpow hσ (lo := 0) (hi := 2⁻¹) fun z hz ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hb_Y : EntrywiseStripBdd fun z ↦ spectralCpow Y ((α : ℂ) * (1 - z)) :=
    entrywiseStripBdd_spectralCpow hY (lo := 0) (hi := α) fun z hz ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.one_re, zero_mul, sub_zero]
      exact ⟨mul_nonneg (zero_lt_one.trans hα).le (sub_nonneg.mpr hz.2), by nlinarith [hz.1]⟩
  have hb_F1 : EntrywiseStripBdd fun z ↦
      spectralCpow σ ((2⁻¹ : ℝ) * z) * spectralCpow Y ((α : ℂ) * (1 - z)) *
        spectralCpow σ ((2⁻¹ : ℝ) * z) :=
    entrywiseStripBdd_mul (entrywiseStripBdd_mul hb_σ hb_Y) hb_σ
  exact stripBdd_trace
    (entrywiseStripBdd_mul (entrywiseStripBdd_mul (entrywiseStripBdd_mul hb_B hb_Ψσ)
      (entrywiseStripBdd_linearMap Ψ hb_F1)) hb_Ψσ)

private lemma beigi_left_bound
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΨσ : (Ψ σ).PosDef) {B : Matrix m m ℂ} (hB : B.PosDef) {α : ℝ} (hα : 1 < α)
    {w : ℂ} (hw : w.re = 0) :
    let θ := (α - 1) / α
    let Y := cfc (fun x : ℝ ↦ x ^ (-θ / 2)) σ * ρ * cfc (fun x : ℝ ↦ x ^ (-θ / 2)) σ
    ‖(spectralCpow B ((θ⁻¹ : ℝ) * w) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
        Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) *
          spectralCpow Y ((α : ℂ) * (1 - w)) *
          spectralCpow σ ((2⁻¹ : ℝ) * w)) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w)).trace‖ ≤ sandwichedRenyiTrace α ρ σ := by
  intro θ Y
  have hY : Y.PosDef := posDef_sandwiched_inner hρ hσ (-θ / 2)
  have hs_eq : -θ / 2 = (1 - α) / (2 * α) := by
    simp only [θ]; field_simp [(zero_lt_one.trans hα).ne']; ring
  have hw_eq : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hw]
  set r₁ : ℝ := θ⁻¹ * w.im
  set r₂ : ℝ := -2⁻¹ * w.im
  set r₃ : ℝ := 2⁻¹ * w.im
  set r₄ : ℝ := -α * w.im
  let U₁ := spectralCpow B (Complex.I * (r₁ : ℂ))
  let U₂ := spectralCpow (Ψ σ) (Complex.I * (r₂ : ℂ))
  let U₃ := spectralCpow σ (Complex.I * (r₃ : ℂ))
  let U₄ := spectralCpow Y (Complex.I * (r₄ : ℂ))
  have hU₁ : ‖U₁‖ ≤ 1 := hB.spectralCpow_pure_imag_opNorm_le_one r₁
  have hU₂ : ‖U₂‖ ≤ 1 := hΨσ.spectralCpow_pure_imag_opNorm_le_one r₂
  have hU₃u : U₃ ∈ Matrix.unitaryGroup n ℂ := hσ.spectralCpow_pure_imag_unitary r₃
  have hU₄u : U₄ ∈ Matrix.unitaryGroup n ℂ := hY.spectralCpow_pure_imag_unitary r₄
  let Yα : Matrix n n ℂ := cfc (fun x : ℝ ↦ x ^ α) Y
  have hYα_psd : Yα.PosSemidef := posSemidef_cfc_rpow_of_posSemidef hY.posSemidef α
  have hB_arg : spectralCpow B ((θ⁻¹ : ℝ) * w) = U₁ := by
    dsimp only [U₁]; congr 1; rw [hw_eq]; simp only [r₁]; push_cast; ring
  have hΨσ_arg : spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) = U₂ := by
    dsimp only [U₂]; congr 1; rw [hw_eq]; simp only [r₂]; push_cast; ring
  have hσ_arg : spectralCpow σ ((2⁻¹ : ℝ) * w) = U₃ := by
    dsimp only [U₃]; congr 1; rw [hw_eq]; simp only [r₃]; push_cast; ring
  have hY_arg : spectralCpow Y ((α : ℂ) * (1 - w)) = Yα * U₄ := by
    dsimp only [U₄, Yα]
    rw [← hY.spectralCpow_ofReal α, ← hY.spectralCpow_add]
    congr 1; rw [hw_eq]; simp only [r₄]; push_cast; ring
  have hf_eq :
      (spectralCpow B ((θ⁻¹ : ℝ) * w) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
        Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) *
          spectralCpow Y ((α : ℂ) * (1 - w)) *
          spectralCpow σ ((2⁻¹ : ℝ) * w)) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w)).trace =
        (((U₂ * U₁ * U₂)ᴴ)ᴴ * Ψ (U₃ * Yα * U₄ * U₃)).trace := by
    rw [hB_arg, hΨσ_arg, hσ_arg, hY_arg, conjTranspose_conjTranspose,
      trace_mul_cycle (U₁ * U₂) (Ψ (U₃ * (Yα * U₄) * U₃)) U₂]
    simp only [Matrix.mul_assoc]
  have hKop : ‖(U₂ * U₁ * U₂)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    calc ‖U₂ * U₁ * U₂‖ ≤ ‖U₂ * U₁‖ * ‖U₂‖ := norm_mul_le _ _
      _ ≤ (‖U₂‖ * ‖U₁‖) * ‖U₂‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  rw [hf_eq]
  calc ‖(((U₂ * U₁ * U₂)ᴴ)ᴴ * Ψ (U₃ * Yα * U₄ * U₃)).trace‖
      ≤ ‖(U₂ * U₁ * U₂)ᴴ‖ * schattenNorm 1 (Ψ (U₃ * Yα * U₄ * U₃)) :=
        norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one _ _
    _ ≤ 1 * schattenNorm 1 (U₃ * Yα * U₄ * U₃) :=
        mul_le_mul hKop (hΨ.schattenNorm_one_map_le_of_isTracePreserving htp _)
          (schattenNorm_nonneg 1 _) zero_le_one
    _ = schattenNorm 1 Yα := by
        rw [one_mul,
          schattenNorm_mul_unitary 1 (U₃ * Yα * U₄) ⟨U₃, hU₃u⟩,
          schattenNorm_mul_unitary 1 (U₃ * Yα) ⟨U₄, hU₄u⟩,
          schattenNorm_unitary_mul 1 ⟨U₃, hU₃u⟩ Yα]
    _ = RCLike.re Yα.trace := schattenNorm_one_of_posSemidef hYα_psd
    _ = sandwichedRenyiTrace α ρ σ := by
        rw [sandwichedRenyiTrace_def]; dsimp only [Yα, Y]; rw [hs_eq]

private lemma beigi_right_bound
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΨσ : (Ψ σ).PosDef) {B : Matrix m m ℂ} (hB : B.PosDef) {α : ℝ} (_hα : 1 < α)
    {w : ℂ} (hw : w.re = 1) :
    let θ := (α - 1) / α
    let Y := cfc (fun x : ℝ ↦ x ^ (-θ / 2)) σ * ρ * cfc (fun x : ℝ ↦ x ^ (-θ / 2)) σ
    ‖(spectralCpow B ((θ⁻¹ : ℝ) * w) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
        Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) *
          spectralCpow Y ((α : ℂ) * (1 - w)) *
          spectralCpow σ ((2⁻¹ : ℝ) * w)) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w)).trace‖ ≤
      RCLike.re (cfc (fun x : ℝ ↦ x ^ θ⁻¹) B).trace := by
  intro θ Y
  have hY : Y.PosDef := posDef_sandwiched_inner hρ hσ (-θ / 2)
  have hw_eq : w = 1 + Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hw]
  set r₁ : ℝ := θ⁻¹ * w.im
  set r₂ : ℝ := -2⁻¹ * w.im
  set r₃ : ℝ := 2⁻¹ * w.im
  set r₄ : ℝ := -α * w.im
  let Bθ : Matrix m m ℂ := cfc (fun x : ℝ ↦ x ^ θ⁻¹) B
  have hBθ_psd : Bθ.PosSemidef := posSemidef_cfc_rpow_of_posSemidef hB.posSemidef θ⁻¹
  let U₁ := spectralCpow B (Complex.I * (r₁ : ℂ))
  let U₂ := spectralCpow (Ψ σ) (Complex.I * (r₂ : ℂ))
  let U₃ := spectralCpow σ (Complex.I * (r₃ : ℂ))
  let U₄ := spectralCpow Y (Complex.I * (r₄ : ℂ))
  have hU₁ : ‖U₁‖ ≤ 1 := hB.spectralCpow_pure_imag_opNorm_le_one r₁
  have hU₂ : ‖U₂‖ ≤ 1 := hΨσ.spectralCpow_pure_imag_opNorm_le_one r₂
  have hU₃ : ‖U₃‖ ≤ 1 := hσ.spectralCpow_pure_imag_opNorm_le_one r₃
  have hU₄ : ‖U₄‖ ≤ 1 := hY.spectralCpow_pure_imag_opNorm_le_one r₄
  let S₁ : Matrix n n ℂ := cfc (fun x : ℝ ↦ x ^ (2⁻¹ : ℝ)) σ
  let S₂ : Matrix m m ℂ := cfc (fun x : ℝ ↦ x ^ (-2⁻¹ : ℝ)) (Ψ σ)
  have hS₁_herm : S₁.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hS₂_herm : S₂.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hB_arg : spectralCpow B ((θ⁻¹ : ℝ) * w) = Bθ * U₁ := by
    dsimp only [Bθ, U₁]
    rw [← hB.spectralCpow_ofReal θ⁻¹, ← hB.spectralCpow_add]
    congr 1; rw [hw_eq]; simp only [r₁]; push_cast; ring
  have hΨσ_argL : spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) = U₂ * S₂ := by
    dsimp only [U₂, S₂]
    rw [← hΨσ.spectralCpow_ofReal (-2⁻¹ : ℝ), ← hΨσ.spectralCpow_add]
    congr 1; rw [hw_eq]; simp only [r₂]; push_cast; ring
  have hΨσ_argR : spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) = S₂ * U₂ := by
    dsimp only [U₂, S₂]
    rw [← hΨσ.spectralCpow_ofReal (-2⁻¹ : ℝ), ← hΨσ.spectralCpow_add]
    congr 1; rw [hw_eq]; simp only [r₂]; push_cast; ring
  have hσ_argL : spectralCpow σ ((2⁻¹ : ℝ) * w) = S₁ * U₃ := by
    dsimp only [U₃, S₁]
    rw [← hσ.spectralCpow_ofReal (2⁻¹ : ℝ), ← hσ.spectralCpow_add]
    congr 1; rw [hw_eq]; simp only [r₃]; push_cast; ring
  have hσ_argR : spectralCpow σ ((2⁻¹ : ℝ) * w) = U₃ * S₁ := by
    dsimp only [U₃, S₁]
    rw [← hσ.spectralCpow_ofReal (2⁻¹ : ℝ), ← hσ.spectralCpow_add]
    congr 1; rw [hw_eq]; simp only [r₃]; push_cast; ring
  have hY_arg : spectralCpow Y ((α : ℂ) * (1 - w)) = U₄ := by
    dsimp only [U₄]; congr 1; rw [hw_eq]; simp only [r₄]; push_cast; ring
  let Φtilde : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun A ↦ S₂ * Ψ (S₁ * A * S₁) * S₂
      map_add' := fun A₁ A₂ ↦ by simp only [mul_add, add_mul, map_add]
      map_smul' := fun c A ↦ by
        simp only [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply] }
  have hΦtilde_pos : IsPositiveLinearMap Φtilde := fun A hA ↦
    posSemidef_conj_hermitian hS₂_herm (hΨ (posSemidef_conj_hermitian hS₁_herm hA))
  have hΦtilde_unital : IsUnitalLinearMap Φtilde := by
    change S₂ * Ψ (S₁ * 1 * S₁) * S₂ = 1
    have hS₁_sq : S₁ * S₁ = σ := by
      calc S₁ * S₁ = spectralCpow σ (2⁻¹ : ℝ) * spectralCpow σ (2⁻¹ : ℝ) := by
            rw [hσ.spectralCpow_ofReal (2⁻¹ : ℝ)]
        _ = spectralCpow σ (((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ)) := (hσ.spectralCpow_add _ _).symm
        _ = spectralCpow σ 1 := by congr 1; push_cast; norm_num
        _ = σ := hσ.spectralCpow_one
    rw [mul_one, hS₁_sq]
    calc S₂ * Ψ σ * S₂
        = spectralCpow (Ψ σ) (-2⁻¹ : ℝ) * spectralCpow (Ψ σ) 1 *
            spectralCpow (Ψ σ) (-2⁻¹ : ℝ) := by
          rw [hΨσ.spectralCpow_ofReal (-2⁻¹ : ℝ), hΨσ.spectralCpow_one]
      _ = spectralCpow (Ψ σ) (((-2⁻¹ : ℝ) : ℂ) + 1 + ((-2⁻¹ : ℝ) : ℂ)) := by
          rw [← hΨσ.spectralCpow_add, ← hΨσ.spectralCpow_add]
      _ = spectralCpow (Ψ σ) 0 := by congr 1; push_cast; norm_num
      _ = 1 := hΨσ.spectralCpow_zero
  let V := U₃ * U₄ * U₃
  have hV : ‖V‖ ≤ 1 := by
    calc ‖U₃ * U₄ * U₃‖ ≤ ‖U₃ * U₄‖ * ‖U₃‖ := norm_mul_le _ _
      _ ≤ (‖U₃‖ * ‖U₄‖) * ‖U₃‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  have hΦV : ‖Φtilde V‖ ≤ 1 := (hΦtilde_pos.opNorm_map_le_of_isUnital hΦtilde_unital V).trans hV
  have hΨ_eq : spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
      Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) * spectralCpow Y ((α : ℂ) * (1 - w)) *
        spectralCpow σ ((2⁻¹ : ℝ) * w)) *
      spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) = U₂ * Φtilde V * U₂ := by
    dsimp only [Φtilde, V]
    nth_rw 1 [hΨσ_argL]
    nth_rw 1 [hΨσ_argR]
    nth_rw 1 [hσ_argL]
    nth_rw 1 [hσ_argR]
    rw [hY_arg]
    have hmid : S₁ * U₃ * U₄ * (U₃ * S₁) = S₁ * (U₃ * U₄ * U₃) * S₁ := by
      simp only [Matrix.mul_assoc]
    rw [hmid]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  have hf_eq :
      (spectralCpow B ((θ⁻¹ : ℝ) * w) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
        Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) *
          spectralCpow Y ((α : ℂ) * (1 - w)) *
          spectralCpow σ ((2⁻¹ : ℝ) * w)) *
        spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w)).trace =
        ((U₁ * U₂ * Φtilde V * U₂) * Bθ).trace := by
    calc (spectralCpow B ((θ⁻¹ : ℝ) * w) *
            spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
            Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) *
              spectralCpow Y ((α : ℂ) * (1 - w)) *
              spectralCpow σ ((2⁻¹ : ℝ) * w)) *
            spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w)).trace
        = (Bθ * U₁ * (spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w) *
            Ψ (spectralCpow σ ((2⁻¹ : ℝ) * w) *
              spectralCpow Y ((α : ℂ) * (1 - w)) *
              spectralCpow σ ((2⁻¹ : ℝ) * w)) *
            spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * w))).trace := by
          rw [hB_arg]; simp only [Matrix.mul_assoc]
      _ = (Bθ * (U₁ * U₂ * Φtilde V * U₂)).trace := by
          rw [hΨ_eq]; simp only [Matrix.mul_assoc]
      _ = ((U₁ * U₂ * Φtilde V * U₂) * Bθ).trace := trace_mul_comm _ _
  let K := (U₁ * U₂ * Φtilde V * U₂)ᴴ
  have hKop : ‖K‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    calc ‖U₁ * U₂ * Φtilde V * U₂‖ ≤ ‖U₁ * U₂ * Φtilde V‖ * ‖U₂‖ := norm_mul_le _ _
      _ ≤ (‖U₁ * U₂‖ * ‖Φtilde V‖) * ‖U₂‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖U₁‖ * ‖U₂‖) * ‖Φtilde V‖) * ‖U₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((1 * 1) * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  rw [hf_eq, show (U₁ * U₂ * Φtilde V * U₂) * Bθ = Kᴴ * Bθ by simp [K]]
  calc ‖(Kᴴ * Bθ).trace‖ ≤ ‖K‖ * schattenNorm 1 Bθ :=
        norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one K Bθ
    _ ≤ 1 * schattenNorm 1 Bθ := mul_le_mul_of_nonneg_right hKop (schattenNorm_nonneg 1 Bθ)
    _ = RCLike.re Bθ.trace := by rw [one_mul, schattenNorm_one_of_posSemidef hBθ_psd]

private lemma beigi_interpolation_core
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΨσ : (Ψ σ).PosDef) {B : Matrix m m ℂ} (hB : B.PosDef) {α : ℝ} (hα : 1 < α) :
    let θ := (α - 1) / α
    let M := cfc (fun x : ℝ ↦ x ^ (-θ / 2)) (Ψ σ) * Ψ ρ * cfc (fun x : ℝ ↦ x ^ (-θ / 2)) (Ψ σ)
    ‖(B * M).trace‖ ≤
      (sandwichedRenyiTrace α ρ σ) ^ (1 - θ) *
        (RCLike.re (cfc (fun x : ℝ ↦ x ^ θ⁻¹) B).trace) ^ θ := by
  intro θ M
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hα) (zero_lt_one.trans hα)
  have hθ_lt : θ < 1 := by rw [div_lt_one (zero_lt_one.trans hα)]; linarith
  have hθ_mul : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ_pos.ne'
  have hα_mul : α * (1 - θ) = 1 := by
    simp only [θ]; field_simp [(zero_lt_one.trans hα).ne']; ring
  let Y : Matrix n n ℂ :=
    cfc (fun x : ℝ ↦ x ^ (-θ / 2)) σ * ρ * cfc (fun x : ℝ ↦ x ^ (-θ / 2)) σ
  have hY : Y.PosDef := posDef_sandwiched_inner hρ hσ (-θ / 2)
  let f : ℂ → ℂ := fun z ↦
    (spectralCpow B ((θ⁻¹ : ℝ) * z) *
      spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * z) *
      Ψ (spectralCpow σ ((2⁻¹ : ℝ) * z) *
        spectralCpow Y ((α : ℂ) * (1 - z)) *
        spectralCpow σ ((2⁻¹ : ℝ) * z)) *
      spectralCpow (Ψ σ) ((-2⁻¹ : ℝ) * z)).trace
  have hf_diff : Differentiable ℂ f := beigi_func_diff Ψ hB hσ hΨσ hY θ α
  have hgrowth : ∃ A B_exp : ℝ, f =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo 0 1)]
      fun w ↦ Real.exp (B_exp * ‖w‖ ^ A) := by
    obtain ⟨C, _, hC⟩ := beigi_func_stripBdd Ψ hB hσ hΨσ hY hθ_pos hα
    refine ⟨0, 0, Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards [(eventually_mem_principal (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1)).filter_mono
      inf_le_right] with w hw
    simpa only [zero_mul, Real.exp_zero, Real.norm_of_nonneg zero_le_one, mul_one] using
      hC w ⟨hw.1.le, hw.2.le⟩
  have ha : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ sandwichedRenyiTrace α ρ σ :=
    fun w hw ↦ beigi_left_bound hΨ htp hρ hσ hΨσ hB hα hw
  have hb : ∀ w : ℂ, w.re = 1 →
      ‖f w‖ ≤ RCLike.re (cfc (fun x : ℝ ↦ x ^ θ⁻¹) B).trace :=
    fun w hw ↦ beigi_right_bound hΨ hρ hσ hΨσ hB hα hw
  have hinterp := TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow (a := 0) (b := 1)
    (z := (θ : ℂ)) zero_lt_one hf_diff.diffContOnCl hgrowth ha hb
    (by simp [hθ_pos.le, hθ_lt.le])
  have hf_θ : f (θ : ℂ) = (B * M).trace := by
    dsimp only [f]
    have h1 : ((θ⁻¹ : ℝ) : ℂ) * (θ : ℂ) = (1 : ℂ) := by exact_mod_cast hθ_mul
    have h2 : ((-2⁻¹ : ℝ) : ℂ) * (θ : ℂ) = ((-θ / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : ((2⁻¹ : ℝ) : ℂ) * (θ : ℂ) = ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
    have h4 : (α : ℂ) * (1 - (θ : ℂ)) = (1 : ℂ) := by exact_mod_cast hα_mul
    rw [h1, h2, h3, h4, hB.spectralCpow_one, hΨσ.spectralCpow_ofReal (-θ / 2),
      hσ.spectralCpow_ofReal (θ / 2), hY.spectralCpow_one]
    have hmid : cfc (fun x : ℝ ↦ x ^ (θ / 2)) σ * Y * cfc (fun x : ℝ ↦ x ^ (θ / 2)) σ = ρ := by
      dsimp only [Y]
      rw [← hσ.spectralCpow_ofReal (θ / 2), ← hσ.spectralCpow_ofReal (-θ / 2)]
      calc spectralCpow σ (θ / 2 : ℝ) * (spectralCpow σ (-θ / 2 : ℝ) * ρ *
              spectralCpow σ (-θ / 2 : ℝ)) * spectralCpow σ (θ / 2 : ℝ)
          = (spectralCpow σ (θ / 2 : ℝ) * spectralCpow σ (-θ / 2 : ℝ)) * ρ *
              (spectralCpow σ (-θ / 2 : ℝ) * spectralCpow σ (θ / 2 : ℝ)) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * ρ * 1 := by
            rw [← hσ.spectralCpow_add, ← hσ.spectralCpow_add]
            have hz1 : ((θ / 2 : ℝ) : ℂ) + ((-θ / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
            have hz2 : ((-θ / 2 : ℝ) : ℂ) + ((θ / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
            rw [hz1, hz2, hσ.spectralCpow_zero]
        _ = ρ := by rw [one_mul, mul_one]
    rw [hmid]
    dsimp only [M]
    simp only [Matrix.mul_assoc]
  simpa only [hf_θ, Complex.ofReal_re, sub_zero, div_one] using hinterp

private lemma sandwichedRenyiTrace_map_le_posDef
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΨσ : (Ψ σ).PosDef) {α : ℝ} (hα : 1 < α) :
    sandwichedRenyiTrace α (Ψ ρ) (Ψ σ) ≤ sandwichedRenyiTrace α ρ σ := by
  set θ := (α - 1) / α
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hα) (zero_lt_one.trans hα)
  have hθ_lt : θ < 1 := by rw [div_lt_one (zero_lt_one.trans hα)]; linarith
  have hs_eq : -θ / 2 = (1 - α) / (2 * α) := by
    simp only [θ]; field_simp [(zero_lt_one.trans hα).ne']; ring
  set M := cfc (fun x : ℝ ↦ x ^ (-θ / 2)) (Ψ σ) * Ψ ρ * cfc (fun x : ℝ ↦ x ^ (-θ / 2)) (Ψ σ)
  have hM_psd : M.PosSemidef :=
    sandwichedRenyiTrace_posSemidef_inner (σ := Ψ σ) (hΨ hρ.posSemidef) (-θ / 2)
  let μ := hM_psd.isHermitian.eigenvalues
  have hμ_nn (i : m) : 0 ≤ μ i := hM_psd.eigenvalues_nonneg i
  have hB_est (δ : ℝ) (hδ : 0 < δ) :
      ∑ i : m, (μ i + δ) ^ (α - 1) * μ i ≤
        (sandwichedRenyiTrace α ρ σ) ^ (1 - θ) * (∑ i : m, (μ i + δ) ^ α) ^ θ := by
    let B := cfc (fun x : ℝ ↦ (x + δ) ^ (α - 1)) M
    have hB : B.PosDef := by
      dsimp only [B]
      rw [hM_psd.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      refine (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).mpr ?_
      rw [posDef_diagonal_iff]
      intro i
      exact RCLike.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hμ_nn i) hδ) (α - 1))
    have hinterp := beigi_interpolation_core hΨ htp hρ hσ hΨσ hB hα
    change ‖(B * M).trace‖ ≤
      (sandwichedRenyiTrace α ρ σ) ^ (1 - θ) *
        (RCLike.re (cfc (fun x : ℝ ↦ x ^ θ⁻¹) B).trace) ^ θ at hinterp
    have hBM_tr : (B * M).trace = ((∑ i : m, (μ i + δ) ^ (α - 1) * μ i : ℝ) : ℂ) := by
      rw [show M = cfc (fun x : ℝ ↦ x) M from (cfc_id' ℝ M hM_psd.isHermitian.isSelfAdjoint).symm]
      rw [← cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
        (M.finite_real_spectrum.continuousOn _), hM_psd.isHermitian.trace_cfc]
      dsimp only [μ]
      rw [← RCLike.ofReal_sum]
      rfl
    have hBM_norm : ‖(B * M).trace‖ = ∑ i : m, (μ i + δ) ^ (α - 1) * μ i := by
      rw [hBM_tr, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (add_pos_of_nonneg_of_pos (hμ_nn i) hδ).le _) (hμ_nn i))]
    have hBθ_tr : RCLike.re (cfc (fun x : ℝ ↦ x ^ θ⁻¹) B).trace = ∑ i : m, (μ i + δ) ^ α := by
      have hcomp : cfc (fun x : ℝ ↦ x ^ θ⁻¹) B = cfc (fun x : ℝ ↦ (x + δ) ^ α) M := by
        dsimp only [B]
        rw [← cfc_comp' (fun x : ℝ ↦ x ^ θ⁻¹) (fun x : ℝ ↦ (x + δ) ^ (α - 1)) M
          ((M.finite_real_spectrum.image _).continuousOn _)
          (M.finite_real_spectrum.continuousOn _) hM_psd.isHermitian.isSelfAdjoint]
        refine cfc_congr fun x hx ↦ ?_
        rw [hM_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        rw [← Real.rpow_mul (add_pos_of_nonneg_of_pos (hμ_nn i) hδ).le]
        congr 1
        simp only [θ]; field_simp [(sub_pos.mpr hα).ne', (zero_lt_one.trans hα).ne']
      rw [hcomp, hM_psd.isHermitian.trace_cfc, map_sum]
      dsimp only [μ]
      simp
    rwa [hBM_norm, hBθ_tr] at hinterp
  have hQ_out : sandwichedRenyiTrace α (Ψ ρ) (Ψ σ) = ∑ i : m, μ i ^ α := by
    rw [sandwichedRenyiTrace_def, ← hs_eq]
    change RCLike.re (cfc (fun x : ℝ ↦ x ^ α) M).trace = ∑ i : m, μ i ^ α
    rw [hM_psd.isHermitian.trace_cfc, map_sum]
    dsimp only [μ]
    simp
  have h_lhs_lim : Tendsto (fun δ : ℝ ↦ ∑ i : m, (μ i + δ) ^ (α - 1) * μ i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : m, μ i ^ α)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hlim_pow : Tendsto (fun δ : ℝ ↦ (μ i + δ) ^ (α - 1)) (𝓝[>] (0 : ℝ))
        (𝓝 ((μ i + 0) ^ (α - 1))) :=
      (ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inr (sub_pos.mpr hα))).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hlim_pow.mul (tendsto_const_nhds (x := μ i))
    rw [add_zero] at hmul
    rcases (hμ_nn i).eq_or_lt with h0 | hpos
    · simp [← h0, Real.zero_rpow (zero_lt_one.trans hα).ne']
    · simpa only [← Real.rpow_add_one hpos.ne' (α - 1), sub_add_cancel] using hmul
  have h_rhs_lim : Tendsto (fun δ : ℝ ↦
        (sandwichedRenyiTrace α ρ σ) ^ (1 - θ) * (∑ i : m, (μ i + δ) ^ α) ^ θ)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((sandwichedRenyiTrace α ρ σ) ^ (1 - θ) * (∑ i : m, μ i ^ α) ^ θ)) := by
    refine tendsto_const_nhds.mul ?_
    refine Tendsto.rpow ?_ tendsto_const_nhds (Or.inr hθ_pos)
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hlim : Tendsto (fun δ : ℝ ↦ (μ i + δ) ^ α) (𝓝[>] (0 : ℝ)) (𝓝 ((μ i + 0) ^ α)) :=
      ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inr (zero_lt_one.trans hα))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using hlim
  have hmain : sandwichedRenyiTrace α (Ψ ρ) (Ψ σ) ≤
      (sandwichedRenyiTrace α ρ σ) ^ (1 - θ) *
        (sandwichedRenyiTrace α (Ψ ρ) (Ψ σ)) ^ θ := by
    rw [hQ_out]
    exact le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ hB_est δ hδ)
  have hQ_out_nn : 0 ≤ sandwichedRenyiTrace α (Ψ ρ) (Ψ σ) :=
    sandwichedRenyiTrace_nonneg (hΨ hρ.posSemidef)
  rcases hQ_out_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact sandwichedRenyiTrace_nonneg hρ.posSemidef
  · have h_div : (sandwichedRenyiTrace α (Ψ ρ) (Ψ σ)) ^ (1 - θ) ≤
        (sandwichedRenyiTrace α ρ σ) ^ (1 - θ) := by
      have hpow_pos : 0 < (sandwichedRenyiTrace α (Ψ ρ) (Ψ σ)) ^ θ :=
        Real.rpow_pos_of_pos hpos θ
      have hle := div_le_div_of_nonneg_right hmain hpow_pos.le
      rw [mul_div_cancel_right₀ _ hpow_pos.ne'] at hle
      conv_lhs at hle => lhs; rw [← Real.rpow_one (sandwichedRenyiTrace α (Ψ ρ) (Ψ σ))]
      rw [← Real.rpow_sub hpos] at hle
      simpa only [Real.rpow_one] using hle
    exact (Real.rpow_le_rpow_iff hQ_out_nn (sandwichedRenyiTrace_nonneg hρ.posSemidef)
      (sub_pos.mpr hθ_lt)).mp h_div

/-- **Beigi's sandwiched Rényi data processing inequality (`Q̃_α`, `α > 1`)**: for a positive
trace-preserving linear map `Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ`, positive semidefinite `ρ`,
and positive definite `σ` with `(Ψ σ).PosDef`,
`sandwichedRenyiTrace α (Ψ ρ) (Ψ σ) ≤ sandwichedRenyiTrace α ρ σ`. -/
theorem sandwichedRenyiTrace_map_le_of_isPositive_isTracePreserving
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosDef) (hΨσ : (Ψ σ).PosDef) {α : ℝ} (hα : 1 < α) :
    sandwichedRenyiTrace α (Ψ ρ) (Ψ σ) ≤ sandwichedRenyiTrace α ρ σ := by
  have hρε (ε : ℝ) (hε : 0 < ε) : (ρ + ε • (1 : Matrix n n ℂ)).PosDef := by
    simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hρ
  have hbound (ε : ℝ) (hε : 0 < ε) :
      sandwichedRenyiTrace α (Ψ (ρ + ε • 1)) (Ψ σ) ≤ sandwichedRenyiTrace α (ρ + ε • 1) σ :=
    sandwichedRenyiTrace_map_le_posDef hΨ htp (hρε ε hε) hσ hΨσ hα
  let g_cont : Matrix m m ℂ → ℝ := fun A ↦
    RCLike.re (cfc (fun x : ℝ ↦ (max x 0) ^ α) A).trace
  let f_cont : Matrix n n ℂ → ℝ := fun A ↦
    RCLike.re (cfc (fun x : ℝ ↦ (max x 0) ^ α) A).trace
  have hpow_cont : Continuous (fun x : ℝ ↦ (max x 0) ^ α) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inr (zero_lt_one.trans hα).le
  have hg_cont : ContinuousOn g_cont {A : Matrix m m ℂ | A.IsHermitian} :=
    (RCLike.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn
      (TauCeti.continuousOn_matrix_cfc hpow_cont)
  have hf_cont : ContinuousOn f_cont {A : Matrix n n ℂ | A.IsHermitian} :=
    (RCLike.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn
      (TauCeti.continuousOn_matrix_cfc hpow_cont)
  have h_eq_rhs (X : Matrix n n ℂ) (hX : X.PosSemidef) :
      sandwichedRenyiTrace α X σ =
        f_cont (cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) σ * X *
          cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) σ) := by
    have hM := sandwichedRenyiTrace_posSemidef_inner (σ := σ) hX ((1 - α) / (2 * α))
    rw [sandwichedRenyiTrace_def]
    dsimp only [f_cont]
    congr 2
    exact cfc_congr fun x hx ↦ by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [max_eq_left (hM.eigenvalues_nonneg i)]
  have h_eq_lhs (Y : Matrix m m ℂ) (hY : Y.PosSemidef) :
      sandwichedRenyiTrace α Y (Ψ σ) =
        g_cont (cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) (Ψ σ) * Y *
          cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) (Ψ σ)) := by
    have hM := sandwichedRenyiTrace_posSemidef_inner (σ := Ψ σ) hY ((1 - α) / (2 * α))
    rw [sandwichedRenyiTrace_def]
    dsimp only [g_cont]
    congr 2
    exact cfc_congr fun x hx ↦ by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [max_eq_left (hM.eigenvalues_nonneg i)]
  have hρ_tendsto : Tendsto (fun ε : ℝ ↦ ρ + ε • (1 : Matrix n n ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    have hc : Continuous (fun ε : ℝ ↦ ρ + ε • (1 : Matrix n n ℂ)) := by fun_prop
    simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hΨ_cont : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  have hM_rhs_tendsto :
      Tendsto (fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) σ * (ρ + ε • 1) *
          cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) σ)
        (𝓝[>] 0)
        (𝓝 (cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) σ * ρ *
          cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) σ)) :=
    (tendsto_const_nhds.mul hρ_tendsto).mul tendsto_const_nhds
  have hM_lhs_tendsto :
      Tendsto (fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) (Ψ σ) *
          Ψ (ρ + ε • 1) * cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) (Ψ σ))
        (𝓝[>] 0)
        (𝓝 (cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) (Ψ σ) * Ψ ρ *
          cfc (fun x : ℝ ↦ x ^ ((1 - α) / (2 * α))) (Ψ σ))) :=
    (tendsto_const_nhds.mul (hΨ_cont.tendsto _ |>.comp hρ_tendsto)).mul tendsto_const_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ sandwichedRenyiTrace α (ρ + ε • 1) σ) (𝓝[>] 0)
      (𝓝 (sandwichedRenyiTrace α ρ σ)) := by
    have ht := (hf_cont.continuousWithinAt
      (sandwichedRenyiTrace_posSemidef_inner
        (σ := σ) hρ ((1 - α) / (2 * α))).isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_rhs_tendsto
        (eventually_mem_nhdsWithin.mono fun ε hε ↦
          (sandwichedRenyiTrace_posSemidef_inner (σ := σ) (hρε ε hε).posSemidef _).isHermitian))
    rw [← h_eq_rhs ρ hρ] at ht
    refine ht.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    exact (h_eq_rhs _ (hρε ε hε).posSemidef).symm
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ sandwichedRenyiTrace α (Ψ (ρ + ε • 1)) (Ψ σ)) (𝓝[>] 0)
      (𝓝 (sandwichedRenyiTrace α (Ψ ρ) (Ψ σ))) := by
    have ht := (hg_cont.continuousWithinAt
      (sandwichedRenyiTrace_posSemidef_inner (σ := Ψ σ) (hΨ hρ)
        ((1 - α) / (2 * α))).isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_lhs_tendsto
        (eventually_mem_nhdsWithin.mono fun ε hε ↦
          (sandwichedRenyiTrace_posSemidef_inner (σ := Ψ σ)
            (hΨ (hρε ε hε).posSemidef) _).isHermitian))
    rw [← h_eq_lhs (Ψ ρ) (hΨ hρ)] at ht
    refine ht.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    exact (h_eq_lhs _ (hΨ (hρε ε hε).posSemidef)).symm
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ hbound ε hε)

/-- **Beigi's sandwiched Rényi data processing inequality (`D̃_α`, `α > 1`)** for positive
trace-preserving maps and positive definite references. -/
theorem sandwichedRenyiDiv_map_le_of_isPositive_isTracePreserving
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosDef) (hΨσ : (Ψ σ).PosDef) {α : ℝ} (hα : 1 < α) :
    sandwichedRenyiDiv' α (Ψ ρ) (Ψ σ) ≤ sandwichedRenyiDiv' α ρ σ := by
  classical
  rcases eq_or_ne (Ψ ρ) 0 with hΨρ0 | hΨρ_ne
  · simp [hΨρ0]
  have hρ_ne : ρ ≠ 0 := fun h ↦ hΨρ_ne (by rw [h, map_zero])
  have hker₁ : LinearMap.ker (Ψ σ).mulVecLin ≤ LinearMap.ker (Ψ ρ).mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hΨσ.mulVec_injective]; exact bot_le
  have hker₂ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le
  rw [sandwichedRenyiDiv_of_ker_le' hΨρ_ne hker₁, sandwichedRenyiDiv_of_ker_le' hρ_ne hker₂,
    EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr hα).le)
  exact Real.log_le_log (sandwichedRenyiTrace_pos (hΨ hρ) hΨρ_ne hΨσ)
    (sandwichedRenyiTrace_map_le_of_isPositive_isTracePreserving hΨ htp hρ hσ hΨσ hα)

end SandwichedRenyi

/-! ### Section 4: Non-Vacuity Witness (`α = 2` on `Fin 2`) -/

section Witness

/-- Concrete `Fin 2` witness for Beigi's sandwiched Rényi data processing inequality (`α = 2`):
under the depolarizing channel `Ψ(A) = Tr(A) · (I₂ / 2)`, the divergence between
`ρ = diag(1, 0)` and `σ = I₂ / 2` drops strictly from `log 2` to `0`. -/
theorem exists_strict_sandwichedRenyiDiv_gap_fin_two :
    ∃ (Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      IsPositiveLinearMap Ψ ∧ IsTracePreservingLinearMap Ψ ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧ (Ψ σ).PosDef ∧
      sandwichedRenyiDiv' 2 (Ψ ρ) (Ψ σ) = 0 ∧
      sandwichedRenyiDiv' 2 ρ σ = (Real.log 2 : EReal) ∧
      sandwichedRenyiDiv' 2 (Ψ ρ) (Ψ σ) < sandwichedRenyiDiv' 2 ρ σ := by
  let Mmix : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hMmix_pd : Mmix.PosDef := by
    simpa [Mmix] using (posDef_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hMmix_dm : Mmix.IsDensityMatrix := by
    simpa [Mmix] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A ↦ A.trace • Mmix
      map_add' := fun A₁ A₂ ↦ by simp only [trace_add, add_smul]
      map_smul' := fun c A ↦ by simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul] }
  have hΨ_pos : IsPositiveLinearMap Ψ := by
    intro A hA
    have htr_nn := Matrix.PosSemidef.trace_nonneg hA
    rw [Complex.le_def] at htr_nn
    have htr : A.trace = (A.trace.re : ℂ) := Complex.ext rfl htr_nn.2.symm
    have hsmul : (A.trace.re : ℂ) • Mmix = A.trace.re • Mmix := by ext i j; simp
    change (A.trace • Mmix).PosSemidef
    rw [htr, hsmul]
    exact hMmix_pd.posSemidef.smul htr_nn.1
  have hΨ_tp : IsTracePreservingLinearMap Ψ := by
    intro A
    simp [Ψ, trace_smul, hMmix_dm.trace]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  have hρ_psd : ρ.PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hρ_dm : ρ.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hρ_psd, by simp [ρ, trace_diagonal, Fin.sum_univ_two]⟩
  have hΨρ : Ψ ρ = Mmix := by simp [Ψ, hρ_dm.trace]
  have hΨMmix : Ψ Mmix = Mmix := by simp [Ψ, hMmix_dm.trace]
  have hMmix_ne : Mmix ≠ 0 := fun h ↦ by
    have := hMmix_dm.trace; simp [h] at this
  have hcfc_Mmix (r : ℝ) : cfc (fun x : ℝ ↦ x ^ r) Mmix =
      ((2⁻¹ : ℝ) ^ r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [Mmix]
    rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hdiv_out : sandwichedRenyiDiv' 2 (Ψ ρ) (Ψ Mmix) = 0 := by
    rw [hΨρ, hΨMmix, sandwichedRenyiDiv_of_ker_le' hMmix_ne le_rfl]
    have htr_one : sandwichedRenyiTrace 2 Mmix Mmix = 1 := by
      rw [sandwichedRenyiTrace_def]
      have hs : (1 - (2 : ℝ)) / (2 * 2) = -(4⁻¹ : ℝ) := by norm_num
      have hM : cfc (fun x : ℝ ↦ x ^ ((1 - (2 : ℝ)) / (2 * 2))) Mmix * Mmix *
          cfc (fun x : ℝ ↦ x ^ ((1 - (2 : ℝ)) / (2 * 2))) Mmix =
          ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hs, hcfc_Mmix]
        conv_lhs => lhs; rhs; dsimp only [Mmix]
        rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, smul_smul]
        congr 1
        have hp1 : (2⁻¹ : ℝ) ^ (-(4⁻¹ : ℝ)) * (2⁻¹ : ℝ) ^ (-(4⁻¹ : ℝ)) * (2⁻¹ : ℝ) =
            (2⁻¹ : ℝ) ^ (-(4⁻¹ : ℝ) + -(4⁻¹ : ℝ)) * (2⁻¹ : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add (by norm_num), Real.rpow_one]
        rw [hp1, ← Real.rpow_add (by norm_num)]
        norm_num
      dsimp only
      rw [hM, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
        trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
        RCLike.natCast_re, Fintype.card_fin, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [htr_one]
    norm_num
  have hρ_ne : ρ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [ρ] at this
  have hdiv_in : sandwichedRenyiDiv' 2 ρ Mmix = (Real.log 2 : EReal) := by
    have hker : LinearMap.ker Mmix.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hMmix_pd.mulVec_injective]; exact bot_le
    rw [sandwichedRenyiDiv_of_ker_le' hρ_ne hker]
    have htr_two : sandwichedRenyiTrace 2 ρ Mmix = 2 := by
      rw [sandwichedRenyiTrace_def]
      have hs : (1 - (2 : ℝ)) / (2 * 2) = -(4⁻¹ : ℝ) := by norm_num
      have hM : cfc (fun x : ℝ ↦ x ^ ((1 - (2 : ℝ)) / (2 * 2))) Mmix * ρ *
          cfc (fun x : ℝ ↦ x ^ ((1 - (2 : ℝ)) / (2 * 2))) Mmix =
          ((2 : ℝ) ^ (2⁻¹ : ℝ)) • ρ := by
        rw [hs, hcfc_Mmix, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
        congr 1
        rw [← Real.rpow_add (by norm_num), show -(4⁻¹ : ℝ) + -(4⁻¹ : ℝ) = -(2⁻¹ : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
      dsimp only
      rw [hM]
      have hM_herm : (((2 : ℝ) ^ (2⁻¹ : ℝ)) • ρ).IsHermitian :=
        hρ_psd.isHermitian.smul (IsSelfAdjoint.all _)
      have hsq : cfc (fun x : ℝ ↦ x ^ (2 : ℝ)) (((2 : ℝ) ^ (2⁻¹ : ℝ)) • ρ) =
          (((2 : ℝ) ^ (2⁻¹ : ℝ)) • ρ) ^ 2 := by
        rw [cfc_congr (g := fun x : ℝ ↦ x ^ 2) (fun x _ ↦ Real.rpow_two x),
          cfc_pow_id _ 2 hM_herm.isSelfAdjoint]
      have hρ_sq : ρ * ρ = ρ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, Matrix.mul_apply, Fin.sum_univ_two]
      have hM2 : (((2 : ℝ) ^ (2⁻¹ : ℝ)) • ρ) ^ 2 = (2 : ℝ) • ρ := by
        rw [sq, smul_mul_smul_comm, hρ_sq, ← Real.rpow_add (by norm_num)]
        norm_num
      rw [hsq, hM2, trace_smul, hρ_dm.trace, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re]
    rw [htr_two]
    norm_num
  refine ⟨Ψ, ρ, Mmix, hΨ_pos, hΨ_tp, hρ_dm, hMmix_dm, hMmix_pd,
    (by rw [hΨMmix]; exact hMmix_pd), hdiv_out, hdiv_in, ?_⟩
  rw [hdiv_out, hdiv_in, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Real.log_pos one_lt_two

end Witness

end Matrix
