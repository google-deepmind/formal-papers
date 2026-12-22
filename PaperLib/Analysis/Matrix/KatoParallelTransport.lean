module

public import PaperLib.Analysis.Matrix.KatoEigenprojector
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.ODE.ExistUnique
import PaperLib.Analysis.ODE.AnalyticSystem

/-!
# Kato Parallel Transport, Horizontal Gauge, and Pseudoinverse Eigenvector Derivatives

Adiabatic parallel transport for simple eigenbranches of real-analytic complex Hermitian matrix
families, connecting Kato's commutator `[P', P]`, the horizontal gauge `⟨v, v'⟩ = 0`, the Hermitian
Moore–Penrose pseudoinverse `(M - λ I)⁺`, and the spectral-sum eigenvector derivative formula.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise NNReal

namespace Matrix

section EntrywiseHelpers

private lemma analyticOnNhd_matrix_iff {n E : Type*} [Fintype n] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Matrix n n ℂ} {s : Set E} :
    AnalyticOnNhd ℝ F s ↔ ∀ i j : n, AnalyticOnNhd ℝ (fun y ↦ F y i j) s :=
  (analyticOnNhd_pi_iff (f := fun (i : n) y ↦ F y i)).trans
    (forall_congr' fun _ ↦ analyticOnNhd_pi_iff)

private lemma hasDerivAt_matrix_iff {n : Type*} [Finite n] {A : ℝ → Matrix n n ℂ}
    {A' : Matrix n n ℂ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ i j : n, HasDerivAt (fun t ↦ A t i j) (A' i j) s := by
  let _ : Fintype n := Fintype.ofFinite n
  exact ⟨fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j,
   fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j⟩

private lemma continuousOn_matrix_of_analyticOnNhd {n : Type*} [Fintype n] {I : Set ℝ}
    {A : ℝ → Matrix n n ℂ} (hA : AnalyticOnNhd ℝ A I) : ContinuousOn A I :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (analyticOnNhd_matrix_iff.mp hA i j).continuousOn

private lemma analyticOnNhd_matrix_deriv {n : Type*} [Fintype n] {I : Set ℝ} (hI : IsOpen I)
    {A : ℝ → Matrix n n ℂ} (hA : AnalyticOnNhd ℝ A I) : AnalyticOnNhd ℝ (deriv A) I :=
  analyticOnNhd_matrix_iff.mpr fun i j ↦
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).comp_analyticOnNhd
      (analyticOnNhd_matrix_iff.mp hA i j).fderiv).congr hI fun s hs ↦
      (hasDerivAt_matrix_iff.mp (hA s hs).differentiableAt.hasDerivAt i j).deriv

private lemma analyticOnNhd_matrix_mul {n : Type*} [Fintype n] {I : Set ℝ}
    {A B : ℝ → Matrix n n ℂ} (hA : AnalyticOnNhd ℝ A I) (hB : AnalyticOnNhd ℝ B I) :
    AnalyticOnNhd ℝ (fun s ↦ A s * B s) I :=
  analyticOnNhd_matrix_iff.mpr fun i j ↦ Finset.analyticOnNhd_fun_sum Finset.univ fun k _ ↦
    (analyticOnNhd_matrix_iff.mp hA i k).mul (analyticOnNhd_matrix_iff.mp hB k j)

private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n] {A B : ℝ → Matrix n n ℂ}
    {A' B' : Matrix n n ℂ} {s : ℝ} (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B s + A s * B') s :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_iff.mp hA i k).mul (hasDerivAt_matrix_iff.mp hB k j)

private lemma hasDerivAt_mulVec {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    {v : ℝ → (n → ℂ)} {A' : Matrix n n ℂ} {v' : n → ℂ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ A t *ᵥ v t) (A' *ᵥ v s + A s *ᵥ v') s :=
  hasDerivAt_pi.mpr fun i ↦ by
    simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_matrix_iff.mp hA i j).mul (hasDerivAt_pi.mp hv j)

private lemma hasDerivAt_star_dotProduct {n : Type*} [Fintype n] {u v : ℝ → (n → ℂ)}
    {u' v' : n → ℂ} {s : ℝ} (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ star (u t) ⬝ᵥ v t) (star u' ⬝ᵥ v s + star (u s) ⬝ᵥ v') s := by
  simp only [dotProduct, Pi.star_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hu i).star.mul (hasDerivAt_pi.mp hv i)

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) s :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf

private lemma eigenprojector_analytic_and_deriv {n : Type*} [Fintype n] {I : Set ℝ} (hI : IsOpen I)
    {M : ℝ → Matrix n n ℂ} (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ s ∈ I, (M s).IsHermitian)
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ)) :
    let P : ℝ → Matrix n n ℂ := fun s ↦ (M s).eigenprojector (lam s : ℂ)
    AnalyticOnNhd ℝ lam I ∧ AnalyticOnNhd ℝ P I ∧ AnalyticOnNhd ℝ (deriv P) I ∧
      ∀ s ∈ I, HasDerivAt P (deriv P s) s ∧ P s * P s = P s ∧
        deriv P s * P s + P s * deriv P s = deriv P s ∧ P s * deriv P s * P s = 0 := by
  intro P
  obtain ⟨hlam_ana, hP_ana⟩ :=
    analyticOnNhd_hermitianSimpleEigenpair_real_of_continuousOn hI hM_ana hM_herm hlam_cont
      hlam_simple
  refine ⟨hlam_ana, hP_ana, analyticOnNhd_matrix_deriv hI hP_ana, fun s hs ↦ ?_⟩
  have hidem : P s * P s = P s := eigenprojector_mul_self (hM_herm s hs) (hlam_simple s hs)
  have hP_d : HasDerivAt P (deriv P s) s := (hP_ana s hs).differentiableAt.hasDerivAt
  have heq := hasDerivAt_idem_mul_add_mul_deriv hP_d (Filter.mem_of_superset (hI.mem_nhds hs)
    fun t ht ↦ eigenprojector_mul_self (hM_herm t ht) (hlam_simple t ht))
  exact ⟨hP_d, hidem, heq, idem_mul_deriv_mul_idem_eq_zero hidem heq⟩

end EntrywiseHelpers

/-! ### 1. Pseudoinverse–Reduced Resolvent Bridge and Real-Analyticity -/

section PseudoInverseBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `A` with simple eigenvalue `μ` and reduced resolvent `G` relative to
`A.eigenprojector μ`, `(A - μ • 1).hermitianPseudoInverse = -G`. -/
theorem hermitianPseudoInverse_sub_smul_one_eq_neg_reducedResolvent {A G : Matrix n n ℂ} {μ : ℂ}
    (hA : A.IsHermitian) (hμ : A.IsGeomSimpleEigenvalue μ)
    (hG : IsReducedResolvent (A.eigenprojector μ) A μ G) :
    (A - μ • (1 : Matrix n n ℂ)).hermitianPseudoInverse = -G := by
  let P : Matrix n n ℂ := A.eigenprojector μ
  let M₀ : Matrix n n ℂ := A - μ • (1 : Matrix n n ℂ)
  have him : star μ = μ := Complex.conj_eq_iff_im.mpr (im_eq_zero_of_isSimpleEigenvalue hA hμ)
  have hM₀_herm : M₀.IsHermitian := by
    change (A - μ • (1 : Matrix n n ℂ))ᴴ = A - μ • (1 : Matrix n n ℂ)
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq, him]
  have hM₀_negG : M₀ * (-G) = 1 - P := by
    rw [show M₀ = -(μ • (1 : Matrix n n ℂ) - A) from (neg_sub _ _).symm, neg_mul_neg,
      ← degProjCompl_def]
    exact hG.sub_mul_eq_degProjCompl
  have hnegG_M₀ : (-G) * M₀ = 1 - P := by
    rw [show M₀ = -(μ • (1 : Matrix n n ℂ) - A) from (neg_sub _ _).symm, neg_mul_neg,
      ← degProjCompl_def]
    exact hG.mul_sub_eq_degProjCompl
  have hPM₀ : P * M₀ = 0 := by
    change P * (A - μ • (1 : Matrix n n ℂ)) = 0
    rw [mul_sub, Algebra.mul_smul_comm, mul_one, eigenprojector_mul hA hμ, sub_self]
  have h₁ : M₀ * (-G) * M₀ = M₀ := by rw [hM₀_negG, sub_mul, one_mul, hPM₀, sub_zero]
  have h₂ : (-G) * M₀ * (-G) = -G := by
    rw [hnegG_M₀, sub_mul, one_mul, mul_neg, hG.proj_mul, neg_zero, sub_zero]
  have h1P_herm : (1 - P).IsHermitian := isHermitian_one.sub (eigenprojector_isHermitian hA hμ)
  exact (eq_hermitianPseudoInverse_of_penrose hM₀_herm h₁ h₂
    (hM₀_negG ▸ h1P_herm) (hnegG_M₀ ▸ h1P_herm)).symm

/-- Right annihilation `(A - μ • 1)⁺ * P = 0` for a simple Hermitian eigenpair. -/
theorem hermitianPseudoInverse_sub_smul_one_mul_eigenprojector {A : Matrix n n ℂ} {μ : ℂ}
    (hA : A.IsHermitian) (hμ : A.IsGeomSimpleEigenvalue μ) :
    (A - μ • (1 : Matrix n n ℂ)).hermitianPseudoInverse * A.eigenprojector μ = 0 := by
  obtain ⟨G, ⟨_, hG⟩, _⟩ := exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue hA hμ
  rw [hermitianPseudoInverse_sub_smul_one_eq_neg_reducedResolvent hA hμ hG, neg_mul, hG.mul_proj,
    neg_zero]

/-- Left annihilation `P * (A - μ • 1)⁺ = 0` for a simple Hermitian eigenpair. -/
theorem eigenprojector_mul_hermitianPseudoInverse_sub_smul_one {A : Matrix n n ℂ} {μ : ℂ}
    (hA : A.IsHermitian) (hμ : A.IsGeomSimpleEigenvalue μ) :
    A.eigenprojector μ * (A - μ • (1 : Matrix n n ℂ)).hermitianPseudoInverse = 0 := by
  obtain ⟨G, ⟨_, hG⟩, _⟩ := exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue hA hμ
  rw [hermitianPseudoInverse_sub_smul_one_eq_neg_reducedResolvent hA hμ hG, mul_neg, hG.proj_mul,
    neg_zero]

/-- Right range-projector identity `(A - μ • 1) * (A - μ • 1)⁺ = 1 - P`. -/
theorem sub_smul_one_mul_hermitianPseudoInverse {A : Matrix n n ℂ} {μ : ℂ}
    (hA : A.IsHermitian) (hμ : A.IsGeomSimpleEigenvalue μ) :
    (A - μ • (1 : Matrix n n ℂ)) *
      (A - μ • (1 : Matrix n n ℂ)).hermitianPseudoInverse = 1 - A.eigenprojector μ := by
  obtain ⟨G, ⟨_, hG⟩, _⟩ := exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue hA hμ
  rw [hermitianPseudoInverse_sub_smul_one_eq_neg_reducedResolvent hA hμ hG,
    show A - μ • (1 : Matrix n n ℂ) = -(μ • (1 : Matrix n n ℂ) - A) from (neg_sub _ _).symm,
    neg_mul_neg, ← degProjCompl_def]
  exact hG.sub_mul_eq_degProjCompl

/-- Left range-projector identity `(A - μ • 1)⁺ * (A - μ • 1) = 1 - P`. -/
theorem hermitianPseudoInverse_mul_sub_smul_one {A : Matrix n n ℂ} {μ : ℂ}
    (hA : A.IsHermitian) (hμ : A.IsGeomSimpleEigenvalue μ) :
    (A - μ • (1 : Matrix n n ℂ)).hermitianPseudoInverse *
      (A - μ • (1 : Matrix n n ℂ)) = 1 - A.eigenprojector μ := by
  obtain ⟨G, ⟨_, hG⟩, _⟩ := exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue hA hμ
  rw [hermitianPseudoInverse_sub_smul_one_eq_neg_reducedResolvent hA hμ hG,
    show A - μ • (1 : Matrix n n ℂ) = -(μ • (1 : Matrix n n ℂ) - A) from (neg_sub _ _).symm,
    neg_mul_neg, ← degProjCompl_def]
  exact hG.mul_sub_eq_degProjCompl

private lemma analyticOnNhd_matrix_det {I : Set ℝ} {F : ℝ → Matrix n n ℂ}
    (hF : AnalyticOnNhd ℝ F I) : AnalyticOnNhd ℝ (fun s ↦ (F s).det) I := by
  rw [show (fun s ↦ (F s).det) =
      fun s ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, F s (σ i) i by
    ext s; simp [det_apply, Units.smul_def, zsmul_eq_mul]]
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ analyticOnNhd_matrix_iff.mp hF (σ i) i)

/-- Real-analyticity of `(M s - (lam s) • 1).hermitianPseudoInverse` along a continuous simple
eigenvalue branch of a real-analytic Hermitian matrix family on an open set `I ⊆ ℝ`. -/
theorem analyticOnNhd_hermitianPseudoInverse_sub_smul_one {I : Set ℝ} (hI : IsOpen I)
    {M : ℝ → Matrix n n ℂ} (hM_ana : AnalyticOnNhd ℝ M I)
    (hM_herm : ∀ s ∈ I, (M s).IsHermitian) {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ)) :
    AnalyticOnNhd ℝ (fun s ↦ (M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse)
      I := by
  obtain ⟨hlam_ana, hP_ana, _, _⟩ :=
    eigenprojector_analytic_and_deriv hI hM_ana hM_herm hlam_cont hlam_simple
  let P : ℝ → Matrix n n ℂ := fun s ↦ (M s).eigenprojector (lam s : ℂ)
  let F : ℝ → Matrix n n ℂ := fun s ↦ M s - (lam s : ℂ) • (1 : Matrix n n ℂ) - P s
  have hsmul_ana : AnalyticOnNhd ℝ (fun s ↦ (lam s : ℂ) • (1 : Matrix n n ℂ)) I :=
    analyticOnNhd_matrix_iff.mpr fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [show (fun y ↦ ((lam y : ℂ) • (1 : Matrix n n ℂ)) i i) = ⇑Complex.ofRealCLM ∘ lam by
          ext y; simp]
        exact Complex.ofRealCLM.comp_analyticOnNhd hlam_ana
      · simpa [hij] using analyticOnNhd_const
  have hF_ana : AnalyticOnNhd ℝ F I := (hM_ana.sub hsmul_ana).sub hP_ana
  have h_inv : ∀ s ∈ I,
      F s * ((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse - P s) = 1 := by
    intro s hs
    have hHs := hM_herm s hs; have hSs := hlam_simple s hs
    have hM₀P : (M s - (lam s : ℂ) • (1 : Matrix n n ℂ)) * P s = 0 := by
      rw [sub_mul, Algebra.smul_mul_assoc, one_mul, mul_eigenprojector hHs hSs, sub_self]
    rw [show F s = (M s - (lam s : ℂ) • (1 : Matrix n n ℂ)) - P s from rfl,
      sub_mul, mul_sub, mul_sub, sub_smul_one_mul_hermitianPseudoInverse hHs hSs, hM₀P,
      eigenprojector_mul_hermitianPseudoInverse_sub_smul_one hHs hSs,
      eigenprojector_mul_self hHs hSs]
    abel
  have hdet_ne : ∀ s ∈ I, (F s).det ≠ 0 := fun s hs h0 ↦ by
    have h1 := congrArg Matrix.det (h_inv s hs)
    rw [det_mul, h0, zero_mul, det_one] at h1; exact zero_ne_one h1
  have hFinv_ana : AnalyticOnNhd ℝ (fun s ↦ (F s)⁻¹) I :=
    analyticOnNhd_matrix_iff.mpr fun i j ↦ by
      rw [show (fun s ↦ (F s)⁻¹ i j) =
          fun s ↦ ((F s).det)⁻¹ * ((F s).updateRow j (Pi.single i 1)).det by
        ext s; simp [Matrix.inv_def, Ring.inverse_eq_inv', adjugate_apply]]
      refine ((analyticOnNhd_matrix_det hF_ana).inv hdet_ne).mul
        (analyticOnNhd_matrix_det (analyticOnNhd_matrix_iff.mpr fun r c ↦ ?_))
      by_cases hrj : r = j
      · subst hrj; simpa using analyticOnNhd_const
      · simpa [hrj] using analyticOnNhd_matrix_iff.mp hF_ana r c
  refine (hFinv_ana.add hP_ana).congr hI fun s hs ↦ ?_
  change (F s)⁻¹ + P s = _; rw [Matrix.inv_eq_right_inv (h_inv s hs), sub_add_cancel]

end PseudoInverseBridge

/-! ### 2. Kato Commutator, Linear Vector ODEs, and Parallel Transport -/

section KatoParallelTransport

/-- Kato's adiabatic commutator generator `P' * P - P * P'`. -/
def katoCommutator {n R : Type*} [Fintype n] [Ring R] (P P' : Matrix n n R) : Matrix n n R :=
  P' * P - P * P'

/-- Definitional expansion of `Matrix.katoCommutator`. -/
theorem katoCommutator_def {n R : Type*} [Fintype n] [Ring R] (P P' : Matrix n n R) :
    katoCommutator P P' = P' * P - P * P' := by rw [katoCommutator]

@[simp, grind =]
theorem katoCommutator_apply {n R : Type*} [Fintype n] [Ring R] (P P' : Matrix n n R) (i j : n) :
    katoCommutator P P' i j = (P' * P) i j - (P * P') i j := by
  rw [katoCommutator, Matrix.sub_apply]

/-- When `P` and `P'` are Hermitian, `katoCommutator P P'` is skew-Hermitian. -/
theorem conjTranspose_katoCommutator_of_isHermitian {n : Type*} [Fintype n] {P P' : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP' : P'.IsHermitian) :
    (katoCommutator P P')ᴴ = -katoCommutator P P' := by
  rw [katoCommutator_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hP.eq, hP'.eq,
    neg_sub]

/-- The derivative at `s` of a matrix family that is Hermitian near `s` is Hermitian. -/
theorem isHermitian_of_hasDerivAt {n : Type*} [Finite n] {P : ℝ → Matrix n n ℂ}
    {P' : Matrix n n ℂ} {s : ℝ} (hP_deriv : HasDerivAt P P' s)
    (hP_herm : ∀ᶠ t in 𝓝 s, (P t).IsHermitian) : P'.IsHermitian := by
  ext i j
  exact ((hasDerivAt_matrix_iff.mp hP_deriv j i).star.congr_of_eventuallyEq
    (hP_herm.mono fun _ ht ↦ (congrFun (congrFun ht.eq i) j).symm)).unique
    (hasDerivAt_matrix_iff.mp hP_deriv i j)

/-- Skew-Hermiticity of `katoCommutator (P s) P'` for any differentiable Hermitian family `P`. -/
theorem conjTranspose_katoCommutator_of_hasDerivAt {n : Type*} [Fintype n] {P : ℝ → Matrix n n ℂ}
    {P' : Matrix n n ℂ} {s : ℝ} (hP_deriv : HasDerivAt P P' s)
    (hP_herm : ∀ᶠ t in 𝓝 s, (P t).IsHermitian) :
    (katoCommutator (P s) P')ᴴ = -katoCommutator (P s) P' :=
  conjTranspose_katoCommutator_of_isHermitian hP_herm.self_of_nhds
    (isHermitian_of_hasDerivAt hP_deriv hP_herm)

/-- Right projector identity `katoCommutator P P' * P = P' * P` for differentiable idempotents. -/
theorem katoCommutator_mul_of_idem {n : Type*} [Fintype n] {P P' : Matrix n n ℂ}
    (hP_idem : P * P = P) (hP_eq : P' * P + P * P' = P') : katoCommutator P P' * P = P' * P := by
  rw [katoCommutator_def, sub_mul, Matrix.mul_assoc P' P P, hP_idem,
    idem_mul_deriv_mul_idem_eq_zero hP_idem hP_eq, sub_zero]

/-- Left projector identity `P * katoCommutator P P' = -(P * P')` for differentiable idempotents. -/
theorem mul_katoCommutator_of_idem {n : Type*} [Fintype n] {P P' : Matrix n n ℂ}
    (hP_idem : P * P = P) (hP_eq : P' * P + P * P' = P') :
    P * katoCommutator P P' = -(P * P') := by
  rw [katoCommutator_def, mul_sub, ← Matrix.mul_assoc P P' P,
    idem_mul_deriv_mul_idem_eq_zero hP_idem hP_eq, ← Matrix.mul_assoc P P P', hP_idem, zero_sub]

/-- On the range of `P` (`P *ᵥ v = v`), `katoCommutator P P'` acts identically to `P'`. -/
theorem katoCommutator_mulVec_of_mulVec_eq {n : Type*} [Fintype n] {P P' : Matrix n n ℂ}
    (hP_idem : P * P = P) (hP_eq : P' * P + P * P' = P') {v : n → ℂ} (hv : P *ᵥ v = v) :
    katoCommutator P P' *ᵥ v = P' *ᵥ v := by
  rw [← hv, mulVec_mulVec, katoCommutator_mul_of_idem hP_idem hP_eq, ← mulVec_mulVec, hv]

private lemma exists_lipschitz_bound_Icc {n : Type*} [Fintype n] {Q : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hab : a ≤ b) (hQ : ContinuousOn Q (Icc a b)) :
    ∃ K : ℝ≥0, (∀ s ∈ Icc a b, ∀ x : n → ℂ, ‖Q s *ᵥ x‖ ≤ (K : ℝ) * ‖x‖) ∧
      ∀ s ∈ Icc a b, LipschitzWith K (fun x : n → ℂ ↦ Q s *ᵥ x) := by
  have hQ_pi : ContinuousOn (fun s ↦ (Q s : n → n → ℂ)) (Icc a b) := hQ
  obtain ⟨s₀, _, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuous_norm.comp_continuousOn hQ_pi)
  let K : ℝ≥0 := ⟨(Fintype.card n : ℝ) * ‖Q s₀‖, by positivity⟩
  have hnorm : ∀ s ∈ Icc a b, ∀ x : n → ℂ, ‖Q s *ᵥ x‖ ≤ (K : ℝ) * ‖x‖ := fun s hs x ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    calc ‖(Q s *ᵥ x) i‖ ≤ ∑ j : n, ‖Q s i j‖ * ‖x j‖ := by
          simpa only [mulVec, dotProduct, norm_mul] using
            norm_sum_le Finset.univ fun j ↦ Q s i j * x j
      _ ≤ ∑ _j : n, ‖Q s₀‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (((Matrix.norm_le_iff (norm_nonneg (Q s))).mp le_rfl i j).trans (hs₀_max hs))
            (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
      _ = (K : ℝ) * ‖x‖ := by
          change _ = ((Fintype.card n : ℝ) * ‖Q s₀‖) * ‖x‖
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact ⟨K, hnorm, fun s hs ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← mulVec_sub]; exact hnorm s hs (x - y)⟩

/-- Global uniqueness for linear matrix-vector ODEs `v'(s) = Q(s) *ᵥ v(s)` on a convex set `I`. -/
theorem eqOn_of_hasDerivAt_mulVec {n : Type*} [Fintype n] {I : Set ℝ} (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {Q : ℝ → Matrix n n ℂ} (hQ : ContinuousOn Q I) {v₁ v₂ : ℝ → (n → ℂ)}
    (hv₁ : ∀ s ∈ I, HasDerivAt v₁ (Q s *ᵥ v₁ s) s) (hv₂ : ∀ s ∈ I, HasDerivAt v₂ (Q s *ᵥ v₂ s) s)
    (hinit : v₁ t₀ = v₂ t₀) : EqOn v₁ v₂ I := fun t ht ↦ by
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ t ⊆ I := hI_conv.ordConnected.out ht₀ ht
    obtain ⟨K, _, hlip⟩ := exists_lipschitz_bound_Icc hle (hQ.mono hsub)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s x ↦ Q s *ᵥ x) (s := fun _ ↦ univ)
      (K := K) (fun s hs ↦ (hlip s (Ico_subset_Icc_self hs)).lipschitzOnWith)
      (fun s hs ↦ (hv₁ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hv₁ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (fun s hs ↦ (hv₂ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hv₂ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      hinit ⟨hle, le_rfl⟩
  · have hsub : Icc t t₀ ⊆ I := hI_conv.ordConnected.out ht ht₀
    obtain ⟨K, _, hlip⟩ := exists_lipschitz_bound_Icc hle (hQ.mono hsub)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun s x ↦ Q s *ᵥ x) (s := fun _ ↦ univ)
      (K := K) (fun s hs ↦ (hlip s (Ioc_subset_Icc_self hs)).lipschitzOnWith)
      (fun s hs ↦ (hv₁ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hv₁ s (hsub (Ioc_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (fun s hs ↦ (hv₂ s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hv₂ s (hsub (Ioc_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ ↦ trivial)
      hinit ⟨le_rfl, hle⟩

private lemma exists_linear_ode_picard_step {n : Type*} [Fintype n] {Q : ℝ → Matrix n n ℂ}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hQ : ContinuousOn Q (Icc a b)) {K : ℝ≥0}
    (hnorm : ∀ s ∈ Icc a b, ∀ x : n → ℂ, ‖Q s *ᵥ x‖ ≤ (K : ℝ) * ‖x‖)
    (hlip : ∀ s ∈ Icc a b, LipschitzWith K (fun x : n → ℂ ↦ Q s *ᵥ x))
    (hstep : 2 * (K : ℝ) * (b - a) ≤ 1) (x₀ : n → ℂ) :
    ∃ u : ℝ → (n → ℂ), u t₀ = x₀ ∧ ∀ s ∈ Icc a b, HasDerivWithinAt u (Q s *ᵥ u s) (Icc a b) s := by
  classical
  let R : ℝ≥0 := ‖x₀‖₊; let L : ℝ≥0 := 2 * K * R
  have hQ_pi : ContinuousOn (fun s ↦ (Q s : n → n → ℂ)) (Icc a b) := hQ
  have hpl : IsPicardLindelof (fun s x ↦ Q s *ᵥ x) ⟨t₀, ht₀⟩ x₀ R 0 L K :=
    { lipschitzOnWith := fun s hs ↦ (hlip s hs).lipschitzOnWith
      continuousOn := fun x _ ↦ continuousOn_pi.mpr fun i ↦ by
        change ContinuousOn (fun s ↦ ∑ j ∈ Finset.univ, Q s i j * x j) (Icc a b)
        refine Finset.univ.induction_on (continuousOn_const (c := (0 : ℂ))) fun j s hj ih ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact ((continuousOn_pi.mp (continuousOn_pi.mp hQ_pi i) j).mul
          (continuousOn_const (c := x j))).add ih
      norm_le := fun s hs x hx ↦ by
        have hdist : ‖x - x₀‖ ≤ ‖x₀‖ := by simpa [mem_closedBall, dist_eq_norm, R] using hx
        have htri := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri
        calc ‖Q s *ᵥ x‖ ≤ (K : ℝ) * ‖x‖ := hnorm s hs x
          _ ≤ (K : ℝ) * (2 * ‖x₀‖) := mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg
          _ = (L : ℝ) := by simp [L, R]; ring
      mul_max_le := by
        simp only [NNReal.coe_zero, sub_zero]
        have hmax : max (b - t₀) (t₀ - a) ≤ b - a :=
          max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
        calc (L : ℝ) * max (b - t₀) (t₀ - a) ≤ (L : ℝ) * (b - a) :=
              mul_le_mul_of_nonneg_left hmax L.coe_nonneg
          _ = (2 * (K : ℝ) * (b - a)) * ‖x₀‖ := by simp [L, R]; ring
          _ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg x₀)
          _ = (R : ℝ) := by simp [R] }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma glue_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {u₁ u₂ : ℝ → E} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hm_eq : u₁ m = u₂ m)
    (hu₁ : ∀ s ∈ Icc a m, HasDerivWithinAt u₁ (F s (u₁ s)) (Icc a m) s)
    (hu₂ : ∀ s ∈ Icc m b, HasDerivWithinAt u₂ (F s (u₂ s)) (Icc m b) s) :
    let u : ℝ → E := fun s ↦ if s ≤ m then u₁ s else u₂ s
    EqOn u u₁ (Icc a m) ∧ EqOn u u₂ (Icc m b) ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt u (F s (u s)) (Icc a b) s := by
  intro u
  have heq₁ : EqOn u u₁ (Icc a m) := fun s hs ↦ ite_eq_left hs.2
  have heq₂ : EqOn u u₂ (Icc m b) := fun s hs ↦ by
    dsimp [u]; by_cases hsm : s ≤ m
    · rw [ite_eq_left hsm, le_antisymm hsm hs.1, hm_eq]
    · exact ite_eq_right hsm
  refine ⟨heq₁, heq₂, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s m with hlt | rfl | hgt
  · have hs₁ : s ∈ Icc a m := ⟨hs.1, hlt.le⟩
    exact (heq₁ hs₁ ▸ (hu₁ s hs₁).congr heq₁ (heq₁ hs₁)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun t ht ↦ ⟨ht.1.1, ht.2.le⟩)
  · have hs₁ : s ∈ Icc a s := ⟨ham, le_rfl⟩; have hs₂ : s ∈ Icc s b := ⟨le_rfl, hmb⟩
    rw [← Icc_union_Icc_eq_Icc ham hmb]
    exact (heq₁ hs₁ ▸ (hu₁ s hs₁).congr heq₁ (heq₁ hs₁)).union
      (heq₂ hs₂ ▸ (hu₂ s hs₂).congr heq₂ (heq₂ hs₂))
  · have hs₂ : s ∈ Icc m b := ⟨hgt.le, hs.2⟩
    exact (heq₂ hs₂ ▸ (hu₂ s hs₂).congr heq₂ (heq₂ hs₂)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
        fun t ht ↦ ⟨ht.2.le, ht.1.2⟩)

private lemma exists_linear_ode_Icc {n : Type*} [Fintype n] {Q : ℝ → Matrix n n ℂ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hQ : ContinuousOn Q (Icc a b)) (v₀ : n → ℂ) :
    ∃ u : ℝ → (n → ℂ), u t₀ = v₀ ∧ ∀ s ∈ Icc a b, HasDerivWithinAt u (Q s *ᵥ u s) (Icc a b) s := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  obtain ⟨K, hnorm, hlip⟩ := exists_lipschitz_bound_Icc hab hQ
  let N : ℕ := Nat.ceil (2 * (K : ℝ) * (b - a)); let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := (b - a) / (M : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hM_pos.le
  have hstep : 2 * (K : ℝ) * δ ≤ 1 := by
    dsimp [δ]; rw [← mul_div_assoc, div_le_one hM_pos]
    linarith [Nat.le_ceil (2 * (K : ℝ) * (b - a)), show (M : ℝ) = (N : ℝ) + 1 by simp [M]]
  have hind : ∀ k : ℕ, k + 1 ≤ M → ∀ τ ∈ Icc a (a + ((k + 1 : ℕ) : ℝ) * δ), ∀ x₀ : n → ℂ,
      ∃ u : ℝ → (n → ℂ), u τ = x₀ ∧ ∀ s ∈ Icc a (a + ((k + 1 : ℕ) : ℝ) * δ),
        HasDerivWithinAt u (Q s *ᵥ u s) (Icc a (a + ((k + 1 : ℕ) : ℝ) * δ)) s := by
    intro k hk; induction k with
    | zero =>
      intro τ hτ x₀
      have hsub : Icc a (a + ((0 + 1 : ℕ) : ℝ) * δ) ⊆ Icc a b := Icc_subset_Icc_right (by
        have h1 : δ ≤ b - a := div_le_self (sub_nonneg.mpr hab) (by simp [M]); push_cast; linarith)
      exact exists_linear_ode_picard_step hτ (hQ.mono hsub) (fun s hs ↦ hnorm s (hsub hs))
        (fun s hs ↦ hlip s (hsub hs)) (by push_cast; simpa using hstep) x₀
    | succ j ih =>
      intro τ hτ x₀
      let m : ℝ := a + ((j + 1 : ℕ) : ℝ) * δ; let b' : ℝ := a + ((j + 1 + 1 : ℕ) : ℝ) * δ
      have ham : a ≤ m := le_add_of_nonneg_right (by positivity)
      have hmb' : m ≤ b' := by dsimp [m, b']; push_cast; linarith
      have hb'_sub : Icc m b' ⊆ Icc a b := fun s hs ↦ ⟨ham.trans hs.1, hs.2.trans (by
        have hj2 : ((j + 1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
        calc b' ≤ a + (M : ℝ) * δ := by dsimp [b']; gcongr
          _ = b := by dsimp [δ]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring)⟩
      have hstep_m : 2 * (K : ℝ) * (b' - m) ≤ 1 := by
        rwa [show b' - m = δ by dsimp [b', m]; push_cast; ring]
      rcases le_total τ m with hτm | hmτ
      · obtain ⟨u₁, hu₁_τ, hu₁_ode⟩ := ih (Nat.le_of_succ_le hk) τ ⟨hτ.1, hτm⟩ x₀
        obtain ⟨u₂, hu₂_m, hu₂_ode⟩ := exists_linear_ode_picard_step ⟨le_rfl, hmb'⟩
          (hQ.mono hb'_sub) (fun s hs ↦ hnorm s (hb'_sub hs)) (fun s hs ↦ hlip s (hb'_sub hs))
          hstep_m (u₁ m)
        obtain ⟨heq₁, _, hglue⟩ := glue_hasDerivWithinAt_Icc (F := fun s x ↦ Q s *ᵥ x) ham hmb'
          hu₂_m.symm hu₁_ode hu₂_ode
        exact ⟨_, (heq₁ ⟨hτ.1, hτm⟩).trans hu₁_τ, hglue⟩
      · obtain ⟨u₂, hu₂_τ, hu₂_ode⟩ := exists_linear_ode_picard_step ⟨hmτ, hτ.2⟩
          (hQ.mono hb'_sub) (fun s hs ↦ hnorm s (hb'_sub hs)) (fun s hs ↦ hlip s (hb'_sub hs))
          hstep_m x₀
        obtain ⟨u₁, hu₁_m, hu₁_ode⟩ := ih (Nat.le_of_succ_le hk) m ⟨ham, le_rfl⟩ (u₂ m)
        obtain ⟨_, heq₂, hglue⟩ := glue_hasDerivWithinAt_Icc (F := fun s x ↦ Q s *ᵥ x) ham hmb'
          hu₁_m hu₁_ode hu₂_ode
        exact ⟨_, (heq₂ ⟨hmτ, hτ.2⟩).trans hu₂_τ, hglue⟩
  have hN_eq : a + ((N + 1 : ℕ) : ℝ) * δ = b := by
    change a + (M : ℝ) * δ = b; dsimp [δ]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  obtain ⟨u, hut₀, hu_ode⟩ := hind N le_rfl t₀ (hN_eq.symm ▸ ht₀) v₀
  exact ⟨u, hut₀, hN_eq ▸ hu_ode⟩

private lemma exists_analytic_linear_ode_on_Ioo {n : Type*} [Fintype n] {I : Set ℝ}
    {Q : ℝ → Matrix n n ℂ} (hQ : AnalyticOnNhd ℝ Q I) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hsub : Icc a b ⊆ I) (v₀ : n → ℂ) :
    ∃ u : ℝ → (n → ℂ), u t₀ = v₀ ∧ AnalyticOnNhd ℝ u (Ioo a b) ∧
      ∀ s ∈ Ioo a b, HasDerivAt u (Q s *ᵥ u s) s := by
  obtain ⟨u, hut₀, hu_ode⟩ := exists_linear_ode_Icc (Ioo_subset_Icc_self ht₀)
    ((continuousOn_matrix_of_analyticOnNhd hQ).mono hsub) v₀
  let P_aut : ℝ × (n → ℂ) → ℝ × (n → ℂ) := fun z ↦ (1, Q z.1 *ᵥ z.2)
  let Z : ℝ → ℝ × (n → ℂ) := fun s ↦ (s, u s)
  have hP_ana : ∀ s ∈ Icc a b, AnalyticAt ℝ P_aut (Z s) := fun s hs ↦
    analyticAt_const.prod <| AnalyticAt.pi fun i ↦ Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      ((analyticOnNhd_matrix_iff.mp hQ i j (Z s).1 (hsub hs)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (n → ℂ)).analyticAt (Z s))).mul
      (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (n → ℂ))).analyticAt (Z s))
  have hZ_ana : AnalyticOnNhd ℝ Z (Ioo a b) :=
    ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc (P := P_aut)
      (fun s hs ↦ (hasDerivAt_id' s).hasDerivWithinAt.prodMk (hu_ode s hs)) hP_ana
  exact ⟨u, hut₀, (ContinuousLinearMap.snd ℝ ℝ (n → ℂ)).comp_analyticOnNhd hZ_ana,
    fun s hs ↦ (hu_ode s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

/-- Global existence, uniqueness, and real-analyticity of linear vector ODEs `v' = Q *ᵥ v` on any
open convex set `I ⊆ ℝ`. -/
theorem exists_analyticOnNhd_hasDerivAt_mulVec {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Q : ℝ → Matrix n n ℂ} (hQ : AnalyticOnNhd ℝ Q I) (v₀ : n → ℂ) :
    ∃ v : ℝ → (n → ℂ), v t₀ = v₀ ∧ AnalyticOnNhd ℝ v I ∧
      (∀ s ∈ I, HasDerivAt v (Q s *ᵥ v s) s) ∧
      ∀ w : ℝ → (n → ℂ), w t₀ = v₀ → (∀ s ∈ I, HasDerivAt w (Q s *ᵥ w s) s) → EqOn w v I := by
  classical
  have hQ_cont : ContinuousOn Q I := continuousOn_matrix_of_analyticOnNhd hQ
  have hex_box : ∀ s ∈ I, ∃ a b : ℝ, s ∈ Ioo a b ∧ t₀ ∈ Ioo a b ∧ Icc a b ⊆ I := fun s hs ↦ by
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hI_open _ (min_rec' (· ∈ I) ht₀ hs)
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hI_open _ (max_rec' (· ∈ I) ht₀ hs)
    rw [Real.ball_eq_Ioo] at hb₁ hb₂
    exact ⟨min t₀ s - r₁ / 2, max t₀ s + r₂ / 2,
      ⟨by linarith [min_le_right t₀ s], by linarith [le_max_right t₀ s]⟩,
      ⟨by linarith [min_le_left t₀ s], by linarith [le_max_left t₀ s]⟩,
      hI_conv.ordConnected.out (hb₁ ⟨by linarith, by linarith⟩) (hb₂ ⟨by linarith, by linarith⟩)⟩
  choose a_of b_of hab_spec using hex_box
  choose u_of hu_spec using fun s (hs : s ∈ I) ↦
    exists_analytic_linear_ode_on_Ioo hQ (hab_spec s hs).2.1 (hab_spec s hs).2.2 v₀
  let v : ℝ → (n → ℂ) := fun s ↦ if hs : s ∈ I then u_of s hs s else 0
  have hv_eq_box : ∀ {a b : ℝ} {u : ℝ → (n → ℂ)}, t₀ ∈ Ioo a b → Ioo a b ⊆ I →
      u t₀ = v₀ → (∀ τ ∈ Ioo a b, HasDerivAt u (Q τ *ᵥ u τ) τ) → EqOn v u (Ioo a b) := by
    intro a b u ht₀_ab hab_I hut₀ hu_ode s hs_ab
    have hsI : s ∈ I := hab_I hs_ab
    dsimp [v]; rw [dite_eq_left hsI]
    let A := max a (a_of s hsI); let B := min b (b_of s hsI)
    have hsub₁ : Ioo A B ⊆ Ioo a b :=
      fun τ hτ ↦ ⟨lt_of_le_of_lt (le_max_left _ _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hsub₂ : Ioo A B ⊆ Ioo (a_of s hsI) (b_of s hsI) :=
      fun τ hτ ↦ ⟨lt_of_le_of_lt (le_max_right _ _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
    exact eqOn_of_hasDerivAt_mulVec (convex_Ioo A B)
      ⟨max_lt ht₀_ab.1 (hab_spec s hsI).2.1.1, lt_min ht₀_ab.2 (hab_spec s hsI).2.1.2⟩
      (hQ_cont.mono (hsub₁.trans hab_I))
      (fun τ hτ ↦ (hu_spec s hsI).2.2 τ (hsub₂ hτ)) (fun τ hτ ↦ hu_ode τ (hsub₁ hτ))
      ((hu_spec s hsI).1.trans hut₀.symm)
      ⟨max_lt hs_ab.1 (hab_spec s hsI).1.1, lt_min hs_ab.2 (hab_spec s hsI).1.2⟩
  have hvt₀ : v t₀ = v₀ :=
    (hv_eq_box (hab_spec t₀ ht₀).2.1 (Ioo_subset_Icc_self.trans (hab_spec t₀ ht₀).2.2)
      (hu_spec t₀ ht₀).1 (hu_spec t₀ ht₀).2.2 (hab_spec t₀ ht₀).1).trans (hu_spec t₀ ht₀).1
  have hv_local : ∀ s ∈ I, AnalyticAt ℝ v s ∧ HasDerivAt v (Q s *ᵥ v s) s := fun s hs ↦ by
    have hs_ab := (hab_spec s hs).1
    have heq : EqOn v (u_of s hs) (Ioo (a_of s hs) (b_of s hs)) :=
      hv_eq_box (hab_spec s hs).2.1 (Ioo_subset_Icc_self.trans (hab_spec s hs).2.2)
        (hu_spec s hs).1 (hu_spec s hs).2.2
    have hev : v =ᶠ[𝓝 s] u_of s hs := Filter.mem_of_superset (Ioo_mem_nhds hs_ab.1 hs_ab.2) heq
    exact ⟨((hu_spec s hs).2.1 s hs_ab).congr hev.symm,
      heq hs_ab ▸ ((hu_spec s hs).2.2 s hs_ab).congr_of_eventuallyEq hev⟩
  exact ⟨v, hvt₀, fun s hs ↦ (hv_local s hs).1, fun s hs ↦ (hv_local s hs).2,
    fun w hwt₀ hw_ode ↦ eqOn_of_hasDerivAt_mulVec hI_conv ht₀ hQ_cont hw_ode
      (fun s hs ↦ (hv_local s hs).2) (hwt₀.trans hvt₀.symm)⟩

private lemma star_dotProduct_const_of_horizontal {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {v v' : ℝ → (n → ℂ)}
    (hv : ∀ s ∈ I, HasDerivAt v (v' s) s) (horth : ∀ s ∈ I, star (v s) ⬝ᵥ v' s = 0) :
    ∀ s ∈ I, star (v s) ⬝ᵥ v s = star (v t₀) ⬝ᵥ v t₀ := by
  let φ : ℝ → ℂ := fun s ↦ star (v s) ⬝ᵥ v s
  have hφ_deriv : ∀ s ∈ I, HasDerivAt φ 0 s := fun s hs ↦ by
    have hd := hasDerivAt_star_dotProduct (hv s hs) (hv s hs)
    rwa [show star (v' s) ⬝ᵥ v s = star (star (v s) ⬝ᵥ v' s) by simp [dotProduct, mul_comm],
      horth s hs, star_zero, zero_add] at hd
  intro s hs
  refine hI_conv.is_const_of_fderivWithin_eq_zero
    (fun τ hτ ↦ (hφ_deriv τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ ↦ ?_) hs ht₀
  rw [fderivWithin_eq_fderiv (hI_open.uniqueDiffWithinAt hτ) (hφ_deriv τ hτ).differentiableAt]
  simp [(hφ_deriv τ hτ).hasFDerivAt.fderiv]

/-- **Kato Parallel Transport Theorem** along a continuous simple eigenvalue branch on an open
convex set `I ⊆ ℝ`: existence, uniqueness, real-analyticity, eigenspace invariance, horizontal
gauge `v' = P' v` with `⟨v, P' v⟩ = 0`, norm conservation, and rank-one projector factorization. -/
theorem exists_unique_kato_parallel_transport {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {M : ℝ → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ s ∈ I, (M s).IsHermitian) {lam : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ))
    {v₀ : n → ℂ} (hv₀ : M t₀ *ᵥ v₀ = (lam t₀ : ℂ) • v₀) :
    let P : ℝ → Matrix n n ℂ := fun s ↦ (M s).eigenprojector (lam s : ℂ)
    ∃ v : ℝ → (n → ℂ),
      v t₀ = v₀ ∧ AnalyticOnNhd ℝ v I ∧ AnalyticOnNhd ℝ (fun s ↦ star (v s)) I ∧
      (∀ s ∈ I, HasDerivAt v (katoCommutator (P s) (deriv P s) *ᵥ v s) s) ∧
      (∀ s ∈ I, P s *ᵥ v s = v s ∧ M s *ᵥ v s = (lam s : ℂ) • v s) ∧
      (∀ s ∈ I, HasDerivAt v (deriv P s *ᵥ v s) s ∧ star (v s) ⬝ᵥ (deriv P s *ᵥ v s) = 0) ∧
      (∀ s ∈ I, star (v s) ⬝ᵥ v s = star v₀ ⬝ᵥ v₀) ∧
      (star v₀ ⬝ᵥ v₀ = 1 → ∀ s ∈ I, P s = Matrix.vecMulVec (v s) (star (v s))) ∧
      ∀ w : ℝ → (n → ℂ), w t₀ = v₀ →
        (∀ s ∈ I, HasDerivAt w (katoCommutator (P s) (deriv P s) *ᵥ w s) s) → EqOn w v I := by
  intro P
  obtain ⟨_, hP_ana, hP'_ana, hP_props⟩ :=
    eigenprojector_analytic_and_deriv hI_open hM_ana hM_herm hlam_cont hlam_simple
  have hK_ana : AnalyticOnNhd ℝ (fun s ↦ katoCommutator (P s) (deriv P s)) I :=
    (analyticOnNhd_matrix_mul hP'_ana hP_ana).sub (analyticOnNhd_matrix_mul hP_ana hP'_ana)
  obtain ⟨v, hvt₀, hv_ana, hv_ode, hv_uniq⟩ :=
    exists_analyticOnNhd_hasDerivAt_mulVec hI_open hI_conv ht₀ hK_ana v₀
  let w_err : ℝ → (n → ℂ) := fun s ↦ P s *ᵥ v s - v s
  have hw_t₀ : w_err t₀ = 0 := by
    dsimp [w_err]; rw [hvt₀, (mulVec_eq_smul_iff_eigenprojector_mulVec_eq (hM_herm t₀ ht₀)
      (hlam_simple t₀ ht₀) v₀).mp hv₀, sub_self]
  have hw_ode : ∀ s ∈ I, HasDerivAt w_err ((-deriv P s) *ᵥ w_err s) s := fun s hs ↦ by
    obtain ⟨hP_d, hidem, heq, _⟩ := hP_props s hs
    have hd_sub := (hasDerivAt_mulVec hP_d (hv_ode s hs)).sub (hv_ode s hs)
    have halg : deriv P s *ᵥ v s + P s *ᵥ (katoCommutator (P s) (deriv P s) *ᵥ v s) -
        katoCommutator (P s) (deriv P s) *ᵥ v s = (-deriv P s) *ᵥ w_err s := by
      rw [mulVec_mulVec, mul_katoCommutator_of_idem hidem heq, katoCommutator_def,
        neg_mulVec, neg_mulVec, sub_mulVec, mulVec_sub]
      simp only [mulVec_mulVec]; abel
    rwa [halg] at hd_sub
  have hw_zero : EqOn w_err 0 I :=
    eqOn_of_hasDerivAt_mulVec hI_conv ht₀ (continuousOn_matrix_of_analyticOnNhd hP'_ana.neg)
      hw_ode (fun _ _ ↦ by simp) hw_t₀
  have hv_eig : ∀ s ∈ I, P s *ᵥ v s = v s ∧ M s *ᵥ v s = (lam s : ℂ) • v s := fun s hs ↦ by
    have hPv : P s *ᵥ v s = v s := sub_eq_zero.mp (hw_zero hs)
    exact ⟨hPv, (mulVec_eq_smul_iff_eigenprojector_mulVec_eq (hM_herm s hs)
      (hlam_simple s hs) (v s)).mpr hPv⟩
  have hv_P' : ∀ s ∈ I, HasDerivAt v (deriv P s *ᵥ v s) s ∧
      star (v s) ⬝ᵥ (deriv P s *ᵥ v s) = 0 := fun s hs ↦ by
    obtain ⟨_, hidem, heq, htriple⟩ := hP_props s hs
    exact ⟨katoCommutator_mulVec_of_mulVec_eq hidem heq (hv_eig s hs).1 ▸ hv_ode s hs,
      dotProduct_star_mulVec_deriv_eq_zero
        (eigenprojector_isHermitian (hM_herm s hs) (hlam_simple s hs)) htriple (hv_eig s hs).1⟩
  have hv_norm : ∀ s ∈ I, star (v s) ⬝ᵥ v s = star v₀ ⬝ᵥ v₀ := by
    simpa [hvt₀] using star_dotProduct_const_of_horizontal hI_open hI_conv ht₀
      (fun s hs ↦ (hv_P' s hs).1) (fun s hs ↦ (hv_P' s hs).2)
  have hv_star_ana : AnalyticOnNhd ℝ (fun s ↦ star (v s)) I :=
    AnalyticOnNhd.pi fun i ↦
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_analyticOnNhd (analyticOnNhd_pi_iff.mp hv_ana i)
  refine ⟨v, hvt₀, hv_ana, hv_star_ana, hv_ode, hv_eig, hv_P', hv_norm, fun hnorm1 s hs ↦ ?_,
    hv_uniq⟩
  exact eq_vecMulVec_of_isSimpleEigenvalue (hlam_simple s hs)
    (eigenprojector_isHermitian (hM_herm s hs) (hlam_simple s hs))
    (eigenprojector_mul_self (hM_herm s hs) (hlam_simple s hs))
    (mul_eigenprojector (hM_herm s hs) (hlam_simple s hs))
    (eigenprojector_trace (hM_herm s hs) (hlam_simple s hs))
    ((hv_norm s hs).trans hnorm1) (hv_eig s hs).2

/-- Unconditional equivalence of `v' = [P', P] v` and `v' = P' v` on an open convex set `I` for
initial eigenvectors at `t₀ ∈ I`. -/
theorem hasDerivAt_katoCommutator_iff_hasDerivAt_deriv_eigenprojector {n : Type*} [Fintype n]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ → Matrix n n ℂ} (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ s ∈ I, (M s).IsHermitian)
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ)) {v₀ : n → ℂ}
    (hv₀ : M t₀ *ᵥ v₀ = (lam t₀ : ℂ) • v₀) {v : ℝ → (n → ℂ)} (hvt₀ : v t₀ = v₀) :
    let P : ℝ → Matrix n n ℂ := fun s ↦ (M s).eigenprojector (lam s : ℂ)
    (∀ s ∈ I, HasDerivAt v (katoCommutator (P s) (deriv P s) *ᵥ v s) s) ↔
      (∀ s ∈ I, HasDerivAt v (deriv P s *ᵥ v s) s) := by
  intro P
  obtain ⟨u, _, _, _, _, _, hu_P', _, _, hu_uniq⟩ :=
    exists_unique_kato_parallel_transport hI_open hI_conv ht₀ hM_ana hM_herm hlam_cont
      hlam_simple hv₀
  constructor
  · intro hv_kato s hs
    have heq : EqOn v u I := hu_uniq v hvt₀ hv_kato
    rw [heq hs]
    exact (hu_P' s hs).1.congr_of_eventuallyEq (Filter.mem_of_superset (hI_open.mem_nhds hs) heq)
  · intro hv_P'
    obtain ⟨_, hP_ana, hP'_ana, hP_props⟩ :=
      eigenprojector_analytic_and_deriv hI_open hM_ana hM_herm hlam_cont hlam_simple
    let w_err : ℝ → (n → ℂ) := fun s ↦ P s *ᵥ v s - v s
    have hw_t₀ : w_err t₀ = 0 := by
      dsimp [w_err]; rw [hvt₀, (mulVec_eq_smul_iff_eigenprojector_mulVec_eq (hM_herm t₀ ht₀)
        (hlam_simple t₀ ht₀) v₀).mp hv₀, sub_self]
    have hw_ode : ∀ s ∈ I, HasDerivAt w_err ((-(P s * deriv P s)) *ᵥ w_err s) s := fun s hs ↦ by
      obtain ⟨hP_d, _, _, htriple⟩ := hP_props s hs
      have hd := (hasDerivAt_mulVec hP_d (hv_P' s hs)).sub (hv_P' s hs)
      have halg : deriv P s *ᵥ v s + P s *ᵥ (deriv P s *ᵥ v s) - deriv P s *ᵥ v s =
          (-(P s * deriv P s)) *ᵥ w_err s := by
        dsimp [w_err]; rw [neg_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, htriple,
          zero_mulVec, zero_sub, neg_neg]; abel
      rwa [halg] at hd
    have hw_zero : EqOn w_err 0 I :=
      eqOn_of_hasDerivAt_mulVec hI_conv ht₀
        (continuousOn_matrix_of_analyticOnNhd (analyticOnNhd_matrix_mul hP_ana hP'_ana).neg)
        hw_ode (fun _ _ ↦ by simp) hw_t₀
    intro s hs; obtain ⟨_, hidem, heq, _⟩ := hP_props s hs
    rw [katoCommutator_mulVec_of_mulVec_eq hidem heq (sub_eq_zero.mp (hw_zero hs))]
    exact hv_P' s hs

private lemma star_dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {v : n → ℂ}
    (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re ∧ (star v ⬝ᵥ v).im = 0 := by
  have hre : (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]
  have him : (star v ⬝ᵥ v).im = 0 := by
    simp [dotProduct, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact ⟨hre ▸ lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi₀))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i₀)), him⟩

/-- Pointwise horizontal-gauge identity: if `v` is a differentiable eigenvector branch near `s`
with `v s ≠ 0` and `star (v s) ⬝ᵥ v' = 0`, then `v' = P' *ᵥ v s`. -/
theorem deriv_eq_deriv_eigenprojector_mulVec_of_horizontal {n : Type*} [Fintype n]
    {M P : ℝ → Matrix n n ℂ} {lam : ℝ → ℝ} {v : ℝ → (n → ℂ)} {P' : Matrix n n ℂ} {v' : n → ℂ}
    {s : ℝ} (hP_deriv : HasDerivAt P P' s) (hv_deriv : HasDerivAt v v' s)
    (h_eig : ∀ᶠ t in 𝓝 s, (M t).IsHermitian ∧ (M t).IsGeomSimpleEigenvalue (lam t : ℂ) ∧
      P t = (M t).eigenprojector (lam t : ℂ) ∧ M t *ᵥ v t = (lam t : ℂ) • v t)
    (hv_ne : v s ≠ 0) (horth : star (v s) ⬝ᵥ v' = 0) : v' = P' *ᵥ v s := by
  have hPv_ev : v =ᶠ[𝓝 s] fun t ↦ P t *ᵥ v t := h_eig.mono fun t ⟨hHt, hSt, hPt, hvt⟩ ↦ by
    dsimp; rw [hPt]; exact ((mulVec_eq_smul_iff_eigenprojector_mulVec_eq hHt hSt (v t)).mp hvt).symm
  have hlin : P' *ᵥ v s + P s *ᵥ v' = v' :=
    ((hasDerivAt_mulVec hP_deriv hv_deriv).congr_of_eventuallyEq hPv_ev).unique hv_deriv
  obtain ⟨hHs, hSs, hPs, hvs⟩ := h_eig.self_of_nhds
  obtain ⟨hre_pos, him_zero⟩ := star_dotProduct_self_pos_of_ne_zero hv_ne
  let r : ℝ := Real.sqrt (star (v s) ⬝ᵥ v s).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hre_pos
  let u : n → ℂ := (r : ℂ)⁻¹ • v s
  have hu_norm : star u ⬝ᵥ u = 1 := by
    have hvv : star (v s) ⬝ᵥ v s = ((r ^ 2 : ℝ) : ℂ) :=
      Complex.ext (by simp [r, Real.sq_sqrt hre_pos.le]) (by rw [Complex.ofReal_im]; exact him_zero)
    simp only [u, star_smul, smul_dotProduct, dotProduct_smul, hvv, RCLike.star_def, map_inv₀,
      Complex.conj_ofReal, smul_eq_mul]
    norm_cast; field_simp [hr_pos.ne']
  have hu_eig : M s *ᵥ u = (lam s : ℂ) • u := by
    ext i; simp only [u, mulVec_smul, hvs, Pi.smul_apply, smul_eq_mul]; ring
  have hPs_vec : P s = Matrix.vecMulVec u (star u) := hPs ▸
    eq_vecMulVec_of_isSimpleEigenvalue hSs (eigenprojector_isHermitian hHs hSs)
      (eigenprojector_mul_self hHs hSs) (mul_eigenprojector hHs hSs)
      (eigenprojector_trace hHs hSs) hu_norm hu_eig
  have hPv' : P s *ᵥ v' = 0 := by
    rw [hPs_vec, vecMulVec_mulVec,
      show star u ⬝ᵥ v' = 0 by simp [u, star_smul, smul_dotProduct, horth],
      MulOpposite.op_zero, zero_smul]
  rw [hPv', add_zero] at hlin; exact hlin.symm

/-- Horizontal-gauge characterization of Kato parallel transport on an open convex set `I`. -/
theorem hasDerivAt_deriv_eigenprojector_iff_horizontal_gauge {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {M : ℝ → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ s ∈ I, (M s).IsHermitian) {lam : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ))
    {v₀ : n → ℂ} (hv₀ : M t₀ *ᵥ v₀ = (lam t₀ : ℂ) • v₀) {v : ℝ → (n → ℂ)} (hvt₀ : v t₀ = v₀) :
    let P : ℝ → Matrix n n ℂ := fun s ↦ (M s).eigenprojector (lam s : ℂ)
    (∀ s ∈ I, HasDerivAt v (deriv P s *ᵥ v s) s) ↔
      (∀ s ∈ I, M s *ᵥ v s = (lam s : ℂ) • v s ∧ DifferentiableAt ℝ v s ∧
        star (v s) ⬝ᵥ deriv v s = 0) := by
  intro P
  obtain ⟨u, _, _, _, _, hu_eig, hu_P', _, _, hu_uniq⟩ :=
    exists_unique_kato_parallel_transport hI_open hI_conv ht₀ hM_ana hM_herm hlam_cont
      hlam_simple hv₀
  constructor
  · intro hv_P' s hs
    have heq : EqOn v u I := hu_uniq v hvt₀
      ((hasDerivAt_katoCommutator_iff_hasDerivAt_deriv_eigenprojector
        hI_open hI_conv ht₀ hM_ana hM_herm hlam_cont hlam_simple hv₀ hvt₀).mpr hv_P')
    refine ⟨heq hs ▸ (hu_eig s hs).2, (hv_P' s hs).differentiableAt, ?_⟩
    rw [(hv_P' s hs).deriv, heq hs]; exact (hu_P' s hs).2
  · intro h_horiz
    obtain ⟨_, _, _, hP_props⟩ :=
      eigenprojector_analytic_and_deriv hI_open hM_ana hM_herm hlam_cont hlam_simple
    have hv_norm := star_dotProduct_const_of_horizontal hI_open hI_conv ht₀
      (fun s hs ↦ (h_horiz s hs).2.1.hasDerivAt) (fun s hs ↦ (h_horiz s hs).2.2)
    by_cases hv₀_zero : v₀ = 0
    · have hv_zero : EqOn v 0 I := fun s hs ↦ by
        by_contra hne
        have hpos := (star_dotProduct_self_pos_of_ne_zero hne).1
        rw [hv_norm s hs, hvt₀, hv₀_zero] at hpos; simp at hpos
      intro s hs; rw [hv_zero hs, Pi.zero_apply, mulVec_zero]
      exact (hasDerivAt_const s (0 : n → ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hI_open.mem_nhds hs) hv_zero)
    · intro s hs
      have hvs_ne : v s ≠ 0 := fun h0 ↦ by
        have hpos := (star_dotProduct_self_pos_of_ne_zero hv₀_zero).1
        rw [← hvt₀, ← hv_norm s hs, h0] at hpos; simp at hpos
      exact deriv_eq_deriv_eigenprojector_mulVec_of_horizontal (hP_props s hs).1
        (h_horiz s hs).2.1.hasDerivAt
        (Filter.mem_of_superset (hI_open.mem_nhds hs) fun t ht ↦
          ⟨hM_herm t ht, hlam_simple t ht, rfl, (h_horiz t ht).1⟩)
        hvs_ne (h_horiz s hs).2.2 ▸ (h_horiz s hs).2.1.hasDerivAt

end KatoParallelTransport

/-! ### 3. Hellmann–Feynman and Pseudoinverse / Spectral-Sum Eigenvector Derivatives -/

section EigenvectorDerivatives

private lemma star_mulVec_hermitian {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (u : n → ℂ) : star (A *ᵥ u) = star u ᵥ* A := by
  ext j; simp only [Pi.star_apply, mulVec, vecMul, dotProduct, star_sum, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← conjTranspose_apply A j i, hA.eq, mul_comm]

private lemma hasDerivAt_smul_vec {n : Type*} [Finite n] {c : ℝ → ℂ} {v : ℝ → (n → ℂ)} {c' : ℂ}
    {v' : n → ℂ} {s : ℝ} (hc : HasDerivAt c c' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ c t • v t) (c' • v s + c s • v') s := by
  let _ : Fintype n := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hc.mul (hasDerivAt_pi.mp hv i)

private lemma hasDerivAt_smul_matrix {n : Type*} [Finite n] {c : ℝ → ℂ} {A : ℝ → Matrix n n ℂ}
    {c' : ℂ} {A' : Matrix n n ℂ} {s : ℝ} (hc : HasDerivAt c c' s) (hA : HasDerivAt A A' s) :
    HasDerivAt (fun t ↦ c t • A t) (c' • A s + c s • A') s :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hc.mul (hasDerivAt_matrix_iff.mp hA i j)

/-- **Hellmann–Feynman theorem** for a continuous simple eigenvalue branch of a real-analytic
Hermitian matrix family on an open set `I ⊆ ℝ`. -/
theorem hasDerivAt_simpleEigenvalue_hellmannFeynman {n : Type*} [Fintype n] {I : Set ℝ}
    (hI : IsOpen I) {M : ℝ → Matrix n n ℂ} (hM_ana : AnalyticOnNhd ℝ M I)
    (hM_herm : ∀ t ∈ I, (M t).IsHermitian) {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ t ∈ I, (M t).IsGeomSimpleEigenvalue (lam t : ℂ)) {s : ℝ} (hs : s ∈ I)
    {M' : Matrix n n ℂ} (hM_deriv : HasDerivAt M M' s) {u : n → ℂ}
    (hu_eig : M s *ᵥ u = (lam s : ℂ) • u) (hu_norm : star u ⬝ᵥ u = 1) :
    HasDerivAt (fun t ↦ (lam t : ℂ)) (star u ⬝ᵥ (M' *ᵥ u)) s ∧
      ∀ {lam' : ℝ}, HasDerivAt lam lam' s → (lam' : ℂ) = star u ⬝ᵥ (M' *ᵥ u) := by
  obtain ⟨hlam_ana, _, _, hP_props⟩ :=
    eigenprojector_analytic_and_deriv hI hM_ana hM_herm hlam_cont hlam_simple
  let P : ℝ → Matrix n n ℂ := fun t ↦ (M t).eigenprojector (lam t : ℂ)
  let w : ℝ → (n → ℂ) := fun t ↦ P t *ᵥ u
  have hw_s : w s = u := (mulVec_eq_smul_iff_eigenprojector_mulVec_eq
    (hM_herm s hs) (hlam_simple s hs) u).mp hu_eig
  have hw_deriv : HasDerivAt w (deriv P s *ᵥ u) s := by
    simpa [w] using hasDerivAt_mulVec (hP_props s hs).1 (hasDerivAt_const s u)
  let lam_s' : ℂ := ((deriv lam s : ℝ) : ℂ)
  have hlam_c : HasDerivAt (fun t ↦ (lam t : ℂ)) lam_s' s :=
    hasDerivAt_ofReal_comp (hlam_ana s hs).differentiableAt.hasDerivAt
  have hev : (fun t ↦ (lam t : ℂ) • w t) =ᶠ[𝓝 s] (fun t ↦ M t *ᵥ w t) :=
    Filter.mem_of_superset (hI.mem_nhds hs) fun t ht ↦ by
      change (lam t : ℂ) • (P t *ᵥ u) = M t *ᵥ (P t *ᵥ u)
      rw [mulVec_mulVec, mul_eigenprojector (hM_herm t ht) (hlam_simple t ht),
        smul_mulVec (lam t : ℂ)]
  have heq := ((hasDerivAt_mulVec hM_deriv hw_deriv).congr_of_eventuallyEq hev).unique
    (hasDerivAt_smul_vec hlam_c hw_deriv)
  rw [hw_s] at heq
  have hdot := congrArg (star u ⬝ᵥ ·) heq
  have hcancel : star u ⬝ᵥ (M s *ᵥ (deriv P s *ᵥ u)) =
      (lam s : ℂ) • (star u ⬝ᵥ (deriv P s *ᵥ u)) := by
    rw [dotProduct_mulVec, ← star_mulVec_hermitian (hM_herm s hs) u, hu_eig, star_smul,
      smul_dotProduct, RCLike.star_def, Complex.conj_ofReal]
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hu_norm, smul_eq_mul,
    mul_one, hcancel] at hdot
  have hval : lam_s' = star u ⬝ᵥ (M' *ᵥ u) := add_right_cancel hdot.symm
  exact ⟨hval ▸ hlam_c, fun hlam' ↦ (hasDerivAt_ofReal_comp hlam').unique (hval ▸ hlam_c)⟩

/-- Matrix-level pseudoinverse projector derivative identity
`deriv P s * P s = -((M s - (lam s) • 1).hermitianPseudoInverse * M') * P s`. -/
theorem deriv_eigenprojector_mul_eigenprojector_eq_neg_hermitianPseudoInverse {n : Type*}
    [Fintype n] [DecidableEq n] {I : Set ℝ} (hI : IsOpen I) {M : ℝ → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ t ∈ I, (M t).IsHermitian) {lam : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ t ∈ I, (M t).IsGeomSimpleEigenvalue (lam t : ℂ))
    {s : ℝ} (hs : s ∈ I) {M' : Matrix n n ℂ} (hM_deriv : HasDerivAt M M' s) :
    let P : ℝ → Matrix n n ℂ := fun t ↦ (M t).eigenprojector (lam t : ℂ)
    deriv P s * P s =
      -((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * M') * P s := by
  intro P
  obtain ⟨hlam_ana, _, _, hP_props⟩ :=
    eigenprojector_analytic_and_deriv hI hM_ana hM_herm hlam_cont hlam_simple
  obtain ⟨hP_d, hidem, _, htriple⟩ := hP_props s hs
  let lam_s' : ℂ := ((deriv lam s : ℝ) : ℂ)
  have hlam_c : HasDerivAt (fun t ↦ (lam t : ℂ)) lam_s' s :=
    hasDerivAt_ofReal_comp (hlam_ana s hs).differentiableAt.hasDerivAt
  have heq : M' * P s + M s * deriv P s = lam_s' • P s + (lam s : ℂ) • deriv P s :=
    ((hasDerivAt_matrix_mul hM_deriv hP_d).congr_of_eventuallyEq
      (Filter.mem_of_superset (hI.mem_nhds hs) fun t ht ↦
        (mul_eigenprojector (hM_herm t ht) (hlam_simple t ht)).symm)).unique
      (hasDerivAt_smul_matrix hlam_c hP_d)
  have hHs := hM_herm s hs; have hSs := hlam_simple s hs
  let Q := (M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse
  have hsub : (M s - (lam s : ℂ) • (1 : Matrix n n ℂ)) * deriv P s = lam_s' • P s - M' * P s := by
    rw [sub_mul, Algebra.smul_mul_assoc, one_mul]
    ext i j; have hij := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  calc
    deriv P s * P s = (1 - P s) * deriv P s * P s := by
      rw [sub_mul, one_mul, sub_mul, htriple, sub_zero]
    _ = Q * ((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)) * deriv P s) * P s := by
      rw [← Matrix.mul_assoc Q, hermitianPseudoInverse_mul_sub_smul_one hHs hSs]
    _ = lam_s' • ((Q * P s) * P s) - (Q * M') * (P s * P s) := by
      rw [hsub, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      simp only [Matrix.mul_assoc]
    _ = -(Q * M') * P s := by
      rw [hermitianPseudoInverse_sub_smul_one_mul_eigenprojector hHs hSs, Matrix.zero_mul,
        smul_zero, hidem, zero_sub, neg_mul]

/-- Pseudoinverse formula for the parallel-transported eigenvector derivative at `s ∈ I`. -/
theorem hasDerivAt_parallelTransport_eq_neg_hermitianPseudoInverse {n : Type*} [Fintype n]
    [DecidableEq n] {I : Set ℝ} (hI : IsOpen I) {M : ℝ → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ t ∈ I, (M t).IsHermitian) {lam : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ t ∈ I, (M t).IsGeomSimpleEigenvalue (lam t : ℂ))
    {s : ℝ} (hs : s ∈ I) {M' : Matrix n n ℂ} (hM_deriv : HasDerivAt M M' s) {v : ℝ → (n → ℂ)}
    (hv_eig : M s *ᵥ v s = (lam s : ℂ) • v s)
    (hv_deriv : HasDerivAt v (deriv (fun t ↦ (M t).eigenprojector (lam t : ℂ)) s *ᵥ v s) s) :
    deriv (fun t ↦ (M t).eigenprojector (lam t : ℂ)) s *ᵥ v s =
      -((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * M') *ᵥ v s ∧
    HasDerivAt v
      (-((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * M') *ᵥ v s) s := by
  let P : ℝ → Matrix n n ℂ := fun t ↦ (M t).eigenprojector (lam t : ℂ)
  have hPv : P s *ᵥ v s = v s :=
    (mulVec_eq_smul_iff_eigenprojector_mulVec_eq (hM_herm s hs) (hlam_simple s hs) (v s)).mp hv_eig
  have hmat := deriv_eigenprojector_mul_eigenprojector_eq_neg_hermitianPseudoInverse
    hI hM_ana hM_herm hlam_cont hlam_simple hs hM_deriv
  have hvec : deriv P s *ᵥ v s =
      -((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * M') *ᵥ v s := by
    rw [← hPv, mulVec_mulVec, hmat, ← mulVec_mulVec, hPv, neg_mulVec]
  exact ⟨hvec, hvec ▸ hv_deriv⟩

/-- Global equivalence of Kato parallel transport and the pseudoinverse ODE
`v'(s) = -((M(s) - λ(s) I)⁺ M'(s)) v(s)` on an open convex set `I`. -/
theorem hasDerivAt_deriv_eigenprojector_iff_neg_hermitianPseudoInverse {n : Type*} [Fintype n]
    [DecidableEq n] {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ → Matrix n n ℂ} (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ s ∈ I, (M s).IsHermitian)
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ)) {v₀ : n → ℂ}
    (hv₀ : M t₀ *ᵥ v₀ = (lam t₀ : ℂ) • v₀) {v : ℝ → (n → ℂ)} (hvt₀ : v t₀ = v₀) :
    let P : ℝ → Matrix n n ℂ := fun s ↦ (M s).eigenprojector (lam s : ℂ)
    (∀ s ∈ I, HasDerivAt v (deriv P s *ᵥ v s) s) ↔
      (∀ s ∈ I, HasDerivAt v
        (-((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * deriv M s) *ᵥ
          v s) s) := by
  intro P
  obtain ⟨u, hut₀, _, _, _, hu_eig, hu_P', _, _, hu_uniq⟩ :=
    exists_unique_kato_parallel_transport hI_open hI_conv ht₀ hM_ana hM_herm hlam_cont
      hlam_simple hv₀
  have hu_pinv : ∀ s ∈ I, HasDerivAt u
      (-((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * deriv M s) *ᵥ
        u s) s := fun s hs ↦
    (hasDerivAt_parallelTransport_eq_neg_hermitianPseudoInverse hI_open hM_ana hM_herm hlam_cont
      hlam_simple hs (hM_ana s hs).differentiableAt.hasDerivAt (hu_eig s hs).2 (hu_P' s hs).1).2
  constructor
  · intro hv_P' s hs
    have heq : EqOn v u I := hu_uniq v hvt₀
      ((hasDerivAt_katoCommutator_iff_hasDerivAt_deriv_eigenprojector hI_open hI_conv ht₀ hM_ana
        hM_herm hlam_cont hlam_simple hv₀ hvt₀).mpr hv_P')
    exact (hasDerivAt_parallelTransport_eq_neg_hermitianPseudoInverse hI_open hM_ana hM_herm
      hlam_cont hlam_simple hs (hM_ana s hs).differentiableAt.hasDerivAt
      (heq hs ▸ (hu_eig s hs).2) (hv_P' s hs)).2
  · intro hv_pinv
    let Q_mat : ℝ → Matrix n n ℂ := fun s ↦
      -((M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse * deriv M s)
    have hQ_cont : ContinuousOn Q_mat I := continuousOn_matrix_of_analyticOnNhd
      ((analyticOnNhd_matrix_mul
        (analyticOnNhd_hermitianPseudoInverse_sub_smul_one hI_open hM_ana hM_herm hlam_cont
          hlam_simple)
        (analyticOnNhd_matrix_deriv hI_open hM_ana)).neg)
    have heq : EqOn v u I := eqOn_of_hasDerivAt_mulVec hI_conv ht₀ hQ_cont
      (fun s hs ↦ by simpa only [Q_mat, neg_mulVec] using hv_pinv s hs)
      (fun s hs ↦ by simpa only [Q_mat, neg_mulVec] using hu_pinv s hs)
      (hvt₀.trans hut₀.symm)
    intro s hs; rw [heq hs]
    exact (hu_P' s hs).1.congr_of_eventuallyEq (Filter.mem_of_superset (hI_open.mem_nhds hs) heq)

/-- Spectral-sum expansion of the pseudoinverse eigenvector derivative in any orthonormal
eigenbasis `{u_j}` of `M s` with real eigenvalues `{ev_j}`. -/
theorem parallelTransport_deriv_eq_spectral_sum {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {lam : ℝ → ℝ} {s : ℝ} (hMs : (M s).IsHermitian)
    (hSs : (M s).IsGeomSimpleEigenvalue (lam s : ℂ)) {u : n → (n → ℂ)} {ev : n → ℝ}
    (hu_ortho : ∀ i j : n, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ j : n, M s *ᵥ u j = (ev j : ℂ) • u j) (M' : Matrix n n ℂ) (v_s : n → ℂ) :
    -(M s - (lam s : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse *ᵥ (M' *ᵥ v_s) =
      ∑ j : n, if (ev j : ℂ) ≠ (lam s : ℂ) then
        (((lam s : ℂ) - (ev j : ℂ))⁻¹ * (star (u j) ⬝ᵥ (M' *ᵥ v_s))) • u j
      else 0 := by
  obtain ⟨G, ⟨_, hG⟩, _⟩ := exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue hMs hSs
  rw [hermitianPseudoInverse_sub_smul_one_eq_neg_reducedResolvent hMs hSs hG, neg_neg]
  exact reducedResolvent_mulVec_eq_sum_of_orthonormal (mul_eigenprojector hMs hSs) hG
    hu_ortho hu_eig (M' *ᵥ v_s)

end EigenvectorDerivatives

/-! ### 4. Non-Vacuity Witness: `2 × 2` Pauli Rotation Family and Topological Holonomy -/

section PauliRotationWitness

/-- Active non-vacuity witness on `2 × 2` Hermitian matrices: `M(s) = cos(2s) σ_z + sin(2s) σ_x`
is real-analytic and Hermitian on `ℝ` with simple eigenvalues `±1`, non-constant eigenprojector
`P(π / 2) ≠ P(0)`, parallel-transported unit eigenvector `v(s) = (cos s, sin s)`, and nontrivial
holonomy `M(π) = M(0)`, `P(π) = P(0)`, `v(π) = -v(0) ≠ v(0)`. -/
theorem exists_pauli_rotation_kato_parallel_transport_witness :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
      !![(Real.cos (2 * s) : ℂ), (Real.sin (2 * s) : ℂ);
         (Real.sin (2 * s) : ℂ), -(Real.cos (2 * s) : ℂ)]
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ (M s).eigenprojector 1
    let v : ℝ → (Fin 2 → ℂ) := fun s ↦ ![(Real.cos s : ℂ), (Real.sin s : ℂ)]
    AnalyticOnNhd ℝ M univ ∧
    (∀ s : ℝ, (M s).IsHermitian ∧ (M s).IsGeomSimpleEigenvalue 1 ∧
      (M s).IsGeomSimpleEigenvalue (-1)) ∧
    P (Real.pi / 2) ≠ P 0 ∧
    (∀ s : ℝ, star (v s) ⬝ᵥ v s = 1 ∧ M s *ᵥ v s = (1 : ℂ) • v s ∧
      P s = Matrix.vecMulVec (v s) (star (v s)) ∧
      HasDerivAt v (katoCommutator (P s) (deriv P s) *ᵥ v s) s ∧
      HasDerivAt v (deriv P s *ᵥ v s) s ∧
      HasDerivAt v
        (-((M s - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).hermitianPseudoInverse *
          deriv M s) *ᵥ v s) s) ∧
    M Real.pi = M 0 ∧ P Real.pi = P 0 ∧ v Real.pi = -v 0 ∧ v Real.pi ≠ v 0 := by
  intro M P v
  let u_neg : ℝ → (Fin 2 → ℂ) := fun s ↦ ![-(Real.sin s : ℂ), (Real.cos s : ℂ)]
  have hcos : AnalyticOnNhd ℝ (fun s : ℝ ↦ (Real.cos (2 * s) : ℂ)) univ := fun s _ ↦
    (Complex.ofRealCLM.analyticAt _).comp
      (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
  have hsin : AnalyticOnNhd ℝ (fun s : ℝ ↦ (Real.sin (2 * s) : ℂ)) univ := fun s _ ↦
    (Complex.ofRealCLM.analyticAt _).comp
      (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id))
  have hM_ana : AnalyticOnNhd ℝ M univ :=
    analyticOnNhd_matrix_iff.mpr (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨hcos, hsin⟩, Fin.forall_fin_two.mpr ⟨hsin, hcos.neg⟩⟩)
  have hM_herm : ∀ s : ℝ, (M s).IsHermitian := fun s ↦ Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by simp only [M, conjTranspose_apply, of_apply, cons_val_zero, RCLike.star_def,
            Complex.conj_ofReal],
       by simp only [M, conjTranspose_apply, of_apply, cons_val_zero, cons_val_one, RCLike.star_def,
            Complex.conj_ofReal]⟩,
     Fin.forall_fin_two.mpr
      ⟨by simp only [M, conjTranspose_apply, of_apply, cons_val_zero, cons_val_one, RCLike.star_def,
            Complex.conj_ofReal],
       by simp only [M, conjTranspose_apply, of_apply, cons_val_zero, cons_val_one, star_neg,
            RCLike.star_def, Complex.conj_ofReal]⟩⟩
  have hchar : ∀ s : ℝ, (M s).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := fun s ↦ by
    have hcs2 : Polynomial.C ((Real.cos (2 * s) : ℂ) ^ 2 + (Real.sin (2 * s) : ℂ) ^ 2) = 1 := by
      rw [← map_one Polynomial.C]; congr 1; norm_cast; exact Real.cos_sq_add_sin_sq (2 * s)
    simp only [map_add, map_pow] at hcs2
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [charmatrix_apply, diagonal_apply_eq, diagonal_apply_ne _ h01,
      diagonal_apply_ne _ h01.symm, M, of_apply, cons_val_zero, cons_val_one, zero_sub, map_neg,
      map_one, sub_neg_eq_add]
    linear_combination -hcs2
  have hmul_ne : (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X - Polynomial.C (-1 : ℂ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hsimple1 : ∀ s : ℝ, (M s).IsGeomSimpleEigenvalue 1 := fun s ↦
    (isSimpleEigenvalue_iff_rootMultiplicity_eq_one (hM_herm s) 1).mpr <| by
      rw [hchar s, Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C,
        Polynomial.rootMultiplicity_X_sub_C]; norm_num
  have hsimple_neg1 : ∀ s : ℝ, (M s).IsGeomSimpleEigenvalue (-1) := fun s ↦
    (isSimpleEigenvalue_iff_rootMultiplicity_eq_one (hM_herm s) (-1)).mpr <| by
      rw [hchar s, Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C,
        Polynomial.rootMultiplicity_X_sub_C]; norm_num
  have hv_norm : ∀ s : ℝ, star (v s) ⬝ᵥ v s = 1 := fun s ↦ by
    have hcs_c : (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 = 1 := by
      norm_cast; exact Real.cos_sq_add_sin_sq s
    simp only [v, Fin.sum_univ_two, dotProduct, Pi.star_apply, cons_val_zero, cons_val_one,
      RCLike.star_def, Complex.conj_ofReal]
    linear_combination hcs_c
  have hv_eig : ∀ s : ℝ, M s *ᵥ v s = (1 : ℂ) • v s := fun s ↦ by
    have hc : (Real.cos (2 * s) : ℂ) * (Real.cos s : ℂ) +
        (Real.sin (2 * s) : ℂ) * (Real.sin s : ℂ) = (Real.cos s : ℂ) := by
      norm_cast; simpa [show 2 * s - s = s by ring] using (Real.cos_sub (2 * s) s).symm
    have hs : (Real.sin (2 * s) : ℂ) * (Real.cos s : ℂ) -
        (Real.cos (2 * s) : ℂ) * (Real.sin s : ℂ) = (Real.sin s : ℂ) := by
      norm_cast; simpa [show 2 * s - s = s by ring] using (Real.sin_sub (2 * s) s).symm
    exact funext <| Fin.forall_fin_two.mpr
      ⟨by simp only [M, v, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
            cons_val_one, one_smul]; linear_combination hc,
       by simp only [M, v, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
            cons_val_one, one_smul]; linear_combination hs⟩
  have hortho : ∀ s : ℝ, star (v s) ⬝ᵥ u_neg s = 0 := fun s ↦ by
    simp only [v, u_neg, dotProduct, Fin.sum_univ_two, Pi.star_apply, cons_val_zero,
      cons_val_one, RCLike.star_def, Complex.conj_ofReal]; ring
  have hP_vec : ∀ s : ℝ, P s = Matrix.vecMulVec (v s) (star (v s)) := fun s ↦
    eq_vecMulVec_of_isSimpleEigenvalue (hsimple1 s)
      (eigenprojector_isHermitian (hM_herm s) (hsimple1 s))
      (eigenprojector_mul_self (hM_herm s) (hsimple1 s))
      (mul_eigenprojector (hM_herm s) (hsimple1 s))
      (eigenprojector_trace (hM_herm s) (hsimple1 s)) (hv_norm s) (hv_eig s)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (u_neg s) s := fun s ↦ hasDerivAt_pi.mpr <|
    Fin.forall_fin_two.mpr
      ⟨by simpa only [v, u_neg, cons_val_zero, Complex.ofReal_neg] using
            hasDerivAt_ofReal_comp (Real.hasDerivAt_cos s),
       by rw [show (fun t ↦ v t 1) = fun t ↦ (Real.sin t : ℂ) by ext t; simp [v],
              show u_neg s 1 = (Real.cos s : ℂ) by simp [u_neg]]
          exact hasDerivAt_ofReal_comp (Real.hasDerivAt_sin s)⟩
  have h1_s : ∀ s ∈ (univ : Set ℝ), (M s).IsGeomSimpleEigenvalue ((1 : ℝ) : ℂ) :=
    fun s _ ↦ by simpa using hsimple1 s
  have hv0_eig : M 0 *ᵥ v 0 = ((1 : ℝ) : ℂ) • v 0 := by simpa using hv_eig 0
  have hv_P' : ∀ s ∈ (univ : Set ℝ), HasDerivAt v (deriv P s *ᵥ v s) s :=
    (hasDerivAt_deriv_eigenprojector_iff_horizontal_gauge isOpen_univ convex_univ
      (mem_univ 0) hM_ana (fun s _ ↦ hM_herm s) continuousOn_const h1_s hv0_eig rfl).mpr
      fun s _ ↦ ⟨by simpa using hv_eig s, (hv_deriv s).differentiableAt,
        (hv_deriv s).deriv ▸ hortho s⟩
  have hv_kato : ∀ s ∈ (univ : Set ℝ), HasDerivAt v (katoCommutator (P s) (deriv P s) *ᵥ v s) s :=
    (hasDerivAt_katoCommutator_iff_hasDerivAt_deriv_eigenprojector isOpen_univ convex_univ
      (mem_univ 0) hM_ana (fun s _ ↦ hM_herm s) continuousOn_const h1_s hv0_eig rfl).mpr hv_P'
  have hv_pinv : ∀ s ∈ (univ : Set ℝ), HasDerivAt v
      (-((M s - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).hermitianPseudoInverse *
        deriv M s) *ᵥ v s) s :=
    (hasDerivAt_deriv_eigenprojector_iff_neg_hermitianPseudoInverse isOpen_univ convex_univ
      (mem_univ 0) hM_ana (fun s _ ↦ hM_herm s) continuousOn_const h1_s hv0_eig rfl).mp hv_P'
  have hP_ne : P (Real.pi / 2) ≠ P 0 := fun heq ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) heq
    simp only [hP_vec, v, vecMulVec_apply, Pi.star_apply, cons_val_zero, Real.cos_pi_div_two,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, star_one, zero_mul, mul_one] at h00
    exact zero_ne_one h00
  have hM_per : M Real.pi = M 0 := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by simp only [M, of_apply, cons_val_zero, Real.cos_two_pi, mul_zero, Real.cos_zero],
       by simp only [M, of_apply, cons_val_zero, cons_val_one, Real.sin_two_pi, mul_zero,
            Real.sin_zero]⟩,
     Fin.forall_fin_two.mpr
      ⟨by simp only [M, of_apply, cons_val_zero, cons_val_one, Real.sin_two_pi, mul_zero,
            Real.sin_zero],
       by simp only [M, of_apply, cons_val_zero, cons_val_one, Real.cos_two_pi, mul_zero,
            Real.cos_zero]⟩⟩
  have hv_hol : v Real.pi = -v 0 := funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [v, Pi.neg_apply, cons_val_zero, Real.cos_pi, Real.cos_zero,
          Complex.ofReal_neg, Complex.ofReal_one],
     by simp only [v, Pi.neg_apply, cons_val_zero, cons_val_one, Real.sin_pi, Real.sin_zero,
          Complex.ofReal_zero, neg_zero]⟩
  have hv_ne0 : v Real.pi ≠ v 0 := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [v, cons_val_zero, Real.cos_pi, Real.cos_zero, Complex.ofReal_neg,
      Complex.ofReal_one] at h0
    norm_num at h0
  exact ⟨hM_ana, fun s ↦ ⟨hM_herm s, hsimple1 s, hsimple_neg1 s⟩, hP_ne,
    fun s ↦ ⟨hv_norm s, hv_eig s, hP_vec s, hv_kato s trivial, hv_P' s trivial,
      hv_pinv s trivial⟩,
    hM_per, by simp only [P, hM_per], hv_hol, hv_ne0⟩

end PauliRotationWitness

end Matrix
