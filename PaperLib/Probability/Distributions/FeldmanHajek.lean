/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.GaussianKakutani
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Feldman–Hájek Theorem on Separable Real Hilbert Spaces

Re-exports `PaperLib.Probability.Distributions.GaussianKakutani` (`MeasureEquiv` and the Gaussian
Kakutani product dichotomy) and proves the Feldman–Hájek equivalence criterion, dichotomy, diagonal
specialization, and infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.isGaussian_measureEquiv_iff_hilbertSchmidt`: `MeasureEquiv μ₁ μ₂` iff
  `C₁ = CFC.sqrt C₂ ∘L (1 + D) ∘L CFC.sqrt C₂` for self-adjoint Hilbert–Schmidt `D` with
  `ker (1 + D) = ⊥`.
* `ProbabilityTheory.isGaussian_measureEquiv_or_mutuallySingular`: `MeasureEquiv μ₁ μ₂ ∨ μ₁ ⟂ₘ μ₂`.
* `ProbabilityTheory.isGaussian_measureEquiv_of_hilbertBasisDiag`: diagonal specialization when
  `Summable (fun i ↦ (lam₁ i / lam₂ i - 1) ^ 2)`.
* `ProbabilityTheory.exists_hilbertGaussian_measureEquiv_l2Nat`,
  `ProbabilityTheory.exists_hilbertGaussian_mutuallySingular_l2Nat`: `ℓ²(ℕ, ℝ)` witnesses.

## References

* Alessia Caponera, Vinicius Ferreira, Emilio Porcu, *Functional Gaussian Fields on Hyperspheres
  with their Equivalent Gaussian Measures*, arXiv:2511.23008 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory InnerProductSpace ContinuousLinearMap Real
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory

namespace ProbabilityTheory

section HilbertFeldmanHajek

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma countable_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ H) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hD_count.to_subtype
  choose f hf using fun i : ι ↦
    let ⟨x, hx_ball, hxD⟩ := hD_dense.inter_open_nonempty (Metric.ball (b i) (1 / 2))
      Metric.isOpen_ball ⟨b i, Metric.mem_ball_self (by norm_num)⟩
    (⟨⟨x, hxD⟩, hx_ball⟩ : ∃ d : D, (d : H) ∈ Metric.ball (b i) (1 / 2))
  refine Function.Injective.countable (f := f) fun i j hij ↦ ?_; by_contra hne
  have hdist_lt : dist (b i) (b j) < 1 := by
    have h1 := dist_triangle (b i) (f i : H) (b j)
    have h2 : dist (b i) (f j : H) < 1 / 2 := by
      rw [dist_comm, ← hij]; simpa [Metric.mem_ball] using hf i
    have h3 : dist (b j) (f j : H) < 1 / 2 := by
      rw [dist_comm]; simpa [Metric.mem_ball] using hf j
    rw [hij, dist_comm (f j : H) (b j)] at h1; linarith
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]; ring
  rw [dist_eq_norm] at hdist_lt; nlinarith [norm_nonneg (b i - b j)]

private lemma memℓp_infty_of_abs_le {ι : Type*} {f : ι → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    Memℓp f ∞ := ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using h i⟩

private lemma memℓp_infty_of_summable {ι : Type*} {f : ι → ℝ} (hf : Summable fun i ↦ |f i|) :
    Memℓp f ∞ := memℓp_infty_of_abs_le fun i ↦ hf.le_tsum i fun _ _ ↦ abs_nonneg _

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma clm_eq_of_basis {ι : Type*} (b : HilbertBasis ι ℝ H) {A B : H →L[ℝ] H}
    (h : ∀ j, A (b j) = B (b j)) : A = B :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span)
    (by rintro _ ⟨j, rfl⟩; exact h j)

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma clm_eq_of_basis_inner {ι : Type*} (b : HilbertBasis ι ℝ H) {A B : H →L[ℝ] H}
    (h : ∀ i j, ⟪b i, A (b j)⟫_ℝ = ⟪b i, B (b j)⟫_ℝ) : A = B :=
  clm_eq_of_basis b fun j ↦ b.repr.injective (lp.ext (funext fun i ↦ by
    simp only [HilbertBasis.repr_apply_apply, h i j]))

private lemma symm_isSymmetric_of_bijective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →L[ℝ] E)
    (hT_symm : (T : E →ₗ[ℝ] E).IsSymmetric) (hT_bi : Function.Bijective (T : E →ₗ[ℝ] E)) :
    let T_inv : E →L[ℝ] E :=
      (LinearEquiv.ofBijective (T : E →ₗ[ℝ] E) hT_bi).symm.toContinuousLinearMap
    T ∘L T_inv = 1 ∧ T_inv ∘L T = 1 ∧ (T_inv : E →ₗ[ℝ] E).IsSymmetric := by
  intro T_inv
  have hr : T ∘L T_inv = 1 := ContinuousLinearMap.ext fun x ↦
    (LinearEquiv.ofBijective (T : E →ₗ[ℝ] E) hT_bi).apply_symm_apply x
  have hl : T_inv ∘L T = 1 := ContinuousLinearMap.ext fun x ↦
    (LinearEquiv.ofBijective (T : E →ₗ[ℝ] E) hT_bi).symm_apply_apply x
  refine ⟨hr, hl, fun x y ↦ ?_⟩
  calc ⟪T_inv x, y⟫_ℝ = ⟪T_inv x, T (T_inv y)⟫_ℝ := by
        rw [← ContinuousLinearMap.comp_apply, hr, one_apply_eq_self]
    _ = ⟪T (T_inv x), T_inv y⟫_ℝ := (hT_symm _ _).symm
    _ = ⟪x, T_inv y⟫_ℝ := by rw [← ContinuousLinearMap.comp_apply, hr, one_apply_eq_self]

private lemma denseRange_of_isSymmetric_ker_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E)
    (hT_symm : (T : E →ₗ[ℝ] E).IsSymmetric) (hT_ker : LinearMap.ker (T : E →ₗ[ℝ] E) = ⊥) :
    DenseRange T := by
  rw [denseRange_iff_closure_range]
  have hcl : Submodule.topologicalClosure (LinearMap.range (T : E →ₗ[ℝ] E)) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro y hy
    have hTy : T y = 0 := ext_inner_left ℝ fun x ↦ by
      rw [inner_zero_right]; exact (hT_symm x y).symm.trans
        ((Submodule.mem_orthogonal _ y).1 hy (T x)
          (Submodule.le_topologicalClosure _ (LinearMap.mem_range.2 ⟨x, rfl⟩)))
    exact (Submodule.eq_bot_iff _).1 hT_ker y (LinearMap.mem_ker.2 hTy)
  ext x; simp only [Set.mem_univ, iff_true]
  have hx : x ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top; rwa [← hcl] at hx

private lemma isGaussian_eq_of_charFun_hasSum {s : Type*} {ν μ : Measure H}
    [IsProbabilityMeasure ν] [IsGaussian μ] (hmean : μ[id] = 0)
    (hcf : ∀ t : H, ∃ f : s → ℝ, HasSum f ⟪centeredCovarianceOperator μ t, t⟫_ℝ ∧
      charFun ν t = Complex.exp (⟪t, (0 : H)⟫_ℝ * Complex.I - ((∑' i : s, f i : ℝ) : ℂ) / 2)) :
    ν = μ := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  obtain ⟨f, hf, hcf_t⟩ := hcf t; rw [hcf_t, hf.tsum_eq, IsGaussian.charFun_inner_eq t, hmean]

private lemma infinitePi_gaussianReal_measureEquiv_of_countable {ι : Type*} [Countable ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hsum : Summable fun i : ι ↦ (lam i - 1) ^ 2) :
    MeasureEquiv (Measure.infinitePi fun i : ι ↦ gaussianReal 0 (NNReal.mk (lam i) (hlam i).le))
      (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  by_cases hfin : Finite ι
  · have : Fintype ι := Fintype.ofFinite ι
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]; exact pi_gaussianReal_measureEquiv hlam
  · have : Infinite ι := not_finite_iff_infinite.1 hfin
    have : Encodable ι := Encodable.ofCountable ι
    have : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
    let e : ℕ ≃ ι := (Denumerable.eqv ι).symm
    let φ : (ℕ → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
    have hmap (g : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (g i)] :
        (Measure.infinitePi (fun n : ℕ ↦ g (e n))).map φ = Measure.infinitePi g := by
      refine Measure.eq_infinitePi g fun s t ht ↦ ?_
      rw [Measure.map_apply φ.measurable (MeasurableSet.pi (Set.to_countable _) ht)]
      have hpre : φ ⁻¹' Set.pi (s : Set ι) t =
          Set.pi (s.preimage e e.injective.injOn : Set ℕ) (fun n ↦ t (e n)) := by
        ext x; simp only [φ, MeasurableEquiv.coe_piCongrLeft, Set.mem_preimage, Set.mem_pi,
          Finset.mem_coe, Finset.mem_preimage]
        refine ⟨fun h n hn ↦ ?_, fun h i hi ↦ ?_⟩
        · have h1 := h (e n) hn; rwa [Equiv.piCongrLeft_apply_apply] at h1
        · have h1 := h (e.symm i) (by simpa using hi)
          rw [← e.apply_symm_apply i, Equiv.piCongrLeft_apply_apply]; exact h1
      rw [hpre, Measure.infinitePi_pi _ fun n hn ↦ ht (e n) (Finset.mem_preimage.1 hn)]
      exact Finset.prod_bij (fun n _ ↦ e n) (fun n hn ↦ Finset.mem_preimage.1 hn)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun i hi ↦ ⟨e.symm i, Finset.mem_preimage.2 (by simpa using hi), e.apply_symm_apply i⟩)
        (fun _ _ ↦ rfl)
    rw [← hmap (fun i ↦ gaussianReal 0 (NNReal.mk (lam i) (hlam i).le)),
      ← hmap (fun _ : ι ↦ gaussianReal 0 1)]
    exact (infinitePi_gaussianReal_measureEquiv_of_summable
      (fun n ↦ hlam (e n)) (e.summable_iff.2 hsum)).map φ.measurable

omit [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma integral_cexp_finiteSum_infinitePi_gaussian {s : Type*} (σ : s → ℝ≥0)
    (t : H) (v : s → H) (F : Finset s) :
    ∫ ω : s → ℝ, Complex.exp ((⟪t, ∑ i ∈ F, ω i • v i⟫_ℝ : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun i : s ↦ gaussianReal 0 (σ i)) =
      Complex.exp (-((∑ i ∈ F, (σ i : ℝ) * ⟪t, v i⟫_ℝ ^ 2 : ℝ) : ℂ) / 2) := by
  let P : Measure (s → ℝ) := Measure.infinitePi fun i : s ↦ gaussianReal 0 (σ i)
  let g : {x // x ∈ F} → ℝ → ℂ := fun i u ↦ Complex.exp (((⟪t, v i.val⟫_ℝ * u : ℝ) : ℂ) * Complex.I)
  have hg_meas : ∀ i : {x // x ∈ F}, Measurable (g i) := fun _ ↦ by dsimp [g]; fun_prop
  have hind : iIndepFun (fun (i : {x // x ∈ F}) (ω : s → ℝ) ↦ g i (ω i.val)) P :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun i : s ↦ gaussianReal 0 (σ i))).precomp Subtype.val_injective).comp g hg_meas
  have hpt (ω : s → ℝ) : Complex.exp ((⟪t, ∑ i ∈ F, ω i • v i⟫_ℝ : ℂ) * Complex.I) =
      ∏ i : {x // x ∈ F}, g i (ω i.val) := by
    simp only [g, inner_sum, inner_smul_right]
    rw [Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_attach F (fun i ↦ ((ω i * ⟪t, v i⟫_ℝ : ℝ) : ℂ) * Complex.I), Complex.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring_nf
  simp_rw [hpt]
  have hpi := hind.integral_fun_prod_eq_prod_integral fun i ↦
    ((hg_meas i).comp (measurable_pi_apply i.val)).aestronglyMeasurable
  rw [hpi]
  have hfac (i : {x // x ∈ F}) : ∫ ω, g i (ω i.val) ∂P =
      Complex.exp (-(((σ i.val : ℝ) * ⟪t, v i.val⟫_ℝ ^ 2 : ℝ) : ℂ) / 2) := by
    have hcf : ∫ ω, g i (ω i.val) ∂P = charFun (P.map (fun ω : s →
        ℝ ↦ ω i.val)) ⟪t, v i.val⟫_ℝ := by
      rw [charFun_apply_real, integral_map (measurable_pi_apply i.val).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [g, Complex.ofReal_mul])
    rw [hcf, Measure.infinitePi_map_eval _ i.val, charFun_gaussianReal]; congr 1; push_cast; ring
  simp_rw [hfac, ← Complex.exp_sum]; congr 1
  rw [Finset.sum_coe_sort F (fun j ↦ -(((σ j : ℝ) * ⟪t, v j⟫_ℝ ^ 2 : ℝ) : ℂ) / 2),
    ← Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]

private lemma isGaussian_measureEquiv_of_hilbertSchmidt {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂] (hmean₁ : μ₁[id] = 0) (hmean₂ : μ₂[id] = 0)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥)
    {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D) (hD_hs : D.IsHilbertSchmidt)
    (hID_ker : LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥)
    (hcov_eq : centeredCovarianceOperator μ₁ =
      CFC.sqrt (centeredCovarianceOperator μ₂) ∘L (1 + D) ∘L
        CFC.sqrt (centeredCovarianceOperator μ₂)) : MeasureEquiv μ₁ μ₂ := by
  let C₁ := centeredCovarianceOperator μ₁; let C₂ := centeredCovarianceOperator μ₂
  let S₂ := CFC.sqrt C₂
  obtain ⟨ι₀, b₀, _⟩ := exists_hilbertBasis ℝ H
  obtain ⟨s, b, δ, hδ_eq, hδ_eig⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (D.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (hD_hs.hilbertSchmidtEnergy_ne_top b₀))
    (isSelfAdjoint_iff_isSymmetric.1 hD_sa)
  have hD_apply (i : s) : D (b i) = δ i • b i := congrFun hδ_eq i ▸ (hδ_eig i).apply_eq_smul
  have : Countable s := countable_of_hilbertBasis b
  have hC₂_pos : C₂.IsPositive := isPositive_centeredCovarianceOperator μ₂
  have hS₂_sa : IsSelfAdjoint S₂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg C₂)).isSelfAdjoint
  have hS₂_symm : (S₂ : H →ₗ[ℝ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.1 hS₂_sa
  have hS₂_s (x y : H) : ⟪S₂ x, y⟫_ℝ = ⟪x, S₂ y⟫_ℝ := hS₂_symm x y
  have hS₂_sq : S₂ ∘L S₂ = C₂ :=
    CFC.sqrt_mul_sqrt_self C₂ (ContinuousLinearMap.nonneg_iff_isPositive.2 hC₂_pos)
  have hS₂_ker : LinearMap.ker (S₂ : H →ₗ[ℝ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    refine (Submodule.eq_bot_iff _).1 hker₂ x (LinearMap.mem_ker.2 ?_)
    change C₂ x = 0; simp only [← hS₂_sq, ContinuousLinearMap.comp_apply, hx, map_zero]
  have hS₂_dense : DenseRange S₂ := denseRange_of_isSymmetric_ker_eq_bot S₂ hS₂_symm hS₂_ker
  have hID_nonneg (y : H) : 0 ≤ ⟪(1 + D) y, y⟫_ℝ := by
    refine hS₂_dense.induction_on y
      (isClosed_le continuous_const ((1 + D).continuous.inner continuous_id)) fun x ↦ ?_
    have h1 : 0 ≤ ⟪C₁ x, x⟫_ℝ := (isPositive_centeredCovarianceOperator μ₁).re_inner_nonneg_left x
    change 0 ≤ ⟪C₁ x, x⟫_ℝ at h1
    rw [show C₁ x = S₂ ((1 + D) (S₂ x)) from congrArg (fun T : H →L[ℝ] H ↦ T x) hcov_eq,
      hS₂_s ((1 + D) (S₂ x)) x] at h1; exact h1
  have hlam_pos (i : s) : 0 < 1 + δ i := by
    have hbi : (1 + D) (b i) = (1 + δ i) • b i := by
      simp only [add_apply, one_apply_eq_self, hD_apply i, add_smul, one_smul]
    have hge : 0 ≤ 1 + δ i := by
      have h0 := hID_nonneg (b i)
      rwa [hbi, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one] at h0
    refine lt_of_le_of_ne hge fun heq ↦ ?_
    have hbi0 : (1 + D) (b i) = 0 := by rw [hbi, ← heq, zero_smul]
    have hbi_eq0 := (Submodule.eq_bot_iff _).1 hID_ker (b i) (LinearMap.mem_ker.2 hbi0)
    have hn1 := b.orthonormal.1 i; rw [hbi_eq0, norm_zero] at hn1; norm_num at hn1
  have hδ_sum : Summable fun i : s ↦ δ i ^ 2 := (hD_hs.summable_norm_sq_apply b).congr fun i ↦ by
    rw [hD_apply i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, sq_abs]
  by_cases hempty : IsEmpty s
  · have : Subsingleton H := ⟨fun x y ↦ by
      have h0 (z : H) : z = 0 := (b.hasSum_repr z).unique (by simp); rw [h0 x, h0 y]⟩
    exact IsGaussian.ext_centeredCovarianceOperator (hmean₁.trans hmean₂.symm)
      (Subsingleton.elim _ _) ▸ MeasureEquiv.refl μ₁
  · have : Nonempty s := not_isEmpty_iff.1 hempty
    let lam : s → ℝ := fun i ↦ 1 + δ i
    let σ₁ : s → ℝ≥0 := fun i ↦ NNReal.mk (lam i) (hlam_pos i).le
    let P₀ : Measure (s → ℝ) := Measure.infinitePi fun _ : s ↦ gaussianReal 0 1
    let P₁ : Measure (s → ℝ) := Measure.infinitePi fun i : s ↦ gaussianReal 0 (σ₁ i)
    have hP : MeasureEquiv P₁ P₀ :=
      infinitePi_gaussianReal_measureEquiv_of_countable hlam_pos (by simpa [lam] using hδ_sum)
    have hsum_t₀ (t : H) : HasSum (fun i : s ↦ ⟪S₂ t, b i⟫_ℝ ^ 2) ⟪C₂ t, t⟫_ℝ := by
      have hr := (innerSL ℝ (S₂ t)).hasSum (b.hasSum_repr (S₂ t))
      simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply,
        real_inner_comm (S₂ t) (b _), ← sq] at hr
      rwa [show ⟪C₂ t, t⟫_ℝ = ⟪S₂ t, S₂ t⟫_ℝ by
        rw [← hS₂_sq, ContinuousLinearMap.comp_apply, hS₂_s (S₂ t) t]]
    have hsum_t₁ (t : H) : HasSum (fun i : s ↦ (1 + δ i) * ⟪S₂ t, b i⟫_ℝ ^ 2) ⟪C₁ t, t⟫_ℝ := by
      have hID_symm : ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
        isSelfAdjoint_iff_isSymmetric.1 ((isSelfAdjoint_iff_isSymmetric.2 fun _ _ ↦ rfl).add hD_sa)
      have hID_s (x y : H) : ⟪(1 + D) x, y⟫_ℝ = ⟪x, (1 + D) y⟫_ℝ := hID_symm x y
      have hr := (innerSL ℝ ((1 + D) (S₂ t))).hasSum (b.hasSum_repr (S₂ t))
      simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply] at hr
      have hr' : HasSum (fun i : s ↦ (1 + δ i) * ⟪S₂ t, b i⟫_ℝ ^ 2) ⟪(1 + D) (S₂ t), S₂ t⟫_ℝ :=
        hr.congr_fun fun i ↦ by
          have hbi : (1 + D) (b i) = (1 + δ i) • b i := by
            simp only [add_apply, one_apply_eq_self, hD_apply i, add_smul, one_smul]
          rw [real_inner_comm (b i) (S₂ t), hID_s (S₂ t) (b i), hbi, inner_smul_right,
            real_inner_comm (S₂ t) (b i)]; ring
      rwa [show ⟪C₁ t, t⟫_ℝ = ⟪(1 + D) (S₂ t), S₂ t⟫_ℝ by
        rw [show C₁ t = S₂ ((1 + D) (S₂ t)) from congrArg (fun T : H →L[ℝ] H ↦ T t) hcov_eq,
          hS₂_s ((1 + D) (S₂ t)) t]]
    have hchar_id (Θ : (s → ℝ) → H) (hΘ : Measurable Θ)
        (hlim₀ : ∀ t : H, Tendsto (fun F : Finset s ↦
          Complex.exp (-((∑ i ∈ F, ⟪S₂ t, b i⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)) atTop
          (𝓝 (charFun (P₀.map Θ) t)))
        (hlim₁ : ∀ t : H, Tendsto (fun F : Finset s ↦
          Complex.exp (-((∑ i ∈ F, (1 + δ i) * ⟪S₂ t, b i⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)) atTop
          (𝓝 (charFun (P₁.map Θ) t))) : MeasureEquiv μ₁ μ₂ := by
      have hμ₂_eq : P₀.map Θ = μ₂ := isGaussian_eq_of_charFun_hasSum hmean₂ fun t ↦ by
        refine ⟨_, hsum_t₀ t, tendsto_nhds_unique (hlim₀ t) ?_⟩
        rw [show ⟪t, (0 : H)⟫_ℝ = 0 from inner_zero_right t, Complex.ofReal_zero, zero_mul,
          zero_sub, (hsum_t₀ t).tsum_eq]
        simpa [Function.comp_def, neg_div] using ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_neg).div_const 2)).tendsto _).comp
          (hsum_t₀ t)
      have hμ₁_eq : P₁.map Θ = μ₁ := isGaussian_eq_of_charFun_hasSum hmean₁ fun t ↦ by
        refine ⟨_, hsum_t₁ t, tendsto_nhds_unique (hlim₁ t) ?_⟩
        rw [show ⟪t, (0 : H)⟫_ℝ = 0 from inner_zero_right t, Complex.ofReal_zero, zero_mul,
          zero_sub, (hsum_t₁ t).tsum_eq]
        simpa [Function.comp_def, neg_div] using ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_neg).div_const 2)).tendsto _).comp
          (hsum_t₁ t)
      rw [← hμ₁_eq, ← hμ₂_eq]; exact hP.map hΘ
    by_cases hfin : Finite s
    · have : Fintype s := Fintype.ofFinite s
      let Θ : (s → ℝ) → H := fun ω ↦ ∑ i : s, ω i • S₂ (b i)
      refine hchar_id Θ (by fun_prop) (fun t ↦ ?_) (fun t ↦ ?_)
      · rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
        have hcf := integral_cexp_finiteSum_infinitePi_gaussian (fun _ : s ↦ (1 : ℝ≥0)) t
          (fun i ↦ S₂ (b i)) Finset.univ
        simp only [NNReal.coe_one, one_mul] at hcf
        simp_rw [fun i ↦ (hS₂_s t (b i)).symm] at hcf
        exact tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨Finset.univ, fun F hF ↦ by
          rw [Finset.eq_univ_iff_forall.2 fun x ↦ hF (Finset.mem_univ x), ← hcf]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm])⟩)
      · rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
        have hcf := integral_cexp_finiteSum_infinitePi_gaussian σ₁ t (fun i ↦ S₂ (b i)) Finset.univ
        simp only [σ₁, lam, NNReal.coe_mk] at hcf
        simp_rw [fun i ↦ (hS₂_s t (b i)).symm] at hcf
        exact tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨Finset.univ, fun F hF ↦ by
          rw [Finset.eq_univ_iff_forall.2 fun x ↦ hF (Finset.mem_univ x), ← hcf]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm])⟩)
    · have : Infinite s := not_finite_iff_infinite.1 hfin
      have : Encodable s := Encodable.ofCountable s
      have : Denumerable s := Denumerable.ofEncodableOfInfinite s
      let e : ℕ ≃ s := (Denumerable.eqv s).symm
      let S : ℕ → (s → ℝ) → H := fun N ω ↦ ∑ n ∈ Finset.range N, ω (e n) • S₂ (b (e n))
      have hC₂_diag : Summable fun i : s ↦ ‖S₂ (b i)‖ ^ 2 := by
        have htr := summable_norm_inner_apply_of_mem_traceClass
          (centeredCovarianceOperator_mem_traceClass
            ((IsGaussian.hasGaussianLaw_id (μ := μ₂)).memLp_two)) b
        refine htr.congr fun i ↦ ?_
        change ‖⟪b i, C₂ (b i)⟫_ℝ‖ = _
        rw [← hS₂_sq, ContinuousLinearMap.comp_apply, ← hS₂_s (b i) (S₂ (b i)),
          real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
      have hξ₀ (i : s) : MemLp (fun ω : s → ℝ ↦ ω i) 2 P₀ := by
        have hid : MemLp (id : ℝ → ℝ) 2 (P₀.map (Function.eval i)) := by
          rw [Measure.infinitePi_map_eval _ i]; simpa using memLp_id_gaussianReal (2 : ℝ≥0)
        exact (memLp_map_measure_iff aestronglyMeasurable_id
          (measurable_pi_apply i).aemeasurable).1 hid
      have hS_lp (N : ℕ) : MemLp (S N) 2 P₀ := memLp_finsetSum (Finset.range N) fun n _ ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (S₂ (b (e n)))).comp_memLp' (hξ₀ (e n))
      have horth_coord {m n : ℕ} (hmn : m ≠ n) : ∫ ω : s → ℝ, ω (e m) * ω (e n) ∂P₀ = 0 := by
        have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
          (fun _ : s ↦ gaussianReal 0 1)).indepFun (e.injective.ne hmn)
        have hm := hind.integral_mul_eq_mul_integral (hξ₀ (e m)).aestronglyMeasurable
          (hξ₀ (e n)).aestronglyMeasurable
        have h0 (k : s) : ∫ ω : s → ℝ, ω k ∂P₀ = 0 := by
          have h_eq : ∫ ω : s → ℝ, ω k ∂P₀ = ∫ u : ℝ, id u ∂(P₀.map (fun ω : s → ℝ ↦ ω k)) :=
            (integral_map (φ := fun ω : s → ℝ ↦ ω k) (f := id)
              (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id).symm
          rw [h_eq, Measure.infinitePi_map_eval _ k]; simp
        dsimp only [Pi.mul_apply] at hm; rw [hm, h0, zero_mul]
      have hvar_coord (n : ℕ) : ∫ ω : s → ℝ, ω (e n) ^ 2 ∂P₀ = 1 := by
        have h_eq : ∫ ω : s → ℝ, ω (e n) ^ 2 ∂P₀ =
            ∫ u : ℝ, u ^ 2 ∂(P₀.map (fun ω : s → ℝ ↦ ω (e n))) :=
          (integral_map (φ := fun ω : s → ℝ ↦ ω (e n)) (f := fun u : ℝ ↦ u ^ 2)
            (measurable_pi_apply (e n)).aemeasurable
            (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).symm
        rw [h_eq, Measure.infinitePi_map_eval _ (e n)]
        have hv : Var[id; gaussianReal 0 1] = ∫ x, x ^ 2 ∂gaussianReal 0 1 :=
          variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id (by simp)
        rw [← hv]; simp
      have hIco_sq (j k : ℕ) :
          ∫ ω : s → ℝ, ‖∑ n ∈ Finset.Ico j k, ω (e n) • S₂ (b (e n))‖ ^ 2 ∂P₀ =
            ∑ n ∈ Finset.Ico j k, ‖S₂ (b (e n))‖ ^ 2 := by
        have hpt (ω : s → ℝ) : ‖∑ n ∈ Finset.Ico j k, ω (e n) • S₂ (b (e n))‖ ^ 2 =
            ∑ m ∈ Finset.Ico j k, ∑ n ∈ Finset.Ico j k,
              ⟪S₂ (b (e m)), S₂ (b (e n))⟫_ℝ * (ω (e m) * ω (e n)) := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [inner_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
        have hint_term (m n : ℕ) : Integrable
            (fun ω : s → ℝ ↦ ⟪S₂ (b (e m)), S₂ (b (e n))⟫_ℝ * (ω (e m) * ω (e n))) P₀ :=
          ((hξ₀ (e m)).integrable_mul (hξ₀ (e n))).const_mul _
        simp_rw [hpt]
        rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_term m n]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [integral_finsetSum _ fun n _ ↦ hint_term m n,
          Finset.sum_eq_single m (fun n _ hnm ↦ by
            rw [integral_const_mul, horth_coord hnm.symm, mul_zero]) (fun hm' ↦ (hm' hm).elim),
          integral_const_mul]
        simp_rw [← sq]; rw [hvar_coord m, mul_one, real_inner_self_eq_norm_sq]
      let u : ℕ → Lp H 2 P₀ := fun N ↦ (hS_lp N).toLp (S N)
      have hu_cauchy : CauchySeq u := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1
          (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _ |>.1
            (e.summable_iff.2 hC₂_diag).hasSum).cauchySeq (ε ^ 2) (by positivity)
        have hdiff {a b_idx : ℕ} (hab : a ≤ b_idx) :
            ‖u b_idx - u a‖ ^ 2 = ∑ k ∈ Finset.Ico a b_idx, ‖S₂ (b (e k))‖ ^ 2 := by
          rw [← (hS_lp b_idx).toLp_sub (hS_lp a), MemLp.norm_toLp_sq, ← hIco_sq a b_idx]
          exact integral_congr_ae (.of_forall fun ω ↦ by
            simp only [Pi.sub_apply, S, ← Finset.sum_Ico_eq_sub _ hab])
        refine ⟨N₀, fun m hm n hn ↦ ?_⟩
        have hle_symm {a c : ℕ} (hac : a ≤ c) (hd : dist (∑ k ∈ Finset.range c, ‖S₂ (b (e k))‖ ^ 2)
            (∑ k ∈ Finset.range a, ‖S₂ (b (e k))‖ ^ 2) < ε ^ 2) : ‖u c - u a‖ < ε := by
          rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hac,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hdiff hac] at hd
          nlinarith [norm_nonneg (u c - u a)]
        rcases le_total n m with hnm | hmn
        · rw [dist_eq_norm]; exact hle_symm hnm (hN₀ m hm n hn)
        · rw [dist_comm, dist_eq_norm]; exact hle_symm hmn (hN₀ n hn m hm)
      obtain ⟨U_inf, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
      let Θ : (s → ℝ) → H := ⇑U_inf
      have hΘ_meas : Measurable Θ := (Lp.stronglyMeasurable U_inf).measurable
      have htm : TendstoInMeasure P₀ S atTop Θ := by
        refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
        have h0 : Tendsto (fun N : ℕ ↦ eLpNorm (S N - Θ) 2 P₀) atTop (𝓝 0) := by
          simp_rw [show ∀ N, eLpNorm (S N - Θ) 2 P₀ = ‖u N - U_inf‖ₑ from fun N ↦ by
            rw [Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (u N) U_inf, (hS_lp N).coeFn_toLp] with ω h1 h2
            simp only [Θ, Pi.sub_apply]; rw [h1, Pi.sub_apply, h2]]
          exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp (tendsto_sub_nhds_zero_iff.2 hu_lim)
        have hε_pos : (0 : ℝ≥0∞) < ε.toNNReal := ENNReal.coe_pos.2 (Real.toNNReal_pos.2 hε)
        have h0_sq : Tendsto (fun N ↦ eLpNorm (S N - Θ) 2 P₀ ^ 2 / (ε.toNNReal : ℝ≥0∞) ^ 2)
            atTop (𝓝 0) := by
          simpa [sq, ENNReal.zero_div] using ENNReal.Tendsto.div_const
            (ENNReal.Tendsto.mul h0 (by simp) h0 (by simp)) (Or.inr (pow_ne_zero 2 hε_pos.ne'))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_sq
          (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun N ↦ ?_)
        have hmark := mul_meas_ge_le_pow_eLpNorm (p := 2) (f := S N - Θ) P₀
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top ((ε.toNNReal : ℝ≥0∞) ^ (2 : ℝ))
        have hset : {ω | (ε.toNNReal : ℝ≥0∞) ^ (2 : ℝ) ≤ ‖(S N - Θ) ω‖ₑ ^ (2 : ℝ≥0∞).toReal} =
            {ω | ε ≤ ‖S N ω - Θ ω‖} := by
          ext ω; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Set.mem_ofPred_eq, Pi.sub_apply,
            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            show ((ε.toNNReal : ℝ≥0∞) ^ 2) = ENNReal.ofReal (ε ^ 2) by
              rw [ENNReal.ofReal_pow hε.le]; rfl, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
          exact ⟨fun h ↦ by nlinarith [norm_nonneg (S N ω - Θ ω)],
            fun h ↦ by nlinarith [norm_nonneg (S N ω - Θ ω)]⟩
        rw [hset] at hmark; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hmark
        exact (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero 2 hε_pos.ne'))
          (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))).2 (by simpa [mul_comm] using hmark)
      obtain ⟨φ, hφ_mono, hφ_ae₀⟩ := htm.exists_seq_tendsto_ae
      have hφ_ae₁ : ∀ᵐ ω ∂P₁, Tendsto (fun k ↦ S (φ k) ω) atTop (𝓝 (Θ ω)) := hP.1 hφ_ae₀
      have hchar_eq_of_hasSum (γ : s → Measure ℝ) [∀ i, IsProbabilityMeasure (γ i)] (σ : s → ℝ≥0)
          (hγ_eq : ∀ i, γ i = gaussianReal 0 (σ i))
          (hφ_ae : ∀ᵐ ω ∂(Measure.infinitePi γ), Tendsto (fun k ↦ S (φ k) ω) atTop (𝓝 (Θ ω)))
          (t : H) (L : ℝ) (hsum_L : HasSum (fun i : s ↦ (σ i : ℝ) * ⟪S₂ t, b i⟫_ℝ ^ 2) L) :
          charFun ((Measure.infinitePi γ).map Θ) t =
            Complex.exp (⟪t, (0 : H)⟫_ℝ * Complex.I - (L : ℂ) / 2) := by
        let _ : DecidableEq s := Classical.decEq s; let P := Measure.infinitePi γ
        have hchar_eq : charFun (P.map Θ) t =
            ∫ ω, Complex.exp ((⟪t, Θ ω⟫_ℝ : ℂ) * Complex.I) ∂P := by
          rw [charFun_apply, integral_map hΘ_meas.aemeasurable (by fun_prop)]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm])
        have hdct : Tendsto (fun k : ℕ ↦
            ∫ ω, Complex.exp ((⟪t, S (φ k) ω⟫_ℝ : ℂ) * Complex.I) ∂P) atTop
            (𝓝 (charFun (P.map Θ) t)) := by
          rw [hchar_eq]; refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun k ↦ (by fun_prop : Measurable fun ω ↦
              Complex.exp ((⟪t, S (φ k) ω⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable)
            (integrable_const _) (fun k ↦ ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
            ?_
          filter_upwards [hφ_ae] with ω hω
          exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)).mul continuous_const)).tendsto _).comp hω
        have hcf_eval (k : ℕ) :
            ∫ ω, Complex.exp ((⟪t, S (φ k) ω⟫_ℝ : ℂ) * Complex.I) ∂P =
              Complex.exp (-((∑ n ∈ Finset.range (φ k),
                (σ (e n) : ℝ) * ⟪S₂ t, b (e n)⟫_ℝ ^ 2 : ℝ) : ℂ) / 2) := by
          have hP_eq : P = Measure.infinitePi fun i : s ↦ gaussianReal 0 (σ i) := by
            have hfun : γ = fun i ↦ gaussianReal 0 (σ i) := funext hγ_eq; dsimp only [P]; rw [hfun]
          simp_rw [show ∀ ω : s → ℝ,
            S (φ k) ω = ∑ i ∈ (Finset.range (φ k)).image e, ω i • S₂ (b i) from fun ω ↦
              by dsimp only [S]; rw [Finset.sum_image (fun a _ b' _ hab ↦ e.injective hab)]]
          rw [hP_eq, integral_cexp_finiteSum_infinitePi_gaussian]
          congr 4; rw [Finset.sum_image (fun a _ b' _ hab ↦ e.injective hab)]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [(hS₂_s t (b (e n))).symm]
        have hsum_e : HasSum (fun n : ℕ ↦ (σ (e n) : ℝ) * ⟪S₂ t, b (e n)⟫_ℝ ^ 2) L :=
          e.hasSum_iff.2 hsum_L
        have hsum_nat : Tendsto
            (fun k : ℕ ↦ ∑ n ∈ Finset.range (φ k), (σ (e n) : ℝ) * ⟪S₂ t, b (e n)⟫_ℝ ^ 2)
            atTop (𝓝 L) :=
          ((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (σ (e n)).coe_nonneg
            (sq_nonneg _)) L).1 hsum_e).comp hφ_mono.tendsto_atTop
        have hlim2 : Tendsto (fun k : ℕ ↦ Complex.exp (-((∑ n ∈ Finset.range (φ k),
            (σ (e n) : ℝ) * ⟪S₂ t, b (e n)⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)) atTop
            (𝓝 (Complex.exp (⟪t, (0 : H)⟫_ℝ * Complex.I - (L : ℂ) / 2))) := by
          rw [show ⟪t, (0 : H)⟫_ℝ = 0 from inner_zero_right t, Complex.ofReal_zero, zero_mul,
            zero_sub]
          simpa [Function.comp_def, neg_div] using ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_neg).div_const 2)).tendsto _).comp hsum_nat
        simp_rw [hcf_eval] at hdct; exact tendsto_nhds_unique hdct hlim2
      have hμ₂_eq : P₀.map Θ = μ₂ := isGaussian_eq_of_charFun_hasSum hmean₂ fun t ↦
        ⟨_, hsum_t₀ t, hchar_eq_of_hasSum _ (fun _ ↦ 1) (fun _ ↦ rfl) hφ_ae₀ t _
          ((hsum_t₀ t).tsum_eq ▸ (hsum_t₀ t).congr_fun fun i ↦ by simp)⟩
      have hμ₁_eq : P₁.map Θ = μ₁ := isGaussian_eq_of_charFun_hasSum hmean₁ fun t ↦
        ⟨_, hsum_t₁ t, hchar_eq_of_hasSum _ σ₁ (fun _ ↦ rfl) hφ_ae₁ t _
          ((hsum_t₁ t).tsum_eq ▸ hsum_t₁ t)⟩
      rw [← hμ₁_eq, ← hμ₂_eq]; exact hP.map hΘ_meas

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private def exists_simultaneous_diag_step (C₁ S₂ : H →L[ℝ] H)
    (hC₁_symm : (C₁ : H →ₗ[ℝ] H).IsSymmetric) (hC₁_pos : ∀ w : H, w ≠ 0 → 0 < ⟪C₁ w, w⟫_ℝ)
    (hS₂_ker : LinearMap.ker (S₂ : H →ₗ[ℝ] H) = ⊥)
    (b : HilbertBasis ℕ ℝ H) (N : ℕ) :
    Σ' (lam : Fin N → ℝ) (w e : Fin N → H),
      (∀ r, 0 < lam r) ∧ (∀ r, e r = S₂ (w r)) ∧
      (∀ r s, ⟪e r, e s⟫_ℝ = if r = s then 1 else 0) ∧
      (∀ r s, ⟪C₁ (w r), w s⟫_ℝ = if r = s then lam r else 0) ∧
      (∀ j < N, b j = ∑ r : Fin N, ⟪e r, S₂ (b j)⟫_ℝ • w r) := by
  let V := EuclideanSpace ℝ (Fin N)
  have hC₁_s (x y : H) : ⟪C₁ x, y⟫_ℝ = ⟪x, C₁ y⟫_ℝ := hC₁_symm x y
  let L : V →ₗ[ℝ] H :=
    { toFun := fun x ↦ ∑ r : Fin N, x.ofLp r • b r.val
      map_add' := fun x y ↦ (Finset.sum_congr rfl fun r _ ↦
        add_smul (x.ofLp r) (y.ofLp r) (b r.val)).trans Finset.sum_add_distrib
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (smul_smul c (x.ofLp r) (b r.val)).symm }
  have hL_apply (x : V) : L x = ∑ r : Fin N, x.ofLp r • b r.val := rfl
  let ι_N : V →L[ℝ] H := ((S₂ : H →ₗ[ℝ] H).comp L).toContinuousLinearMap
  have hι_inj : ∀ x : V, ι_N x = 0 → x = 0 := fun x hx ↦ by
    have hLx : L x = 0 := (Submodule.eq_bot_iff _).1 hS₂_ker (L x) (LinearMap.mem_ker.2 hx)
    ext r; have hr := congrArg (fun z : H ↦ ⟪b r.val, z⟫_ℝ) hLx
    rw [hL_apply, inner_sum, inner_zero_right, Finset.sum_eq_single r (fun s _ hsr ↦ by
        rw [inner_smul_right, b.orthonormal.2 (Fin.val_ne_of_ne hsr.symm), mul_zero])
        (fun hr' ↦ (hr' (Finset.mem_univ r)).elim),
      inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 r.val] at hr
    simp only [one_pow, mul_one, PiLp.zero_apply] at hr ⊢; exact hr
  let G₁ : V →L[ℝ] V :=
    { toFun := fun x ↦ WithLp.toLp 2 fun s : Fin N ↦ ⟪C₁ (L x), b s.val⟫_ℝ
      map_add' := fun x y ↦ by ext s; simp [map_add, inner_add_left]; rfl
      map_smul' := fun c x ↦ by ext s; simp [map_smul, inner_smul_left]; rfl }
  let G₂ : V →L[ℝ] V :=
    { toFun := fun x ↦ WithLp.toLp 2 fun s : Fin N ↦ ⟪ι_N x, S₂ (b s.val)⟫_ℝ
      map_add' := fun x y ↦ by ext s; simp [map_add, inner_add_left]; rfl
      map_smul' := fun c x ↦ by ext s; simp [map_smul, inner_smul_left]; rfl }
  have hG₁_inner (x y : V) : ⟪G₁ x, y⟫_ℝ = ⟪C₁ (L x), L y⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [G₁, hL_apply y, inner_sum, inner_smul_right]
  have hG₂_inner (x y : V) : ⟪G₂ x, y⟫_ℝ = ⟪ι_N x, ι_N y⟫_ℝ := by
    have hιy : ι_N y = ∑ s : Fin N, y.ofLp s • S₂ (b s.val) := by
      change S₂ (L y) = _; rw [hL_apply, map_sum]; simp [map_smul]
    rw [PiLp.inner_apply]; simp [G₂, hιy, inner_sum, inner_smul_right]
  have hG₂_pos : G₂.IsPositive := (ContinuousLinearMap.isPositive_iff G₂).2
    ⟨fun x y ↦ by
      change ⟪G₂ x, y⟫_ℝ = ⟪x, G₂ y⟫_ℝ
      rw [hG₂_inner, real_inner_comm, ← hG₂_inner, real_inner_comm], fun x ↦ by simp [hG₂_inner]⟩
  let R₂ : V →L[ℝ] V := CFC.sqrt G₂
  have hR₂_symm : (R₂ : V →ₗ[ℝ] V).IsSymmetric := isSelfAdjoint_iff_isSymmetric.1
    (ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg G₂)).isSelfAdjoint
  have hR₂_s (x y : V) : ⟪R₂ x, y⟫_ℝ = ⟪x, R₂ y⟫_ℝ := hR₂_symm x y
  have hR₂_sq : R₂ ∘L R₂ = G₂ :=
    CFC.sqrt_mul_sqrt_self G₂ (ContinuousLinearMap.nonneg_iff_isPositive.2 hG₂_pos)
  have hR₂_bi : Function.Bijective (R₂ : V →ₗ[ℝ] V) := by
    have hinj : Function.Injective (R₂ : V →ₗ[ℝ] V) := fun x y hxy ↦ by
      change R₂ x = R₂ y at hxy; have h0 : R₂ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hG0 : ⟪ι_N (x - y), ι_N (x - y)⟫_ℝ = 0 := by
        rw [← hG₂_inner, ← hR₂_sq, ContinuousLinearMap.comp_apply, h0, map_zero, inner_zero_left]
      exact sub_eq_zero.1 <| hι_inj (x - y) <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
        by rwa [← real_inner_self_eq_norm_sq]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨hR₂_inv_r, hR₂_inv_l, hR₂_inv_symm⟩ := symm_isSymmetric_of_bijective R₂ hR₂_symm hR₂_bi
  let R₂_inv : V →L[ℝ] V :=
    (LinearEquiv.ofBijective (R₂ : V →ₗ[ℝ] V) hR₂_bi).symm.toContinuousLinearMap
  have hinv_symm (x y : V) : ⟪R₂_inv x, y⟫_ℝ = ⟪x, R₂_inv y⟫_ℝ := hR₂_inv_symm x y
  have hRRi (z : V) : R₂ (R₂_inv z) = z := by
    rw [← ContinuousLinearMap.comp_apply, hR₂_inv_r, one_apply_eq_self]
  let M : V →L[ℝ] V := R₂_inv ∘L G₁ ∘L R₂_inv
  have hM_symm : (M : V →ₗ[ℝ] V).IsSymmetric := fun x y ↦ by
    calc ⟪R₂_inv (G₁ (R₂_inv x)), y⟫_ℝ = ⟪G₁ (R₂_inv x), R₂_inv y⟫_ℝ := hinv_symm _ _
      _ = ⟪C₁ (L (R₂_inv x)), L (R₂_inv y)⟫_ℝ := hG₁_inner _ _
      _ = ⟪C₁ (L (R₂_inv y)), L (R₂_inv x)⟫_ℝ := by rw [hC₁_s, real_inner_comm]
      _ = ⟪G₁ (R₂_inv y), R₂_inv x⟫_ℝ := (hG₁_inner _ _).symm
      _ = ⟪x, R₂_inv (G₁ (R₂_inv y))⟫_ℝ := by rw [real_inner_comm]; exact hinv_symm _ _
  have hdim : Module.finrank ℝ V = N := by simp [V]
  let u := hM_symm.eigenvectorBasis hdim; let lam := hM_symm.eigenvalues hdim
  let w : Fin N → H := fun r ↦ L (R₂_inv (u r)); let e : Fin N → H := fun r ↦ ι_N (R₂_inv (u r))
  have he_orth (r s : Fin N) : ⟪e r, e s⟫_ℝ = if r = s then 1 else 0 := by
    dsimp only [e]; rw [← hG₂_inner, ← hR₂_sq, ContinuousLinearMap.comp_apply, hRRi,
      hR₂_s (u r) (R₂_inv (u s)), hRRi]
    by_cases hrs : r = s <;> simp [hrs, u.orthonormal.1]
  have hC₁_w (r s : Fin N) : ⟪C₁ (w r), w s⟫_ℝ = if r = s then lam r else 0 := by
    dsimp only [w]; rw [← hG₁_inner, ← hinv_symm (G₁ (R₂_inv (u r))) (u s)]
    change ⟪M (u r), u s⟫_ℝ = _
    rw [show M (u r) = lam r • u r from hM_symm.apply_eigenvectorBasis hdim r,
      inner_smul_left, RCLike.conj_to_real]
    by_cases hrs : r = s <;> simp [hrs, u.orthonormal.1]
  have hlam_pos (r : Fin N) : 0 < lam r := by
    have h0 := hC₁_w r r; simp only [↓reduceIte] at h0; rw [← h0]
    refine hC₁_pos (w r) fun hw0 ↦ ?_
    have he0 : e r = 0 := by change S₂ (w r) = 0; rw [hw0, map_zero]
    have h1 := he_orth r r; simp [he0] at h1
  have hspan (j : ℕ) (hj : j < N) : b j = ∑ r : Fin N, ⟪e r, S₂ (b j)⟫_ℝ • w r := by
    let x₀ : V := WithLp.toLp 2 (Pi.single (⟨j, hj⟩ : Fin N) (1 : ℝ))
    have hLx₀ : L x₀ = b j := by
      rw [hL_apply, Finset.sum_eq_single ⟨j, hj⟩ (fun s _ hne ↦ by simp [x₀, hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [x₀]
    have hx₀_decomp : x₀ = ∑ r : Fin N, ⟪e r, S₂ (b j)⟫_ℝ • R₂_inv (u r) := by
      have h1 := congrArg R₂_inv (u.sum_repr (R₂ x₀)).symm
      rw [← ContinuousLinearMap.comp_apply, hR₂_inv_l, one_apply_eq_self, map_sum] at h1
      rw [h1]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [map_smul]; congr 1
      rw [u.repr_apply_apply]; dsimp only [e]; rw [← hLx₀]
      change ⟪u r, R₂ x₀⟫_ℝ = ⟪ι_N (R₂_inv (u r)), ι_N x₀⟫_ℝ
      rw [← hG₂_inner, ← hR₂_sq, ContinuousLinearMap.comp_apply, hR₂_s, hRRi]
    calc b j = L x₀ := hLx₀.symm
      _ = ∑ r : Fin N, ⟪e r, S₂ (b j)⟫_ℝ • w r := by
          conv_lhs => rw [hx₀_decomp, map_sum]; simp [w]
  exact ⟨lam, w, e, hlam_pos, fun _ ↦ rfl, he_orth, hC₁_w, hspan⟩

omit [CompleteSpace H] [SecondCountableTopology H] in
private lemma isGaussian_mutuallySingular_of_hellinger_prod_le {μ₁ μ₂ : Measure H}
    (lam_N : ∀ N, Fin N → ℝ) (hlam_N : ∀ N r, 0 < lam_N N r)
    (w_N : ∀ N, Fin N → H)
    (hmap₁ : ∀ N, μ₁.map (ContinuousLinearMap.pi fun r : Fin N ↦ innerSL ℝ (w_N N r)) =
      Measure.pi fun r : Fin N ↦ gaussianReal 0 (NNReal.mk (lam_N N r) (hlam_N N r).le))
    (hmap₂ : ∀ N, μ₂.map (ContinuousLinearMap.pi fun r : Fin N ↦ innerSL ℝ (w_N N r)) =
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
    (hex : ∀ k : ℕ, ∃ N : ℕ,
      ∏ r : Fin N, hellingerAffinity (gaussianReal 0 (NNReal.mk (lam_N N r) (hlam_N N r).le))
        (gaussianReal 0 1) ≤ ((4 : ℝ)⁻¹) ^ k) :
    μ₁ ⟂ₘ μ₂ := by
  choose N hN using hex
  have hcont_lr (l : ℝ) : Continuous (gaussianLikelihoodRatio l) := by
    rw [show gaussianLikelihoodRatio l =
      fun x ↦ (√l)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (l⁻¹ - 1) * x ^ 2) from
        funext (gaussianLikelihoodRatio_def l)]
    fun_prop
  have hint_sqrt {l : ℝ} (hl : 0 < l) :
      Integrable (fun x ↦ √(gaussianLikelihoodRatio l x)) (gaussianReal 0 1) := by
    have hlr : Integrable (gaussianLikelihoodRatio l) (gaussianReal 0 1) := by
      refine ⟨(hcont_lr l).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ (gaussianLikelihoodRatio_pos hl x).le),
        ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← gaussianReal_zero_eq_withDensity_gaussianReal_one hl]; simp
    refine ((integrable_const (1 : ℝ)).add hlr).mono'
      (hcont_lr l).sqrt.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hp := (gaussianLikelihoodRatio_pos hl x).le
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg (gaussianLikelihoodRatio l x), Real.sq_sqrt hp]
  let Φ_N (M : ℕ) : H →L[ℝ] (Fin M → ℝ) :=
    ContinuousLinearMap.pi fun r : Fin M ↦ innerSL ℝ (w_N M r)
  let Z : ℕ → H → ℝ := fun k z ↦
    ∏ r : Fin (N k), √(gaussianLikelihoodRatio (lam_N (N k) r) (Φ_N (N k) z r))
  let A : ℕ → Set H := fun k ↦ {z : H | ((2 : ℝ)⁻¹) ^ k ≤ Z k z}
  have hZ_cont (k : ℕ) : Continuous (Z k) := continuous_finsetProd Finset.univ fun r _ ↦
    (hcont_lr _).sqrt.comp ((continuous_apply r).comp (Φ_N (N k)).continuous)
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    (isClosed_le continuous_const (hZ_cont k)).measurableSet
  have hμ₂_A (k : ℕ) : μ₂ (A k) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) := by
    let f_fin : (Fin (N k) → ℝ) → ℝ := fun y ↦
      ∏ r : Fin (N k), √(gaussianLikelihoodRatio (lam_N (N k) r) (y r))
    have hf_cont : Continuous f_fin := continuous_finsetProd Finset.univ fun r _ ↦
      (hcont_lr _).sqrt.comp (continuous_apply r)
    have hmap2_pi : μ₂.map (Φ_N (N k)) = Measure.infinitePi fun _ : Fin (N k) ↦ gaussianReal 0 1 :=
      (hmap₂ (N k)).trans (Measure.infinitePi_eq_pi _).symm
    have hint_Z : Integrable (Z k) μ₂ :=
      (integrable_map_measure hf_cont.aestronglyMeasurable
        (Φ_N (N k)).continuous.measurable.aemeasurable).1 <| hmap2_pi ▸
          integrable_finset_prod_infinitePi _ (fun r ↦ (hcont_lr _).sqrt.measurable)
            (fun r ↦ hint_sqrt (hlam_N (N k) r)) Finset.univ
    have hint_le : ∫ z, Z k z ∂μ₂ ≤ ((4 : ℝ)⁻¹) ^ k := by
      change ∫ z, f_fin (Φ_N (N k) z) ∂μ₂ ≤ _
      rw [← integral_map (Φ_N (N k)).continuous.measurable.aemeasurable
          hf_cont.aestronglyMeasurable,
        hmap2_pi, integral_finset_prod_infinitePi _ (fun r ↦ (hcont_lr _).sqrt.measurable)
          (fun r ↦ hint_sqrt (hlam_N (N k) r)) Finset.univ]
      refine (Finset.prod_congr rfl fun r _ ↦ ?_).le.trans (hN k)
      rw [integral_sqrt_gaussianLikelihoodRatio (hlam_N (N k) r),
        hellingerAffinity_gaussianReal_zero_one (hlam_N (N k) r)]
    have hZ_nn (z : H) : 0 ≤ Z k z := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ₂)
      (ENNReal.continuous_ofReal.measurable.comp (hZ_cont k).measurable).aemeasurable
      (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k))
    have hset : {z : H | ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) ≤ ENNReal.ofReal (Z k z)} = A k := by
      ext z; simp only [A, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (hZ_nn z)]
    dsimp only [Function.comp_apply] at hmarkov
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ hZ_nn)] at hmarkov
    rw [← ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k)).ne' ENNReal.ofReal_ne_top]
    exact (hmarkov.trans (ENNReal.ofReal_le_ofReal hint_le)).trans_eq <| by
      rw [← ENNReal.ofReal_mul (by positivity),
        show ((2 : ℝ)⁻¹) ^ k * ((2 : ℝ)⁻¹) ^ k = ((4 : ℝ)⁻¹) ^ k by rw [← mul_pow]; norm_num]
  have hμ₁_Ac (k : ℕ) : μ₁ (A k)ᶜ ≤ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k) := by
    let B : Set (Fin (N k) → ℝ) :=
      {y | ∏ r : Fin (N k), gaussianLikelihoodRatio (lam_N (N k) r) (y r) < ((4 : ℝ)⁻¹) ^ k}
    have hB_meas : MeasurableSet B := (isOpen_lt (continuous_finsetProd Finset.univ
      fun r _ ↦ (hcont_lr _).comp (continuous_apply r)) continuous_const).measurableSet
    have hsub : (A k)ᶜ ⊆ Φ_N (N k) ⁻¹' B := fun z hz ↦ by
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      have hsq : Z k z ^ 2 < (((2 : ℝ)⁻¹) ^ k) ^ 2 :=
        pow_lt_pow_left₀ hz (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by decide)
      rw [show Z k z ^ 2 = ∏ r : Fin (N k), gaussianLikelihoodRatio (lam_N (N k) r) (Φ_N (N k) z r)
          by dsimp [Z]; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun r _ ↦
            Real.sq_sqrt (gaussianLikelihoodRatio_pos (hlam_N (N k) r) _).le,
        show (((2 : ℝ)⁻¹) ^ k) ^ 2 = ((4 : ℝ)⁻¹) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        at hsq
      exact hsq
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply (Φ_N (N k)).continuous.measurable hB_meas, hmap₁ (N k)]
    have hpi_dens : (Measure.pi fun r : Fin (N k) ↦
          gaussianReal 0 (NNReal.mk (lam_N (N k) r) (hlam_N (N k) r).le)) =
        (Measure.pi fun _ : Fin (N k) ↦ gaussianReal 0 1).withDensity (fun y ↦
          ENNReal.ofReal (∏ r : Fin (N k), gaussianLikelihoodRatio (lam_N (N k) r) (y r))) := by
      rw [show (fun r : Fin (N k) ↦
            gaussianReal 0 (NNReal.mk (lam_N (N k) r) (hlam_N (N k) r).le)) = fun r ↦
            (gaussianReal 0 1).withDensity (fun u ↦
              ENNReal.ofReal (gaussianLikelihoodRatio (lam_N (N k) r) u)) from
          funext fun r ↦ gaussianReal_zero_eq_withDensity_gaussianReal_one (hlam_N (N k) r),
        TauCeti.pi_withDensity _ (fun r ↦ (measurable_gaussianLikelihoodRatio _).ennreal_ofReal)]
      exact withDensity_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [ENNReal.ofReal_prod_of_nonneg fun r _ ↦
          (gaussianLikelihoodRatio_pos (hlam_N (N k) r) _).le])
    rw [hpi_dens, withDensity_apply _ hB_meas]
    calc ∫⁻ y in B,
          ENNReal.ofReal (∏ r : Fin (N k), gaussianLikelihoodRatio (lam_N (N k) r) (y r))
          ∂(Measure.pi fun _ : Fin (N k) ↦ gaussianReal 0 1)
        ≤ ∫⁻ _ in B, ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k)
          ∂(Measure.pi fun _ : Fin (N k) ↦ gaussianReal 0 1) :=
          setLIntegral_mono' hB_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (le_of_lt hy)
      _ ≤ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k) := by
          rw [setLIntegral_const]
          exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
  let S : Set H := ⋂ M : ℕ, ⋃ k : ℕ, A (M + k)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun k ↦ hA_meas (M + k)
  have hμ₂_S : μ₂ S = 0 := by
    rw [← nonpos_iff_eq_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have hlim : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ M)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine (measure_mono (Set.iInter_subset _ M)).trans ((measure_iUnion_le _).trans ?_)
    have hsum_k : Summable fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (M + k) :=
      ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).mul_left (((2 : ℝ)⁻¹) ^ M)).congr fun k ↦ by ring
    have htsum_real : (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (M + k)) = 2 * ((2 : ℝ)⁻¹) ^ M := by
      simp_rw [pow_add]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact ((tsum_le_tsum fun k ↦ hμ₂_A (M + k)).trans_eq <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_k, htsum_real]).trans
      (hM M le_rfl).le
  have hμ₁_Sc : μ₁ Sᶜ = 0 := by
    rw [show Sᶜ = ⋃ M : ℕ, ⋂ k : ℕ, (A (M + k))ᶜ by simp [S, Set.compl_iInter, Set.compl_iUnion]]
    refine measure_iUnion_null fun M ↦ ?_
    rw [← nonpos_iff_eq_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ (M + k))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      simp_rw [pow_add]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (((4 : ℝ)⁻¹) ^ M)
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    exact (measure_mono (Set.iInter_subset _ k)).trans ((hμ₁_Ac (M + k)).trans (hk k le_rfl).le)
  exact ⟨Sᶜ, hS_meas.compl, hμ₁_Sc, by rwa [compl_compl]⟩

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma exists_hilbertSchmidt_of_bounded_diag (C₁ S₂ : H →L[ℝ] H)
    (hS₂_symm : (S₂ : H →ₗ[ℝ] H).IsSymmetric) (hS₂_ker : LinearMap.ker (S₂ : H →ₗ[ℝ] H) = ⊥)
    (b : HilbertBasis ℕ ℝ H) (lam_N : ∀ N, Fin N → ℝ) (w_N e_N : ∀ N, Fin N → H)
    (he_def : ∀ N r, e_N N r = S₂ (w_N N r))
    (he_orth : ∀ N r s, ⟪e_N N r, e_N N s⟫_ℝ = if r = s then 1 else 0)
    (hC₁_w : ∀ N r s, ⟪C₁ (w_N N r), w_N N s⟫_ℝ = if r = s then lam_N N r else 0)
    (hspan_N : ∀ N j, j < N → b j = ∑ r : Fin N, ⟪e_N N r, S₂ (b j)⟫_ℝ • w_N N r)
    (B : ℝ) (hB : ∀ N, ∑ r : Fin N, (lam_N N r - 1) ^ 2 ≤ B)
    (c : ℝ) (hc_pos : 0 < c) (hc : ∀ N r, c ≤ lam_N N r) :
    ∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
      LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧ C₁ = S₂ ∘L (1 + D) ∘L S₂ := by
  have hS₂_s (x y : H) : ⟪S₂ x, y⟫_ℝ = ⟪x, S₂ y⟫_ℝ := hS₂_symm x y
  have hB_nn : 0 ≤ B := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hB 0)
  have he_norm (N : ℕ) (r : Fin N) : ‖e_N N r‖ = 1 := by
    have h1 := he_orth N r r; simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (e_N N r)]
  let D_N (N : ℕ) : H →L[ℝ] H :=
    ∑ r : Fin N, (lam_N N r - 1) • (innerSL ℝ (e_N N r)).smulRight (e_N N r)
  have hDN_apply (N : ℕ) (y : H) :
      D_N N y = ∑ r : Fin N, ((lam_N N r - 1) * ⟪e_N N r, y⟫_ℝ) • e_N N r := by
    simp [D_N, sum_apply, smul_smul]
  have hDN_symm (N : ℕ) : (D_N N : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
    simp only [ContinuousLinearMap.coe_coe, hDN_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [real_inner_comm (e_N N r) x, real_inner_comm y]; ring
  have hDN_norm_sq (N : ℕ) (y : H) :
      ‖D_N N y‖ ^ 2 = ∑ r : Fin N, (lam_N N r - 1) ^ 2 * ⟪e_N N r, y⟫_ℝ ^ 2 := by
    rw [hDN_apply, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)]
    · exact Finset.sum_congr rfl fun r _ ↦ by
        rw [norm_smul, he_norm N r, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
    · intro r _ s _ hrs; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        he_orth N r s, ite_eq_right hrs, mul_zero, mul_zero]
  have hDN_hasSum (N : ℕ) : HasSum (fun j : ℕ ↦ ‖D_N N (b j)‖ ^ 2)
      (∑ r : Fin N, (lam_N N r - 1) ^ 2) := by
    simp_rw [hDN_norm_sq N]; refine hasSum_sum fun r _ ↦ ?_
    have hr := (innerSL ℝ (e_N N r)).hasSum (b.hasSum_repr (e_N N r))
    simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply,
      real_inner_comm (e_N N r) (b _), ← sq] at hr
    have hn1 : ⟪e_N N r, e_N N r⟫_ℝ = 1 := by simpa using he_orth N r r
    rw [hn1] at hr; simpa using hr.mul_left ((lam_N N r - 1) ^ 2)
  have hDN_opNorm (N : ℕ) : ‖D_N N‖ ≤ √B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun y ↦ ?_
    have hle : ‖D_N N y‖ ^ 2 ≤ B * ‖y‖ ^ 2 := by
      rw [hDN_norm_sq N y]
      calc ∑ r : Fin N, (lam_N N r - 1) ^ 2 * ⟪e_N N r, y⟫_ℝ ^ 2
          ≤ ∑ r : Fin N, (lam_N N r - 1) ^ 2 * ‖y‖ ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (by
              calc ⟪e_N N r, y⟫_ℝ ^ 2 ≤ (‖e_N N r‖ * ‖y‖) ^ 2 :=
                    sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
                _ = ‖y‖ ^ 2 := by rw [he_norm N r, one_mul]) (sq_nonneg _)
        _ = (∑ r : Fin N, (lam_N N r - 1) ^ 2) * ‖y‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ B * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (hB N) (sq_nonneg _)
    nlinarith [norm_nonneg (D_N N y), mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg y),
      mul_pow (√B) ‖y‖, Real.sq_sqrt hB_nn]
  have hentry_mem (N : ℕ) (p : ℕ × ℕ) : ⟪D_N N (b p.2), b p.1⟫_ℝ ∈ Set.Icc (-√B) (√B) := by
    rw [Set.mem_Icc, ← abs_le]
    calc |⟪D_N N (b p.2), b p.1⟫_ℝ| ≤ ‖D_N N (b p.2)‖ * ‖b p.1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖D_N N‖ * ‖b p.2‖ * ‖b p.1‖ :=
          mul_le_mul_of_nonneg_right ((D_N N).le_opNorm (b p.2)) (norm_nonneg _)
      _ ≤ √B := by
        rw [b.orthonormal.1 p.1, b.orthonormal.1 p.2, mul_one, mul_one]; exact hDN_opNorm N
  obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq
    (x := fun N p ↦ ⟪D_N N (b p.2), b p.1⟫_ℝ) fun N p _ ↦ hentry_mem N p
  have ha_entry (i j : ℕ) : Tendsto (fun m : ℕ ↦ ⟪D_N (φ m) (b j), b i⟫_ℝ) atTop (𝓝 (a (i, j))) :=
    (continuous_apply (i, j)).tendsto a |>.comp hφ_lim
  have ha_fin_sum (M : ℕ) : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, a (i, j) ^ 2) ≤ B := by
    have hlim : Tendsto (fun m : ℕ ↦
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ⟪D_N (φ m) (b j), b i⟫_ℝ ^ 2)
        atTop (𝓝 (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, a (i, j) ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (ha_entry i j).pow 2
    refine le_of_tendsto' hlim fun m ↦ ?_
    have hparseval (j : ℕ) :
        HasSum (fun i : ℕ ↦ ⟪D_N (φ m) (b j), b i⟫_ℝ ^ 2) (‖D_N (φ m) (b j)‖ ^ 2) := by
      have hr := (innerSL ℝ (D_N (φ m) (b j))).hasSum (b.hasSum_repr (D_N (φ m) (b j)))
      simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply,
        real_inner_comm (D_N (φ m) (b j)) (b _), ← sq] at hr
      rwa [real_inner_self_eq_norm_sq] at hr
    rw [Finset.sum_comm]
    calc ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M, ⟪D_N (φ m) (b j), b i⟫_ℝ ^ 2
        ≤ ∑ j ∈ Finset.range M, ‖D_N (φ m) (b j)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          (hparseval j).tsum_eq ▸ (hparseval j).summable.sum_le_tsum (Finset.range M)
            fun _ _ ↦ sq_nonneg _
      _ ≤ ∑' j : ℕ, ‖D_N (φ m) (b j)‖ ^ 2 :=
          (hDN_hasSum (φ m)).summable.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _
      _ ≤ B := (hDN_hasSum (φ m)).tsum_eq.trans_le (hB (φ m))
  have ha_sub_le (s : Finset ℕ) (M : ℕ) :
      (∑ i ∈ s, ∑ j ∈ Finset.range M, a (i, j) ^ 2) ≤ B := by
    let K₀ := max (s.sup id + 1) M
    have hsK : s ⊆ Finset.range K₀ := fun i hi ↦ Finset.mem_range.2
      (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_left _ _))
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsK fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _).trans (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_right _ _)) fun _ _ _ ↦ sq_nonneg _)).trans (ha_fin_sum K₀)
  have ha_col_mem (j : ℕ) : Memℓp (fun i : ℕ ↦ a (i, j)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine summable_of_sum_range_le (c := B) (fun _ ↦ sq_nonneg _) fun M ↦ ?_
    exact (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j' ↦ a (i, j') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self j))).trans
      (ha_sub_le (Finset.range M) (j + 1))
  let col (j : ℕ) : ℓ^2(ℕ, ℝ) := ⟨fun i ↦ a (i, j), ha_col_mem j⟩
  have hcol_sum : Summable fun j : ℕ ↦ ‖col j‖ ^ 2 := by
    refine summable_of_sum_range_le (c := B) (fun _ ↦ sq_nonneg _) fun M ↦ ?_
    have hnorm_col (j : ℕ) : ‖col j‖ ^ 2 = ∑' i : ℕ, a (i, j) ^ 2 := by
      have hs := lp.hasSum_norm (p := 2) (by norm_num) (col j)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hs
      exact hs.tsum_eq.symm
    have hcol_s (j : ℕ) : Summable fun i : ℕ ↦ a (i, j) ^ 2 := by
      simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num)).1 (ha_col_mem j)
    simp_rw [hnorm_col]; rw [← Summable.tsum_finsetSum fun j _ ↦ hcol_s j]
    exact Summable.tsum_le_of_sum_le (summable_sum fun j _ ↦ hcol_s j) fun s ↦ ha_sub_le s M
  let f_col : ℓ^2(ℕ, H) := ⟨fun j ↦ b.repr.symm (col j), by
    change Memℓp (fun j ↦ b.repr.symm (col j)) 2; rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map]; exact hcol_sum⟩
  let D : H →L[ℝ] H := b.columnOperator f_col
  have hD_entry (i j : ℕ) : ⟪D (b j), b i⟫_ℝ = a (i, j) := by
    dsimp only [D]; rw [b.columnOperator_apply_self]
    change ⟪b.repr.symm (col j), b i⟫_ℝ = a (i, j)
    rw [real_inner_comm, ← b.repr_apply_apply]; simp [col]
  have hadj : D = ContinuousLinearMap.adjoint D := clm_eq_of_basis_inner b fun i j ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc ⟪b i, D (b j)⟫_ℝ = ⟪D (b j), b i⟫_ℝ := real_inner_comm _ _
      _ = a (i, j) := hD_entry i j
      _ = a (j, i) := tendsto_nhds_unique (ha_entry i j) ((ha_entry j i).congr fun m ↦
          (hDN_symm (φ m) (b i) (b j)).trans (real_inner_comm (D_N (φ m) (b j)) (b i)))
      _ = ⟪D (b i), b j⟫_ℝ := (hD_entry j i).symm
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ by
    change ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ; conv_lhs => rw [hadj]
    exact ContinuousLinearMap.adjoint_inner_left D y x
  have hD_hs : D.IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      b.hilbertSchmidtEnergy_columnOperator]; exact ENNReal.pow_ne_top eNorm_ne_top
  have hD_lim_inner (x y : H) : Tendsto (fun m : ℕ ↦ ⟪D_N (φ m) x, y⟫_ℝ) atTop (𝓝 ⟪D x, y⟫_ℝ) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let K_b : ℝ := √B + ‖D‖ + 1; have hKb : 0 < K_b := by positivity
    have hrx : 0 < min 1 (ε / 6 / (K_b * (‖y‖ + 1))) := lt_min one_pos (by positivity)
    have hry : 0 < ε / 6 / (K_b * (‖x‖ + 2)) := by positivity
    obtain ⟨M, hMx, hMy⟩ := (((b.hasSum_repr x).tendsto_sum_nat.eventually
      (Metric.ball_mem_nhds x hrx)).and
      ((b.hasSum_repr y).tendsto_sum_nat.eventually (Metric.ball_mem_nhds y hry))).exists
    let xM := ∑ j ∈ Finset.range M, b.repr x j • b j
    let yM := ∑ i ∈ Finset.range M, b.repr y i • b i
    have herr (T : H →L[ℝ] H) (hT : ‖T‖ ≤ K_b) : |⟪T x, y⟫_ℝ - ⟪T xM, yM⟫_ℝ| < ε / 3 := by
      have hbx' := lt_min_iff.1 (by simpa [dist_eq_norm, norm_sub_rev] using hMx)
      have hby : ‖y - yM‖ < ε / 6 / (K_b * (‖x‖ + 2)) := by
        simpa [dist_eq_norm, norm_sub_rev] using hMy
      have hxM_norm : ‖xM‖ ≤ ‖x‖ + 1 := by
        linarith [norm_sub_norm_le xM x, norm_sub_rev x xM, hbx'.1]
      have h1_lt : |⟪T (x - xM), y⟫_ℝ| < ε / 6 :=
        (abs_real_inner_le_norm _ _).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _))
          (lt_of_le_of_lt (by nlinarith [norm_nonneg (x - xM)])
            ((lt_div_iff₀' (by positivity)).1 hbx'.2)))
      have h2_lt : |⟪T xM, y - yM⟫_ℝ| < ε / 6 :=
        (abs_real_inner_le_norm _ _).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _))
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
            hKb.le) (norm_nonneg _)) ((lt_div_iff₀' (by positivity)).1 hby)))
      rw [show ⟪T x, y⟫_ℝ - ⟪T xM, yM⟫_ℝ = ⟪T (x - xM), y⟫_ℝ + ⟪T xM, y - yM⟫_ℝ by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hfin_lim : Tendsto (fun m : ℕ ↦ ⟪D_N (φ m) xM, yM⟫_ℝ) atTop (𝓝 ⟪D xM, yM⟫_ℝ) := by
      simp_rw [xM, yM, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      exact tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦ by
        simpa only [hD_entry i j] using ((ha_entry i j).const_mul (b.repr y i)).const_mul
          (b.repr x j)
    filter_upwards [hfin_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))]
      with m hm
    have h1 := herr (D_N (φ m)) ((hDN_opNorm (φ m)).trans (by linarith [norm_nonneg D]))
    have h2 := herr D (by linarith [Real.sqrt_nonneg B])
    have h3 : |⟪D_N (φ m) xM, yM⟫_ℝ - ⟪D xM, yM⟫_ℝ| < ε / 3 := by simpa [Real.dist_eq] using hm
    rw [Real.dist_eq]; linarith [abs_sub_le ⟪D_N (φ m) x, y⟫_ℝ ⟪D_N (φ m) xM, yM⟫_ℝ ⟪D x, y⟫_ℝ,
      abs_sub_le ⟪D_N (φ m) xM, yM⟫_ℝ ⟪D xM, yM⟫_ℝ ⟪D x, y⟫_ℝ, abs_sub_comm ⟪D x, y⟫_ℝ ⟪D xM, yM⟫_ℝ]
  have hcov_id : C₁ = S₂ ∘L (1 + D) ∘L S₂ := by
    refine clm_eq_of_basis_inner b fun i j ↦ ?_
    have hlim_ij : Tendsto (fun m : ℕ ↦ ⟪(1 + D_N (φ m)) (S₂ (b j)), S₂ (b i)⟫_ℝ) atTop
        (𝓝 ⟪(1 + D) (S₂ (b j)), S₂ (b i)⟫_ℝ) := by
      simp only [add_apply, one_apply_eq_self, inner_add_left]
      exact tendsto_const_nhds.add (hD_lim_inner (S₂ (b j)) (S₂ (b i)))
    have hev_eq : ∀ᶠ m in atTop,
        ⟪(1 + D_N (φ m)) (S₂ (b j)), S₂ (b i)⟫_ℝ = ⟪C₁ (b j), b i⟫_ℝ := by
      filter_upwards [eventually_ge_atTop (max i j + 1)] with m hm
      have hmN := le_trans hm (hφ_mono.id_le m)
      have hiN : i < φ m := by omega
      have hjN : j < φ m := by omega
      have hSbj : S₂ (b j) = ∑ r : Fin (φ m), ⟪e_N (φ m) r, S₂ (b j)⟫_ℝ • e_N (φ m) r := by
        have h1 := congrArg S₂ (hspan_N (φ m) j hjN); rw [map_sum] at h1; conv_lhs => rw [h1]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, he_def]
      have hID_Sbj : (1 + D_N (φ m)) (S₂ (b j)) =
          ∑ r : Fin (φ m), (lam_N (φ m) r * ⟪e_N (φ m) r, S₂ (b j)⟫_ℝ) • e_N (φ m) r := by
        rw [add_apply, one_apply_eq_self, hDN_apply]
        conv_lhs => arg 1; rw [hSbj]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← add_smul]; congr 1; ring
      rw [hID_Sbj, sum_inner]
      have h_lhs : (∑ r : Fin (φ m),
          ⟪(lam_N (φ m) r * ⟪e_N (φ m) r, S₂ (b j)⟫_ℝ) • e_N (φ m) r, S₂ (b i)⟫_ℝ) =
          ∑ r : Fin (φ m),
            lam_N (φ m) r * ⟪e_N (φ m) r, S₂ (b j)⟫_ℝ * ⟪e_N (φ m) r, S₂ (b i)⟫_ℝ :=
        Finset.sum_congr rfl fun r _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
      rw [h_lhs]; symm
      calc ⟪C₁ (b j), b i⟫_ℝ
          = ⟪C₁ (∑ r : Fin (φ m), ⟪e_N (φ m) r, S₂ (b j)⟫_ℝ • w_N (φ m) r),
              ∑ s : Fin (φ m), ⟪e_N (φ m) s, S₂ (b i)⟫_ℝ • w_N (φ m) s⟫_ℝ := by
              conv_lhs => rw [hspan_N (φ m) j hjN, hspan_N (φ m) i hiN]
        _ = ∑ r : Fin (φ m),
              lam_N (φ m) r * ⟪e_N (φ m) r, S₂ (b j)⟫_ℝ * ⟪e_N (φ m) r, S₂ (b i)⟫_ℝ := by
              rw [map_sum, sum_inner]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_sum,
                Finset.sum_eq_single r (fun s _ hsr ↦ by
                  rw [inner_smul_right, hC₁_w (φ m) r s, ite_eq_right hsr.symm, mul_zero])
                  (fun hr' ↦ (hr' (Finset.mem_univ r)).elim),
                inner_smul_right, hC₁_w (φ m) r r]; simp only [↓reduceIte]; ring
    calc ⟪b i, C₁ (b j)⟫_ℝ = ⟪C₁ (b j), b i⟫_ℝ := real_inner_comm _ _
      _ = ⟪(1 + D) (S₂ (b j)), S₂ (b i)⟫_ℝ :=
          (tendsto_nhds_unique (hlim_ij.congr' hev_eq) tendsto_const_nhds).symm
      _ = ⟪S₂ ((1 + D) (S₂ (b j))), b i⟫_ℝ := (hS₂_s _ _).symm
      _ = ⟪b i, (S₂ ∘L (1 + D) ∘L S₂) (b j)⟫_ℝ := real_inner_comm _ _
  have hID_coercive (y : H) : c * ‖y‖ ^ 2 ≤ ⟪(1 + D) y, y⟫_ℝ := by
    have hS₂_dense : DenseRange S₂ := denseRange_of_isSymmetric_ker_eq_bot S₂ hS₂_symm hS₂_ker
    refine hS₂_dense.induction_on y
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        ((1 + D).continuous.inner continuous_id)) fun x ↦ ?_
    refine (isClosed_le (continuous_const.mul ((S₂.continuous.norm).pow 2))
      (((1 + D) ∘L S₂).continuous.inner S₂.continuous)).mem_of_tendsto
      ((b.hasSum_repr x).tendsto_sum_nat) (Eventually.of_forall fun M ↦ ?_)
    let xM := ∑ j ∈ Finset.range M, b.repr x j • b j
    have hlim_y : Tendsto (fun m : ℕ ↦ ⟪(1 + D_N (φ m)) (S₂ xM), S₂ xM⟫_ℝ) atTop
        (𝓝 ⟪(1 + D) (S₂ xM), S₂ xM⟫_ℝ) := by
      simp only [add_apply, one_apply_eq_self, inner_add_left]
      exact tendsto_const_nhds.add (hD_lim_inner (S₂ xM) (S₂ xM))
    change c * ‖S₂ xM‖ ^ 2 ≤ ⟪((1 + D) ∘L S₂) xM, S₂ xM⟫_ℝ
    refine ge_of_tendsto' (b := c * ‖S₂ xM‖ ^ 2) (hlim_y.comp (tendsto_add_atTop_nat M)) fun m ↦ ?_
    have hmM : M ≤ φ (m + M) := (Nat.le_add_left M m).trans (hφ_mono.id_le (m + M))
    have hSxM : S₂ xM =
        ∑ r : Fin (φ (m + M)), ⟪e_N (φ (m + M)) r, S₂ xM⟫_ℝ • e_N (φ (m + M)) r := by
      have h1 : xM =
          ∑ r : Fin (φ (m + M)), ⟪e_N (φ (m + M)) r, S₂ xM⟫_ℝ • w_N (φ (m + M)) r := by
        dsimp only [xM]; conv_lhs => rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [hspan_N (φ (m + M)) j (lt_of_lt_of_le (Finset.mem_range.1 hj) hmM)]]
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
        rw [map_sum, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, inner_smul_right]
      have h2 := (congrArg S₂ h1).trans (map_sum S₂ _ _)
      exact h2.trans (Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, he_def])
    have hnorm_SxM :
        ‖S₂ xM‖ ^ 2 = ∑ r : Fin (φ (m + M)), ⟪e_N (φ (m + M)) r, S₂ xM⟫_ℝ ^ 2 := by
      conv_lhs => rw [hSxM]
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)]
      · exact Finset.sum_congr rfl fun r _ ↦ by
          rw [norm_smul, he_norm (φ (m + M)) r, mul_one, Real.norm_eq_abs, sq_abs]
      · intro r _ s _ hrs; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          he_orth (φ (m + M)) r s, ite_eq_right hrs, mul_zero, mul_zero]
    have hID_SxM : ⟪(1 + D_N (φ (m + M))) (S₂ xM), S₂ xM⟫_ℝ =
        ∑ r : Fin (φ (m + M)), lam_N (φ (m + M)) r * ⟪e_N (φ (m + M)) r, S₂ xM⟫_ℝ ^ 2 := by
      rw [add_apply, one_apply_eq_self, hDN_apply]; nth_rw 1 [hSxM]
      rw [← Finset.sum_add_distrib, sum_inner]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← add_smul, inner_smul_left, RCLike.conj_to_real]; ring
    dsimp only [Function.comp_apply]; rw [hnorm_SxM, hID_SxM, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hc (φ (m + M)) r) (sq_nonneg _)
  have hID_ker : LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have h0 := hID_coercive y; rw [hy, inner_zero_left] at h0
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖y‖]))
  exact ⟨D, hD_sa, hD_hs, hID_ker, hcov_id⟩

private lemma isGaussian_mutuallySingular_of_not_hilbertSchmidt {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂] (hmean₁ : μ₁[id] = 0) (hmean₂ : μ₂[id] = 0)
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥)
    (hnoD : ¬ ∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
      LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
      centeredCovarianceOperator μ₁ =
        CFC.sqrt (centeredCovarianceOperator μ₂) ∘L (1 + D) ∘L
          CFC.sqrt (centeredCovarianceOperator μ₂)) :
    μ₁ ⟂ₘ μ₂ := by
  let C₁ := centeredCovarianceOperator μ₁; let C₂ := centeredCovarianceOperator μ₂
  let S₂ := CFC.sqrt C₂
  have hC₁_symm : (C₁ : H →ₗ[ℝ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_centeredCovarianceOperator μ₁)
  have hC₁_s (x y : H) : ⟪C₁ x, y⟫_ℝ = ⟪x, C₁ y⟫_ℝ := hC₁_symm x y
  have hS₂_sa : IsSelfAdjoint S₂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg C₂)).isSelfAdjoint
  have hS₂_symm : (S₂ : H →ₗ[ℝ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.1 hS₂_sa
  have hS₂_s (x y : H) : ⟪S₂ x, y⟫_ℝ = ⟪x, S₂ y⟫_ℝ := hS₂_symm x y
  have hS₂_sq : S₂ ∘L S₂ = C₂ :=
    CFC.sqrt_mul_sqrt_self C₂
      (ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_centeredCovarianceOperator μ₂))
  have hS₂_ker : LinearMap.ker (S₂ : H →ₗ[ℝ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    refine (Submodule.eq_bot_iff _).1 hker₂ x (LinearMap.mem_ker.2 ?_)
    change C₂ x = 0; simp only [← hS₂_sq, ContinuousLinearMap.comp_apply, hx, map_zero]
  by_cases hfd : FiniteDimensional ℝ H
  · have : FiniteDimensional ℝ H := hfd; exfalso; refine hnoD ?_
    have hinj : Function.Injective (S₂ : H →ₗ[ℝ] H) := LinearMap.ker_eq_bot.1 hS₂_ker
    have hS₂_bi : Function.Bijective (S₂ : H →ₗ[ℝ] H) :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    obtain ⟨hS₂_inv_r, hS₂_inv_l, hinv_symm⟩ := symm_isSymmetric_of_bijective S₂ hS₂_symm hS₂_bi
    let e₂_inv : H →L[ℝ] H :=
      (LinearEquiv.ofBijective (S₂ : H →ₗ[ℝ] H) hS₂_bi).symm.toContinuousLinearMap
    have hinv_s (x y : H) : ⟪e₂_inv x, y⟫_ℝ = ⟪x, e₂_inv y⟫_ℝ := hinv_symm x y
    let D : H →L[ℝ] H := e₂_inv ∘L C₁ ∘L e₂_inv - 1
    have hID_eq : (1 : H →L[ℝ] H) + D = e₂_inv ∘L C₁ ∘L e₂_inv := add_sub_cancel _ _
    refine ⟨D, (isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ ?_).sub
      (isSelfAdjoint_iff_isSymmetric.2 fun _ _ ↦ rfl),
      ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional D, ?_, ?_⟩
    · change ⟪e₂_inv (C₁ (e₂_inv x)), y⟫_ℝ = ⟪x, e₂_inv (C₁ (e₂_inv y))⟫_ℝ
      rw [hinv_s (C₁ _) y, hC₁_s (e₂_inv x) (e₂_inv y), hinv_s x _]
    · rw [hID_eq, Submodule.eq_bot_iff]; intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply] at hx
      have h1 : C₁ (e₂_inv x) = 0 := by
        have h' : S₂ (e₂_inv (C₁ (e₂_inv x))) = 0 := by rw [hx, map_zero]
        rwa [← ContinuousLinearMap.comp_apply, hS₂_inv_r, one_apply_eq_self] at h'
      have h2 : e₂_inv x = 0 := (Submodule.eq_bot_iff _).1 hker₁ _ (LinearMap.mem_ker.2 h1)
      have h3 : S₂ (e₂_inv x) = 0 := by rw [h2, map_zero]
      rwa [← ContinuousLinearMap.comp_apply, hS₂_inv_r, one_apply_eq_self] at h3
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      change C₁ x = S₂ ((1 + D) (S₂ x)); rw [hID_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply,
        show e₂_inv (S₂ x) = x by rw [← ContinuousLinearMap.comp_apply, hS₂_inv_l]; rfl,
        ← ContinuousLinearMap.comp_apply, hS₂_inv_r, one_apply_eq_self]
  · obtain ⟨ι₀, b₀, _⟩ := exists_hilbertBasis ℝ H
    have : Countable ι₀ := countable_of_hilbertBasis b₀
    have : Infinite ι₀ := ⟨fun _ ↦ hfd (by
      have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b₀)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range b₀)
      have htop : (⊤ : Submodule ℝ H) = Submodule.span ℝ (Set.range b₀) := by
        rw [← (Submodule.span ℝ (Set.range b₀)).isClosed_of_finiteDimensional
          |>.submodule_topologicalClosure_eq]; exact b₀.dense_span.symm
      have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ hfin_span
      exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H))⟩
    have : Encodable ι₀ := Encodable.ofCountable ι₀
    have : Denumerable ι₀ := Denumerable.ofEncodableOfInfinite ι₀
    let e₀ : ℕ ≃ ι₀ := (Denumerable.eqv ι₀).symm
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot
      (b₀.orthonormal.comp e₀ e₀.injective) (by
        rw [Submodule.eq_bot_iff]; intro x hx; refine b₀.repr.injective (lp.ext (funext fun i ↦ ?_))
        rw [b₀.repr_apply_apply, map_zero, ← e₀.apply_symm_apply i]
        simpa using (Submodule.mem_orthogonal _ x).1 hx (b₀ (e₀ (e₀.symm i)))
          (Submodule.subset_span ⟨e₀.symm i, rfl⟩))
    let step := exists_simultaneous_diag_step C₁ S₂ hC₁_symm
      ((ker_centeredCovarianceOperator_eq_bot_iff μ₁).1 hker₁) hS₂_ker b
    let lam_N (N : ℕ) := (step N).1; let w_N (N : ℕ) := (step N).2.1
    let e_N (N : ℕ) := (step N).2.2.1
    have hlam_N (N : ℕ) (r : Fin N) : 0 < lam_N N r := (step N).2.2.2.1 r
    have he_def (N : ℕ) (r : Fin N) : e_N N r = S₂ (w_N N r) := (step N).2.2.2.2.1 r
    have he_orth (N : ℕ) (r s : Fin N) : ⟪e_N N r, e_N N s⟫_ℝ = if r = s then 1 else 0 :=
      (step N).2.2.2.2.2.1 r s
    have hC₁_w (N : ℕ) (r s : Fin N) : ⟪C₁ (w_N N r), w_N N s⟫_ℝ = if r = s then lam_N N r else 0 :=
      (step N).2.2.2.2.2.2.1 r s
    have hspan_N (N j : ℕ) (hj : j < N) :
        b j = ∑ r : Fin N, ⟪e_N N r, S₂ (b j)⟫_ℝ • w_N N r := (step N).2.2.2.2.2.2.2 j hj
    have hC₂_w (N : ℕ) (r s : Fin N) : ⟪C₂ (w_N N r), w_N N s⟫_ℝ = if r = s then 1 else 0 := by
      rw [← hS₂_sq, ContinuousLinearMap.comp_apply, hS₂_s (S₂ (w_N N r)) (w_N N s),
        ← he_def, ← he_def, he_orth]
    let σ_N (N : ℕ) (r : Fin N) : ℝ≥0 := NNReal.mk (lam_N N r) (hlam_N N r).le
    have hlaw (N : ℕ) (μ : Measure H) [IsGaussian μ] (hm : μ[id] = 0) (v_var : Fin N → ℝ)
        (hv_nn : ∀ r, 0 ≤ v_var r)
        (hcov_w : ∀ r s, ⟪centeredCovarianceOperator μ (w_N N r), w_N N s⟫_ℝ =
          if r = s then v_var r else 0) :
        μ.map (ContinuousLinearMap.pi fun r : Fin N ↦ innerSL ℝ (w_N N r)) =
          Measure.pi fun r : Fin N ↦ gaussianReal 0 (NNReal.mk (v_var r) (hv_nn r)) := by
      have hind : iIndepFun (fun r (z : H) ↦ ⟪w_N N r, z⟫_ℝ) μ :=
        (IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_cov_zero (μ := μ) (v := w_N N)
          fun r s hrs ↦ by dsimp only; rw [hcov_w r s, ite_eq_right hrs]).congr fun _ ↦
            ae_of_all _ fun z ↦ by rw [hm, sub_zero, real_inner_comm]
      rw [show (⇑(ContinuousLinearMap.pi fun r : Fin N ↦ innerSL ℝ (w_N N r))) =
        (fun z (r : Fin N) ↦ ((innerSL ℝ (w_N N r)) z)) from rfl,
        hind.map_fun_eq_pi_map fun r ↦ (innerSL ℝ (w_N N r)).measurable.aemeasurable]
      congr 1; funext r
      have hmean0 : μ[innerSL ℝ (w_N N r)] = 0 := by
        rw [(innerSL ℝ (w_N N r)).integral_comp_id_comm
          (IsGaussian.hasGaussianLaw_id (μ := μ)).integrable]
        exact congrArg (innerSL ℝ (w_N N r)) hm |>.trans (map_zero _)
      have hvar_eq : Var[innerSL ℝ (w_N N r); μ] = v_var r := by
        change Var[fun z : H ↦ ⟪w_N N r, z⟫_ℝ; μ] = v_var r
        rw [← covarianceBilin_self (IsGaussian.hasGaussianLaw_id (μ := μ)).memLp_two,
          ← inner_centeredCovarianceOperator, hcov_w r r]; simp only [↓reduceIte]
      have h1d : HasGaussianLaw (innerSL ℝ (w_N N r)) μ :=
        (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (innerSL ℝ (w_N N r))
      rw [h1d.map_eq_gaussianReal, hmean0, hvar_eq]
      congr 1; exact NNReal.eq (by simp [Real.coe_toNNReal _ (hv_nn r)])
    have hBC := isGaussian_mutuallySingular_of_hellinger_prod_le lam_N hlam_N w_N
      (fun N ↦ hlaw N μ₁ hmean₁ (lam_N N) (fun r ↦ (hlam_N N r).le) (hC₁_w N))
      (fun N ↦ hlaw N μ₂ hmean₂ (fun _ ↦ 1) (fun _ ↦ zero_le_one) (hC₂_w N))
    have hprod_le_single (N : ℕ) (r₀ : Fin N) :
        (∏ r : Fin N, hellingerAffinity (gaussianReal 0 (σ_N N r)) (gaussianReal 0 1)) ≤
          hellingerAffinity (gaussianReal 0 (σ_N N r₀)) (gaussianReal 0 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      exact mul_le_of_le_one_right (hellingerAffinity_nonneg _ _)
        (Finset.prod_le_one₀ (fun _ _ ↦ hellingerAffinity_nonneg _ _)
          fun r _ ↦ hellingerAffinity_le_one _ _)
    by_cases hB_ex : ∃ B : ℝ, ∀ N : ℕ, ∑ r : Fin N, (lam_N N r - 1) ^ 2 ≤ B
    · obtain ⟨B, hB⟩ := hB_ex
      by_cases hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ N (r : Fin N), c ≤ lam_N N r
      · obtain ⟨c, hc_pos, hc⟩ := hc_ex
        exact absurd (exists_hilbertSchmidt_of_bounded_diag C₁ S₂ hS₂_symm hS₂_ker b lam_N w_N e_N
          he_def he_orth hC₁_w hspan_N B hB c hc_pos hc) hnoD
      · refine hBC fun k ↦ ?_; push Not at hc_ex
        obtain ⟨N, r₀, hlt⟩ := hc_ex (((4 : ℝ)⁻¹ ^ (2 * k + 1)) ^ 2) (by positivity)
        refine ⟨N, (hprod_le_single N r₀).trans ?_⟩
        rw [hellingerAffinity_gaussianReal_zero_one (hlam_N N r₀)]
        have h1_le : (1 : ℝ) ≤ √(1 + lam_N N r₀) := Real.one_le_sqrt.2 (by linarith [hlam_N N r₀])
        have hsqrt_le : √(lam_N N r₀) ≤ (4 : ℝ)⁻¹ ^ (2 * k + 1) := by
          simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (2 * k + 1))] using
            Real.sqrt_le_sqrt hlt.le
        refine (div_le_self (Real.sqrt_nonneg _) h1_le).trans ?_
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k)]; refine Real.sqrt_le_sqrt ?_
        have hpow : 4 * ((4 : ℝ)⁻¹ ^ (2 * k + 1)) = ((4 : ℝ)⁻¹ ^ k) ^ 2 := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul, mul_comm 2 k, pow_mul]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) (2 * k + 1)]
    · by_cases hM_ex : ∃ M : ℝ, ∀ N (r : Fin N), lam_N N r ≤ M
      · obtain ⟨M, hM⟩ := hM_ex; let M₀ : ℝ := max M 0; have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
        refine hBC fun k ↦ ?_; push Not at hB_ex
        obtain ⟨N, hN_gt⟩ := hB_ex (4 * (1 + M₀) ^ 2 * (3 * (k : ℝ))); refine ⟨N, ?_⟩
        calc ∏ r : Fin N, hellingerAffinity (gaussianReal 0 (σ_N N r)) (gaussianReal 0 1)
            ≤ ∏ r : Fin N, Real.exp (-((lam_N N r - 1) ^ 2 / (4 * (1 + lam_N N r) ^ 2))) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hellingerAffinity_nonneg _ _) fun r _ ↦ by
                simpa only [neg_div] using
                  hellingerAffinity_gaussianReal_zero_one_le_exp (hlam_N N r)
          _ = Real.exp (-∑ r : Fin N, (lam_N N r - 1) ^ 2 / (4 * (1 + lam_N N r) ^ 2)) := by
              rw [← Real.exp_sum, Finset.sum_neg_distrib]
          _ ≤ Real.exp (-(3 * (k : ℝ))) := Real.exp_le_exp.2 <| neg_le_neg <| by
              have hsum_le : (∑ r : Fin N, (lam_N N r - 1) ^ 2) / (4 * (1 + M₀) ^ 2) ≤
                  ∑ r : Fin N, (lam_N N r - 1) ^ 2 / (4 * (1 + lam_N N r) ^ 2) := by
                rw [Finset.sum_div]; refine Finset.sum_le_sum fun r _ ↦
                  div_le_div_of_nonneg_left (sq_nonneg _)
                    (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hlam_N N r]))) ?_
                have h1 : 1 + lam_N N r ≤ 1 + M₀ := by linarith [hM N r, le_max_left M 0]
                have h2 : 0 ≤ 1 + lam_N N r := by linarith [hlam_N N r]
                nlinarith
              exact ((le_div_iff₀ (by positivity : 0 < 4 * (1 + M₀) ^ 2)).2
                (by linarith)).trans hsum_le
          _ ≤ ((4 : ℝ)⁻¹) ^ k := by
              have h4le : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
              rw [inv_pow, Real.exp_neg, show (3 : ℝ) * (k : ℝ) = (k : ℝ) * 3 by ring,
                exp_natCast_mul]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h4le k)
      · refine hBC fun k ↦ ?_; push Not at hM_ex
        obtain ⟨N, r₀, hgt⟩ := hM_ex (4 * (4 ^ k) ^ 4)
        refine ⟨N, (hprod_le_single N r₀).trans ?_⟩
        rw [hellingerAffinity_gaussianReal_zero_one (hlam_N N r₀)]
        have hlam0 := hlam_N N r₀
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).1 ?_
        have hnum : (√(2 * √(lam_N N r₀))) ^ 4 = 4 * lam_N N r₀ := by
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity), mul_pow,
            Real.sq_sqrt hlam0.le]; norm_num
        have hden : (√(1 + lam_N N r₀)) ^ 4 = (1 + lam_N N r₀) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by linarith)]
        rw [div_pow, hnum, hden]
        calc 4 * lam_N N r₀ / (1 + lam_N N r₀) ^ 2
            ≤ 4 * lam_N N r₀ / (lam_N N r₀) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlam0) (by nlinarith)
          _ = 4 / lam_N N r₀ := by field_simp [hlam0.ne']
          _ ≤ 4 / (4 * (4 ^ k) ^ 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hgt.le
          _ = (((4 : ℝ)⁻¹) ^ k) ^ 4 := by
              rw [inv_pow, inv_pow, ← one_div, div_mul_eq_div_div, div_self (by norm_num)]

/-- **Feldman–Hájek equivalence criterion on separable real Hilbert spaces.** Let `μ₁, μ₂` be
centered Gaussian Borel probability measures on a separable real Hilbert space `H` with injective
centered covariance operators `C₁ = centeredCovarianceOperator μ₁` and
`C₂ = centeredCovarianceOperator μ₂`. Then `MeasureEquiv μ₁ μ₂` holds if and only if there exists
a bounded self-adjoint Hilbert–Schmidt operator `D : H →L[ℝ] H` with `ker (1 + D) = ⊥` such that
`C₁ = CFC.sqrt C₂ ∘L (1 + D) ∘L CFC.sqrt C₂`. -/
theorem isGaussian_measureEquiv_iff_hilbertSchmidt {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂] (hmean₁ : μ₁[id] = 0) (hmean₂ : μ₂[id] = 0)
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥) :
    MeasureEquiv μ₁ μ₂ ↔
      ∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
        LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
        centeredCovarianceOperator μ₁ =
          CFC.sqrt (centeredCovarianceOperator μ₂) ∘L (1 + D) ∘L
            CFC.sqrt (centeredCovarianceOperator μ₂) := by
  refine ⟨fun heq ↦ ?_, fun ⟨D, hD_sa, hD_hs, hID_ker, hcov_eq⟩ ↦
    isGaussian_measureEquiv_of_hilbertSchmidt hmean₁ hmean₂ hker₂ hD_sa hD_hs hID_ker hcov_eq⟩
  by_contra hnoD; exact heq.not_mutuallySingular (IsProbabilityMeasure.ne_zero μ₁)
    (isGaussian_mutuallySingular_of_not_hilbertSchmidt hmean₁ hmean₂ hker₁ hker₂ hnoD)

/-- **Feldman–Hájek dichotomy on separable real Hilbert spaces.** Any two centered Gaussian Borel
probability measures `μ₁, μ₂` on a separable real Hilbert space `H` with injective centered
covariance operators are either mutually absolutely continuous (`MeasureEquiv μ₁ μ₂`) or mutually
singular (`μ₁ ⟂ₘ μ₂`). -/
theorem isGaussian_measureEquiv_or_mutuallySingular {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂] (hmean₁ : μ₁[id] = 0) (hmean₂ : μ₂[id] = 0)
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥) :
    MeasureEquiv μ₁ μ₂ ∨ μ₁ ⟂ₘ μ₂ := by
  by_cases hD : ∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
      LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
      centeredCovarianceOperator μ₁ =
        CFC.sqrt (centeredCovarianceOperator μ₂) ∘L (1 + D) ∘L
          CFC.sqrt (centeredCovarianceOperator μ₂)
  · exact Or.inl ((isGaussian_measureEquiv_iff_hilbertSchmidt hmean₁ hmean₂ hker₁ hker₂).2 hD)
  · exact Or.inr (isGaussian_mutuallySingular_of_not_hilbertSchmidt hmean₁ hmean₂ hker₁ hker₂ hD)

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma cfc_sqrt_hilbertBasisDiagCLM {ι : Type*} (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hbdd : Memℓp lam ∞) (hsqrt_bdd : Memℓp (fun k ↦ √(lam k)) ∞) :
    CFC.sqrt (hilbertBasisDiagCLM b lam) = hilbertBasisDiagCLM b (fun k ↦ √(lam k)) := by
  let A : H →L[ℝ] H := hilbertBasisDiagCLM b lam
  let B : H →L[ℝ] H := hilbertBasisDiagCLM b (fun k ↦ √(lam k))
  change CFC.sqrt A = B
  refine CFC.sqrt_unique (a := A) (b := B) (clm_eq_of_basis b fun j ↦ ?_)
    (ContinuousLinearMap.nonneg_iff_isPositive.2
      (isPositive_hilbertBasisDiagCLM b fun k ↦ Real.sqrt_nonneg _))
  dsimp only [A, B]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    hilbertBasisDiagCLM_apply_basis b hsqrt_bdd j, map_smul,
    hilbertBasisDiagCLM_apply_basis b hsqrt_bdd j, smul_smul, Real.mul_self_sqrt (hlam j),
    ← hilbertBasisDiagCLM_apply_basis b hbdd j]

/-- **Spectral diagonal specialization of the Feldman–Hájek theorem.** If `C₁` and `C₂` are both
diagonalized in a common `HilbertBasis` `b : HilbertBasis ι ℝ H` with strictly positive eigenvalues
`lam₁ i > 0` and `lam₂ i > 0` satisfying `Summable (fun i ↦ (lam₁ i / lam₂ i - 1) ^ 2)`, then
`MeasureEquiv μ₁ μ₂`. -/
theorem isGaussian_measureEquiv_of_hilbertBasisDiag {ι : Type*} {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂] (hmean₁ : μ₁[id] = 0) (hmean₂ : μ₂[id] = 0)
    (b : HilbertBasis ι ℝ H) {lam₁ lam₂ : ι → ℝ}
    (hlam₁ : ∀ i, 0 < lam₁ i) (hlam₂ : ∀ i, 0 < lam₂ i)
    (heig₁ : ∀ i, centeredCovarianceOperator μ₁ (b i) = lam₁ i • b i)
    (heig₂ : ∀ i, centeredCovarianceOperator μ₂ (b i) = lam₂ i • b i)
    (hsum : Summable fun i : ι ↦ (lam₁ i / lam₂ i - 1) ^ 2) :
    MeasureEquiv μ₁ μ₂ := by
  let C₁ := centeredCovarianceOperator μ₁; let C₂ := centeredCovarianceOperator μ₂
  let δ : ι → ℝ := fun i ↦ lam₁ i / lam₂ i - 1
  have hδ_bdd : Memℓp δ ∞ := memℓp_infty_of_abs_le (C := max 1 (∑' j, δ j ^ 2)) fun i ↦ by
    have hi : δ i ^ 2 ≤ max 1 (∑' j, δ j ^ 2) :=
      (hsum.le_tsum i fun _ _ ↦ sq_nonneg _).trans (le_max_right _ _)
    nlinarith [abs_nonneg (δ i), sq_abs (δ i), le_max_left 1 (∑' j, δ j ^ 2)]
  let D : H →L[ℝ] H := hilbertBasisDiagCLM b δ
  have hD_hs : D.IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    exact hsum.congr fun i ↦ by
      rw [hilbertBasisDiagCLM_apply_basis b hδ_bdd i, norm_smul, Real.norm_eq_abs,
        b.orthonormal.1 i, mul_one, sq_abs]
  have hq_bdd : Memℓp (fun k ↦ lam₁ k / lam₂ k) ∞ := by
    obtain ⟨C, hC⟩ := hδ_bdd.bddAbove; refine memℓp_infty_of_abs_le (C := max C 0 + 1) fun k ↦ ?_
    have hk : |δ k| ≤ C := hC ⟨k, rfl⟩
    rw [show lam₁ k / lam₂ k = δ k + 1 by dsimp [δ]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [le_max_left C 0])
  have hID_eq : (1 : H →L[ℝ] H) + D = hilbertBasisDiagCLM b (fun i ↦ lam₁ i / lam₂ i) := by
    refine clm_eq_of_basis b fun j ↦ ?_
    rw [add_apply, one_apply_eq_self, hilbertBasisDiagCLM_apply_basis b hδ_bdd j,
      hilbertBasisDiagCLM_apply_basis b hq_bdd j,
      show b j + δ j • b j = (1 + δ j) • b j by rw [add_smul, one_smul]]
    congr 1; dsimp [δ]; ring
  have h2_sum : Summable fun i : ι ↦ |lam₂ i| :=
    (summable_norm_inner_apply_of_mem_traceClass (centeredCovarianceOperator_mem_traceClass
        ((IsGaussian.hasGaussianLaw_id (μ := μ₂)).memLp_two)) b).congr fun i ↦ by
      rw [heig₂ i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one, Real.norm_of_nonneg (hlam₂ i).le, abs_of_pos (hlam₂ i)]
  have h2_bdd : Memℓp lam₂ ∞ := memℓp_infty_of_summable h2_sum
  have hsqrt_bdd : Memℓp (fun k ↦ √(lam₂ k)) ∞ := by
    obtain ⟨M, hM⟩ := h2_bdd.bddAbove; refine memℓp_infty_of_abs_le (C := max M 1) fun i ↦ ?_
    have hi : lam₂ i ≤ max M 1 := by
      simpa [Real.norm_of_nonneg (hlam₂ i).le] using (hM ⟨i, rfl⟩).trans (le_max_left M 1)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt hi).trans
      (by nlinarith [Real.sqrt_nonneg (max M 1), Real.sq_sqrt (by positivity : 0 ≤ max M 1),
        le_max_right M 1])
  have hC₂_eq : C₂ = hilbertBasisDiagCLM b lam₂ :=
    clm_eq_of_basis b fun j ↦ (heig₂ j).trans (hilbertBasisDiagCLM_apply_basis b h2_bdd j).symm
  have hcov_eq : C₁ = CFC.sqrt C₂ ∘L (1 + D) ∘L CFC.sqrt C₂ := by
    rw [show CFC.sqrt C₂ = hilbertBasisDiagCLM b (fun k ↦ √(lam₂ k)) from
      hC₂_eq ▸ cfc_sqrt_hilbertBasisDiagCLM b (fun i ↦ (hlam₂ i).le) h2_bdd hsqrt_bdd, hID_eq]
    refine clm_eq_of_basis b fun j ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, hilbertBasisDiagCLM_apply_basis b hsqrt_bdd j,
      map_smul, hilbertBasisDiagCLM_apply_basis b hq_bdd j, smul_smul]; rw [heig₁ j]; congr 1
    rw [mul_comm (√(lam₂ j)), mul_assoc, Real.mul_self_sqrt (hlam₂ j).le,
      div_mul_cancel₀ _ (hlam₂ j).ne']
  exact isGaussian_measureEquiv_of_hilbertSchmidt hmean₁ hmean₂
    (by change LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥; rw [hC₂_eq]
        exact (ker_hilbertBasisDiagCLM_eq_bot_iff b h2_bdd).2 fun i ↦ (hlam₂ i).ne')
    (isSelfAdjoint_hilbertBasisDiagCLM b δ) hD_hs
    (by rw [hID_eq]; exact (ker_hilbertBasisDiagCLM_eq_bot_iff b hq_bdd).2 fun i ↦
      div_ne_zero (hlam₁ i).ne' (hlam₂ i).ne')
    hcov_eq

end HilbertFeldmanHajek

section Witnesses

private noncomputable def l2NatBasis : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))

private lemma l2Nat_diag_spec (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_sum : Summable fun n ↦ |w n|) :
    let C := hilbertBasisDiagCLM l2NatBasis w
    C.IsPositive ∧ C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      ∀ n, C (l2NatBasis n) = w n • l2NatBasis n :=
  ⟨isPositive_hilbertBasisDiagCLM l2NatBasis fun n ↦ (hw_pos n).le,
    hilbertBasisDiagCLM_mem_traceClass l2NatBasis hw_sum,
    (ker_hilbertBasisDiagCLM_eq_bot_iff l2NatBasis (memℓp_infty_of_summable hw_sum)).2
      fun n ↦ (hw_pos n).ne',
    hilbertBasisDiagCLM_apply_basis l2NatBasis (memℓp_infty_of_summable hw_sum)⟩

private lemma l2Nat_halfPow_summable : Summable fun n : ℕ ↦ |((2 : ℝ)⁻¹) ^ (n + 1)| :=
  ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹).congr
    fun n ↦ by rw [abs_of_pos (by positivity)]; ring

/-- **Equivalent non-identical witness on `ℓ²(ℕ, ℝ)` (`ex:fh-l2-witnesses` (i)).** Equipping
`ℓ²(ℕ, ℝ)` with its Borel σ-algebra, the diagonal covariance operators with eigenvalues
`(1 + 2^{-(n+1)}) * 2^{-(n+1)}` and `2^{-(n+1)}` are positive, trace-class, injective, and
distinct (`C₁ ≠ C₂`), yet `MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂)`. -/
theorem exists_hilbertGaussian_measureEquiv_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
    ∃ C₁ C₂ : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ),
      C₁.IsPositive ∧ C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₁ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      C₂.IsPositive ∧ C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₂ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      C₁ ≠ C₂ ∧ MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  let lam₂ : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  let lam₁ : ℕ → ℝ := fun n ↦ (1 + lam₂ n) * lam₂ n
  have hsum₁ : Summable fun n ↦ |lam₁ n| := (l2Nat_halfPow_summable.mul_left 2).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun n ↦ by
      have hle : ((2 : ℝ)⁻¹) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [lam₁, lam₂]; rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hpos₁, htc₁, hker₁, heig₁⟩ := l2Nat_diag_spec lam₁ (fun _ ↦ by positivity) hsum₁
  obtain ⟨hpos₂, htc₂, hker₂, heig₂⟩ :=
    l2Nat_diag_spec lam₂ (fun _ ↦ by positivity) l2Nat_halfPow_summable
  let C₁ := hilbertBasisDiagCLM l2NatBasis lam₁; let C₂ := hilbertBasisDiagCLM l2NatBasis lam₂
  have hne : C₁ ≠ C₂ := fun h ↦ by
    have h0 := congrArg (fun T : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) ↦ ⟪l2NatBasis 0, T (l2NatBasis 0)⟫_ℝ) h
    simp only [C₁, C₂, heig₁ 0, heig₂ 0, inner_smul_right, real_inner_self_eq_norm_sq,
      l2NatBasis.orthonormal.1 0, one_pow, mul_one] at h0; dsimp [lam₁, lam₂] at h0; norm_num at h0
  have hsum_sq : Summable fun n : ℕ ↦ (lam₁ n / lam₂ n - 1) ^ 2 :=
    ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_left (4 : ℝ)⁻¹).congr fun n ↦ by
        rw [show lam₁ n / lam₂ n - 1 = lam₂ n by
          dsimp [lam₁]; rw [mul_div_cancel_right₀ _ (by dsimp [lam₂]; positivity),
            add_sub_cancel_left]]
        dsimp [lam₂]; rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num [pow_succ']
  exact ⟨C₁, C₂, hpos₁, htc₁, hker₁, hpos₂, htc₂, hker₂, hne,
    isGaussian_measureEquiv_of_hilbertBasisDiag (integral_id_hilbertGaussian 0 C₁)
      (integral_id_hilbertGaussian 0 C₂) l2NatBasis (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)
      (fun n ↦ (centeredCovarianceOperator_hilbertGaussian 0 hpos₁ htc₁).symm ▸ heig₁ n)
      (fun n ↦ (centeredCovarianceOperator_hilbertGaussian 0 hpos₂ htc₂).symm ▸ heig₂ n)
      hsum_sq⟩

/-- **Mutually singular witness on `ℓ²(ℕ, ℝ)` (`ex:fh-l2-witnesses` (ii)).** Equipping `ℓ²(ℕ, ℝ)`
with its Borel σ-algebra, the diagonal covariance operators with eigenvalues `2 * 2^{-(n+1)}` and
`2^{-(n+1)}` are positive, trace-class, and injective, yet satisfy
`¬ MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂)` and
`hilbertGaussian 0 C₁ ⟂ₘ hilbertGaussian 0 C₂`. -/
theorem exists_hilbertGaussian_mutuallySingular_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
    ∃ C₁ C₂ : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ),
      C₁.IsPositive ∧ C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₁ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      C₂.IsPositive ∧ C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₂ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      ¬ MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) ∧
      hilbertGaussian 0 C₁ ⟂ₘ hilbertGaussian 0 C₂ := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  let lam₂ : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1); let lam₁ : ℕ → ℝ := fun n ↦ 2 * lam₂ n
  have hsum₁ : Summable fun n ↦ |lam₁ n| := (l2Nat_halfPow_summable.mul_left 2).congr fun n ↦ by
    dsimp only [lam₁, lam₂]; rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  obtain ⟨hpos₁, htc₁, hker₁, heig₁⟩ := l2Nat_diag_spec lam₁ (fun _ ↦ by positivity) hsum₁
  obtain ⟨hpos₂, htc₂, hker₂, heig₂⟩ :=
    l2Nat_diag_spec lam₂ (fun _ ↦ by positivity) l2Nat_halfPow_summable
  let C₁ := hilbertBasisDiagCLM l2NatBasis lam₁; let C₂ := hilbertBasisDiagCLM l2NatBasis lam₂
  have hcov₁ := centeredCovarianceOperator_hilbertGaussian 0 hpos₁ htc₁
  have hcov₂ := centeredCovarianceOperator_hilbertGaussian 0 hpos₂ htc₂
  have hnot : ¬ MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) := by
    rw [isGaussian_measureEquiv_iff_hilbertSchmidt (integral_id_hilbertGaussian 0 C₁)
      (integral_id_hilbertGaussian 0 C₂) (hcov₁ ▸ hker₁) (hcov₂ ▸ hker₂)]
    rintro ⟨D, _, hD_hs, _, hfac⟩; rw [hcov₁, hcov₂] at hfac
    let S₂ := CFC.sqrt C₂
    have hS₂_sq : S₂ ∘L S₂ = C₂ :=
      CFC.sqrt_mul_sqrt_self C₂ (ContinuousLinearMap.nonneg_iff_isPositive.2 hpos₂)
    have hS₂_ker : LinearMap.ker (S₂ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun x hx ↦ (Submodule.eq_bot_iff _).1 hker₂ x
        (LinearMap.mem_ker.2 <| by
          change C₂ x = 0; rw [← hS₂_sq, comp_apply, show S₂ x = 0 from LinearMap.mem_ker.1 hx,
            map_zero])
    have hdense := denseRange_of_isSymmetric_ker_eq_bot S₂ (isSelfAdjoint_iff_isSymmetric.1
      (ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg C₂)).isSelfAdjoint) hS₂_ker
    have hC₁_eq : C₁ = (2 : ℝ) • C₂ := clm_eq_of_basis l2NatBasis fun n ↦ by
      rw [smul_apply, heig₁ n, heig₂ n, smul_smul]
    have hD_on (x : ℓ^2(ℕ, ℝ)) : D (S₂ x) = (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (S₂ x) := by
      have h1 : C₁ x = (S₂ ∘L (1 + D) ∘L S₂) x := congrArg (fun T ↦ T x) hfac
      rw [hC₁_eq, smul_apply, ← hS₂_sq, comp_apply, comp_apply, comp_apply, ← map_smul,
        show (2 : ℝ) • S₂ x = (1 + (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ))) (S₂ x) by
          rw [add_apply, one_apply_eq_self, ← two_smul ℝ (S₂ x)]] at h1
      simpa only [add_apply, one_apply_eq_self, add_right_inj] using
        (LinearMap.ker_eq_bot.1 hS₂_ker) h1.symm
    have hD_eq : D = 1 := ContinuousLinearMap.ext fun y ↦
      hdense.induction_on y (isClosed_eq D.continuous continuous_id) hD_on
    have hsum_one : Summable fun _ : ℕ ↦ (1 : ℝ) :=
      ((hD_eq ▸ hD_hs).summable_norm_sq_apply l2NatBasis).congr fun n ↦ by
        simp [l2NatBasis.orthonormal.1 n]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum_one.tendsto_atTop_zero)
  exact ⟨C₁, C₂, hpos₁, htc₁, hker₁, hpos₂, htc₂, hker₂, hnot,
    (isGaussian_measureEquiv_or_mutuallySingular (integral_id_hilbertGaussian 0 C₁)
      (integral_id_hilbertGaussian 0 C₂) (hcov₁ ▸ hker₁) (hcov₂ ▸ hker₂)).resolve_left hnot⟩

end Witnesses

end ProbabilityTheory
