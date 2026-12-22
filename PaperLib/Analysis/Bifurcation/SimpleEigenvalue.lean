module

public import PaperLib.Analysis.Bifurcation.LyapunovSchmidt

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Topology.Algebra.Module.Complement

/-!
# The Crandall–Rabinowitz Simple-Eigenvalue Condition and Scalar Reduction

Functional-analytic infrastructure and scalar Lyapunov–Schmidt reduction for local bifurcation from
a simple eigenvalue on real Banach spaces $E$ and $Y$: the Crandall–Rabinowitz simple-eigenvalue
predicate `IsCrandallRabinowitzAt`, dual annihilator characterizations of codimension-one range
transversality, rank-one Lyapunov–Schmidt splittings, the scalar reduced bifurcation function
`crandallRabinowitzReducedFn` and its Taylor jet at $(\mu_0, 0)$, and planar witnesses.

## Main declarations
- `Bifurcation.deriv_spatialFDeriv_apply_eq_fderiv_fderiv`, `Bifurcation.IsCrandallRabinowitzAt`,
  `Bifurcation.IsCrandallRabinowitzAt.paramKerEmbed`,
  `Bifurcation.IsCrandallRabinowitzAt.isFredholm`,
  `Bifurcation.IsCrandallRabinowitzAt.index_eq_zero`,
  `Bifurcation.isCrandallRabinowitzAt_smul_iff`,
  `Bifurcation.IsCrandallRabinowitzAt.of_spectral_family`.
- `Bifurcation.isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual`,
  `Bifurcation.crandallRabinowitzDual`, `Bifurcation.apply_transversal_ne_zero_of_ker_eq_range`,
  `Bifurcation.exists_isClosed_isCompl_span_singleton`,
  `Bifurcation.existsUnique_dual_of_isClosed_isCompl_span_singleton`,
  `Bifurcation.crandallRabinowitzDomDual`,
  `Bifurcation.isTopCompl_span_singleton_of_isClosed_isCompl`.
- `Bifurcation.crandallRabinowitzSplitting`, `Bifurcation.crandallRabinowitzReducedFn`,
  `Bifurcation.exists_rect_contDiffOn_crandallRabinowitzReducedFn`,
  `Bifurcation.deriv_deriv_crandallRabinowitzReducedFn_zero`.
- `Bifurcation.planarTranscriticalMap`, `Bifurcation.isCrandallRabinowitzAt_planarTranscriticalMap`,
  `Bifurcation.isCrandallRabinowitzAt_coupledQuadraticMap`,
  `Bifurcation.not_isCrandallRabinowitzAt_planarCubicObstruction`.

## References

* Sultan Aitzhan, Benjamin F. Akers, David M. Ambrose, *Coherent Structures in Flame Fronts*,
  arXiv:2507.20918 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. The Crandall–Rabinowitz Simple-Eigenvalue Condition -/

section SimpleEigenvalueCondition
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Mixed-derivative identification $\partial_\mu D_x F(\mu_0, x_0) v = D^2 F(\mu_0, x_0)((1, 0),
(0, v))$ for any $C^2$ operator $F : \mathbb{R} \times E \to Y$. -/
theorem deriv_spatialFDeriv_apply_eq_fderiv_fderiv {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ : E}
    (hF : ContDiffAt ℝ 2 F (μ₀, x₀)) (v : E) :
    (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F x₀) μ₀) v =
      fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (1, 0) (0, v) := by
  have hd : HasDerivAt (spatialFDeriv (𝕜 := ℝ) F x₀) (fderiv ℝ (timeFDeriv F μ₀) x₀) μ₀ :=
    hasDerivAt_spatialFDeriv (by simpa using hF)
  have hD := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have ht : HasFDerivAt (timeFDeriv F μ₀) (((ContinuousLinearMap.apply ℝ Y ((1 : ℝ), (0 : E))).comp
      (fderiv ℝ (fderiv ℝ F) (μ₀, x₀))).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ := by
    rw [timeFDeriv_eq]
    exact ((ContinuousLinearMap.apply ℝ Y ((1 : ℝ), (0 : E))).hasFDerivAt.comp (μ₀, x₀)
      hD.hasFDerivAt).comp x₀ (hasFDerivAt_prodMk_right μ₀ x₀)
  rw [hd.deriv, ht.fderiv]; exact hF.isSymmSndFDerivAt (by simp) (0, v) (1, 0)

/-- The **Crandall–Rabinowitz simple-eigenvalue condition** at $(\mu_0, 0)$ with generator $v_0$:
$C^2$ regularity at $(\mu_0, 0)$, $F(\mu, 0) = 0$ near $\mu_0$, $\ker L_0 = \mathbb{R} v_0$
($v_0 \ne 0$), closed codimension-one range $\dim_{\mathbb{R}}(Y / \mathrm{ran}\, L_0) = 1$, and
spectral transversality $L_1 v_0 \notin \mathrm{ran}\, L_0$. -/
@[expose] def IsCrandallRabinowitzAt (F : ℝ × E → Y) (μ₀ : ℝ) (v₀ : E) : Prop :=
  ContDiffAt ℝ 2 F (μ₀, 0) ∧ (∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) ∧ v₀ ≠ 0 ∧
    (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker = Submodule.span ℝ {v₀} ∧
    IsClosed ((spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range : Set Y) ∧
    Module.rank ℝ (Y ⧸ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) = 1 ∧
    (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range

/-- Definitional unfolding of `Bifurcation.IsCrandallRabinowitzAt`. -/
lemma isCrandallRabinowitzAt_def (F : ℝ × E → Y) (μ₀ : ℝ) (v₀ : E) :
    IsCrandallRabinowitzAt F μ₀ v₀ = (ContDiffAt ℝ 2 F (μ₀, 0) ∧ (∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) ∧
      v₀ ≠ 0 ∧ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker = Submodule.span ℝ {v₀} ∧
      IsClosed ((spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range : Set Y) ∧
      Module.rank ℝ (Y ⧸ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) = 1 ∧
      (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
        (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) := rfl

@[simp, grind =] lemma isCrandallRabinowitzAt_iff {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E} :
    IsCrandallRabinowitzAt F μ₀ v₀ ↔ ContDiffAt ℝ 2 F (μ₀, 0) ∧ (∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) ∧
      v₀ ≠ 0 ∧ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker = Submodule.span ℝ {v₀} ∧
      IsClosed ((spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range : Set Y) ∧
      Module.rank ℝ (Y ⧸ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) = 1 ∧
      (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
        (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := Iff.rfl

namespace IsCrandallRabinowitzAt
variable {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
lemma contDiffAt (h : IsCrandallRabinowitzAt F μ₀ v₀) : ContDiffAt ℝ 2 F (μ₀, 0) := h.1

lemma eventually_zero (h : IsCrandallRabinowitzAt F μ₀ v₀) : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0 := h.2.1

lemma apply_zero (h : IsCrandallRabinowitzAt F μ₀ v₀) : F (μ₀, 0) = 0 :=
  h.eventually_zero.self_of_nhds

lemma ne_zero (h : IsCrandallRabinowitzAt F μ₀ v₀) : v₀ ≠ 0 := h.2.2.1

lemma ker_eq (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker = Submodule.span ℝ {v₀} := h.2.2.2.1

lemma mem_ker (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    v₀ ∈ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker := h.ker_eq ▸ Submodule.mem_span_singleton_self v₀

/-- Under `IsCrandallRabinowitzAt F μ₀ v₀`, $\ker D_x F(\mu_0, 0)$ has rank $1$ over
$\mathbb{R}$. -/
theorem rank_ker_eq_one (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    Module.rank ℝ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker = 1 := by
  rw [h.ker_eq]; refine rank_eq_one ⟨v₀, Submodule.mem_span_singleton_self v₀⟩
    (fun h0 ↦ h.ne_zero (congrArg Subtype.val h0)) fun ⟨w, hw⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; exact ⟨c, rfl⟩

lemma isClosed_range (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    IsClosed ((spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range : Set Y) := h.2.2.2.2.1

lemma rank_quotient_eq_one (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    Module.rank ℝ (Y ⧸ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) = 1 := h.2.2.2.2.2.1

lemma transversal (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := h.2.2.2.2.2.2

lemma deriv_spatialFDeriv_apply_ne_zero (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ≠ 0 :=
  fun h0 ↦ h.transversal (h0 ▸ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range.zero_mem)

/-- Under `IsCrandallRabinowitzAt F μ₀ v₀`, $L_0 = D_x F(\mu_0, 0)$ has Fredholm index $0$. -/
theorem index_eq_zero (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).index = 0 := by
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    Module.finrank_eq_of_rank_eq (n := 1) (by simpa using h.rank_ker_eq_one),
    Module.finrank_eq_of_rank_eq (n := 1) (by simpa using h.rank_quotient_eq_one), sub_self]

/-- Continuous linear parameterization $(\mu, s) \mapsto (\mu, s v_0)$ of
$\mathbb{R} \times \ker D_x F(\mu_0, 0)$ along the kernel generator $v_0$. -/
@[expose] noncomputable def paramKerEmbed (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    (ℝ × ℝ) →L[ℝ] ℝ × (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.toSpanSingleton ℝ ⟨v₀, h.mem_ker⟩).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- Definitional unfolding of `IsCrandallRabinowitzAt.paramKerEmbed`. -/
theorem paramKerEmbed_def (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    h.paramKerEmbed = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ ⟨v₀, h.mem_ker⟩).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := rfl

/-- Pointwise evaluation of `paramKerEmbed`: $(\mu, s) \mapsto (\mu, s v_0)$. -/
@[simp, grind =] theorem paramKerEmbed_apply (h : IsCrandallRabinowitzAt F μ₀ v₀) (q : ℝ × ℝ) :
    h.paramKerEmbed q = (q.1, ⟨q.2 • v₀, Submodule.smul_mem _ _ h.mem_ker⟩) := rfl

/-- At $s = 0$, `paramKerEmbed` sends $(\mu, 0)$ to $(\mu, 0)$. -/
@[grind =] theorem paramKerEmbed_zero_right (h : IsCrandallRabinowitzAt F μ₀ v₀) (μ : ℝ) :
    h.paramKerEmbed (μ, 0) = (μ, 0) := by ext <;> simp
end IsCrandallRabinowitzAt
/-- Invariance of `IsCrandallRabinowitzAt` under nonzero rescaling $v_0 \mapsto c \cdot v_0$. -/
theorem isCrandallRabinowitzAt_smul_iff {F : ℝ × E → Y} {μ₀ c : ℝ} {v₀ : E} (hc : c ≠ 0) :
    IsCrandallRabinowitzAt F μ₀ (c • v₀) ↔ IsCrandallRabinowitzAt F μ₀ v₀ := by
  have hspan : Submodule.span ℝ {c • v₀} = Submodule.span ℝ {v₀} := by
    ext x; simp only [Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * c, by rw [← ha, mul_smul]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a / c, by rw [← ha, smul_smul, div_mul_cancel₀ _ hc]⟩⟩
  have hmem : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) (c • v₀) ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range ↔
      (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
        (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := by
    rw [map_smul, not_iff_not]; exact Submodule.smul_mem_iff _ hc
  rw [isCrandallRabinowitzAt_def, isCrandallRabinowitzAt_def, smul_ne_zero_iff, hspan, hmem]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ and_iff_right hc
end SimpleEigenvalueCondition

section SimpleEigenvalueBanach
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
/-- Between real Banach spaces, `IsCrandallRabinowitzAt F μ₀ v₀` implies $D_x F(\mu_0, 0)$ is
Fredholm. -/
theorem IsCrandallRabinowitzAt.isFredholm {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) : (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).IsFredholm :=
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
    (FiniteDimensional.of_rank_eq_one h.rank_ker_eq_one)
    (FiniteDimensional.of_rank_eq_one h.rank_quotient_eq_one)
end SimpleEigenvalueBanach

section SpectralFamilyConstructor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Classical spectral-family constructor**: $F(\mu, x) = (L - \mu I)x + N(\mu, x)$ on a real
Banach space $E$ with $D_x N(\mu, 0) = 0$ near $\mu_0$ and algebraically simple eigenvalue
$v_0 \notin \mathrm{ran}(L - \mu_0 I)$ satisfies `IsCrandallRabinowitzAt F μ₀ v₀`. -/
theorem IsCrandallRabinowitzAt.of_spectral_family (L : E →L[ℝ] E) {N : ℝ × E → E} {μ₀ : ℝ}
    {v₀ : E} (hN : ContDiffAt ℝ 2 N (μ₀, 0)) (hN₀ : ∀ᶠ μ in 𝓝 μ₀, N (μ, 0) = 0)
    (hdN : ∀ᶠ μ in 𝓝 μ₀, spatialFDeriv (𝕜 := ℝ) N 0 μ = 0) (hv₀ : v₀ ≠ 0)
    (hker : (L - μ₀ • ContinuousLinearMap.id ℝ E).ker = Submodule.span ℝ {v₀})
    (hcoker : Module.rank ℝ (E ⧸ (L - μ₀ • ContinuousLinearMap.id ℝ E).range) = 1)
    (hriesz : v₀ ∉ (L - μ₀ • ContinuousLinearMap.id ℝ E).range) :
    IsCrandallRabinowitzAt
      (fun p : ℝ × E ↦ (L - p.1 • ContinuousLinearMap.id ℝ E) p.2 + N p) μ₀ v₀ := by
  let F : ℝ × E → E := fun p ↦ (L - p.1 • ContinuousLinearMap.id ℝ E) p.2 + N p
  have hlin_c2 : ContDiff ℝ 2 (fun p : ℝ × E ↦ (L - p.1 • ContinuousLinearMap.id ℝ E) p.2) := by
    rw [show (fun p : ℝ × E ↦ (L - p.1 • ContinuousLinearMap.id ℝ E) p.2) =
      fun p ↦ L p.2 - p.1 • p.2 by ext p; simp]
    exact (L.contDiff.comp contDiff_snd).sub (contDiff_fst.smul contDiff_snd)
  have hN_d : ∀ᶠ μ in 𝓝 μ₀, DifferentiableAt ℝ N (μ, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (((hN.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ hp ↦
        hp.differentiableAt one_ne_zero)
  have hsp_ev : spatialFDeriv (𝕜 := ℝ) F 0 =ᶠ[𝓝 μ₀] fun μ ↦ L - μ • ContinuousLinearMap.id ℝ E := by
    filter_upwards [hN_d, hdN] with μ hNd hdNμ
    have hs : HasFDerivAt (fun x : E ↦ F (μ, x))
        ((L - μ • ContinuousLinearMap.id ℝ E) + spatialFDeriv (𝕜 := ℝ) N 0 μ) 0 :=
      (L - μ • ContinuousLinearMap.id ℝ E).hasFDerivAt.add (hasFDerivAt_timeSlice hNd)
    have hFd : DifferentiableAt ℝ F (μ, 0) := (hlin_c2.differentiable (by norm_num) (μ, 0)).add hNd
    rw [← fderiv_timeSlice hFd, hs.fderiv, hdNμ, add_zero]
  have hsp₀ := hsp_ev.self_of_nhds
  have hd_sp : _root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀ = -ContinuousLinearMap.id ℝ E := by
    rw [hsp_ev.deriv_eq]; simpa using ((hasDerivAt_const μ₀ L).sub
      ((hasDerivAt_id μ₀).smul_const (ContinuousLinearMap.id ℝ E))).deriv
  have : FiniteDimensional ℝ (E ⧸ (L - μ₀ • ContinuousLinearMap.id ℝ E).range) :=
    FiniteDimensional.of_rank_eq_one hcoker
  refine ⟨hlin_c2.contDiffAt.add hN, hN₀.mono fun μ hμ ↦ by simp [hμ], hv₀, by rw [hsp₀, hker],
    by rw [hsp₀]; exact ContinuousLinearMap.isClosed_range_of_finite_coker _,
    by rw [hsp₀, hcoker], ?_⟩
  rw [hd_sp, hsp₀, neg_apply, ContinuousLinearMap.id_apply]
  exact fun hn ↦ hriesz (by simpa using (L - μ₀ • ContinuousLinearMap.id ℝ E).range.neg_mem hn)
end SpectralFamilyConstructor

/-! ### 2. Dual Annihilator Splitting and Scalar Reduced Bifurcation Function -/

section DualHelpers
private noncomputable def spanSubmoduleEquiv {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [CompleteSpace M] (u : M) {W : Submodule ℝ M}
    (hW_cl : IsClosed (W : Set M)) (hW_disj : ∀ c : ℝ, c • u ∈ W → c = 0)
    (hW_sup : ∀ m : M, ∃ c : ℝ, m - c • u ∈ W) : (ℝ × W) ≃L[ℝ] M := by
  have : CompleteSpace W := hW_cl.completeSpace_coe
  let Φ : (ℝ × W) →L[ℝ] M := (ContinuousLinearMap.toSpanSingleton ℝ u).coprod W.subtypeL
  have hΦ (p : ℝ × W) : Φ p = p.1 • u + (p.2 : M) := rfl
  refine ContinuousLinearEquiv.ofBijective Φ ?_ ?_
  · ext ⟨c, w⟩; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ, Submodule.mem_bot,
      Prod.mk_eq_zero]
    refine ⟨fun h ↦ ?_, fun ⟨hc, hw⟩ ↦ by simp [hc, hw]⟩
    have hc0 : c = 0 := hW_disj c (by rw [eq_neg_of_add_eq_zero_left h]; exact W.neg_mem w.property)
    subst hc0; rw [zero_smul, zero_add, Submodule.coe_eq_zero] at h; exact ⟨rfl, h⟩
  · rw [LinearMap.range_eq_top]; intro m; obtain ⟨c, hc⟩ := hW_sup m
    exact ⟨(c, ⟨m - c • u, hc⟩), by simp [hΦ]⟩

private lemma existsUnique_dual_of_span_decomp {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [CompleteSpace M] (u : M) {W : Submodule ℝ M}
    (hW_cl : IsClosed (W : Set M)) (hW_disj : ∀ c : ℝ, c • u ∈ W → c = 0)
    (hW_sup : ∀ m : M, ∃ c : ℝ, m - c • u ∈ W) :
    ∃! α : M →L[ℝ] ℝ, LinearMap.ker (α : M →ₗ[ℝ] ℝ) = W ∧ α u = 1 := by
  let e := spanSubmoduleEquiv u hW_cl hW_disj hW_sup
  have he_apply (p : ℝ × W) : e p = p.1 • u + (p.2 : M) := rfl
  let α : M →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ W).comp e.symm.toContinuousLinearMap
  refine ⟨α, ⟨?_, ?_⟩, fun β ⟨hβ_ker, hβ_u⟩ ↦ ?_⟩
  · ext m; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun h0 ↦ ?_, fun hm ↦ ?_⟩
    · have he := e.apply_symm_apply m; have hfst : (e.symm m).1 = 0 := h0
      rw [he_apply, hfst, zero_smul, zero_add] at he; rw [← he]; exact (e.symm m).2.property
    · have he : e (0, ⟨m, hm⟩) = m := by simp [he_apply]
      change (e.symm m).1 = 0; rw [← he, e.symm_apply_apply]
  · have he : e (1, 0) = u := by simp [he_apply]
    change (e.symm u).1 = 1; rw [← he, e.symm_apply_apply]
  · ext m; have hm_eq : m = α m • u + ((e.symm m).2 : M) := (e.apply_symm_apply m).symm
    have hw : β ((e.symm m).2 : M) = 0 := by
      change ((e.symm m).2 : M) ∈ LinearMap.ker (β : M →ₗ[ℝ] ℝ); rw [hβ_ker]; exact
          (e.symm m).2.property
    conv_lhs => rw [hm_eq]
    rw [map_add, map_smul, hβ_u, hw, smul_eq_mul, mul_one, add_zero]
end DualHelpers

section DualAnnihilator
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
/-- **Dual characterization of codimension-one transversality**: $\mathrm{ran}\, L_0$ is closed of
codimension $1$ with $y_1 \notin \mathrm{ran}\, L_0$ iff there exists a unique $\ell_0 \in Y^*$
with $\ker \ell_0 = \mathrm{ran}\, L_0$ and $\ell_0(y_1) = 1$. -/
theorem isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
    (L₀ : E →L[ℝ] Y) (y₁ : Y) :
    (IsClosed (L₀.range : Set Y) ∧ Module.rank ℝ (Y ⧸ L₀.range) = 1 ∧ y₁ ∉ L₀.range) ↔
      ∃! ℓ₀ : Y →L[ℝ] ℝ, LinearMap.ker (ℓ₀ : Y →ₗ[ℝ] ℝ) = L₀.range ∧ ℓ₀ y₁ = 1 := by
  constructor
  · rintro ⟨hcl, hrk, hy₁⟩
    have hq_ne : Submodule.Quotient.mk (p := L₀.range) y₁ ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    refine existsUnique_dual_of_span_decomp y₁ hcl
      (fun c hc ↦ by
        by_contra hne
        exact hy₁ (by simpa [inv_smul_smul₀ hne] using L₀.range.smul_mem c⁻¹ hc))
      (fun y ↦ ?_)
    obtain ⟨q₀, -, hq₀_sp⟩ := (rank_eq_one_iff (K := ℝ) (V := Y ⧸ L₀.range)).mp hrk
    obtain ⟨c₁, hc₁⟩ := hq₀_sp (Submodule.Quotient.mk (p := L₀.range) y₁)
    have hc₁_ne : c₁ ≠ 0 := by rintro rfl; rw [zero_smul] at hc₁; exact hq_ne hc₁.symm
    obtain ⟨c, hc⟩ := hq₀_sp (Submodule.Quotient.mk (p := L₀.range) y)
    refine ⟨c / c₁, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      ← hc, ← hc₁, smul_smul, div_mul_cancel₀ _ hc₁_ne, sub_self]
  · rintro ⟨ℓ₀, ⟨hker, hy₁⟩, -⟩
    refine ⟨hker ▸ ContinuousLinearMap.isClosed_ker ℓ₀, ?_, fun h ↦ ?_⟩
    · refine rank_eq_one (Submodule.Quotient.mk (p := L₀.range) y₁)
        (by rw [ne_eq, Submodule.Quotient.mk_eq_zero, ← hker]
            intro h0; change ℓ₀ y₁ = 0 at h0; linarith)
        fun q ↦ ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L₀.range q; refine ⟨ℓ₀ y, ?_⟩
      rw [← Submodule.Quotient.mk_smul, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero, ← hker]
      change ℓ₀ (y - ℓ₀ y • y₁) = 0; rw [map_sub, map_smul, hy₁, smul_eq_mul, mul_one, sub_self]
    · rw [← hker] at h; change ℓ₀ y₁ = 0 at h; linarith

/-- Unique functional $\ell_0 \in Y^*$ with $\ker \ell_0 = \mathrm{ran}\, L_0$ and
$\ell_0(L_1 v_0) = 1$. -/
noncomputable def crandallRabinowitzDual {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) : Y →L[ℝ] ℝ :=
  ((isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
    (spatialFDeriv (𝕜 := ℝ) F 0 μ₀) ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)).mp
    ⟨h.isClosed_range, h.rank_quotient_eq_one, h.transversal⟩).choose

/-- Defining `ExistsUnique.choose` unfolding of `crandallRabinowitzDual`. -/
theorem crandallRabinowitzDual_def {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) : crandallRabinowitzDual h =
      ((isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
        (spatialFDeriv (𝕜 := ℝ) F 0 μ₀) ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)).mp
        ⟨h.isClosed_range, h.rank_quotient_eq_one, h.transversal⟩).choose := by rfl

/-- Defining kernel and normalization properties of `crandallRabinowitzDual`. -/
theorem crandallRabinowitzDual_spec {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    LinearMap.ker (crandallRabinowitzDual h : Y →ₗ[ℝ] ℝ) =
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range ∧
      crandallRabinowitzDual h ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) = 1 :=
  ((isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
    (spatialFDeriv (𝕜 := ℝ) F 0 μ₀) ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)).mp
    ⟨h.isClosed_range, h.rank_quotient_eq_one, h.transversal⟩).choose_spec.1

/-- The kernel of `crandallRabinowitzDual h` equals $\mathrm{ran}\, D_x F(\mu_0, 0)$. -/
@[simp, grind =] theorem ker_crandallRabinowitzDual {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    LinearMap.ker (crandallRabinowitzDual h : Y →ₗ[ℝ] ℝ) =
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := (crandallRabinowitzDual_spec h).1

/-- Normalization of `crandallRabinowitzDual h` on the transversal vector $L_1 v_0$. -/
@[simp, grind =] theorem crandallRabinowitzDual_apply_transversal {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    crandallRabinowitzDual h ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) = 1 :=
  (crandallRabinowitzDual_spec h).2

/-- Uniqueness of `crandallRabinowitzDual` among continuous linear functionals annihilating
$\mathrm{ran}\, L_0$ and normalized to $1$ on $L_1 v_0$. -/
theorem crandallRabinowitzDual_unique {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {ℓ : Y →L[ℝ] ℝ}
    (hker : LinearMap.ker (ℓ : Y →ₗ[ℝ] ℝ) = (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range)
    (hval : ℓ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) = 1) :
    ℓ = crandallRabinowitzDual h :=
  ((isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
    (spatialFDeriv (𝕜 := ℝ) F 0 μ₀) ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)).mp
    ⟨h.isClosed_range, h.rank_quotient_eq_one, h.transversal⟩).choose_spec.2 ℓ ⟨hker, hval⟩

/-- Any functional $\ell_0 \in Y^*$ with $\ker \ell_0 = \mathrm{ran}\, L_0$ takes a nonzero value on
$L_1 v_0$ and rescales to `crandallRabinowitzDual h`. -/
theorem apply_transversal_ne_zero_of_ker_eq_range {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {ℓ₀ : Y →L[ℝ] ℝ}
    (hker : LinearMap.ker (ℓ₀ : Y →ₗ[ℝ] ℝ) = (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    ℓ₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) ≠ 0 ∧
      (ℓ₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀))⁻¹ • ℓ₀ =
        crandallRabinowitzDual h := by
  have hne : ℓ₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) ≠ 0 := by
    intro h0; apply h.transversal; rw [← hker]; exact h0
  refine ⟨hne, crandallRabinowitzDual_unique h ?_ (by simp [inv_mul_cancel₀ hne])⟩
  ext y; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply,
    smul_eq_mul, mul_eq_zero, inv_eq_zero]
  rw [or_iff_right hne, ← hker]; rfl
end DualAnnihilator

section DomComplement
/-- **Hahn–Banach existence of a closed complement to a line** $\mathbb{R} v_0$ ($v_0 \ne 0$). -/
theorem exists_isClosed_isCompl_span_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ∃ Z : Submodule ℝ E, IsClosed (Z : Set E) ∧ IsCompl (Submodule.span ℝ {v₀}) Z := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)
  let φ₀ : E →L[ℝ] ℝ := (‖v₀‖⁻¹ : ℝ) • g
  let ψE : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v₀
  have hE : ψE.range = Submodule.span ℝ {v₀} := by ext x; simp [ψE, Submodule.mem_span_singleton]
  exact ⟨φ₀.ker, ContinuousLinearMap.isClosed_ker φ₀,
    (hE ▸ ψE.isTopCompl_range_ker_of_leftInverse φ₀
      (fun c ↦ by simp [ψE, φ₀, hg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)])).isCompl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Any closed complement $Z$ of $\mathbb{R} v_0$ ($v_0 \ne 0$) in a Banach space $E$ determines a
unique $\varphi_0 \in E^*$ with $\varphi_0(v_0) = 1$ and $\ker \varphi_0 = Z$. -/
theorem existsUnique_dual_of_isClosed_isCompl_span_singleton {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    ∃! φ₀ : E →L[ℝ] ℝ, φ₀ v₀ = 1 ∧ LinearMap.ker (φ₀ : E →ₗ[ℝ] ℝ) = Z := by
  obtain ⟨φ₀, ⟨hker, hv⟩, huniq⟩ := existsUnique_dual_of_span_decomp v₀ hZ_cl
    (fun c hc ↦ (smul_eq_zero.mp (Submodule.disjoint_def.mp hZ_compl.disjoint (c • v₀)
      (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hc)).resolve_right hv₀)
    (fun x ↦ by
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp
        (hZ_compl.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; exact ⟨c, by simpa using hz⟩)
  exact ⟨φ₀, ⟨hv, hker⟩, fun φ₁ ⟨h1, h2⟩ ↦ huniq φ₁ ⟨h2, h1⟩⟩

/-- Unique functional $\varphi_0 \in E^*$ with $\varphi_0(v_0) = 1$ and $\ker \varphi_0 = Z$. -/
noncomputable def crandallRabinowitzDomDual {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) : E →L[ℝ] ℝ :=
  (existsUnique_dual_of_isClosed_isCompl_span_singleton hv₀ hZ_cl hZ_compl).choose

/-- Defining `ExistsUnique.choose` unfolding of `crandallRabinowitzDomDual`. -/
theorem crandallRabinowitzDomDual_def {v₀ : E} (hv₀ : v₀ ≠ 0) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl =
      (existsUnique_dual_of_isClosed_isCompl_span_singleton hv₀ hZ_cl hZ_compl).choose := by rfl

/-- Normalization of `crandallRabinowitzDomDual` on the kernel generator $v_0$. -/
@[simp, grind =] theorem crandallRabinowitzDomDual_apply_self {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl v₀ = 1 :=
  (existsUnique_dual_of_isClosed_isCompl_span_singleton hv₀ hZ_cl hZ_compl).choose_spec.1.1

/-- The kernel of `crandallRabinowitzDomDual` equals the chosen closed complement $Z$. -/
@[simp, grind =] theorem ker_crandallRabinowitzDomDual {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    LinearMap.ker (crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl : E →ₗ[ℝ] ℝ) = Z :=
  (existsUnique_dual_of_isClosed_isCompl_span_singleton hv₀ hZ_cl hZ_compl).choose_spec.1.2

/-- `crandallRabinowitzDomDual` vanishes on every element $z \in Z$. -/
@[simp] theorem crandallRabinowitzDomDual_apply_of_mem {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) {z : E} (hz : z ∈ Z) :
    crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl z = 0 := by
  change z ∈ LinearMap.ker (crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl : E →ₗ[ℝ] ℝ)
  rwa [ker_crandallRabinowitzDomDual]

/-- Uniqueness of `crandallRabinowitzDomDual` among continuous linear functionals taking $1$ on
$v_0$ with kernel $Z$. -/
theorem crandallRabinowitzDomDual_unique {v₀ : E} (hv₀ : v₀ ≠ 0) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) {φ : E →L[ℝ] ℝ}
    (hval : φ v₀ = 1) (hker : LinearMap.ker (φ : E →ₗ[ℝ] ℝ) = Z) :
    φ = crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl :=
  (existsUnique_dual_of_isClosed_isCompl_span_singleton hv₀ hZ_cl hZ_compl).choose_spec.2
    φ ⟨hval, hker⟩

/-- Any closed complement $Z$ of $\mathbb{R} v_0$ ($v_0 \ne 0$) in a Banach space $E$ is a
topological complement (`Submodule.IsTopCompl`). -/
theorem isTopCompl_span_singleton_of_isClosed_isCompl {v₀ : E} (hv₀ : v₀ ≠ 0)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    Submodule.IsTopCompl (Submodule.span ℝ {v₀}) Z := by
  let φ₀ := crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl
  let ψE := ContinuousLinearMap.toSpanSingleton ℝ v₀
  have hE : ψE.range = Submodule.span ℝ {v₀} := by ext x; simp [ψE, Submodule.mem_span_singleton]
  have htop : Submodule.IsTopCompl (Submodule.span ℝ {v₀}) φ₀.ker :=
    hE ▸ ψE.isTopCompl_range_ker_of_leftInverse φ₀ (fun c ↦ by simp [ψE, φ₀])
  rwa [ker_crandallRabinowitzDomDual hv₀ hZ_cl hZ_compl] at htop
end DomComplement

section ScalarReduction
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
/-- Rank-one Lyapunov–Schmidt splitting for `IsCrandallRabinowitzAt F μ₀ v₀` and closed complement
$Z$ of $\mathbb{R} v_0$, with `domCompl = Z` and `codomCompl = span ℝ {L₁ v₀}`. -/
@[expose] noncomputable def crandallRabinowitzSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := ℝ) F 0 μ₀) where
  domCompl := Z
  codomCompl := Submodule.span ℝ {(_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀}
  isTopCompl_dom := h.ker_eq.symm ▸ isTopCompl_span_singleton_of_isClosed_isCompl h.ne_zero
    hZ_cl hZ_compl
  isTopCompl_codom :=
    let ψY := ContinuousLinearMap.toSpanSingleton ℝ
      ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀)
    have hY : ψY.range = Submodule.span ℝ {(_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀} := by
      ext y; simp [ψY, Submodule.mem_span_singleton]
    (ker_crandallRabinowitzDual h) ▸ hY ▸
      ψY.isTopCompl_range_ker_of_leftInverse (crandallRabinowitzDual h)
        (fun c ↦ by simp [ψY, crandallRabinowitzDual_apply_transversal h])
  equivRange :=
    have hdom := h.ker_eq.symm ▸ isTopCompl_span_singleton_of_isClosed_isCompl h.ne_zero
      hZ_cl hZ_compl
    have : CompleteSpace Z := hZ_cl.completeSpace_coe
    have : CompleteSpace (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := h.isClosed_range.completeSpace_coe
    ContinuousLinearEquiv.ofBijective
      (((spatialFDeriv (𝕜 := ℝ) F 0 μ₀).domRestrict Z).codRestrict _ (fun w ↦ ⟨w, rfl⟩))
      (by ext w; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
          exact ⟨fun hw ↦ Submodule.coe_eq_zero.mp (Submodule.disjoint_def.mp hdom.isCompl.disjoint
            (w : E) (congrArg Subtype.val hw) w.property), fun hw ↦ by simp [hw]⟩)
      (by rw [LinearMap.range_eq_top]; rintro ⟨_, ⟨x, rfl⟩⟩
          exact ⟨Z.projectionOntoL _ hdom.symm x,
            Subtype.ext (ContinuousLinearMap.apply_projectionL_ker _ hdom.symm x)⟩)
  coe_equivRange _ := rfl

/-- The domain complement of `crandallRabinowitzSplitting` is $Z$. -/
@[simp, grind =] theorem domCompl_crandallRabinowitzSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    (crandallRabinowitzSplitting h hZ_cl hZ_compl).domCompl = Z := rfl

/-- The codomain complement of `crandallRabinowitzSplitting` is $\mathbb{R} \cdot L_1 v_0$. -/
@[simp, grind =] theorem codomCompl_crandallRabinowitzSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    (crandallRabinowitzSplitting h hZ_cl hZ_compl).codomCompl =
      Submodule.span ℝ {(_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀} := rfl

/-- Evaluation of `projCoker` for `crandallRabinowitzSplitting` along `L₁ v₀`. -/
@[grind =] theorem coe_projCoker_crandallRabinowitzSplitting {F : ℝ × E → Y} {μ₀ : ℝ}
    {v₀ : E} (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (y : Y) :
    ((crandallRabinowitzSplitting h hZ_cl hZ_compl).projCoker y : Y) =
      crandallRabinowitzDual h y • (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  let y₁ := (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀
  have hy_sub : y - crandallRabinowitzDual h y • y₁ ∈ (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range := by
    rw [← ker_crandallRabinowitzDual h]
    change crandallRabinowitzDual h (y - crandallRabinowitzDual h y • y₁) = 0
    rw [map_sub, map_smul, crandallRabinowitzDual_apply_transversal h, smul_eq_mul, mul_one,
      sub_self]
  have hy_span : crandallRabinowitzDual h y • y₁ ∈ S.codomCompl :=
    Submodule.mem_span_singleton.mpr ⟨crandallRabinowitzDual h y, rfl⟩
  calc (S.projCoker y : Y) = (S.projCoker (crandallRabinowitzDual h y • y₁) : Y) +
        (S.projCoker (y - crandallRabinowitzDual h y • y₁) : Y) := by
        rw [← Submodule.coe_add, ← map_add, add_sub_cancel]
    _ = crandallRabinowitzDual h y • y₁ := by
        rw [congrArg Subtype.val (S.projCoker_apply_codomCompl ⟨_, hy_span⟩),
          S.projCoker_apply_eq_zero_iff.mpr hy_sub, Submodule.coe_zero, add_zero]

/-- `crandallRabinowitzDual` is invariant under the cokernel projection `projCoker`. -/
theorem crandallRabinowitzDual_projCoker {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (y : Y) :
    crandallRabinowitzDual h ((crandallRabinowitzSplitting h hZ_cl hZ_compl).projCoker y : Y) =
      crandallRabinowitzDual h y := by
  rw [coe_projCoker_crandallRabinowitzSplitting, map_smul,
    crandallRabinowitzDual_apply_transversal, smul_eq_mul, mul_one]

/-- Evaluation of `projKer` for `crandallRabinowitzSplitting` along `v₀`. -/
@[grind =] theorem coe_projKer_crandallRabinowitzSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) {Z : Submodule ℝ E}
    (hZ_cl : IsClosed (Z : Set E)) (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (x : E) :
    ((crandallRabinowitzSplitting h hZ_cl hZ_compl).projKer x : E) =
      crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl x • v₀ := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  let φ₀ := crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl
  have hx_z : x - φ₀ x • v₀ ∈ Z := by
    rw [← ker_crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl]
    change φ₀ (x - φ₀ x • v₀) = 0
    rw [map_sub, map_smul, crandallRabinowitzDomDual_apply_self, smul_eq_mul, mul_one, sub_self]
  calc (S.projKer x : E) =
        (S.projKer (⟨φ₀ x • v₀, Submodule.smul_mem _ _ h.mem_ker⟩ :
          (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker) : E) +
        (S.projKer (⟨x - φ₀ x • v₀, hx_z⟩ : S.domCompl) : E) := by
        rw [← Submodule.coe_add, ← map_add]; congr 2; exact (add_sub_cancel _ _).symm
    _ = φ₀ x • v₀ := by
        rw [S.projKer_apply_ker, S.projKer_apply_domCompl, Submodule.coe_zero, add_zero]

/-- The **scalar reduced bifurcation function**
$f(\mu, s) = \ell_0\bigl(F(\mu, s v_0 + \psi(\mu, s v_0))\bigr)$ on $\mathbb{R} \times
\mathbb{R}$. -/
noncomputable def crandallRabinowitzReducedFn {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ}
    {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (q : ℝ × ℝ) : ℝ :=
  crandallRabinowitzDual h (F (q.1, q.2 • v₀ +
    ((crandallRabinowitzSplitting h hZ_cl hZ_compl).complementMap hU hmem hF
      (WithTop.coe_ne_zero.mpr (by simp)) (h.paramKerEmbed q) : E)))

/-- Explicit formula unfolding `crandallRabinowitzReducedFn` at $(\mu, s)$. -/
theorem crandallRabinowitzReducedFn_def {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ}
    {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (μ s : ℝ) :
    crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ, s) =
      crandallRabinowitzDual h (F (μ, s • v₀ +
        ((crandallRabinowitzSplitting h hZ_cl hZ_compl).complementMap hU hmem hF
          (WithTop.coe_ne_zero.mpr (by simp)) (h.paramKerEmbed (μ, s)) : E))) := by rfl

/-- Evaluation of `crandallRabinowitzReducedFn` via `crandallRabinowitzDual` applied to the
Lyapunov–Schmidt `reducedMap`. -/
theorem crandallRabinowitzReducedFn_eq_dual_reducedMap {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (q : ℝ × ℝ) :
    crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl q =
      crandallRabinowitzDual h (((crandallRabinowitzSplitting h hZ_cl hZ_compl).reducedMap
        hU hmem hF (WithTop.coe_ne_zero.mpr (by simp)) (h.paramKerEmbed q) : Y)) := by
  rw [LyapunovSchmidtSplitting.reducedMap_def, crandallRabinowitzDual_projCoker]
  simp [crandallRabinowitzReducedFn]

/-- Relation $\Phi(\mu, s v_0) = f(\mu, s) \cdot L_1 v_0$ between the Lyapunov–Schmidt reduced map
and the scalar reduced bifurcation function. -/
theorem coe_reducedMap_eq_crandallRabinowitzReducedFn_smul {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (μ s : ℝ) :
    (((crandallRabinowitzSplitting h hZ_cl hZ_compl).reducedMap hU hmem hF
        (WithTop.coe_ne_zero.mpr (by simp))
        (μ, ⟨s • v₀, Submodule.smul_mem _ _ h.mem_ker⟩) :
      (crandallRabinowitzSplitting h hZ_cl hZ_compl).codomCompl) : Y) =
      crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ, s) •
        (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ := by
  rw [LyapunovSchmidtSplitting.reducedMap_def, coe_projCoker_crandallRabinowitzSplitting,
    crandallRabinowitzReducedFn_def, zero_add]; rfl

/-- Vanishing of the Lyapunov–Schmidt `reducedMap` at $(\mu, s v_0)$ is equivalent to vanishing of
the scalar reduced bifurcation function `crandallRabinowitzReducedFn` at $(\mu, s)$. -/
@[simp, grind =] theorem reducedMap_eq_zero_iff_crandallRabinowitzReducedFn {F : ℝ × E → Y}
    {U : Set (ℝ × E)} {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (μ s : ℝ) :
    (crandallRabinowitzSplitting h hZ_cl hZ_compl).reducedMap hU hmem hF
        (WithTop.coe_ne_zero.mpr (by simp))
        (μ, ⟨s • v₀, Submodule.smul_mem _ _ h.mem_ker⟩) = 0 ↔
      crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ, s) = 0 := by
  rw [← Submodule.coe_eq_zero, coe_reducedMap_eq_crandallRabinowitzReducedFn_smul, smul_eq_zero]
  exact or_iff_left h.deriv_spatialFDeriv_apply_ne_zero

/-- At the base point $(\mu_0, 0)$, the scalar reduced bifurcation function vanishes. -/
@[simp, grind =] theorem crandallRabinowitzReducedFn_base {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ₀, 0) = 0 := by
  rw [crandallRabinowitzReducedFn_eq_dual_reducedMap, h.paramKerEmbed_zero_right,
    LyapunovSchmidtSplitting.reducedMap_base _ hU hmem hF _ h.apply_zero,
    Submodule.coe_zero, map_zero]

private lemma fderiv_fderiv_crandallRabinowitzReducedFn_apply {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (p₁ p₂ : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl)) (μ₀, 0) p₁ p₂ =
      crandallRabinowitzDual h
        (((fderiv ℝ (fderiv ℝ ((crandallRabinowitzSplitting h hZ_cl hZ_compl).reducedMap hU hmem hF
            (WithTop.coe_ne_zero.mpr (by simp)))) (μ₀, 0) (h.paramKerEmbed p₁)
            (h.paramKerEmbed p₂) :
          (crandallRabinowitzSplitting h hZ_cl hZ_compl).codomCompl) : Y)) := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hk2 : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr (add_le_add_left hk 1)
  let L_out : S.codomCompl →L[ℝ] ℝ := (crandallRabinowitzDual h).comp S.codomCompl.subtypeL
  have hemb_0 := h.paramKerEmbed_zero_right μ₀
  have hΦ_at2 : ContDiffAt ℝ 2 (S.reducedMap hU hmem hF hk0) (μ₀, 0) :=
    (S.contDiffAt_reducedMap_base hU hmem hF hk0).of_le hk2
  let Ψ := S.reducedMap hU hmem hF hk0 ∘ h.paramKerEmbed
  have hΨ_at2 : ContDiffAt ℝ 2 Ψ (μ₀, 0) :=
    (hemb_0 ▸ hΦ_at2).comp (μ₀, 0) h.paramKerEmbed.contDiff.contDiffAt
  have hL2 : fderiv ℝ (fderiv ℝ L_out) (Ψ (μ₀, 0)) = 0 := by
    rw [show fderiv ℝ L_out = fun _ ↦ L_out from funext fun _ ↦ L_out.fderiv, fderiv_const_apply]
  have hcrit : fderiv ℝ (S.reducedMap hU hmem hF hk0) (h.paramKerEmbed (μ₀, 0)) = 0 := by
    rw [hemb_0]; exact S.fderiv_reducedMap_zero hU hmem hF (one_le_two.trans hk2) h.eventually_zero
  have hf_eq : crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl = L_out ∘ Ψ :=
    funext (crandallRabinowitzReducedFn_eq_dual_reducedMap hU hmem hF h hZ_cl hZ_compl)
  rw [hf_eq, TauCeti.fderiv_fderiv_comp_apply L_out.contDiff.contDiffAt hΨ_at2 p₁ p₂, hL2,
    L_out.fderiv, zero_apply, zero_apply, zero_add,
    TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero (hemb_0 ▸ hΦ_at2)
      h.paramKerEmbed.contDiff.contDiffAt hcrit p₁ p₂, hemb_0, h.paramKerEmbed.fderiv]
  rfl

/-- **Scalar Lyapunov–Schmidt jet lemma**: on an open rectangle
$(\mu_0 - \eta, \mu_0 + \eta) \times (-\delta, \delta)$, `crandallRabinowitzReducedFn` is
$C^{k+1}$ ($1 \le k$) and satisfies $\Phi(\mu, s v_0) = f(\mu, s) \cdot L_1 v_0$,
$f(\mu, 0) = 0$, $\partial_s f(\mu_0, 0) = 0$, and $\partial_\mu \partial_s f(\mu_0, 0) = 1$. -/
theorem exists_rect_contDiffOn_crandallRabinowitzReducedFn {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    let f := crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ),
      ContDiffOn ℝ (k + 1 : ℕ∞) f (Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-δ) δ) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-δ) δ,
        (((crandallRabinowitzSplitting h hZ_cl hZ_compl).reducedMap hU hmem hF
            (WithTop.coe_ne_zero.mpr (by simp))
            (μ, ⟨s • v₀, Submodule.smul_mem _ _ h.mem_ker⟩) :
          (crandallRabinowitzSplitting h hZ_cl hZ_compl).codomCompl) : Y) =
          f (μ, s) • (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), f (μ, 0) = 0) ∧
      _root_.deriv (fun s ↦ f (μ₀, s)) 0 = 0 ∧
      _root_.deriv (fun μ ↦ _root_.deriv (fun s ↦ f (μ, s)) 0) μ₀ = 1 := by
  intro f; let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hk2 : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr (add_le_add_left hk 1)
  obtain ⟨U₀, -, hU₀_open, hμU₀, -, -, -, hΦ_cd, -, -⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hU hmem hF hk0 h.apply_zero
  have hemb_0 := h.paramKerEmbed_zero_right μ₀
  have hpre : h.paramKerEmbed ⁻¹' U₀ ∈ 𝓝 (μ₀, (0 : ℝ)) :=
    (hU₀_open.preimage h.paramKerEmbed.continuous).mem_nhds (by simpa [hemb_0] using hμU₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre; obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hA (S.eventually_reducedMap_zero_of_trivial hU hmem hF hk0 h.eventually_zero))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hB
  let L_out : S.codomCompl →L[ℝ] ℝ := (crandallRabinowitzDual h).comp S.codomCompl.subtypeL
  have hf_eq : f = L_out ∘ S.reducedMap hU hmem hF hk0 ∘ h.paramKerEmbed :=
    funext (crandallRabinowitzReducedFn_eq_dual_reducedMap hU hmem hF h hZ_cl hZ_compl)
  have hR_sub : Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-δ) δ ⊆ h.paramKerEmbed ⁻¹' U₀ :=
    fun ⟨μ, s⟩ ⟨hμ, hs⟩ ↦ hAB ⟨(hη_sub (by rwa [Real.ball_eq_Ioo])).1,
      hδ_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩
  have hf_cd : ContDiffOn ℝ (k + 1 : ℕ∞) f (Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-δ) δ) := by
    rw [hf_eq]; exact L_out.contDiff.comp_contDiffOn
      (hΦ_cd.comp h.paramKerEmbed.contDiff.contDiffOn hR_sub)
  have hf_at2 : ContDiffAt ℝ 2 f (μ₀, 0) :=
    (hf_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).of_le hk2
  have hΦ_at2 : ContDiffAt ℝ 2 (S.reducedMap hU hmem hF hk0) (μ₀, 0) :=
    (S.contDiffAt_reducedMap_base hU hmem hF hk0).of_le hk2
  have hds0 : _root_.deriv (fun s ↦ f (μ₀, s)) 0 = 0 := by
    have huncurry : Function.uncurry (fun μ s ↦ f (μ, s)) = f := rfl
    rw [(TauCeti.hasDerivAt_timeSlice_uncurry (u := fun μ s ↦ f (μ, s))
      (hf_at2.differentiableAt (by norm_num))).deriv, huncurry]
    have hΦ_d : HasFDerivAt (S.reducedMap hU hmem hF hk0)
        (fderiv ℝ (S.reducedMap hU hmem hF hk0) (μ₀, 0)) (h.paramKerEmbed (μ₀, 0)) := by
      rw [hemb_0]; exact (hΦ_at2.differentiableAt (by norm_num)).hasFDerivAt
    have hdf : HasFDerivAt f
        (L_out.comp ((fderiv ℝ (S.reducedMap hU hmem hF hk0) (μ₀, 0)).comp h.paramKerEmbed))
        (μ₀, 0) := by
      rw [hf_eq]; exact L_out.hasFDerivAt.comp (μ₀, 0) (hΦ_d.comp (μ₀, 0)
        h.paramKerEmbed.hasFDerivAt)
    rw [hdf.fderiv, S.fderiv_reducedMap_zero hU hmem hF (one_le_two.trans hk2) h.eventually_zero]
    simp
  have hmix : _root_.deriv (fun μ ↦ _root_.deriv (fun s ↦ f (μ, s)) 0) μ₀ = 1 := by
    rw [deriv_deriv_comm (by simpa using hf_at2), TauCeti.deriv_deriv_slice_left hf_at2 (by simp),
      fderiv_fderiv_crandallRabinowitzReducedFn_apply hU hmem hk hF h hZ_cl hZ_compl (1, 0) (0, 1),
      h.paramKerEmbed_zero_right 1,
      show h.paramKerEmbed (0, 1) = (0, ⟨v₀, h.mem_ker⟩) by ext <;> simp,
      S.fderiv_fderiv_reducedMap_inl_inr hU hmem hF hk2 h.eventually_zero 1 ⟨v₀, h.mem_ker⟩,
      crandallRabinowitzDual_projCoker,
      ← deriv_spatialFDeriv_apply_eq_fderiv_fderiv h.contDiffAt v₀,
      crandallRabinowitzDual_apply_transversal]
  refine ⟨η, hη, δ, hδ, hf_cd,
    fun μ _ s _ ↦ coe_reducedMap_eq_crandallRabinowitzReducedFn_smul hU hmem hF h hZ_cl hZ_compl
      μ s, fun μ hμ ↦ ?_, hds0, hmix⟩
  have h0Φ : S.reducedMap hU hmem hF hk0 (μ, 0) = 0 := (hη_sub (by rwa [Real.ball_eq_Ioo])).2
  change f (μ, 0) = 0; rw [hf_eq]
  simp only [Function.comp_apply, h.paramKerEmbed_zero_right μ, h0Φ, map_zero]

/-- Second spatial derivative $\partial_s^2 f(\mu_0, 0) = \ell_0(D^2_{x,x} F(\mu_0, 0)(v_0, v_0))$
of `crandallRabinowitzReducedFn` at $(\mu_0, 0)$ for $1 \le k$. -/
theorem deriv_deriv_crandallRabinowitzReducedFn_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    _root_.deriv (_root_.deriv (fun s ↦
      crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ₀, s))) 0 =
        crandallRabinowitzDual h (fderiv ℝ (fderiv ℝ F) (μ₀, 0) (0, v₀) (0, v₀)) := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  let f := crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl
  have hk2 : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr (add_le_add_left hk 1)
  obtain ⟨η, hη, δ, hδ, hf_cd, -, -, -, -⟩ :=
    exists_rect_contDiffOn_crandallRabinowitzReducedFn hU hmem hk hF h hZ_cl hZ_compl
  have hf_at2 : ContDiffAt ℝ 2 f (μ₀, 0) := (hf_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).of_le hk2
  have hs := TauCeti.fderiv_fderiv_slice_right_apply hf_at2 1 1
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs
  have hdd : _root_.deriv (_root_.deriv (fun s ↦ f (μ₀, s))) 0 =
      fderiv ℝ (fderiv ℝ f) (μ₀, 0) (0, 1) (0, 1) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hs
  rw [hdd, fderiv_fderiv_crandallRabinowitzReducedFn_apply hU hmem hk hF h hZ_cl hZ_compl
      (0, 1) (0, 1),
    show h.paramKerEmbed (0, 1) = (0, ⟨v₀, h.mem_ker⟩) by ext <;> simp,
    S.fderiv_fderiv_reducedMap_inr_inr hU hmem hF hk2 h.eventually_zero,
    crandallRabinowitzDual_projCoker]
end ScalarReduction

/-! ### 3. Domain-Authentic Planar Witnesses on $\mathbb{R} \times \mathbb{R}^2$ -/

section PlanarWitnesses
private lemma fderiv_quad_planar
    (L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (∀ q, fderiv ℝ (fun p ↦ L p + B p p) q = L + (B + B.flip) q) ∧
    (∀ q, fderiv ℝ (fderiv ℝ (fun p ↦ L p + B p p)) q = B + B.flip) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p ↦ L p + B p p))) = 0 := by
  have hd1 : ∀ q, fderiv ℝ (fun p ↦ L p + B p p) q = L + (B + B.flip) q := fun q ↦ by
    have hb : HasFDerivAt (fun p ↦ B p p) ((B + B.flip) q) q := by
      simpa [add_comm] using (B.hasFDerivAt (x := q)).clm_apply (hasFDerivAt_id q)
    exact (L.hasFDerivAt.add hb).fderiv
  have hd2 : ∀ q, fderiv ℝ (fderiv ℝ (fun p ↦ L p + B p p)) q = B + B.flip := fun q ↦ by
    rw [funext hd1]; exact (((B + B.flip).hasFDerivAt (x := q)).const_add L).fderiv
  refine ⟨hd1, hd2, funext fun q ↦ ?_⟩
  rw [funext hd2, fderiv_const_apply]; rfl

/-- The coordinate line $\mathbb{R} e_0$ and the coordinate hyperplane $\ker \pi_0$ are
complementary subspaces in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompl_span_single_zero_ker_proj_zero :
    IsCompl (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) := by
  let ψE := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hE : ψE.range = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
    ext x; simp [ψE, Submodule.mem_span_singleton]
  exact (hE ▸ ψE.isTopCompl_range_ker_of_leftInverse π₀ (fun c ↦ by simp [ψE, π₀])).isCompl

/-- The kernel of the first coordinate projection on `EuclideanSpace ℝ (Fin 2)` equals the range of
the second coordinate projection $x \mapsto x_1 e_1$. -/
theorem ker_proj_zero_eq_range_smulRight_proj_one :
    LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) =
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).range := by
  ext y; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  refine ⟨fun hy0 ↦ ⟨y, ?_⟩, fun ⟨x, hx⟩ ↦ by subst hx; simp⟩
  have hy0' : y 0 = 0 := hy0; ext i; fin_cases i <;> simp [hy0']

private lemma ker_and_coker_proj1_planar :
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    e₀ ≠ 0 ∧ L₀.ker = Submodule.span ℝ {e₀} ∧
      IsClosed (L₀.range : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Module.rank ℝ (EuclideanSpace ℝ (Fin 2) ⧸ L₀.range) = 1 ∧ e₀ ∉ L₀.range := by
  intro L₀ e₀
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) h; norm_num [e₀] at h0
  have hker : L₀.ker = Submodule.span ℝ {e₀} := by
    ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp [L₀, e₀]⟩
    have hx1 : x 1 = 0 := by simpa [L₀] using congrArg (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hx
    ext i; fin_cases i <;> simp [e₀, hx1]
  have hex : ∃! ℓ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      LinearMap.ker (ℓ₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) = L₀.range ∧ ℓ₀ e₀ = 1 := by
    refine ⟨EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
      ⟨ker_proj_zero_eq_range_smulRight_proj_one, by simp [e₀]⟩, fun ℓ₁ ⟨h1, h2⟩ ↦ ?_⟩
    ext y
    have hy_eq : y = y 0 • e₀ + y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [e₀]
    have hmem1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ L₀.range :=
      ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), by ext i; fin_cases i <;> simp [L₀]⟩
    have hℓ₁_e1 : ℓ₁ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
      change _ ∈ LinearMap.ker (ℓ₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ); rwa [h1]
    conv_lhs => rw [hy_eq]
    rw [map_add, map_smul, map_smul, h2, hℓ₁_e1]; simp
  obtain ⟨hcl, hrk, hnot⟩ :=
    (isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual L₀ e₀).mpr hex
  exact ⟨he₀, hker, hcl, hrk, hnot⟩

/-- Smooth planar transcritical operator $F(\mu, x) = (\mu x_0 - x_0^2) e_0 + x_1 e_1$ on
$\mathbb{R} \times \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def planarTranscriticalMap (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (q.1 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2 -
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) ^ 2) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `Bifurcation.planarTranscriticalMap`. -/
theorem planarTranscriticalMap_def (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarTranscriticalMap q =
      (q.1 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2 -
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) ^ 2) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
  by rfl

/-- `planarTranscriticalMap` vanishes along the trivial branch $x = 0$. -/
@[simp, grind =] theorem planarTranscriticalMap_zero (μ : ℝ) :
    planarTranscriticalMap (μ, 0) = 0 := by simp [planarTranscriticalMap]

/-- `planarTranscriticalMap` is $C^\infty$ on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_planarTranscriticalMap : ContDiff ℝ (⊤ : ℕ∞ω) planarTranscriticalMap := by
  rw [funext planarTranscriticalMap_def]; fun_prop

private noncomputable def transLin :
    ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private noncomputable def transBilin :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let μL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  let x0L := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  μL.smulRight (x0L.smulRight e0) - x0L.smulRight (x0L.smulRight e0)

private lemma planarTranscriticalMap_eq_quad :
    planarTranscriticalMap = fun p ↦ transLin p + transBilin p p := by
  ext q i; fin_cases i <;> simp [planarTranscriticalMap, transLin, transBilin, pow_two]

/-- At $(0, 0)$, the spatial linearization of `planarTranscriticalMap` is the second coordinate
projection $x \mapsto x_1 e_1$. -/
theorem spatialFDeriv_planarTranscriticalMap :
    spatialFDeriv (𝕜 := ℝ) planarTranscriticalMap 0 0 =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  obtain ⟨hd1, -, -⟩ := fderiv_quad_planar transLin transBilin
  ext v i; rw [spatialFDeriv_apply, planarTranscriticalMap_eq_quad, hd1 (0, 0)]
  fin_cases i <;> simp [transLin, transBilin]

/-- Explicit second Fréchet derivative of `planarTranscriticalMap` at $(0, 0)$. -/
theorem fderiv_fderiv_planarTranscriticalMap_zero (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ planarTranscriticalMap) (0, 0) u v =
      (u.1 * v.2 0 + v.1 * u.2 0 - 2 * (u.2 0 * v.2 0)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  obtain ⟨-, hd2, -⟩ := fderiv_quad_planar transLin transBilin
  rw [planarTranscriticalMap_eq_quad, hd2 (0, 0)]
  ext i; fin_cases i
  · simp [transBilin]; ring
  · simp [transBilin]

/-- **Positive transcritical witness**: `planarTranscriticalMap` satisfies
`IsCrandallRabinowitzAt` at $(0, 0)$ along $e_0$. -/
theorem isCrandallRabinowitzAt_planarTranscriticalMap :
    IsCrandallRabinowitzAt planarTranscriticalMap 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  obtain ⟨he₀, hker, hcl, hrk, hnot⟩ := ker_and_coker_proj1_planar
  have hc2 : ContDiffAt ℝ 2 planarTranscriticalMap (0, 0) :=
    contDiff_planarTranscriticalMap.contDiffAt.of_le le_top
  refine ⟨hc2, Eventually.of_forall planarTranscriticalMap_zero, he₀,
    by rw [spatialFDeriv_planarTranscriticalMap]; exact hker,
    by rw [spatialFDeriv_planarTranscriticalMap]; exact hcl,
    by rw [spatialFDeriv_planarTranscriticalMap]; exact hrk, ?_⟩
  rw [deriv_spatialFDeriv_apply_eq_fderiv_fderiv hc2, spatialFDeriv_planarTranscriticalMap,
    fderiv_fderiv_planarTranscriticalMap_zero]
  simpa using hnot

private noncomputable def cqBilin :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let μL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  let x0L := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let x1L := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  μL.smulRight (x0L.smulRight e0) + x0L.smulRight (x1L.smulRight e0) -
    x0L.smulRight (x0L.smulRight e1)

private lemma coupledQuadraticMap_eq_quad :
    coupledQuadraticMap = fun p ↦ transLin p + cqBilin p p := by
  ext q i; rw [coupledQuadraticMap_def]
  fin_cases i
  · simp [transLin, cqBilin]
  · simp [transLin, cqBilin, pow_two]; ring

/-- Explicit second Fréchet derivative of `coupledQuadraticMap` at $(0, 0)$. -/
theorem fderiv_fderiv_coupledQuadraticMap_zero (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ coupledQuadraticMap) (0, 0) u v =
      (u.1 * v.2 0 + v.1 * u.2 0 + u.2 0 * v.2 1 + v.2 0 * u.2 1) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      (2 * (u.2 0 * v.2 0)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  obtain ⟨-, hd2, -⟩ := fderiv_quad_planar transLin cqBilin
  rw [coupledQuadraticMap_eq_quad, hd2 (0, 0)]
  ext i; fin_cases i <;> (simp [cqBilin]; ring)

/-- The third Fréchet derivative of the quadratic map `coupledQuadraticMap` vanishes identically. -/
theorem fderiv_three_coupledQuadraticMap :
    fderiv ℝ (fderiv ℝ (fderiv ℝ coupledQuadraticMap)) = 0 := by
  obtain ⟨-, -, hd3⟩ := fderiv_quad_planar transLin cqBilin
  rw [coupledQuadraticMap_eq_quad]; exact hd3

/-- **Positive coupled-quadratic witness**: `coupledQuadraticMap` satisfies
`IsCrandallRabinowitzAt` at $(0, 0)$ along $e_0$. -/
theorem isCrandallRabinowitzAt_coupledQuadraticMap :
    IsCrandallRabinowitzAt coupledQuadraticMap 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  obtain ⟨he₀, hker, hcl, hrk, hnot⟩ := ker_and_coker_proj1_planar
  have hc2 : ContDiffAt ℝ 2 coupledQuadraticMap (0, 0) :=
    contDiff_coupledQuadraticMap.contDiffAt.of_le le_top
  refine ⟨hc2, Eventually.of_forall coupledQuadraticMap_zero, he₀,
    by rw [spatialFDeriv_coupledQuadraticMap]; exact hker,
    by rw [spatialFDeriv_coupledQuadraticMap]; exact hcl,
    by rw [spatialFDeriv_coupledQuadraticMap]; exact hrk, ?_⟩
  rw [deriv_spatialFDeriv_apply_eq_fderiv_fderiv hc2, spatialFDeriv_coupledQuadraticMap,
    fderiv_fderiv_coupledQuadraticMap_zero]
  simpa using hnot

/-- **Negative planar witness**: `planarCubicObstruction` on $\mathbb{R} \times \mathbb{R}^2$ has a
$1$-dimensional spatial kernel $\mathbb{R} e_0$ and closed codimension-$1$ range at $\mu_0 = 0$, yet
violates `IsCrandallRabinowitzAt` for every vector $v$ and fails to bifurcate. -/
theorem not_isCrandallRabinowitzAt_planarCubicObstruction :
    let L₀ := spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 0
    L₀.ker = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} ∧
      IsClosed (L₀.range : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Module.rank ℝ (EuclideanSpace ℝ (Fin 2) ⧸ L₀.range) = 1 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ¬ IsCrandallRabinowitzAt planarCubicObstruction 0 v) ∧
      ¬ IsBifurcationPoint planarCubicObstruction 0 := by
  obtain ⟨-, -, hcl, hrk, -⟩ := ker_and_coker_proj1_planar
  refine ⟨ker_spatialFDeriv_planarCubicObstruction_zero,
    by rw [spatialFDeriv_planarCubicObstruction_zero]; exact hcl,
    by rw [spatialFDeriv_planarCubicObstruction_zero]; exact hrk,
    fun v hv ↦ ?_, not_isBifurcationPoint_planarCubicObstruction_zero⟩
  have hsp_v : (fun μ : ℝ ↦ spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 μ v) =
      fun μ : ℝ ↦ (μ ^ 2 * v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (v 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext μ i
    have hF_hd : HasFDerivAt planarCubicObstruction
        (fderiv ℝ planarCubicObstruction (μ, 0)) (μ, (0 : ℝ) • v) := by
      rw [zero_smul]
      exact (contDiff_planarCubicObstruction.differentiable (by simp) (μ, 0)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ planarCubicObstruction (μ, t • v))
        (spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 μ v) 0 := by
      simpa [spatialFDeriv_apply, Function.comp_def] using hF_hd.comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) μ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v))
    fin_cases i
    · have hd0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘
          fun t : ℝ ↦ planarCubicObstruction (μ, t • v)) =
          fun t : ℝ ↦ t ^ 3 * (v 0) ^ 3 + t * (μ ^ 2 * v 0) by ext t; simp; ring] at hd0
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * (v 0) ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).mul_const ((v 0) ^ 3)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * (μ ^ 2 * v 0)) (μ ^ 2 * v 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (μ ^ 2 * v 0)
      simpa using hd0.unique (by simpa using h1.fun_add h2)
    · have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ∘
          fun t : ℝ ↦ planarCubicObstruction (μ, t • v)) =
          fun t : ℝ ↦ t * v 1 by ext t; simp] at hd1
      simpa using hd1.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v 1))
  have hd_sp : HasDerivAt (spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0)
      (fderiv ℝ (timeFDeriv planarCubicObstruction 0) 0) 0 :=
    hasDerivAt_spatialFDeriv (by simpa using hv.contDiffAt)
  have hd_app : HasDerivAt (fun μ : ℝ ↦ spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 μ v)
      ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0) 0) v) 0 := by
    rw [hd_sp.deriv]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).hasFDerivAt.comp_hasDerivAt
      0 hd_sp
  rw [hsp_v] at hd_app
  have hd_zero : HasDerivAt (fun μ : ℝ ↦
      (μ ^ 2 * v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (v 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 0 := by
    have h1 : HasDerivAt (fun μ : ℝ ↦ μ ^ 2 * v 0) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (v 0)
    simpa using (h1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
      (hasDerivAt_const (0 : ℝ) ((v 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have htr := hv.transversal
  rw [hd_app.unique hd_zero] at htr
  exact htr (spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 0).range.zero_mem

end PlanarWitnesses

end Bifurcation
end
