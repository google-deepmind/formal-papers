module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Subdifferential Continuity, Partial Smoothness, and Active Manifold Identification

Variational geometry of partly smooth functionals on finite-dimensional real inner product spaces
and finite-step active manifold identification under nondegenerate subgradient convergence:

- **Subdifferential continuity (`IsSubdiffContinuousAtFor`, `IsSubdiffContinuousAt`)**:
  Rockafellar and Wets (2009, *Variational Analysis*, Definition 13.28), equivalence between
  finite-value and extended-real convergence, continuity and convex-function sufficient conditions
  (Poliquin & Rockafellar 1996, *Trans. Amer. Math. Soc.* 348(5), 1805–1838), and stability under
  $C^1$ and Lipschitz-gradient additive perturbations.
- **Embedded submanifold normal cones, local $C^k$ extension, and partial smoothness
  (`IsEmbeddedPartlySmoothAt`)**: open-neighborhood locality of Fréchet and limiting normal cones,
  identification of normal cones of a $C^r$ ($r \ge 1$) embedded submanifold with the orthogonal
  complement of `Manifold.submanifoldTangentSubspace`, equivalence between local ambient $C^k$
  agreement and manifold $C^k$ smoothness along a smooth embedding, Lewis (2002, *SIAM J. Optim.*
  13(3), 702–725, Definition 2.7), and $C^2$ perturbation stability (Lewis 2002, Corollary 4.7),
  complementing the submersion-based `VariationalAnalysis.IsPartlySmoothAt` in `PartlySmooth`.
- **Active manifold identification
  (`IsEmbeddedPartlySmoothAt.eventually_mem_of_isProxRegularAtFor`,
  `IsEmbeddedPartlySmoothAt.eventually_mem_of_isProxRegularAt`)**: Hare and Lewis (2004,
  *J. Convex Anal.* 11(2), 251–266, Theorem 5.3) proved under standard Lean axioms, with composite
  corollaries for `TauCeti.erealCompositeObj`.
- **Multidimensional witnesses and sharpness**: partial smoothness of the norm at `0` relative to
  `{0}`, partial smoothness of `w ↦ |w 1|` on `ℝ²` relative to `ℝ × {0}` (empty interior vs.
  nonempty `intrinsicInterior`), and boundary-subgradient failure of identification.

## Main declarations

- `VariationalAnalysis.IsSubdiffContinuousAtFor`, `VariationalAnalysis.IsSubdiffContinuousAt`,
  `VariationalAnalysis.isSubdiffContinuousAt_coe_of_continuousAt`,
  `VariationalAnalysis.isProxRegularAt_and_isSubdiffContinuousAt_of_convexOn_continuousAt`,
  `VariationalAnalysis.IsSubdiffContinuousAt.add_coe_of_contDiffAt`,
  `VariationalAnalysis.IsSubdiffContinuousAt.erealCompositeObj_of_hasLipschitzGrad`.
- `VariationalAnalysis.innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace`,
  `VariationalAnalysis.innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace`,
  `VariationalAnalysis.contMDiffAt_iff_exists_contDiffOn_of_isSmoothEmbedding`,
  `VariationalAnalysis.exists_contDiffOn_ereal_eq_iff_contMDiffAt_inducedManifold`.
- `VariationalAnalysis.IsEmbeddedPartlySmoothAt`,
  `VariationalAnalysis.isEmbeddedPartlySmoothAt_iff_innerLimitingNormalCone`,
  `VariationalAnalysis.IsEmbeddedPartlySmoothAt.add_coe_of_contDiffAt`,
  `VariationalAnalysis.IsEmbeddedPartlySmoothAt.erealCompositeObj_of_contDiffAt`.
- `VariationalAnalysis.IsEmbeddedPartlySmoothAt.eventually_mem_of_isProxRegularAtFor`,
  `IsEmbeddedPartlySmoothAt.eventually_mem_of_isProxRegularAt`,
  `IsEmbeddedPartlySmoothAt.eventually_mem_of_erealCompositeObj_contDiffAt`,
  `IsEmbeddedPartlySmoothAt.eventually_mem_of_erealCompositeObj_hasLipschitzGrad`,
  `IsEmbeddedPartlySmoothAt.eventually_mem_of_infDist_hasLipschitzGrad`.
- `VariationalAnalysis.isEmbeddedPartlySmoothAt_norm_zero`,
  `VariationalAnalysis.isEmbeddedPartlySmoothAt_abs_snd_eucl2`,
  `VariationalAnalysis.interior_innerLimitingSubdiff_abs_snd_eucl2_eq_empty`,
  `VariationalAnalysis.not_eventually_mem_singleton_zero_abs_boundary_subgradient`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Gradient InnerProductSpace Manifold Pointwise Topology

namespace VariationalAnalysis

section Helpers

private lemma innerSL_gradient_eq_fderiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x : H) :
    innerSL ℝ (gradient f x) = fderiv ℝ f x :=
  LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) (fderiv ℝ f x)

private lemma ne_bot_and_ne_top_of_mem_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x v : H} (hv : v ∈ innerLimitingSubdiff f x) :
    f x ≠ ⊥ ∧ f x ≠ ⊤ :=
  ⟨ne_bot_of_mem_limitingSubdiff hv, ne_top_of_mem_limitingSubdiff hv⟩

private lemma erealCompositeObj_eq_add_coe {H : Type*} (f : H → ℝ) (ψ : H → EReal) :
    TauCeti.erealCompositeObj f ψ = fun z ↦ ψ z + (f z : EReal) := by
  ext z; rw [TauCeti.erealCompositeObj_def, add_comm]

private lemma toReal_add_coe_of_ne {u : EReal} (hbot : u ≠ ⊥) (htop : u ≠ ⊤) (r : ℝ) :
    (u + (r : EReal)).toReal = u.toReal + r := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

private lemma range_adjoint_eq_orthogonal_ker {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (L : H₁ →L[ℝ] H₂) :
    Set.range (ContinuousLinearMap.adjoint L) = ((LinearMap.ker L.toLinearMap)ᗮ : Set H₁) := by
  let W : Submodule ℝ H₁ := LinearMap.range (ContinuousLinearMap.adjoint L).toLinearMap
  have hW_orth : Wᗮ = LinearMap.ker L.toLinearMap := by
    ext w; rw [Submodule.mem_orthogonal]
    refine ⟨fun hw ↦ ?_, fun hw u ⟨η, hη⟩ ↦ ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have h := hw (L.adjoint (L w)) ⟨L w, rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left] at h; exact inner_self_eq_zero.1 h
    · rw [← hη, ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left]
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw; rw [hw, inner_zero_right]
  have hker_orth : (LinearMap.ker L.toLinearMap)ᗮ = W := by
    rw [← hW_orth, Submodule.orthogonal_orthogonal]
  rw [hker_orth]; rfl

private lemma exists_seq_tendsto_of_infDist_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {S : ℕ → Set E} {vBar : E} (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hdist : Tendsto (fun n ↦ Metric.infDist vBar (S n)) atTop (𝓝 0)) :
    ∃ w : ℕ → E, (∀ᶠ n in atTop, w n ∈ S n) ∧ Tendsto w atTop (𝓝 vBar) := by
  classical
  have hex : ∀ n : ℕ, ∃ w : E, (S n).Nonempty →
      w ∈ S n ∧ dist vBar w < Metric.infDist vBar (S n) + 1 / ((n : ℝ) + 1) := fun n ↦ by
    by_cases hn : (S n).Nonempty
    · obtain ⟨w, hwS, hdw⟩ := (Metric.infDist_lt_iff hn).1
        (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
      exact ⟨w, fun _ ↦ ⟨hwS, hdw⟩⟩
    · exact ⟨vBar, fun h ↦ (hn h).elim⟩
  choose w hw using hex
  refine ⟨w, hne.mono fun n hn ↦ (hw n hn).1, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have hsum : Tendsto (fun n : ℕ ↦ Metric.infDist vBar (S n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using hdist.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hne
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hsum ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := (hw n (hN₁ n ((le_max_left _ _).trans hn))).2
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (add_nonneg Metric.infDist_nonneg (by positivity))] at h2
  rw [dist_comm]; exact h1.trans h2

private lemma exists_seq_tendsto_of_isLowerSemicontinuousSetValuedWithinAt {X Y : Type*}
    [PseudoMetricSpace X] [SeminormedAddCommGroup Y] {F : X → Set Y} {M : Set X} {xBar : X}
    {vBar : Y} (hlsc : Dynamics.IsLowerSemicontinuousSetValuedWithinAt F M xBar)
    (hvBar : vBar ∈ F xBar) {y : ℕ → X} (hyM : ∀ n, y n ∈ M) (hy : Tendsto y atTop (𝓝 xBar)) :
    ∃ w : ℕ → Y, (∀ᶠ n in atTop, w n ∈ F (y n)) ∧ Tendsto w atTop (𝓝 vBar) := by
  have hne : ∀ᶠ n in atTop, (F (y n)).Nonempty := by
    obtain ⟨δ, hδ, hball⟩ :=
      Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1 hlsc vBar hvBar 1 zero_lt_one
    filter_upwards [hy.eventually (Metric.ball_mem_nhds xBar hδ)] with n hn
    obtain ⟨w, hw, -⟩ := hball (y n) (hyM n) hn; exact ⟨w, hw⟩
  refine exists_seq_tendsto_of_infDist_tendsto_zero hne (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ :=
    Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1 hlsc vBar hvBar ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hy.eventually (Metric.ball_mem_nhds xBar hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨w, hw, hdw⟩ := hball (y n) (hyM n) (hN n hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hw).trans_lt (by rwa [dist_comm])

private lemma direction_affineSpan_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) (S : Set E) :
    (affineSpan ℝ (c +ᵥ S)).direction = (affineSpan ℝ S).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def]
  congr 1; ext v; simp only [Set.mem_vsub, mem_vadd_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, (vadd_vsub_vadd_cancel_left c a b).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨c +ᵥ a, ⟨a, ha, rfl⟩, c +ᵥ b, ⟨b, hb, rfl⟩, vadd_vsub_vadd_cancel_left c a b⟩

end Helpers

/-! ### Subdifferential continuity and smooth perturbation calculus -/

section SubdiffContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real functional `f : H → EReal` is *subdifferentially continuous at `xBar` for
`vBar`* (Rockafellar & Wets 2009, Definition 13.28) if `vBar ∈ innerLimitingSubdiff f xBar` and
`(f (x n)).toReal → (f xBar).toReal` whenever `x n → xBar`, `v n → vBar`, and
`v n ∈ innerLimitingSubdiff f (x n)`. -/
def IsSubdiffContinuousAtFor (f : H → EReal) (xBar vBar : H) : Prop :=
  vBar ∈ innerLimitingSubdiff f xBar ∧
    ∀ ⦃x v : ℕ → H⦄, (∀ n, v n ∈ innerLimitingSubdiff f (x n)) →
      Tendsto x atTop (𝓝 xBar) → Tendsto v atTop (𝓝 vBar) →
      Tendsto (fun n ↦ (f (x n)).toReal) atTop (𝓝 (f xBar).toReal)

/-- Definitional unfolding of `VariationalAnalysis.IsSubdiffContinuousAtFor`. -/
theorem isSubdiffContinuousAtFor_def (f : H → EReal) (xBar vBar : H) :
    IsSubdiffContinuousAtFor f xBar vBar =
      (vBar ∈ innerLimitingSubdiff f xBar ∧
        ∀ ⦃x v : ℕ → H⦄, (∀ n, v n ∈ innerLimitingSubdiff f (x n)) →
          Tendsto x atTop (𝓝 xBar) → Tendsto v atTop (𝓝 vBar) →
          Tendsto (fun n ↦ (f (x n)).toReal) atTop (𝓝 (f xBar).toReal)) := propext Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsSubdiffContinuousAtFor`. -/
@[simp, grind =] theorem isSubdiffContinuousAtFor_iff {f : H → EReal} {xBar vBar : H} :
    IsSubdiffContinuousAtFor f xBar vBar ↔
      vBar ∈ innerLimitingSubdiff f xBar ∧
        ∀ ⦃x v : ℕ → H⦄, (∀ n, v n ∈ innerLimitingSubdiff f (x n)) →
          Tendsto x atTop (𝓝 xBar) → Tendsto v atTop (𝓝 vBar) →
          Tendsto (fun n ↦ (f (x n)).toReal) atTop (𝓝 (f xBar).toReal) := Iff.rfl

/-- Limiting subgradient membership extracted from `IsSubdiffContinuousAtFor`. -/
theorem IsSubdiffContinuousAtFor.mem_innerLimitingSubdiff {f : H → EReal} {xBar vBar : H}
    (h : IsSubdiffContinuousAtFor f xBar vBar) : vBar ∈ innerLimitingSubdiff f xBar := h.1

/-- Finite-value convergence along sequences eventually in `innerLimitingSubdiff f`. -/
theorem IsSubdiffContinuousAtFor.tendsto_toReal {f : H → EReal} {xBar vBar : H}
    (h : IsSubdiffContinuousAtFor f xBar vBar) {x v : ℕ → H}
    (hv : ∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hvt : Tendsto v atTop (𝓝 vBar)) :
    Tendsto (fun n ↦ (f (x n)).toReal) atTop (𝓝 (f xBar).toReal) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hv
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  exact h.2 (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    ((Filter.tendsto_add_atTop_iff_nat N).2 hx) ((Filter.tendsto_add_atTop_iff_nat N).2 hvt)

/-- Extended-real value convergence in `𝓝 (f xBar)` extracted from `IsSubdiffContinuousAtFor`. -/
theorem IsSubdiffContinuousAtFor.tendsto_ereal {f : H → EReal} {xBar vBar : H}
    (h : IsSubdiffContinuousAtFor f xBar vBar) {x v : ℕ → H}
    (hv : ∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hvt : Tendsto v atTop (𝓝 vBar)) :
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xBar)) := by
  obtain ⟨hbot, htop⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff h.1
  have hcoe : Tendsto (fun n ↦ ((f (x n)).toReal : EReal)) atTop (𝓝 (f xBar)) := by
    rw [← EReal.coe_toReal htop hbot]; exact EReal.tendsto_coe.2 (h.tendsto_toReal hv hx hvt)
  refine hcoe.congr' (hv.mono fun n hn ↦ ?_)
  obtain ⟨hb, ht⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff hn
  exact EReal.coe_toReal ht hb

/-- Equivalence of `IsSubdiffContinuousAtFor` with convergence in `EReal`. -/
theorem isSubdiffContinuousAtFor_iff_tendsto_ereal {f : H → EReal} {xBar vBar : H} :
    IsSubdiffContinuousAtFor f xBar vBar ↔
      vBar ∈ innerLimitingSubdiff f xBar ∧
        ∀ ⦃x v : ℕ → H⦄, (∀ n, v n ∈ innerLimitingSubdiff f (x n)) →
          Tendsto x atTop (𝓝 xBar) → Tendsto v atTop (𝓝 vBar) →
          Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xBar)) := by
  refine ⟨fun h ↦ ⟨h.1, fun _ _ hv hx hvt ↦
      h.tendsto_ereal (Filter.Eventually.of_forall hv) hx hvt⟩,
    fun ⟨hvBar, h⟩ ↦ ⟨hvBar, fun _ _ hv hx hvt ↦ ?_⟩⟩
  obtain ⟨hbot, htop⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff hvBar
  have hereal := h hv hx hvt; rw [← EReal.coe_toReal htop hbot] at hereal
  refine EReal.tendsto_coe.1 (hereal.congr fun n ↦ ?_)
  obtain ⟨hb, ht⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff (hv n)
  exact (EReal.coe_toReal ht hb).symm

/-- An extended-real functional `f : H → EReal` is *subdifferentially continuous at `xBar`* if it
is subdifferentially continuous at `xBar` for every `vBar ∈ innerLimitingSubdiff f xBar`. -/
def IsSubdiffContinuousAt (f : H → EReal) (xBar : H) : Prop :=
  ∀ vBar ∈ innerLimitingSubdiff f xBar, IsSubdiffContinuousAtFor f xBar vBar

/-- Definitional unfolding of `VariationalAnalysis.IsSubdiffContinuousAt`. -/
theorem isSubdiffContinuousAt_def (f : H → EReal) (xBar : H) :
    IsSubdiffContinuousAt f xBar =
      (∀ vBar ∈ innerLimitingSubdiff f xBar, IsSubdiffContinuousAtFor f xBar vBar) :=
  propext Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsSubdiffContinuousAt`. -/
@[simp, grind =] theorem isSubdiffContinuousAt_iff {f : H → EReal} {xBar : H} :
    IsSubdiffContinuousAt f xBar ↔
      ∀ vBar ∈ innerLimitingSubdiff f xBar, IsSubdiffContinuousAtFor f xBar vBar := Iff.rfl

/-- Pointwise specialization of `IsSubdiffContinuousAt` to a limiting subgradient. -/
theorem IsSubdiffContinuousAt.for_mem {f : H → EReal} {xBar vBar : H}
    (h : IsSubdiffContinuousAt f xBar) (hvBar : vBar ∈ innerLimitingSubdiff f xBar) :
    IsSubdiffContinuousAtFor f xBar vBar := h vBar hvBar

/-- Every real-valued function continuous at `xBar` is subdifferentially continuous at `xBar`. -/
theorem isSubdiffContinuousAt_coe_of_continuousAt {g : H → ℝ} {xBar : H}
    (hg : ContinuousAt g xBar) : IsSubdiffContinuousAt (fun z ↦ (g z : EReal)) xBar :=
  fun _ hvBar ↦ ⟨hvBar, fun _ _ _ hx _ ↦
    by simpa only [EReal.toReal_coe, Function.comp_def] using hg.tendsto.comp hx⟩

/-- Every globally finite convex function continuous at `xBar` is both prox-regular and
subdifferentially continuous at `xBar` (Poliquin & Rockafellar 1996). -/
theorem isProxRegularAt_and_isSubdiffContinuousAt_of_convexOn_continuousAt {g : H → ℝ} {xBar : H}
    (hconv : ConvexOn ℝ Set.univ g) (hcont : ContinuousAt g xBar) :
    IsProxRegularAt (fun z ↦ (g z : EReal)) xBar ∧
      IsSubdiffContinuousAt (fun z ↦ (g z : EReal)) xBar :=
  ⟨isProxRegularAt_of_convexOn_continuousAt hconv hcont,
    isSubdiffContinuousAt_coe_of_continuousAt hcont⟩

/-- Primal limiting subdifferential shift rule under a continuously differentiable real summand. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_hasFDerivAt {ψ : H → EReal} {f : H → ℝ}
    {g x w : H} (hf : HasFDerivAt f (innerSL ℝ g) x)
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hcont : ContinuousAt (fderiv ℝ f) x) :
    w ∈ innerLimitingSubdiff (fun y ↦ ψ y + (f y : EReal)) x ↔
      w - g ∈ innerLimitingSubdiff ψ x := by
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt hf hdiff hcont, map_sub]

/-- Primal limiting subdifferential shift rule under a `C¹` real summand. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt [CompleteSpace H] {ψ : H → EReal}
    {f : H → ℝ} {x w : H} (hf : ContDiffAt ℝ 1 f x) :
    w ∈ innerLimitingSubdiff (fun y ↦ ψ y + (f y : EReal)) x ↔
      w - gradient f x ∈ innerLimitingSubdiff ψ x := by
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf, map_sub, innerSL_gradient_eq_fderiv]

/-- Composite limiting subdifferential shift rule for `TauCeti.erealCompositeObj` under `C¹` `f`. -/
theorem mem_innerLimitingSubdiff_erealCompositeObj_iff_of_contDiffAt [CompleteSpace H]
    {f : H → ℝ} {ψ : H → EReal} {x w : H} (hf : ContDiffAt ℝ 1 f x) :
    w ∈ innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) x ↔
      w - gradient f x ∈ innerLimitingSubdiff ψ x := by
  rw [erealCompositeObj_eq_add_coe, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf]

/-- Primal limiting subdifferential shift rule under an `L`-Lipschitz-gradient summand. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_hasLipschitzGrad {L : ℝ} {ψ : H → EReal}
    {f : H → ℝ} {grad : H → H} (hf : TauCeti.HasLipschitzGrad L f grad) {x w : H} :
    w ∈ innerLimitingSubdiff (fun y ↦ ψ y + (f y : EReal)) x ↔
      w - grad x ∈ innerLimitingSubdiff ψ x := by
  have hfderiv : fderiv ℝ f = fun y ↦ innerSL ℝ (grad y) := funext fun y ↦ (hf.hasFDerivAt y).fderiv
  refine mem_innerLimitingSubdiff_add_coe_iff_of_hasFDerivAt (hf.hasFDerivAt x)
    (Filter.Eventually.of_forall fun y ↦ (hf.hasFDerivAt y).differentiableAt) ?_
  rw [hfderiv]; exact ((innerSL ℝ).continuous.comp hf.continuous_grad).continuousAt

/-- Composite limiting subdifferential shift rule under an `L`-Lipschitz-gradient summand. -/
theorem mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {grad : H → H} {ψ : H → EReal} (hf : TauCeti.HasLipschitzGrad L f grad) {x w : H} :
    w ∈ innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) x ↔
      w - grad x ∈ innerLimitingSubdiff ψ x := by
  rw [erealCompositeObj_eq_add_coe, mem_innerLimitingSubdiff_add_coe_iff_of_hasLipschitzGrad hf]

private lemma IsSubdiffContinuousAt.add_coe_of_shift {ψ : H → EReal} {f : H → ℝ} {grad : H → H}
    {xBar : H} (hψ : IsSubdiffContinuousAt ψ xBar) (hf_cont : ContinuousAt f xBar)
    (hgrad_cont : ContinuousAt grad xBar)
    (hshift : ∀ᶠ z in 𝓝 xBar, ∀ w,
      w ∈ innerLimitingSubdiff (fun y ↦ ψ y + (f y : EReal)) z ↔
        w - grad z ∈ innerLimitingSubdiff ψ z) :
    IsSubdiffContinuousAt (fun z ↦ ψ z + (f z : EReal)) xBar := by
  intro vBar hvBar; refine ⟨hvBar, fun x v hv hx hvt ↦ ?_⟩
  have hvBar' := (hshift.self_of_nhds vBar).1 hvBar
  have hv' : ∀ᶠ n in atTop, v n - grad (x n) ∈ innerLimitingSubdiff ψ (x n) :=
    (hx.eventually hshift).mono fun n hsn ↦ (hsn (v n)).1 (hv n)
  have hvt' : Tendsto (fun n ↦ v n - grad (x n)) atTop (𝓝 (vBar - grad xBar)) :=
    hvt.sub (by simpa only [Function.comp_def] using hgrad_cont.tendsto.comp hx)
  obtain ⟨hbot, htop⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff hvBar'
  have hsum : Tendsto (fun n ↦ (ψ (x n)).toReal + f (x n)) atTop
      (𝓝 ((ψ xBar + (f xBar : EReal)).toReal)) := by
    rw [toReal_add_coe_of_ne hbot htop]
    exact ((hψ.for_mem hvBar').tendsto_toReal hv' hx hvt').add
      (by simpa only [Function.comp_def] using hf_cont.tendsto.comp hx)
  refine hsum.congr' (hv'.mono fun n hn ↦ ?_)
  obtain ⟨hb, ht⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff hn
  exact (toReal_add_coe_of_ne hb ht (f (x n))).symm

/-- Subdifferential continuity is preserved under adding a `C¹` real-valued function. -/
theorem IsSubdiffContinuousAt.add_coe_of_contDiffAt [CompleteSpace H] {ψ : H → EReal} {f : H → ℝ}
    {xBar : H} (hψ : IsSubdiffContinuousAt ψ xBar) (hf : ContDiffAt ℝ 1 f xBar) :
    IsSubdiffContinuousAt (fun z ↦ ψ z + (f z : EReal)) xBar :=
  hψ.add_coe_of_shift hf.continuousAt
    ((InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
      (hf.continuousAt_fderiv (by simp)))
    ((hf.eventually (by simp)).mono fun _ hcd _ ↦
      mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hcd)

/-- Subdifferential continuity of `TauCeti.erealCompositeObj f ψ` for `C¹` `f`. -/
theorem IsSubdiffContinuousAt.erealCompositeObj_of_contDiffAt [CompleteSpace H] {f : H → ℝ}
    {ψ : H → EReal} {xBar : H} (hf : ContDiffAt ℝ 1 f xBar)
    (hψ : IsSubdiffContinuousAt ψ xBar) :
    IsSubdiffContinuousAt (TauCeti.erealCompositeObj f ψ) xBar := by
  rw [erealCompositeObj_eq_add_coe]; exact hψ.add_coe_of_contDiffAt hf

/-- Subdifferential continuity is preserved under adding an `L`-Lipschitz-gradient function. -/
theorem IsSubdiffContinuousAt.add_coe_of_hasLipschitzGrad {L : ℝ} {ψ : H → EReal} {f : H → ℝ}
    {grad : H → H} {xBar : H} (hψ : IsSubdiffContinuousAt ψ xBar)
    (hf : TauCeti.HasLipschitzGrad L f grad) :
    IsSubdiffContinuousAt (fun z ↦ ψ z + (f z : EReal)) xBar :=
  hψ.add_coe_of_shift hf.continuous.continuousAt hf.continuous_grad.continuousAt
    (Filter.Eventually.of_forall fun _ _ ↦
      mem_innerLimitingSubdiff_add_coe_iff_of_hasLipschitzGrad hf)

/-- Subdifferential continuity of `TauCeti.erealCompositeObj f ψ` under `HasLipschitzGrad`. -/
theorem IsSubdiffContinuousAt.erealCompositeObj_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {grad : H → H} {ψ : H → EReal} {xBar : H} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hψ : IsSubdiffContinuousAt ψ xBar) :
    IsSubdiffContinuousAt (TauCeti.erealCompositeObj f ψ) xBar := by
  rw [erealCompositeObj_eq_add_coe]; exact hψ.add_coe_of_hasLipschitzGrad hf

end SubdiffContinuity

/-! ### Submanifold normal cones and local smooth extension -/

section SubmanifoldGeometry

/-- Intersecting a set with an open neighborhood of `x` leaves `innerFrechetNormalCone` at `x`
unchanged. -/
theorem innerFrechetNormalCone_inter_isOpen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S U : Set H} (hU : IsOpen U) {x : H} (hxU : x ∈ U) :
    innerFrechetNormalCone (S ∩ U) x = innerFrechetNormalCone S x := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  ext v; simp only [mem_innerFrechetNormalCone_iff_exists_pos, mem_inter_iff]
  refine ⟨fun ⟨⟨hxS, _⟩, h⟩ ↦ ⟨hxS, fun ε hε ↦ ?_⟩,
    fun ⟨hxS, h⟩ ↦ ⟨⟨hxS, hxU⟩, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hδ_ineq⟩ := h ε hε
    refine ⟨min δ δ₀, lt_min hδ hδ₀, fun y hyS hdist ↦ ?_⟩
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm]; exact hdist.trans_le (min_le_right _ _))
    exact hδ_ineq y ⟨hyS, hyU⟩ (hdist.trans_le (min_le_left _ _))
  · obtain ⟨δ, hδ, hδ_ineq⟩ := h ε hε
    exact ⟨δ, hδ, fun y ⟨hyS, _⟩ hdist ↦ hδ_ineq y hyS hdist⟩

/-- Intersecting a set with an open neighborhood of `x` in a complete inner product space leaves
`innerLimitingNormalCone` at `x` unchanged. -/
theorem innerLimitingNormalCone_inter_isOpen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S U : Set H} (hU : IsOpen U) {x : H}
    (hxU : x ∈ U) :
    innerLimitingNormalCone (S ∩ U) x = innerLimitingNormalCone S x := by
  ext v; simp only [mem_innerLimitingNormalCone_iff_exists_seq]
  refine ⟨fun ⟨u, w, hu, hut, hwt, hw⟩ ↦ ⟨u, w, fun n ↦ (hu n).1, hut, hwt,
      fun n ↦ innerFrechetNormalCone_inter_isOpen hU (hu n).2 ▸ hw n⟩, ?_⟩
  rintro ⟨u, w, hu, hut, hwt, hw⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hut.eventually (hU.mem_nhds hxU))
  refine ⟨fun n ↦ u (n + N), fun n ↦ w (n + N),
    fun n ↦ ⟨hu (n + N), hN (n + N) (Nat.le_add_left N n)⟩,
    (Filter.tendsto_add_atTop_iff_nat N).2 hut,
    (Filter.tendsto_add_atTop_iff_nat N).2 hwt, fun n ↦ ?_⟩
  rw [innerFrechetNormalCone_inter_isOpen hU (hN (n + N) (Nat.le_add_left N n))]
  exact hw (n + N)

private lemma exists_local_euclidean_submersion {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M U : Set H} (hU : IsOpen U) {xBar : H}
    (hxM : xBar ∈ M) (hxU : xBar ∈ U)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r d (M ∩ U)) :
    ∃ (V : Set H) (Ψ : H → EuclideanSpace ℝ (Fin (Module.finrank ℝ H - d))),
      IsOpen V ∧ xBar ∈ V ∧ ContDiffAt ℝ 1 Ψ xBar ∧ Ψ xBar = 0 ∧
      (M ∩ U) ∩ V = (Ψ ⁻¹' {0}) ∩ V ∧ Surjective (fderiv ℝ Ψ xBar) ∧
      LinearMap.ker (fderiv ℝ Ψ xBar).toLinearMap =
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap := by
  obtain ⟨V, Φ, hV, hxV, hΦ_mdiff, hZV, hsurj_mf, hker⟩ :=
    (Manifold.isEmbeddedSubmanifold_mono_regularity hr hM).exists_local_submersion le_rfl ⟨hxM, hxU⟩
  let k := Module.finrank ℝ H - d
  let eL2 : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv
  let Ψ : H → EuclideanSpace ℝ (Fin k) := eL2 ∘ Φ
  have hΦ_cd : ContDiffAt ℝ 1 Φ xBar :=
    contMDiffAt_iff_contDiffAt.1 (hΦ_mdiff.contMDiffAt (hV.mem_nhds hxV))
  have hΨ_cd : ContDiffAt ℝ 1 Ψ xBar := eL2.contDiff.contDiffAt.comp xBar hΦ_cd
  have hmf_eq : mfderiv 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) Φ xBar =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ xBar)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ Φ xBar).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toContinuousLinearMap) := mfderiv_eq_fderiv
  have hfderiv_Ψ : fderiv ℝ Ψ xBar =
      (eL2 : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).comp (fderiv ℝ Φ xBar) :=
    (eL2.hasFDerivAt.comp xBar (hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hsurj_Φ : Surjective (fderiv ℝ Φ xBar) := fun w ↦ by
    obtain ⟨u, hu⟩ := hsurj_mf ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ xBar)).symm w)
    rw [hmf_eq] at hu
    exact ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar u,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ xBar)).symm.injective hu⟩
  have hsurj : Surjective (fderiv ℝ Ψ xBar) := by rw [hfderiv_Ψ]; exact eL2.surjective.comp hsurj_Φ
  have hker_Ψ : LinearMap.ker (fderiv ℝ Ψ xBar).toLinearMap =
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap := by
    rw [← Manifold.submanifoldTangentSubspace_inter_isOpen hU hxU, ← hker]
    ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfderiv_Ψ,
      ContinuousLinearMap.comp_apply, Submodule.mem_map, ContinuousLinearEquiv.coe_coe]
    constructor
    · intro hv
      have h0 : fderiv ℝ Φ xBar v = 0 := eL2.injective (by simpa only [map_zero] using hv)
      refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).symm v, ?_,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).apply_symm_apply v⟩
      rw [hmf_eq]
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ xBar)).symm
        (fderiv ℝ Φ xBar (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).symm v))) = 0
      rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).apply_symm_apply, h0, map_zero]
    · rintro ⟨u, hu, rfl⟩
      rw [hmf_eq] at hu
      have hu' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ xBar)).symm
          (fderiv ℝ Φ xBar (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar u)) = 0 := hu
      have h0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ xBar)).symm.injective
        (hu'.trans (map_zero _).symm)
      change eL2 (fderiv ℝ Φ xBar (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar u)) = 0
      rw [h0, map_zero]
  have hΦ0 : Φ xBar = 0 := (hZV ▸ ⟨⟨hxM, hxU⟩, hxV⟩ : xBar ∈ {z ∈ V | Φ z = 0}).2
  have hset : (M ∩ U) ∩ V = (Ψ ⁻¹' {0}) ∩ V := by
    rw [hZV]; ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Ψ,
      Function.comp_apply, map_eq_zero_iff eL2 eL2.injective, and_comm]
  exact ⟨V, Ψ, hV, hxV, hΨ_cd, by simp [Ψ, hΦ0], hset, hsurj, hker_Ψ⟩

/-- If `M ∩ U` is a `d`-dimensional `C^r` (`1 ≤ r`) embedded submanifold around `xBar ∈ M ∩ U`,
the Fréchet normal cone to `M` at `xBar` equals the orthogonal complement of its tangent space. -/
theorem innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {r : ℕ∞ω} (hr : 1 ≤ r)
    {d : ℕ} {M U : Set H} (hU : IsOpen U) {xBar : H} (hxM : xBar ∈ M) (hxU : xBar ∈ U)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r d (M ∩ U)) :
    innerFrechetNormalCone M xBar = (((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ : Set H) := by
  obtain ⟨V, Ψ, hV, hxV, hΨ_cd, hΨ0, hset, hsurj, hker_Ψ⟩ :=
    exists_local_euclidean_submersion hr hU hxM hxU hM
  rw [← innerFrechetNormalCone_inter_isOpen hU hxU, ← innerFrechetNormalCone_inter_isOpen hV hxV,
    hset, innerFrechetNormalCone_inter_isOpen hV hxV,
    innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective hΨ_cd hsurj, hΨ0,
    innerFrechetNormalCone_singleton_self, image_univ, range_adjoint_eq_orthogonal_ker, hker_Ψ]

/-- If `M ∩ U` is a `d`-dimensional `C^r` (`1 ≤ r`) embedded submanifold around `xBar ∈ M ∩ U`,
the limiting normal cone to `M` at `xBar` equals the orthogonal complement of its tangent space. -/
theorem innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {r : ℕ∞ω} (hr : 1 ≤ r)
    {d : ℕ} {M U : Set H} (hU : IsOpen U) {xBar : H} (hxM : xBar ∈ M) (hxU : xBar ∈ U)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r d (M ∩ U)) :
    innerLimitingNormalCone M xBar = (((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ : Set H) := by
  obtain ⟨V, Ψ, hV, hxV, hΨ_cd, hΨ0, hset, hsurj, hker_Ψ⟩ :=
    exists_local_euclidean_submersion hr hU hxM hxU hM
  rw [← innerLimitingNormalCone_inter_isOpen hU hxU,
    ← innerLimitingNormalCone_inter_isOpen hV hxV, hset,
    innerLimitingNormalCone_inter_isOpen hV hxV,
    innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΨ_cd (by simp [hΨ0])
      ⟨Set.univ, univ_mem, by simp⟩ hsurj,
    hΨ0, innerLimitingNormalCone_singleton_self, image_univ, range_adjoint_eq_orthogonal_ker,
    hker_Ψ]

/-- The Fréchet normal cone to a `C^r` (`1 ≤ r`) embedded submanifold `M` at `xBar ∈ M` is the
orthogonal complement of its intrinsic tangent subspace. -/
theorem innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {r : ℕ∞ω} (hr : 1 ≤ r)
    {d : ℕ} {M : Set H} (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r d M) {xBar : H}
    (hxM : xBar ∈ M) :
    innerFrechetNormalCone M xBar = (((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ : Set H) :=
  innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter hr isOpen_univ hxM
    (mem_univ xBar) (by simpa only [inter_univ] using hM)

/-- The limiting normal cone to a `C^r` (`1 ≤ r`) embedded submanifold `M` at `xBar ∈ M` is the
orthogonal complement of its intrinsic tangent subspace. -/
theorem innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {r : ℕ∞ω} (hr : 1 ≤ r)
    {d : ℕ} {M : Set H} (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r d M) {xBar : H}
    (hxM : xBar ∈ M) :
    innerLimitingNormalCone M xBar = (((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ : Set H) :=
  innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter hr isOpen_univ hxM
    (mem_univ xBar) (by simpa only [inter_univ] using hM)

/-- Along a `C^k` smooth embedding `Subtype.val : Z → E` modeled on `Fin d → ℝ`, manifold `C^k`
smoothness of `φ : Z → ℝ` at `⟨xBar, hxBar⟩` is equivalent to agreement near `xBar` with a local
ambient `C^k` function `g : E → ℝ`. -/
theorem contMDiffAt_iff_exists_contDiffOn_of_isSmoothEmbedding {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d k : ℕ} {Z : Set E}
    {instC : ChartedSpace (Fin d → ℝ) Z} :
    let _ := instC
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) k (Subtype.val : Z → E) →
    ∀ {φ : Z → ℝ} {xBar : E} (hxBar : xBar ∈ Z),
      ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) k φ ⟨xBar, hxBar⟩ ↔
        ∃ V : Set E, IsOpen V ∧ xBar ∈ V ∧
          ∃ g : E → ℝ, ContDiffOn ℝ k g V ∧ ∀ z : Z, z.val ∈ V → φ z = g z.val := by
  intro inst_cs hemb φ xBar hxBar
  let x₀ : Z := ⟨xBar, hxBar⟩
  constructor
  · intro hφ
    let C := hemb.isImmersion.complement
    have himm := hemb.isImmersion.isImmersionOfComplement_complement x₀
    have hx₀_src : x₀ ∈ himm.domChart.source := himm.mem_domChart_source
    have hdom_symm_mdiff : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) k
        himm.domChart.symm himm.domChart.target := by
      simpa only [OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_target,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
        preimage_id, Function.id_comp, Function.comp_id, image_id] using
        contMDiffOn_extend_symm himm.domChart_mem_maximalAtlas
    have hcod_cd : ContDiffOn ℝ k himm.codChart himm.codChart.source :=
      contMDiffOn_iff_contDiffOn.1 (by
        simpa only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
          Function.id_comp] using himm.codChart.contMDiffOn_extend himm.codChart_mem_maximalAtlas)
    let u₀ : Fin d → ℝ := himm.domChart x₀
    have hcomp_cd : ContDiffAt ℝ k (φ ∘ himm.domChart.symm) u₀ := contMDiffAt_iff_contDiffAt.1
      ((by rwa [himm.domChart.left_inv hx₀_src] :
        ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) k φ (himm.domChart.symm u₀)).comp u₀
        (hdom_symm_mdiff.contMDiffAt
          (himm.domChart.open_target.mem_nhds (himm.domChart.map_source hx₀_src))))
    obtain ⟨B, hB_mem, hB_open, hu₀B⟩ := eventually_nhds_iff.1 (hcomp_cd.eventually (by simp))
    have hB_cd : ContDiffOn ℝ k (φ ∘ himm.domChart.symm) B :=
      fun u hu ↦ (hB_mem u hu).contDiffWithinAt
    obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.1 himm.domChart.open_source
    let π : E → (Fin d → ℝ) :=
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) C).comp himm.equiv.symm.toContinuousLinearMap
    have hπ_cd : ContDiff ℝ k π := ContinuousLinearMap.contDiff _
    let V : Set E := (himm.codChart.source ∩ (π ∘ himm.codChart) ⁻¹' B) ∩ W₀
    have hV_open : IsOpen V :=
      ((hπ_cd.continuous.comp_continuousOn himm.codChart.continuousOn).isOpen_inter_preimage
        himm.codChart.open_source hB_open).inter hW₀_open
    have hchart_eq : ∀ z : Z, z ∈ himm.domChart.source →
        himm.codChart z.val = himm.equiv (himm.domChart z, 0) := fun z hz ↦ by
      have h := himm.writtenInCharts (by
        simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, range_id, inter_univ, preimage_id] using
          himm.domChart.map_source hz)
      simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq, himm.domChart.left_inv hz] using h
    have hxBarV : xBar ∈ V := ⟨⟨himm.mem_codChart_source, by
        change π (himm.codChart x₀.val) ∈ B
        rw [hchart_eq x₀ hx₀_src]; simpa [π, u₀] using hu₀B⟩,
      show x₀ ∈ Subtype.val ⁻¹' W₀ from hW₀_eq.symm ▸ hx₀_src⟩
    refine ⟨V, hV_open, hxBarV, (φ ∘ himm.domChart.symm) ∘ π ∘ himm.codChart, ?_, fun z hzV ↦ ?_⟩
    · exact hB_cd.comp ((hπ_cd.comp_contDiffOn hcod_cd).mono
        (inter_subset_left.trans inter_subset_left)) fun _ hy ↦ hy.1.2
    · have hz_src : z ∈ himm.domChart.source := hW₀_eq ▸ hzV.2
      symm; change φ (himm.domChart.symm (π (himm.codChart z.val))) = φ z
      rw [hchart_eq z hz_src, show π (himm.equiv (himm.domChart z, 0)) = himm.domChart z
        by simp [π], himm.domChart.left_inv hz_src]
  · rintro ⟨V, hV_open, hxBarV, g, hg_cd, hφg⟩
    have hg_mdiff : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) k g xBar :=
      contMDiffAt_iff_contDiffAt.2 (hg_cd.contDiffAt (hV_open.mem_nhds hxBarV))
    refine (hg_mdiff.comp x₀ (hemb.contMDiff x₀)).congr_of_eventuallyEq ?_
    filter_upwards [(hV_open.preimage continuous_subtypeVal).mem_nhds hxBarV] with z hz
    exact hφg z hz

/-- Equivalence between local ambient `C²` agreement for `f : H → EReal` on `M ∩ U` and local
finiteness along `M` plus manifold `C²` smoothness of `p ↦ (f p.1).toReal` in the induced smooth
embedding structure on `↥(M ∩ U)`. -/
theorem exists_contDiffOn_ereal_eq_iff_contMDiffAt_inducedManifold {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {d : ℕ} {M U : Set H} (hU : IsOpen U) {xBar : H} (hxBar : xBar ∈ M ∩ U)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ) d (M ∩ U)) {f : H → EReal} :
    (∃ U' : Set H, IsOpen U' ∧ U' ⊆ U ∧ xBar ∈ U' ∧
      ∃ g : H → ℝ, ContDiffOn ℝ 2 g U' ∧ ∀ z ∈ M ∩ U', f z = (g z : EReal)) ↔
    ((∀ᶠ z in 𝓝[M] xBar, f z ≠ ⊥ ∧ f z ≠ ⊤) ∧
      ∃ C : ChartedSpace (Fin d → ℝ) ↥(M ∩ U),
        let _ := C
        IsManifold 𝓘(ℝ, Fin d → ℝ) (2 : ℕ) ↥(M ∩ U) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, H) (2 : ℕ)
          (Subtype.val : ↥(M ∩ U) → H) ∧
        ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) (2 : ℕ) (fun p : ↥(M ∩ U) ↦ (f p.val).toReal)
          ⟨xBar, hxBar⟩) := by
  constructor
  · rintro ⟨U', hU'_open, _, hxBarU', g, hg, hfg⟩
    refine ⟨eventually_nhdsWithin_iff.2 ?_, ?_⟩
    · filter_upwards [hU'_open.mem_nhds hxBarU'] with z hzU' hzM
      rw [hfg z ⟨hzM, hzU'⟩]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    · obtain ⟨C, hman, hemb⟩ := hM.exists_inducedManifold_smoothEmbedding
      let _ := C
      refine ⟨C, hman, hemb, (contMDiffAt_iff_exists_contDiffOn_of_isSmoothEmbedding hemb
        hxBar).2 ⟨U', hU'_open, hxBarU', g, hg, fun z hzU' ↦ ?_⟩⟩
      rw [hfg z.val ⟨z.property.1, hzU'⟩, EReal.toReal_coe]
  · rintro ⟨hfin, C, hman, hemb, hmdiff⟩
    let _ := C
    obtain ⟨V, hV_open, hxBarV, g, hg, hφg⟩ :=
      (contMDiffAt_iff_exists_contDiffOn_of_isSmoothEmbedding hemb hxBar).1 hmdiff
    obtain ⟨W₀, hW₀_fin, hW₀_open, hxBarW₀⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfin)
    refine ⟨U ∩ V ∩ W₀, (hU.inter hV_open).inter hW₀_open,
      inter_subset_left.trans inter_subset_left, ⟨⟨hxBar.2, hxBarV⟩, hxBarW₀⟩,
      g, hg.mono (inter_subset_left.trans inter_subset_right),
      fun z ⟨hzM, ⟨hzU, hzV⟩, hzW₀⟩ ↦ ?_⟩
    obtain ⟨hb, ht⟩ := hW₀_fin hzW₀ hzM
    have hval := hφg ⟨z, ⟨hzM, hzU⟩⟩ hzV; dsimp only at hval
    rw [← hval, EReal.coe_toReal ht hb]

end SubmanifoldGeometry

/-! ### Partial smoothness and $C^2$ perturbation stability -/

section PartlySmoothDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real functional `f : H → EReal` is *(embedded-)partly smooth at `xBar` relative to
`M`* (Lewis 2002, Definition 2.7; Hare & Lewis 2004, Definition 2.2) if `xBar ∈ M`, `M ∩ U` is
locally a `d`-dimensional `C²` embedded submanifold on which `f` agrees with a `C²` function, `f`
is locally finite and subdifferentially regular along `M`, the affine span of
`innerLimitingSubdiff f xBar` has direction equal to the normal space of `M` at `xBar`, and
`innerLimitingSubdiff f` is both inner and outer semicontinuous along `M` at `xBar` (complementing
the submersion-based `VariationalAnalysis.IsPartlySmoothAt` in `PartlySmooth`). -/
def IsEmbeddedPartlySmoothAt (f : H → EReal) (M : Set H) (xBar : H) : Prop :=
  xBar ∈ M ∧
    (∃ U : Set H, IsOpen U ∧ xBar ∈ U ∧ ∃ d : ℕ,
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ U) ∧
      ∃ g : H → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
    (∀ᶠ z in 𝓝[M] xBar, f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ (innerLimitingSubdiff f z).Nonempty ∧
      innerLimitingSubdiff f z = innerFrechetSubdiff f z) ∧
    (affineSpan ℝ (innerLimitingSubdiff f xBar)).direction =
      ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ ∧
    Dynamics.IsLowerSemicontinuousSetValuedWithinAt (innerLimitingSubdiff f) M xBar ∧
    Dynamics.IsOuterSemicontinuousWithinAt (innerLimitingSubdiff f) M xBar

/-- Definitional unfolding of `VariationalAnalysis.IsEmbeddedPartlySmoothAt`. -/
theorem isEmbeddedPartlySmoothAt_def (f : H → EReal) (M : Set H) (xBar : H) :
    IsEmbeddedPartlySmoothAt f M xBar = (xBar ∈ M ∧
      (∃ U : Set H, IsOpen U ∧ xBar ∈ U ∧ ∃ d : ℕ,
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ U) ∧
        ∃ g : H → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
      (∀ᶠ z in 𝓝[M] xBar, f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ (innerLimitingSubdiff f z).Nonempty ∧
        innerLimitingSubdiff f z = innerFrechetSubdiff f z) ∧
      (affineSpan ℝ (innerLimitingSubdiff f xBar)).direction =
        ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ ∧
      Dynamics.IsLowerSemicontinuousSetValuedWithinAt (innerLimitingSubdiff f) M xBar ∧
      Dynamics.IsOuterSemicontinuousWithinAt (innerLimitingSubdiff f) M xBar) := propext Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsEmbeddedPartlySmoothAt`. -/
@[simp, grind =]
theorem isEmbeddedPartlySmoothAt_iff {f : H → EReal} {M : Set H} {xBar : H} :
    IsEmbeddedPartlySmoothAt f M xBar ↔ xBar ∈ M ∧
      (∃ U : Set H, IsOpen U ∧ xBar ∈ U ∧ ∃ d : ℕ,
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ U) ∧
        ∃ g : H → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
      (∀ᶠ z in 𝓝[M] xBar, f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ (innerLimitingSubdiff f z).Nonempty ∧
        innerLimitingSubdiff f z = innerFrechetSubdiff f z) ∧
      (affineSpan ℝ (innerLimitingSubdiff f xBar)).direction =
        ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ ∧
      Dynamics.IsLowerSemicontinuousSetValuedWithinAt (innerLimitingSubdiff f) M xBar ∧
      Dynamics.IsOuterSemicontinuousWithinAt (innerLimitingSubdiff f) M xBar := Iff.rfl

/-- Base-point membership `xBar ∈ M` extracted from `IsEmbeddedPartlySmoothAt`. -/
theorem IsEmbeddedPartlySmoothAt.mem {f : H → EReal} {M : Set H} {xBar : H}
    (h : IsEmbeddedPartlySmoothAt f M xBar) : xBar ∈ M := h.1

/-- Local `C²` embedded submanifold and `C²` extension witness (`IsEmbeddedPartlySmoothAt`). -/
theorem IsEmbeddedPartlySmoothAt.exists_isEmbeddedSubmanifold_and_contDiffOn {f : H → EReal}
    {M : Set H} {xBar : H} (h : IsEmbeddedPartlySmoothAt f M xBar) :
    ∃ U : Set H, IsOpen U ∧ xBar ∈ U ∧ ∃ d : ℕ,
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ U) ∧
      ∃ g : H → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ z ∈ M ∩ U, f z = (g z : EReal) := h.2.1

/-- Subdifferential regularity along `M` near `xBar` extracted from `IsEmbeddedPartlySmoothAt`. -/
theorem IsEmbeddedPartlySmoothAt.eventually_regular {f : H → EReal} {M : Set H} {xBar : H}
    (h : IsEmbeddedPartlySmoothAt f M xBar) :
    ∀ᶠ z in 𝓝[M] xBar, f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ (innerLimitingSubdiff f z).Nonempty ∧
      innerLimitingSubdiff f z = innerFrechetSubdiff f z := h.2.2.1

/-- Normal-space sharpness identity extracted from `IsEmbeddedPartlySmoothAt`. -/
theorem IsEmbeddedPartlySmoothAt.direction_affineSpan_eq {f : H → EReal} {M : Set H} {xBar : H}
    (h : IsEmbeddedPartlySmoothAt f M xBar) :
    (affineSpan ℝ (innerLimitingSubdiff f xBar)).direction =
      ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ := h.2.2.2.1

/-- Inner semicontinuity of `innerLimitingSubdiff f` along `M`. -/
theorem IsEmbeddedPartlySmoothAt.isLowerSemicontinuousSetValuedWithinAt {f : H → EReal} {M : Set H}
    {xBar : H} (h : IsEmbeddedPartlySmoothAt f M xBar) :
    Dynamics.IsLowerSemicontinuousSetValuedWithinAt (innerLimitingSubdiff f) M xBar := h.2.2.2.2.1

/-- Outer semicontinuity of `innerLimitingSubdiff f` along `M`. -/
theorem IsEmbeddedPartlySmoothAt.isOuterSemicontinuousWithinAt {f : H → EReal} {M : Set H}
    {xBar : H} (h : IsEmbeddedPartlySmoothAt f M xBar) :
    Dynamics.IsOuterSemicontinuousWithinAt (innerLimitingSubdiff f) M xBar := h.2.2.2.2.2

end PartlySmoothDefs

section PartlySmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Under `IsEmbeddedPartlySmoothAt f M xBar`, the direction of the affine span of
`innerLimitingSubdiff f xBar` equals `innerLimitingNormalCone M xBar` as a subset of `H`. -/
theorem IsEmbeddedPartlySmoothAt.direction_affineSpan_eq_innerLimitingNormalCone {f : H → EReal}
    {M : Set H} {xBar : H} (h : IsEmbeddedPartlySmoothAt f M xBar) :
    ((affineSpan ℝ (innerLimitingSubdiff f xBar)).direction : Set H) =
      innerLimitingNormalCone M xBar := by
  obtain ⟨U, hU, hxU, d, hM, -⟩ := h.exists_isEmbeddedSubmanifold_and_contDiffOn
  rw [h.direction_affineSpan_eq,
    innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter
      (by norm_num : (1 : ℕ∞ω) ≤ 2) hU h.mem hxU hM]

/-- Under `IsEmbeddedPartlySmoothAt f M xBar`, the direction of the affine span of
`innerLimitingSubdiff f xBar` equals `innerFrechetNormalCone M xBar` as a subset of `H`. -/
theorem IsEmbeddedPartlySmoothAt.direction_affineSpan_eq_innerFrechetNormalCone {f : H → EReal}
    {M : Set H} {xBar : H} (h : IsEmbeddedPartlySmoothAt f M xBar) :
    ((affineSpan ℝ (innerLimitingSubdiff f xBar)).direction : Set H) =
      innerFrechetNormalCone M xBar := by
  obtain ⟨U, hU, hxU, d, hM, -⟩ := h.exists_isEmbeddedSubmanifold_and_contDiffOn
  rw [h.direction_affineSpan_eq,
    innerFrechetNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter
      (by norm_num : (1 : ℕ∞ω) ≤ 2) hU h.mem hxU hM]

/-- Characterization of `IsEmbeddedPartlySmoothAt` via `innerLimitingNormalCone M xBar`. -/
theorem isEmbeddedPartlySmoothAt_iff_innerLimitingNormalCone {f : H → EReal} {M : Set H}
    {xBar : H} :
    IsEmbeddedPartlySmoothAt f M xBar ↔ xBar ∈ M ∧
      (∃ U : Set H, IsOpen U ∧ xBar ∈ U ∧ ∃ d : ℕ,
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ U) ∧
        ∃ g : H → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
      (∀ᶠ z in 𝓝[M] xBar, f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ (innerLimitingSubdiff f z).Nonempty ∧
        innerLimitingSubdiff f z = innerFrechetSubdiff f z) ∧
      ((affineSpan ℝ (innerLimitingSubdiff f xBar)).direction : Set H) =
        innerLimitingNormalCone M xBar ∧
      Dynamics.IsLowerSemicontinuousSetValuedWithinAt (innerLimitingSubdiff f) M xBar ∧
      Dynamics.IsOuterSemicontinuousWithinAt (innerLimitingSubdiff f) M xBar := by
  refine ⟨fun h ↦ ⟨h.mem, h.exists_isEmbeddedSubmanifold_and_contDiffOn, h.eventually_regular,
    h.direction_affineSpan_eq_innerLimitingNormalCone,
    IsEmbeddedPartlySmoothAt.isLowerSemicontinuousSetValuedWithinAt h,
    IsEmbeddedPartlySmoothAt.isOuterSemicontinuousWithinAt h⟩, ?_⟩
  rintro ⟨hxM, ⟨U, hU, hxU, d, hM, g, hg, hfg⟩, hreg, hsharp, hlsc, hosc⟩
  rw [innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace_of_inter
    (by norm_num : (1 : ℕ∞ω) ≤ 2) hU hxM hxU hM, SetLike.coe_set_eq] at hsharp
  exact ⟨hxM, ⟨U, hU, hxU, d, hM, g, hg, hfg⟩, hreg, hsharp, hlsc, hosc⟩

omit [FiniteDimensional ℝ H] in
private lemma mem_innerFrechetSubdiff_add_coe_iff_of_hasFDerivAt {ψ : H → EReal} {f : H → ℝ}
    {g x w : H} (hf : HasFDerivAt f (innerSL ℝ g) x) :
    w ∈ innerFrechetSubdiff (fun y ↦ ψ y + (f y : EReal)) x ↔
      w - g ∈ innerFrechetSubdiff ψ x := by
  have haux : ∀ (φ : H → EReal) (h : H → ℝ) (h' v : H),
      HasFDerivAt h (innerSL ℝ h') x → v ∈ innerFrechetSubdiff φ x →
      v + h' ∈ innerFrechetSubdiff (fun y ↦ φ y + (h y : EReal)) x := by
    intro φ h h' v hh hv
    rcases mem_innerFrechetSubdiff_iff_exists_pos.1 hv with ⟨hbot, htop, hv⟩
    refine mem_innerFrechetSubdiff_iff_exists_pos.2 ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]; exact EReal.coe_ne_bot _
    · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]; exact EReal.coe_ne_top _
    · obtain ⟨δ₁, hδ₁, h1⟩ := hv (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hh.isLittleO.bound (half_pos hε))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      have hφy := h1 y (hy.trans_le (min_le_left _ _))
      have hhy := h2 (by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _))
      rw [Real.norm_eq_abs, innerSL_apply_apply] at hhy
      have hhy_low : h x + ⟪h', y - x⟫_ℝ - (ε / 2) * ‖y - x‖ ≤ h y := by linarith [(abs_le.1 hhy).1]
      rw [toReal_add_coe_of_ne hbot htop]
      cases hφ_val : φ y with
      | bot => rw [hφ_val] at hφy; exact (EReal.coe_ne_bot _ (le_bot_iff.1 hφy)).elim
      | top => simp
      | coe s =>
        rw [hφ_val, EReal.coe_le_coe_iff] at hφy
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_add_left]; linarith
  refine ⟨fun hw ↦ ?_, fun hw ↦ by simpa only [sub_add_cancel] using haux ψ f g (w - g) hf hw⟩
  have h := haux (fun y ↦ ψ y + (f y : EReal)) (-f) (-g) w (by rw [map_neg]; exact hf.neg) hw
  have hcancel : (fun y ↦ ψ y + (f y : EReal) + ((-f) y : EReal)) = ψ := by
    ext y; cases ψ y with
    | bot | top => simp
    | coe a => rw [Pi.neg_apply, ← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]
  rwa [hcancel, ← sub_eq_add_neg] at h

private lemma innerLimitingSubdiff_add_coe_eq_vadd_of_contDiffAt {ψ : H → EReal} {f : H → ℝ}
    {x : H} (hf : ContDiffAt ℝ 1 f x) :
    innerLimitingSubdiff (fun y ↦ ψ y + (f y : EReal)) x =
      gradient f x +ᵥ innerLimitingSubdiff ψ x := by
  ext w; rw [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf, mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub]

private lemma innerFrechetSubdiff_add_coe_eq_vadd_of_contDiffAt {ψ : H → EReal} {f : H → ℝ}
    {x : H} (hf : ContDiffAt ℝ 1 f x) :
    innerFrechetSubdiff (fun y ↦ ψ y + (f y : EReal)) x =
      gradient f x +ᵥ innerFrechetSubdiff ψ x := by
  have hgrad : HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
    rw [innerSL_gradient_eq_fderiv]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  ext w; rw [mem_innerFrechetSubdiff_add_coe_iff_of_hasFDerivAt hgrad,
    mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

/-- **Smooth perturbation invariance of partial smoothness (Lewis 2002, Corollary 4.7).** If `ψ`
is partly smooth at `xBar` relative to `M` and `f₀ : H → ℝ` is `C²` at `xBar`, then
`fun z ↦ ψ z + (f₀ z : EReal)` is partly smooth at `xBar` relative to `M`. -/
theorem IsEmbeddedPartlySmoothAt.add_coe_of_contDiffAt {ψ : H → EReal} {f₀ : H → ℝ} {M : Set H}
    {xBar : H} (hψ : IsEmbeddedPartlySmoothAt ψ M xBar) (hf₀ : ContDiffAt ℝ 2 f₀ xBar) :
    IsEmbeddedPartlySmoothAt (fun z ↦ ψ z + (f₀ z : EReal)) M xBar := by
  obtain ⟨U, hU, hxU, d, hM, g, hg, hψg⟩ := hψ.exists_isEmbeddedSubmanifold_and_contDiffOn
  obtain ⟨W, hW_mem, hW_open, hxW⟩ := eventually_nhds_iff.1 (hf₀.eventually (by simp))
  have hf₀_cd2 : ContDiffOn ℝ 2 f₀ W := fun z hz ↦ (hW_mem z hz).contDiffWithinAt
  have hf₀_cd1_at : ∀ z ∈ W, ContDiffAt ℝ 1 f₀ z := fun z hz ↦ (hW_mem z hz).of_le (by norm_num)
  have hgrad_cont : ContinuousAt (gradient f₀) xBar :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
      ((hf₀.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousAt_fderiv (by simp))
  refine ⟨hψ.mem, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨U ∩ W, hU.inter hW_open, ⟨hxU, hxW⟩, d, ?_, fun z ↦ g z + f₀ z,
      (hg.mono inter_subset_left).add (hf₀_cd2.mono inter_subset_right),
      fun z ⟨hzM, hzU, _⟩ ↦ by dsimp only; rw [hψg z ⟨hzM, hzU⟩, EReal.coe_add]⟩
    rw [show M ∩ (U ∩ W) = (M ∩ U) ∩ W by rw [inter_assoc]]
    exact Manifold.isEmbeddedSubmanifold_inter_isOpen hM hW_open
  · filter_upwards [hψ.eventually_regular,
      eventually_nhdsWithin_of_eventually_nhds (hW_open.mem_nhds hxW)] with
      z ⟨hb, ht, hne, hreg⟩ hzW
    have hcd1 := hf₀_cd1_at z hzW
    rw [innerLimitingSubdiff_add_coe_eq_vadd_of_contDiffAt hcd1,
      innerFrechetSubdiff_add_coe_eq_vadd_of_contDiffAt hcd1, hreg]
    refine ⟨?_, ?_, (hreg ▸ hne).vadd_set, rfl⟩ <;>
      · rw [← EReal.coe_toReal ht hb, ← EReal.coe_add]; simp
  · rw [innerLimitingSubdiff_add_coe_eq_vadd_of_contDiffAt (hf₀_cd1_at xBar hxW),
      direction_affineSpan_vadd, hψ.direction_affineSpan_eq]
  · rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]; intro y hy ε hε
    rw [innerLimitingSubdiff_add_coe_eq_vadd_of_contDiffAt (hf₀_cd1_at xBar hxW)] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨δ₁, hδ₁, h1⟩ := Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1
      hψ.isLowerSemicontinuousSetValuedWithinAt y₀ hy₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1
      (Filter.inter_mem (hW_open.mem_nhds hxW)
        (hgrad_cont.tendsto.eventually (Metric.ball_mem_nhds (gradient f₀ xBar) (half_pos hε))))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ζ hζ hdist ↦ ?_⟩
    obtain ⟨w₀, hw₀, hdw₀⟩ := h1 ζ hζ (hdist.trans_le (min_le_left _ _))
    obtain ⟨hζW, hdgrad⟩ := h2 (hdist.trans_le (min_le_right _ _))
    refine ⟨gradient f₀ ζ + w₀, ?_, ?_⟩
    · rw [innerLimitingSubdiff_add_coe_eq_vadd_of_contDiffAt (hf₀_cd1_at ζ hζW)]
      exact ⟨w₀, hw₀, rfl⟩
    · change dist (gradient f₀ ζ) (gradient f₀ xBar) < ε / 2 at hdgrad
      dsimp only; rw [vadd_eq_add, dist_eq_norm, add_sub_add_comm]
      rw [dist_eq_norm] at hdgrad hdw₀; exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxsM hxst hyst hyt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hxst.eventually (hW_open.mem_nhds hxW))
    have hmem : ∀ n, ys (n + N) - gradient f₀ (xs (n + N)) ∈
        innerLimitingSubdiff ψ (xs (n + N)) := fun n ↦
      (mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt
        (hf₀_cd1_at _ (hN (n + N) (Nat.le_add_left N n)))).1 (hyst (n + N))
    exact (mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt (hf₀_cd1_at xBar hxW)).2
      (Dynamics.isOuterSemicontinuousWithinAt_iff.1 hψ.isOuterSemicontinuousWithinAt
        (fun n ↦ hxsM (n + N)) ((Filter.tendsto_add_atTop_iff_nat N).2 hxst) hmem
        (((Filter.tendsto_add_atTop_iff_nat N).2 hyt).sub
          (by simpa only [Function.comp_def] using
            hgrad_cont.tendsto.comp ((Filter.tendsto_add_atTop_iff_nat N).2 hxst))))

/-- Composite objective smoothness invariance for `IsEmbeddedPartlySmoothAt`. -/
theorem IsEmbeddedPartlySmoothAt.erealCompositeObj_of_contDiffAt {f₀ : H → ℝ} {ψ : H → EReal}
    {M : Set H} {xBar : H} (hf₀ : ContDiffAt ℝ 2 f₀ xBar)
    (hψ : IsEmbeddedPartlySmoothAt ψ M xBar) :
    IsEmbeddedPartlySmoothAt (TauCeti.erealCompositeObj f₀ ψ) M xBar := by
  rw [erealCompositeObj_eq_add_coe]; exact hψ.add_coe_of_contDiffAt hf₀

end PartlySmooth

/-! ### Active manifold identification (Hare & Lewis Theorem 5.3) -/

section ActiveManifoldIdentification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Active Manifold Identification (Hare & Lewis 2004, Theorem 5.3; pointwise form).** Let `f`
be prox-regular and subdifferentially continuous at `xBar` for `vBar`, partly smooth at `xBar`
relative to `M`, and satisfy the relative-interior nondegeneracy condition
`vBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff f xBar)`. Then for any sequences `x n → xBar`
and `v n → vBar` with `v n ∈ innerLimitingSubdiff f (x n)` eventually, `x n ∈ M` holds eventually
for all sufficiently large `n`. -/
theorem IsEmbeddedPartlySmoothAt.eventually_mem_of_isProxRegularAtFor {f : H → EReal} {M : Set H}
    {xBar vBar : H} (hps : IsEmbeddedPartlySmoothAt f M xBar)
    (hprox : IsProxRegularAtFor f xBar vBar) (hsub : IsSubdiffContinuousAtFor f xBar vBar)
    (hri : vBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff f xBar))
    {x v : ℕ → H} (hv : ∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hvt : Tendsto v atTop (𝓝 vBar)) :
    ∀ᶠ n in atTop, x n ∈ M := by
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ_prop⟩ :=
    Filter.extraction_of_frequently_atTop ((Filter.not_eventually.1 hnot).and_eventually hv)
  let x₁ : ℕ → H := x ∘ φ; let v₁ : ℕ → H := v ∘ φ
  have hx₁_not : ∀ n, x₁ n ∉ M := fun n ↦ (hφ_prop n).1
  have hv₁_mem : ∀ n, v₁ n ∈ innerLimitingSubdiff f (x₁ n) := fun n ↦ (hφ_prop n).2
  have hx₁ : Tendsto x₁ atTop (𝓝 xBar) := hx.comp hφ_mono.tendsto_atTop
  have hv₁ : Tendsto v₁ atTop (𝓝 vBar) := hvt.comp hφ_mono.tendsto_atTop
  have hfx₁ : Tendsto (fun n ↦ (f (x₁ n)).toReal) atTop (𝓝 (f xBar).toReal) :=
    hsub.2 hv₁_mem hx₁ hv₁
  obtain ⟨U, hU, hxU, d, hM, g, hg, hfg⟩ := hps.exists_isEmbeddedSubmanifold_and_contDiffOn
  obtain ⟨V, C, hV_open, hC_closed, hMU_eq⟩ := hM.isLocallyClosed
  have hxUV : xBar ∈ U ∩ V := ⟨hxU, (hMU_eq ▸ ⟨hps.mem, hxU⟩ : xBar ∈ V ∩ C).1⟩
  obtain ⟨r₁, hr₁, hball_UV⟩ := Metric.isOpen_iff.1 (hU.inter hV_open) xBar hxUV
  let r₀ : ℝ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  have hcb_UV : Metric.closedBall xBar r₀ ⊆ U ∩ V :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hball_UV
  let K : Set H := M ∩ Metric.closedBall xBar r₀
  have hK_closed : IsClosed K := by
    have hK_eq_C : K = C ∩ Metric.closedBall xBar r₀ := by
      ext z; refine ⟨fun ⟨hzM, hzcb⟩ ↦ ⟨(hMU_eq ▸ ⟨hzM, (hcb_UV hzcb).1⟩ : z ∈ V ∩ C).2, hzcb⟩,
        fun ⟨hzC, hzcb⟩ ↦ ⟨(hMU_eq.symm ▸ ⟨(hcb_UV hzcb).2, hzC⟩ : z ∈ M ∩ U).1, hzcb⟩⟩
    rw [hK_eq_C]; exact hC_closed.inter Metric.isClosed_closedBall
  have hxBarK : xBar ∈ K := ⟨hps.mem, Metric.mem_closedBall_self hr₀.le⟩
  choose y hyK hy_dist hy_fnorm using fun n ↦
    exists_mem_innerFrechetNormalCone_of_isClosed hK_closed ⟨xBar, hxBarK⟩ (x₁ n)
  have hxy_zero : Tendsto (fun n ↦ ‖x₁ n - y n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hx₁)
    rw [hy_dist n, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxBarK
  have hy_lim : Tendsto y atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hxy_zero.add (tendsto_iff_norm_sub_tendsto_zero.1 hx₁))
    have htri := dist_triangle (y n) (x₁ n) xBar
    rwa [dist_eq_norm, dist_comm (y n) (x₁ n), dist_eq_norm, dist_eq_norm] at htri
  have hxy_pos : ∀ n, 0 < ‖x₁ n - y n‖ := fun n ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx₁_not n (hEq ▸ (hyK n).1))
  let u : ℕ → H := fun n ↦ (‖x₁ n - y n‖)⁻¹ • (x₁ n - y n)
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : H) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hxy_pos n).ne']
  have hu_fnorm_ev : ∀ᶠ n in atTop, u n ∈ innerFrechetNormalCone M (y n) := by
    filter_upwards [hy_lim.eventually (Metric.ball_mem_nhds xBar hr₀)] with n hyn
    have hK_ball : K ∩ Metric.ball xBar r₀ = M ∩ Metric.ball xBar r₀ := by
      ext z; simp only [K, mem_inter_iff]
      exact ⟨fun ⟨⟨hzM, _⟩, hzb⟩ ↦ ⟨hzM, hzb⟩,
        fun ⟨hzM, hzb⟩ ↦ ⟨⟨hzM, Metric.ball_subset_closedBall hzb⟩, hzb⟩⟩
    rw [← innerFrechetNormalCone_inter_isOpen Metric.isOpen_ball hyn, ← hK_ball,
      innerFrechetNormalCone_inter_isOpen Metric.isOpen_ball hyn]
    exact smul_mem_innerFrechetNormalCone (inv_nonneg.2 (norm_nonneg _)) (hy_fnorm n)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hu_fnorm_ev
  obtain ⟨uBar, huBar_sp, ψ, hψ_mono, hu_sub⟩ :=
    (isCompact_sphere (0 : H) 1).tendsto_subseq fun n ↦ hu_sphere (n + N₀)
  let τ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hτ_tendsto : Tendsto τ atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop
  have hyτ_lim : Tendsto (y ∘ τ) atTop (𝓝 xBar) := hy_lim.comp hτ_tendsto
  have huBar_lnorm : uBar ∈ innerLimitingNormalCone M xBar :=
    mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨y ∘ τ, u ∘ τ, fun k ↦ (hyK (τ k)).1, hyτ_lim, hu_sub,
        fun k ↦ hN₀ (τ k) (Nat.le_add_left N₀ (ψ k))⟩
  have huBar_dir : uBar ∈ (affineSpan ℝ (innerLimitingSubdiff f xBar)).direction := by
    change uBar ∈ ((affineSpan ℝ (innerLimitingSubdiff f xBar)).direction : Set H)
    rwa [hps.direction_affineSpan_eq_innerLimitingNormalCone]
  have huBar_norm : ‖uBar‖ = 1 := mem_sphere_zero_iff_norm.1 huBar_sp
  rcases hprox with ⟨_, _, ε, hε, r, _, hquad⟩
  obtain ⟨δ₀, hδ₀, hδ₀_mem⟩ := Metric.eventually_nhds_iff.1
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hri huBar_dir)
  let δ : ℝ := min (δ₀ / 2) (ε / 2); have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hε)
  let wBar : H := vBar + δ • uBar
  have hwBar_mem : wBar ∈ innerLimitingSubdiff f xBar := hδ₀_mem (by
    rw [Real.dist_0_eq_abs, abs_of_pos hδ]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hwBar_dist : dist wBar vBar < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, huBar_norm,
      mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨w, hw_mem_ev, hw_lim⟩ := exists_seq_tendsto_of_isLowerSemicontinuousSetValuedWithinAt
    hps.isLowerSemicontinuousSetValuedWithinAt hwBar_mem (fun k ↦ (hyK (τ k)).1) hyτ_lim
  have hfyτ : Tendsto (fun k ↦ (f (y (τ k))).toReal) atTop (𝓝 (f xBar).toReal) := by
    have hEq : ∀ k, (f (y (τ k))).toReal = g (y (τ k)) := fun k ↦ by
      rw [hfg (y (τ k)) ⟨(hyK (τ k)).1, (hcb_UV (hyK (τ k)).2).1⟩, EReal.toReal_coe]
    have hxBar_eq : (f xBar).toReal = g xBar := by rw [hfg xBar ⟨hps.mem, hxU⟩, EReal.toReal_coe]
    simpa only [hEq, hxBar_eq, Function.comp_def] using
      (hg.contDiffAt (hU.mem_nhds hxU)).continuousAt.tendsto.comp hyτ_lim
  have hxτ := hx₁.comp hτ_tendsto; have hvτ := hv₁.comp hτ_tendsto
  have hfxτ := hfx₁.comp hτ_tendsto; have hxyτ_zero := hxy_zero.comp hτ_tendsto
  have hev_ineq : ∀ᶠ k in atTop, ⟪w k - v₁ (τ k), u (τ k)⟫_ℝ ≤ r * ‖x₁ (τ k) - y (τ k)‖ := by
    filter_upwards [hxτ.eventually (Metric.closedBall_mem_nhds xBar hε),
      hyτ_lim.eventually (Metric.closedBall_mem_nhds xBar hε),
      hvτ.eventually (Metric.closedBall_mem_nhds vBar hε),
      hw_lim.eventually (Metric.isOpen_ball.mem_nhds hwBar_dist), hw_mem_ev,
      hfxτ.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar).toReal hε)),
      hfyτ.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar).toReal hε))] with
      k hxk_cb hyk_cb hvk_cb hwk_b hwk_mem hfxk_lt hfyk_lt
    obtain ⟨hbx, htx⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff (hv₁_mem (τ k))
    obtain ⟨hby, hty⟩ := ne_bot_and_ne_top_of_mem_innerLimitingSubdiff hwk_mem
    have hfxk_le : f (x₁ (τ k)) ≤ (((f xBar).toReal + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal htx hbx, EReal.coe_le_coe_iff]; exact le_of_lt hfxk_lt
    have hfyk_le : f (y (τ k)) ≤ (((f xBar).toReal + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hty hby, EReal.coe_le_coe_iff]; exact le_of_lt hfyk_lt
    have h1 := hquad (x₁ (τ k)) hxk_cb (y (τ k)) hyk_cb hfxk_le (v₁ (τ k)) ⟨hv₁_mem (τ k), hvk_cb⟩
    have h2 := hquad (y (τ k)) hyk_cb (x₁ (τ k)) hxk_cb hfyk_le (w k)
      ⟨hwk_mem, Metric.ball_subset_closedBall hwk_b⟩
    rw [← EReal.coe_toReal hty hby, EReal.coe_le_coe_iff, norm_sub_rev (y (τ k)) (x₁ (τ k))] at h1
    rw [← EReal.coe_toReal htx hbx, EReal.coe_le_coe_iff] at h2
    have hsum : ⟪w k - v₁ (τ k), x₁ (τ k) - y (τ k)⟫_ℝ ≤ r * ‖x₁ (τ k) - y (τ k)‖ ^ 2 := by
      have hinner : ⟪w k - v₁ (τ k), x₁ (τ k) - y (τ k)⟫_ℝ =
          ⟪w k, x₁ (τ k) - y (τ k)⟫_ℝ + ⟪v₁ (τ k), y (τ k) - x₁ (τ k)⟫_ℝ := by
        rw [inner_sub_left, ← neg_sub (x₁ (τ k)) (y (τ k)), inner_neg_right]; ring
      linarith
    have hpos := hxy_pos (τ k)
    simpa only [u, Function.comp_apply, inner_smul_right,
      show (‖x₁ (τ k) - y (τ k)‖)⁻¹ * (r * ‖x₁ (τ k) - y (τ k)‖ ^ 2) =
        r * ‖x₁ (τ k) - y (τ k)‖ by field_simp [hpos.ne']] using
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
  have hlhs : Tendsto (fun k ↦ ⟪w k - v₁ (τ k), u (τ k)⟫_ℝ) atTop (𝓝 δ) := by
    have htarget : ⟪wBar - vBar, uBar⟫_ℝ = δ := by
      rw [show wBar - vBar = δ • uBar from add_sub_cancel_left vBar (δ • uBar),
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, huBar_norm, one_pow,
        mul_one]
    rw [← htarget]; exact Tendsto.inner (hw_lim.sub hvτ) hu_sub
  have hrhs : Tendsto (fun k ↦ r * ‖x₁ (τ k) - y (τ k)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul hxyτ_zero
  linarith [le_of_tendsto_of_tendsto hlhs hrhs hev_ineq]

/-- **Active Manifold Identification (Hare & Lewis 2004, Theorem 5.3).** Let `f : H → EReal` be
prox-regular, subdifferentially continuous, and partly smooth at `xBar` relative to `M`, with
`vBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff f xBar)`. Whenever `x n → xBar`, `v n → vBar`,
and `v n ∈ innerLimitingSubdiff f (x n)` eventually, `x n ∈ M` eventually. -/
theorem IsEmbeddedPartlySmoothAt.eventually_mem_of_isProxRegularAt {f : H → EReal} {M : Set H}
    {xBar vBar : H} (hps : IsEmbeddedPartlySmoothAt f M xBar)
    (hprox : IsProxRegularAt f xBar) (hsub : IsSubdiffContinuousAt f xBar)
    (hri : vBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff f xBar))
    {x v : ℕ → H} (hv : ∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hvt : Tendsto v atTop (𝓝 vBar)) :
    ∀ᶠ n in atTop, x n ∈ M :=
  have hvBar := intrinsicInterior_subset hri
  hps.eventually_mem_of_isProxRegularAtFor (hprox.for_mem hvBar) (hsub.for_mem hvBar) hri hv hx hvt

/-- Threshold-index formulation `∃ N, ∀ n ≥ N, x n ∈ M` of active manifold identification. -/
theorem IsEmbeddedPartlySmoothAt.exists_forall_ge_mem_of_isProxRegularAt {f : H → EReal} {M : Set H}
    {xBar vBar : H} (hps : IsEmbeddedPartlySmoothAt f M xBar)
    (hprox : IsProxRegularAt f xBar) (hsub : IsSubdiffContinuousAt f xBar)
    (hri : vBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff f xBar))
    {x v : ℕ → H} (hv : ∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hvt : Tendsto v atTop (𝓝 vBar)) :
    ∃ N : ℕ, ∀ n ≥ N, x n ∈ M :=
  Filter.eventually_atTop.1 (hps.eventually_mem_of_isProxRegularAt hprox hsub hri hv hx hvt)

/-- **Composite Active Manifold Identification (`C¹` smooth part).** For
`TauCeti.erealCompositeObj f₀ ψ` with `f₀` `C¹` at `xBar` and
`-gradient f₀ xBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff ψ xBar)`, any sequence `x n → xBar`
admitting composite subgradients `y n → 0` eventually lies in `M`. -/
theorem IsEmbeddedPartlySmoothAt.eventually_mem_of_erealCompositeObj_contDiffAt {f₀ : H → ℝ}
    {ψ : H → EReal} {M : Set H} {xBar : H}
    (hf₀ : ContDiffAt ℝ 1 f₀ xBar) (hps : IsEmbeddedPartlySmoothAt ψ M xBar)
    (hprox : IsProxRegularAt ψ xBar) (hsub : IsSubdiffContinuousAt ψ xBar)
    (hri : -gradient f₀ xBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff ψ xBar)) {x y : ℕ → H}
    (hy : ∀ᶠ n in atTop, y n ∈ innerLimitingSubdiff (TauCeti.erealCompositeObj f₀ ψ) (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hyt : Tendsto y atTop (𝓝 0)) : ∀ᶠ n in atTop, x n ∈ M := by
  have hv_mem : ∀ᶠ n in atTop, y n - gradient f₀ (x n) ∈ innerLimitingSubdiff ψ (x n) :=
    (hy.and (hx.eventually (hf₀.eventually (by simp)))).mono fun n ⟨hyn, hcd⟩ ↦
      (mem_innerLimitingSubdiff_erealCompositeObj_iff_of_contDiffAt hcd).1 hyn
  have hgrad_cont : ContinuousAt (gradient f₀) xBar :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
      (hf₀.continuousAt_fderiv (by simp))
  exact hps.eventually_mem_of_isProxRegularAt hprox hsub hri hv_mem hx
    (by simpa only [zero_sub, Function.comp_def] using hyt.sub (hgrad_cont.tendsto.comp hx))

/-- **Composite Active Manifold Identification (`L`-Lipschitz gradient part).** For
`TauCeti.erealCompositeObj f₀ ψ` with `TauCeti.HasLipschitzGrad L f₀ grad` and
`-grad xBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff ψ xBar)`, any sequence `x n → xBar`
admitting composite subgradients `y n → 0` eventually lies in `M`. -/
theorem IsEmbeddedPartlySmoothAt.eventually_mem_of_erealCompositeObj_hasLipschitzGrad {L : ℝ}
    {f₀ : H → ℝ} {grad : H → H} {ψ : H → EReal} {M : Set H} {xBar : H}
    (hf₀ : TauCeti.HasLipschitzGrad L f₀ grad) (hps : IsEmbeddedPartlySmoothAt ψ M xBar)
    (hprox : IsProxRegularAt ψ xBar) (hsub : IsSubdiffContinuousAt ψ xBar)
    (hri : -grad xBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff ψ xBar)) {x y : ℕ → H}
    (hy : ∀ᶠ n in atTop, y n ∈ innerLimitingSubdiff (TauCeti.erealCompositeObj f₀ ψ) (x n))
    (hx : Tendsto x atTop (𝓝 xBar)) (hyt : Tendsto y atTop (𝓝 0)) : ∀ᶠ n in atTop, x n ∈ M :=
  hps.eventually_mem_of_isProxRegularAt hprox hsub hri
    (hy.mono fun _ hyn ↦ (mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad hf₀).1
      hyn) hx
    (by simpa only [zero_sub, Function.comp_def] using
      hyt.sub (hf₀.continuous_grad.continuousAt.tendsto.comp hx))

/-- **Composite Active Manifold Identification (subdifferential distance-to-zero form).** If
`x n → xBar`, the composite limiting subdifferential at `x n` is eventually nonempty, and
`Metric.infDist 0 (innerLimitingSubdiff (erealCompositeObj f₀ ψ) (x n)) → 0`, then `x n ∈ M`
eventually. -/
theorem IsEmbeddedPartlySmoothAt.eventually_mem_of_infDist_hasLipschitzGrad {L : ℝ}
    {f₀ : H → ℝ} {grad : H → H} {ψ : H → EReal} {M : Set H} {xBar : H}
    (hf₀ : TauCeti.HasLipschitzGrad L f₀ grad) (hps : IsEmbeddedPartlySmoothAt ψ M xBar)
    (hprox : IsProxRegularAt ψ xBar) (hsub : IsSubdiffContinuousAt ψ xBar)
    (hri : -grad xBar ∈ intrinsicInterior ℝ (innerLimitingSubdiff ψ xBar))
    {x : ℕ → H} (hx : Tendsto x atTop (𝓝 xBar))
    (hne : ∀ᶠ n in atTop,
      (innerLimitingSubdiff (TauCeti.erealCompositeObj f₀ ψ) (x n)).Nonempty)
    (hdist : Tendsto (fun n ↦ Metric.infDist (0 : H)
      (innerLimitingSubdiff (TauCeti.erealCompositeObj f₀ ψ) (x n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, x n ∈ M := by
  obtain ⟨y, hy, hyt⟩ := exists_seq_tendsto_of_infDist_tendsto_zero hne hdist
  exact hps.eventually_mem_of_erealCompositeObj_hasLipschitzGrad hf₀ hprox hsub hri hy hx hyt

end ActiveManifoldIdentification

/-! ### Multidimensional witnesses and nondegeneracy sharpness -/

section Witnesses

/-- On any finite-dimensional real inner product space `H`, `z ↦ (‖z‖ : EReal)` is partly smooth
at `0` relative to `{0}`. -/
theorem isEmbeddedPartlySmoothAt_norm_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    IsEmbeddedPartlySmoothAt (fun z : H ↦ (‖z‖ : EReal)) ({0} : Set H) 0 := by
  have hprox : IsProxRegularAt (fun z : H ↦ (‖z‖ : EReal)) 0 :=
    isProxRegularAt_of_convexOn_continuousAt convexOn_univ_norm continuous_norm.continuousAt
  have hsub_eq :
      innerLimitingSubdiff (fun z : H ↦ (‖z‖ : EReal)) 0 = Metric.closedBall (0 : H) 1 := by
    simpa only [sub_zero] using innerLimitingSubdiff_norm_sub_self_eq_closedBall (0 : H)
  refine ⟨mem_singleton 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.univ, isOpen_univ, mem_univ 0, 0,
      (by simpa only [inter_univ] using
        Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, H)) (r := 2) (0 : H)),
      fun _ ↦ 0, contDiffOn_const, fun z ⟨hz, _⟩ ↦ by
        dsimp only; rw [mem_singleton_iff.1 hz, norm_zero]⟩
  · refine eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun z hz ↦ ?_)
    rw [mem_singleton_iff.1 hz]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      hsub_eq ▸ ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      hprox.innerLimitingSubdiff_eq_innerFrechetSubdiff⟩
  · rw [hsub_eq, Manifold.submanifoldTangentSubspace_singleton (I := 𝓘(ℝ, H)) (r := 2)
      (by norm_num) (0 : H), Submodule.map_bot, Submodule.bot_orthogonal_eq_top, eq_top_iff]
    intro v _; rw [direction_affineSpan]
    by_cases hv : v = 0
    · rw [hv]; exact Submodule.zero_mem _
    · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let u : H := (‖v‖)⁻¹ • v
      have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
      rw [show v = ‖v‖ • u by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]]
      exact Submodule.smul_mem _ _ (by
        simpa only [vsub_eq_sub, sub_zero] using
          vsub_mem_vectorSpan ℝ hu_mem (Metric.mem_closedBall_self zero_le_one))
  · intro V _ hne
    exact eventually_nhdsWithin_iff.2
      (Filter.Eventually.of_forall fun ζ hζ ↦ by rwa [mem_singleton_iff.1 hζ])
  · rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxs _ hys hyt
    exact (isClosed_innerLimitingSubdiff _ 0).mem_of_tendsto hyt (Filter.Eventually.of_forall
      fun n ↦ by simpa only [mem_singleton_iff.1 (hxs n)] using hys n)

/-- On any finite-dimensional real inner product space `H`, `0` belongs to `intrinsicInterior ℝ`
of `innerLimitingSubdiff (fun z ↦ (‖z‖ : EReal)) 0`. -/
theorem zero_mem_intrinsicInterior_innerLimitingSubdiff_norm_zero (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    (0 : H) ∈ intrinsicInterior ℝ (innerLimitingSubdiff (fun z : H ↦ (‖z‖ : EReal)) 0) := by
  have hsub_eq :
      innerLimitingSubdiff (fun z : H ↦ (‖z‖ : EReal)) 0 = Metric.closedBall (0 : H) 1 := by
    simpa only [sub_zero] using innerLimitingSubdiff_norm_sub_self_eq_closedBall (0 : H)
  rw [hsub_eq, TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _ (Metric.mem_closedBall_self zero_le_one), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : H) zero_lt_one] with y hy _; exact hy

private lemma convexOn_abs_snd_eucl2 :
    ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 2) ↦ |w 1|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
    _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma fst_eq_zero_of_mem_vectorSpan_abs_snd {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ vectorSpan ℝ {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0 ∧ |w 1| ≤ 1}) : v 0 = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 = 0 ∧ |w 1| ≤ 1}
  have hle : vectorSpan ℝ S ≤ LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩; change (a - b) 0 = 0; rw [PiLp.sub_apply, ha.1, hb.1, sub_self]
  exact hle hv

private lemma innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 = 0) :
    innerLimitingSubdiff (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((|w 1| : ℝ) : EReal)) z =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ |v 1| ≤ 1} := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ |w 1|
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hprox : IsProxRegularAt (fun w ↦ (f w : EReal)) z :=
    isProxRegularAt_of_convexOn_continuousAt convexOn_abs_snd_eucl2
      (continuous_abs.comp proj₁.continuous).continuousAt
  rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((|w 1| : ℝ) : EReal)) = fun w ↦ (f w : EReal)
    from rfl, hprox.innerLimitingSubdiff_eq_innerFrechetSubdiff]
  ext v; refine ⟨fun hv ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ?_⟩
  · rcases mem_innerFrechetSubdiff_iff_exists_pos.1 hv with ⟨_, _, hv⟩
    have hf_z : (f z : EReal).toReal = 0 := by simp [f, hz]
    let step (i : Fin 2) (r : ℝ) : EuclideanSpace ℝ (Fin 2) := z + r • EuclideanSpace.single i 1
    have hnorm_step : ∀ i r, ‖step i r - z‖ = |r| := fun i r ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
        Real.norm_eq_abs, abs_one, mul_one]
    have hinner_step : ∀ i r, ⟪v, step i r - z⟫_ℝ = r * v i := fun i r ↦ by
      fin_cases i <;>
        · rw [add_sub_cancel_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
          simp
    refine ⟨by_contra fun hv0 ↦ ?_, by_contra fun hv1 ↦ ?_⟩
    · obtain ⟨δ, hδ, h1⟩ := hv (|v 0| / 2) (by positivity)
      let s : ℝ := if 0 ≤ v 0 then δ / 2 else -(δ / 2)
      have hs_abs : |s| = δ / 2 := by dsimp only [s]; split_ifs <;> simp [abs_of_pos (half_pos hδ)]
      have hineq := h1 (step 0 s) (by rw [hnorm_step, hs_abs]; exact half_lt_self hδ)
      rw [hf_z, EReal.coe_le_coe_iff, hnorm_step, hs_abs, hinner_step,
        show f (step 0 s) = 0 by simp [f, step, hz]] at hineq
      have hsv0 : s * v 0 = (δ / 2) * |v 0| := by
        dsimp only [s]; split_ifs with hnn
        · rw [abs_of_nonneg hnn]
        · rw [abs_of_neg (lt_of_not_ge hnn)]; ring
      linarith [mul_pos (half_pos hδ) (abs_pos.2 hv0)]
    · push Not at hv1
      obtain ⟨δ, hδ, h1⟩ := hv ((|v 1| - 1) / 2) (by linarith)
      let s : ℝ := if 0 ≤ v 1 then δ / 2 else -(δ / 2)
      have hs_abs : |s| = δ / 2 := by dsimp only [s]; split_ifs <;> simp [abs_of_pos (half_pos hδ)]
      have hineq := h1 (step 1 s) (by rw [hnorm_step, hs_abs]; exact half_lt_self hδ)
      rw [hf_z, EReal.coe_le_coe_iff, hnorm_step, hs_abs, hinner_step,
        show f (step 1 s) = δ / 2 by simp [f, step, hz, hs_abs]] at hineq
      have hsv1 : s * v 1 = (δ / 2) * |v 1| := by
        dsimp only [s]; split_ifs with hnn
        · rw [abs_of_nonneg hnn]
        · rw [abs_of_neg (lt_of_not_ge hnn)]; ring
      linarith [mul_pos (half_pos hδ) (show 0 < |v 1| - 1 by linarith)]
  · refine mem_innerFrechetSubdiff_iff_exists_pos.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
    rw [EReal.coe_le_coe_iff, show (f z : EReal).toReal = 0 by simp [f, hz], zero_add]
    have hinner : ⟪v, y - z⟫_ℝ = v 1 * y 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hv0, hz, mul_comm]
    have hle1 : v 1 * y 1 ≤ |y 1| := (le_abs_self _).trans ((abs_mul _ _).le.trans
      ((mul_le_mul_of_nonneg_right hv1 (abs_nonneg _)).trans_eq (one_mul _)))
    change ⟪v, y - z⟫_ℝ - ε * ‖y - z‖ ≤ |y 1|; linarith [mul_nonneg hε.le (norm_nonneg (y - z))]

/-- Positive-dimension (`d = 1 < 2`) partial smoothness witness on `EuclideanSpace ℝ (Fin 2)`:
`w ↦ (|w 1| : EReal)` is partly smooth at `0` relative to `{w | w 1 = 0}`. -/
theorem isEmbeddedPartlySmoothAt_abs_snd_eucl2 :
    IsEmbeddedPartlySmoothAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((|w 1| : ℝ) : EReal))
      {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} 0 := by
  let H₂ := EuclideanSpace ℝ (Fin 2)
  let M : Set H₂ := {w : H₂ | w 1 = 0}; let S : Set H₂ := {v : H₂ | v 0 = 0 ∧ |v 1| ≤ 1}
  let proj₁ : H₂ →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hproj_surj : Surjective proj₁ := fun r ↦ ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ r), rfl⟩
  have hreg_val : TauCeti.IsRegularValue 𝓘(ℝ, H₂) 𝓘(ℝ) proj₁ (0 : ℝ) := by
    rw [TauCeti.isRegularValue_iff]; intro y _
    rw [TauCeti.isRegularPoint_iff, mfderiv_eq_fderiv, proj₁.fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (proj₁ y)).symm.surjective.comp
      (hproj_surj.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).surjective)
  have hM_pre : M = proj₁ ⁻¹' {(0 : ℝ)} := by ext w; rfl
  have hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H₂) 2 1 M := by
    rw [hM_pre]
    convert Manifold.isEmbeddedSubmanifold_preimage_regularValue (I := 𝓘(ℝ, H₂)) (J := 𝓘(ℝ))
      (r := 2) (by norm_num) proj₁.contDiff.contMDiff BoundarylessManifold.isInteriorPoint
      hreg_val (by simp [H₂]) using 2; simp [H₂]
  have htan : (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H₂) M 0).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : H₂)).toLinearMap =
      LinearMap.ker proj₁.toLinearMap := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : H₂)
    let e₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (proj₁ 0)
    rw [hM_pre, Manifold.submanifoldTangentSubspace_preimage_regularValue (r := 2) (by norm_num)
      proj₁.contDiff.contMDiff BoundarylessManifold.isInteriorPoint hreg_val
      (by simp [proj₁] : (0 : H₂) ∈ proj₁ ⁻¹' {(0 : ℝ)}), mfderiv_eq_fderiv, proj₁.fderiv]
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ e₀.symm.injective (hu.trans (map_zero _).symm),
      fun hv ↦ ⟨e.symm v, ?_, e.apply_symm_apply v⟩⟩
    change e₀.symm (proj₁ (e (e.symm v))) = 0; rw [e.apply_symm_apply, hv]; exact map_zero _
  have hS_closed : IsClosed S :=
    (isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const)
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.univ, isOpen_univ, mem_univ 0, 1, by simpa only [inter_univ] using hM_sub,
      fun _ ↦ 0, contDiffOn_const, fun z ⟨hzM, _⟩ ↦ ?_⟩
    have hz1 : z 1 = 0 := hzM; simp [hz1]
  · refine eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun z hzM ↦ ?_)
    have hprox : IsProxRegularAt (fun w : H₂ ↦ ((|w 1| : ℝ) : EReal)) z :=
      isProxRegularAt_of_convexOn_continuousAt convexOn_abs_snd_eucl2
        (continuous_abs.comp proj₁.continuous).continuousAt
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_,
      hprox.innerLimitingSubdiff_eq_innerFrechetSubdiff⟩
    rw [innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero hzM]; exact ⟨0, by simp⟩
  · rw [innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero (by simp), htan]
    ext v; rw [direction_affineSpan, Submodule.mem_orthogonal]
    refine ⟨fun hv u hu ↦ ?_, fun hv ↦ ?_⟩
    · have hv0 : v 0 = 0 := fst_eq_zero_of_mem_vectorSpan_abs_snd hv
      have hu1 : u 1 = 0 := LinearMap.mem_ker.1 hu
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hu1, hv0]
    · have hv0 : v 0 = 0 := by
        have h := hv (EuclideanSpace.single 0 1)
          (by change (EuclideanSpace.single 0 (1 : ℝ)) 1 = 0; simp)
        simpa [PiLp.inner_apply, Fin.sum_univ_two] using h
      have he1_S : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S := ⟨by simp, by simp⟩
      have h0_S : (0 : H₂) ∈ S := ⟨by simp, by simp⟩
      have he1_span : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ vectorSpan ℝ S := by
        simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ he1_S h0_S
      rw [show v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
        ext i; fin_cases i <;> simp [hv0]]
      exact Submodule.smul_mem _ _ he1_span
  · intro V _ hne
    rw [innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero (by simp)] at hne
    exact eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun ζ hζM ↦
      by rwa [innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero hζM])
  · exact (Dynamics.isOuterSemicontinuousWithinAt_const hS_closed M 0).congr
      (fun z hzM ↦ (innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero hzM).symm)
      (innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero (by simp)).symm

/-- For `w ↦ (|w 1| : EReal)` on `EuclideanSpace ℝ (Fin 2)`, `0` belongs to `intrinsicInterior ℝ`
of the limiting subdifferential at `0`. -/
theorem zero_mem_intrinsicInterior_innerLimitingSubdiff_abs_snd_eucl2 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ
      (innerLimitingSubdiff (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((|w 1| : ℝ) : EReal)) 0) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 = 0 ∧ |v 1| ≤ 1}
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := ⟨by simp, by simp⟩
  rw [innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero (by simp),
    TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ S h0S, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with y hy
    hy_aff
  have hy_vec : y ∈ vectorSpan ℝ S := by
    simpa only [vsub_eq_sub, sub_zero] using
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hy_aff (subset_affineSpan ℝ S h0S)
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  exact ⟨fst_eq_zero_of_mem_vectorSpan_abs_snd hy_vec,
    (Real.norm_eq_abs (y 1)).symm.trans_le ((PiLp.norm_apply_le y 1).trans hy)⟩

/-- The ambient topological `interior` of `innerLimitingSubdiff (fun w ↦ (|w 1| : EReal)) 0` in
`EuclideanSpace ℝ (Fin 2)` is empty, contrasting with `intrinsicInterior ℝ`. -/
theorem interior_innerLimitingSubdiff_abs_snd_eucl2_eq_empty :
    interior (innerLimitingSubdiff
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((|w 1| : ℝ) : EReal)) 0) = ∅ := by
  rw [innerLimitingSubdiff_abs_snd_eucl2_of_snd_eq_zero (by simp), eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
  let w : EuclideanSpace ℝ (Fin 2) := v + (r / 2) • EuclideanSpace.single 0 1
  have hw_ball : w ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show w - v = (r / 2) • EuclideanSpace.single 0 1 from
      add_sub_cancel_left _ _, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
      EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
    exact half_lt_self hr
  have hv0 : v 0 = 0 := (hball (Metric.mem_ball_self hr)).1
  have hw0 : w 0 = 0 := (hball hw_ball).1
  simp [w, hv0] at hw0; linarith

/-- **Sharpness of relative-interior nondegeneracy.** For `f(t) = (|t| : EReal)` on `ℝ` relative
to `{0}` at `0`, all structural hypotheses hold and `1 ∈ innerLimitingSubdiff f 0` lies outside
`intrinsicInterior ℝ (innerLimitingSubdiff f 0)`, while `x n = 1 / (n + 1) → 0` with
`1 ∈ innerLimitingSubdiff f (x n)` never enters `{0}`. -/
theorem not_eventually_mem_singleton_zero_abs_boundary_subgradient :
    let f : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
    let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    IsProxRegularAt f 0 ∧ IsSubdiffContinuousAt f 0 ∧
      IsEmbeddedPartlySmoothAt f ({0} : Set ℝ) 0 ∧
      (1 : ℝ) ∈ innerLimitingSubdiff f 0 ∧
      (1 : ℝ) ∉ intrinsicInterior ℝ (innerLimitingSubdiff f 0) ∧
      (∀ n : ℕ, (1 : ℝ) ∈ innerLimitingSubdiff f (x n)) ∧ Tendsto x atTop (𝓝 0) ∧
      ¬ (∀ᶠ n in atTop, x n ∈ ({0} : Set ℝ)) := by
  dsimp only
  let f : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal); let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hf_norm : f = fun t : ℝ ↦ (‖t‖ : EReal) := funext fun t ↦ by simp [f, Real.norm_eq_abs]
  have hsub0 : innerLimitingSubdiff f 0 = Metric.closedBall (0 : ℝ) 1 := by
    rw [hf_norm]
    simpa only [sub_zero] using innerLimitingSubdiff_norm_sub_self_eq_closedBall (0 : ℝ)
  refine ⟨isProxRegularAt_abs_zero, isSubdiffContinuousAt_coe_of_continuousAt
      continuous_abs.continuousAt, hf_norm ▸ isEmbeddedPartlySmoothAt_norm_zero ℝ,
    by rw [hsub0, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; norm_num, ?_, ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · intro hri; rw [hsub0] at hri
    have hdir : (1 : ℝ) ∈ (affineSpan ℝ (Metric.closedBall (0 : ℝ) 1)).direction := by
      rw [direction_affineSpan]
      simpa only [vsub_eq_sub, sub_zero] using
        vsub_mem_vectorSpan ℝ (by simp : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1)
          (Metric.mem_closedBall_self zero_le_one)
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.1
      (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hri hdir)
    have hbad : (1 : ℝ) + (δ / 2) • (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := hmem (by
      rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, smul_eq_mul, mul_one,
      abs_of_pos (by linarith)] at hbad; linarith
  · intro n; have hxn_pos : 0 < x n := by dsimp [x]; positivity
    refine innerFrechetSubdiff_subset_innerLimitingSubdiff f (x n)
      (mem_innerFrechetSubdiff_iff_exists_pos.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
        fun ε hε ↦ ⟨x n / 2, half_pos hxn_pos, fun y hy ↦ ?_⟩⟩)
    rw [Real.norm_eq_abs] at hy; have hy_pos : 0 < y := by linarith [(abs_lt.1 hy).1]
    rw [EReal.coe_le_coe_iff]
    simp only [f, EReal.toReal_coe, abs_of_pos hxn_pos, abs_of_pos hy_pos,
      RCLike.inner_apply, conj_trivial, mul_one]
    linarith [mul_nonneg hε.le (norm_nonneg (y - x n))]
  · intro hev; obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    linarith [mem_singleton_iff.1 (hN N le_rfl), show 0 < x N by dsimp [x]; positivity]

end Witnesses

end VariationalAnalysis
