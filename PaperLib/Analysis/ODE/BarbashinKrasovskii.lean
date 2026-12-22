/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.TangentCone.Seq

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Barbashin–Krasovskii Global Asymptotic Stability and Orthant Positive Invariance

Direct Lyapunov stability, Barbashin–Krasovskii global asymptotic stability on proper real normed
spaces, and the Bouligand–Nagumo boundary characterization of nonnegative-orthant positive
invariance for locally Lipschitz autonomous ordinary differential equations $\dot{x} = f(x)$.

## Main declarations

* **Radially unbounded sublevel compactness**:
  `ODE.tendsto_norm_cobounded_of_tendsto_atTop`, `ODE.isCompact_sublevel_of_cobounded`,
  `ODE.isCompact_sublevel_of_tendsto_atTop`.
* **Direct Lyapunov stability and global forward existence**:
  `ODE.isLyapunovStable_of_lyapunov`, `ODE.isLyapunovStable_of_global_lyapunov_hasFDerivAt`,
  `ODE.existsUnique_globalForwardODESol_of_lyapunov`.
* **Barbashin–Krasovskii global asymptotic stability**:
  `ODE.tendsto_of_barbashinKrasovskii`, `ODE.isGloballyAsymptoticallyStableIn_univ_of_lyapunov`,
  `ODE.isGloballyAsymptoticallyStableIn_univ_of_contDiff_lyapunov`.
* **Nonnegative orthant tangent cone and positive invariance**:
  `ODE.mem_tangentConeAt_nonnegOrthant_iff`,
  `ODE.isPositivelyInvariant_nonnegOrthant_implies_inward`,
  `ODE.localForwardInvariance_nonnegOrthant_iff`,
  `ODE.isPositivelyInvariant_nonnegOrthant_iff_of_exists_global`.
* **Non-vacuity and sharpness witnesses**:
  `ODE.planarCubicDamping`, `ODE.planarCubicDamping_def`, `ODE.planarCubicDamping_apply_zero`,
  `ODE.planarCubicDamping_apply_one`, `ODE.planarCubicDamping_zero`,
  `ODE.isGloballyAsymptoticallyStable_planarCubicDamping`,
  `ODE.not_isCompact_sublevel_neg_id`, `ODE.isLyapunovStable_and_not_gas_zero`,
  `ODE.not_isPositivelyInvariant_nonnegOrthant_constantDrift`.

## References

* Manh Tuan Hoang, *Nonstandard finite difference methods preserving general quadratic Lyapunov
  functions*, arXiv:2312.01471 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ## 1. Compactness of Radially Unbounded Sublevel Sets -/

section SublevelCompact

/-- Divergence $V(x) \to +\infty$ along `Bornology.cobounded E` implies norm-coercivity
$\|V(x)\| \to +\infty$ along `Bornology.cobounded E`. -/
theorem tendsto_norm_cobounded_of_tendsto_atTop {E : Type*} [SeminormedAddCommGroup E]
    {V : E → ℝ} (hrad : Tendsto V (cobounded E) atTop) :
    Tendsto (fun x ↦ ‖V x‖) (cobounded E) atTop := by
  simpa only [Real.norm_eq_abs, Function.comp_def] using tendsto_abs_atTop_atTop.comp hrad

/-- Every sublevel set $\{x \in E \mid V(x) \le c\}$ of a continuous, lower-bounded, radially
unbounded function $V : E \to \mathbb{R}$ on a proper seminormed group is compact. -/
theorem isCompact_sublevel_of_cobounded {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} (hV : Continuous V) (hbdd_below : ∃ b : ℝ, ∀ x, b ≤ V x)
    (hrad : Tendsto (fun x ↦ ‖V x‖) (cobounded E) atTop) (c : ℝ) :
    IsCompact {x : E | V x ≤ c} := by
  obtain ⟨b, hb⟩ := hbdd_below
  let M : ℝ := max |b| |c|
  have hcompl : {x : E | M < ‖V x‖} ∈ cobounded E := hrad (Ioi_mem_atTop M)
  have hbdd_M : IsBounded {x : E | ‖V x‖ ≤ M} := by
    have heq : ({x : E | M < ‖V x‖})ᶜ = {x : E | ‖V x‖ ≤ M} := by ext x; simp
    rw [← heq, isBounded_compl_iff]
    exact isCobounded_def.mpr hcompl
  have hsub : {x : E | V x ≤ c} ⊆ {x : E | ‖V x‖ ≤ M} := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_le]
    have hbx : b ≤ V x := hb x
    have hcx : V x ≤ c := hx
    exact ⟨by linarith [neg_le_abs b, le_max_left |b| |c|],
      by linarith [le_abs_self c, le_max_right |b| |c|]⟩
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_le hV continuous_const)
    (hbdd_M.subset hsub)

/-- Every sublevel set $\{x \in E \mid V(x) \le c\}$ of a continuous function
$V : E \to \mathbb{R}$ satisfying $V(x) \to +\infty$ along `Bornology.cobounded E` on a proper
seminormed group is compact. -/
theorem isCompact_sublevel_of_tendsto_atTop {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {V : E → ℝ} (hV : Continuous V) (hrad : Tendsto V (cobounded E) atTop)
    (c : ℝ) : IsCompact {x : E | V x ≤ c} := by
  have hcompl : {x : E | c < V x} ∈ cobounded E := hrad (Ioi_mem_atTop c)
  have hbdd : IsBounded {x : E | V x ≤ c} := by
    have heq : ({x : E | c < V x})ᶜ = {x : E | V x ≤ c} := by ext x; simp
    rw [← heq, isBounded_compl_iff]
    exact isCobounded_def.mpr hcompl
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_le hV continuous_const) hbdd

end SublevelCompact

/-! ## 2. Direct Lyapunov Stability and Global Forward Existence -/

section DirectLyapunov

/-- **Lyapunov direct stability theorem**: if `x₀` is an equilibrium of `f` on a proper real
normed space `E`, `V : E → ℝ` is continuous and positive definite at `x₀` (`V x₀ = 0` and
`0 < V x` for `x ≠ x₀`), and `V` does not increase along local forward ODE solutions of
$\dot{x} = f(x)$, then `x₀` is Lyapunov stable. -/
theorem isLyapunovStable_of_lyapunov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} {x₀ : E} {V : E → ℝ}
    (hf0 : f x₀ = 0) (hV : Continuous V) (hV0 : V x₀ = 0) (hVpos : ∀ x ≠ x₀, 0 < V x)
    (hdec : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f univ (x 0) T x →
      ∀ t ∈ Icc 0 T, V (x t) ≤ V (x 0)) :
    IsLyapunovStable f x₀ := by
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, fun T _ x _ _ t _ ↦ ?_⟩
    have heq : x t = x₀ := Subsingleton.elim _ _
    simpa [heq] using hε
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hne : (sphere x₀ ε).Nonempty := by
      refine ⟨x₀ + (ε / ‖v‖) • v, ?_⟩
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hε (norm_pos_iff.mpr hv)), div_mul_cancel₀ _ hv_norm]
    obtain ⟨y, hy_mem, hy_min⟩ := (isCompact_sphere x₀ ε).exists_isMinOn hne hV.continuousOn
    have hy_ne : y ≠ x₀ := by
      intro heq
      rw [mem_sphere_iff_norm, heq, sub_self, norm_zero] at hy_mem
      linarith
    have hm_pos : 0 < V y := hVpos y hy_ne
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hV.continuousAt (V y) hm_pos
    refine ⟨min δ₀ ε, lt_min hδ₀ hε, fun T hT x hx hx0 t ht ↦ ?_⟩
    by_contra hnot
    have hge : ε ≤ ‖x t - x₀‖ := not_lt.mp hnot
    have hg_cont : ContinuousOn (fun s ↦ ‖x s - x₀‖) (Icc 0 t) :=
      ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
    have hmem_iv : ε ∈ Icc ‖x 0 - x₀‖ ‖x t - x₀‖ :=
      ⟨(hx0.trans_le (min_le_right δ₀ ε)).le, hge⟩
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht.1 hg_cont hmem_iv
    have hs_sph : x s ∈ sphere x₀ ε := by rwa [mem_sphere_iff_norm]
    have hmin_le : V y ≤ V (x s) := hy_min hs_sph
    have hVx0_lt : V (x 0) < V y := by
      have hd : dist (x 0) x₀ < δ₀ := by
        simpa [dist_eq_norm] using hx0.trans_le (min_le_left δ₀ ε)
      have hbd := hball hd
      rw [hV0, Real.dist_eq, sub_zero] at hbd
      exact (abs_lt.mp hbd).2
    have hdec_s : V (x s) ≤ V (x 0) := hdec T hT x hx s ⟨hs.1, hs.2.trans ht.2⟩
    linarith

/-- **Lyapunov direct stability theorem (Fréchet-differentiable form)**: if `x₀` is an equilibrium
of `f` on a proper real normed space `E` and `V : E → ℝ` is positive definite at `x₀` with
Fréchet derivative `V'` satisfying `V' y (f y) ≤ 0` everywhere, then `x₀` is Lyapunov stable. -/
theorem isLyapunovStable_of_global_lyapunov_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hf0 : f x₀ = 0) (hV' : ∀ y, HasFDerivAt V (V' y) y)
    (hV0 : V x₀ = 0) (hVpos : ∀ y ≠ x₀, 0 < V y) (hdiss : ∀ y, V' y (f y) ≤ 0) :
    IsLyapunovStable f x₀ := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV' y).continuousAt
  refine isLyapunovStable_of_lyapunov hf0 hV_cont hV0 hVpos fun T _ x hx t ht ↦ ?_
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
    (V' := fun s ↦ V' (x s) (f (x s))) (lam := 0)
    (hV_cont.comp_continuousOn hx.continuousOn)
    (fun s hs ↦ (hV' (x s)).comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs))
    (fun s _ ↦ by simpa using hdiss (x s)) ht
  simpa only [Function.comp_apply, zero_mul, neg_zero, Real.exp_zero, mul_one] using hle

/-- **Global forward existence and uniqueness via radially unbounded Lyapunov functions**: if `f`
is locally Lipschitz on a proper real normed space `E` and `V : E → ℝ` is differentiable with
`V z → +∞` along `Bornology.cobounded E` and `V' y (f y) ≤ 0` everywhere, then every initial state
`x₀ : E` admits a unique global forward ODE solution on `[0, ∞)` satisfying `V (x t) ≤ V x₀`. -/
theorem existsUnique_globalForwardODESol_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hf : LocallyLipschitzOn univ f) (hV' : ∀ y, HasFDerivAt V (V' y) y)
    (hrad : Tendsto V (cobounded E) atTop) (hdiss : ∀ y, V' y (f y) ≤ 0) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x ∧ (∀ t ∈ Ici 0, V (x t) ≤ V x₀) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol f univ x₀ y → EqOn y x (Ici 0) := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV' y).continuousAt
  obtain ⟨x, hx, -, hVle, -⟩ := exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    (v := f) (Ω := univ) (K := {z : E | V z ≤ V x₀}) isOpen_univ hf
    (isCompact_sublevel_of_tendsto_atTop hV_cont hrad (V x₀)) (subset_univ _) (mem_univ x₀)
    (fun _ hz ↦ hz.2) (fun z _ ↦ hV' z) (fun z _ ↦ hdiss z)
  exact ⟨x, hx, hVle, fun y hy ↦ eqOn_Ici_of_locallyLipschitzOn hf hy hx⟩

end DirectLyapunov

/-! ## 3. Barbashin–Krasovskii Global Asymptotic Stability -/

section BarbashinKrasovskii

/-- **Barbashin–Krasovskii global attractivity theorem**: on a proper real normed space `E`, if `f`
is continuous with `f x₀ = 0`, `V` is `C¹` with derivative `V'`, positive definite at `x₀`,
norm-coercive along `Bornology.cobounded E`, and strictly dissipative (`V' y (f y) < 0` for
`y ≠ x₀`), then every global forward ODE solution converges to `x₀` as `t → +∞`. -/
theorem tendsto_of_barbashinKrasovskii {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {x₀ : E} {x : ℝ → E}
    (hf : Continuous f) (hf0 : f x₀ = 0) (hV' : ∀ y, HasFDerivAt V (V' y) y)
    (hV'_cont : Continuous V') (hV0 : V x₀ = 0) (hVpos : ∀ y ≠ x₀, 0 < V y)
    (hrad : Tendsto (fun y ↦ ‖V y‖) (cobounded E) atTop)
    (hdiss : ∀ y ≠ x₀, V' y (f y) < 0) (hx : IsGlobalForwardODESol f univ (x 0) x) :
    Tendsto x atTop (𝓝 x₀) := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV' y).continuousAt
  have hV_nonneg : ∀ y : E, 0 ≤ V y := fun y ↦ by
    by_cases hy : y = x₀
    · rw [hy, hV0]
    · exact (hVpos y hy).le
  let y : ℝ → E := fun t ↦ x (t + 1)
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (f (y t)) t := fun t ht ↦ by
    have hd := hx.hasDerivAt (show 0 < t + 1 by linarith)
    simpa only [Function.comp_def, y, one_smul] using
      hd.scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  let W : E → ℝ := fun z ↦ -(V' z (f z))
  have hW_cont : Continuous W := (hV'_cont.clm_apply hf).neg
  have hW_zero : W x₀ = 0 := by dsimp [W]; rw [hf0, map_zero, neg_zero]
  have hW_nonneg : ∀ z : E, 0 ≤ W z := fun z ↦ by
    by_cases hz : z = x₀
    · rw [hz, hW_zero]
    · exact neg_nonneg.mpr (hdiss z hz).le
  have hW_eq_zero : ∀ z : E, W z = 0 → z = x₀ := fun z hz ↦ by
    by_contra hne
    linarith [hdiss z hne, show -(V' z (f z)) = 0 from hz]
  have hK : IsCompact {z : E | V z ≤ V (y 0)} :=
    isCompact_sublevel_of_cobounded hV_cont ⟨0, hV_nonneg⟩ hrad (V (y 0))
  have hy_lim : Tendsto y atTop (𝓝 x₀) :=
    tendsto_of_lasalle hf hy_deriv hV_cont hK hW_cont hW_nonneg
      (vd := fun t ↦ V' (y t) (f (y t)))
      (fun t ht ↦ (hV' (y t)).comp_hasDerivWithinAt t (hy_deriv t ht).hasDerivWithinAt)
      (fun _ _ ↦ by dsimp [W]; rw [neg_neg])
      (fun z _ hz_in t ht ↦ hW_eq_zero (z t) (hz_in t ht).2)
  have hsub_top : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  exact (hy_lim.comp hsub_top).congr fun t ↦ by dsimp [y]; ring_nf

/-- **Barbashin–Krasovskii global asymptotic stability theorem**: under the hypotheses of
`ODE.tendsto_of_barbashinKrasovskii`, the equilibrium `x₀` is globally asymptotically stable in
`Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {x₀ : E}
    (hf : Continuous f) (hf0 : f x₀ = 0) (hV' : ∀ y, HasFDerivAt V (V' y) y)
    (hV'_cont : Continuous V') (hV0 : V x₀ = 0) (hVpos : ∀ y ≠ x₀, 0 < V y)
    (hrad : Tendsto (fun y ↦ ‖V y‖) (cobounded E) atTop)
    (hdiss : ∀ y ≠ x₀, V' y (f y) < 0) :
    IsGloballyAsymptoticallyStableIn f univ x₀ := by
  refine ⟨mem_univ x₀, ?_, fun x hx _ ↦
    tendsto_of_barbashinKrasovskii hf hf0 hV' hV'_cont hV0 hVpos hrad hdiss hx⟩
  refine isLyapunovStable_of_global_lyapunov_hasFDerivAt hf0 hV' hV0 hVpos fun y ↦ ?_
  by_cases hy : y = x₀
  · rw [hy, hf0, map_zero]
  · exact (hdiss y hy).le

/-- **Barbashin–Krasovskii global asymptotic stability theorem (`C¹` form)**: for a `C¹`
positive-definite Lyapunov function `V : E → ℝ` diverging to `+∞` along `Bornology.cobounded E`
with `fderiv ℝ V y (f y) < 0` for all `y ≠ x₀`, `x₀` is globally asymptotically stable in
`Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_contDiff_lyapunov {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {V : E → ℝ} {x₀ : E}
    (hf : Continuous f) (hf0 : f x₀ = 0) (hV_c1 : ContDiff ℝ 1 V) (hV0 : V x₀ = 0)
    (hVpos : ∀ y ≠ x₀, 0 < V y) (hrad : Tendsto V (cobounded E) atTop)
    (hdiss : ∀ y ≠ x₀, fderiv ℝ V y (f y) < 0) :
    IsGloballyAsymptoticallyStableIn f univ x₀ :=
  isGloballyAsymptoticallyStableIn_univ_of_lyapunov hf hf0
    (fun _ ↦ (hV_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    (hV_c1.continuous_fderiv one_ne_zero) hV0 hVpos
    (tendsto_norm_cobounded_of_tendsto_atTop hrad) hdiss

end BarbashinKrasovskii

/-! ## 4. Nonnegative Orthant Tangent Cone and Positive Invariance -/

section OrthantInvariance

/-- **Bouligand tangent cone of the nonnegative orthant**: for a finite index type `ι` and
`x ∈ ODE.nonnegOrthant ι`, `v ∈ tangentConeAt ℝ≥0 (ODE.nonnegOrthant ι) x` if and only if
`x i = 0 → 0 ≤ v i` for all `i : ι`. -/
theorem mem_tangentConeAt_nonnegOrthant_iff {ι : Type*} [Finite ι]
    {x : EuclideanSpace ℝ ι} (hx : x ∈ nonnegOrthant ι) (v : EuclideanSpace ℝ ι) :
    v ∈ tangentConeAt ℝ≥0 (nonnegOrthant ι) x ↔ ∀ i, x i = 0 → 0 ≤ v i := by
  have := Fintype.ofFinite ι
  rw [mem_tangentConeAt_nnreal_iff_seq]
  constructor
  · rintro ⟨h, y, hh_pos, _, hy, hlim⟩ i hxi
    have hcoord : Tendsto (fun k ↦ ((h k)⁻¹ • (y k - x)) i) atTop (𝓝 (v i)) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.tendsto.comp hlim
    refine ge_of_tendsto hcoord (Eventually.of_forall fun k ↦ ?_)
    change 0 ≤ (h k)⁻¹ * (y k i - x i)
    rw [hxi, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (hh_pos k).le) (hy k i)
  · intro hv
    let h : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let y : ℕ → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (fun i ↦ max (x i + h k * v i) 0)
    have hh_pos : ∀ k, 0 < h k := fun _ ↦ by positivity
    have hh0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨h, y, hh_pos, hh0, fun k i ↦ le_max_right _ _, ?_⟩
    have hev : ∀ i : ι, ∀ᶠ k in atTop, ((h k)⁻¹ • (y k - x)) i = v i := fun i ↦ by
      rcases (hx i).eq_or_lt with hxi0 | hxi_pos
      · refine Eventually.of_forall fun k ↦ ?_
        have hnn : 0 ≤ x i + h k * v i := by
          rw [← hxi0, zero_add]
          exact mul_nonneg (hh_pos k).le (hv i hxi0.symm)
        change (h k)⁻¹ * (max (x i + h k * v i) 0 - x i) = v i
        rw [max_eq_left hnn, add_sub_cancel_left, inv_mul_cancel_left₀ (hh_pos k).ne']
      · have hlim_coord : Tendsto (fun k ↦ x i + h k * v i) atTop (𝓝 (x i)) := by
          simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hh0.mul_const (v i))
        filter_upwards [hlim_coord.eventually (Ioi_mem_nhds hxi_pos)] with k hk
        change (h k)⁻¹ * (max (x i + h k * v i) 0 - x i) = v i
        rw [max_eq_left (by linarith : 0 ≤ x i + h k * v i), add_sub_cancel_left,
          inv_mul_cancel_left₀ (hh_pos k).ne']
    have hev_vec : ∀ᶠ k in atTop, (h k)⁻¹ • (y k - x) = v := by
      filter_upwards [eventually_all.mpr hev] with k hk
      ext i; exact hk i
    exact tendsto_const_nhds.congr' (hev_vec.mono fun _ hk ↦ hk.symm)

/-- **Orthant invariance necessity without Lipschitz regularity**: if every initial state
`x₀ ∈ ODE.nonnegOrthant ι` admits a global forward ODE solution of `f` and `ODE.nonnegOrthant ι`
is positively invariant under `f`, then `f` points inward on the boundary faces
(`y ∈ nonnegOrthant ι → y i = 0 → 0 ≤ f y i`). -/
theorem isPositivelyInvariant_nonnegOrthant_implies_inward {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hex : ∀ x₀ ∈ nonnegOrthant ι, ∃ x : ℝ → EuclideanSpace ℝ ι, IsGlobalForwardODESol f univ x₀ x)
    (hinv : IsPositivelyInvariant f (nonnegOrthant ι)) :
    ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i := fun y hy ↦ by
  obtain ⟨x, hx⟩ := hex y hy
  have hderiv : HasDerivWithinAt x (f y) (Ici 0) 0 := by
    simpa only [hx.apply_zero] using hx.hasDerivWithinAt le_rfl
  have hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), x t ∈ nonnegOrthant ι := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hinv x (hx.apply_zero ▸ hx) (hx.apply_zero ▸ hy) t ht
  exact (mem_tangentConeAt_nonnegOrthant_iff hy (f y)).mp
    (hasDerivWithinAt_mem_tangentConeAt hx.apply_zero hderiv hmem)

private lemma isCompact_boxCube {ι : Type*} [Finite ι] (l u : ℝ) :
    IsCompact (boxCube ι l u) := by
  have := Fintype.ofFinite ι
  let M : ℝ := Real.sqrt ((Fintype.card ι : ℝ) * (max |l| |u|) ^ 2)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_boxCube ι l u) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, fun x hx ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : ι, x i ^ 2 ≤ (max |l| |u|) ^ 2 := fun i ↦ by
    have habs : |x i| ≤ max |l| |u| := abs_le.mpr
      ⟨by linarith [(hx i).1, neg_le_abs l, le_max_left |l| |u|],
       by linarith [(hx i).2, le_abs_self u, le_max_right |l| |u|]⟩
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i)]) habs
  calc ∑ i : ι, x i ^ 2 ≤ ∑ _ : ι, (max |l| |u|) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (Fintype.card ι : ℝ) * (max |l| |u|) ^ 2 := by simp

/-- **Bouligand–Nagumo local forward invariance characterization for the nonnegative orthant**:
for a finite index type `ι` and a locally Lipschitz field `f` on `EuclideanSpace ℝ ι`, every local
forward ODE solution starting in `ODE.nonnegOrthant ι` stays in `ODE.nonnegOrthant ι` if and
only if `f` satisfies the inward boundary condition `y ∈ nonnegOrthant ι → y i = 0 → 0 ≤ f y i`. -/
theorem localForwardInvariance_nonnegOrthant_iff {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : LocallyLipschitzOn univ f) :
    (∀ T ≥ 0, ∀ x₀ ∈ nonnegOrthant ι, ∀ x : ℝ → EuclideanSpace ℝ ι,
      IsLocalForwardODESol f univ x₀ T x → ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant ι) ↔
      ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i := by
  constructor
  · intro hinv y hy
    obtain ⟨δ, hδ, x, hx⟩ := exists_localForwardODESol isOpen_univ hf (mem_univ y)
    have hderiv : HasDerivWithinAt x (f y) (Ici 0) 0 := by
      simpa only [hx.apply_zero] using hx.hasDerivWithinAt_Ici ⟨le_rfl, hδ⟩
    have hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), x t ∈ nonnegOrthant ι := by
      filter_upwards [Icc_mem_nhdsGE hδ] with t ht
      exact hinv δ hδ.le y hy x hx t ht
    exact (mem_tangentConeAt_nonnegOrthant_iff hy (f y)).mp
      (hasDerivWithinAt_mem_tangentConeAt hx.apply_zero hderiv hmem)
  · intro hinward T hT x₀ hx₀ x hx t ht
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx.continuousOn).isBounded.exists_norm_le
    let N : ℝ := max R 0
    have hN0 : 0 ≤ N := le_max_right R 0
    have hN_le : -N ≤ N := by linarith
    have hx_box : ∀ s ∈ Icc 0 T, x s ∈ boxCube ι (-N) N := fun s hs i ↦ by
      have hns : ‖x s‖ ≤ N := (hR (x s) ⟨s, hs, rfl⟩).trans (le_max_left R 0)
      have habs : |x s i| ≤ N := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (x s) i).trans hns
      exact abs_le.mp habs
    obtain ⟨L, hL⟩ := (hf.mono (subset_univ (boxCube ι (-N) N))).exists_lipschitzOnWith_of_compact
      (isCompact_boxCube (-N) N)
    let fClamp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ f (clampCube hN_le y)
    have hfClamp_lip : LipschitzWith L fClamp := fun y z ↦
      (hL (clampCube_mem_boxCube hN_le y) (clampCube_mem_boxCube hN_le z)).trans <| by
        gcongr
        simpa only [ENNReal.coe_one, one_mul] using lipschitzWith_one_clampCube hN_le y z
    have htan : ∀ y ∈ nonnegOrthant ι, fClamp y ∈ tangentConeAt ℝ≥0 (nonnegOrthant ι) y := by
      intro y hy
      rw [mem_tangentConeAt_nonnegOrthant_iff hy]
      intro i hyi
      have hclamp_mem : clampCube hN_le y ∈ nonnegOrthant ι := fun j ↦ by
        rcases le_total (y j) N with hj | hj
        · have hj_box : y j ∈ Icc (-N) N := ⟨by linarith [hy j], hj⟩
          rw [clampCube_apply, Set.projIcc_of_mem hN_le hj_box]
          exact hy j
        · rw [clampCube_apply, Set.projIcc_of_right_le hN_le hj]
          exact hN0
      have hclamp_i : clampCube hN_le y i = 0 := by
        rw [clampCube_apply, hyi, Set.projIcc_of_mem hN_le ⟨by linarith, hN0⟩]
      exact hinward (clampCube hN_le y) hclamp_mem i hclamp_i
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ TauCeti.flowOfLipschitz fClamp hfClamp_lip s x₀
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ_deriv : ∀ s, HasDerivAt γ (fClamp (γ s)) s :=
      TauCeti.hasDerivAt_flowOfLipschitz hfClamp_lip x₀
    have hγ_orth : ∀ s ∈ Icc 0 T, γ s ∈ nonnegOrthant ι :=
      nagumo_viability (isClosed_nonnegOrthant ι) hfClamp_lip htan (hγ0 ▸ hx₀)
        (fun s _ ↦ hγ_deriv s)
    have hx_sol_clamp : IsLocalForwardODESol fClamp univ x₀ T x := by
      refine ⟨hT, hx.apply_zero, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      dsimp only [fClamp]
      rw [clampCube_eq_self hN_le (hx_box s hs)]
      exact hx.hasDerivWithinAt hs
    have hγ_sol_clamp : IsLocalForwardODESol fClamp univ x₀ T γ :=
      ⟨hT, hγ0, fun _ _ ↦ mem_univ _, fun s _ ↦ (hγ_deriv s).hasDerivWithinAt⟩
    have heq : EqOn x γ (Icc 0 T) :=
      eqOn_Icc_of_locallyLipschitzOn hfClamp_lip.locallyLipschitz.locallyLipschitzOn
        hx_sol_clamp hγ_sol_clamp
    rw [heq ht]
    exact hγ_orth t ht

/-- **Global orthant positive invariance characterization**: if `f` is locally Lipschitz on
`EuclideanSpace ℝ ι` and every initial state in `ODE.nonnegOrthant ι` admits a global forward ODE
solution, then `ODE.nonnegOrthant ι` is positively invariant under `f` if and only if
`f` satisfies the inward boundary condition `y ∈ nonnegOrthant ι → y i = 0 → 0 ≤ f y i`. -/
theorem isPositivelyInvariant_nonnegOrthant_iff_of_exists_global {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : LocallyLipschitzOn univ f)
    (hex : ∀ x₀ ∈ nonnegOrthant ι,
      ∃ x : ℝ → EuclideanSpace ℝ ι, IsGlobalForwardODESol f univ x₀ x) :
    IsPositivelyInvariant f (nonnegOrthant ι) ↔
      ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i :=
  ⟨isPositivelyInvariant_nonnegOrthant_implies_inward hex,
   fun hinward x hx hx0 t ht ↦
    (localForwardInvariance_nonnegOrthant_iff hf).mpr hinward t ht (x 0) hx0 x
      (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩⟩

end OrthantInvariance

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Planar nonlinear vector field $f(y_0, y_1) = (-y_0^3 + y_1, -y_0 - y_1^3)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarCubicDamping (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(y 0 ^ 3) + y 1, -(y 0) - y 1 ^ 3]

/-- Defining equality for `ODE.planarCubicDamping`. -/
theorem planarCubicDamping_def (y : EuclideanSpace ℝ (Fin 2)) :
    planarCubicDamping y = WithLp.toLp 2 ![-(y 0 ^ 3) + y 1, -(y 0) - y 1 ^ 3] := by
  unfold planarCubicDamping; rfl

/-- Zeroth coordinate of `ODE.planarCubicDamping y`. -/
@[simp, grind =]
theorem planarCubicDamping_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    planarCubicDamping y 0 = -(y 0 ^ 3) + y 1 := by
  unfold planarCubicDamping; rfl

/-- First coordinate of `ODE.planarCubicDamping y`. -/
@[simp, grind =]
theorem planarCubicDamping_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    planarCubicDamping y 1 = -(y 0) - y 1 ^ 3 := by
  unfold planarCubicDamping; rfl

/-- `ODE.planarCubicDamping` vanishes at the origin. -/
@[simp, grind =]
theorem planarCubicDamping_zero : planarCubicDamping 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- **Active Barbashin–Krasovskii witness**: the origin is globally asymptotically stable in
`Set.univ` for `ODE.planarCubicDamping`, certified via the quadratic Lyapunov function
$V(y) = \tfrac{1}{2}\|y\|^2$ and
`ODE.isGloballyAsymptoticallyStableIn_univ_of_contDiff_lyapunov`. -/
theorem isGloballyAsymptoticallyStable_planarCubicDamping :
    IsGloballyAsymptoticallyStableIn planarCubicDamping univ 0 := by
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hf_cont : Continuous planarCubicDamping := by
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 ^ 3) + y 1) :=
      ((PiLp.continuous_apply 2 _ 0).pow 3).neg.add (PiLp.continuous_apply 2 _ 1)
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) - y 1 ^ 3) :=
      (PiLp.continuous_apply 2 _ 0).neg.sub ((PiLp.continuous_apply 2 _ 1).pow 3)
    have hpi : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ![-(y 0 ^ 3) + y 1, -(y 0) - y 1 ^ 3]) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact h0; exact h1]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi
  have hV_c1 : ContDiff ℝ 1 V := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hV_pos : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → 0 < V y := fun y hy ↦ by
    dsimp [V]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hy))
  have hrad : Tendsto V (cobounded (EuclideanSpace ℝ (Fin 2))) atTop := by
    have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (cobounded _) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
    simpa only [V, Function.comp_def] using hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hdiss : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      fderiv ℝ V y (planarCubicDamping y) < 0 := fun y hy ↦ by
    have hfd : HasFDerivAt V (innerSL ℝ y) y := by
      have h := (HasFDerivAt.norm_sq (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
      refine h.congr_fderiv ?_
      ext z
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq]
      ring
    rw [hfd.fderiv, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, planarCubicDamping_apply_zero,
      planarCubicDamping_apply_one]
    have hpow : 0 < y 0 ^ 4 + y 1 ^ 4 := by
      rcases ne_or_eq (y 0) 0 with hy0 | hy0
      · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      · have hy1 : y 1 ≠ 0 := fun h1 ↦ hy (by ext i; fin_cases i <;> assumption)
        exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    linarith [show y 0 * (-(y 0 ^ 3) + y 1) + y 1 * (-(y 0) - y 1 ^ 3) =
      -(y 0 ^ 4 + y 1 ^ 4) by ring]
  exact isGloballyAsymptoticallyStableIn_univ_of_contDiff_lyapunov hf_cont planarCubicDamping_zero
    hV_c1 (by simp [V]) hV_pos hrad hdiss

/-- **Sharpness witness (lower-boundedness for sublevel compactness)**: $V(x) = -x$ on $\mathbb{R}$
is continuous with $\|V(x)\| \to +\infty$ along `Bornology.cobounded ℝ`, yet its sublevel
$\{x \in \mathbb{R} \mid -x \le 0\} = [0, \infty)$ is not compact. -/
theorem not_isCompact_sublevel_neg_id :
    Continuous (fun x : ℝ ↦ -x) ∧
    Tendsto (fun x : ℝ ↦ ‖-x‖) (cobounded ℝ) atTop ∧
    ¬ IsCompact {x : ℝ | -x ≤ (0 : ℝ)} := by
  refine ⟨continuous_neg, ?_, ?_⟩
  · simpa only [norm_neg] using tendsto_norm_cobounded_atTop
  · intro hcomp
    have heq : {x : ℝ | -x ≤ (0 : ℝ)} = Ici 0 := by ext x; simp
    rw [heq] at hcomp
    exact not_bddAbove_Ici (0 : ℝ) hcomp.bddAbove

/-- **Sharpness witness (strict dissipation for Barbashin–Krasovskii)**: the zero vector field on
$\mathbb{R}$ has $0$ as a Lyapunov stable equilibrium (with $V(x) = x^2$ satisfying
$V'(x) \cdot 0 = 0 \le 0$), yet $0$ is not globally asymptotically stable in `Set.univ`. -/
theorem isLyapunovStable_and_not_gas_zero :
    IsLyapunovStable (0 : ℝ → ℝ) 0 ∧ ¬ IsGloballyAsymptoticallyStableIn (0 : ℝ → ℝ) univ 0 := by
  refine ⟨?_, fun hgas ↦ ?_⟩
  · refine isLyapunovStable_of_global_lyapunov_hasFDerivAt rfl
      (V := fun y : ℝ ↦ y ^ 2)
      (V' := fun y : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * y))
      (fun y ↦ ((hasDerivAt_pow 2 y).congr_deriv (by ring)).hasFDerivAt)
      (by norm_num) (fun y hy ↦ sq_pos_of_ne_zero hy) (fun _ ↦ by simp)
  · have hsol : IsGlobalForwardODESol (0 : ℝ → ℝ) univ (1 : ℝ) (fun _ ↦ (1 : ℝ)) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ hasDerivWithinAt_const t (Ici 0) (1 : ℝ)⟩
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
      (hgas.2.2 (fun _ ↦ (1 : ℝ)) hsol (mem_univ _))
    norm_num at h10

/-- **Sharpness witness (inward condition for orthant invariance)**: the constant conservative drift
`fun _ ↦ ODE.constantDriftField` on `EuclideanSpace ℝ (Fin 2)` violates the inward boundary
condition and is not positively invariant on `ODE.nonnegOrthant (Fin 2)`. -/
theorem not_isPositivelyInvariant_nonnegOrthant_constantDrift :
    ¬ IsPositivelyInvariant (fun _ ↦ constantDriftField) (nonnegOrthant (Fin 2)) := by
  intro hinv
  obtain ⟨x, hx0, -, hx_deriv, hx1_not, -⟩ := constantDrift_leaves_nonnegOrthant
  have hx_sol : IsGlobalForwardODESol (fun _ ↦ constantDriftField) univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ (hx_deriv t).hasDerivWithinAt⟩
  exact hx1_not (hinv x hx_sol (massSimplex_subset_nonnegOrthant (Fin 2) 1 hx0) 1 zero_le_one)

end Witnesses

end ODE
