/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Restricted
public import PaperLib.Probability.FunctionalLimit.Modulus
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Quantitative Convergence Rates for Restricted Convex Semi-Infinite Optimization

This module establishes quantitative convergence rates and exact asymptotic convergence as
$\varepsilon \to 0^+$ for the optimal values of $\varepsilon$-restricted convex semi-infinite
optimization problems
$$v(\varepsilon) := \inf \bigl\{f(x) : x \in X,\ \forall y \in Y^*,\ \forall i,\
  g_i(x, y) \le -\varepsilon\bigr\}$$
under strict feasibility (Slater's condition):

1. **Restricted-domain modulus of continuity (`PaperLib.Optimization.sipModulus`)**: uniform
   oscillation modulus of an objective $f$ over pairs in $X$ at distance at most $\max(0, r)$,
   with nonnegativity, vanishing for $r \le 0$, monotonicity, bridge to
   `ContinuousMap.modulusOfContinuity` on `↥X`, limit $\omega_X(f, r) \to 0$ as $r \to 0^+$, and
   linear Lipschitz bound $\omega_X(f, r) \le K r$.
2. **Restricted-SIP convergence rate
   (`PaperLib.Optimization.sInf_sipFeasibleSet_le_add_sipModulus`,
   `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_sipModulus_diam_feasible`,
   `PaperLib.Optimization.exists_pos_sInf_sipFeasibleSet_le_add_sipModulus`)**: under compact
   convex $X$ in a normed space, continuous objective $f$, and continuous convex constraints
   $g_i(\cdot, y)$, interpolating an optimal $0$-feasible point with an $\varepsilon^*$-strictly
   feasible point yields
   $$v(\varepsilon)
     \le v(0) + \omega_X\!\left(f,\,
       \frac{\mathrm{diam}(F(0))\,\varepsilon}{\varepsilon^*}\right)
     \le v(0) + \omega_X\!\left(f,\,
       \frac{\mathrm{diam}(X)\,\varepsilon}{\varepsilon^*}\right)$$
   for all $\varepsilon \in (0, \varepsilon^*]$.
3. **Monotonicity, right-hand convergence, and Lipschitz linear rate
   (`PaperLib.Optimization.monotoneOn_sInf_sipFeasibleSet`,
   `PaperLib.Optimization.tendsto_sInf_sipFeasibleSet_nhdsWithin_zero`,
   `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith`)**: monotonicity of
   $\varepsilon \mapsto v(\varepsilon)$, convergence $v(\varepsilon) \to v(0)$ as
   $\varepsilon \to 0^+$ under Slater and compact $Y^*$, and $O(\varepsilon)$ convergence for
   Lipschitz objectives.
4. **Sharpness of constraint convexity
   (`PaperLib.Optimization.quasiconvex_sip_nonconvergence_witness_Icc`)**: a quasiconvex constraint
   counterexample satisfying all other hypotheses of
   `PaperLib.Optimization.tendsto_sInf_sipFeasibleSet_nhdsWithin_zero` yet failing
   $v(\varepsilon) \to v(0)$ as $\varepsilon \to 0^+$.

## Main declarations

- `PaperLib.Optimization.sipModulus`, `PaperLib.Optimization.sipModulus_def`,
  `PaperLib.Optimization.sipModulus_nonneg`, `PaperLib.Optimization.sipModulus_of_nonpos`,
  `PaperLib.Optimization.sipModulus_of_nonpos_of_metricSpace`,
  `PaperLib.Optimization.sipModulus_eq_continuousMap_modulusOfContinuity`,
  `PaperLib.Optimization.sipModulus_mono`, `PaperLib.Optimization.abs_sub_le_sipModulus`,
  `PaperLib.Optimization.tendsto_sipModulus_zero`,
  `PaperLib.Optimization.tendsto_sipModulus_nhdsWithin_zero`,
  `PaperLib.Optimization.sipModulus_le_of_lipschitzOnWith`.
- `PaperLib.Optimization.monotoneOn_sInf_sipFeasibleSet`,
  `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_sipModulus_diam_feasible`,
  `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_sipModulus`,
  `PaperLib.Optimization.exists_pos_sInf_sipFeasibleSet_le_add_sipModulus`,
  `PaperLib.Optimization.tendsto_sInf_sipFeasibleSet_nhdsWithin_zero`,
  `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith`.
- `PaperLib.Optimization.quasiconvex_sip_nonconvergence_witness_Icc`.

## References

* Jochen Schmid, Miltiadis Poursanidis, *Approximate solutions of convex semi-infinite
  optimization problems in finitely many iterations*, arXiv:2105.08417 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace PaperLib.Optimization

/-! ### 1. Restricted-Domain Modulus of Continuity -/

section Modulus

variable {E : Type*} [PseudoMetricSpace E]

/-- Uniform modulus of continuity of `f : E → ℝ` restricted to `X : Set E` at radius `r : ℝ`,
defined as `sSup { |f x₁ - f x₂| : x₁ ∈ X, x₂ ∈ X, dist x₁ x₂ ≤ max 0 r }`. -/
noncomputable def sipModulus (X : Set E) (f : E → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun p : E × E ↦ |f p.1 - f p.2|) ''
    {p : E × E | p.1 ∈ X ∧ p.2 ∈ X ∧ dist p.1 p.2 ≤ max 0 r})

/-- Definitional expansion of `PaperLib.Optimization.sipModulus`. -/
theorem sipModulus_def (X : Set E) (f : E → ℝ) (r : ℝ) :
    sipModulus X f r = sSup ((fun p : E × E ↦ |f p.1 - f p.2|) ''
      {p : E × E | p.1 ∈ X ∧ p.2 ∈ X ∧ dist p.1 p.2 ≤ max 0 r}) := by rfl

/-- `PaperLib.Optimization.sipModulus X f r` is always nonnegative. -/
theorem sipModulus_nonneg (X : Set E) (f : E → ℝ) (r : ℝ) : 0 ≤ sipModulus X f r := by
  rw [sipModulus_def]
  exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

/-- When `f` is continuous on `X` and `r ≤ 0`, `PaperLib.Optimization.sipModulus X f r` vanishes. -/
@[simp, grind =]
theorem sipModulus_of_nonpos {X : Set E} {f : E → ℝ} (hf : ContinuousOn f X) {r : ℝ}
    (hr : r ≤ 0) :
    sipModulus X f r = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (sipModulus_nonneg X f r)
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hdist⟩, rfl⟩
  change dist x y ≤ max 0 r at hdist
  rw [max_eq_left hr] at hdist
  have h0 : dist (⟨x, hx⟩ : ↥X) ⟨y, hy⟩ = 0 := le_antisymm hdist dist_nonneg
  have hinsep : Inseparable (⟨x, hx⟩ : ↥X) ⟨y, hy⟩ := Metric.inseparable_iff.mpr h0
  have hcont : Continuous (X.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have h0' : dist (f x) (f y) = 0 := Metric.inseparable_iff.mp (hinsep.map hcont)
  rw [Real.dist_eq] at h0'
  exact h0'.le

/-- Bridge identifying `PaperLib.Optimization.sipModulus X f r` with
`ContinuousMap.modulusOfContinuity` for the continuous restriction `X.domRestrict f : C(↥X, ℝ)`. -/
theorem sipModulus_eq_continuousMap_modulusOfContinuity {X : Set E} {f : E → ℝ}
    (hf : ContinuousOn f X) (r : ℝ) :
    sipModulus X f r =
      (⟨X.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ :
        C(↥X, ℝ)).modulusOfContinuity r := by
  rw [sipModulus_def, ContinuousMap.modulusOfContinuity_def]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists,
    ContinuousMap.coe_mk, domRestrict_apply, Real.dist_eq, Subtype.dist_eq]
  exact ⟨fun ⟨x₁, x₂, ⟨hx₁, hx₂, hdist⟩, hv⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, hdist, hv⟩,
    fun ⟨x₁, hx₁, x₂, hx₂, hdist, hv⟩ ↦ ⟨x₁, x₂, ⟨hx₁, hx₂, hdist⟩, hv⟩⟩

/-- On a compact set `X` with `ContinuousOn f X`, `r ↦ PaperLib.Optimization.sipModulus X f r` is
monotone. -/
theorem sipModulus_mono {X : Set E} {f : E → ℝ} (hX : IsCompact X) (hf : ContinuousOn f X) :
    Monotone (sipModulus X f) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  let γ : C(↥X, ℝ) := ⟨X.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  intro r₁ r₂ hr
  simp_rw [sipModulus_eq_continuousMap_modulusOfContinuity hf]
  exact γ.modulusOfContinuity_mono hr

/-- On a compact set `X` with `ContinuousOn f X`, any pair `x₁, x₂ ∈ X` with `dist x₁ x₂ ≤ r`
satisfies `|f x₁ - f x₂| ≤ PaperLib.Optimization.sipModulus X f r`. -/
theorem abs_sub_le_sipModulus {X : Set E} {f : E → ℝ} (hX : IsCompact X) (hf : ContinuousOn f X)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) {r : ℝ} (hdist : dist x₁ x₂ ≤ r) :
    |f x₁ - f x₂| ≤ sipModulus X f r := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  let γ : C(↥X, ℝ) := ⟨X.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  rw [sipModulus_eq_continuousMap_modulusOfContinuity hf r, ← Real.dist_eq]
  exact γ.dist_le_modulusOfContinuity (dist_nonneg.trans hdist)
    (s := ⟨x₁, hx₁⟩) (t := ⟨x₂, hx₂⟩) (by simpa only [Subtype.dist_eq] using hdist)

/-- On a compact set `X` with `ContinuousOn f X`, `PaperLib.Optimization.sipModulus X f r → 0` as
`r → 0`. -/
theorem tendsto_sipModulus_zero {X : Set E} {f : E → ℝ} (hX : IsCompact X)
    (hf : ContinuousOn f X) :
    Tendsto (sipModulus X f) (𝓝 0) (𝓝 0) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  have heq : sipModulus X f =
      (⟨X.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ :
        C(↥X, ℝ)).modulusOfContinuity :=
    funext fun r ↦ sipModulus_eq_continuousMap_modulusOfContinuity hf r
  rw [heq]
  exact (⟨X.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ :
    C(↥X, ℝ)).tendsto_modulusOfContinuity_zero

/-- On a compact set `X` with `ContinuousOn f X`, `PaperLib.Optimization.sipModulus X f r → 0` as
`r → 0⁺`. -/
theorem tendsto_sipModulus_nhdsWithin_zero {X : Set E} {f : E → ℝ} (hX : IsCompact X)
    (hf : ContinuousOn f X) :
    Tendsto (sipModulus X f) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_sipModulus_zero hX hf).mono_left nhdsWithin_le_nhds

/-- If `f` is `K`-Lipschitz on `X` and `0 ≤ r`, then
`PaperLib.Optimization.sipModulus X f r ≤ K * r`. -/
theorem sipModulus_le_of_lipschitzOnWith {X : Set E} {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f X) {r : ℝ} (hr : 0 ≤ r) :
    sipModulus X f r ≤ (K : ℝ) * r := by
  rw [sipModulus_def, max_eq_right hr]
  refine Real.sSup_le ?_ (mul_nonneg K.coe_nonneg hr)
  rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂, hdist⟩, rfl⟩
  change dist x₁ x₂ ≤ r at hdist
  dsimp only
  rw [← Real.dist_eq]
  exact (hf.dist_le_mul x₁ hx₁ x₂ hx₂).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)

end Modulus

/-- On a metric space, `PaperLib.Optimization.sipModulus X f r` vanishes for every `r ≤ 0` without
continuity assumptions on `f`. -/
theorem sipModulus_of_nonpos_of_metricSpace {E : Type*} [MetricSpace E] {X : Set E} {f : E → ℝ}
    {r : ℝ} (hr : r ≤ 0) :
    sipModulus X f r = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (sipModulus_nonneg X f r)
  rintro _ ⟨⟨x, y⟩, ⟨_, _, hdist⟩, rfl⟩
  change dist x y ≤ max 0 r at hdist
  rw [max_eq_left hr] at hdist
  have hxy : x = y := dist_le_zero.mp hdist
  simp [hxy]

/-! ### 2. Restricted Convex Semi-Infinite Convergence Rate and Asymptotic Convergence -/

section ConvergenceRate

/-- Whenever `f` is bounded below on `X`, the restricted optimal value
`ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar)` is monotone on
`{ε : ℝ | 0 ≤ ε ∧ (sipFeasibleSet X g ε Ystar).Nonempty}`. -/
theorem monotoneOn_sInf_sipFeasibleSet {E Y ι : Type*} {X : Set E} {g : ι → E → Y → ℝ}
    {Ystar : Set Y} {f : E → ℝ} (hbdd : BddBelow (f '' X)) :
    MonotoneOn (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar))
      {ε : ℝ | 0 ≤ ε ∧ (sipFeasibleSet X g ε Ystar).Nonempty} := by
  intro ε₁ _ ε₂ hε₂ hle
  refine csInf_le_csInf (hbdd.mono (image_mono sipFeasibleSet_subset)) (hε₂.2.image f) ?_
  exact image_mono (sipFeasibleSet_anti hle)

/-- **Restricted convex SIP convergence rate (sharp feasible-diameter bound).** On compact convex
`X` in a normed space `E`, if `f` is continuous on `X`, each `x ↦ g i x y` (`y ∈ Ystar`) is
continuous and convex on `X`, `0 < εStar`, and `sipFeasibleSet X g εStar Ystar` is nonempty, then
for every `ε ∈ Set.Ioc 0 εStar`,
`sInf (f '' sipFeasibleSet X g ε Ystar) ≤ sInf (f '' sipFeasibleSet X g 0 Ystar) +`
`sipModulus X f (Metric.diam (sipFeasibleSet X g 0 Ystar) * ε / εStar)`. -/
theorem sInf_sipFeasibleSet_le_add_sipModulus_diam_feasible
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} {f : E → ℝ}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hf : ContinuousOn f X)
    (hg_cont : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X)
    (hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y))
    {εStar : ℝ} (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet X g εStar Ystar).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 εStar) :
    sInf (f '' sipFeasibleSet X g ε Ystar) ≤
      sInf (f '' sipFeasibleSet X g 0 Ystar) +
        sipModulus X f (Metric.diam (sipFeasibleSet X g 0 Ystar) * ε / εStar) := by
  obtain ⟨xStar, hxStar_mem⟩ := hεStar_ne
  have hxStar_zero : xStar ∈ sipFeasibleSet X g 0 Ystar :=
    sipFeasibleSet_anti hεStar_pos.le hxStar_mem
  have hF0_comp : IsCompact (sipFeasibleSet X g 0 Ystar) := isCompact_sipFeasibleSet hX_comp hg_cont
  have hFeps_comp : IsCompact (sipFeasibleSet X g ε Ystar) :=
    isCompact_sipFeasibleSet hX_comp hg_cont
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    exists_isMinOn_sipFeasibleSet hX_comp ⟨xStar, hxStar_zero⟩ hf hg_cont
  have hf_x₀ : f x₀ = sInf (f '' sipFeasibleSet X g 0 Ystar) := by
    refine le_antisymm (le_csInf (Set.Nonempty.image f ⟨xStar, hxStar_zero⟩) ?_)
      (csInf_le (hF0_comp.image_of_continuousOn (hf.mono sipFeasibleSet_subset)).bddBelow
        (mem_image_of_mem f hx₀_mem))
    rintro _ ⟨x, hx, rfl⟩
    exact hx₀_min hx
  let lam : ℝ := ε / εStar
  have hlam_pos : 0 < lam := div_pos hε.1 hεStar_pos
  have hlam_le : lam ≤ 1 := (div_le_one hεStar_pos).mpr hε.2
  let xLam : E := (1 - lam) • x₀ + lam • xStar
  have hxLam_X : xLam ∈ X := hX_conv (sipFeasibleSet_subset hx₀_mem)
    (sipFeasibleSet_subset hxStar_mem) (sub_nonneg.mpr hlam_le) hlam_pos.le (sub_add_cancel 1 lam)
  have hxLam_mem : xLam ∈ sipFeasibleSet X g ε Ystar := by
    refine mem_sipFeasibleSet_iff.mpr ⟨hxLam_X, fun y hy i ↦ ?_⟩
    have hconv := (hg_conv i y hy).2 (sipFeasibleSet_subset hx₀_mem)
      (sipFeasibleSet_subset hxStar_mem) (sub_nonneg.mpr hlam_le) hlam_pos.le (sub_add_cancel 1 lam)
    simp only [smul_eq_mul] at hconv
    have h0 : g i x₀ y ≤ 0 := by
      simpa only [neg_zero] using (mem_sipFeasibleSet_iff.mp hx₀_mem).2 y hy i
    have hStar : g i xStar y ≤ -εStar := (mem_sipFeasibleSet_iff.mp hxStar_mem).2 y hy i
    have h1 : (1 - lam) * g i x₀ y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlam_le) h0
    have h2 : lam * g i xStar y ≤ -ε := by
      calc lam * g i xStar y
          ≤ lam * (-εStar) := mul_le_mul_of_nonneg_left hStar hlam_pos.le
        _ = -ε := by simp only [lam]; field_simp [hεStar_pos.ne']
    linarith
  have hbdd_eps : BddBelow (f '' sipFeasibleSet X g ε Ystar) :=
    (hFeps_comp.image_of_continuousOn (hf.mono sipFeasibleSet_subset)).bddBelow
  have hinf_le : sInf (f '' sipFeasibleSet X g ε Ystar) ≤ f xLam :=
    csInf_le hbdd_eps (mem_image_of_mem f hxLam_mem)
  have hdist_eq : dist xLam x₀ = lam * dist xStar x₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : xLam - x₀ = lam • (xStar - x₀) := by simp only [xLam]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
  have hdist_diam : dist xStar x₀ ≤ Metric.diam (sipFeasibleSet X g 0 Ystar) :=
    Metric.dist_le_diam_of_mem hF0_comp.isBounded hxStar_zero hx₀_mem
  have hdist_bound : dist xLam x₀ ≤ Metric.diam (sipFeasibleSet X g 0 Ystar) * ε / εStar := by
    calc dist xLam x₀
        = lam * dist xStar x₀ := hdist_eq
      _ ≤ lam * Metric.diam (sipFeasibleSet X g 0 Ystar) :=
        mul_le_mul_of_nonneg_left hdist_diam hlam_pos.le
      _ = Metric.diam (sipFeasibleSet X g 0 Ystar) * ε / εStar := by simp only [lam]; ring
  have hmod := abs_sub_le_sipModulus hX_comp hf hxLam_X (sipFeasibleSet_subset hx₀_mem) hdist_bound
  have hfx : f xLam ≤ f x₀ + |f xLam - f x₀| := by linarith [le_abs_self (f xLam - f x₀)]
  linarith [hinf_le, hfx, hf_x₀, hmod]

/-- **Restricted convex SIP convergence rate (ambient-domain diameter bound).** Under the same
hypotheses as `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_sipModulus_diam_feasible`,
`sInf (f '' sipFeasibleSet X g ε Ystar) ≤ sInf (f '' sipFeasibleSet X g 0 Ystar) +`
`sipModulus X f (Metric.diam X * ε / εStar)`. -/
theorem sInf_sipFeasibleSet_le_add_sipModulus
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} {f : E → ℝ}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hf : ContinuousOn f X)
    (hg_cont : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X)
    (hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y))
    {εStar : ℝ} (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet X g εStar Ystar).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 εStar) :
    sInf (f '' sipFeasibleSet X g ε Ystar) ≤
      sInf (f '' sipFeasibleSet X g 0 Ystar) +
        sipModulus X f (Metric.diam X * ε / εStar) := by
  have hsharp := sInf_sipFeasibleSet_le_add_sipModulus_diam_feasible hX_comp hX_conv hf hg_cont
    hg_conv hεStar_pos hεStar_ne hε
  have hdiam : Metric.diam (sipFeasibleSet X g 0 Ystar) ≤ Metric.diam X :=
    Metric.diam_mono sipFeasibleSet_subset hX_comp.isBounded
  have harg : Metric.diam (sipFeasibleSet X g 0 Ystar) * ε / εStar ≤ Metric.diam X * ε / εStar :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiam hε.1.le) hεStar_pos.le
  exact hsharp.trans (add_le_add le_rfl (sipModulus_mono hX_comp hf harg))

/-- **Existential Slater rate theorem.** Under compact convex `X`, compact `Ystar`, finite `ι`,
continuous `f` on `X`, jointly continuous `g i` on `X ×ˢ Ystar`, convex `g i · y` on `X`, and
strict feasibility `(sipStrictFeasibleSet X g Ystar).Nonempty`, there exists `εStar > 0` with
`(sipFeasibleSet X g εStar Ystar).Nonempty` satisfying the uniform modulus convergence bound on
`Set.Ioc 0 εStar`. -/
theorem exists_pos_sInf_sipFeasibleSet_le_add_sipModulus
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [Finite ι]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} {f : E → ℝ}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hY_comp : IsCompact Ystar)
    (hf : ContinuousOn f X)
    (hg_cont : ∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Ystar))
    (hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y))
    (hstrict : (sipStrictFeasibleSet X g Ystar).Nonempty) :
    ∃ εStar > 0, (sipFeasibleSet X g εStar Ystar).Nonempty ∧
      ∀ ε ∈ Set.Ioc 0 εStar,
        sInf (f '' sipFeasibleSet X g ε Ystar) ≤
          sInf (f '' sipFeasibleSet X g 0 Ystar) +
            sipModulus X f (Metric.diam X * ε / εStar) := by
  have hg_y : ∀ x ∈ X, ∀ i, ContinuousOn (fun y ↦ g i x y) Ystar := fun x hx i ↦
    (hg_cont i).comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun y hy ↦ ⟨hx, hy⟩
  have hg_x : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X := fun i y hy ↦
    (hg_cont i).comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun x hx ↦ ⟨hx, hy⟩
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ :=
    exists_pos_nonempty_sipFeasibleSet_of_strict hY_comp hg_y hstrict
  exact ⟨εStar, hεStar_pos, hεStar_ne, fun ε hε ↦
    sInf_sipFeasibleSet_le_add_sipModulus hX_comp hX_conv hf hg_x hg_conv hεStar_pos hεStar_ne hε⟩

/-- **Asymptotic convergence of restricted optimal values.** Under the hypotheses of
`PaperLib.Optimization.exists_pos_sInf_sipFeasibleSet_le_add_sipModulus`,
`sInf (f '' sipFeasibleSet X g ε Ystar) → sInf (f '' sipFeasibleSet X g 0 Ystar)` as `ε → 0⁺`. -/
theorem tendsto_sInf_sipFeasibleSet_nhdsWithin_zero
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [Finite ι]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} {f : E → ℝ}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hY_comp : IsCompact Ystar)
    (hf : ContinuousOn f X)
    (hg_cont : ∀ i, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) (X ×ˢ Ystar))
    (hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y))
    (hstrict : (sipStrictFeasibleSet X g Ystar).Nonempty) :
    Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar)) (𝓝[>] 0)
      (𝓝 (sInf (f '' sipFeasibleSet X g 0 Ystar))) := by
  obtain ⟨εStar, hεStar_pos, hεStar_ne, hbound⟩ :=
    exists_pos_sInf_sipFeasibleSet_le_add_sipModulus hX_comp hX_conv hY_comp hf hg_cont hg_conv
      hstrict
  have hmono := monotoneOn_sInf_sipFeasibleSet (X := X) (g := g) (Ystar := Ystar)
    (hX_comp.image_of_continuousOn hf).bddBelow
  have h0_mem : (0 : ℝ) ∈ {ε : ℝ | 0 ≤ ε ∧ (sipFeasibleSet X g ε Ystar).Nonempty} :=
    ⟨le_rfl, hεStar_ne.mono (sipFeasibleSet_anti hεStar_pos.le)⟩
  have hlin : Tendsto (fun ε : ℝ ↦ Metric.diam X * ε / εStar) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero, zero_div] using
      ((tendsto_const_nhds (x := Metric.diam X)).mul
        (tendsto_id (x := 𝓝 (0 : ℝ)))).div_const εStar
  have hupper_tend :
      Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g 0 Ystar) +
          sipModulus X f (Metric.diam X * ε / εStar))
        (𝓝[>] 0) (𝓝 (sInf (f '' sipFeasibleSet X g 0 Ystar))) := by
    simpa only [Function.comp_def, add_zero] using tendsto_const_nhds.add
      ((tendsto_sipModulus_zero hX_comp hf).comp (hlin.mono_left nhdsWithin_le_nhds))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hεStar_pos] with ε hε
    have hε_mem : ε ∈ {r : ℝ | 0 ≤ r ∧ (sipFeasibleSet X g r Ystar).Nonempty} :=
      ⟨hε.1.le, hεStar_ne.mono (sipFeasibleSet_anti hε.2)⟩
    exact hmono h0_mem hε_mem hε.1.le
  · filter_upwards [Ioc_mem_nhdsGT hεStar_pos] with ε hε
    exact hbound ε hε

/-- **Lipschitz linear convergence rate corollary.** If `f` is `K`-Lipschitz on `X` in addition to
the hypotheses of `PaperLib.Optimization.sInf_sipFeasibleSet_le_add_sipModulus`, then for every
`ε ∈ Set.Ioc 0 εStar`, `sInf (f '' sipFeasibleSet X g ε Ystar) ≤`
`sInf (f '' sipFeasibleSet X g 0 Ystar) + K * (Metric.diam X * ε / εStar)`. -/
theorem sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {g : ι → E → Y → ℝ} {Ystar : Set Y} {f : E → ℝ} {K : ℝ≥0}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hf : LipschitzOnWith K f X)
    (hg_cont : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X)
    (hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y))
    {εStar : ℝ} (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet X g εStar Ystar).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 εStar) :
    sInf (f '' sipFeasibleSet X g ε Ystar) ≤
      sInf (f '' sipFeasibleSet X g 0 Ystar) + (K : ℝ) * (Metric.diam X * ε / εStar) := by
  have hrate := sInf_sipFeasibleSet_le_add_sipModulus hX_comp hX_conv hf.continuousOn hg_cont
    hg_conv hεStar_pos hεStar_ne hε
  have hr_nn : 0 ≤ Metric.diam X * ε / εStar :=
    div_nonneg (mul_nonneg Metric.diam_nonneg hε.1.le) hεStar_pos.le
  exact hrate.trans (add_le_add le_rfl (sipModulus_le_of_lipschitzOnWith hf hr_nn))

end ConvergenceRate

/-! ### 3. Explicit Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma sInf_image_Icc_sq_sub_two {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    sInf ((fun x : ℝ ↦ (x - 2) ^ 2) '' Set.Icc 0 b) = (b - 2) ^ 2 := by
  have hne : ((fun x : ℝ ↦ (x - 2) ^ 2) '' Set.Icc 0 b).Nonempty :=
    ⟨(b - 2) ^ 2, b, ⟨hb0, le_rfl⟩, rfl⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · have hbdd : BddBelow ((fun x : ℝ ↦ (x - 2) ^ 2) '' Set.Icc 0 b) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩
    exact csInf_le hbdd ⟨b, ⟨hb0, le_rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    nlinarith [hx.1, hx.2]

/-- **Concrete strictly feasible SIP linear-rate witness on `[0, 2]`.** With `X = Set.Icc 0 2`,
`Ystar = Set.Icc 0 1`, `f x = (x - 2) ^ 2` (`4`-Lipschitz on `X`), and `g _ x y = x + y - 2`,
the point `0` witnesses strict feasibility at margin `εStar = 1`, `sInf (f '' F(0)) = 1`,
`sInf (f '' F(ε)) = (1 + ε) ^ 2` for all `ε ∈ Set.Ioc 0 1`, and the general Lipschitz rate bound
gives `sInf (f '' F(ε)) ≤ 1 + 4 * (Metric.diam X * ε / 1)` while the exact gap is at most
`3 * ε`. -/
theorem sip_linear_rate_witness_Icc_zero_two :
    let X : Set ℝ := Set.Icc 0 2
    let Ystar : Set ℝ := Set.Icc 0 1
    let g : Unit → ℝ → ℝ → ℝ := fun _ x y ↦ x + y - 2
    let f : ℝ → ℝ := fun x ↦ (x - 2) ^ 2
    (sipStrictFeasibleSet X g Ystar).Nonempty ∧
      (0 : ℝ) ∈ sipFeasibleSet X g 1 Ystar ∧
      LipschitzOnWith 4 f X ∧
      sInf (f '' sipFeasibleSet X g 0 Ystar) = 1 ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        sInf (f '' sipFeasibleSet X g ε Ystar) = (1 + ε) ^ 2 ∧
        sInf (f '' sipFeasibleSet X g ε Ystar) ≤
          sInf (f '' sipFeasibleSet X g 0 Ystar) + (4 : ℝ) * (Metric.diam X * ε / 1) ∧
        sInf (f '' sipFeasibleSet X g ε Ystar) -
          sInf (f '' sipFeasibleSet X g 0 Ystar) ≤ 3 * ε := by
  intro X Ystar g f
  have h0_one : (0 : ℝ) ∈ sipFeasibleSet X g 1 Ystar := by
    refine mem_sipFeasibleSet_iff.mpr ⟨⟨le_rfl, by norm_num⟩, fun y hy _ ↦ ?_⟩
    dsimp [g]
    linarith [hy.2]
  have h0_strict : (sipStrictFeasibleSet X g Ystar).Nonempty :=
    ⟨0, sipFeasibleSet_pos_subset_sipStrictFeasibleSet one_pos h0_one⟩
  have hlip : LipschitzOnWith 4 f X := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    rw [Real.dist_eq, Real.dist_eq]
    have hfac : f x₁ - f x₂ = (x₁ + x₂ - 4) * (x₁ - x₂) := by dsimp [f]; ring
    have habs : |x₁ + x₂ - 4| ≤ 4 := abs_le.mpr ⟨by linarith [hx₁.1, hx₂.1],
      by linarith [hx₁.2, hx₂.2]⟩
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hfeas_eq : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      sipFeasibleSet X g ε Ystar = Set.Icc 0 (1 - ε) := by
    intro ε hε
    ext x
    simp only [mem_sipFeasibleSet_iff, Set.mem_Icc]
    refine ⟨fun ⟨⟨hx0, _⟩, hle⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hxe⟩ ↦ ⟨⟨hx0, by linarith [hε.1]⟩, ?_⟩⟩
    · have := hle 1 ⟨zero_le_one, le_rfl⟩ ()
      dsimp [g] at this
      linarith
    · intro y hy _
      dsimp [g]
      linarith [hy.2]
  have hinf0 : sInf (f '' sipFeasibleSet X g 0 Ystar) = 1 := by
    rw [hfeas_eq 0 ⟨le_rfl, zero_le_one⟩, sub_zero,
      sInf_image_Icc_sq_sub_two zero_le_one (by norm_num)]
    norm_num
  have hg_cont : ∀ i, ∀ y ∈ Ystar, ContinuousOn (fun x ↦ g i x y) X := fun _ y _ ↦
    ((continuous_id.add continuous_const).sub continuous_const).continuousOn
  have hg_conv : ∀ i, ∀ y ∈ Ystar, ConvexOn ℝ X (fun x ↦ g i x y) := fun _ y _ ↦
    ⟨convex_Icc 0 2, fun x₁ _ x₂ _ a b _ _ hab ↦ by
      simp only [g, smul_eq_mul]
      exact le_of_eq <| calc a * x₁ + b * x₂ + y - 2
          = a * x₁ + b * x₂ + (a + b) * y - 2 * (a + b) := by rw [hab, one_mul, mul_one]
        _ = a * (x₁ + y - 2) + b * (x₂ + y - 2) := by ring⟩
  refine ⟨h0_strict, h0_one, hlip, hinf0, fun ε hε ↦ ?_⟩
  have hε_Icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2⟩
  have hinf_eps : sInf (f '' sipFeasibleSet X g ε Ystar) = (1 + ε) ^ 2 := by
    rw [hfeas_eq ε hε_Icc, sInf_image_Icc_sq_sub_two (by linarith [hε.2]) (by linarith [hε.1])]
    ring
  have hrate := sInf_sipFeasibleSet_le_add_mul_of_lipschitzOnWith (isCompact_Icc (a := (0 : ℝ))
    (b := 2)) (convex_Icc 0 2) hlip hg_cont hg_conv one_pos ⟨0, h0_one⟩ hε
  refine ⟨hinf_eps, ?_, ?_⟩
  · simpa only [NNReal.coe_ofNat] using hrate
  · rw [hinf_eps, hinf0]
    nlinarith [hε.1, hε.2]

private lemma sInf_neg_image_Icc {a b : ℝ} (hab : a ≤ b) :
    sInf ((fun x : ℝ ↦ -x) '' Set.Icc a b) = -b := by
  have hne : ((fun x : ℝ ↦ -x) '' Set.Icc a b).Nonempty := ⟨-b, b, ⟨hab, le_rfl⟩, rfl⟩
  have hbdd : BddBelow ((fun x : ℝ ↦ -x) '' Set.Icc a b) :=
    ⟨-b, by rintro _ ⟨x, hx, rfl⟩; linarith [hx.2]⟩
  refine le_antisymm (csInf_le hbdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩) (le_csInf hne ?_)
  rintro _ ⟨x, hx, rfl⟩
  linarith [hx.2]

/-- **Quasiconvex sharpness counterexample on `[-2, 2]`.** With `X = Set.Icc (-2) 2`,
`Ystar = Set.Icc 0 1`, `f x = -x`, and `g _ x _ = min 0 x + max 0 (x - 1)`, every assumption of
`PaperLib.Optimization.tendsto_sInf_sipFeasibleSet_nhdsWithin_zero` holds except convexity of `g`,
and `g` is quasiconvex on `X` (`QuasiconvexOn ℝ X`); yet `sInf (f '' F(0)) = -1` while
`sInf (f '' F(ε)) = ε` for all `ε ∈ Set.Ioc 0 2`, so `v(ε)` fails to converge to `v(0)` as
`ε → 0⁺`. -/
theorem quasiconvex_sip_nonconvergence_witness_Icc :
    let X : Set ℝ := Set.Icc (-2) 2
    let Ystar : Set ℝ := Set.Icc 0 1
    let g : Unit → ℝ → ℝ → ℝ := fun _ x _ ↦ min 0 x + max 0 (x - 1)
    let f : ℝ → ℝ := fun x ↦ -x
    IsCompact X ∧ Convex ℝ X ∧ IsCompact Ystar ∧ ContinuousOn f X ∧
      (∀ i, ContinuousOn (fun p : ℝ × ℝ ↦ g i p.1 p.2) (X ×ˢ Ystar)) ∧
      (∀ i, ∀ y ∈ Ystar, QuasiconvexOn ℝ X (fun x ↦ g i x y)) ∧
      ¬ ConvexOn ℝ X (fun x ↦ g () x 0) ∧
      (sipStrictFeasibleSet X g Ystar).Nonempty ∧
      sInf (f '' sipFeasibleSet X g 0 Ystar) = -1 ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 2, sInf (f '' sipFeasibleSet X g ε Ystar) = ε) ∧
      ¬ Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar)) (𝓝[>] 0)
        (𝓝 (sInf (f '' sipFeasibleSet X g 0 Ystar))) := by
  intro X Ystar g f
  have hmono_g : Monotone (fun x : ℝ ↦ min 0 x + max 0 (x - 1)) :=
    (monotone_const.min monotone_id).add fun _ _ h ↦ max_le_max le_rfl (sub_le_sub_right h 1)
  have hqconv : ∀ i, ∀ y ∈ Ystar, QuasiconvexOn ℝ X (fun x ↦ g i x y) := fun _ _ _ ↦
    (hmono_g.monotoneOn X).quasiconvexOn (convex_Icc (-2) 2)
  have hnot_conv : ¬ ConvexOn ℝ X (fun x ↦ g () x 0) := by
    intro hconv
    have hineq := hconv.2 (by norm_num [X] : (-1 : ℝ) ∈ X) (by norm_num [X] : (1 : ℝ) ∈ X)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, g] at hineq
    norm_num at hineq
  have hstrict : (sipStrictFeasibleSet X g Ystar).Nonempty := by
    refine ⟨-2, mem_sipStrictFeasibleSet_iff.mpr ⟨⟨le_rfl, by norm_num⟩, fun _ _ _ ↦ ?_⟩⟩
    dsimp [g]
    norm_num
  have hg_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ ↦ g i p.1 p.2) (X ×ˢ Ystar) := fun _ ↦
    ((continuous_const.min continuous_fst).add
      (continuous_const.max (continuous_fst.sub continuous_const))).continuousOn
  have hF0 : sipFeasibleSet X g 0 Ystar = Set.Icc (-2) 1 := by
    ext x
    simp only [mem_sipFeasibleSet_iff, Set.mem_Icc, neg_zero]
    refine ⟨fun ⟨⟨hx2, _⟩, hle⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, hx1⟩ ↦ ⟨⟨hx2, by linarith⟩, ?_⟩⟩
    · have h0 := hle 0 ⟨le_rfl, zero_le_one⟩ ()
      dsimp [g] at h0
      rcases le_total x 1 with hx1 | hx1
      · exact hx1
      · have hmin : min 0 x = 0 := min_eq_left (by linarith)
        have hmax : max 0 (x - 1) = x - 1 := max_eq_right (by linarith)
        linarith
    · intro _ _ _
      dsimp [g]
      have hmin : min 0 x ≤ 0 := min_le_left 0 x
      have hmax : max 0 (x - 1) = 0 := max_eq_left (by linarith)
      linarith
  have hFeps : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, sipFeasibleSet X g ε Ystar = Set.Icc (-2) (-ε) := by
    intro ε hε
    ext x
    simp only [mem_sipFeasibleSet_iff, Set.mem_Icc]
    refine ⟨fun ⟨⟨hx2, _⟩, hle⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, hxe⟩ ↦ ⟨⟨hx2, by linarith [hε.1]⟩, ?_⟩⟩
    · have h0 := hle 0 ⟨le_rfl, zero_le_one⟩ ()
      dsimp [g] at h0
      have hx0 : x ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hmin : min 0 x = 0 := min_eq_left hpos.le
        have hmax : 0 ≤ max 0 (x - 1) := le_max_left 0 (x - 1)
        linarith [hε.1]
      have hmin : min 0 x = x := min_eq_right hx0
      have hmax : max 0 (x - 1) = 0 := max_eq_left (by linarith)
      linarith
    · intro _ _ _
      dsimp [g]
      have hmin : min 0 x = x := min_eq_right (by linarith [hε.1])
      have hmax : max 0 (x - 1) = 0 := max_eq_left (by linarith [hε.1])
      linarith
  have hinf0 : sInf (f '' sipFeasibleSet X g 0 Ystar) = -1 := by
    rw [hF0, sInf_neg_image_Icc (by norm_num)]
  have hinfeps : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, sInf (f '' sipFeasibleSet X g ε Ystar) = ε := by
    intro ε hε
    rw [hFeps ε hε, sInf_neg_image_Icc (by linarith [hε.2]), neg_neg]
  have hnot_tend : ¬ Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar)) (𝓝[>] 0)
      (𝓝 (sInf (f '' sipFeasibleSet X g 0 Ystar))) := by
    intro htend
    have hev_eq : (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar)) =ᶠ[𝓝[>] 0] id := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with ε hε
      exact hinfeps ε hε
    have htend0 : Tendsto (fun ε ↦ sInf (f '' sipFeasibleSet X g ε Ystar)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.continuousWithinAt (s := Set.Ioi 0)).tendsto.congr' hev_eq.symm
    have heq := tendsto_nhds_unique htend htend0
    linarith [hinf0]
  exact ⟨isCompact_Icc, convex_Icc (-2) 2, isCompact_Icc, continuous_neg.continuousOn, hg_cont,
    hqconv, hnot_conv, hstrict, hinf0, hinfeps, hnot_tend⟩

end Witnesses

end PaperLib.Optimization
