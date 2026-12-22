/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Viscosity $k$-Subharmonic Functions and Monotone Limit Closure

Precompact open subdomains $D \Subset \Omega$, viscosity $k$-subharmonicity on
$\Omega \subseteq \mathbb{R}^N$ via comparison against classical $C^2(D) \cap C(\overline{D})$
$k$-harmonic functions, the cone $\Phi^k(\Omega)$ of non-degenerate viscosity $k$-subharmonic
functions, constant and quadratic witnesses, antitone/monotone limit closure, a.e. real-part
convergence, and strong measurability of finite real parts.

## Main declarations

* `TauCeti.PDE.IsPrecompactSubdomain`, `TauCeti.PDE.IsKSubharmonicOn`,
  `TauCeti.PDE.PhiKSubharmonic`.
* `TauCeti.PDE.isKSubharmonicOn_const`, `TauCeti.PDE.isKSubharmonicOn_half_norm_sq`,
  `TauCeti.PDE.zero_mem_phiKSubharmonic`, `TauCeti.PDE.half_norm_sq_mem_phiKSubharmonic`,
  `TauCeti.PDE.not_isKSubharmonicOn_top`, `TauCeti.PDE.bot_notMem_phiKSubharmonic`,
  `TauCeti.PDE.not_isKSubharmonicOn_single_spike`.
* `TauCeti.PDE.isKSubharmonicOn_iInf_of_antitone`,
  `TauCeti.PDE.iInf_mem_phiKSubharmonic_of_antitone`,
  `TauCeti.PDE.isKSubharmonicOn_neg_iSup_of_monotone`,
  `TauCeti.PDE.neg_iSup_mem_phiKSubharmonic_of_monotone`.
* `TauCeti.PDE.tendsto_neg_iSup_of_monotoneOn`,
  `TauCeti.PDE.ae_tendsto_neg_iSup_of_monotoneOn`,
  `TauCeti.PDE.ae_tendsto_toReal_iSup_of_monotoneOn`,
  `TauCeti.PDE.ae_coe_toReal_iSup_eq_of_monotoneOn`,
  `TauCeti.PDE.aestronglyMeasurable_toReal_of_neg_mem_phiKSubharmonic`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Matrix Topology

namespace TauCeti.PDE

section ViscosityKSubharmonic

variable {X : Type*} [TopologicalSpace X]

/-- Precompact open subdomain $D \Subset \Omega$: $D$ is open, $\overline{D}$ is compact, and
$\overline{D} \subseteq \Omega$. -/
def IsPrecompactSubdomain (D Ω : Set X) : Prop :=
  IsOpen D ∧ IsCompact (closure D) ∧ closure D ⊆ Ω

/-- Characterization of `IsPrecompactSubdomain D Ω` as $D$ open with $\overline{D}$ compact and
contained in $\Omega$. -/
@[simp, grind =]
theorem isPrecompactSubdomain_iff (D Ω : Set X) :
    IsPrecompactSubdomain D Ω ↔ IsOpen D ∧ IsCompact (closure D) ∧ closure D ⊆ Ω := Iff.rfl

/-- Every precompact subdomain $D \Subset \Omega$ is a subset of $\Omega$. -/
theorem IsPrecompactSubdomain.subset {D Ω : Set X} (h : IsPrecompactSubdomain D Ω) : D ⊆ Ω :=
  subset_closure.trans h.2.2

/-- The topological frontier $\partial D$ of a precompact subdomain $D \Subset \Omega$ lies in
$\Omega$. -/
theorem IsPrecompactSubdomain.frontier_subset {D Ω : Set X} (h : IsPrecompactSubdomain D Ω) :
    frontier D ⊆ Ω :=
  frontier_subset_closure.trans h.2.2

end ViscosityKSubharmonic

section PhiKSubharmonicTheory

variable {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- Viscosity $k$-subharmonicity on $\Omega \subseteq \mathbb{R}^N$: $u < +\infty$ on $\Omega$,
$u$ is upper semicontinuous on $\Omega$, and $u$ obeys comparison on every precompact subdomain
$D \Subset \Omega$ against classical $k$-harmonic functions $v \in C^2(D) \cap C(\overline{D})$
with $D^2 v \in \overline{\Gamma}_k$ and $F_k[v] = 0$ on $D$. -/
def IsKSubharmonicOn (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  (∀ x ∈ Ω, u x < ⊤) ∧ UpperSemicontinuousOn u Ω ∧
    ∀ ⦃D : Set (EuclideanSpace ℝ (Fin N))⦄, IsPrecompactSubdomain D Ω →
      ∀ ⦃v : EuclideanSpace ℝ (Fin N) → ℝ⦄, ContDiffOn ℝ 2 v D → ContinuousOn v (closure D) →
        (∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x) ∧ kHessianOp k v x = 0) →
        (∀ y ∈ frontier D, u y ≤ (v y : EReal)) → ∀ x ∈ D, u x ≤ (v x : EReal)

/-- Characterization of `IsKSubharmonicOn k Ω u` by finiteness from above, upper semicontinuity,
and comparison against classical $k$-harmonic functions on precompact subdomains. -/
@[grind =]
theorem isKSubharmonicOn_iff (u : EuclideanSpace ℝ (Fin N) → EReal) :
    IsKSubharmonicOn k Ω u ↔
      (∀ x ∈ Ω, u x < ⊤) ∧ UpperSemicontinuousOn u Ω ∧
        ∀ ⦃D : Set (EuclideanSpace ℝ (Fin N))⦄, IsPrecompactSubdomain D Ω →
          ∀ ⦃v : EuclideanSpace ℝ (Fin N) → ℝ⦄, ContDiffOn ℝ 2 v D → ContinuousOn v (closure D) →
            (∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x) ∧ kHessianOp k v x = 0) →
            (∀ y ∈ frontier D, u y ≤ (v y : EReal)) → ∀ x ∈ D, u x ≤ (v x : EReal) := Iff.rfl

/-- A viscosity $k$-subharmonic function on $\Omega$ is strictly below $+\infty$ at every point of
$\Omega$. -/
theorem IsKSubharmonicOn.lt_top {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) : u x < ⊤ :=
  hu.1 x hx

/-- A viscosity $k$-subharmonic function on $\Omega$ is upper semicontinuous on $\Omega$. -/
theorem IsKSubharmonicOn.upperSemicontinuousOn {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) : UpperSemicontinuousOn u Ω :=
  hu.2.1

/-- Comparison principle for a viscosity $k$-subharmonic function on $\Omega$ against a classical
$k$-harmonic function on a precompact subdomain $D \Subset \Omega$. -/
theorem IsKSubharmonicOn.comparison {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsPrecompactSubdomain D Ω) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v D) (hv_cont : ContinuousOn v (closure D))
    (hv_op : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x) ∧ kHessianOp k v x = 0)
    (hbdry : ∀ y ∈ frontier D, u y ≤ (v y : EReal)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    u x ≤ (v x : EReal) :=
  hu.2.2 hD hv_c2 hv_cont hv_op hbdry x hx

/-- Viscosity $k$-subharmonicity on $\Omega$ depends only on the values of the function on
$\Omega$. -/
theorem isKSubharmonicOn_congr {u₁ u₂ : EuclideanSpace ℝ (Fin N) → EReal} (heq : EqOn u₁ u₂ Ω) :
    IsKSubharmonicOn k Ω u₁ ↔ IsKSubharmonicOn k Ω u₂ := by
  have hfwd : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin N) → EReal}, EqOn f₁ f₂ Ω →
      IsKSubharmonicOn k Ω f₁ → IsKSubharmonicOn k Ω f₂ := by
    intro f₁ f₂ hfg hf₁
    refine ⟨fun x hx ↦ hfg hx ▸ hf₁.1 x hx, fun x hx b hb ↦ ?_,
      fun D hD v hvc2 hvcont hvop hbdry x hx ↦
        hfg (hD.subset hx) ▸ hf₁.2.2 hD hvc2 hvcont hvop
          (fun y hy ↦ hfg (hD.frontier_subset hy) ▸ hbdry y hy) x hx⟩
    have hb' : f₁ x < b := by rwa [hfg hx]
    filter_upwards [hf₁.2.1 x hx b hb', self_mem_nhdsWithin] with y hy hyΩ
    rwa [← hfg hyΩ]
  exact ⟨hfwd heq, hfwd heq.symm⟩

/-- Cone $\Phi^k(\Omega)$ of viscosity $k$-subharmonic functions on $\Omega$ not identically
$-\infty$ on $\Omega$. -/
def PhiKSubharmonic (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    Set (EuclideanSpace ℝ (Fin N) → EReal) :=
  {u | IsKSubharmonicOn k Ω u ∧ ∃ x₀ ∈ Ω, u x₀ ≠ ⊥}

/-- Characterization of membership in $\Phi^k(\Omega)$ as viscosity $k$-subharmonicity together
with a point in $\Omega$ where the value is not $-\infty$. -/
@[grind =]
theorem mem_phiKSubharmonic_iff (u : EuclideanSpace ℝ (Fin N) → EReal) :
    u ∈ PhiKSubharmonic k Ω ↔ IsKSubharmonicOn k Ω u ∧ ∃ x₀ ∈ Ω, u x₀ ≠ ⊥ := Iff.rfl

/-- Membership in $\Phi^k(\Omega)$ depends only on the values of the function on $\Omega$. -/
theorem mem_phiKSubharmonic_congr {u₁ u₂ : EuclideanSpace ℝ (Fin N) → EReal}
    (heq : EqOn u₁ u₂ Ω) :
    u₁ ∈ PhiKSubharmonic k Ω ↔ u₂ ∈ PhiKSubharmonic k Ω :=
  and_congr (isKSubharmonicOn_congr heq)
    (exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [heq hx])

private lemma second_deriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {d₂ : ℝ}
    (hmax : IsLocalMax g 0) (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' d₂ 0) : d₂ ≤ 0 := by
  by_contra! hd₂
  have hg'0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hg.self_of_nhds
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    refine ((hg'.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd₂)).and
      self_mem_nhdsWithin).mono fun t ⟨ht_slope, ht_pos⟩ ↦ ?_
    have ht0 : 0 < t := ht_pos
    simp only [zero_add, hg'0, sub_zero, smul_eq_mul] at ht_slope
    have hmul := mul_pos ht0 ht_slope
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  rcases Metric.mem_nhds_iff.mp (hmax.and hg) with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.mem_nhdsWithin_iff.mp hpos_ev with ⟨δ₂, hδ₂, hball₂⟩
  set r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := by positivity
  have hr1 : r < δ₁ := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    (by linarith)
  have hr2 : r < δ₂ := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    (by linarith)
  have hsub1 : ∀ t ∈ Icc 0 r, g t ≤ g 0 ∧ HasDerivAt g (g' t) t := fun t ht ↦ hball₁ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hr1
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hr
    (fun t ht ↦ (hsub1 t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hsub1 t ⟨ht.1.le, ht.2.le⟩).2)
  have hc_pos : 0 < g' c := hball₂ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hr2, hc.1⟩
  have hslope_nonpos : (g r - g 0) / (r - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsub1 r ⟨hr.le, le_rfl⟩).1) (by linarith)
  linarith

private lemma comparison_of_strict_quad_barrier (hkN : k ≤ N)
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsPrecompactSubdomain D Ω)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_c2 : ContDiffOn ℝ 2 v D)
    (hv_cont : ContinuousOn v (closure D))
    (hv_op : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x) ∧ kHessianOp k v x = 0)
    {ε c₀ : ℝ} (hε : 0 < ε)
    (hbdry : ∀ y ∈ frontier D, ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + c₀ ≤ v y) :
    ∀ x ∈ D, ε * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + c₀ ≤ v x := by
  intro x₀ hx₀
  by_contra! hlt
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + c₀
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ q y - v y
  have hq_c2 : ContDiff ℝ 2 q :=
    (contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ))).add contDiff_const
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hD.2.1.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩
    (hq_c2.continuous.continuousOn.sub hv_cont)
  have hφ_pos : 0 < φ xStar := lt_of_lt_of_le (sub_pos.mpr hlt) (hmax (subset_closure hx₀))
  have hxStar_D : xStar ∈ D := by
    by_contra hnotD
    exact not_lt_of_ge (sub_nonpos.mpr (hbdry xStar ⟨hxStar_cl, by rwa [hD.1.interior_eq]⟩)) hφ_pos
  have hloc : IsLocalMax φ xStar :=
    Filter.mem_of_superset (hD.1.mem_nhds hxStar_D) fun y hy ↦ hmax (subset_closure hy)
  have hq_hess : euclidHessian q xStar = ε • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    change euclidHessian (fun y ↦ ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + c₀) xStar = _
    rw [euclidHessian_add_const, euclidHessian_const_mul_half_norm_sq]
  have hφ_hess : euclidHessian φ xStar =
      ε • (1 : Matrix (Fin N) (Fin N) ℝ) - euclidHessian v xStar := by
    rw [euclidHessian_sub hD.1 hxStar_D hq_c2.contDiffOn hv_c2, hq_hess]
  have hge : ∀ w : Fin N → ℝ, ε * (w ⬝ᵥ w) ≤ w ⬝ᵥ (euclidHessian v xStar *ᵥ w) := fun w ↦ by
    let ξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
    have hline_cont : ContinuousAt (fun t : ℝ ↦ xStar + t • ξ) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hloc0 : IsLocalMax φ ((fun t : ℝ ↦ xStar + t • ξ) 0) := by
      simpa only [zero_smul, add_zero] using hloc
    have hline_max : IsLocalMax (fun t : ℝ ↦ φ (xStar + t • ξ)) 0 :=
      hloc0.comp_continuous (g := fun t : ℝ ↦ xStar + t • ξ) hline_cont
    have ⟨h1, h2⟩ := second_deriv_line_eq_quadForm hD.1 hxStar_D (hq_c2.contDiffOn.sub hv_c2) ξ
    have hle0 := second_deriv_nonpos_of_isLocalMax hline_max h1 h2
    rw [hφ_hess, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at hle0
    simpa [ξ] using sub_nonpos.mp hle0
  exact (pos_elemSymmMatrix_of_ge_smul_one hkN
    ((isKAdmissibleMatrix_iff _ _).mp (hv_op xStar hxStar_D).1).1 hε hge).ne'
    ((kHessianOp_def k v xStar).symm.trans (hv_op xStar hxStar_D).2)

/-- Every real constant is viscosity $k$-subharmonic on any $\Omega \subseteq \mathbb{R}^N$
provided $k \le N$. -/
theorem isKSubharmonicOn_const (hkN : k ≤ N) (c : ℝ) :
    IsKSubharmonicOn k Ω (fun _ ↦ (c : EReal)) := by
  refine ⟨fun _ _ ↦ EReal.coe_lt_top c, continuousOn_const.upperSemicontinuousOn,
    fun D hD v hv_c2 hv_cont hv_op hbdry x₀ hx₀ ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  have hcont_q : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (closure D) := by fun_prop
  obtain ⟨yMax, _, hmax⟩ := hD.2.1.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hcont_q
  let M : ℝ := (1 / 2 : ℝ) * ‖yMax‖ ^ 2 + 1
  have hM_le : ∀ y ∈ closure D, (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ M := fun y hy ↦ by
    have hy' : (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖yMax‖ ^ 2 := hmax hy
    dsimp only [M]; linarith
  have hgap : 0 < M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2 := by
    have hx' : (1 / 2 : ℝ) * ‖x₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖yMax‖ ^ 2 := hmax (subset_closure hx₀)
    dsimp only [M]; linarith
  let ε : ℝ := (c - v x₀) / (2 * (M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hcomp := comparison_of_strict_quad_barrier hkN hD hv_c2 hv_cont hv_op hε
    (c₀ := c - ε * M) (fun y hy ↦ by
      have hc_le : c ≤ v y := EReal.coe_le_coe_iff.mp (hbdry y hy)
      nlinarith [hM_le y (frontier_subset_closure hy)]) x₀ hx₀
  have heval : ε * ((1 / 2 : ℝ) * ‖x₀‖ ^ 2) + (c - ε * M) = (c + v x₀) / 2 := by
    calc ε * ((1 / 2 : ℝ) * ‖x₀‖ ^ 2) + (c - ε * M)
        = c - (c - v x₀) / (2 * (M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2)) *
            (M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2) := by dsimp only [ε]; ring
      _ = c - (c - v x₀) / 2 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hgap.ne']
      _ = (c + v x₀) / 2 := by ring
  linarith

/-- The quadratic function $x \mapsto \frac{1}{2}\|x\|^2$ is viscosity $k$-subharmonic on any
$\Omega \subseteq \mathbb{R}^N$ provided $k \le N$. -/
theorem isKSubharmonicOn_half_norm_sq (hkN : k ≤ N) :
    IsKSubharmonicOn k Ω
      (fun x : EuclideanSpace ℝ (Fin N) ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _,
    (EReal.continuous_coe_iff.mpr (by fun_prop)).continuousOn.upperSemicontinuousOn,
    fun D hD v hv_c2 hv_cont hv_op hbdry x₀ hx₀ ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  simpa using comparison_of_strict_quad_barrier hkN hD hv_c2 hv_cont hv_op (ε := 1) (c₀ := 0)
    one_pos (fun y hy ↦ by simpa using EReal.coe_le_coe_iff.mp (hbdry y hy)) x₀ hx₀

/-- On any nonempty set $\Omega \subseteq \mathbb{R}^N$ ($k \le N$), $0 \in \Phi^k(\Omega)$. -/
theorem zero_mem_phiKSubharmonic (hkN : k ≤ N) (hΩ : Ω.Nonempty) :
    (0 : EuclideanSpace ℝ (Fin N) → EReal) ∈ PhiKSubharmonic k Ω :=
  let ⟨x₀, hx₀⟩ := hΩ
  ⟨isKSubharmonicOn_const hkN 0, x₀, hx₀, EReal.zero_ne_bot⟩

/-- On any nonempty set $\Omega \subseteq \mathbb{R}^N$ ($k \le N$),
$x \mapsto \frac{1}{2}\|x\|^2$ belongs to $\Phi^k(\Omega)$. -/
theorem half_norm_sq_mem_phiKSubharmonic (hkN : k ≤ N) (hΩ : Ω.Nonempty) :
    (fun x : EuclideanSpace ℝ (Fin N) ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) ∈
      PhiKSubharmonic k Ω :=
  let ⟨x₀, hx₀⟩ := hΩ
  ⟨isKSubharmonicOn_half_norm_sq hkN, x₀, hx₀, EReal.coe_ne_bot _⟩

/-- On any nonempty set $\Omega \subseteq \mathbb{R}^N$, the constant $+\infty$ function is not
viscosity $k$-subharmonic on $\Omega$. -/
theorem not_isKSubharmonicOn_top (hΩ : Ω.Nonempty) :
    ¬ IsKSubharmonicOn k Ω (fun _ ↦ (⊤ : EReal)) := by
  rcases hΩ with ⟨x₀, hx₀⟩
  exact fun h ↦ (h.lt_top hx₀).ne rfl

/-- The identically $-\infty$ function never belongs to $\Phi^k(\Omega)$. -/
theorem bot_notMem_phiKSubharmonic :
    (fun _ : EuclideanSpace ℝ (Fin N) ↦ (⊥ : EReal)) ∉ PhiKSubharmonic k Ω :=
  fun ⟨_, _, _, hne⟩ ↦ hne rfl

/-- For $1 \le k \le N$ and $R > 0$, the single-spike indicator $\mathbf{1}_{\{0\}}$ is not
viscosity $k$-subharmonic on $B_R(0)$, failing comparison on $B_{R/2}(0)$ against $v \equiv 0$. -/
theorem not_isKSubharmonicOn_single_spike {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {R : ℝ}
    (hR : 0 < R) :
    ¬ IsKSubharmonicOn k (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
      (fun x ↦ if x = 0 then (1 : EReal) else 0) := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have hD : IsPrecompactSubdomain (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) :=
    ⟨Metric.isOpen_ball,
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (half_lt_self hR))⟩
  have hle := h.comparison hD (v := fun _ ↦ 0) contDiffOn_const continuousOn_const
    (fun x _ ↦ ⟨by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero_matrix k,
      kHessianOp_const hk1 0 x⟩)
    (fun y hy ↦ by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) (half_pos hR).ne', Metric.mem_sphere,
        dist_zero_right] at hy
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hy; linarith [half_pos hR]
      simp [hy0])
    (Metric.mem_ball_self (half_pos hR))
  simp only [↓reduceIte, EReal.coe_zero] at hle
  exact not_le_of_gt (show (0 : EReal) < 1 by exact_mod_cast zero_lt_one) hle

/-- Pointwise infimum of an antitone sequence of viscosity $k$-subharmonic functions on $\Omega$
remains viscosity $k$-subharmonic on $\Omega$. -/
theorem isKSubharmonicOn_iInf_of_antitone {w : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hw : ∀ m, IsKSubharmonicOn k Ω (w m))
    (hanti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, w n x ≤ w m x) :
    IsKSubharmonicOn k Ω (fun x ↦ ⨅ m, w m x) := by
  refine ⟨fun x hx ↦ (iInf_le (fun m ↦ w m x) 0).trans_lt ((hw 0).1 x hx), ?_, ?_⟩
  · intro x hx b hb
    rcases iInf_lt_iff.mp hb with ⟨m, hm⟩
    exact ((hw m).2.1 x hx b hm).mono fun y hy ↦ (iInf_le (fun n ↦ w n y) m).trans_lt hy
  · intro D hD v hv_c2 hv_cont hv_op hbdry x₀ hx₀
    have hle_eps : ∀ ε : ℝ, 0 < ε → (⨅ m, w m x₀) ≤ ((v x₀ + ε : ℝ) : EReal) := fun ε hε ↦ by
      have hex : ∀ z : frontier D, ∃ (m : ℕ) (V : Set (EuclideanSpace ℝ (Fin N))),
          IsOpen V ∧ (z : EuclideanSpace ℝ (Fin N)) ∈ V ∧
          ∀ y ∈ V ∩ closure D, w m y ≤ ((v y + ε : ℝ) : EReal) := by
        rintro ⟨z, hz⟩
        have hz_cl : z ∈ closure D := frontier_subset_closure hz
        rcases iInf_lt_iff.mp ((hbdry z hz).trans_lt
          (EReal.coe_lt_coe_iff.mpr (by linarith : v z < v z + ε / 2))) with ⟨m, hm_lt⟩
        have hev_w := ((hw m).2.1.mono hD.2.2) z hz_cl ((v z + ε / 2 : ℝ) : EReal) hm_lt
        have hev_v := (hv_cont z hz_cl).eventually (Ioi_mem_nhds (by linarith : v z - ε / 2 < v z))
        rcases mem_nhdsWithin.mp (hev_w.and hev_v) with ⟨V, hVo, hzV, hV⟩
        exact ⟨m, V, hVo, hzV, fun y hy ↦
          (hV hy).1.le.trans (EReal.coe_le_coe_iff.mpr (by linarith [(hV hy).2]))⟩
      choose mIdx V hVo hzV hV using hex
      obtain ⟨t, ht⟩ := (hD.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure)
        |>.elim_nhds_subcover' (fun z hz ↦ V ⟨z, hz⟩)
          (fun z hz ↦ (hVo ⟨z, hz⟩).mem_nhds (hzV ⟨z, hz⟩))
      let M : ℕ := t.sup mIdx
      have hbdry_M : ∀ y ∈ frontier D, w M y ≤ ((v y + ε : ℝ) : EReal) := fun y hy ↦ by
        rcases mem_iUnion₂.mp (ht hy) with ⟨z, hzt, hyVz⟩
        exact (hanti (Finset.le_sup hzt) y (hD.frontier_subset hy)).trans
          (hV z y ⟨hyVz, frontier_subset_closure hy⟩)
      exact (iInf_le (fun m ↦ w m x₀) M).trans ((hw M).comparison hD (hv_c2.add contDiffOn_const)
        (hv_cont.add continuousOn_const)
        (fun x hx ↦ by rw [euclidHessian_add_const, kHessianOp_add_const]; exact hv_op x hx)
        hbdry_M hx₀)
    by_cases hbot : (⨅ m, w m x₀) = ⊥
    · simp [hbot]
    · have htop : (⨅ m, w m x₀) < ⊤ :=
        (iInf_le (fun m ↦ w m x₀) 0).trans_lt ((hw 0).1 x₀ (hD.subset hx₀))
      lift (⨅ m, w m x₀) to ℝ using ⟨htop.ne, hbot⟩ with r
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (hle_eps ε hε))

/-- Pointwise infimum of an antitone sequence of viscosity $k$-subharmonic functions not
identically $-\infty$ belongs to $\Phi^k(\Omega)$. -/
theorem iInf_mem_phiKSubharmonic_of_antitone {w : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hw : ∀ m, IsKSubharmonicOn k Ω (w m))
    (hanti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, w n x ≤ w m x)
    (hne : ∃ x₀ ∈ Ω, (⨅ m, w m x₀) ≠ ⊥) :
    (fun x ↦ ⨅ m, w m x) ∈ PhiKSubharmonic k Ω :=
  ⟨isKSubharmonicOn_iInf_of_antitone hw hanti, hne⟩

private lemma neg_iSup_ereal {ι : Sort*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, -f i :=
  le_antisymm (le_iInf fun i ↦ EReal.neg_le_neg_iff.mpr (le_iSup f i))
    (by
      rw [← neg_neg (⨅ i, -f i), EReal.neg_le_neg_iff]
      exact iSup_le fun i ↦ by
        rw [← neg_neg (f i), EReal.neg_le_neg_iff]
        exact iInf_le (fun j ↦ -f j) i)

/-- If $(u_m)$ is nondecreasing on $\Omega$ with $-u_m$ viscosity $k$-subharmonic on $\Omega$, then
$-(x \mapsto \sup_m u_m(x))$ is viscosity $k$-subharmonic on $\Omega$. -/
theorem isKSubharmonicOn_neg_iSup_of_monotone {u : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hu : ∀ m, IsKSubharmonicOn k Ω (-u m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, u m x ≤ u n x) :
    IsKSubharmonicOn k Ω (-(fun x ↦ ⨆ m, u m x)) := by
  rw [show (-(fun x ↦ ⨆ m, u m x)) = fun x ↦ ⨅ m, (-u m) x from
    funext fun x ↦ neg_iSup_ereal fun m ↦ u m x]
  exact isKSubharmonicOn_iInf_of_antitone hu
    fun _ _ hmn x hx ↦ EReal.neg_le_neg_iff.mpr (hmono hmn x hx)

/-- If $(u_m)$ is nondecreasing on $\Omega$ with $-u_m \in \Phi^k(\Omega)$ and
$\sup_m u_m(x_0) < +\infty$ at some $x_0 \in \Omega$, then
$-(x \mapsto \sup_m u_m(x)) \in \Phi^k(\Omega)$. -/
theorem neg_iSup_mem_phiKSubharmonic_of_monotone {u : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hu : ∀ m, (-u m) ∈ PhiKSubharmonic k Ω)
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, u m x ≤ u n x)
    (hfin : ∃ x₀ ∈ Ω, (⨆ m, u m x₀) < ⊤) :
    (-(fun x ↦ ⨆ m, u m x)) ∈ PhiKSubharmonic k Ω := by
  rcases hfin with ⟨x₀, hx₀, hlt⟩
  exact ⟨isKSubharmonicOn_neg_iSup_of_monotone (fun m ↦ (hu m).1) hmono, x₀, hx₀, by
    simp [Pi.neg_apply, hlt.ne]⟩

/-- For $(u_m)$ nondecreasing on $\Omega$, $-u_m(x) \to -\sup_m u_m(x)$ at every $x \in \Omega$. -/
theorem tendsto_neg_iSup_of_monotoneOn {u : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, u m x ≤ u n x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    Tendsto (fun m ↦ -u m x) atTop (𝓝 (-(⨆ m, u m x))) := by
  rw [neg_iSup_ereal]
  exact tendsto_atTop_iInf fun _ _ hmn ↦ EReal.neg_le_neg_iff.mpr (hmono hmn x hx)

/-- On measurable $\Omega$, if $(u_m)$ is nondecreasing on $\Omega$, then $-u_m \to -\sup_m u_m$
a.e. on $\Omega$. -/
theorem ae_tendsto_neg_iSup_of_monotoneOn (hΩ : MeasurableSet Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, u m x ≤ u n x) :
    ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ -u m x) atTop (𝓝 (-(⨆ m, u m x))) :=
  (ae_restrict_iff' hΩ).mpr
    (Eventually.of_forall fun _ hx ↦ tendsto_neg_iSup_of_monotoneOn hmono hx)

/-- On measurable $\Omega$, if $(u_m)$ is nondecreasing on $\Omega$ and $\sup_m u_m < +\infty$ a.e.
on $\Omega$, then $(u_m)_{\mathbb{R}} \to (\sup_m u_m)_{\mathbb{R}}$ a.e. on $\Omega$. -/
theorem ae_tendsto_toReal_iSup_of_monotoneOn (hΩ : MeasurableSet Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, u m x ≤ u n x)
    (hfin : ∀ᵐ x ∂(volume.restrict Ω), (⨆ m, u m x) < ⊤) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun m ↦ (u m x).toReal) atTop (𝓝 (⨆ m, u m x).toReal) := by
  filter_upwards [(ae_restrict_iff' hΩ).mpr (Eventually.of_forall fun _ hx ↦ hx), hfin]
    with x hx hlt
  by_cases hbot : (⨆ m, u m x) = ⊥
  · have hall : ∀ m, (u m x).toReal = 0 := fun m ↦ by
      rw [le_bot_iff.mp ((le_iSup (fun n ↦ u n x) m).trans_eq hbot), EReal.toReal_bot]
    simp_rw [hall, hbot, EReal.toReal_bot]
    exact tendsto_const_nhds
  · exact (EReal.tendsto_toReal hlt.ne hbot).comp
      (tendsto_atTop_iSup fun _ _ hmn ↦ hmono hmn x hx)

/-- On measurable $\Omega$, if $u_0 \ge 0$ on $\Omega$ and $\sup_m u_m < +\infty$ a.e. on $\Omega$,
then $((\sup_m u_m)_{\mathbb{R}} : [-\infty, +\infty]) = \sup_m u_m$ a.e. on $\Omega$. -/
theorem ae_coe_toReal_iSup_eq_of_monotoneOn (hΩ : MeasurableSet Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EReal} (hu0 : ∀ x ∈ Ω, (0 : EReal) ≤ u 0 x)
    (hfin : ∀ᵐ x ∂(volume.restrict Ω), (⨆ m, u m x) < ⊤) :
    ∀ᵐ x ∂(volume.restrict Ω), (((⨆ m, u m x).toReal : ℝ) : EReal) = ⨆ m, u m x := by
  filter_upwards [(ae_restrict_iff' hΩ).mpr (Eventually.of_forall hu0), hfin] with x hx0 hlt
  exact EReal.coe_toReal hlt.ne fun hbot ↦
    EReal.zero_ne_bot (le_bot_iff.mp (hx0.trans ((le_iSup (fun m ↦ u m x) 0).trans_eq hbot)))

/-- On measurable $\Omega$, $-u \in \Phi^k(\Omega)$ implies $x \mapsto (u(x))_{\mathbb{R}}$ is a.e.
strongly measurable on $\Omega$. -/
theorem aestronglyMeasurable_toReal_of_neg_mem_phiKSubharmonic (hΩ : MeasurableSet Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : (-u) ∈ PhiKSubharmonic k Ω) :
    AEStronglyMeasurable (fun x ↦ (u x).toReal) (volume.restrict Ω) := by
  have hm_neg : AEMeasurable (-u) (volume.restrict Ω) :=
    aemeasurable_restrict_of_measurable_subtype hΩ
      (upperSemicontinuous_restrict_iff.mpr hu.1.2.1).measurable
  have hm_u : AEMeasurable u (volume.restrict Ω) := by
    simpa [Function.comp_def] using continuous_neg.measurable.comp_aemeasurable hm_neg
  exact hm_u.ereal_toReal.aestronglyMeasurable

end PhiKSubharmonicTheory

end TauCeti.PDE

end
