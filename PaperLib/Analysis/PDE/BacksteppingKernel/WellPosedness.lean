module

public import PaperLib.Analysis.PDE.BacksteppingKernel.Resolvent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Well-Posedness and Finite-Time Stabilization for Normalized 1D Hyperbolic PDEs

Classical $C^1([0, 1] \times [0, \infty))$ existence, uniqueness, and unit-time stabilization for
the closed-loop 1D normalized hyperbolic boundary-feedback problem under $C^1$ coefficients
$(G, F)$ and $C^1([0, 1])$ compatible initial data $w_0$:
$$
  \partial_t w(\sigma, t)
    = \partial_\sigma w(\sigma, t) + G(\sigma)\,w(0, t)
      + \int_0^\sigma F(\sigma, y)\,w(y, t)\,\mathrm{d}y,
  \qquad
  w(1, t) = \int_0^1 k(1, y)\,w(y, t)\,\mathrm{d}y,
  \qquad
  w(\sigma, 0) = w_0(\sigma).
$$

## Main declarations

* `BacksteppingKernel.IsBacksteppingCompatibleInit`: $C^1([0, 1])$ initial data $w_0$ satisfying
  the zero- and first-order compatibility conditions at $\sigma = 1$ for the transformed profile
  $\bar{w}_0 = \mathcal{T}_k w_0$.
* `BacksteppingKernel.backsteppingClassicalSol`: explicit classical closed-loop solution
  $w_{G, F, w_0}(\sigma, t) :=
  \mathcal{T}_r^{-1}\bigl((y, s) \mapsto \bar{w}_0(\min(1, y + s))\bigr)(\sigma, t)$.
* `BacksteppingKernel.contDiffOn_backsteppingClassicalSol`,
  `BacksteppingKernel.isNormalizedHyperbolicSol_backsteppingClassicalSol`,
  `BacksteppingKernel.backsteppingClassicalSol_eq_zero_of_one_le`,
  `BacksteppingKernel.existsUnique_classical_backstepping_sol`:
  global $C^1([0, 1] \times [0, \infty))$ regularity, classical closed-loop solution property,
  unit-time stabilization for $t \ge 1$, and existence and uniqueness.

## References

* Mohamed Camil Belhadjoudja, *Backstepping Control of First-Order Hyperbolic Equations in
  Arbitrary Dimensions with Non-Trapping Characteristics*, arXiv:2605.25217 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BacksteppingKernel

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Compatible Initial Data and Explicit Classical Backstepping Solution -/

section CompatibleInit

/-- Compatibility predicate for an initial datum $w_0 \colon \mathbb{R} \to \mathbb{R}$ with
respect to coefficients $(G, F)$: $w_0 \in C^1([0, 1])$ and the forward-transformed profile
$\bar{w}_0(\sigma) = w_0(\sigma) - \int_0^\sigma k_{G, F}(\sigma, y)\,w_0(y)\,\mathrm{d}y$
satisfies $\bar{w}_0(1) = 0$ and $\bar{w}_0'(1^-) = 0$ within $[0, 1]$. -/
@[expose] def IsBacksteppingCompatibleInit (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (w₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 w₀ (Icc 0 1) ∧
    w₀ 1 = ∫ y in (0 : ℝ)..1, backsteppingKernel G F (1, y) * w₀ y ∧
    derivWithin (fun σ ↦ w₀ σ - ∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * w₀ y)
      (Icc 0 1) 1 = 0

/-- Definitional equation for `IsBacksteppingCompatibleInit`. -/
theorem isBacksteppingCompatibleInit_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (w₀ : ℝ → ℝ) :
    IsBacksteppingCompatibleInit G F w₀ =
      (ContDiffOn ℝ 1 w₀ (Icc 0 1) ∧
        w₀ 1 = ∫ y in (0 : ℝ)..1, backsteppingKernel G F (1, y) * w₀ y ∧
        derivWithin (fun σ ↦ w₀ σ - ∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * w₀ y)
          (Icc 0 1) 1 = 0) := rfl

/-- Equivalence characterization for `IsBacksteppingCompatibleInit`. -/
theorem isBacksteppingCompatibleInit_iff {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ} :
    IsBacksteppingCompatibleInit G F w₀ ↔
      ContDiffOn ℝ 1 w₀ (Icc 0 1) ∧
        w₀ 1 = ∫ y in (0 : ℝ)..1, backsteppingKernel G F (1, y) * w₀ y ∧
        derivWithin (fun σ ↦ w₀ σ - ∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * w₀ y)
          (Icc 0 1) 1 = 0 := Iff.rfl

/-- Explicit classical closed-loop backstepping solution
$$
  w_{G, F, w_0}(\sigma, t) := \bigl(\mathcal{T}_r^{-1} \bar{w}\bigr)(\sigma, t),
  \qquad
  \bar{w}(\sigma, t) := (\mathcal{T}_k w_0)\bigl(\min(1, \sigma + t)\bigr).
$$ -/
@[expose] def backsteppingClassicalSol (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (w₀ : ℝ → ℝ)
    (σ t : ℝ) : ℝ :=
  backsteppingInverseTransform (backsteppingResolventKernel G F)
    (fun y s ↦ backsteppingTransform (backsteppingKernel G F) (fun u _ ↦ w₀ u)
      (min 1 (y + s)) 0) σ t

/-- Definitional equation for `backsteppingClassicalSol`. -/
theorem backsteppingClassicalSol_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (w₀ : ℝ → ℝ) :
    backsteppingClassicalSol G F w₀ = fun σ t ↦
      backsteppingInverseTransform (backsteppingResolventKernel G F)
        (fun y s ↦ backsteppingTransform (backsteppingKernel G F) (fun u _ ↦ w₀ u)
          (min 1 (y + s)) 0) σ t := rfl

/-- Pointwise evaluation formula for `backsteppingClassicalSol`. -/
theorem backsteppingClassicalSol_apply (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (w₀ : ℝ → ℝ) (σ t : ℝ) :
    backsteppingClassicalSol G F w₀ σ t =
      backsteppingInverseTransform (backsteppingResolventKernel G F)
        (fun y s ↦ backsteppingTransform (backsteppingKernel G F) (fun u _ ↦ w₀ u)
          (min 1 (y + s)) 0) σ t := rfl

end CompatibleInit

/-! ### 2. Target Profile Regularity, Derivative Helpers, and Fubini Simplification -/

section Helpers

private lemma uniqueDiffOn_backsteppingTriangle_local : UniqueDiffOn ℝ backsteppingTriangle := by
  refine uniqueDiffOn_convex (fun x hx y hy a b ha hb _ ↦ ?_) ⟨((1 / 2 : ℝ), (1 / 4 : ℝ)),
    mem_interior.mpr ⟨{p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1},
      fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩,
      (isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)), by norm_num⟩⟩
  simp only [mem_backsteppingTriangle, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩

private lemma continuous_backsteppingTriangleRetract_local :
    Continuous backsteppingTriangleRetract := by
  rw [backsteppingTriangleRetract_def]
  have hden : ∀ q : ℝ × ℝ, max 1 (max 0 q.1 + max 0 q.2) ≠ 0 :=
    fun _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hmid : Continuous fun q : ℝ × ℝ ↦
      (max 0 q.1 / max 1 (max 0 q.1 + max 0 q.2),
       max 0 q.2 / max 1 (max 0 q.1 + max 0 q.2)) :=
    (Continuous.div (by fun_prop) (by fun_prop) hden).prodMk
      (Continuous.div (by fun_prop) (by fun_prop) hden)
  exact continuous_backsteppingCharToTriangle.comp
    (hmid.comp continuous_backsteppingTriangleToChar)

private lemma intervalIntegral_tri_swap_0 {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, ∫ y in a..x, g x y) = ∫ y in a..b, ∫ x in y..b, g x y := by
  classical
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hbase : IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc a b) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  let H : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then g x y else 0
  have hHeq : H.uncurry = S.indicator (Function.uncurry g) := by
    ext ⟨x, y⟩; simp [H, S, Set.indicator_apply]
  have hswap := intervalIntegral_intervalIntegral_swap
    (hHeq ▸ hbase.indicator (isClosed_le continuous_snd continuous_fst).measurableSet)
  have hL : (∫ x in a..b, ∫ y in a..b, H x y) = ∫ x in a..b, ∫ y in a..x, g x y :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le hab] at hx
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hx.1.le,
        ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hx.2),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
      by_cases hyx : y ≤ x <;> simp [H, hyx, hy.1])
  have hR : (∫ y in a..b, ∫ x in a..b, H x y) = ∫ y in a..b, ∫ x in y..b, g x y :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ by
      rw [uIoc_of_le hab] at hy
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hy.2,
        ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hy.1.le),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_iff.2 (show volume {x : ℝ | ¬ x ≠ y} = 0 by simp)] with x hne hx
      by_cases hyx : y ≤ x
      · simp [H, hyx, lt_of_le_of_ne hyx (Ne.symm hne), hx.2]
      · simp [H, hyx, not_lt.mpr (le_of_not_ge hyx)])
  rw [← hL, ← hR, hswap]

private lemma contDiffOn_targetProfile_Icc {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    (hw₀ : ContDiffOn ℝ 1 w₀ (Icc 0 1)) :
    ContDiffOn ℝ 1
      (fun σ ↦ backsteppingTransform (backsteppingKernel G F) (fun u _ ↦ w₀ u) σ 0)
      (Icc 0 1) := by
  have hk_neg : ContDiffOn ℝ 1 (fun p ↦ -backsteppingKernel G F p) backsteppingTriangle :=
    (contDiffOn_backsteppingKernel hG hF).neg
  have hinv := contDiffOn_backsteppingInverseTransform_Icc hk_neg hw₀
  refine hinv.congr fun σ _ ↦ ?_
  rw [backsteppingTransform_apply, backsteppingInverseTransform_apply]
  have heq : (∫ y in (0 : ℝ)..σ, -backsteppingKernel G F (σ, y) * w₀ y) =
      -(∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * w₀ y) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [heq]; ring

private lemma targetExtension_c1 {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    (hw₀ : IsBacksteppingCompatibleInit G F w₀) :
    let wbar₀ : ℝ → ℝ :=
      fun σ ↦ backsteppingTransform (backsteppingKernel G F) (fun u _ ↦ w₀ u) σ 0
    let ψ : ℝ → ℝ := fun u ↦ wbar₀ (min 1 u)
    let ψ' : ℝ → ℝ := fun u ↦ if u ≤ 1 then derivWithin wbar₀ (Icc 0 1) u else 0
    ContDiffOn ℝ 1 ψ (Ici 0) ∧ ContinuousOn ψ' (Ici 0) ∧
      (∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ici 0) u) ∧
      (∀ u ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' u) u) := by
  intro wbar₀ ψ ψ'
  have hwbar_c1 : ContDiffOn ℝ 1 wbar₀ (Icc 0 1) := contDiffOn_targetProfile_Icc hG hF hw₀.1
  have hwbar_diff : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt wbar₀ (derivWithin wbar₀ (Icc 0 1) u) (Icc 0 1) u := fun u hu ↦
    ((hwbar_c1.differentiableOn (by simp) u hu).hasFDerivWithinAt.hasDerivWithinAt).congr_deriv
      ((hwbar_c1.differentiableOn (by simp) u hu).hasFDerivWithinAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one u hu)).symm
  have hwbar_dcont : ContinuousOn (fun u ↦ derivWithin wbar₀ (Icc 0 1) u) (Icc 0 1) := by
    obtain ⟨_, _, hcont'⟩ :=
      (contDiffOn_succ_iff_fderivWithin (n := 0) (uniqueDiffOn_Icc zero_lt_one)).mp hwbar_c1
    have hfd_cont : ContinuousOn (fderivWithin ℝ wbar₀ (Icc 0 1)) (Icc 0 1) :=
      contDiffOn_zero.mp hcont'
    refine (hfd_cont.clm_apply
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1))).congr fun u hu ↦ ?_
    have hhd : HasDerivWithinAt wbar₀ (fderivWithin ℝ wbar₀ (Icc 0 1) u 1) (Icc 0 1) u :=
      (hwbar_c1.differentiableOn (by simp) u hu).hasFDerivWithinAt.hasDerivWithinAt
    exact (hhd.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)).symm
  have hwbar1 : wbar₀ 1 = 0 := by
    dsimp only [wbar₀]; rw [backsteppingTransform_apply]; linarith [hw₀.2.1]
  have hwbar1' : derivWithin wbar₀ (Icc 0 1) 1 = 0 := by
    simpa [wbar₀, backsteppingTransform_apply] using hw₀.2.2
  have hIci_eq : Ici (0 : ℝ) = Icc 0 1 ∪ Ici 1 := by
    ext u; simp only [mem_Ici, mem_union, mem_Icc]; constructor <;> intro h
    · exact (le_total u 1).imp (fun h1 ↦ ⟨h, h1⟩) fun h1 ↦ h1
    · rcases h with h1 | h1
      · exact h1.1
      · exact zero_le_one.trans h1
  have hψ_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ici 0) u := fun u hu ↦ by
    have hd_left : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ (derivWithin wbar₀ (Icc 0 1) x) (Icc 0 1) x := fun x hx ↦
      (hwbar_diff x hx).congr (fun y hy ↦ by simp [ψ, min_eq_right hy.2])
        (by simp [ψ, min_eq_right hx.2])
    have hd_right : ∀ x ∈ Ici (1 : ℝ), HasDerivWithinAt ψ 0 (Ici 1) x := fun x hx ↦
      (hasDerivWithinAt_const x (Ici 1) (0 : ℝ)).congr
        (fun y hy ↦ by simp [ψ, min_eq_left (Set.mem_Ici.mp hy), hwbar1])
        (by simp [ψ, min_eq_left (Set.mem_Ici.mp hx), hwbar1])
    rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] u :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
          fun x hx ↦ ⟨hx.1, hx.2.le⟩
      simpa [ψ', hlt.le] using (hd_left u ⟨hu, hlt.le⟩).mono_of_mem_nhdsWithin hmem
    · have hun := (hd_left 1 ⟨zero_le_one, le_rfl⟩).union
        (by simpa [hwbar1'] using hd_right 1 le_rfl)
      rw [← hIci_eq] at hun
      simpa [ψ'] using hun
    · have hmem : Ici (1 : ℝ) ∈ 𝓝[Ici 0] u :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Ioi_mem_nhds hgt))
          fun x hx ↦ hx.2.le
      simpa [ψ', not_le.mpr hgt] using (hd_right u hgt.le).mono_of_mem_nhdsWithin hmem
  have hψ'_cont : ContinuousOn ψ' (Ici 0) := by
    rw [hIci_eq]
    refine ContinuousOn.union_of_isClosed
      (hwbar_dcont.congr fun u hu ↦ by simp [ψ', hu.2])
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 1)).congr fun u hu ↦ by
        by_cases h1 : u ≤ 1
        · obtain rfl : u = 1 := le_antisymm h1 (Set.mem_Ici.mp hu)
          simp [ψ', hwbar1']
        · simp [ψ', h1])
      isClosed_Icc isClosed_Ici
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Ici 0) := by
    refine contDiffOn_succ_of_fderivWithin (n := 0)
      (fun u hu ↦ (hψ_deriv u hu).differentiableWithinAt) (by simp) ?_
    rw [contDiffOn_zero]
    have heq : EqOn (fderivWithin ℝ ψ (Ici 0))
        (fun u ↦ ψ' u • ContinuousLinearMap.id ℝ ℝ) (Ici 0) := fun u hu ↦ by
      have hfd := (hψ_deriv u hu).hasFDerivWithinAt
      rw [hfd.fderivWithin (uniqueDiffOn_Ici 0 u hu)]
      ext; simp
    have hconst : ContinuousOn (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) (Ici 0) :=
      continuousOn_const
    exact (hψ'_cont.smul hconst).congr fun u hu ↦ by dsimp; exact heq hu
  have hψ_at : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' u) u := fun u hu ↦
    (hψ_deriv u (Set.mem_Ioi.mp hu).le).hasDerivAt (Ici_mem_nhds hu)
  exact ⟨hψ_c1, hψ'_cont, hψ_deriv, hψ_at⟩

private lemma partial_derivs_of_contDiffOn {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) :
    ∃ fx fy : ℝ × ℝ → ℝ, ContinuousOn fx S ∧ ContinuousOn fy S ∧ ∀ p ∈ S,
      HasFDerivWithinAt f
        (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p := by
  obtain ⟨hdiff, _, hcont⟩ := (contDiffOn_succ_iff_fderivWithin (n := 0) hS).mp hf
  have hcont' := contDiffOn_zero.mp hcont
  let fx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ f S p (1, 0)
  let fy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ f S p (0, 1)
  refine ⟨fx, fy, hcont'.clm_apply continuousOn_const, hcont'.clm_apply continuousOn_const, ?_⟩
  intro p hp
  have hlin : fderivWithin ℝ f S p =
      fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    have hv : ((v₁, v₂) : ℝ × ℝ) = v₁ • (1, 0) + v₂ • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul]; simp [fx, fy, smul_eq_mul, mul_comm]
  rw [← hlin]; exact (hdiff p hp).hasFDerivWithinAt

private lemma hasDerivAt_volterra_upper_Ioo {r rσ : ℝ × ℝ → ℝ} {wbar : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn r backsteppingTriangle)
    (hrσ_cont : ContinuousOn rσ backsteppingTriangle)
    (hrσ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc y 1,
      HasDerivWithinAt (fun σ' ↦ r (σ', y)) (rσ (σ, y)) (Icc y 1) σ)
    {σ t : ℝ} (hwbar_cont : ContinuousOn (fun y ↦ wbar y t) (Icc 0 1))
    (hσ : σ ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..s, r (s, y) * wbar y t)
      (r (σ, σ) * wbar σ t + ∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t) σ := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let S₁ : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_eq : S₁ ∪ S₂ = S := by
    ext p; simp only [S₁, S₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
      (le_total p.1 p.2).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)⟩
  let r_ext : ℝ → ℝ → ℝ := fun y s ↦ if y ≤ s then r (s, y) else r (y, y) + (s - y) * rσ (y, y)
  let rσ_ext : ℝ → ℝ → ℝ := fun y s ↦ if y ≤ s then rσ (s, y) else rσ (y, y)
  have hS_pw : ∀ {g₁ g₂ : ℝ × ℝ → ℝ}, ContinuousOn g₁ S₁ → ContinuousOn g₂ S₂ →
      (∀ p, p.1 = p.2 → g₁ p = g₂ p) →
      ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then g₁ p else g₂ p) S := by
    intro g₁ g₂ hg₁ hg₂ heq; rw [← hS_eq]
    refine ContinuousOn.union_of_isClosed
      (hg₁.congr fun p hp ↦ by simp only [S₁, mem_inter_iff, mem_ofPred_eq] at hp; simp [hp.2])
      (hg₂.congr fun p hp ↦ by
        simp only [S₂, mem_inter_iff, mem_ofPred_eq] at hp
        by_cases hle : p.1 ≤ p.2
        · simp [hle, heq p (le_antisymm hle hp.2)]
        · simp [hle])
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd))
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_snd continuous_fst))
  have hS1_tri : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) S₁ backsteppingTriangle := fun p hp ↦ by
    simp only [S₁, S, mem_inter_iff, mem_prod, mem_ofPred_eq] at hp
    exact ⟨hp.1.1.1, hp.2, hp.1.2.2⟩
  have hS2_tri : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.1)) S₂ backsteppingTriangle := fun p hp ↦ by
    simp only [S₂, S, mem_inter_iff, mem_prod] at hp; exact ⟨hp.1.1.1, le_rfl, hp.1.1.2⟩
  have hr_ext : ContinuousOn r_ext.uncurry S := hS_pw
    (hr_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hS1_tri)
    ((hr_cont.comp (continuousOn_fst.prodMk continuousOn_fst) hS2_tri).add
      ((continuousOn_snd.sub continuousOn_fst).mul
        (hrσ_cont.comp (continuousOn_fst.prodMk continuousOn_fst) hS2_tri)))
    (fun p hp ↦ by simp [hp])
  have hrσ_ext : ContinuousOn rσ_ext.uncurry S := hS_pw
    (hrσ_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hS1_tri)
    (hrσ_cont.comp (continuousOn_fst.prodMk continuousOn_fst) hS2_tri) (fun p hp ↦ by simp [hp])
  have hd_ext : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (r_ext y) (rσ_ext y s) (Icc 0 1) s := by
    intro y hy s hs
    have hd_left : ∀ u ∈ Icc (0 : ℝ) y, HasDerivWithinAt (r_ext y) (rσ (y, y)) (Icc 0 y) u :=
      fun u hu ↦ ((((hasDerivAt_id' u).sub_const y).mul_const (rσ (y, y))).const_add
        (r (y, y))).congr_deriv (one_mul _) |>.hasDerivWithinAt.congr
        (fun v hv ↦ by dsimp [r_ext]; split_ifs with hle <;> [simp [le_antisymm hv.2 hle]; rfl])
        (by dsimp [r_ext]; split_ifs with hle <;> [simp [le_antisymm hu.2 hle]; rfl])
    have hd_right : ∀ u ∈ Icc y 1, HasDerivWithinAt (r_ext y) (rσ (u, y)) (Icc y 1) u :=
      fun u hu ↦ (hrσ y hy u hu).congr (fun v hv ↦ by simp [r_ext, hv.1]) (by simp [r_ext, hu.1])
    rcases lt_trichotomy s y with hlt | heq | hgt
    · simpa [rσ_ext, not_le.mpr hlt] using (hd_left s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 1) (Iic_mem_nhds hlt))
          fun u hu ↦ ⟨hu.1.1, hu.2⟩)
    · subst heq; have hd := (hd_left s ⟨hy.1, le_rfl⟩).union (hd_right s ⟨le_rfl, hy.2⟩)
      rw [Icc_union_Icc_eq_Icc hy.1 hy.2] at hd; simpa [rσ_ext] using hd
    · simpa [rσ_ext, hgt.le] using (hd_right s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 1) (Ici_mem_nhds hgt))
          fun u hu ↦ ⟨hu.2, hu.1.2⟩)
  have hmain := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun y s ↦ r_ext y s * wbar y t) (Ft := fun y s ↦ rσ_ext y s * wbar y t)
    (hr_ext.mul (hwbar_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) hp ↦ hp.1))
    (hrσ_ext.mul (hwbar_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) hp ↦ hp.1))
    (fun y hy s hs ↦ (hd_ext y hy s hs).mul_const (wbar y t))
    ⟨le_rfl, zero_le_one⟩ ⟨hσ.1.le, hσ.2.le⟩ eventually_mem_nhdsWithin
    (hasDerivWithinAt_id σ (Icc 0 1))
  have hwithin : HasDerivWithinAt (fun s ↦ ∫ y in (0 : ℝ)..s, r (s, y) * wbar y t)
      (r (σ, σ) * wbar σ t + ∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t) (Icc 0 1) σ := by
    refine hmain.congr_deriv ?_ |>.congr (fun s hs ↦ ?_) ?_
    · simp only [r_ext, rσ_ext, le_rfl, ↓reduceIte, mul_one]; congr 1
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hσ.1.le] at hy; simp [hy.2]
    · exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hs.1] at hy; simp [r_ext, hy.2]
    · exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hσ.1.le] at hy; simp [r_ext, hy.2]
  exact hwithin.hasDerivAt (Icc_mem_nhds hσ.1 hσ.2)

private lemma hasDerivAt_integral_time_Ioo {r : ℝ × ℝ → ℝ} {wbar wbart : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn r backsteppingTriangle)
    (hwbar_cont : ContinuousOn (Function.uncurry wbar) (Icc 0 1 ×ˢ Ici 0))
    (hwbart_cont : ContinuousOn (Function.uncurry wbart) (Icc 0 1 ×ˢ Ici 0))
    (hwbar_dt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ wbar y τ) (wbart y s) (Ici 0) s)
    {σ t : ℝ} (hσ : σ ∈ Ioo 0 1) (ht : t ∈ Ioi 0) :
    HasDerivAt (fun τ ↦ ∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y τ)
      (∫ y in (0 : ℝ)..σ, r (σ, y) * wbart y t) t := by
  let re : ℝ → ℝ := fun y ↦ r (backsteppingTriangleRetract (σ, y))
  have hre_cont : Continuous re :=
    hr_cont.comp_continuous (continuous_backsteppingTriangleRetract_local.comp
      (continuous_const.prodMk continuous_id))
      fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
  have hre_eq : ∀ y ∈ Icc (0 : ℝ) σ, re y = r (σ, y) := fun y hy ↦ by
    dsimp only [re]
    rw [backsteppingTriangleRetract_of_mem ⟨hy.1, hy.2, hσ.2.le⟩]
  have hw_sub : ContinuousOn (Function.uncurry wbar) (Icc 0 1 ×ˢ Icc 0 (t + 1)) :=
    hwbar_cont.mono (Set.prod_mono Subset.rfl fun _ hτ ↦ hτ.1)
  have hwt_sub : ContinuousOn (Function.uncurry wbart) (Icc 0 1 ×ˢ Icc 0 (t + 1)) :=
    hwbart_cont.mono (Set.prod_mono Subset.rfl fun _ hτ ↦ hτ.1)
  have hre_prod : ContinuousOn (fun p : ℝ × ℝ ↦ re p.1) (Icc 0 1 ×ˢ Icc 0 (t + 1)) :=
    (hre_cont.comp continuous_fst).continuousOn
  have hd := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun y τ ↦ re y * wbar y τ) (Ft := fun y τ ↦ re y * wbart y τ)
    (hre_prod.mul hw_sub) (hre_prod.mul hwt_sub)
    (fun y hy τ hτ ↦ ((hwbar_dt y hy τ hτ.1).mono Icc_subset_Ici_self).const_mul (re y))
    ⟨le_rfl, zero_le_one⟩ ⟨ht.le, by linarith⟩
    (Eventually.of_forall fun _ ↦ ⟨hσ.1.le, hσ.2.le⟩)
    (hasDerivWithinAt_const t (Icc 0 (t + 1)) σ)
  have hd' := hd.hasDerivAt (Icc_mem_nhds ht (by linarith))
  refine (hd'.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hσ.1.le] at hy; rw [hre_eq y hy]
  · rw [mul_zero, zero_add]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hσ.1.le] at hy; rw [hre_eq y hy]

end Helpers

/-! ### 3. Main Theorems: Regularity, Classical Solution, Stabilization, and Uniqueness -/

section MainTheorems

/-- **Global $C^1$ regularity:** if $G \in C^1([0, 1])$, $F \in C^1(\mathcal{T})$, and $w_0$ is
compatible with $(G, F)$, then $w_{G, F, w_0} \in C^1([0, 1] \times [0, \infty))$. -/
theorem contDiffOn_backsteppingClassicalSol {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    (hw₀ : IsBacksteppingCompatibleInit G F w₀) :
    ContDiffOn ℝ 1 (Function.uncurry (backsteppingClassicalSol G F w₀)) (Icc 0 1 ×ˢ Ici 0) := by
  have hr_c1 : ContDiffOn ℝ 1 (backsteppingResolventKernel G F) backsteppingTriangle :=
    contDiffOn_backsteppingResolventKernel hG hF
  have hψ_c1 := (targetExtension_c1 hG hF hw₀).1
  have hsum : MapsTo (fun p : ℝ × ℝ ↦ p.1 + p.2) (Icc 0 1 ×ˢ Ici 0) (Ici 0) :=
    fun (_ : ℝ × ℝ) hp ↦ add_nonneg hp.1.1 (Set.mem_Ici.mp hp.2)
  have hwbar_c1 : ContDiffOn ℝ 1
      (Function.uncurry fun y s ↦
        backsteppingTransform (backsteppingKernel G F) (fun u _ ↦ w₀ u) (min 1 (y + s)) 0)
      (Icc 0 1 ×ˢ Ici 0) :=
    (hψ_c1.comp (contDiff_fst.add contDiff_snd).contDiffOn hsum).congr fun _ _ ↦ rfl
  exact (contDiffOn_backsteppingInverseTransform hr_c1 hwbar_c1).congr fun _ _ ↦ rfl

/-- **Classical closed-loop solution:** if $G \in C^1([0, 1])$, $F \in C^1(\mathcal{T})$, and
$w_0$ is compatible with $(G, F)$, then $w_{G, F, w_0}$ is a normalized hyperbolic solution on
$[0, 1] \times [0, \infty)$ with initial datum $w_0$ and boundary feedback
$\mathcal{B}_k(w_{G, F, w_0})$. -/
theorem isNormalizedHyperbolicSol_backsteppingClassicalSol {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {w₀ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    (hw₀ : IsBacksteppingCompatibleInit G F w₀) :
    IsNormalizedHyperbolicSol G F w₀
      (backsteppingFeedbackBdry (backsteppingKernel G F) (backsteppingClassicalSol G F w₀))
      (backsteppingClassicalSol G F w₀) := by
  let k := backsteppingKernel G F
  let r := backsteppingResolventKernel G F
  let wbar₀ : ℝ → ℝ := fun u ↦ backsteppingTransform k (fun x _ ↦ w₀ x) u 0
  let ψ : ℝ → ℝ := fun u ↦ wbar₀ (min 1 u)
  let ψ' : ℝ → ℝ := fun u ↦ if u ≤ 1 then derivWithin wbar₀ (Icc 0 1) u else 0
  let wbar : ℝ → ℝ → ℝ := fun y s ↦ ψ (y + s)
  let w : ℝ → ℝ → ℝ := backsteppingClassicalSol G F w₀
  have hsol_c1 : ContDiffOn ℝ 1 (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0) :=
    contDiffOn_backsteppingClassicalSol hG hF hw₀
  have hψ_ext := targetExtension_c1 hG hF hw₀
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Ici 0) := hψ_ext.1
  have hψ'_cont : ContinuousOn ψ' (Ici 0) := hψ_ext.2.1
  have hψ_dwithin : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ici 0) u := hψ_ext.2.2.1
  have hψ_dat : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' u) u := hψ_ext.2.2.2
  have hwbar1 : wbar₀ 1 = 0 := by
    dsimp only [wbar₀]; rw [backsteppingTransform_apply]; linarith [hw₀.2.1]
  have hwbar_cont : ContinuousOn (Function.uncurry wbar) (Icc 0 1 ×ˢ Ici 0) :=
    (hψ_c1.continuousOn.comp (continuous_fst.add continuous_snd).continuousOn
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 1 ×ˢ Ici 0) ↦
        add_nonneg hp.1.1 (Set.mem_Ici.mp hp.2)).congr fun _ _ ↦ rfl
  have hψ'_sum : ContinuousOn (Function.uncurry fun y s ↦ ψ' (y + s)) (Icc 0 1 ×ˢ Ici 0) :=
    (hψ'_cont.comp (continuous_fst.add continuous_snd).continuousOn
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 1 ×ˢ Ici 0) ↦
        add_nonneg hp.1.1 (Set.mem_Ici.mp hp.2)).congr fun _ _ ↦ rfl
  have hwbar_dt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ wbar y τ) (ψ' (y + s)) (Ici 0) s := fun y hy s hs ↦
    ((hψ_dwithin (y + s) (add_nonneg hy.1 hs)).comp s
      ((hasDerivAt_id' s).const_add y).hasDerivWithinAt
      fun τ (hτ : τ ∈ Ici 0) ↦ add_nonneg hy.1 hτ).congr_deriv (mul_one _)
  refine ⟨hsol_c1.continuousOn,
      hsol_c1.mono (Set.prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self), ?_, ?_, ?_⟩
  · intro σ hσ t ht
    have hr_c1 : ContDiffOn ℝ 1 r backsteppingTriangle :=
      contDiffOn_backsteppingResolventKernel hG hF
    obtain ⟨rσ, ry, hrσ_cont, hry_cont, hr_fd⟩ :=
      partial_derivs_of_contDiffOn uniqueDiffOn_backsteppingTriangle_local hr_c1
    have hr_dσ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc y 1,
        HasDerivWithinAt (fun s' ↦ r (s', y)) (rσ (s, y)) (Icc y 1) s := fun y hy s hs ↦ by
      simpa [Function.comp_def] using ((hr_fd (s, y) ⟨hy.1, hs.1, hs.2⟩).comp s
        ((hasDerivWithinAt_id s (Icc y 1)).prodMk (hasDerivWithinAt_const s (Icc y 1) y))
        fun s' (hs' : s' ∈ Icc y 1) ↦
          (⟨hy.1, hs'.1, hs'.2⟩ : (s', y) ∈ backsteppingTriangle)).hasDerivWithinAt
    have hr_dy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 s,
        HasDerivWithinAt (fun y' ↦ r (s, y')) (ry (s, y)) (Icc 0 s) y := fun s hs y hy ↦ by
      simpa [Function.comp_def] using ((hr_fd (s, y) ⟨hy.1, hy.2, hs.2⟩).comp y
        ((hasDerivWithinAt_const y (Icc 0 s) s).prodMk (hasDerivWithinAt_id y (Icc 0 s)))
        fun y' (hy' : y' ∈ Icc 0 s) ↦
          (⟨hy'.1, hy'.2, hs.2⟩ : (s, y') ∈ backsteppingTriangle)).hasDerivWithinAt
    have hr_goursat_cont : ∀ y ∈ Icc 0 σ,
        rσ (σ, y) + ry (σ, y) = -F σ y - ∫ τ in y..σ, F σ τ * r (τ, y) := by
      have hlhs_c : ContinuousOn (fun y ↦ rσ (σ, y) + ry (σ, y)) (Icc 0 σ) :=
        (hrσ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun (y : ℝ) (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).add
          (hry_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun (y : ℝ) (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩)
      have hrhs_c : ContinuousOn (fun y ↦ -F σ y - ∫ τ in y..σ, F σ τ * r (τ, y)) (Icc 0 σ) := by
        let Fe : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry F (backsteppingTriangleRetract p)
        let re : ℝ × ℝ → ℝ := fun p ↦ r (backsteppingTriangleRetract p)
        have hFe : Continuous Fe :=
          hF.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
            fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
        have hre : Continuous re :=
          hr_c1.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
            fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
        have hΨ : Continuous (Function.uncurry fun y τ ↦ Fe (σ, τ) * re (τ, y)) :=
          (hFe.comp (continuous_const.prodMk continuous_snd)).mul
            (hre.comp (continuous_snd.prodMk continuous_fst))
        have hint : Continuous fun y : ℝ ↦
            (∫ τ in (0 : ℝ)..σ, Fe (σ, τ) * re (τ, y)) -
              ∫ τ in (0 : ℝ)..y, Fe (σ, τ) * re (τ, y) :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ
            continuous_const).sub
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ continuous_id)
        have hFσ : ContinuousOn (fun y ↦ -F σ y) (Icc 0 σ) :=
          (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).neg
        refine hFσ.sub (hint.continuousOn.congr fun y hy ↦ ?_)
        have hc_τ : Continuous fun τ ↦ Fe (σ, τ) * re (τ, y) :=
          hΨ.comp (continuous_const.prodMk continuous_id)
        have hadj : (∫ τ in (0 : ℝ)..y, Fe (σ, τ) * re (τ, y)) +
            (∫ τ in y..σ, Fe (σ, τ) * re (τ, y)) =
            ∫ τ in (0 : ℝ)..σ, Fe (σ, τ) * re (τ, y) :=
          intervalIntegral.integral_add_adjacent_intervals
            (hc_τ.intervalIntegrable (μ := volume) 0 y)
            (hc_τ.intervalIntegrable (μ := volume) y σ)
        have heq_y : (∫ τ in y..σ, F σ τ * r (τ, y)) = ∫ τ in y..σ, Fe (σ, τ) * re (τ, y) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le hy.2] at hτ
          simp [Fe, re, backsteppingTriangleRetract_of_mem (show (σ, τ) ∈ backsteppingTriangle from
              ⟨hy.1.trans hτ.1, hτ.2, hσ.2.le⟩),
            backsteppingTriangleRetract_of_mem (show (τ, y) ∈ backsteppingTriangle from
              ⟨hy.1, hτ.1, hτ.2.trans hσ.2.le⟩)]
        dsimp only
        rw [heq_y, eq_sub_iff_add_eq', hadj]
      have h_oo : ∀ y ∈ Ioo 0 σ, rσ (σ, y) + ry (σ, y) =
          -F σ y - ∫ τ in y..σ, F σ τ * r (τ, y) := fun y hy ↦ by
        have hp_int : (σ, y) ∈ interior backsteppingTriangle :=
          mem_interior.mpr ⟨Ioo 0 1 ×ˢ Ioo 0 1 ∩ {q : ℝ × ℝ | q.2 < q.1},
            fun q hq ↦ ⟨hq.1.2.1.le, hq.2.le, hq.1.1.2.le⟩,
            (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst),
            ⟨⟨hσ, ⟨hy.1, hy.2.trans hσ.2⟩⟩, hy.2⟩⟩
        have hpde := backsteppingResolventKernel_goursat_pde hG hF hp_int
        have hd1 : HasDerivAt (fun σ' ↦ r (σ', y)) (rσ (σ, y)) σ :=
          (hr_dσ y ⟨hy.1.le, (hy.2.trans hσ.2).le⟩ σ ⟨hy.2.le, hσ.2.le⟩).hasDerivAt
            (Icc_mem_nhds hy.2 hσ.2)
        have hd2 : HasDerivAt (fun y' ↦ r (σ, y')) (ry (σ, y)) y :=
          (hr_dy σ ⟨hσ.1.le, hσ.2.le⟩ y ⟨hy.1.le, hy.2.le⟩).hasDerivAt
            (Icc_mem_nhds hy.1 hy.2)
        rw [← hd1.deriv, ← hd2.deriv]; exact hpde
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · let u : ℕ → ℝ := fun n ↦ σ / (n + 2 : ℝ)
        have hu_mem : ∀ n : ℕ, u n ∈ Ioo 0 σ := fun n ↦
          ⟨div_pos hσ.1 (by positivity),
            div_lt_self hσ.1 (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])⟩
        have hu_tend : Tendsto u atTop (𝓝[Icc 0 σ] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n ↦ ⟨(hu_mem n).1.le, (hu_mem n).2.le⟩⟩
          simpa [u] using (tendsto_const_nhds (x := σ)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        exact tendsto_nhds_unique ((hlhs_c 0 ⟨le_rfl, hσ.1.le⟩).tendsto.comp hu_tend)
          (((hrhs_c 0 ⟨le_rfl, hσ.1.le⟩).tendsto.comp hu_tend).congr
            fun n ↦ (h_oo (u n) (hu_mem n)).symm)
      · rcases eq_or_lt_of_le hy.2 with hy_eq | hyσ
        · let u : ℕ → ℝ := fun n ↦ σ - σ / (n + 2 : ℝ)
          have hu_mem : ∀ n : ℕ, u n ∈ Ioo 0 σ := fun n ↦ by
            have h1 : 0 < σ / (n + 2 : ℝ) := div_pos hσ.1 (by positivity)
            have h2 : σ / (n + 2 : ℝ) < σ :=
              div_lt_self hσ.1 (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
            exact ⟨sub_pos.mpr h2, sub_lt_self σ h1⟩
          have hu_tend : Tendsto u atTop (𝓝[Icc 0 σ] σ) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun n ↦ ⟨(hu_mem n).1.le, (hu_mem n).2.le⟩⟩
            simpa [u] using (tendsto_const_nhds (x := σ)).sub
              ((tendsto_const_nhds (x := σ)).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
          rw [hy_eq]
          exact tendsto_nhds_unique ((hlhs_c σ ⟨hσ.1.le, le_rfl⟩).tendsto.comp hu_tend)
            (((hrhs_c σ ⟨hσ.1.le, le_rfl⟩).tendsto.comp hu_tend).congr
              fun n ↦ (h_oo (u n) (hu_mem n)).symm)
        · exact h_oo y ⟨hy0, hyσ⟩
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hσ0 : 0 < σ := hσ.1
    have hwbar_dt_at : HasDerivAt (fun τ ↦ wbar σ τ) (ψ' (σ + t)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ σ + τ) 1 t := by
        simpa using (hasDerivAt_const t σ).fun_add (hasDerivAt_id' t)
      exact ((hψ_dat (σ + t) (add_pos hσ0 ht0)).comp t hlin).congr_deriv (mul_one _)
    have hwbar_dx_at : HasDerivAt (fun y ↦ wbar y t) (ψ' (σ + t)) σ := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + t) 1 σ := by
        simpa using (hasDerivAt_id' σ).fun_add (hasDerivAt_const σ t)
      exact ((hψ_dat (σ + t) (add_pos hσ0 ht0)).comp σ hlin).congr_deriv (mul_one _)
    have hint_dt_at : HasDerivAt (fun τ ↦ ∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y τ)
        (∫ y in (0 : ℝ)..σ, r (σ, y) * ψ' (y + t)) t :=
      hasDerivAt_integral_time_Ioo hr_c1.continuousOn hwbar_cont hψ'_sum hwbar_dt hσ ht
    have hint_dx_at : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..s, r (s, y) * wbar y t)
        (r (σ, σ) * wbar σ t + ∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t) σ :=
      hasDerivAt_volterra_upper_Ioo hr_c1.continuousOn hrσ_cont hr_dσ
        (hwbar_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht0.le⟩) hσ
    have hdt : deriv (fun τ ↦ w σ τ) t =
        ψ' (σ + t) + ∫ y in (0 : ℝ)..σ, r (σ, y) * ψ' (y + t) :=
      (hwbar_dt_at.add hint_dt_at).deriv
    have hdx : deriv (fun y ↦ w y t) σ =
        ψ' (σ + t) + r (σ, σ) * wbar σ t + ∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t := by
      have hsum := (hwbar_dx_at.add hint_dx_at).congr_deriv (by ring :
        ψ' (σ + t) + (r (σ, σ) * wbar σ t + ∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t) =
          ψ' (σ + t) + r (σ, σ) * wbar σ t + ∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t)
      exact hsum.deriv
    have hibp : (∫ y in (0 : ℝ)..σ, r (σ, y) * ψ' (y + t)) =
        (r (σ, σ) * wbar σ t - r (σ, 0) * wbar 0 t) -
          ∫ y in (0 : ℝ)..σ, ry (σ, y) * wbar y t := by
      have hc_prod : ContinuousOn (fun y ↦ r (σ, y) * wbar y t) (uIcc 0 σ) := by
        rw [uIcc_of_le hσ.1.le]
        exact (hr_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
          (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)
      have hc_ry : ContinuousOn (fun y ↦ ry (σ, y) * wbar y t) (Icc 0 σ) :=
        (hry_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
          (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)
      have hc_rψ : ContinuousOn (fun y ↦ r (σ, y) * ψ' (y + t)) (Icc 0 σ) :=
        (hr_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
          (hψ'_sum.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)
      have hderiv_oo : ∀ y ∈ Ioo (min (0 : ℝ) σ) (max (0 : ℝ) σ),
          HasDerivWithinAt (fun z ↦ r (σ, z) * wbar z t)
            (ry (σ, y) * wbar y t + r (σ, y) * ψ' (y + t)) (Ioi y) y := fun y hy ↦ by
        rw [min_eq_left hσ.1.le, max_eq_right hσ.1.le] at hy
        have hy0 : 0 < y := (Set.mem_Ioo.mp hy).1
        have h1 : HasDerivAt (fun z ↦ r (σ, z)) (ry (σ, y)) y :=
          (hr_dy σ ⟨hσ.1.le, hσ.2.le⟩ y ⟨hy.1.le, hy.2.le⟩).hasDerivAt
            (Icc_mem_nhds hy.1 hy.2)
        have h2 : HasDerivAt (fun z ↦ wbar z t) (ψ' (y + t)) y := by
          have hlin : HasDerivAt (fun z : ℝ ↦ z + t) 1 y := by
            simpa using (hasDerivAt_id' y).fun_add (hasDerivAt_const y t)
          exact ((hψ_dat (y + t) (add_pos hy0 ht0)).comp y hlin).congr_deriv (mul_one _)
        exact ((h1.mul h2).congr_deriv (by ring)).hasDerivWithinAt
      have hi_ry : IntervalIntegrable (fun y ↦ ry (σ, y) * wbar y t) volume 0 σ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
        exact hc_ry.integrableOn_Icc
      have hi_rψ : IntervalIntegrable (fun y ↦ r (σ, y) * ψ' (y + t)) volume 0 σ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
        exact hc_rψ.integrableOn_Icc
      have hint_sum := intervalIntegral.integral_eq_sub_of_hasDeriv_right hc_prod hderiv_oo
        (hi_ry.add hi_rψ)
      rw [intervalIntegral.integral_add hi_ry hi_rψ] at hint_sum
      linarith
    have hc_rσw : IntervalIntegrable (fun y ↦ rσ (σ, y) * wbar y t) volume 0 σ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
      exact ((hrσ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
        (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)).integrableOn_Icc
    have hc_ryw : IntervalIntegrable (fun y ↦ ry (σ, y) * wbar y t) volume 0 σ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
      exact ((hry_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
        (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)).integrableOn_Icc
    have hsub_pde : (∫ y in (0 : ℝ)..σ, rσ (σ, y) * wbar y t) +
        (∫ y in (0 : ℝ)..σ, ry (σ, y) * wbar y t) =
        -(∫ y in (0 : ℝ)..σ, F σ y * wbar y t) -
          ∫ y in (0 : ℝ)..σ, (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t := by
      rw [← intervalIntegral.integral_add hc_rσw hc_ryw]
      have hF_ext : Continuous (fun p : ℝ × ℝ ↦
          Function.uncurry F (backsteppingTriangleRetract p)) :=
        hF.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
          fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
      have hr_ext : Continuous (fun p : ℝ × ℝ ↦ r (backsteppingTriangleRetract p)) :=
        hr_c1.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
          fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
      have hc_Fw : IntervalIntegrable (fun y ↦ F σ y * wbar y t) volume 0 σ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
        exact ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
          (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)).integrableOn_Icc
      have hc_Frw : IntervalIntegrable
          (fun y ↦ (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t) volume 0 σ := by
        let Ψ : ℝ → ℝ → ℝ := fun y τ ↦
          Function.uncurry F (backsteppingTriangleRetract (σ, τ)) *
            r (backsteppingTriangleRetract (τ, y))
        have hΨ : Continuous (Function.uncurry Ψ) :=
          (hF_ext.comp (continuous_const.prodMk continuous_snd)).mul
            (hr_ext.comp (continuous_snd.prodMk continuous_fst))
        have hint : Continuous fun y : ℝ ↦
            (∫ τ in (0 : ℝ)..σ, Ψ y τ) - ∫ τ in (0 : ℝ)..y, Ψ y τ :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ
            continuous_const).sub
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ continuous_id)
        have hc_in : ContinuousOn (fun y ↦ ∫ τ in y..σ, F σ τ * r (τ, y)) (Icc 0 σ) :=
          hint.continuousOn.congr fun y hy ↦ by
            have hcτ : Continuous fun τ ↦ Ψ y τ := hΨ.comp (continuous_const.prodMk continuous_id)
            have hadj : (∫ τ in (0 : ℝ)..y, Ψ y τ) + (∫ τ in y..σ, Ψ y τ) =
                ∫ τ in (0 : ℝ)..σ, Ψ y τ :=
              intervalIntegral.integral_add_adjacent_intervals
                (hcτ.intervalIntegrable (μ := volume) 0 y)
                (hcτ.intervalIntegrable (μ := volume) y σ)
            have heq_y : (∫ τ in y..σ, F σ τ * r (τ, y)) = ∫ τ in y..σ, Ψ y τ := by
              refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
              rw [uIcc_of_le hy.2] at hτ
              simp [Ψ, backsteppingTriangleRetract_of_mem (show (σ, τ) ∈ backsteppingTriangle from
                  ⟨hy.1.trans hτ.1, hτ.2, hσ.2.le⟩),
                backsteppingTriangleRetract_of_mem (show (τ, y) ∈ backsteppingTriangle from
                  ⟨hy.1, hτ.1, hτ.2.trans hσ.2.le⟩)]
            dsimp only
            rw [heq_y, eq_sub_iff_add_eq', hadj]
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
        exact (hc_in.mul
          (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)).integrableOn_Icc
      have hcongr : (∫ y in (0 : ℝ)..σ, (rσ (σ, y) * wbar y t + ry (σ, y) * wbar y t)) =
          ∫ y in (0 : ℝ)..σ, (-(F σ y * wbar y t) - (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hσ.1.le] at hy
          have hpde := hr_goursat_cont y hy
          linear_combination hpde * wbar y t
      have hsub_i := intervalIntegral.integral_sub hc_Fw.neg hc_Frw
      have hneg : (∫ y in (0 : ℝ)..σ, -(F σ y * wbar y t)) = -∫ y in (0 : ℝ)..σ, F σ y * wbar y t :=
        intervalIntegral.integral_neg
      have hsub_eq : (∫ y in (0 : ℝ)..σ, (-(F σ y * wbar y t) -
            (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t)) =
          (-∫ y in (0 : ℝ)..σ, F σ y * wbar y t) -
            ∫ y in (0 : ℝ)..σ, (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t := by
        simpa [Pi.sub_apply, Pi.neg_apply, hneg] using hsub_i
      rw [hcongr, hsub_eq]
    have hfub : (∫ y in (0 : ℝ)..σ, (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t) =
        ∫ τ in (0 : ℝ)..σ, F σ τ * ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t := by
      let Fe : ℝ × ℝ → ℝ := fun p ↦ Function.uncurry F (backsteppingTriangleRetract p)
      let re : ℝ × ℝ → ℝ := fun p ↦ r (backsteppingTriangleRetract p)
      let we : ℝ → ℝ := fun y ↦ wbar (projIcc 0 1 zero_le_one y) t
      have hFe : Continuous Fe :=
        hF.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
          fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
      have hre : Continuous re :=
        hr_c1.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
          fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
      have hwe : Continuous we :=
        (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y (hy : y ∈ Icc 0 1) ↦ ⟨hy, ht0.le⟩).comp_continuous
          (continuous_subtypeVal.comp (continuous_projIcc (h := zero_le_one)))
          fun y ↦ (projIcc 0 1 zero_le_one y).property
      have hL : (∫ y in (0 : ℝ)..σ, (∫ τ in y..σ, F σ τ * r (τ, y)) * wbar y t) =
          ∫ y in (0 : ℝ)..σ, ∫ τ in y..σ, Fe (σ, τ) * re (τ, y) * we y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hσ.1.le] at hy
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le hy.2] at hτ
          simp [Fe, re, we, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans hσ.2.le⟩,
            backsteppingTriangleRetract_of_mem (show (σ, τ) ∈ backsteppingTriangle from
              ⟨hy.1.trans hτ.1, hτ.2, hσ.2.le⟩),
            backsteppingTriangleRetract_of_mem (show (τ, y) ∈ backsteppingTriangle from
              ⟨hy.1, hτ.1, hτ.2.trans hσ.2.le⟩)]
      have hR : (∫ τ in (0 : ℝ)..σ, ∫ y in (0 : ℝ)..τ, Fe (σ, τ) * re (τ, y) * we y) =
          ∫ τ in (0 : ℝ)..σ, F σ τ * ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hσ.1.le] at hτ
          have hcm : (∫ y in (0 : ℝ)..τ, Fe (σ, τ) * re (τ, y) * we y) =
              Fe (σ, τ) * ∫ y in (0 : ℝ)..τ, re (τ, y) * we y := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun _ _ ↦ by ring
          rw [hcm]
          have hFe_eq : Fe (σ, τ) = F σ τ := by
            simp [Fe, backsteppingTriangleRetract_of_mem (show (σ, τ) ∈ backsteppingTriangle from
              ⟨hτ.1, hτ.2, hσ.2.le⟩)]
          have hin_eq : (∫ y in (0 : ℝ)..τ, re (τ, y) * we y) =
              ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t :=
            intervalIntegral.integral_congr fun y hy ↦ by
              rw [uIcc_of_le hτ.1] at hy
              simp [re, we, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans (hτ.2.trans hσ.2.le)⟩,
                backsteppingTriangleRetract_of_mem (show (τ, y) ∈ backsteppingTriangle from
                  ⟨hy.1, hy.2, hτ.2.trans hσ.2.le⟩)]
          rw [hFe_eq, hin_eq]
      rw [hL, ← intervalIntegral_tri_swap_0
        (g := fun τ y ↦ Fe (σ, τ) * re (τ, y) * we y) (by fun_prop) hσ.1.le, hR]
    have hbdry0 : r (σ, 0) = -G σ :=
      backsteppingResolventKernel_zero_snd hG.continuousOn hF.continuousOn ⟨hσ.1.le, hσ.2.le⟩
    have hw0 : w 0 t = wbar 0 t := by
      dsimp only [w]
      rw [backsteppingClassicalSol_apply, backsteppingInverseTransform_apply,
        intervalIntegral.integral_same, add_zero]
    have hG0 : -(r (σ, 0) * wbar 0 t) = G σ * w 0 t := by
      rw [hbdry0, hw0]; ring
    have hint_Fw : (∫ y in (0 : ℝ)..σ, F σ y * w y t) =
        (∫ y in (0 : ℝ)..σ, F σ y * wbar y t) +
          ∫ τ in (0 : ℝ)..σ, F σ τ * ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t := by
      have hc1 : IntervalIntegrable (fun y ↦ F σ y * wbar y t) volume 0 σ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
        exact ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩).mul
          (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht0.le⟩)).integrableOn_Icc
      have hc2 : IntervalIntegrable
          (fun τ ↦ F σ τ * ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t) volume 0 σ := by
        let re : ℝ × ℝ → ℝ := fun p ↦ r (backsteppingTriangleRetract p)
        let we : ℝ → ℝ := fun y ↦ wbar (projIcc 0 1 zero_le_one y) t
        have hre : Continuous re :=
          hr_c1.continuousOn.comp_continuous continuous_backsteppingTriangleRetract_local
            fun _ ↦ mapsTo_backsteppingTriangleRetract (mem_univ _)
        have hwe : Continuous we :=
          (hwbar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun y (hy : y ∈ Icc 0 1) ↦ ⟨hy, ht0.le⟩).comp_continuous
            (continuous_subtypeVal.comp (continuous_projIcc (h := zero_le_one)))
            fun y ↦ (projIcc 0 1 zero_le_one y).property
        have hint : Continuous fun τ : ℝ ↦ ∫ y in (0 : ℝ)..τ, re (τ, y) * we y :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
            ((hre.comp (continuous_fst.prodMk continuous_snd)).mul (hwe.comp continuous_snd))
            continuous_id
        have hc_in : ContinuousOn (fun τ ↦ ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t) (Icc 0 σ) :=
          hint.continuousOn.congr fun τ hτ ↦ intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le hτ.1] at hy
            simp [re, we, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans (hτ.2.trans hσ.2.le)⟩,
              backsteppingTriangleRetract_of_mem (show (τ, y) ∈ backsteppingTriangle from
                ⟨hy.1, hy.2, hτ.2.trans hσ.2.le⟩)]
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1.le]
        exact ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ (hτ : τ ∈ Icc 0 σ) ↦ ⟨hτ.1, hτ.2, hσ.2.le⟩).mul hc_in).integrableOn_Icc
      rw [← intervalIntegral.integral_add hc1 hc2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      change F σ τ * (wbar τ t + ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t) =
        F σ τ * wbar τ t + F σ τ * ∫ y in (0 : ℝ)..τ, r (τ, y) * wbar y t
      ring
    change deriv (fun τ ↦ w σ τ) t =
      deriv (fun y ↦ w y t) σ + G σ * w 0 t + ∫ y in (0 : ℝ)..σ, F σ y * w y t
    linarith [hdt, hdx, hibp, hsub_pde, hfub, hG0, hint_Fw]
  · intro t ht
    have hv : ContinuousOn (fun y ↦ wbar y t) (Icc 0 1) :=
      hwbar_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩
    have hinv := backsteppingTransform_backsteppingInverseTransform hG.continuousOn hF.continuousOn
      hv ⟨zero_le_one, le_rfl⟩
    have hwbar1t : wbar 1 t = 0 := by
      dsimp only [wbar, ψ]; rw [min_eq_left (by linarith [Set.mem_Ici.mp ht])]; exact hwbar1
    rw [hwbar1t] at hinv
    have hweq : ∀ s, w s t = backsteppingInverseTransform r wbar s t := fun _ ↦ rfl
    have hw1t : w 1 t - ∫ y in (0 : ℝ)..1, k (1, y) * w y t = 0 := by
      change backsteppingTransform k w 1 t = 0
      simpa only [backsteppingTransform_apply, hweq, k, r] using hinv
    rw [backsteppingFeedbackBdry_apply]; linarith
  · intro σ hσ
    have hv : ContinuousOn (fun y ↦ w₀ y) (Icc 0 1) := hw₀.1.continuousOn
    have hinv := backsteppingInverseTransform_backsteppingTransform hG.continuousOn hF.continuousOn
      (v := fun y _ ↦ w₀ y) (t := 0) hv hσ
    have heq_wbar : (∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y 0) =
        ∫ y in (0 : ℝ)..σ, r (σ, y) *
          backsteppingTransform k (fun u _ ↦ w₀ u) y 0 :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hσ.1] at hy
        dsimp only [wbar, ψ, wbar₀]
        rw [add_zero, min_eq_right (hy.2.trans hσ.2)]
    have hmin_σ : min 1 (σ + 0) = σ := by rw [add_zero, min_eq_right hσ.2]
    change wbar σ 0 + ∫ y in (0 : ℝ)..σ, r (σ, y) * wbar y 0 = w₀ σ
    have hwbar_σ : wbar σ 0 = backsteppingTransform k (fun u _ ↦ w₀ u) σ 0 := by
      dsimp only [wbar, ψ, wbar₀]; rw [hmin_σ]
    rw [hwbar_σ, heq_wbar]
    simpa only [backsteppingInverseTransform_apply, r, k] using hinv

/-- **Unit-time stabilization:** under $G \in C^1([0, 1])$, $F \in C^1(\mathcal{T})$, and
compatible initial data $w_0$, the classical backstepping solution vanishes identically on
$[0, 1] \times [1, \infty)$. -/
theorem backsteppingClassicalSol_eq_zero_of_one_le {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    (hw₀ : IsBacksteppingCompatibleInit G F w₀)
    {σ t : ℝ} (hσ : σ ∈ Icc 0 1) (ht : 1 ≤ t) :
    backsteppingClassicalSol G F w₀ σ t = 0 :=
  finiteTimeStabilization_of_isNormalizedHyperbolicSol hG.continuousOn hF.continuousOn
    (isNormalizedHyperbolicSol_backsteppingClassicalSol hG hF hw₀) hσ ht

/-- **Existence and uniqueness:** under $G \in C^1([0, 1])$, $F \in C^1(\mathcal{T})$, and
compatible initial data $w_0$, there exists a unique $C^1([0, 1] \times [0, \infty))$ closed-loop
normalized hyperbolic solution on $[0, 1] \times [0, \infty)$ with initial datum $w_0$ and boundary
feedback $\mathcal{B}_k(w)$, and any normalized hyperbolic solution with the same initial datum and
feedback coincides with $w_{G, F, w_0}$ on $[0, 1] \times [0, \infty)$. -/
theorem existsUnique_classical_backstepping_sol {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc 0 1))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) backsteppingTriangle)
    (hw₀ : IsBacksteppingCompatibleInit G F w₀) :
    ∃ w : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0) ∧
      IsNormalizedHyperbolicSol G F w₀ (backsteppingFeedbackBdry (backsteppingKernel G F) w) w ∧
      (∀ v : ℝ → ℝ → ℝ,
        IsNormalizedHyperbolicSol G F w₀
          (backsteppingFeedbackBdry (backsteppingKernel G F) v) v →
        EqOn (Function.uncurry v) (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0)) :=
  ⟨backsteppingClassicalSol G F w₀, contDiffOn_backsteppingClassicalSol hG hF hw₀,
    isNormalizedHyperbolicSol_backsteppingClassicalSol hG hF hw₀,
    fun _ hv ↦ isNormalizedHyperbolicSol_eqOn_of_eqOn hG.continuousOn hF.continuousOn hv
      (isNormalizedHyperbolicSol_backsteppingClassicalSol hG hF hw₀) fun _ _ ↦ rfl⟩

end MainTheorems
end BacksteppingKernel
