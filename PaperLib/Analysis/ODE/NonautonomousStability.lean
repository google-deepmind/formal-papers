/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Nonautonomous ODE Regularity, Carathéodory Solutions, Piecewise Lyapunov FTC, and Stability

Nonautonomous ODE and Lyapunov stability infrastructure on real normed and Banach spaces:
piecewise-in-time and locally-Lipschitz-in-state vector fields, Carathéodory–integral solutions
with Grönwall uniqueness and closed-ball trapped global existence, positive-definite functions,
the piecewise-in-time Lyapunov Fundamental Theorem of Calculus, and classical nonautonomous
Lyapunov uniform stability with scalar witnesses.

## Main declarations

* `ODE.IsPiecewiseContinuousInTime`, `ODE.IsPiecewiseContinuousScalar`,
  `ODE.isPiecewiseContinuousScalar_floor_parity`, `ODE.IsLocallyLipschitzInState`,
  `ODE.IsLocallyLipschitzInState.of_contDiffOn`,
  `ODE.IsLocallyLipschitzInState.exists_lipschitzOnWith_of_isCompact_convex`.
* `ODE.IsNonautLocalSol`, `ODE.IsNonautGlobalSol`, `ODE.IsNonautLocalSol.restrict`,
  `ODE.IsNonautGlobalSol.restart`, `ODE.isNonautLocalSol_of_hasDerivWithinAt`,
  `ODE.isNonautLocalSol_of_hasDerivAt`, `ODE.IsNonautLocalSol.hasDerivAt_off_jumps`,
  `ODE.IsNonautLocalSol.eqOn`, `ODE.IsNonautGlobalSol.eqOn`,
  `ODE.exists_isNonautGlobalSol_of_trapped_closedBall`.
* `ODE.IsPositiveDefiniteOn`, `ODE.IsPositiveDefiniteOn.exists_pos_le_on_shell`,
  `ODE.lyapunovDeriv`, `ODE.continuousOn_lyapunovDeriv`, `ODE.lyapunov_sub_eq_intervalIntegral`.
* `ODE.IsNonautUniformlyStable`, `ODE.IsNonautUniformlyAsymptoticallyStable`,
  `ODE.IsNonautGloballyUniformlyAsymptoticallyStable`,
  `ODE.IsNonautGloballyUniformlyAsymptoticallyStable.isNonautUniformlyAsymptoticallyStable`,
  `ODE.isNonautUniformlyStable_of_lyapunovDeriv_nonpos`,
  `ODE.isNonautGloballyUniformlyAsymptoticallyStable_neg`, `ODE.not_isNonautUniformlyStable_id`.

## References

* Majid Akbarian, *Beyond the stability*, arXiv:2507.04718 (2025) (source licensed under CC BY 4.0).
-/
public section
open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace ODE
private lemma aestronglyMeasurable_of_sdiff_finset {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {a b : ℝ} {S : Finset ℝ} (hcont : ContinuousOn g (Icc a b \ S)) :
    AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
  have hm : AEStronglyMeasurable g (volume.restrict (Icc a b \ S)) :=
    hcont.aestronglyMeasurable (measurableSet_Icc.diff S.measurableSet)
  rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self (S.finite_toSet.measure_zero volume))]
    at hm

private lemma lt_of_forall_lt_of_le_on_Icc {u : ℝ → ℝ} {t₀ T r : ℝ}
    (hcont : ContinuousOn u (Icc t₀ T)) (hu₀ : u t₀ < r)
    (htrap : ∀ ts ∈ Icc t₀ T, (∀ t ∈ Icc t₀ ts, u t ≤ r) → u ts < r) :
    ∀ t ∈ Icc t₀ T, u t < r := fun t ht ↦ by
  by_contra hge; let B : Set ℝ := Icc t₀ T ∩ u ⁻¹' Ici r
  have hB_bdd : BddBelow B := ⟨t₀, fun _ hs ↦ hs.1.1⟩; let ts : ℝ := sInf B
  have hts : ts ∈ B := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨t, ht, not_lt.mp hge⟩ hB_bdd
  have hlt_ts : ∀ τ ∈ Ico t₀ ts, u τ < r := fun τ hτ ↦ lt_of_not_ge fun hge_τ ↦
    notMem_of_lt_csInf hτ.2 hB_bdd ⟨⟨hτ.1, hτ.2.le.trans hts.1.2⟩, hge_τ⟩
  refine not_lt_of_ge hts.2 (htrap ts hts.1 fun τ hτ ↦ hτ.2.eq_or_lt.elim (fun h_eq ↦ ?_)
    fun hlt ↦ (hlt_ts τ ⟨hτ.1, hlt⟩).le)
  subst h_eq; have hmem : Ico t₀ ts ∈ 𝓝[<] ts := mem_of_superset
    (Ioo_mem_nhdsLT (hts.1.1.lt_of_ne fun heq ↦ not_lt_of_ge (heq ▸ hts.2) hu₀))
    fun s hs ↦ ⟨hs.1.le, hs.2⟩
  exact le_of_tendsto ((hcont ts hts.1).mono_left (nhdsWithin_le_iff.mpr
    (mem_of_superset hmem fun s hs ↦ ⟨hs.1, hs.2.le.trans hts.1.2⟩)))
    (eventually_of_mem hmem fun s hs ↦ (hlt_ts s hs).le)

/-! ### 1. Piecewise-in-Time and Locally-Lipschitz-in-State Regularity -/

section PiecewiseContinuous
variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field `f : ℝ → E → E` is **piecewise continuous in time** on `D : Set E` if on every
`[a, b] ⊆ [0, ∞)` there is a finite jump set `S : Finset ℝ` off which `t ↦ f t x` is continuous
and with finite one-sided limits on `[a, b]` for every `x ∈ D`. -/
def IsPiecewiseContinuousInTime (f : ℝ → E → E) (D : Set E) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → ∃ S : Finset ℝ, ∀ x ∈ D, ContinuousOn (fun t ↦ f t x) (Icc a b \ S) ∧
    (∀ s ∈ Ico a b, ∃ y : E, Tendsto (fun t ↦ f t x) (𝓝[>] s) (𝓝 y)) ∧
    (∀ s ∈ Ioc a b, ∃ y : E, Tendsto (fun t ↦ f t x) (𝓝[<] s) (𝓝 y))

theorem isPiecewiseContinuousInTime_def (f : ℝ → E → E) (D : Set E) :
    IsPiecewiseContinuousInTime f D = (∀ a b, 0 ≤ a → a ≤ b → ∃ S : Finset ℝ, ∀ x ∈ D,
      ContinuousOn (fun t ↦ f t x) (Icc a b \ S) ∧
      (∀ s ∈ Ico a b, ∃ y : E, Tendsto (fun t ↦ f t x) (𝓝[>] s) (𝓝 y)) ∧
      (∀ s ∈ Ioc a b, ∃ y : E, Tendsto (fun t ↦ f t x) (𝓝[<] s) (𝓝 y))) := by rfl

@[simp, grind =] theorem isPiecewiseContinuousInTime_iff {f : ℝ → E → E} {D : Set E} :
    IsPiecewiseContinuousInTime f D ↔ ∀ a b, 0 ≤ a → a ≤ b → ∃ S : Finset ℝ, ∀ x ∈ D,
      ContinuousOn (fun t ↦ f t x) (Icc a b \ S) ∧
      (∀ s ∈ Ico a b, ∃ y : E, Tendsto (fun t ↦ f t x) (𝓝[>] s) (𝓝 y)) ∧
      (∀ s ∈ Ioc a b, ∃ y : E, Tendsto (fun t ↦ f t x) (𝓝[<] s) (𝓝 y)) := by rfl

/-- Domain monotonicity of `ODE.IsPiecewiseContinuousInTime`. -/
theorem IsPiecewiseContinuousInTime.mono {f : ℝ → E → E} {D₁ D₂ : Set E}
    (hf : IsPiecewiseContinuousInTime f D₂) (hD : D₁ ⊆ D₂) : IsPiecewiseContinuousInTime f D₁ :=
  fun a b ha hab ↦ let ⟨S, hS⟩ := hf a b ha hab; ⟨S, fun x hx ↦ hS x (hD hx)⟩

/-- Joint continuity on `[0, ∞) × D` implies `ODE.IsPiecewiseContinuousInTime` (with `S = ∅`). -/
theorem IsPiecewiseContinuousInTime.of_continuousOn {f : ℝ → E → E} {D : Set E}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ D)) :
    IsPiecewiseContinuousInTime f D := fun a b ha _ ↦ ⟨∅, fun x hx ↦ by
  have hcont := hf.comp (continuousOn_id.prodMk continuousOn_const) fun t (ht : t ∈ Icc a b) ↦
    (⟨ha.trans ht.1, hx⟩ : (t, x) ∈ Ici 0 ×ˢ D)
  exact ⟨by simpa [Function.comp_def] using hcont,
    fun s hs ↦ ⟨f s x, (hcont s ⟨hs.1, hs.2.le⟩).mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hs.2) fun t ht ↦ ⟨hs.1.trans ht.1.le, ht.2.le⟩))⟩,
    fun s hs ↦ ⟨f s x, (hcont s ⟨hs.1.le, hs.2⟩).mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hs.1) fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hs.2⟩))⟩⟩⟩

/-- Sum closure of `ODE.IsPiecewiseContinuousInTime`. -/
theorem IsPiecewiseContinuousInTime.add {f g : ℝ → E → E} {D : Set E}
    (hf : IsPiecewiseContinuousInTime f D) (hg : IsPiecewiseContinuousInTime g D) :
    IsPiecewiseContinuousInTime (fun t x ↦ f t x + g t x) D := fun a b ha hab ↦ by
  classical obtain ⟨S₁, hS₁⟩ := hf a b ha hab; obtain ⟨S₂, hS₂⟩ := hg a b ha hab
  refine ⟨S₁ ∪ S₂, fun x hx ↦ ?_⟩
  obtain ⟨hc₁, hr₁, hl₁⟩ := hS₁ x hx; obtain ⟨hc₂, hr₂, hl₂⟩ := hS₂ x hx
  exact ⟨(hc₁.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))).add
    (hc₂.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right))),
    fun s hs ↦ let ⟨y₁, hy₁⟩ := hr₁ s hs; let ⟨y₂, hy₂⟩ := hr₂ s hs; ⟨y₁ + y₂, hy₁.add hy₂⟩,
    fun s hs ↦ let ⟨y₁, hy₁⟩ := hl₁ s hs; let ⟨y₂, hy₂⟩ := hl₂ s hs; ⟨y₁ + y₂, hy₁.add hy₂⟩⟩

/-- Negation closure of `ODE.IsPiecewiseContinuousInTime`. -/
theorem IsPiecewiseContinuousInTime.neg {f : ℝ → E → E} {D : Set E}
    (hf : IsPiecewiseContinuousInTime f D) :
    IsPiecewiseContinuousInTime (fun t x ↦ -f t x) D := fun a b ha hab ↦
  let ⟨S, hS⟩ := hf a b ha hab; ⟨S, fun x hx ↦ let ⟨hc, hr, hl⟩ := hS x hx
    ⟨hc.neg, fun s hs ↦ let ⟨y, hy⟩ := hr s hs; ⟨-y, hy.neg⟩,
      fun s hs ↦ let ⟨y, hy⟩ := hl s hs; ⟨-y, hy.neg⟩⟩⟩

private lemma integrableOn_of_piecewiseContinuous {g : ℝ → E} {a b : ℝ} {S : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b \ S))
    (hr : ∀ s ∈ Ico a b, ∃ y : E, Tendsto g (𝓝[>] s) (𝓝 y))
    (hl : ∀ s ∈ Ioc a b, ∃ y : E, Tendsto g (𝓝[<] s) (𝓝 y)) : IntegrableOn g (Icc a b) := by
  have h1 {s : ℝ} {T : Set ℝ} (h : (∀ t ∈ Icc a b, t ∉ T) ∨ ∃ y : E, Tendsto g (𝓝[T] s) (𝓝 y)) :
      ∃ δ > 0, ∃ M : ℝ, ∀ t ∈ Icc a b ∩ (ball s δ ∩ T), ‖g t‖ ≤ M :=
    h.elim (fun he ↦ ⟨1, zero_lt_one, 0, fun t ⟨htI, _, htT⟩ ↦ False.elim (he t htI htT)⟩)
      fun ⟨y, hy⟩ ↦ let ⟨δ, hδ, hsub⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hy.norm (Iio_mem_nhds (lt_add_one ‖y‖)))
        ⟨δ, hδ, ‖y‖ + 1, fun _ ⟨_, htb⟩ ↦ le_of_lt (hsub htb)⟩
  have hloc : ∀ s ∈ Icc a b, ∃ δ > 0, ∃ M : ℝ, ∀ t ∈ Icc a b ∩ ball s δ, ‖g t‖ ≤ M := fun s hs ↦ by
    obtain ⟨δ₁, hδ₁, M₁, hM₁⟩ := h1 (s := s) (T := Ioi s) (hs.2.eq_or_lt.elim
      (fun hsb ↦ Or.inl fun _ ht hst ↦ not_lt.mpr ht.2 (hsb ▸ hst))
      fun hsb ↦ Or.inr (hr s ⟨hs.1, hsb⟩))
    obtain ⟨δ₂, hδ₂, M₂, hM₂⟩ := h1 (s := s) (T := Iio s) (hs.1.eq_or_lt.elim
      (fun has ↦ Or.inl fun _ ht hts ↦ not_lt.mpr ht.1 (has ▸ hts))
      fun has ↦ Or.inr (hl s ⟨has, hs.2⟩))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max ‖g s‖ (max M₁ M₂), fun t ⟨htI, htb⟩ ↦ ?_⟩
    rcases lt_trichotomy t s with hts | rfl | hst
    · exact (hM₂ t ⟨htI, ball_subset_ball (min_le_right _ _) htb, hts⟩).trans
        ((le_max_right M₁ M₂).trans (le_max_right _ _))
    · exact le_max_left _ _
    · exact (hM₁ t ⟨htI, ball_subset_ball (min_le_left _ _) htb, hst⟩).trans
        ((le_max_left M₁ M₂).trans (le_max_right _ _))
  choose δ hδ M hM using fun s : Icc a b ↦ hloc s.val s.property
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun s : Icc a b ↦ ball s.val (δ s))
    (fun _ ↦ isOpen_ball) fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hδ ⟨t, ht⟩)⟩
  have hFne : F.Nonempty := let ⟨s, hsF, _⟩ := mem_iUnion₂.mp (hF (left_mem_Icc.mpr hab)); ⟨s, hsF⟩
  let gBnd : Icc a b → ℝ := fun s ↦ max (M s) 0
  refine (integrableOn_const (C := F.sup' hFne gBnd) (hs := by simp)).mono'
    (aestronglyMeasurable_of_sdiff_finset hcont) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF ht)
  exact (hM s t ⟨ht, hts⟩).trans ((le_max_left (M s) 0).trans (Finset.le_sup' gBnd hsF))

/-- A scalar signal `s : ℝ → ℝ` is **piecewise continuous** on `[0, ∞)` if on every
`[a, b] ⊆ [0, ∞)` it is continuous off a finite set and admits finite one-sided limits. -/
def IsPiecewiseContinuousScalar (s : ℝ → ℝ) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → ∃ S : Finset ℝ, ContinuousOn s (Icc a b \ S) ∧
    (∀ r ∈ Ico a b, ∃ y, Tendsto s (𝓝[>] r) (𝓝 y)) ∧ (∀ r ∈ Ioc a b, ∃ y, Tendsto s (𝓝[<] r) (𝓝 y))

theorem isPiecewiseContinuousScalar_def (s : ℝ → ℝ) :
    IsPiecewiseContinuousScalar s = (∀ a b, 0 ≤ a → a ≤ b → ∃ S : Finset ℝ,
      ContinuousOn s (Icc a b \ S) ∧ (∀ r ∈ Ico a b, ∃ y, Tendsto s (𝓝[>] r) (𝓝 y)) ∧
      (∀ r ∈ Ioc a b, ∃ y, Tendsto s (𝓝[<] r) (𝓝 y))) := by rfl

@[simp, grind =] theorem isPiecewiseContinuousScalar_iff {s : ℝ → ℝ} :
    IsPiecewiseContinuousScalar s ↔ ∀ a b, 0 ≤ a → a ≤ b → ∃ S : Finset ℝ,
      ContinuousOn s (Icc a b \ S) ∧ (∀ r ∈ Ico a b, ∃ y, Tendsto s (𝓝[>] r) (𝓝 y)) ∧
      (∀ r ∈ Ioc a b, ∃ y, Tendsto s (𝓝[<] r) (𝓝 y)) := by rfl

/-- Scalar-modulation constructor for `ODE.IsPiecewiseContinuousInTime`. -/
theorem IsPiecewiseContinuousScalar.smul_state [NormedSpace ℝ E] {s : ℝ → ℝ}
    (hs : IsPiecewiseContinuousScalar s) (g : E → E) (D : Set E) :
    IsPiecewiseContinuousInTime (fun t x ↦ s t • g x) D := fun a b ha hab ↦
  let ⟨S, hc, hr, hl⟩ := hs a b ha hab; ⟨S, fun x _ ↦ ⟨hc.smul continuousOn_const,
    fun r hrm ↦ let ⟨y, hy⟩ := hr r hrm; ⟨y • g x, hy.smul_const (g x)⟩,
    fun r hrm ↦ let ⟨y, hy⟩ := hl r hrm; ⟨y • g x, hy.smul_const (g x)⟩⟩⟩

private lemma floor_mul_eq_of_mem_Ioo_div {c u : ℝ} (hc : 0 < c) (k : ℤ)
    (hu : u ∈ Ioo ((k : ℝ) / c) (((k : ℝ) + 1) / c)) : Int.floor (c * u) = k :=
  Int.floor_eq_iff.mpr ⟨by linarith [(div_lt_iff₀ hc).mp hu.1, mul_comm u c],
    by linarith [(lt_div_iff₀ hc).mp hu.2, mul_comm u c]⟩

/-- Square-wave parity step function `t ↦ if ⌊c * t⌋ % 2 = 0 then 1 else -1` (`c > 0`) is piecewise
continuous on `[0, ∞)` with jump set `(Finset.Icc ⌊c * a⌋ ⌈c * b⌉).image (fun k : ℤ ↦ k / c)`. -/
theorem isPiecewiseContinuousScalar_floor_parity {c : ℝ} (hc : 0 < c) :
    IsPiecewiseContinuousScalar (fun t ↦ if Int.floor (c * t) % 2 = 0 then (1 : ℝ) else -1) := by
  classical
  set s : ℝ → ℝ := fun t ↦ if Int.floor (c * t) % 2 = 0 then (1 : ℝ) else -1; intro a b _ _
  refine ⟨(Finset.Icc ⌊c * a⌋ ⌈c * b⌉).image fun k : ℤ ↦ (k : ℝ) / c,
    fun t ht ↦ ?_, fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · have hlt : (⌊c * t⌋ : ℝ) < c * t := (Int.floor_le (c * t)).lt_of_ne fun heq ↦ ht.2 <|
      Finset.mem_image.mpr ⟨⌊c * t⌋, Finset.mem_Icc.mpr
        ⟨Int.floor_mono (mul_le_mul_of_nonneg_left ht.1.1 hc.le), Int.cast_le.mp
          ((Int.floor_le (c * t)).trans
            ((mul_le_mul_of_nonneg_left ht.1.2 hc.le).trans (Int.le_ceil _)))⟩,
        by rw [heq, mul_div_cancel_left₀ t hc.ne']⟩; let k : ℤ := ⌊c * t⌋
    have hlo : (k : ℝ) / c < t := (div_lt_iff₀ hc).mpr (by linarith [mul_comm t c])
    have hhi : t < ((k : ℝ) + 1) / c :=
      (lt_div_iff₀ hc).mpr (by linarith [Int.lt_floor_add_one (c * t), mul_comm t c])
    have hev : (fun _ : ℝ ↦ if k % 2 = 0 then (1 : ℝ) else -1) =ᶠ[𝓝 t] s := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
      simp only [s, floor_mul_eq_of_mem_Ioo_div hc k hu]
    exact (continuousAt_const.congr hev).continuousWithinAt
  · let k : ℤ := ⌊c * r⌋; have hhi : r < ((k : ℝ) + 1) / c :=
      (lt_div_iff₀ hc).mpr (by linarith [Int.lt_floor_add_one (c * r), mul_comm r c])
    refine ⟨if k % 2 = 0 then 1 else -1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hhi] with u hu; have hlo : (k : ℝ) / c < u :=
      lt_of_le_of_lt ((div_le_iff₀ hc).mpr (by linarith [Int.floor_le (c * r), mul_comm r c])) hu.1
    simp only [s, floor_mul_eq_of_mem_Ioo_div hc k ⟨hlo, hu.2⟩]
  · let k : ℤ := ⌊c * r⌋
    obtain ⟨m, r₀, hr₀, hm⟩ : ∃ m : ℤ, ∃ r₀ < r, ∀ u ∈ Ioo r₀ r, Int.floor (c * u) = m :=
      (Int.floor_le (c * r)).eq_or_lt.elim (fun heq ↦ ⟨k - 1, ((k - 1 : ℤ) : ℝ) / c,
        (div_lt_iff₀ hc).mpr (by push_cast; linarith [heq, mul_comm r c]), fun u hu ↦
        floor_mul_eq_of_mem_Ioo_div hc (k - 1) ⟨hu.1, by convert hu.2 using 2; push_cast; rw [
          sub_add_cancel, heq, mul_div_cancel_left₀ r hc.ne']⟩⟩)
        fun hlt ↦ ⟨k, (k : ℝ) / c, (div_lt_iff₀ hc).mpr (by linarith [mul_comm r c]), fun u hu ↦
          floor_mul_eq_of_mem_Ioo_div hc k ⟨hu.1, hu.2.trans
            ((lt_div_iff₀ hc).mpr (by linarith [Int.lt_floor_add_one (c * r), mul_comm r c]))⟩⟩
    refine ⟨if m % 2 = 0 then 1 else -1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hr₀] with u hu; simp only [s, hm u hu]
end PiecewiseContinuous
section LocallyLipschitzState
variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field `f : ℝ → E → E` is **locally Lipschitz in state** on `D : Set E` if for every
`b ≥ 0` and `x ∈ D` there exist `r > 0` and `K : ℝ≥0` with `LipschitzOnWith K (f t) (ball x r ∩ D)`
for all `t ∈ [0, b]`. -/
def IsLocallyLipschitzInState (f : ℝ → E → E) (D : Set E) : Prop :=
  ∀ b ≥ 0, ∀ x ∈ D, ∃ r > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 b, LipschitzOnWith K (f t) (ball x r ∩ D)

theorem isLocallyLipschitzInState_def (f : ℝ → E → E) (D : Set E) :
    IsLocallyLipschitzInState f D = (∀ b ≥ 0, ∀ x ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc 0 b, LipschitzOnWith K (f t) (ball x r ∩ D)) := by rfl

@[simp, grind =] theorem isLocallyLipschitzInState_iff {f : ℝ → E → E} {D : Set E} :
    IsLocallyLipschitzInState f D ↔ ∀ b ≥ 0, ∀ x ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc 0 b, LipschitzOnWith K (f t) (ball x r ∩ D) := by rfl

/-- Domain monotonicity of `ODE.IsLocallyLipschitzInState`. -/
theorem IsLocallyLipschitzInState.mono {f : ℝ → E → E} {D₁ D₂ : Set E}
    (hf : IsLocallyLipschitzInState f D₂) (hD : D₁ ⊆ D₂) : IsLocallyLipschitzInState f D₁ :=
  fun b hb x hx ↦ let ⟨r, hr, K, hK⟩ := hf b hb x (hD hx)
    ⟨r, hr, K, fun t ht ↦ (hK t ht).mono (inter_subset_inter_right _ hD)⟩

/-- Sum closure of `ODE.IsLocallyLipschitzInState`. -/
theorem IsLocallyLipschitzInState.add {f g : ℝ → E → E} {D : Set E}
    (hf : IsLocallyLipschitzInState f D) (hg : IsLocallyLipschitzInState g D) :
    IsLocallyLipschitzInState (fun t x ↦ f t x + g t x) D := fun b hb x hx ↦
  let ⟨r₁, hr₁, K₁, hK₁⟩ := hf b hb x hx; let ⟨r₂, hr₂, K₂, hK₂⟩ := hg b hb x hx
  ⟨min r₁ r₂, lt_min hr₁ hr₂, K₁ + K₂, fun t ht ↦
    ((hK₁ t ht).mono (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _)))).add
      ((hK₂ t ht).mono (inter_subset_inter_left _ (ball_subset_ball (min_le_right _ _))))⟩

/-- Negation closure of `ODE.IsLocallyLipschitzInState`. -/
theorem IsLocallyLipschitzInState.neg {f : ℝ → E → E} {D : Set E}
    (hf : IsLocallyLipschitzInState f D) :
    IsLocallyLipschitzInState (fun t x ↦ -f t x) D := fun b hb x hx ↦
  let ⟨r, hr, K, hK⟩ := hf b hb x hx
  ⟨r, hr, K, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    simpa only [dist_neg_neg] using (hK t ht).dist_le_mul y hy z hz⟩

section NormedSpace
variable [NormedSpace ℝ E]

/-- Any `C¹` vector field on `[0, ∞) × D` with `IsOpen D` is locally Lipschitz in state on `D`. -/
theorem IsLocallyLipschitzInState.of_contDiffOn {f : ℝ → E → E} {D : Set E}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ici 0 ×ˢ D)) :
    IsLocallyLipschitzInState f D := fun b hb x hx ↦ by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hD x hx
  let S : Set (ℝ × E) := Icc 0 b ×ˢ ball x R
  have hfS : ContDiffOn ℝ 1 (Function.uncurry f) S := hf.mono (prod_mono (fun _ ht ↦ ht.1) hR_sub)
  have hS_conv : Convex ℝ S := (convex_Icc 0 b).prod (convex_ball x R)
  have hloc : ∀ s : Icc 0 b, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc 0 b ∩ ball s.val δ, LipschitzOnWith K (f t) (ball x r) := fun s ↦ by
    obtain ⟨K, W, hW, hlip⟩ :=
      ContDiffWithinAt.exists_lipschitzOnWith (hfS
          (s.val, x) ⟨s.property, mem_ball_self hR_pos⟩) hS_conv
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hW
    refine ⟨δ, hδ, min R δ, lt_min hR_pos hδ, K, fun t ⟨htI, htδ⟩ ↦ ?_⟩
    have hmem : ∀ {u : E}, u ∈ ball x (min R δ) → (t, u) ∈ W := fun hu ↦ hsub ⟨by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨htδ, (mem_ball.mp hu).trans_le (min_le_right R δ)⟩,
      htI, (mem_ball.mp hu).trans_le (min_le_left R δ)⟩
    exact LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      simpa only [Function.uncurry_apply_pair, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        using hlip.dist_le_mul (t, y) (hmem hy) (t, z) (hmem hz)
  choose δ hδ r hr K hK using hloc
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun s : Icc 0 b ↦ ball s.val (δ s))
    (fun _ ↦ isOpen_ball) fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hδ ⟨t, ht⟩)⟩
  have hFne : F.Nonempty := let ⟨s, hsF, _⟩ := mem_iUnion₂.mp (hF (left_mem_Icc.mpr hb)); ⟨s, hsF⟩
  refine ⟨F.inf' hFne r, (Finset.lt_inf'_iff hFne).mpr fun s _ ↦ hr s, F.sup K, fun t ht ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF ht)
  exact ((hK s t ⟨ht, hts⟩).mono
    (inter_subset_left.trans (ball_subset_ball (Finset.inf'_le r hsF)))).weaken (Finset.le_sup hsF)

/-- **Uniform Lipschitzness on compact convex subsets** via finite ball covers and line-segment
subdivision. -/
theorem IsLocallyLipschitzInState.exists_lipschitzOnWith_of_isCompact_convex
    {f : ℝ → E → E} {D C : Set E} {b : ℝ} (hf : IsLocallyLipschitzInState f D)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D) (hb : 0 ≤ b) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 b, LipschitzOnWith K (f t) C := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, fun _ _ ↦ lipschitzOnWith_empty _ _⟩
  choose r hr K hK using fun x : C ↦ hf b hb x.val (hCD x.property)
  obtain ⟨F, hF⟩ := hC_comp.elim_finite_subcover (fun x : C ↦ ball x.val (r x / 2))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hr ⟨y, hy⟩))⟩
  have hFne : F.Nonempty := let ⟨_, hy⟩ := hCne; let ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hF hy); ⟨x, hxF⟩
  let δ : ℝ := F.inf' hFne fun x ↦ r x / 2; let Kmax : ℝ≥0 := F.sup K
  have hδ : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun x _ ↦ half_pos (hr x)
  have hsmall : ∀ t ∈ Icc 0 b, ∀ u ∈ C, ∀ v ∈ C, dist u v < δ →
      dist (f t u) (f t v) ≤ (Kmax : ℝ) * dist u v := fun t ht u hu v hv huv ↦ by
    obtain ⟨x, hxF, hux⟩ := mem_iUnion₂.mp (hF hu)
    have hvx : v ∈ ball x.val (r x) := by
      rw [mem_ball] at hux ⊢
      linarith [dist_triangle v u x.val, dist_comm v u, Finset.inf'_le (fun z ↦ r z / 2) hxF]
    exact ((hK x t ht).dist_le_mul u ⟨ball_subset_ball (half_le_self (hr x).le) hux, hCD hu⟩
      v ⟨hvx, hCD hv⟩).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup hxF)) dist_nonneg)
  refine ⟨Kmax, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  let N : ℕ := ⌊dist y z / δ⌋₊ + 1; have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_lt : dist y z / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr <| by
    have hlt : dist y z / δ < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hδ).mp hlt, mul_comm (N : ℝ) δ]
  let p : ℕ → E := fun i ↦ (1 - (i : ℝ) / (N : ℝ)) • y + ((i : ℝ) / (N : ℝ)) • z
  have hp_mem : ∀ i ≤ N, p i ∈ C := fun i hi ↦
    hC_conv hy hz (sub_nonneg.mpr ((div_le_one hN_pos).mpr (by exact_mod_cast hi)))
      (by positivity) (sub_add_cancel 1 _)
  have hp_dist : ∀ i : ℕ, dist (p i) (p (i + 1)) = dist y z / (N : ℝ) := fun i ↦ by
    have hdiff : p i - p (i + 1) = (1 / (N : ℝ)) • (y - z) := by
      dsimp only [p]; push_cast
      rw [show (1 - ((i : ℝ) + 1) / (N : ℝ)) = (1 - (i : ℝ) / (N : ℝ)) - 1 / (N : ℝ) by ring,
        show (((i : ℝ) + 1) / (N : ℝ)) = (i : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
      one_div_mul_eq_div]
  calc dist (f t y) (f t z) = dist (f t (p 0)) (f t (p N)) := by simp [p, hN_pos.ne']
    _ ≤ ∑ i ∈ Finset.range N, dist (f t (p i)) (f t (p (i + 1))) :=
        dist_le_range_sum_dist (fun i ↦ f t (p i)) N
    _ ≤ ∑ i ∈ Finset.range N, (Kmax : ℝ) * (dist y z / (N : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
        have hiN : i + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hi); rw [← hp_dist i]
        exact hsmall t ht (p i) (hp_mem i (Nat.le_of_succ_le hiN)) (p (i + 1)) (hp_mem _ hiN)
          ((hp_dist i).trans_lt hstep_lt)
    _ = (Kmax : ℝ) * dist y z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']

end NormedSpace
end LocallyLipschitzState

/-! ### 2. Forward Carathéodory–Integral Solutions -/

section Solutions
private lemma continuousAt_comp_of_off_jumps {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x : ℝ → E} {S : Finset ℝ} (ht₀ : 0 ≤ t₀)
    (hx_cont : ContinuousOn x (Icc t₀ t₁)) (hxD : ∀ t ∈ Icc t₀ t₁, x t ∈ D)
    (hf_cont : ∀ y ∈ D, ContinuousOn (fun τ ↦ f τ y) (Icc t₀ t₁ \ S))
    (hf_lip : IsLocallyLipschitzInState f D) {t : ℝ} (ht : t ∈ Ioo t₀ t₁ \ S) :
    ContinuousAt (fun τ ↦ f τ (x τ)) t := by
  have htI : t ∈ Icc t₀ t₁ := ⟨ht.1.1.le, ht.1.2.le⟩
  obtain ⟨r, hr, K, hK⟩ := hf_lip t₁ (ht₀.trans (ht.1.1.le.trans ht.1.2.le)) (x t) (hxD t htI)
  have hx_at : ContinuousAt x t := hx_cont.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2)
  have hf_at : ContinuousAt (fun τ ↦ f τ (x t)) t := (hf_cont (x t) (hxD t htI)).continuousAt
    (mem_of_superset ((isOpen_Ioo.sdiff S.isClosed).mem_nhds ht)
      (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ (by
    simpa using ((tendsto_iff_dist_tendsto_zero.mp hx_at).const_mul (K : ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp hf_at))
  filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2, hx_at (ball_mem_nhds (x t) hr)] with τ hτ hτx
  have hτI : τ ∈ Icc t₀ t₁ := ⟨hτ.1.le, hτ.2.le⟩
  exact (dist_triangle _ (f τ (x t)) _).trans (add_le_add
    ((hK τ ⟨ht₀.trans hτI.1, hτI.2⟩).dist_le_mul (x τ) ⟨hτx, hxD τ hτI⟩
      (x t) ⟨mem_ball_self hr, hxD t htI⟩) le_rfl)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A curve `x : ℝ → E` is a **local forward Carathéodory–integral solution** of `x' = f(t, x)` on
`[t₀, t₁]` inside `D : Set E` from `x₀`. -/
def IsNonautLocalSol (f : ℝ → E → E) (D : Set E) (t₀ t₁ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧ x t₀ = x₀ ∧ (∀ t ∈ Icc t₀ t₁, x t ∈ D) ∧
    ∀ t ∈ Icc t₀ t₁, IntervalIntegrable (fun τ ↦ f τ (x τ)) volume t₀ t ∧
      x t = x₀ + ∫ τ in t₀..t, f τ (x τ)

theorem isNonautLocalSol_def (f : ℝ → E → E) (D : Set E) (t₀ t₁ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsNonautLocalSol f D t₀ t₁ x₀ x = (0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
      x t₀ = x₀ ∧ (∀ t ∈ Icc t₀ t₁, x t ∈ D) ∧ ∀ t ∈ Icc t₀ t₁,
        IntervalIntegrable (fun τ ↦ f τ (x τ)) volume t₀ t ∧
          x t = x₀ + ∫ τ in t₀..t, f τ (x τ)) := by rfl

@[simp, grind =] theorem isNonautLocalSol_iff {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E}
    {x : ℝ → E} : IsNonautLocalSol f D t₀ t₁ x₀ x ↔ 0 ≤ t₀ ∧ t₀ ≤ t₁ ∧
      ContinuousOn x (Icc t₀ t₁) ∧ x t₀ = x₀ ∧ (∀ t ∈ Icc t₀ t₁, x t ∈ D) ∧ ∀ t ∈ Icc t₀ t₁,
        IntervalIntegrable (fun τ ↦ f τ (x τ)) volume t₀ t ∧
          x t = x₀ + ∫ τ in t₀..t, f τ (x τ) := by rfl

theorem IsNonautLocalSol.nonneg_t₀ {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) : 0 ≤ t₀ := hx.1

theorem IsNonautLocalSol.le_t₁ {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) : t₀ ≤ t₁ := hx.2.1

theorem IsNonautLocalSol.continuousOn {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) : ContinuousOn x (Icc t₀ t₁) := hx.2.2.1

theorem IsNonautLocalSol.init_eq {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) : x t₀ = x₀ := hx.2.2.2.1

theorem IsNonautLocalSol.mem_domain {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) : x t ∈ D :=
  hx.2.2.2.2.1 t ht

theorem IsNonautLocalSol.intervalIntegrable {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E}
    {x : ℝ → E} (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    IntervalIntegrable (fun τ ↦ f τ (x τ)) volume t₀ t := (hx.2.2.2.2.2 t ht).1

theorem IsNonautLocalSol.eq_add_integral {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E}
    {x : ℝ → E} (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    x t = x₀ + ∫ τ in t₀..t, f τ (x τ) := (hx.2.2.2.2.2 t ht).2

/-- A curve `x : ℝ → E` is a **global forward Carathéodory–integral solution** on `[t₀, ∞)` inside
`D : Set E` from `x₀`. -/
def IsNonautGlobalSol (f : ℝ → E → E) (D : Set E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  0 ≤ t₀ ∧ ∀ t₁ ≥ t₀, IsNonautLocalSol f D t₀ t₁ x₀ x

theorem isNonautGlobalSol_def (f : ℝ → E → E) (D : Set E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsNonautGlobalSol f D t₀ x₀ x = (0 ≤ t₀ ∧ ∀ t₁ ≥ t₀, IsNonautLocalSol f D t₀ t₁ x₀ x) := by
  rfl

@[simp, grind =] theorem isNonautGlobalSol_iff {f : ℝ → E → E} {D : Set E} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} :
    IsNonautGlobalSol f D t₀ x₀ x ↔ 0 ≤ t₀ ∧ ∀ t₁ ≥ t₀, IsNonautLocalSol f D t₀ t₁ x₀ x := by rfl

theorem IsNonautGlobalSol.nonneg_t₀ {f : ℝ → E → E} {D : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautGlobalSol f D t₀ x₀ x) : 0 ≤ t₀ := hx.1

theorem IsNonautGlobalSol.localSol {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautGlobalSol f D t₀ x₀ x) (ht₁ : t₀ ≤ t₁) : IsNonautLocalSol f D t₀ t₁ x₀ x :=
  hx.2 t₁ ht₁

/-- Equilibrium local solution `x ≡ 0` on `[t₀, t₁]`. -/
theorem isNonautLocalSol_zero {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ∈ Icc t₀ t₁, f t 0 = 0) :
    IsNonautLocalSol f D t₀ t₁ 0 (fun _ ↦ 0) := by
  refine ⟨ht₀, ht₁, continuousOn_const, rfl, fun _ _ ↦ h0D, fun t ht ↦ ?_⟩
  have hcongr : EqOn (fun τ ↦ f τ (0 : E)) (fun _ ↦ (0 : E)) (uIcc t₀ t) :=
    uIcc_of_le ht.1 ▸ fun τ hτ ↦ hf0 τ ⟨hτ.1, hτ.2.trans ht.2⟩
  exact ⟨(intervalIntegrable_const (c := (0 : E))).congr (hcongr.symm.mono uIoc_subset_uIcc), by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]⟩

/-- Equilibrium global solution `x ≡ 0` on `[t₀, ∞)`. -/
theorem isNonautGlobalSol_zero {f : ℝ → E → E} {D : Set E} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ≥ t₀, f t 0 = 0) :
    IsNonautGlobalSol f D t₀ 0 (fun _ ↦ 0) :=
  ⟨ht₀, fun _ ht₁ ↦ isNonautLocalSol_zero ht₀ ht₁ h0D fun t ht ↦ hf0 t ht.1⟩

/-- Domain monotonicity of `ODE.IsNonautLocalSol`. -/
theorem IsNonautLocalSol.mono {f : ℝ → E → E} {D₁ D₂ : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautLocalSol f D₁ t₀ t₁ x₀ x) (hD : D₁ ⊆ D₂) : IsNonautLocalSol f D₂ t₀ t₁ x₀ x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun t ht ↦ hD (hx.2.2.2.2.1 t ht), hx.2.2.2.2.2⟩

/-- Domain monotonicity of `ODE.IsNonautGlobalSol`. -/
theorem IsNonautGlobalSol.mono {f : ℝ → E → E} {D₁ D₂ : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautGlobalSol f D₁ t₀ x₀ x) (hD : D₁ ⊆ D₂) : IsNonautGlobalSol f D₂ t₀ x₀ x :=
  ⟨hx.1, fun t₁ ht₁ ↦ (hx.2 t₁ ht₁).mono hD⟩

/-- Restriction of a local solution from `[t₀, t₂]` to any subinterval `[s₁, s₂] ⊆ [t₀, t₂]`. -/
theorem IsNonautLocalSol.restrict {f : ℝ → E → E} {D : Set E} {t₀ t₂ s₁ s₂ : ℝ} {x₀ : E}
    {x : ℝ → E} (hx : IsNonautLocalSol f D t₀ t₂ x₀ x)
    (hs₁ : t₀ ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) : IsNonautLocalSol f D s₁ s₂ (x s₁) x := by
  have hsub : Icc s₁ s₂ ⊆ Icc t₀ t₂ := Icc_subset_Icc hs₁ hs₂
  refine ⟨hx.1.trans hs₁, hs₁₂, hx.2.2.1.mono hsub, rfl,
    fun t ht ↦ hx.2.2.2.2.1 t (hsub ht), fun t ht ↦ ?_⟩
  obtain ⟨hint_t, heq_t⟩ := hx.2.2.2.2.2 t (hsub ht)
  obtain ⟨hint_s₁, heq_s₁⟩ := hx.2.2.2.2.2 s₁ ⟨hs₁, hs₁₂.trans hs₂⟩
  have hint_sub : IntervalIntegrable (fun τ ↦ f τ (x τ)) volume s₁ t := hint_t.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le (hs₁.trans ht.1)]; exact Icc_subset_Icc_left hs₁)
  exact ⟨hint_sub, by rw [heq_t, heq_s₁,
    ← intervalIntegral.integral_add_adjacent_intervals hint_s₁ hint_sub, add_assoc]⟩

/-- Time-restart property for `ODE.IsNonautGlobalSol`. -/
theorem IsNonautGlobalSol.restart {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautGlobalSol f D t₀ x₀ x) (ht₁ : t₀ ≤ t₁) : IsNonautGlobalSol f D t₁ (x t₁) x :=
  ⟨hx.1.trans ht₁, fun t₂ ht₂ ↦ (hx.2 t₂ (ht₁.trans ht₂)).restrict ht₁ ht₂ le_rfl⟩

/-- Classical-to-Carathéodory bridge (`HasDerivWithinAt` form) on Banach spaces. -/
theorem isNonautLocalSol_of_hasDerivWithinAt [CompleteSpace E] {f : ℝ → E → E} {D : Set E}
    {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E} (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) (hx₀ : x t₀ = x₀)
    (hD : ∀ t ∈ Icc t₀ t₁, x t ∈ D)
    (hderiv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (f t (x t)) (Icc t₀ t₁) t)
    (hint : IntervalIntegrable (fun τ ↦ f τ (x τ)) volume t₀ t₁) :
    IsNonautLocalSol f D t₀ t₁ x₀ x := by
  have hcont : ContinuousOn x (Icc t₀ t₁) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  refine ⟨ht₀, ht₁, hcont, hx₀, hD, fun t ht ↦ ?_⟩
  have hint_t := hint.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact Icc_subset_Icc_right ht.2)
  exact ⟨hint_t, by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hcont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hint_t, hx₀, add_sub_cancel]⟩

/-- Classical-to-Carathéodory bridge (`HasDerivAt` form) on Banach spaces. -/
theorem isNonautLocalSol_of_hasDerivAt [CompleteSpace E] {f : ℝ → E → E} {D : Set E}
    {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E} (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) (hx₀ : x t₀ = x₀)
    (hD : ∀ t ∈ Icc t₀ t₁, x t ∈ D) (hderiv : ∀ t ∈ Icc t₀ t₁, HasDerivAt x (f t (x t)) t)
    (hint : IntervalIntegrable (fun τ ↦ f τ (x τ)) volume t₀ t₁) :
    IsNonautLocalSol f D t₀ t₁ x₀ x :=
  isNonautLocalSol_of_hasDerivWithinAt ht₀ ht₁ hx₀ hD
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hint

/-- **Interior differentiability off jumps** for local Carathéodory solutions on Banach spaces. -/
theorem IsNonautLocalSol.hasDerivAt_off_jumps [CompleteSpace E] {f : ℝ → E → E} {D : Set E}
    {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E} (hx : IsNonautLocalSol f D t₀ t₁ x₀ x)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D) :
    ∃ S : Finset ℝ, ∀ t ∈ Ioo t₀ t₁ \ S, HasDerivAt x (f t (x t)) t := by
  obtain ⟨S, hS⟩ := hf_pc t₀ t₁ hx.1 hx.2.1; refine ⟨S, fun t ht ↦ ?_⟩
  have hcontAt := continuousAt_comp_of_off_jumps hx.1 hx.2.2.1 hx.2.2.2.2.1
    (fun y hy ↦ (hS y hy).1) hf_lip ht
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ f τ (x τ)) (𝓝 t) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hx.2.2.2.2.2 t₁ (right_mem_Icc.mpr hx.2.1)).1.1.aestronglyMeasurable
      (Ioc_mem_nhds ht.1.1 ht.1.2)
  refine ((intervalIntegral.integral_hasDerivAt_right
    (hx.2.2.2.2.2 t ⟨ht.1.1.le, ht.1.2.le⟩).1 hmeas hcontAt).const_add x₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with u hu
  exact (hx.2.2.2.2.2 u ⟨hu.1.le, hu.2.le⟩).2

/-- **Uniqueness of local nonautonomous solutions** via forward $L^1$ Grönwall. -/
theorem IsNonautLocalSol.eqOn {f : ℝ → E → E} {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x y : ℝ → E}
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) (hy : IsNonautLocalSol f D t₀ t₁ x₀ y)
    (hf : IsLocallyLipschitzInState f D) : EqOn x y (Icc t₀ t₁) := by
  let A : Set ℝ := {T ∈ Icc t₀ t₁ | ∀ τ ∈ Icc t₀ T, x τ = y τ}
  have ht₀A : t₀ ∈ A := ⟨left_mem_Icc.mpr hx.2.1, fun τ hτ ↦ by
    rw [le_antisymm hτ.2 hτ.1, hx.2.2.2.1, hy.2.2.2.1]⟩
  have hbdd : BddAbove A := ⟨t₁, fun _ hT ↦ hT.1.2⟩; let s : ℝ := sSup A
  have hsI : s ∈ Icc t₀ t₁ := ⟨le_csSup hbdd ht₀A, csSup_le ⟨t₀, ht₀A⟩ fun _ hT ↦ hT.1.2⟩
  have heq_lt : ∀ τ ∈ Ico t₀ s, x τ = y τ := fun τ hτ ↦
    let ⟨T, hTA, hτT⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀A⟩ hτ.2; hTA.2 τ ⟨hτ.1, hτT.le⟩
  have hxs : x s = y s := hsI.1.eq_or_lt.elim (fun h_eq ↦ by rw [← h_eq, hx.2.2.2.1, hy.2.2.2.1])
    fun h_lt ↦ by
      have hmem : Ico t₀ s ∈ 𝓝[<] s :=
        mem_of_superset (Ioo_mem_nhdsLT h_lt) fun τ hτ ↦ ⟨hτ.1.le, hτ.2⟩
      have hsub : Ico t₀ s ⊆ Icc t₀ t₁ := fun τ hτ ↦ ⟨hτ.1, hτ.2.le.trans hsI.2⟩
      exact tendsto_nhds_unique
        ((hx.2.2.1 s hsI).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset hmem hsub)))
        (((hy.2.2.1 s hsI).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset hmem hsub))).congr'
          (eventuallyEq_of_mem hmem fun τ hτ ↦ (heq_lt τ hτ).symm))
  have hsA : s ∈ A := ⟨hsI, fun τ hτ ↦
    hτ.2.eq_or_lt.elim (fun hr ↦ hr ▸ hxs) fun hlt ↦ heq_lt τ ⟨hτ.1, hlt⟩⟩
  suffices hs_eq : s = t₁ from (hs_eq ▸ hsA).2
  by_contra hne
  obtain ⟨r, hr, K, hK⟩ := hf t₁ (hx.1.trans hx.2.1) (x s) (hx.2.2.2.2.1 s hsI)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.mem_nhdsWithin_iff.mp (hx.2.2.1 s hsI (ball_mem_nhds (x s) hr))
  have hnhds_y : ball (x s) r ∈ 𝓝 (y s) := by rw [hxs]; exact ball_mem_nhds (y s) hr
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.mem_nhdsWithin_iff.mp (hy.2.2.1 s hsI hnhds_y)
  let s' : ℝ := min t₁ (s + min δ₁ δ₂ / 2)
  have hss' : s < s' := lt_min (hsI.2.lt_of_ne hne) (by linarith [lt_min hδ₁ hδ₂])
  have hs't₁ : s' ≤ t₁ := min_le_left _ _
  have hx_sub := hx.restrict hsI.1 hss'.le hs't₁; have hy_sub := hy.restrict hsI.1 hss'.le hs't₁
  have hle : ∀ t ∈ Icc s s', ‖x t - y t‖ ≤ 0 + ∫ τ in s..t, (K : ℝ) * ‖x τ - y τ‖ := fun t ht ↦ by
    obtain ⟨hint_x, heq_x⟩ := hx_sub.2.2.2.2.2 t ht; obtain ⟨hint_y, heq_y⟩ := hy_sub.2.2.2.2.2 t ht
    rw [zero_add, heq_x, heq_y, hxs, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint_x hint_y]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun τ hτ ↦ ?_) ((continuousOn_const.mul
        ((hx_sub.2.2.1.sub hy_sub.2.2.1).norm.mono
          (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
    have hτI : τ ∈ Icc t₀ t₁ := ⟨hsI.1.trans hτ.1.le, (hτ.2.trans ht.2).trans hs't₁⟩
    have hdτ : dist τ s < min δ₁ δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
      linarith [(hτ.2.trans ht.2).trans (min_le_right _ _), lt_min hδ₁ hδ₂]
    simpa only [dist_eq_norm] using (hK τ ⟨hx.1.trans hτI.1, hτI.2⟩).dist_le_mul
      (x τ) ⟨h₁ ⟨hdτ.trans_le (min_le_left _ _), hτI⟩, hx.2.2.2.2.1 τ hτI⟩
      (y τ) ⟨h₂ ⟨hdτ.trans_le (min_le_right _ _), hτI⟩, hy.2.2.2.2.1 τ hτI⟩
  have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1
    (hx_sub.2.2.1.sub hy_sub.2.2.1).norm (integrableOn_const (by simp))
    (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg K) hle
  refine not_lt_of_ge (le_csSup hbdd ⟨⟨hsI.1.trans hss'.le, hs't₁⟩, fun τ hτ ↦ ?_⟩) hss'
  rcases le_or_gt τ s with hτs | hsτ
  · exact hsA.2 τ ⟨hτ.1, hτs⟩
  · have h0 := hgr τ ⟨hsτ.le, hτ.2⟩; rw [zero_mul] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **Uniqueness of global nonautonomous solutions** on `[t₀, ∞)` under
`IsLocallyLipschitzInState`. -/
theorem IsNonautGlobalSol.eqOn {f : ℝ → E → E} {D : Set E} {t₀ : ℝ} {x₀ : E} {x y : ℝ → E}
    (hx : IsNonautGlobalSol f D t₀ x₀ x) (hy : IsNonautGlobalSol f D t₀ x₀ y)
    (hf : IsLocallyLipschitzInState f D) : EqOn x y (Ici t₀) :=
  fun t ht ↦ (hx.2 t ht).eqOn (hy.2 t ht) hf (right_mem_Icc.mpr ht)

/-- **Global existence under strict closed-ball trapping** via radial retraction onto
`closedBall 0 r` and Bielecki Carathéodory existence on compact horizons. -/
theorem exists_isNonautGlobalSol_of_trapped_closedBall [ProperSpace E]
    {f : ℝ → E → E} {D : Set E} {r t₀ : ℝ} {x₀ : E}
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hr : 0 < r) (hball : closedBall (0 : E) r ⊆ D) (ht₀ : 0 ≤ t₀) (hx₀ : ‖x₀‖ < r)
    (htrap : ∀ t₁ ≥ t₀, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      (∀ t ∈ Icc t₀ t₁, ‖x t‖ ≤ r) → ∀ t ∈ Icc t₀ t₁, ‖x t‖ < r) :
    ∃ x, IsNonautGlobalSol f D t₀ x₀ x := by
  let fr : ℝ → E → E := fun t y ↦ f t (TauCeti.radialRetraction r y)
  have hcara : ∀ b ≥ t₀, ∃ K : ℝ≥0, IsCaratheodoryLipschitzOn fr t₀ b (fun _ ↦ (K : ℝ)) := by
    intro b hb
    obtain ⟨Kb, hKb⟩ := hf_lip.exists_lipschitzOnWith_of_isCompact_convex
      (isCompact_closedBall (0 : E) r) (convex_closedBall (0 : E) r) hball (ht₀.trans hb)
    obtain ⟨S, hS⟩ := hf_pc t₀ b ht₀ hb
    have hint_y : ∀ y : E, IntegrableOn (fun t ↦ fr t y) (Icc t₀ b) := fun y ↦
      let ⟨hc, hr_lim, hl_lim⟩ := hS _ (hball (TauCeti.radialRetraction_mem_closedBall hr.le y))
      integrableOn_of_piecewiseContinuous hb hc hr_lim hl_lim
    refine ⟨Kb * 2, hb, integrableOn_const (by simp),
      Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _,
      fun y ↦ (hint_y y).aestronglyMeasurable, hint_y 0, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y z
    simpa only [fr, Function.comp_apply, dist_eq_norm] using
      ((hKb t ⟨ht₀.trans ht.1, ht.2⟩).comp_radialRetraction hr.le).dist_le_mul y z
  let b : ℕ → ℝ := fun n ↦ t₀ + (n : ℝ) + 1
  have hb_ge : ∀ n : ℕ, t₀ ≤ b n := fun n ↦ by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose Kn hKn using fun n : ℕ ↦ hcara (b n) (hb_ge n)
  have hcompat : ∀ {m n : ℕ}, m ≤ n →
      EqOn ((hKn n).forwardSol x₀) ((hKn m).forwardSol x₀) (Icc t₀ (b m)) := fun {m n} hmn ↦ by
    have hsub : Icc t₀ (b m) ⊆ Icc t₀ (b n) := Icc_subset_Icc_right (by dsimp only [b]; gcongr)
    exact (hKn m).eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hKn n).continuousOn_forwardSol x₀).mono hsub)
      fun t ht ↦ (hKn n).forwardSol_eq_add_intervalIntegral x₀ t (hsub ht)
  let x : ℝ → E := fun t ↦ if t < t₀ then x₀ else (hKn ⌊t - t₀⌋₊).forwardSol x₀ t
  have hx_eq_xn : ∀ (n : ℕ), EqOn x ((hKn n).forwardSol x₀) (Icc t₀ (b n)) := fun n t ht ↦ by
    simp only [x, not_lt.mpr ht.1, ↓reduceIte]
    have htm : t ∈ Icc t₀ (b ⌊t - t₀⌋₊) :=
      ⟨ht.1, by dsimp only [b]; linarith [Nat.lt_floor_add_one (t - t₀)]⟩
    exact (le_total ⌊t - t₀⌋₊ n).elim (fun hmn ↦ (hcompat hmn htm).symm) fun hnm ↦ hcompat hnm ht
  have hx_fr : ∀ ts ≥ t₀, ContinuousOn x (Icc t₀ ts) ∧ x t₀ = x₀ ∧
      ((∀ t ∈ Icc t₀ ts, ‖x t‖ ≤ r) → IsNonautLocalSol f D t₀ ts x₀ x) := fun ts hts ↦ by
    let n : ℕ := ⌊ts - t₀⌋₊
    have hsub : Icc t₀ ts ⊆ Icc t₀ (b n) := Icc_subset_Icc_right
      (by dsimp only [b, n]; linarith [Nat.lt_floor_add_one (ts - t₀)])
    have heq : EqOn x ((hKn n).forwardSol x₀) (Icc t₀ ts) := (hx_eq_xn n).mono hsub
    have hcont := (((hKn n).continuousOn_forwardSol x₀).mono hsub).congr heq
    have hx0 : x t₀ = x₀ := by
      rw [hx_eq_xn n (left_mem_Icc.mpr (hb_ge n)), (hKn n).forwardSol_initial]
    refine ⟨hcont, hx0, fun hle ↦ ⟨ht₀, hts, hcont, hx0,
      fun t ht ↦ hball (mem_closedBall_zero_iff.mpr (hle t ht)), fun t ht ↦ ?_⟩⟩
    have hint_xn : IntervalIntegrable (fun τ ↦ fr τ ((hKn n).forwardSol x₀ τ)) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hKn n).integrableOn_comp ((hKn n).continuousOn_forwardSol x₀)).mono_set
          ((Icc_subset_Icc_right ht.2).trans hsub))
    have hcongr :
        EqOn (fun τ ↦ fr τ ((hKn n).forwardSol x₀ τ)) (fun τ ↦ f τ (x τ)) (uIcc t₀ t) := by
      rw [uIcc_of_le ht.1]; intro τ hτ; have hτs : τ ∈ Icc t₀ ts := ⟨hτ.1, hτ.2.trans ht.2⟩
      dsimp only [fr]; rw [← heq hτs, TauCeti.radialRetraction_of_norm_le (hle τ hτs)]
    exact ⟨hint_xn.congr (hcongr.mono uIoc_subset_uIcc), by
      rw [heq ht, (hKn n).forwardSol_eq_add_intervalIntegral x₀ t (hsub ht),
        intervalIntegral.integral_congr hcongr]⟩
  exact ⟨x, ht₀, fun t₁ ht₁ ↦ (hx_fr t₁ ht₁).2.2 fun t ht ↦
    (lt_of_forall_lt_of_le_on_Icc (hx_fr t₁ ht₁).1.norm ((hx_fr t₁ ht₁).2.1.symm ▸ hx₀)
      (fun ts hts hle_ts ↦ htrap ts hts.1 x ((hx_fr ts hts.1).2.2 hle_ts) hle_ts ts
        (right_mem_Icc.mpr hts.1)) t ht).le⟩

end Solutions

/-! ### 3. Positive Definiteness, Lyapunov Derivative & Piecewise FTC -/

section LyapunovCalculus
variable {E : Type*} [NormedAddCommGroup E]

/-- A scalar function `W : E → ℝ` is **positive definite** on `D : Set E` if `W 0 = 0` and
`0 < W x` for all nonzero `x ∈ D`. -/
def IsPositiveDefiniteOn (W : E → ℝ) (D : Set E) : Prop := W 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < W x

theorem isPositiveDefiniteOn_def (W : E → ℝ) (D : Set E) :
    IsPositiveDefiniteOn W D = (W 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < W x) := by rfl

@[simp, grind =] theorem isPositiveDefiniteOn_iff {W : E → ℝ} {D : Set E} :
    IsPositiveDefiniteOn W D ↔ W 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < W x := by rfl

theorem IsPositiveDefiniteOn.map_zero {W : E → ℝ} {D : Set E} (hW : IsPositiveDefiniteOn W D) :
    W 0 = 0 := hW.1

theorem IsPositiveDefiniteOn.pos {W : E → ℝ} {D : Set E} (hW : IsPositiveDefiniteOn W D) {x : E}
    (hx : x ∈ D) (hne : x ≠ 0) : 0 < W x := hW.2 x hx hne

/-- Every function positive definite on `D` is nonnegative on `D`. -/
theorem IsPositiveDefiniteOn.nonneg {W : E → ℝ} {D : Set E} (hW : IsPositiveDefiniteOn W D)
    {x : E} (hx : x ∈ D) : 0 ≤ W x :=
  (eq_or_ne x 0).elim (fun h0 ↦ h0 ▸ hW.1.symm.le) fun hne ↦ (hW.2 x hx hne).le

/-- Domain monotonicity of `ODE.IsPositiveDefiniteOn`. -/
theorem IsPositiveDefiniteOn.mono {W : E → ℝ} {D₁ D₂ : Set E} (hW : IsPositiveDefiniteOn W D₂)
    (hD : D₁ ⊆ D₂) : IsPositiveDefiniteOn W D₁ := ⟨hW.1, fun x hx ↦ hW.2 x (hD hx)⟩

/-- **Uniform positive lower bound on compact shells** `{α ≤ ‖x‖ ≤ r}` (`0 < α`). -/
theorem IsPositiveDefiniteOn.exists_pos_le_on_shell [ProperSpace E] {W : E → ℝ} {D : Set E}
    {α r : ℝ} (hW : IsPositiveDefiniteOn W D) (hcont : ContinuousOn W D)
    (hα : 0 < α) (hball : closedBall (0 : E) r ⊆ D) :
    ∃ γ > 0, ∀ x, α ≤ ‖x‖ → ‖x‖ ≤ r → γ ≤ W x := by
  let S : Set E := closedBall (0 : E) r ∩ (fun x : E ↦ ‖x‖) ⁻¹' Ici α
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · exact ⟨1, zero_lt_one, fun x hxα hxr ↦ False.elim <| by
      have hxS : x ∈ S := ⟨mem_closedBall_zero_iff.mpr hxr, hxα⟩; rwa [hS_emp] at hxS⟩
  · have hS_comp := (isCompact_closedBall (0 : E) r).inter_right
      ((isClosed_Ici (a := α)).preimage continuous_norm)
    have hS_sub : S ⊆ D := inter_subset_left.trans hball
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne (hcont.mono hS_sub)
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by linarith [show α ≤ 0 by simpa [h0] using hx₀S.2]
    exact ⟨W x₀, hW.2 x₀ (hS_sub hx₀S) hx₀_ne,
      fun x hxα hxr ↦ hx₀_min ⟨mem_closedBall_zero_iff.mpr hxr, hxα⟩⟩

section NormedSpace
variable [NormedSpace ℝ E]

/-- **Nonautonomous Lyapunov derivative** of `V : ℝ → E → ℝ` along `f : ℝ → E → E`. -/
noncomputable def lyapunovDeriv (V : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) : ℝ :=
  derivWithin (fun s ↦ V s x) (Ici 0) t + (fderiv ℝ (V t) x) (f t x)

theorem lyapunovDeriv_def (V : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    lyapunovDeriv V f t x = derivWithin (fun s ↦ V s x) (Ici 0) t + (fderiv ℝ (V t) x) (f t x) := by
  rfl

@[simp] theorem lyapunovDeriv_const_time (W : E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    lyapunovDeriv (fun _ ↦ W) f t x = (fderiv ℝ W x) (f t x) := by simp [lyapunovDeriv]

private lemma lyapunovDeriv_eq_fderivWithin_uncurry {V : ℝ → E → ℝ} {f : ℝ → E → E} {D : Set E}
    (hD : IsOpen D) (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    {t : ℝ} {x : E} (ht : 0 ≤ t) (hx : x ∈ D) :
    lyapunovDeriv V f t x =
      (fderivWithin ℝ (Function.uncurry V) (Ici 0 ×ˢ D) (t, x)) (1, f t x) := by
  let Ω : Set (ℝ × E) := Ici 0 ×ˢ D
  have hfd := ((hV.differentiableOn one_ne_zero) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  set L := fderivWithin ℝ (Function.uncurry V) Ω (t, x)
  have ht_deriv : HasDerivWithinAt (fun s : ℝ ↦ V s x) (L (1, 0)) (Ici 0) t :=
    (HasFDerivWithinAt.comp_hasDerivWithinAt t hfd
      (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
      (fun _ hs ↦ Set.mk_mem_prod hs hx)).congr (fun _ _ ↦ rfl) rfl
  have hx_fderiv : HasFDerivAt (V t) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    ((HasFDerivWithinAt.comp x hfd
      (((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt)
      (fun _ hy ↦ Set.mk_mem_prod ht hy)).hasFDerivAt (hD.mem_nhds hx)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [lyapunovDeriv, ht_deriv.derivWithin (uniqueDiffOn_Ici 0 t ht), hx_fderiv.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add]

/-- Joint continuity of `ODE.lyapunovDeriv` on `[0, ∞) × D` when `D` is open, `V` is `C¹`, and `f`
is continuous on `[0, ∞) × D`. -/
theorem continuousOn_lyapunovDeriv {V : ℝ → E → ℝ} {f : ℝ → E → E} {D : Set E}
    (hD : IsOpen D) (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ D)) :
    ContinuousOn (Function.uncurry (lyapunovDeriv V f)) (Ici 0 ×ˢ D) := by
  have hL := hV.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod hD.uniqueDiffOn) le_rfl
  exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (hL.prodMk (continuousOn_const.prodMk hf))).congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
      lyapunovDeriv_eq_fderivWithin_uncurry hD hV ht hx

private lemma integral_eq_sub_of_hasDerivAt_off_finset {g g' : ℝ → ℝ} (S : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hg' : IntervalIntegrable g' volume a b)
    (hd : ∀ t ∈ Ioo a b \ S, HasDerivAt g (g' t) t) : ∫ t in a..b, g' t = g b - g a := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg
      (fun t ht ↦ hd t ⟨ht, by simp⟩) hg'
  | @insert s S _ ih =>
    by_cases hs : s ∈ Ioo a b
    · have hm : s ∈ uIcc a b := mem_uIcc.mpr (Or.inl ⟨hs.1.le, hs.2.le⟩)
      have hq1 := hg'.mono_set (uIcc_subset_uIcc_left hm)
      have hq2 := hg'.mono_set (uIcc_subset_uIcc_right hm)
      have h1 := ih hs.1.le (hg.mono (Icc_subset_Icc_right hs.2.le)) hq1
        fun t ht ↦ hd t ⟨⟨ht.1.1, ht.1.2.trans hs.2⟩, by simp [ht.1.2.ne, ht.2]⟩
      have h2 := ih hs.2.le (hg.mono (Icc_subset_Icc_left hs.1.le)) hq2
        fun t ht ↦ hd t ⟨⟨hs.1.trans ht.1.1, ht.1.2⟩, by simp [ht.1.1.ne', ht.2]⟩
      linarith [intervalIntegral.integral_add_adjacent_intervals hq1 hq2]
    · exact ih hab hg hg' fun t ht ↦
        hd t ⟨ht.1, by simp [show t ≠ s from fun h ↦ hs (h ▸ ht.1), ht.2]⟩

/-- **Piecewise-in-`t` Lyapunov Fundamental Theorem of Calculus** on Banach spaces. -/
theorem lyapunov_sub_eq_intervalIntegral [CompleteSpace E] {V : ℝ → E → ℝ} {f : ℝ → E → E}
    {D : Set E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E} (hD : IsOpen D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) :
    IntervalIntegrable (fun τ ↦ lyapunovDeriv V f τ (x τ)) volume t₀ t₁ ∧
      V t₁ (x t₁) - V t₀ (x t₀) = ∫ τ in t₀..t₁, lyapunovDeriv V f τ (x τ) := by
  classical
  have hcurve_maps : MapsTo (fun τ ↦ (τ, x τ)) (Icc t₀ t₁) (Ici 0 ×ˢ D) :=
    fun τ hτ ↦ ⟨hx.1.trans hτ.1, hx.2.2.2.2.1 τ hτ⟩
  have hcurve_cont : ContinuousOn (fun τ ↦ (τ, x τ)) (Icc t₀ t₁) := continuousOn_id.prodMk hx.2.2.1
  let L : ℝ → (ℝ × E) →L[ℝ] ℝ :=
    fun τ ↦ fderivWithin ℝ (Function.uncurry V) (Ici 0 ×ˢ D) (τ, x τ)
  have hL_cont := (hV.continuousOn_fderivWithin
    ((uniqueDiffOn_Ici 0).prod hD.uniqueDiffOn) le_rfl).comp hcurve_cont hcurve_maps
  obtain ⟨S₁, hS₁⟩ := hf_pc t₀ t₁ hx.1 hx.2.1
  obtain ⟨S₂, hS₂⟩ := hx.hasDerivAt_off_jumps hf_pc hf_lip
  let S : Finset ℝ := S₁ ∪ S₂; let S' : Finset ℝ := S ∪ {t₀, t₁}
  have hfx_cont : ContinuousOn (fun τ ↦ f τ (x τ)) (Ioo t₀ t₁ \ S) := fun τ hτ ↦
    (continuousAt_comp_of_off_jumps hx.1 hx.2.2.1 hx.2.2.2.2.1 (fun y hy ↦ (hS₁ y hy).1) hf_lip
      ⟨hτ.1, fun hm ↦ hτ.2 (Finset.mem_union.mpr (Or.inl hm))⟩).continuousWithinAt
  have hlyap_eq : ∀ τ ∈ Icc t₀ t₁, lyapunovDeriv V f τ (x τ) = (L τ) (1, f τ (x τ)) :=
    fun τ hτ ↦ lyapunovDeriv_eq_fderivWithin_uncurry hD hV (hx.1.trans hτ.1) (hx.2.2.2.2.1 τ hτ)
  have hsub_off : Icc t₀ t₁ \ (S' : Set ℝ) ⊆ Ioo t₀ t₁ \ S := fun τ ⟨⟨h1, h2⟩, hnot⟩ ↦ by
    simp only [S', Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
      mem_insert_iff, mem_singleton_iff] at hnot
    exact ⟨⟨h1.lt_of_ne' fun h ↦ hnot (Or.inr (Or.inl h)),
      h2.lt_of_ne fun h ↦ hnot (Or.inr (Or.inr h))⟩, fun h ↦ hnot (Or.inl h)⟩
  have hsub_Icc : Ioo t₀ t₁ \ (S : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hlyap_cont_off : ContinuousOn (fun τ ↦ lyapunovDeriv V f τ (x τ)) (Icc t₀ t₁ \ S') :=
    ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((hL_cont.mono hsub_Icc).prodMk (continuousOn_const.prodMk hfx_cont))).congr
      fun τ hτ ↦ hlyap_eq τ (hsub_Icc hτ)).mono hsub_off
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
  have hf_int : IntegrableOn (fun τ ↦ f τ (x τ)) (Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.1).mp
      (hx.2.2.2.2.2 t₁ (right_mem_Icc.mpr hx.2.1)).1
  have hlyap_int : IntegrableOn (fun τ ↦ lyapunovDeriv V f τ (x τ)) (Icc t₀ t₁) := by
    refine (((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).add hf_int.norm).const_mul
      (max M 0)).mono' (aestronglyMeasurable_of_sdiff_finset hlyap_cont_off) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; rw [hlyap_eq τ hτ]
    calc ‖(L τ) (1, f τ (x τ))‖
      _ ≤ ‖L τ‖ * ‖((1 : ℝ), f τ (x τ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max M 0 * (1 + ‖f τ (x τ)‖) := by
          gcongr
          · exact (hM τ hτ).trans (le_max_left M 0)
          · rw [Prod.norm_def, norm_one]
            exact max_le (by linarith [norm_nonneg (f τ (x τ))]) (by linarith)
  have hlyap_ii : IntervalIntegrable (fun τ ↦ lyapunovDeriv V f τ (x τ)) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.1).mpr hlyap_int
  refine ⟨hlyap_ii, (integral_eq_sub_of_hasDerivAt_off_finset S hx.2.1
    (hV.continuousOn.comp hcurve_cont hcurve_maps) hlyap_ii fun τ hτ ↦ ?_).symm⟩
  have hτI : τ ∈ Icc t₀ t₁ := ⟨hτ.1.1.le, hτ.1.2.le⟩
  have hV_fderiv : HasFDerivAt (Function.uncurry V) (L τ) (τ, x τ) :=
    (((hV.differentiableOn one_ne_zero) (τ, x τ) (hcurve_maps hτI)).hasFDerivWithinAt).hasFDerivAt
      (mem_nhds_prod_iff.mpr ⟨Ici 0, Ici_mem_nhds (lt_of_le_of_lt hx.1 hτ.1.1),
        D, hD.mem_nhds (hx.2.2.2.2.1 τ hτI), Subset.rfl⟩)
  have hx_deriv : HasDerivAt x (f τ (x τ)) τ :=
    hS₂ τ ⟨hτ.1, fun hm ↦ hτ.2 (Finset.mem_union.mpr (Or.inr hm))⟩
  have hcomp : HasDerivAt (fun s ↦ V s (x s)) ((L τ) (1, f τ (x τ))) τ :=
    (HasFDerivAt.comp_hasDerivAt τ hV_fderiv
      ((hasDerivAt_id' τ).prodMk hx_deriv)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact hlyap_eq τ hτI ▸ hcomp
end NormedSpace
end LyapunovCalculus
/-! ### 4. Nonautonomous Uniform Stability, Classical Lyapunov Theorem & Witnesses -/
section Stability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The origin is **uniformly stable** for `x' = f(t, x)` on `D : Set E`. -/
def IsNonautUniformlyStable (f : ℝ → E → E) (D : Set E) : Prop :=
  0 ∈ D ∧ (∀ t ≥ 0, f t 0 = 0) ∧ ∀ ε > 0, ∃ δ > 0,
    (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ‖x₀‖ < δ → ∃ x, IsNonautGlobalSol f D t₀ x₀ x) ∧
    ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ‖x₀‖ < δ → ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε

theorem isNonautUniformlyStable_def (f : ℝ → E → E) (D : Set E) :
    IsNonautUniformlyStable f D = (0 ∈ D ∧ (∀ t ≥ 0, f t 0 = 0) ∧ ∀ ε > 0, ∃ δ > 0,
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ‖x₀‖ < δ → ∃ x, IsNonautGlobalSol f D t₀ x₀ x) ∧ ∀ t₀ ≥ 0,
        ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x → ‖x₀‖ < δ →
          ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε) := by rfl

@[simp, grind =] theorem isNonautUniformlyStable_iff {f : ℝ → E → E} {D : Set E} :
    IsNonautUniformlyStable f D ↔ 0 ∈ D ∧ (∀ t ≥ 0, f t 0 = 0) ∧ ∀ ε > 0, ∃ δ > 0,
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ‖x₀‖ < δ → ∃ x, IsNonautGlobalSol f D t₀ x₀ x) ∧ ∀ t₀ ≥ 0,
        ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x → ‖x₀‖ < δ →
          ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε := by rfl

/-- The origin is **uniformly asymptotically stable** on `D : Set E`. -/
def IsNonautUniformlyAsymptoticallyStable (f : ℝ → E → E) (D : Set E) : Prop :=
  IsNonautUniformlyStable f D ∧ ∃ c > 0,
    (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ‖x₀‖ < c → ∃ x, IsNonautGlobalSol f D t₀ x₀ x) ∧ ∀ η > 0, ∃ T > 0,
      ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∀ x, IsNonautGlobalSol f D t₀ x₀ x → ‖x₀‖ < c → ∀ t ≥ t₀ + T, ‖x t‖ < η

theorem isNonautUniformlyAsymptoticallyStable_def (f : ℝ → E → E) (D : Set E) :
    IsNonautUniformlyAsymptoticallyStable f D = (IsNonautUniformlyStable f D ∧ ∃ c > 0,
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ‖x₀‖ < c → ∃ x, IsNonautGlobalSol f D t₀ x₀ x) ∧ ∀ η > 0, ∃ T > 0,
        ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∀ x, IsNonautGlobalSol f D t₀ x₀ x → ‖x₀‖ < c →
          ∀ t ≥ t₀ + T, ‖x t‖ < η) := by rfl

@[simp, grind =] theorem isNonautUniformlyAsymptoticallyStable_iff {f : ℝ → E → E} {D : Set E} :
    IsNonautUniformlyAsymptoticallyStable f D ↔ IsNonautUniformlyStable f D ∧ ∃ c > 0,
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ‖x₀‖ < c → ∃ x, IsNonautGlobalSol f D t₀ x₀ x) ∧ ∀ η > 0, ∃ T > 0,
        ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∀ x, IsNonautGlobalSol f D t₀ x₀ x → ‖x₀‖ < c →
          ∀ t ≥ t₀ + T, ‖x t‖ < η := by rfl

/-- The origin is **globally uniformly asymptotically stable (GUAS)** on `E`. -/
def IsNonautGloballyUniformlyAsymptoticallyStable (f : ℝ → E → E) : Prop :=
  IsNonautUniformlyStable f univ ∧ (∃ δ : ℝ → ℝ, Tendsto δ atTop atTop ∧ ∀ ε > 0, 0 < δ ε ∧
    (∀ t₀ ≥ 0, ∀ x₀, ‖x₀‖ < δ ε → ∃ x, IsNonautGlobalSol f univ t₀ x₀ x) ∧ ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀,
      ∀ x₀ x, IsNonautLocalSol f univ t₀ t₁ x₀ x → ‖x₀‖ < δ ε → ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε) ∧
    ∀ η > 0, ∀ c > 0, ∃ T > 0, ∀ t₀ ≥ 0, ∀ x₀ x, IsNonautGlobalSol f univ t₀ x₀ x →
      ‖x₀‖ < c → ∀ t ≥ t₀ + T, ‖x t‖ < η

theorem isNonautGloballyUniformlyAsymptoticallyStable_def (f : ℝ → E → E) :
    IsNonautGloballyUniformlyAsymptoticallyStable f = (IsNonautUniformlyStable f univ ∧
      (∃ δ : ℝ → ℝ, Tendsto δ atTop atTop ∧ ∀ ε > 0, 0 < δ ε ∧
        (∀ t₀ ≥ 0, ∀ x₀, ‖x₀‖ < δ ε → ∃ x, IsNonautGlobalSol f univ t₀ x₀ x) ∧ ∀ t₀ ≥ 0,
          ∀ t₁ ≥ t₀, ∀ x₀ x, IsNonautLocalSol f univ t₀ t₁ x₀ x → ‖x₀‖ < δ ε →
            ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε) ∧
      ∀ η > 0, ∀ c > 0, ∃ T > 0, ∀ t₀ ≥ 0, ∀ x₀ x, IsNonautGlobalSol f univ t₀ x₀ x →
        ‖x₀‖ < c → ∀ t ≥ t₀ + T, ‖x t‖ < η) := by rfl

@[simp, grind =] theorem isNonautGloballyUniformlyAsymptoticallyStable_iff {f : ℝ → E → E} :
    IsNonautGloballyUniformlyAsymptoticallyStable f ↔ IsNonautUniformlyStable f univ ∧
      (∃ δ : ℝ → ℝ, Tendsto δ atTop atTop ∧ ∀ ε > 0, 0 < δ ε ∧
        (∀ t₀ ≥ 0, ∀ x₀, ‖x₀‖ < δ ε → ∃ x, IsNonautGlobalSol f univ t₀ x₀ x) ∧ ∀ t₀ ≥ 0,
          ∀ t₁ ≥ t₀, ∀ x₀ x, IsNonautLocalSol f univ t₀ t₁ x₀ x → ‖x₀‖ < δ ε →
            ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε) ∧
      ∀ η > 0, ∀ c > 0, ∃ T > 0, ∀ t₀ ≥ 0, ∀ x₀ x, IsNonautGlobalSol f univ t₀ x₀ x →
        ‖x₀‖ < c → ∀ t ≥ t₀ + T, ‖x t‖ < η := by rfl

namespace IsNonautGloballyUniformlyAsymptoticallyStable
/-- Global uniform asymptotic stability implies uniform asymptotic stability on `univ`. -/
theorem isNonautUniformlyAsymptoticallyStable {f : ℝ → E → E}
    (hf : IsNonautGloballyUniformlyAsymptoticallyStable f) :
    IsNonautUniformlyAsymptoticallyStable f univ := by
  obtain ⟨hstab, ⟨δ, hδ_top, hδ⟩, hattr⟩ := hf
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hδ_top 1)
  let ε : ℝ := max M 1; have hε : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨hstab, 1, zero_lt_one,
    fun t₀ ht₀ x₀ _ hx₀ ↦ (hδ ε hε).2.1 t₀ ht₀ x₀ (hx₀.trans_le (hM ε (le_max_left M 1))),
    fun η hη ↦ let ⟨T, hT, hT_bound⟩ := hattr η hη 1 zero_lt_one
      ⟨T, hT, fun t₀ ht₀ x₀ _ x hx hx₀ ↦ hT_bound t₀ ht₀ x₀ x hx hx₀⟩⟩
end IsNonautGloballyUniformlyAsymptoticallyStable

/-- **Classical Nonautonomous Lyapunov Uniform Stability Theorem** on proper normed spaces. -/
theorem isNonautUniformlyStable_of_lyapunovDeriv_nonpos [ProperSpace E]
    {f : ℝ → E → E} {D : Set E} {V : ℝ → E → ℝ} {V₁ V₂ : E → ℝ}
    (hD : IsOpen D) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hV_deriv : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x ≤ 0) : IsNonautUniformlyStable f D := by
  refine ⟨h0D, hf0, fun ε hε ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hD 0 h0D
  let r : ℝ := min (ε / 2) (R / 2); have hr : 0 < r := lt_min (half_pos hε) (half_pos hR_pos)
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hball : closedBall (0 : E) r ⊆ D := fun y hy ↦ hR_sub <| mem_ball_zero_iff.mpr <|
    (mem_closedBall_zero_iff.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR_pos))
  obtain ⟨γ, hγ_pos, hγ_shell⟩ := hV₁_pd.exists_pos_le_on_shell hV₁_cont hr hball
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hV₂_cont.continuousAt (hD.mem_nhds h0D)) γ hγ_pos
  let δ : ℝ := min r δ₁
  have hstep_trap : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ‖x₀‖ < δ → ∀ x,
      IsNonautLocalSol f D t₀ t₁ x₀ x → (∀ t ∈ Icc t₀ t₁, ‖x t‖ ≤ r) →
        ∀ t ∈ Icc t₀ t₁, ‖x t‖ < r := by
    intro t₀ ht₀ t₁ _ x₀ hx₀D hx₀δ x hx hle t ht
    have hx_sub := hx.restrict le_rfl ht.1 ht.2
    obtain ⟨hint, hftc⟩ := lyapunov_sub_eq_intervalIntegral hD hV hf_pc hf_lip hx_sub
    have hint_le : ∫ τ in t₀..t, lyapunovDeriv V f τ (x τ) ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := t₀) (b := t)]
      exact intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
        fun τ hτ ↦ hV_deriv τ (ht₀.trans hτ.1) (x τ) (hx_sub.2.2.2.2.1 τ hτ)
    have hVt_le : V₁ (x t) ≤ V₂ x₀ := calc
      V₁ (x t) ≤ V t (x t) := hV_lo t (ht₀.trans ht.1) (x t) (hx.2.2.2.2.1 t ht)
      _ ≤ V t₀ (x t₀) := by linarith
      _ = V t₀ x₀ := by rw [hx.2.2.2.1]
      _ ≤ V₂ x₀ := hV_hi t₀ ht₀ x₀ hx₀D
    have hd : dist (V₂ x₀) (V₂ 0) < γ :=
      @hδ₁ x₀ (by simpa [dist_zero_right] using hx₀δ.trans_le (min_le_right _ _))
    rw [Real.dist_eq, hV₂_pd.1, sub_zero] at hd
    exact (hle t ht).lt_of_ne fun heq ↦ not_lt_of_ge (hγ_shell (x t) heq.ge heq.le)
      (hVt_le.trans_lt ((le_abs_self _).trans_lt hd))
  refine ⟨δ, lt_min hr hδ₁_pos, fun t₀ ht₀ x₀ hx₀D hx₀δ ↦
    exists_isNonautGlobalSol_of_trapped_closedBall hf_pc hf_lip hr hball ht₀
      (hx₀δ.trans_le (min_le_left _ _))
      (fun t₁ ht₁ x hx hle ↦ hstep_trap t₀ ht₀ t₁ ht₁ x₀ hx₀D hx₀δ x hx hle),
    fun t₀ ht₀ t₁ _ x₀ hx₀D x hx hx₀δ t ht ↦ ?_⟩
  refine (lt_of_forall_lt_of_le_on_Icc hx.2.2.1.norm
    (hx.2.2.2.1.symm ▸ hx₀δ.trans_le (min_le_left _ _))
    (fun ts hts hle_ts ↦ ?_) t ht).trans hr_lt_ε
  exact hstep_trap t₀ ht₀ ts hts.1 x₀ hx₀D hx₀δ x (hx.2.2.2.1 ▸ hx.restrict le_rfl hts.1 hts.2)
    hle_ts ts (right_mem_Icc.mpr hts.1)
end Stability
/-! ### 5. Concrete Scalar Witnesses on `ℝ` -/
section Witnesses
private lemma isNonautLocalSol_linear_real (a t₀ t₁ x₀ : ℝ) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) :
    IsNonautLocalSol (fun _ (y : ℝ) ↦ a * y) univ t₀ t₁ x₀
      (fun t ↦ x₀ * Real.exp (a * (t - t₀))) := by
  let x : ℝ → ℝ := fun t ↦ x₀ * Real.exp (a * (t - t₀))
  have hderiv : ∀ t, HasDerivAt x (a * x t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ a * (s - t₀)) a t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul a
    exact (h1.exp.const_mul x₀).congr_deriv (by dsimp only [x]; ring)
  exact isNonautLocalSol_of_hasDerivAt ht₀ ht₁ (by simp) (fun _ _ ↦ mem_univ _)
    (fun t _ ↦ hderiv t) ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht₁)

/-- **Positive scalar witness**: `x' = -x` on `ℝ` is globally uniformly asymptotically stable. -/
theorem isNonautGloballyUniformlyAsymptoticallyStable_neg :
    IsNonautGloballyUniformlyAsymptoticallyStable (fun (_ : ℝ) (x : ℝ) ↦ -x) := by
  have hfn : (fun (_ : ℝ) (x : ℝ) ↦ -x) = fun _ (x : ℝ) ↦ (-1 : ℝ) * x := by ext; ring
  rw [hfn]
  have hlip : IsLocallyLipschitzInState (fun _ (x : ℝ) ↦ (-1 : ℝ) * x) univ := fun _ _ _ _ ↦
    ⟨1, zero_lt_one, 1, fun _ _ ↦
      LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ by simp [Real.dist_eq]⟩
  have hglob : ∀ t₀ ≥ 0, ∀ x₀ : ℝ, IsNonautGlobalSol (fun _ (y : ℝ) ↦ (-1 : ℝ) * y) univ t₀ x₀
      (fun t ↦ x₀ * Real.exp ((-1 : ℝ) * (t - t₀))) :=
    fun t₀ ht₀ x₀ ↦ ⟨ht₀, fun t₁ ht₁ ↦ isNonautLocalSol_linear_real (-1) t₀ t₁ x₀ ht₀ ht₁⟩
  have hbound : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ (x₀ : ℝ) (x : ℝ → ℝ),
      IsNonautLocalSol (fun _ (y : ℝ) ↦ (-1 : ℝ) * y) univ t₀ t₁ x₀ x →
        ∀ t ∈ Icc t₀ t₁, ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(t - t₀)) := fun t₀ ht₀ t₁ ht₁ x₀ x hx t ht ↦ by
    rw [hx.eqOn (isNonautLocalSol_linear_real (-1) t₀ t₁ x₀ ht₀ ht₁) hlip ht, norm_mul,
      Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul]
  have hstay : ∀ {ε t₀ t₁ x₀ : ℝ} {x : ℝ → ℝ}, 0 ≤ t₀ → t₀ ≤ t₁ →
      IsNonautLocalSol (fun _ (y : ℝ) ↦ (-1 : ℝ) * y) univ t₀ t₁ x₀ x → ‖x₀‖ < ε →
        ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε := fun ht₀ ht₁ hx hx₀ t ht ↦
    (hbound _ ht₀ _ ht₁ _ _ hx t ht).trans_lt <|
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
        (norm_nonneg _)).trans_lt (by linarith)
  refine ⟨⟨mem_univ 0, fun _ _ ↦ by ring, fun ε hε ↦ ⟨ε, hε,
    fun t₀ ht₀ x₀ _ _ ↦ ⟨_, hglob t₀ ht₀ x₀⟩,
    fun _ ht₀ _ ht₁ _ _ _ hx hx₀ ↦ hstay ht₀ ht₁ hx hx₀⟩⟩,
    ⟨id, tendsto_id, fun ε hε ↦ ⟨hε, fun t₀ ht₀ x₀ _ ↦ ⟨_, hglob t₀ ht₀ x₀⟩,
      fun _ ht₀ _ ht₁ _ _ hx hx₀ ↦ hstay ht₀ ht₁ hx hx₀⟩⟩, fun η hη c hc ↦ ?_⟩
  let T : ℝ := max 1 (Real.log (c / η) + 1)
  refine ⟨T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t₀ ht₀ x₀ x hx hx₀ t ht ↦ ?_⟩
  have ht₀t : t₀ ≤ t := by linarith [le_max_left 1 (Real.log (c / η) + 1)]
  have hle := hbound t₀ ht₀ t ht₀t x₀ x (hx.2 t ht₀t) t (right_mem_Icc.mpr ht₀t)
  have hlt_log : -(t - t₀) < Real.log (η / c) := by
    rw [← inv_div, Real.log_inv]; linarith [le_max_right 1 (Real.log (c / η) + 1)]
  have hexp_lt : Real.exp (-(t - t₀)) < η / c := by
    simpa only [Real.exp_log (div_pos hη hc)] using Real.exp_lt_exp.mpr hlt_log
  calc ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(t - t₀)) := hle
    _ ≤ c * Real.exp (-(t - t₀)) := mul_le_mul_of_nonneg_right hx₀.le (Real.exp_nonneg _)
    _ < c * (η / c) := mul_lt_mul_of_pos_left hexp_lt hc
    _ = η := mul_div_cancel₀ η hc.ne'

/-- **Negative scalar witness**: `x' = x` on `ℝ` is not uniformly stable on `univ`. -/
theorem not_isNonautUniformlyStable_id :
    ¬ IsNonautUniformlyStable (fun (_ : ℝ) (x : ℝ) ↦ x) univ := by
  intro h; obtain ⟨δ, hδ_pos, _, hbound⟩ := h.2.2 1 zero_lt_one
  let x₀ : ℝ := min (δ / 2) (1 / 2); have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hx₀_lt_δ : ‖x₀‖ < δ := by
    rw [Real.norm_of_nonneg hx₀_pos.le]; exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let t₁ : ℝ := Real.log (2 / x₀)
  have ht₁ : 0 ≤ t₁ := Real.log_nonneg
    ((le_div_iff₀ hx₀_pos).mpr (by linarith [min_le_right (δ / 2) (1 / 2)]))
  have hfn : (fun (_ : ℝ) (y : ℝ) ↦ y) = fun _ (y : ℝ) ↦ (1 : ℝ) * y := by ext; ring
  have hsol : IsNonautLocalSol (fun (_ : ℝ) (y : ℝ) ↦ y) univ 0 t₁ x₀
      (fun t ↦ x₀ * Real.exp t) := by
    rw [hfn]; simpa only [one_mul, sub_zero] using isNonautLocalSol_linear_real 1 0 t₁ x₀ le_rfl ht₁
  have hlt := hbound 0 le_rfl t₁ ht₁ x₀ (mem_univ x₀) _ hsol hx₀_lt_δ t₁ (right_mem_Icc.mpr ht₁)
  have hval : x₀ * Real.exp t₁ = 2 := by
    dsimp only [t₁]; rw [Real.exp_log (div_pos zero_lt_two hx₀_pos), mul_div_cancel₀ 2 hx₀_pos.ne']
  rw [hval, Real.norm_of_nonneg zero_le_two] at hlt; norm_num at hlt
end Witnesses
end ODE
