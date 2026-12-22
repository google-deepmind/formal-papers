module

public import PaperLib.Dynamics.HolomorphicSemigroup.Generator

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax

/-!
# Generator Filtrations and Totally Extremal Nets on the Unit Disc

This module develops filtrations of the normalized infinitesimal generator class $\mathcal{G}_0$ on
`Metric.ball (0 : ℂ) 1`, strict filtrations via nonempty filtration boundaries, `EReal`-guarded
totally extremal functions and nets, the Lindelöf subordination criterion for total extremality via
the harmonic minimum principle, and concrete quadratic generator family witnesses.

## Main declarations

- `Complex.IsGeneratorFiltration`, `Complex.IsStrictGeneratorFiltration`,
  `Complex.filtrationBoundary`,
  `Complex.isStrictGeneratorFiltration_of_filtrationBoundary_nonempty`: connected monotone families
  inside $\mathcal{G}_0$, filtration boundaries, and the boundary criterion for strict filtrations.
- `Complex.IsTotallyExtremalFor`, `Complex.AdmitsTotallyExtremalNet`,
  `Complex.IsTotallyExtremalFor.csInf_sphere_le`,
  `Complex.IsTotallyExtremalFor.csInf_sphere_div_le`: `EReal`-guarded directional lower-bound
  extremality on spheres `Metric.sphere 0 r` ($0 \le r < 1$) and the full open unit disc ($r = 1$),
  together with real-valued sphere specializations.
- `Complex.csInf_re_mul_dslope_sphere_le_of_isSubordinate`,
  `Complex.isTotallyExtremalFor_of_forall_isSubordinate`: subordination-based directional infimum
  comparison on circles and the general subordination criterion for total extremality.
- `Complex.quadGeneratorFamily`, `Complex.isStrictGeneratorFiltration_quadGeneratorFamily`,
  `Complex.isTotallyExtremalFor_quadGeneratorFamily`,
  `Complex.admitsTotallyExtremalNet_quadGeneratorFamily`: quadratic generator family furnishing
  domain-authentic positive and negative witnesses.

## References

* Fiana Jacobzon, *On one filtration of holomorphic functions*, arXiv:2512.21405 (2025) (source
  licensed under CC0 1.0).
-/

public section

open Metric Set

namespace Complex

/-! ### Generator filtrations and filtration boundaries -/

section GeneratorFiltration

/-- A generator filtration on a real index set `J`: `J` is connected, every slice `𝔉 s` (`s ∈ J`)
consists of normalized infinitesimal generators in `Complex.IsNormalizedGenerator`, and `s ↦ 𝔉 s`
is inclusion-monotone on `J`. -/
def IsGeneratorFiltration (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) : Prop :=
  IsConnected J ∧
    (∀ s ∈ J, ∀ f ∈ 𝔉 s, IsNormalizedGenerator f) ∧
    ∀ ⦃s t : ℝ⦄, s ∈ J → t ∈ J → s ≤ t → 𝔉 s ⊆ 𝔉 t

/-- A strict generator filtration on `J`: a generator filtration with strict inclusion `𝔉 s ⊂ 𝔉 t`
whenever `s < t` in `J`. -/
def IsStrictGeneratorFiltration (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) : Prop :=
  IsGeneratorFiltration J 𝔉 ∧ ∀ ⦃s t : ℝ⦄, s ∈ J → t ∈ J → s < t → 𝔉 s ⊂ 𝔉 t

/-- The filtration boundary at parameter `t`: functions in `𝔉 t` that belong to no strictly
earlier slice `𝔉 s` (`s ∈ J`, `s < t`). -/
def filtrationBoundary (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) (t : ℝ) : Set (ℂ → ℂ) :=
  𝔉 t \ ⋃ s ∈ {s ∈ J | s < t}, 𝔉 s

/-- Definitional formula for `Complex.filtrationBoundary`. -/
theorem filtrationBoundary_def (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) (t : ℝ) :
    filtrationBoundary J 𝔉 t = 𝔉 t \ ⋃ s ∈ {s ∈ J | s < t}, 𝔉 s := by
  rw [filtrationBoundary]

/-- The filtration boundary at `t` is contained in `𝔉 t`. -/
theorem filtrationBoundary_subset (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) (t : ℝ) :
    filtrationBoundary J 𝔉 t ⊆ 𝔉 t := by
  rw [filtrationBoundary_def]
  exact sdiff_subset

section GeneratorFiltrationAPI

variable {J : Set ℝ} {𝔉 : ℝ → Set (ℂ → ℂ)}

/-- Definitional characterization of `Complex.IsGeneratorFiltration`. -/
@[simp, grind =]
theorem isGeneratorFiltration_iff :
    IsGeneratorFiltration J 𝔉 ↔
      IsConnected J ∧
        (∀ s ∈ J, ∀ f ∈ 𝔉 s, IsNormalizedGenerator f) ∧
        ∀ ⦃s t : ℝ⦄, s ∈ J → t ∈ J → s ≤ t → 𝔉 s ⊆ 𝔉 t := Iff.rfl

/-- The index set `J` of a generator filtration is connected. -/
theorem IsGeneratorFiltration.isConnected (h : IsGeneratorFiltration J 𝔉) : IsConnected J := h.1

/-- Every function in a slice `𝔉 s` (`s ∈ J`) of a generator filtration belongs to
`Complex.IsNormalizedGenerator`. -/
theorem IsGeneratorFiltration.isNormalizedGenerator (h : IsGeneratorFiltration J 𝔉) {s : ℝ}
    (hs : s ∈ J) {f : ℂ → ℂ} (hf : f ∈ 𝔉 s) : IsNormalizedGenerator f := h.2.1 s hs f hf

/-- Monotonicity of a generator filtration along `J`. -/
theorem IsGeneratorFiltration.mono (h : IsGeneratorFiltration J 𝔉) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) (hst : s ≤ t) : 𝔉 s ⊆ 𝔉 t := h.2.2 hs ht hst

/-- Definitional characterization of `Complex.IsStrictGeneratorFiltration`. -/
@[simp, grind =]
theorem isStrictGeneratorFiltration_iff :
    IsStrictGeneratorFiltration J 𝔉 ↔
      IsGeneratorFiltration J 𝔉 ∧ ∀ ⦃s t : ℝ⦄, s ∈ J → t ∈ J → s < t → 𝔉 s ⊂ 𝔉 t := Iff.rfl

/-- Underlying generator filtration of a strict generator filtration. -/
theorem IsStrictGeneratorFiltration.isGeneratorFiltration (h : IsStrictGeneratorFiltration J 𝔉) :
    IsGeneratorFiltration J 𝔉 := h.1

/-- Strict inclusion `𝔉 s ⊂ 𝔉 t` along `s < t` in `J`. -/
theorem IsStrictGeneratorFiltration.ssubset (h : IsStrictGeneratorFiltration J 𝔉) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) : 𝔉 s ⊂ 𝔉 t := h.2 hs ht hst

/-- Membership characterization for `Complex.filtrationBoundary`. -/
@[simp, grind =]
theorem mem_filtrationBoundary_iff {t : ℝ} {f : ℂ → ℂ} :
    f ∈ filtrationBoundary J 𝔉 t ↔ f ∈ 𝔉 t ∧ ∀ s ∈ J, s < t → f ∉ 𝔉 s := by
  simp [filtrationBoundary_def]

/-- **Strict filtration criterion via nonempty boundaries.** A generator filtration whose filtration
boundary `filtrationBoundary J 𝔉 t` is nonempty for every `t ∈ J` is strict. -/
theorem isStrictGeneratorFiltration_of_filtrationBoundary_nonempty
    (hF : IsGeneratorFiltration J 𝔉) (hbd : ∀ t ∈ J, (filtrationBoundary J 𝔉 t).Nonempty) :
    IsStrictGeneratorFiltration J 𝔉 := by
  refine ⟨hF, fun s t hs ht hst ↦ ?_⟩
  obtain ⟨f, hf⟩ := hbd t ht
  rw [mem_filtrationBoundary_iff] at hf
  exact ssubset_iff_subset_ne.mpr ⟨hF.mono hs ht hst.le, fun heq ↦ hf.2 s hs hst (heq ▸ hf.1)⟩

end GeneratorFiltrationAPI

end GeneratorFiltration

/-! ### Totally extremal functions, nets, and subordination criterion -/

section TotallyExtremal

private lemma sphere_zero_nonempty {r : ℝ} (hr : 0 ≤ r) : (Metric.sphere (0 : ℂ) r).Nonempty :=
  ⟨(r : ℂ), by simp [Complex.norm_real, abs_of_nonneg hr]⟩

private lemma sInf_toEReal_image_eq_coe {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    sInf (Real.toEReal '' A) = ((sInf A : ℝ) : EReal) := by
  apply le_antisymm
  · cases hm : sInf (Real.toEReal '' A) using EReal.rec with
    | bot => exact bot_le
    | coe c =>
      exact EReal.coe_le_coe (le_csInf hne fun x hx ↦
        EReal.coe_le_coe_iff.mp (hm ▸ sInf_le (mem_image_of_mem Real.toEReal hx)))
    | top =>
      obtain ⟨x, hx⟩ := hne
      have hle : (⊤ : EReal) ≤ (x : EReal) := hm ▸ sInf_le (mem_image_of_mem Real.toEReal hx)
      exact absurd (hle.trans_lt (EReal.coe_lt_top x)) (lt_irrefl _)
  · refine le_sInf fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    exact EReal.coe_le_coe (csInf_le hbdd hx)

/-- Total extremality of `f_star` for a family `ℱ` of functions on `Metric.ball (0 : ℂ) 1`:
`f_star ∈ ℱ` and, for every direction `lam : ℂ` and radius `r ∈ [0, 1]`, the `EReal`-valued
infimum of `Re (lam * dslope f_star 0 z)` over `Metric.sphere 0 r` (for `r < 1`) or
`Metric.ball 0 1` (for `r = 1`) is minimal among all `f ∈ ℱ`. Using `EReal` avoids the `ℝ`-valued
`sInf` default value when `Re (lam * dslope f 0 z)` is unbounded below on `Metric.ball 0 1`. -/
def IsTotallyExtremalFor (ℱ : Set (ℂ → ℂ)) (f_star : ℂ → ℂ) : Prop :=
  f_star ∈ ℱ ∧ ∀ (lam : ℂ) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 → ∀ f ∈ ℱ,
    sInf ((fun z : ℂ ↦ ((lam * dslope f_star 0 z).re : EReal)) ''
      (if r < 1 then Metric.sphere (0 : ℂ) r else Metric.ball (0 : ℂ) 1)) ≤
    sInf ((fun z : ℂ ↦ ((lam * dslope f 0 z).re : EReal)) ''
      (if r < 1 then Metric.sphere (0 : ℂ) r else Metric.ball (0 : ℂ) 1))

/-- A parameterized family `𝔉` on `J` admits a totally extremal net `f_star` if `f_star s` is
totally extremal for `𝔉 s` at every `s ∈ J`. -/
def AdmitsTotallyExtremalNet (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) (f_star : ℝ → ℂ → ℂ) : Prop :=
  ∀ s ∈ J, IsTotallyExtremalFor (𝔉 s) (f_star s)

/-- Definitional characterization of `Complex.AdmitsTotallyExtremalNet`. -/
@[simp, grind =]
theorem admitsTotallyExtremalNet_iff {J : Set ℝ} {𝔉 : ℝ → Set (ℂ → ℂ)} {f_star : ℝ → ℂ → ℂ} :
    AdmitsTotallyExtremalNet J 𝔉 f_star ↔ ∀ s ∈ J, IsTotallyExtremalFor (𝔉 s) (f_star s) :=
  Iff.rfl

section TotallyExtremalAPI

variable {ℱ : Set (ℂ → ℂ)} {f_star : ℂ → ℂ}

/-- Definitional characterization of `Complex.IsTotallyExtremalFor`. -/
@[simp, grind =]
theorem isTotallyExtremalFor_iff :
    IsTotallyExtremalFor ℱ f_star ↔
      f_star ∈ ℱ ∧ ∀ (lam : ℂ) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 → ∀ f ∈ ℱ,
        sInf ((fun z : ℂ ↦ ((lam * dslope f_star 0 z).re : EReal)) ''
          (if r < 1 then Metric.sphere (0 : ℂ) r else Metric.ball (0 : ℂ) 1)) ≤
        sInf ((fun z : ℂ ↦ ((lam * dslope f 0 z).re : EReal)) ''
          (if r < 1 then Metric.sphere (0 : ℂ) r else Metric.ball (0 : ℂ) 1)) := Iff.rfl

/-- A totally extremal function for `ℱ` belongs to `ℱ`. -/
theorem IsTotallyExtremalFor.mem (h : IsTotallyExtremalFor ℱ f_star) : f_star ∈ ℱ := h.1

/-- Directional `EReal`-valued infimum comparison for `Complex.IsTotallyExtremalFor`. -/
theorem IsTotallyExtremalFor.sInf_image_le (h : IsTotallyExtremalFor ℱ f_star) {f : ℂ → ℂ}
    (hf : f ∈ ℱ) (lam : ℂ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    sInf ((fun z : ℂ ↦ ((lam * dslope f_star 0 z).re : EReal)) ''
      (if r < 1 then Metric.sphere (0 : ℂ) r else Metric.ball (0 : ℂ) 1)) ≤
    sInf ((fun z : ℂ ↦ ((lam * dslope f 0 z).re : EReal)) ''
      (if r < 1 then Metric.sphere (0 : ℂ) r else Metric.ball (0 : ℂ) 1)) :=
  h.2 lam r hr f hf

/-- Real-valued sphere infimum comparison for `Complex.IsTotallyExtremalFor` when `r ∈ [0, 1)` and
the extremal slice is bounded below on `Metric.sphere 0 r`. -/
theorem IsTotallyExtremalFor.csInf_sphere_le (h : IsTotallyExtremalFor ℱ f_star) {f : ℂ → ℂ}
    (hf : f ∈ ℱ) (lam : ℂ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hbdd : BddBelow ((fun z : ℂ ↦ (lam * dslope f_star 0 z).re) '' Metric.sphere (0 : ℂ) r)) :
    sInf ((fun z : ℂ ↦ (lam * dslope f_star 0 z).re) '' Metric.sphere (0 : ℂ) r) ≤
    sInf ((fun z : ℂ ↦ (lam * dslope f 0 z).re) '' Metric.sphere (0 : ℂ) r) := by
  have hne : (Metric.sphere (0 : ℂ) r).Nonempty := sphere_zero_nonempty hr.1
  have hele := h.sInf_image_le hf lam (Ico_subset_Icc_self hr)
  simp only [hr.2, ↓reduceIte] at hele
  have hrew : ∀ g : ℂ → ℂ,
      (fun z : ℂ ↦ ((lam * dslope g 0 z).re : EReal)) '' Metric.sphere (0 : ℂ) r =
      Real.toEReal '' ((fun z : ℂ ↦ (lam * dslope g 0 z).re) '' Metric.sphere (0 : ℂ) r) :=
    fun _ ↦ (image_image ..).symm
  rw [hrew f_star, hrew f, sInf_toEReal_image_eq_coe (hne.image _) hbdd] at hele
  exact le_csInf (hne.image _) fun y hy ↦
    EReal.coe_le_coe_iff.mp (hele.trans (sInf_le (mem_image_of_mem Real.toEReal hy)))

/-- Real-valued sphere infimum comparison in quotient form `Re (lam * f z / z)` for
`Complex.IsTotallyExtremalFor` on `Metric.sphere 0 r` (`0 < r < 1`) when `f_star 0 = 0` and
`f 0 = 0`. -/
theorem IsTotallyExtremalFor.csInf_sphere_div_le (h : IsTotallyExtremalFor ℱ f_star) {f : ℂ → ℂ}
    (hf : f ∈ ℱ) (hf_star0 : f_star 0 = 0) (hf0 : f 0 = 0) (lam : ℂ) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hbdd : BddBelow ((fun z : ℂ ↦ (lam * f_star z / z).re) '' Metric.sphere (0 : ℂ) r)) :
    sInf ((fun z : ℂ ↦ (lam * f_star z / z).re) '' Metric.sphere (0 : ℂ) r) ≤
    sInf ((fun z : ℂ ↦ (lam * f z / z).re) '' Metric.sphere (0 : ℂ) r) := by
  have hrew : ∀ g : ℂ → ℂ, g 0 = 0 →
      (fun z : ℂ ↦ (lam * dslope g 0 z).re) '' Metric.sphere (0 : ℂ) r =
      (fun z : ℂ ↦ (lam * g z / z).re) '' Metric.sphere (0 : ℂ) r := fun g hg0 ↦
    image_congr fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; linarith [hr.1]
      rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero, mul_div_assoc]
  rw [← hrew f_star hf_star0, ← hrew f hf0]
  exact h.csInf_sphere_le hf lam ⟨hr.1.le, hr.2⟩ (by rwa [hrew f_star hf_star0])

end TotallyExtremalAPI

private lemma bddBelow_re_mul_dslope_sphere {f_star : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ (dslope f_star 0) (Metric.ball (0 : ℂ) 1)) (lam : ℂ) {r : ℝ}
    (hr : r < 1) :
    BddBelow ((fun z : ℂ ↦ (lam * dslope f_star 0 z).re) '' Metric.sphere (0 : ℂ) r) :=
  ((isCompact_sphere (0 : ℂ) r).image_of_continuousOn
    (Complex.continuous_re.comp_continuousOn ((continuousOn_const.mul hdiff.continuousOn).mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball hr))))).bddBelow

private lemma csInf_re_mul_dslope_sphere_le_apply_of_isSubordinate {f f_star : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ (dslope f_star 0) (Metric.ball (0 : ℂ) 1))
    (hsub : IsSubordinate (dslope f 0) (dslope f_star 0)) (lam : ℂ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    sInf ((fun w : ℂ ↦ (lam * dslope f_star 0 w).re) '' Metric.sphere (0 : ℂ) r) ≤
    (lam * dslope f 0 z).re := by
  have hbdd := bddBelow_re_mul_dslope_sphere hdiff lam hr.2
  rcases hr.1.eq_or_lt with rfl | hrpos
  · rw [mem_sphere_zero_iff_norm, norm_eq_zero] at hz
    subst hz
    rw [hsub.map_zero_eq]
    exact csInf_le hbdd ⟨0, by simp, rfl⟩
  · obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hr.2)
    rw [heq hz_ball, Function.comp_apply]
    have hω_mem : ω z ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball (0 : ℂ) hrpos.ne', mem_closedBall_zero_iff]
      exact (hω.norm_le_norm hz_ball).trans_eq (mem_sphere_zero_iff_norm.mp hz)
    set m : ℝ := sInf ((fun w : ℂ ↦ (lam * dslope f_star 0 w).re) '' Metric.sphere (0 : ℂ) r)
    have hF_diff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (-(lam * dslope f_star 0 w)))
        (Metric.ball (0 : ℂ) 1) :=
      Complex.differentiable_exp.comp_differentiableOn ((hdiff.const_mul lam).neg)
    have hF_dc : DiffContOnCl ℂ (fun w : ℂ ↦ Complex.exp (-(lam * dslope f_star 0 w)))
        (Metric.ball (0 : ℂ) r) :=
      ⟨hF_diff.mono (ball_subset_ball hr.2.le), hF_diff.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2))⟩
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r),
        ‖Complex.exp (-(lam * dslope f_star 0 w))‖ ≤ Real.exp (-m) := fun w hw ↦ by
      rw [Complex.norm_exp, neg_re]
      exact Real.exp_le_exp.mpr
        (neg_le_neg (csInf_le hbdd ⟨w, frontier_ball_subset_sphere hw, rfl⟩))
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_dc hfront hω_mem
    rw [Complex.norm_exp, neg_re, Real.exp_le_exp, neg_le_neg_iff] at hbound
    exact hbound

/-- **Directional sphere infimum inequality under subordination.** If `dslope f_star 0` is
holomorphic on `Metric.ball (0 : ℂ) 1` and `IsSubordinate (dslope f 0) (dslope f_star 0)`, then for
every direction `lam : ℂ` and radius `r ∈ [0, 1)`, the infimum of `Re (lam * dslope f_star 0 z)`
over `Metric.sphere 0 r` bounds that of `Re (lam * dslope f 0 z)` from below. -/
theorem csInf_re_mul_dslope_sphere_le_of_isSubordinate {f f_star : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ (dslope f_star 0) (Metric.ball (0 : ℂ) 1))
    (hsub : IsSubordinate (dslope f 0) (dslope f_star 0)) (lam : ℂ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    sInf ((fun z : ℂ ↦ (lam * dslope f_star 0 z).re) '' Metric.sphere (0 : ℂ) r) ≤
    sInf ((fun z : ℂ ↦ (lam * dslope f 0 z).re) '' Metric.sphere (0 : ℂ) r) := by
  refine le_csInf ((sphere_zero_nonempty hr.1).image _) fun y hy ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hy
  exact csInf_re_mul_dslope_sphere_le_apply_of_isSubordinate hdiff hsub lam hr hz

/-- **Subordination criterion for total extremality.** If `f_star ∈ ℱ`, `dslope f_star 0` is
holomorphic on `Metric.ball (0 : ℂ) 1`, and `dslope f 0` is subordinate to `dslope f_star 0` for
every `f ∈ ℱ`, then `IsTotallyExtremalFor ℱ f_star`. -/
theorem isTotallyExtremalFor_of_forall_isSubordinate {ℱ : Set (ℂ → ℂ)} {f_star : ℂ → ℂ}
    (hmem : f_star ∈ ℱ) (hdiff : DifferentiableOn ℂ (dslope f_star 0) (Metric.ball (0 : ℂ) 1))
    (hsub : ∀ f ∈ ℱ, IsSubordinate (dslope f 0) (dslope f_star 0)) :
    IsTotallyExtremalFor ℱ f_star := by
  refine ⟨hmem, fun lam r hr f hf ↦ ?_⟩
  by_cases hr1 : r < 1
  · simp only [hr1, ↓reduceIte]
    have hbdd := bddBelow_re_mul_dslope_sphere hdiff lam hr1
    rw [show (fun z : ℂ ↦ ((lam * dslope f_star 0 z).re : EReal)) '' Metric.sphere (0 : ℂ) r =
        Real.toEReal '' ((fun z : ℂ ↦ (lam * dslope f_star 0 z).re) '' Metric.sphere (0 : ℂ) r) from
      (image_image ..).symm, sInf_toEReal_image_eq_coe ((sphere_zero_nonempty hr.1).image _) hbdd]
    refine le_sInf fun y hy ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hy
    exact EReal.coe_le_coe (csInf_re_mul_dslope_sphere_le_apply_of_isSubordinate
      hdiff (hsub f hf) lam ⟨hr.1, hr1⟩ hz)
  · simp only [hr1, ↓reduceIte]
    refine sInf_le_sInf fun y hy ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨w, hw, hweq⟩ := (hsub f hf).image_subset ⟨z, hz, rfl⟩
    exact ⟨w, hw, by dsimp only; rw [hweq]⟩

end TotallyExtremal

/-! ### Quadratic generator family and positive/negative witnesses -/

section Witnesses

/-- Concrete quadratic-perturbation family of normalized analytic functions whose difference
quotient `dslope f 0` stays within distance `s` of `1` throughout `Metric.ball (0 : ℂ) 1`. -/
def quadGeneratorFamily (s : ℝ) : Set (ℂ → ℂ) :=
  {f | IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖dslope f 0 z - 1‖ ≤ s}

/-- Definitional formula for `Complex.quadGeneratorFamily`. -/
theorem quadGeneratorFamily_def (s : ℝ) :
    quadGeneratorFamily s =
      {f | IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖dslope f 0 z - 1‖ ≤ s} := by
  rw [quadGeneratorFamily]

/-- Membership characterization for `Complex.quadGeneratorFamily`. -/
@[simp, grind =]
theorem mem_quadGeneratorFamily_iff {s : ℝ} {f : ℂ → ℂ} :
    f ∈ quadGeneratorFamily s ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖dslope f 0 z - 1‖ ≤ s := Iff.rfl

private lemma isNormalizedAnalytic_quad (s : ℝ) :
    IsNormalizedAnalytic (fun z : ℂ ↦ z + (s : ℂ) * z ^ 2) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w + (s : ℂ) * w ^ 2) (1 + (s : ℂ) * (2 * z)) z :=
    fun z ↦ by
      simpa using (hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul (s : ℂ))
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  simpa using (hd 0).deriv

private lemma dslope_quad (s : ℝ) (z : ℂ) :
    dslope (fun w : ℂ ↦ w + (s : ℂ) * w ^ 2) 0 z = 1 + (s : ℂ) * z := by
  by_cases hz : z = 0
  · subst hz; rw [(isNormalizedAnalytic_quad s).dslope_zero]; simp
  · rw [(isNormalizedAnalytic_quad s).dslope_eq_div hz]; field_simp [hz]

private lemma quad_mem_quadGeneratorFamily {s : ℝ} (hs : 0 ≤ s) :
    (fun z : ℂ ↦ z + (s : ℂ) * z ^ 2) ∈ quadGeneratorFamily s := by
  refine ⟨isNormalizedAnalytic_quad s, fun z hz ↦ ?_⟩
  rw [dslope_quad, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs]
  nlinarith [mem_ball_zero_iff.mp hz]

/-- Positive witness: `Complex.quadGeneratorFamily` forms a strict generator filtration on
`Set.Icc (0 : ℝ) (1 / 2)`. -/
theorem isStrictGeneratorFiltration_quadGeneratorFamily :
    IsStrictGeneratorFiltration (Set.Icc (0 : ℝ) (1 / 2)) quadGeneratorFamily := by
  refine isStrictGeneratorFiltration_of_filtrationBoundary_nonempty ⟨?_, ?_, ?_⟩ ?_
  · exact isConnected_Icc (by norm_num)
  · intro s hs f hf
    rw [mem_quadGeneratorFamily_iff] at hf
    refine isNormalizedGenerator_iff.mpr ⟨hf.1, isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr ⟨hf.1.differentiableOn_dslope, fun z hz ↦ ?_⟩,
        hf.1.dslope_zero⟩⟩
    have hre : (1 - dslope f 0 z).re ≤ ‖1 - dslope f 0 z‖ := Complex.re_le_norm _
    rw [sub_re, one_re, norm_sub_rev] at hre
    linarith [hf.2 z hz, hs.2]
  · intro s t _ _ hst f hf
    rw [mem_quadGeneratorFamily_iff] at hf ⊢
    exact ⟨hf.1, fun z hz ↦ (hf.2 z hz).trans hst⟩
  · intro t ht
    refine ⟨fun z : ℂ ↦ z + (t : ℂ) * z ^ 2, mem_filtrationBoundary_iff.mpr
      ⟨quad_mem_quadGeneratorFamily ht.1, fun s hs hst hmem ↦ ?_⟩⟩
    have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
    set r : ℝ := (1 + s / t) / 2 with hr_def
    have hst_lt : s / t < 1 := (div_lt_one htpos).mpr hst
    have hr_pos : 0 < r := by linarith [div_nonneg hs.1 htpos.le]
    have hz_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]; linarith
    have hle := (mem_quadGeneratorFamily_iff.mp hmem).2 (r : ℂ) hz_ball
    rw [dslope_quad, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htpos, abs_of_pos hr_pos] at hle
    have htr : t * r = (t + s) / 2 := by rw [hr_def]; field_simp [htpos.ne']
    linarith

/-- Positive witness: `z ↦ z + s * z ^ 2` is totally extremal for `Complex.quadGeneratorFamily s`
for every `0 ≤ s`. -/
theorem isTotallyExtremalFor_quadGeneratorFamily {s : ℝ} (hs : 0 ≤ s) :
    IsTotallyExtremalFor (quadGeneratorFamily s) (fun z : ℂ ↦ z + (s : ℂ) * z ^ 2) := by
  refine isTotallyExtremalFor_of_forall_isSubordinate (quad_mem_quadGeneratorFamily hs)
    (isNormalizedAnalytic_quad s).differentiableOn_dslope fun f hf ↦ ?_
  rw [mem_quadGeneratorFamily_iff] at hf
  rcases hs.eq_or_lt with rfl | hspos
  · refine isSubordinate_iff.mpr ⟨id, isSchwarzMap_id, fun z hz ↦ ?_⟩
    have h0 : ‖dslope f 0 z - 1‖ = 0 := le_antisymm (hf.2 z hz) (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at h0
    rw [Function.comp_apply, id_eq, dslope_quad, h0]
    simp
  · let ω : ℂ → ℂ := fun z ↦ (dslope f 0 z - 1) / (s : ℂ)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
    have hω_diff : DifferentiableOn ℂ ω (Metric.ball (0 : ℂ) 1) :=
      (hf.1.differentiableOn_dslope.sub (differentiableOn_const 1)).div_const (s : ℂ)
    have hω0 : ω 0 = 0 := by simp [ω, hf.1.deriv_zero]
    have hω_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ 1 := fun z hz ↦ by
      simp only [ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
      exact (div_le_one hspos).mpr (hf.2 z hz)
    have hω_maps : Set.MapsTo ω (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hω_le z hz) fun hmax ↦ ?_
      have hismax : IsMaxOn (norm ∘ ω) (Metric.ball (0 : ℂ) 1) z := fun w hw ↦ by
        simp only [Function.comp_apply, hmax]; exact hω_le w hw
      have h0eq : ω 0 = ω z := Complex.eq_const_of_exists_max hω_diff hz hismax
        (mem_ball_self one_pos)
      rw [hω0] at h0eq
      rw [← h0eq, norm_zero] at hmax
      exact zero_ne_one hmax
    refine isSubordinate_iff.mpr ⟨ω, isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩, fun z _ ↦ ?_⟩
    simp only [Function.comp_apply, dslope_quad, ω]
    field_simp [hs_ne]
    ring

/-- Positive witness: `Complex.quadGeneratorFamily` on `Set.Icc (0 : ℝ) (1 / 2)` admits the
totally extremal net `s ↦ (z ↦ z + s * z ^ 2)`. -/
theorem admitsTotallyExtremalNet_quadGeneratorFamily :
    AdmitsTotallyExtremalNet (Set.Icc (0 : ℝ) (1 / 2)) quadGeneratorFamily
      (fun s z ↦ z + (s : ℂ) * z ^ 2) :=
  fun _ hs ↦ isTotallyExtremalFor_quadGeneratorFamily hs.1

/-- Positive witness: the constant singleton family `s ↦ {id}` is a generator filtration on
`Set.Icc (0 : ℝ) 1`. -/
theorem isGeneratorFiltration_const_id :
    IsGeneratorFiltration (Set.Icc (0 : ℝ) 1) (fun _ ↦ {id}) :=
  ⟨isConnected_Icc zero_le_one, fun _ _ _ hf ↦ (mem_singleton_iff.mp hf).symm ▸
    isNormalizedGenerator_id, fun _ _ _ _ _ ↦ Subset.rfl⟩

/-- Negative witness: the constant singleton family `s ↦ {id}` on `Set.Icc (0 : ℝ) 1` is not a
strict generator filtration. -/
theorem not_isStrictGeneratorFiltration_const_id :
    ¬ IsStrictGeneratorFiltration (Set.Icc (0 : ℝ) 1) (fun _ ↦ {id}) := fun h ↦
  (h.ssubset (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one).ne rfl

/-- Negative witness: the constant family `s ↦ {fun _ ↦ 0}` is not a generator filtration on
`Set.Icc (0 : ℝ) 1`. -/
theorem not_isGeneratorFiltration_const_zero :
    ¬ IsGeneratorFiltration (Set.Icc (0 : ℝ) 1) (fun _ ↦ {fun _ ↦ 0}) := fun h ↦
  not_isNormalizedAnalytic_const 0
    (h.isNormalizedGenerator (left_mem_Icc.mpr zero_le_one) rfl).isNormalizedAnalytic

/-- Negative witness: `id` is not totally extremal for `Complex.quadGeneratorFamily (1 / 2)`. -/
theorem not_isTotallyExtremalFor_quadGeneratorFamily_id :
    ¬ IsTotallyExtremalFor (quadGeneratorFamily (1 / 2)) id := by
  intro h
  let q : ℂ → ℂ := fun w ↦ w + ((1 / 2 : ℝ) : ℂ) * w ^ 2
  have hmem : q ∈ quadGeneratorFamily (1 / 2) := quad_mem_quadGeneratorFamily (by norm_num)
  have hid_dslope : ∀ z : ℂ, dslope id 0 z = 1 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact isNormalizedAnalytic_id.dslope_zero
    · rw [isNormalizedAnalytic_id.dslope_eq_div hz, id_eq, div_self hz]
  have hbdd := bddBelow_re_mul_dslope_sphere isNormalizedAnalytic_id.differentiableOn_dslope 1
    (r := 1 / 2) (by norm_num)
  have hle := h.csInf_sphere_le hmem 1 (r := 1 / 2) (by norm_num) hbdd
  have himg : (fun z : ℂ ↦ ((1 : ℂ) * dslope id 0 z).re) '' Metric.sphere (0 : ℂ) (1 / 2) =
      {(1 : ℝ)} := by
    ext x
    simp only [mem_image, hid_dslope, mul_one, one_re, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦
      let ⟨z, hz⟩ := sphere_zero_nonempty (r := 1 / 2) (by norm_num); ⟨z, hz, hx.symm⟩⟩
  have hbdd_q := bddBelow_re_mul_dslope_sphere
    (isNormalizedAnalytic_quad (1 / 2)).differentiableOn_dslope 1 (r := 1 / 2) (by norm_num)
  have hneg_mem : (-(1 / 2 : ℂ)) ∈ Metric.sphere (0 : ℂ) (1 / 2) := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; norm_num
  have hrhs : sInf ((fun z : ℂ ↦ ((1 : ℂ) * dslope q 0 z).re) ''
      Metric.sphere (0 : ℂ) (1 / 2)) ≤ 3 / 4 :=
    (csInf_le hbdd_q ⟨-(1 / 2 : ℂ), hneg_mem, rfl⟩).trans_eq
      (by dsimp only [q]; rw [dslope_quad]; norm_num)
  rw [himg, csInf_singleton] at hle
  linarith

/-- Negative witness: `Complex.quadGeneratorFamily` on `Set.Icc (0 : ℝ) (1 / 2)` does not admit
the constant net `s ↦ id` as a totally extremal net. -/
theorem not_admitsTotallyExtremalNet_quadGeneratorFamily_id :
    ¬ AdmitsTotallyExtremalNet (Set.Icc (0 : ℝ) (1 / 2)) quadGeneratorFamily (fun _ ↦ id) :=
  fun h ↦ not_isTotallyExtremalFor_quadGeneratorFamily_id (h (1 / 2) (by norm_num))

/-- Positive non-vacuity witness for `Complex.IsGeneratorFiltration`. -/
theorem exists_isGeneratorFiltration :
    ∃ (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)), IsGeneratorFiltration J 𝔉 :=
  ⟨Set.Icc 0 1, fun _ ↦ {id}, isGeneratorFiltration_const_id⟩

/-- Negative non-tautology witness for `Complex.IsGeneratorFiltration`. -/
theorem exists_not_isGeneratorFiltration :
    ∃ (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)), ¬ IsGeneratorFiltration J 𝔉 :=
  ⟨Set.Icc 0 1, fun _ ↦ {fun _ ↦ 0}, not_isGeneratorFiltration_const_zero⟩

/-- Positive non-vacuity witness for `Complex.IsStrictGeneratorFiltration`. -/
theorem exists_isStrictGeneratorFiltration :
    ∃ (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)), IsStrictGeneratorFiltration J 𝔉 :=
  ⟨Set.Icc 0 (1 / 2), quadGeneratorFamily, isStrictGeneratorFiltration_quadGeneratorFamily⟩

/-- Negative non-tautology witness for `Complex.IsStrictGeneratorFiltration`. -/
theorem exists_not_isStrictGeneratorFiltration :
    ∃ (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)), ¬ IsStrictGeneratorFiltration J 𝔉 :=
  ⟨Set.Icc 0 1, fun _ ↦ {id}, not_isStrictGeneratorFiltration_const_id⟩

/-- Positive non-vacuity witness for `Complex.IsTotallyExtremalFor`. -/
theorem exists_isTotallyExtremalFor :
    ∃ (ℱ : Set (ℂ → ℂ)) (f_star : ℂ → ℂ), IsTotallyExtremalFor ℱ f_star :=
  ⟨quadGeneratorFamily (1 / 2), fun z ↦ z + ((1 / 2 : ℝ) : ℂ) * z ^ 2,
    isTotallyExtremalFor_quadGeneratorFamily (by norm_num)⟩

/-- Negative non-tautology witness for `Complex.IsTotallyExtremalFor`. -/
theorem exists_not_isTotallyExtremalFor :
    ∃ (ℱ : Set (ℂ → ℂ)) (f_star : ℂ → ℂ), ¬ IsTotallyExtremalFor ℱ f_star :=
  ⟨quadGeneratorFamily (1 / 2), id, not_isTotallyExtremalFor_quadGeneratorFamily_id⟩

/-- Positive non-vacuity witness for `Complex.AdmitsTotallyExtremalNet`. -/
theorem exists_admitsTotallyExtremalNet :
    ∃ (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) (f_star : ℝ → ℂ → ℂ),
      AdmitsTotallyExtremalNet J 𝔉 f_star :=
  ⟨Set.Icc 0 (1 / 2), quadGeneratorFamily, fun s z ↦ z + (s : ℂ) * z ^ 2,
    admitsTotallyExtremalNet_quadGeneratorFamily⟩

/-- Negative non-tautology witness for `Complex.AdmitsTotallyExtremalNet`. -/
theorem exists_not_admitsTotallyExtremalNet :
    ∃ (J : Set ℝ) (𝔉 : ℝ → Set (ℂ → ℂ)) (f_star : ℝ → ℂ → ℂ),
      ¬ AdmitsTotallyExtremalNet J 𝔉 f_star :=
  ⟨Set.Icc 0 (1 / 2), quadGeneratorFamily, fun _ ↦ id,
    not_admitsTotallyExtremalNet_quadGeneratorFamily_id⟩

end Witnesses

end Complex
