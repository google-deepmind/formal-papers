module

public import PaperLib.Analysis.Sobolev.ExpWeightMeasure
public import PaperLib.Analysis.Sobolev.HalfLineW21.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Calculus on `W^{2,1}_{loc}((0, ∞); F)` and `W^{2,∞}((0, T); F)` Embedding

This module develops double-primitive reconstruction (`halfLineW21FromSecondDeriv`), vector-space
closure and linearity of traces and weak derivatives, positive time-scaling `t ↦ b * t` (`b > 0`),
and the bounded-interval second-order Sobolev space `W^{2,∞}((0, T); F)` (`HasW2InfDerivOn` and
`IsW2InfOn`), together with the sharp embedding of `W^{2,1}_{loc}((0, ∞); F)` functions having
essentially bounded second derivative on `(0, T)` into `W^{2,∞}((0, T); F)` and negative
separation witnesses.

All results are proved for an arbitrary real Banach space `F : Type*` under standard Lean axioms.

## Main declarations

* `MeasureTheory.halfLineW21FromSecondDeriv`: iterated integral reconstruction from boundary traces
  `(u₀, v₀)` and weak second derivative `g`.
* `MeasureTheory.HasHalfLineW21LocDeriv.add`, `.smul`, `MeasureTheory.IsHalfLineW21Loc.add`,
  `.smul`, `.neg`, `.sub`, and trace/derivative linearity identities.
* `MeasureTheory.IsHalfLineW21Loc.hasHalfLineW21LocDeriv_scale`,
  `MeasureTheory.IsHalfLineW21Loc.scale`, and scaled trace/representative formulas.
* `MeasureTheory.HasW2InfDerivOn`, `MeasureTheory.IsW2InfOn`,
  `MeasureTheory.IsHalfLineW21Loc.hasW2InfDerivOn_of_memLp_secondDeriv`,
  `MeasureTheory.IsHalfLineW21Loc.isW2InfOn_of_memLp_secondDeriv`: bounded-interval `W^{2,∞}`
  predicates and embedding from `W^{2,1}_{loc}((0, ∞); F)`.
* `MeasureTheory.exists_isHalfLineW21Loc_not_isW2InfOn`, `MeasureTheory.not_isW2InfOn_step`:
  sharpness witnesses separating `W^{2,1}_{loc}` from `W^{2,∞}` and excluding jump steps.

## References

* Edoardo Mainini, Danilo Percivale, *Newton's second law as limit of variational problems*,
  arXiv:2304.15007 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace MeasureTheory

section HalfLineW21Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma continuousOn_add_intervalIntegral_of_forall_Ioo (u₀ : F) {g : ℝ → F}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    ContinuousOn (fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, g s) (Ici 0) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hii : IntervalIntegrable g volume 0 (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hg (t + 1) hT)
  have hprim : ContinuousOn (fun x ↦ u₀ + ∫ s in (0 : ℝ)..x, g s) (Icc 0 (t + 1)) :=
    continuousOn_const.add (by
      simpa only [uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' hii left_mem_uIcc)
  have hIcc : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hprim t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hIcc

private lemma hasWeakLineDerivOn_Ioi_of_intervalIntegral [CompleteSpace F] (c : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ c + ∫ s in (0 : ℝ)..t, g s) g 1 := by
  refine hasWeakLineDerivOn_Ioi_of_forall_Ioo fun T hT ↦ ?_
  have h1 := TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := 1) c
  have h2 := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := 0) (b := T) (hg T hT)
  exact (h1.add h2).congr_ae_deriv (EventuallyEq.of_eq (zero_add g))

/-! ### Double-primitive reconstruction -/

/-- Iterated primitive reconstructing a function in `W^{2,1}_{loc}((0, ∞); F)` with prescribed
boundary traces `(u₀, v₀)` and weak second derivative `g`. -/
def halfLineW21FromSecondDeriv (u₀ v₀ : F) (g : ℝ → F) (t : ℝ) : F :=
  u₀ + ∫ s in (0 : ℝ)..t, (v₀ + ∫ r in (0 : ℝ)..s, g r)

/-- Definitional expansion of `halfLineW21FromSecondDeriv`. -/
theorem halfLineW21FromSecondDeriv_def (u₀ v₀ : F) (g : ℝ → F) (t : ℝ) :
    halfLineW21FromSecondDeriv u₀ v₀ g t =
      u₀ + ∫ s in (0 : ℝ)..t, (v₀ + ∫ r in (0 : ℝ)..s, g r) := by
  rfl

/-- At `t = 0`, `halfLineW21FromSecondDeriv u₀ v₀ g 0 = u₀`. -/
@[simp, grind =]
theorem halfLineW21FromSecondDeriv_zero (u₀ v₀ : F) (g : ℝ → F) :
    halfLineW21FromSecondDeriv u₀ v₀ g 0 = u₀ := by
  simp [halfLineW21FromSecondDeriv_def]

/-- If `g` is integrable on `(0, T)` for every `T > 0`, then `halfLineW21FromSecondDeriv u₀ v₀ g`
belongs to `W^{2,1}_{loc}((0, ∞); F)` with weak first derivative `t ↦ v₀ + ∫ r in 0..t, g r` and
weak second derivative `g`. -/
theorem hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    HasHalfLineW21LocDeriv (halfLineW21FromSecondDeriv u₀ v₀ g)
      (fun t ↦ v₀ + ∫ r in (0 : ℝ)..t, g r) g := by
  let u₁ : ℝ → F := fun t ↦ v₀ + ∫ r in (0 : ℝ)..t, g r
  have h1_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u₁ g 1 :=
    hasWeakLineDerivOn_Ioi_of_intervalIntegral v₀ hg
  have hu₁_int : ∀ T : ℝ, 0 < T → IntegrableOn u₁ (Ioo 0 T) volume := fun T _ ↦
    ((continuousOn_add_intervalIntegral_of_forall_Ioo v₀ hg).mono
      Icc_subset_Ici_self |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h0_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (halfLineW21FromSecondDeriv u₀ v₀ g) u₁ 1 := by
    have heq : (fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, u₁ s) = halfLineW21FromSecondDeriv u₀ v₀ g :=
      funext fun t ↦ (halfLineW21FromSecondDeriv_def u₀ v₀ g t).symm
    rw [← heq]
    exact hasWeakLineDerivOn_Ioi_of_intervalIntegral u₀ hu₁_int
  exact (hasHalfLineW21LocDeriv_iff _ _ _).2 ⟨h0_weak, h1_weak, hg⟩

private lemma continuousOn_halfLineW21FromSecondDeriv (u₀ v₀ : F) {g : ℝ → F}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    ContinuousOn (halfLineW21FromSecondDeriv u₀ v₀ g) (Ici 0) := by
  let u₁ : ℝ → F := fun t ↦ v₀ + ∫ r in (0 : ℝ)..t, g r
  have hu₁_int : ∀ T : ℝ, 0 < T → IntegrableOn u₁ (Ioo 0 T) volume := fun T _ ↦
    ((continuousOn_add_intervalIntegral_of_forall_Ioo v₀ hg).mono
      Icc_subset_Ici_self |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have heq : halfLineW21FromSecondDeriv u₀ v₀ g = fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, u₁ s :=
    funext fun t ↦ halfLineW21FromSecondDeriv_def u₀ v₀ g t
  rw [heq]
  exact continuousOn_add_intervalIntegral_of_forall_Ioo u₀ hu₁_int

/-- `halfLineW21DerivTraceZero (halfLineW21FromSecondDeriv u₀ v₀ g) = v₀` whenever
`g ∈ L¹_{loc}([0, ∞); F)`. -/
theorem halfLineW21DerivTraceZero_halfLineW21FromSecondDeriv [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    halfLineW21DerivTraceZero (halfLineW21FromSecondDeriv u₀ v₀ g) = v₀ := by
  have hd := hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg
  have hu₁_cont := continuousOn_add_intervalIntegral_of_forall_Ioo v₀ hg
  have heq := eqOn_halfLineW21FirstDerivRep_of_continuousOn hd.isHalfLineW21Loc hu₁_cont
    hd.ae_eq_halfLineW21FirstDeriv
  simpa using (heq (mem_Ici.mpr le_rfl)).symm

/-- `halfLineW21TraceZero (halfLineW21FromSecondDeriv u₀ v₀ g) = u₀` whenever
`g ∈ L¹_{loc}([0, ∞); F)`. -/
theorem halfLineW21TraceZero_halfLineW21FromSecondDeriv [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    halfLineW21TraceZero (halfLineW21FromSecondDeriv u₀ v₀ g) = u₀ := by
  have hw := (hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg).isHalfLineW21Loc
  have heq := eqOn_halfLineW21Rep_of_continuousOn hw
    (continuousOn_halfLineW21FromSecondDeriv u₀ v₀ hg) (EventuallyEq.refl _ _)
  simpa using (heq (mem_Ici.mpr le_rfl)).symm

/-- `halfLineW21SecondDeriv (halfLineW21FromSecondDeriv u₀ v₀ g) =ᵐ g` on `(0, ∞)`. -/
theorem halfLineW21SecondDeriv_ae_eq_halfLineW21FromSecondDeriv [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    halfLineW21SecondDeriv (halfLineW21FromSecondDeriv u₀ v₀ g) =ᵐ[volume.restrict (Ioi 0)] g :=
  (hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg).ae_eq_halfLineW21SecondDeriv.symm

/-- `halfLineW21Rep (halfLineW21FromSecondDeriv u₀ v₀ g)` agrees with
`halfLineW21FromSecondDeriv u₀ v₀ g` everywhere on `[0, ∞)`. -/
theorem halfLineW21Rep_eqOn_halfLineW21FromSecondDeriv [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    EqOn (halfLineW21Rep (halfLineW21FromSecondDeriv u₀ v₀ g))
      (halfLineW21FromSecondDeriv u₀ v₀ g) (Ici 0) :=
  fun _ ht ↦ (eqOn_halfLineW21Rep_of_continuousOn
    (hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg).isHalfLineW21Loc
    (continuousOn_halfLineW21FromSecondDeriv u₀ v₀ hg) (EventuallyEq.refl _ _) ht).symm

/-- `halfLineW21FirstDerivRep (halfLineW21FromSecondDeriv u₀ v₀ g)` agrees with
`t ↦ v₀ + ∫ s in 0..t, g s` everywhere on `[0, ∞)`. -/
theorem halfLineW21FirstDerivRep_eqOn_halfLineW21FromSecondDeriv [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    EqOn (halfLineW21FirstDerivRep (halfLineW21FromSecondDeriv u₀ v₀ g))
      (fun t ↦ v₀ + ∫ s in (0 : ℝ)..t, g s) (Ici 0) := by
  have hd := hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg
  have hcont := continuousOn_add_intervalIntegral_of_forall_Ioo v₀ hg
  exact fun _ ht ↦ (eqOn_halfLineW21FirstDerivRep_of_continuousOn hd.isHalfLineW21Loc hcont
    hd.ae_eq_halfLineW21FirstDeriv ht).symm

/-- Taylor representation of `halfLineW21FromSecondDeriv` on `[0, ∞)`:
`halfLineW21FromSecondDeriv u₀ v₀ g t = u₀ + t • v₀ + ∫ s in 0..t, (t - s) • g s`. -/
theorem halfLineW21FromSecondDeriv_eq_taylor [CompleteSpace F] (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    halfLineW21FromSecondDeriv u₀ v₀ g t =
      u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • g s := by
  have hw := (hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg).isHalfLineW21Loc
  rw [← halfLineW21Rep_eqOn_halfLineW21FromSecondDeriv u₀ v₀ hg ht,
    halfLineW21Rep_eq_taylor_integral hw ht,
    halfLineW21TraceZero_halfLineW21FromSecondDeriv u₀ v₀ hg,
    halfLineW21DerivTraceZero_halfLineW21FromSecondDeriv u₀ v₀ hg]
  congr 1
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  refine intervalIntegral.integral_congr_ae ?_
  have hae : halfLineW21SecondDeriv (halfLineW21FromSecondDeriv u₀ v₀ g) =ᵐ[volume.restrict
      (Ioo 0 t)] g :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      (halfLineW21SecondDeriv_ae_eq_halfLineW21FromSecondDeriv u₀ v₀ hg)
  rw [restrict_Ioo_eq_restrict_Ioc] at hae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with s hs hmem
  rw [uIoc_of_le htpos.le] at hmem
  rw [hs hmem]

/-- Additivity of `halfLineW21FromSecondDeriv` on `[0, ∞)` in `(u₀, v₀, g)`. -/
theorem halfLineW21FromSecondDeriv_add [CompleteSpace F] (u₁ u₂ v₁ v₂ : F)
    {g₁ g₂ : ℝ → F}
    (hg₁ : ∀ T : ℝ, 0 < T → IntegrableOn g₁ (Ioo 0 T) volume)
    (hg₂ : ∀ T : ℝ, 0 < T → IntegrableOn g₂ (Ioo 0 T) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    halfLineW21FromSecondDeriv (u₁ + u₂) (v₁ + v₂) (fun s ↦ g₁ s + g₂ s) t =
      halfLineW21FromSecondDeriv u₁ v₁ g₁ t + halfLineW21FromSecondDeriv u₂ v₂ g₂ t := by
  have hg12 : ∀ T : ℝ, 0 < T → IntegrableOn (fun s ↦ g₁ s + g₂ s) (Ioo 0 T) volume :=
    fun T hT ↦ (hg₁ T hT).add (hg₂ T hT)
  rw [halfLineW21FromSecondDeriv_eq_taylor _ _ hg12 ht,
    halfLineW21FromSecondDeriv_eq_taylor _ _ hg₁ ht,
    halfLineW21FromSecondDeriv_eq_taylor _ _ hg₂ ht]
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hii1 : IntervalIntegrable (fun s ↦ (t - s) • g₁ s) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le htpos.le).2 (hg₁ t htpos)).continuousOn_smul
      (continuous_const.sub continuous_id).continuousOn
  have hii2 : IntervalIntegrable (fun s ↦ (t - s) • g₂ s) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le htpos.le).2 (hg₂ t htpos)).continuousOn_smul
      (continuous_const.sub continuous_id).continuousOn
  have hsmul : (fun s ↦ (t - s) • (g₁ s + g₂ s)) =
      fun s ↦ (t - s) • g₁ s + (t - s) • g₂ s := by
    funext s
    exact smul_add (t - s) (g₁ s) (g₂ s)
  rw [hsmul, intervalIntegral.integral_add hii1 hii2, smul_add]
  abel

/-- Scalar homogeneity of `halfLineW21FromSecondDeriv` on `[0, ∞)` in `(u₀, v₀, g)`. -/
theorem halfLineW21FromSecondDeriv_smul [CompleteSpace F] (c : ℝ) (u₀ v₀ : F)
    {g : ℝ → F} (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    halfLineW21FromSecondDeriv (c • u₀) (c • v₀) (fun s ↦ c • g s) t =
      c • halfLineW21FromSecondDeriv u₀ v₀ g t := by
  have hcg : ∀ T : ℝ, 0 < T → IntegrableOn (fun s ↦ c • g s) (Ioo 0 T) volume :=
    fun T hT ↦ (hg T hT).smul c
  rw [halfLineW21FromSecondDeriv_eq_taylor _ _ hcg ht,
    halfLineW21FromSecondDeriv_eq_taylor _ _ hg ht]
  have hfun : (fun s ↦ (t - s) • (c • g s)) = fun s ↦ c • ((t - s) • g s) := by
    funext s
    rw [smul_comm]
  rw [hfun, intervalIntegral.integral_smul, smul_add, smul_add, smul_comm c t v₀]

/-! ### Vector-space closure and linearity of traces and derivatives -/

/-- `HasHalfLineW21LocDeriv` is closed under pointwise addition. -/
theorem HasHalfLineW21LocDeriv.add {u v u' v' u'' v'' : ℝ → F}
    (hu : HasHalfLineW21LocDeriv u u' u'') (hv : HasHalfLineW21LocDeriv v v' v'') :
    HasHalfLineW21LocDeriv (u + v) (u' + v') (u'' + v'') :=
  (hasHalfLineW21LocDeriv_iff _ _ _).2
    ⟨hu.first_weak.add hv.first_weak, hu.second_weak.add hv.second_weak,
      fun _ hT ↦ (hu.integrableOn_Ioo hT).add (hv.integrableOn_Ioo hT)⟩

/-- `HasHalfLineW21LocDeriv` is closed under real scalar multiplication. -/
theorem HasHalfLineW21LocDeriv.smul {u u' u'' : ℝ → F}
    (hu : HasHalfLineW21LocDeriv u u' u'') (c : ℝ) :
    HasHalfLineW21LocDeriv (c • u) (c • u') (c • u'') :=
  (hasHalfLineW21LocDeriv_iff _ _ _).2
    ⟨hu.first_weak.const_smul c, hu.second_weak.const_smul c,
      fun _ hT ↦ (hu.integrableOn_Ioo hT).smul c⟩

/-- `IsHalfLineW21Loc` is closed under pointwise addition. -/
theorem IsHalfLineW21Loc.add {u v : ℝ → F} (hu : IsHalfLineW21Loc u) (hv : IsHalfLineW21Loc v) :
    IsHalfLineW21Loc (u + v) :=
  (hu.hasHalfLineW21LocDeriv.add hv.hasHalfLineW21LocDeriv).isHalfLineW21Loc

/-- `IsHalfLineW21Loc` is closed under real scalar multiplication. -/
theorem IsHalfLineW21Loc.smul {u : ℝ → F} (hu : IsHalfLineW21Loc u) (c : ℝ) :
    IsHalfLineW21Loc (c • u) :=
  (hu.hasHalfLineW21LocDeriv.smul c).isHalfLineW21Loc

/-- `IsHalfLineW21Loc` is closed under negation. -/
theorem IsHalfLineW21Loc.neg {u : ℝ → F} (hu : IsHalfLineW21Loc u) : IsHalfLineW21Loc (-u) := by
  simpa using hu.smul (-1)

/-- `IsHalfLineW21Loc` is closed under pointwise subtraction. -/
theorem IsHalfLineW21Loc.sub {u v : ℝ → F} (hu : IsHalfLineW21Loc u) (hv : IsHalfLineW21Loc v) :
    IsHalfLineW21Loc (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- `halfLineW21TraceZero (u + v) = halfLineW21TraceZero u + halfLineW21TraceZero v`. -/
theorem halfLineW21TraceZero_add {u v : ℝ → F} (hu : IsHalfLineW21Loc u)
    (hv : IsHalfLineW21Loc v) :
    halfLineW21TraceZero (u + v) = halfLineW21TraceZero u + halfLineW21TraceZero v := by
  have hae : halfLineW21Rep u + halfLineW21Rep v =ᵐ[volume.restrict (Ioi 0)] u + v :=
    ((ae_eq_halfLineW21Rep hu).symm).add ((ae_eq_halfLineW21Rep hv).symm)
  have heq := eqOn_halfLineW21Rep_of_continuousOn (hu.add hv)
    ((continuousOn_halfLineW21Rep hu).add (continuousOn_halfLineW21Rep hv)) hae
  simpa using (heq (mem_Ici.mpr le_rfl)).symm

/-- `halfLineW21DerivTraceZero (u + v) =
halfLineW21DerivTraceZero u + halfLineW21DerivTraceZero v`. -/
theorem halfLineW21DerivTraceZero_add {u v : ℝ → F} (hu : IsHalfLineW21Loc u)
    (hv : IsHalfLineW21Loc v) :
    halfLineW21DerivTraceZero (u + v) =
      halfLineW21DerivTraceZero u + halfLineW21DerivTraceZero v := by
  have hw := (hu.hasHalfLineW21LocDeriv.add hv.hasHalfLineW21LocDeriv).ae_eq_halfLineW21FirstDeriv
  have hae : halfLineW21FirstDerivRep u + halfLineW21FirstDerivRep v =ᵐ[volume.restrict (Ioi 0)]
      halfLineW21FirstDeriv (u + v) :=
    (((halfLineW21FirstDeriv_ae_eq_rep hu).symm).add
      ((halfLineW21FirstDeriv_ae_eq_rep hv).symm)).trans hw
  have heq := eqOn_halfLineW21FirstDerivRep_of_continuousOn (hu.add hv)
    ((continuousOn_halfLineW21FirstDerivRep hu).add (continuousOn_halfLineW21FirstDerivRep hv)) hae
  simpa using (heq (mem_Ici.mpr le_rfl)).symm

/-- `halfLineW21SecondDeriv (u + v) =ᵐ halfLineW21SecondDeriv u + halfLineW21SecondDeriv v` on
`(0, ∞)`. -/
theorem halfLineW21SecondDeriv_ae_eq_add {u v : ℝ → F} (hu : IsHalfLineW21Loc u)
    (hv : IsHalfLineW21Loc v) :
    halfLineW21SecondDeriv (u + v) =ᵐ[volume.restrict (Ioi 0)]
      halfLineW21SecondDeriv u + halfLineW21SecondDeriv v :=
  (hu.hasHalfLineW21LocDeriv.add hv.hasHalfLineW21LocDeriv).ae_eq_halfLineW21SecondDeriv.symm

/-- `halfLineW21TraceZero (c • u) = c • halfLineW21TraceZero u`. -/
theorem halfLineW21TraceZero_smul {u : ℝ → F} (hu : IsHalfLineW21Loc u) (c : ℝ) :
    halfLineW21TraceZero (c • u) = c • halfLineW21TraceZero u := by
  have hae : (fun t ↦ c • halfLineW21Rep u t) =ᵐ[volume.restrict (Ioi 0)] c • u :=
    ((ae_eq_halfLineW21Rep hu).symm).const_smul c
  have heq := eqOn_halfLineW21Rep_of_continuousOn (hu.smul c)
    ((continuousOn_halfLineW21Rep hu).const_smul c) hae
  simpa using (heq (mem_Ici.mpr le_rfl)).symm

/-- `halfLineW21DerivTraceZero (c • u) = c • halfLineW21DerivTraceZero u`. -/
theorem halfLineW21DerivTraceZero_smul {u : ℝ → F} (hu : IsHalfLineW21Loc u) (c : ℝ) :
    halfLineW21DerivTraceZero (c • u) = c • halfLineW21DerivTraceZero u := by
  have hw := (hu.hasHalfLineW21LocDeriv.smul c).ae_eq_halfLineW21FirstDeriv
  have hae : (fun t ↦ c • halfLineW21FirstDerivRep u t) =ᵐ[volume.restrict (Ioi 0)]
      halfLineW21FirstDeriv (c • u) :=
    (((halfLineW21FirstDeriv_ae_eq_rep hu).symm).const_smul c).trans hw
  have heq := eqOn_halfLineW21FirstDerivRep_of_continuousOn (hu.smul c)
    ((continuousOn_halfLineW21FirstDerivRep hu).const_smul c) hae
  simpa using (heq (mem_Ici.mpr le_rfl)).symm

/-- `halfLineW21SecondDeriv (c • u) =ᵐ c • halfLineW21SecondDeriv u` on `(0, ∞)`. -/
theorem halfLineW21SecondDeriv_ae_eq_smul {u : ℝ → F} (hu : IsHalfLineW21Loc u) (c : ℝ) :
    halfLineW21SecondDeriv (c • u) =ᵐ[volume.restrict (Ioi 0)]
      c • halfLineW21SecondDeriv u :=
  (hu.hasHalfLineW21LocDeriv.smul c).ae_eq_halfLineW21SecondDeriv.symm

/-- `halfLineW21TraceZero (u - v) = halfLineW21TraceZero u - halfLineW21TraceZero v`. -/
theorem halfLineW21TraceZero_sub {u v : ℝ → F} (hu : IsHalfLineW21Loc u)
    (hv : IsHalfLineW21Loc v) :
    halfLineW21TraceZero (u - v) = halfLineW21TraceZero u - halfLineW21TraceZero v := by
  rw [sub_eq_add_neg, halfLineW21TraceZero_add hu hv.neg,
    show (-v : ℝ → F) = (-1 : ℝ) • v by funext t; simp,
    halfLineW21TraceZero_smul hv (-1), neg_one_smul, sub_eq_add_neg]

/-- `halfLineW21DerivTraceZero (u - v) =
halfLineW21DerivTraceZero u - halfLineW21DerivTraceZero v`. -/
theorem halfLineW21DerivTraceZero_sub {u v : ℝ → F} (hu : IsHalfLineW21Loc u)
    (hv : IsHalfLineW21Loc v) :
    halfLineW21DerivTraceZero (u - v) =
      halfLineW21DerivTraceZero u - halfLineW21DerivTraceZero v := by
  rw [sub_eq_add_neg, halfLineW21DerivTraceZero_add hu hv.neg,
    show (-v : ℝ → F) = (-1 : ℝ) • v by funext t; simp,
    halfLineW21DerivTraceZero_smul hv (-1), neg_one_smul, sub_eq_add_neg]

/-- `halfLineW21SecondDeriv (u - v) =ᵐ halfLineW21SecondDeriv u - halfLineW21SecondDeriv v` on
`(0, ∞)`. -/
theorem halfLineW21SecondDeriv_ae_eq_sub {u v : ℝ → F} (hu : IsHalfLineW21Loc u)
    (hv : IsHalfLineW21Loc v) :
    halfLineW21SecondDeriv (u - v) =ᵐ[volume.restrict (Ioi 0)]
      halfLineW21SecondDeriv u - halfLineW21SecondDeriv v := by
  rw [sub_eq_add_neg]
  refine (halfLineW21SecondDeriv_ae_eq_add hu hv.neg).trans ?_
  filter_upwards [halfLineW21SecondDeriv_ae_eq_smul hv (-1)] with t ht
  have hv_eq : (-v : ℝ → F) = (-1 : ℝ) • v := by funext s; simp
  change halfLineW21SecondDeriv u t + halfLineW21SecondDeriv (-v) t =
    halfLineW21SecondDeriv u t - halfLineW21SecondDeriv v t
  have ht' : halfLineW21SecondDeriv ((-1 : ℝ) • v) t = (-1 : ℝ) • halfLineW21SecondDeriv v t := ht
  rw [hv_eq, ht', neg_one_smul, sub_eq_add_neg]

/-! ### Positive time scaling `t ↦ b * t` -/

omit [NormedSpace ℝ F] in
private lemma integrableOn_Ioo_comp_mul_left {g : ℝ → F} {b T : ℝ} (hb : 0 < b)
    (hg : IntegrableOn g (Ioo 0 (b * T)) volume) :
    IntegrableOn (fun t ↦ g (b * t)) (Ioo 0 T) volume := by
  have h1 : IntegrableOn ((Ioo (0 : ℝ) (b * T)).indicator g) (Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    exact hg.mono_measure Measure.restrict_le_self
  have h2 := (integrableOn_comp_mul_left_Ioi_iff
    ((Ioo (0 : ℝ) (b * T)).indicator g) hb).2 h1
  have h3 : IntegrableOn (fun t ↦ (Ioo (0 : ℝ) (b * T)).indicator g (b * t)) (Ioo 0 T) volume :=
    h2.mono_set Ioo_subset_Ioi_self
  refine h3.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hmem : b * t ∈ Ioo (0 : ℝ) (b * T) :=
    ⟨mul_pos hb ht.1, mul_lt_mul_of_pos_left ht.2 hb⟩
  exact Set.indicator_of_mem hmem g

/-- Time scaling `t ↦ b * t` (`b > 0`) preserves `W^{2,1}_{loc}` with exact scaled weak
derivatives `b • halfLineW21FirstDerivRep u (b * ·)` and
`(b ^ 2) • halfLineW21SecondDeriv u (b * ·)`. -/
theorem IsHalfLineW21Loc.hasHalfLineW21LocDeriv_scale {u : ℝ → F} (hu : IsHalfLineW21Loc u)
    {b : ℝ} (hb : 0 < b) :
    HasHalfLineW21LocDeriv (fun t ↦ u (b * t)) (fun t ↦ b • halfLineW21FirstDerivRep u (b * t))
      (fun t ↦ (b ^ 2) • halfLineW21SecondDeriv u (b * t)) := by
  have := hu.hasHalfLineW21LocDeriv.first_weak.completeSpace
  let g : ℝ → F := fun t ↦ (b ^ 2) • halfLineW21SecondDeriv u (b * t)
  have hg_int : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume := fun T hT ↦
    (integrableOn_Ioo_comp_mul_left hb
      (hu.hasHalfLineW21LocDeriv.integrableOn_Ioo (mul_pos hb hT))).smul (b ^ 2)
  have hd_from := hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv
    (halfLineW21TraceZero u) (b • halfLineW21DerivTraceZero u) hg_int
  have hw1_eq : (fun t ↦ b • halfLineW21DerivTraceZero u + ∫ r in (0 : ℝ)..t, g r) =
      fun t ↦ b • halfLineW21FirstDerivRep u (b * t) := by
    funext t
    have hcomp : ∫ r in (0 : ℝ)..t, g r =
        b • ∫ s in (0 : ℝ)..(b * t), halfLineW21SecondDeriv u s := by
      have hsub : (fun r ↦ g r) = fun r ↦ b • (b • halfLineW21SecondDeriv u (b * r)) := by
        funext r
        simp only [g, sq, mul_smul]
      rw [hsub, intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_mul_left (fun s ↦ b • halfLineW21SecondDeriv u s) hb.ne',
        mul_zero, intervalIntegral.integral_smul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    rw [hcomp, halfLineW21FirstDerivRep_eq_add_intervalIntegral, smul_add]
  have hw0_eq : halfLineW21FromSecondDeriv (halfLineW21TraceZero u)
      (b • halfLineW21DerivTraceZero u) g = fun t ↦ halfLineW21Rep u (b * t) := by
    funext t
    rw [halfLineW21FromSecondDeriv_def, hw1_eq]
    have hcomp : ∫ s in (0 : ℝ)..t, b • halfLineW21FirstDerivRep u (b * s) =
        ∫ r in (0 : ℝ)..(b * t), halfLineW21FirstDerivRep u r := by
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_mul_left (halfLineW21FirstDerivRep u) hb.ne',
        mul_zero, smul_inv_smul₀ hb.ne']
    rw [hcomp, halfLineW21Rep_eq_add_intervalIntegral]
  rw [hw0_eq, hw1_eq] at hd_from
  have hae : (fun t ↦ halfLineW21Rep u (b * t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ u (b * t) :=
    (ae_comp_mul_left_Ioi_iff hb).2 (ae_eq_halfLineW21Rep hu).symm
  exact hd_from.congr_ae hae

/-- Time scaling `t ↦ b * t` (`b > 0`) preserves `IsHalfLineW21Loc`. -/
theorem IsHalfLineW21Loc.scale {u : ℝ → F} (hu : IsHalfLineW21Loc u) {b : ℝ} (hb : 0 < b) :
    IsHalfLineW21Loc (fun t ↦ u (b * t)) :=
  (hu.hasHalfLineW21LocDeriv_scale hb).isHalfLineW21Loc

/-- On `[0, ∞)`, `halfLineW21Rep (fun t ↦ u (b * t)) t = halfLineW21Rep u (b * t)` for `b > 0`.
-/
theorem halfLineW21Rep_scale {u : ℝ → F} (hu : IsHalfLineW21Loc u) {b : ℝ} (hb : 0 < b)
    {t : ℝ} (ht : 0 ≤ t) :
    halfLineW21Rep (fun s ↦ u (b * s)) t = halfLineW21Rep u (b * t) := by
  have hcont : ContinuousOn (fun s ↦ halfLineW21Rep u (b * s)) (Ici 0) :=
    (continuousOn_halfLineW21Rep hu).comp (continuous_const.mul continuous_id).continuousOn
      fun s hs ↦ mul_nonneg hb.le (mem_Ici.mp hs)
  have hae : (fun s ↦ halfLineW21Rep u (b * s)) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ u (b * s) :=
    (ae_comp_mul_left_Ioi_iff hb).2 (ae_eq_halfLineW21Rep hu).symm
  exact (eqOn_halfLineW21Rep_of_continuousOn (hu.scale hb) hcont hae ht).symm

/-- On `[0, ∞)`, `halfLineW21FirstDerivRep (fun s ↦ u (b * s)) t =
b • halfLineW21FirstDerivRep u (b * t)` for `b > 0`. -/
theorem halfLineW21FirstDerivRep_scale {u : ℝ → F} (hu : IsHalfLineW21Loc u) {b : ℝ}
    (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    halfLineW21FirstDerivRep (fun s ↦ u (b * s)) t = b • halfLineW21FirstDerivRep u (b * t) := by
  have hd := hu.hasHalfLineW21LocDeriv_scale hb
  have hcont : ContinuousOn (fun s ↦ b • halfLineW21FirstDerivRep u (b * s)) (Ici 0) :=
    ((continuousOn_halfLineW21FirstDerivRep hu).comp
      (continuous_const.mul continuous_id).continuousOn
      fun s hs ↦ mul_nonneg hb.le (mem_Ici.mp hs)).const_smul b
  exact (eqOn_halfLineW21FirstDerivRep_of_continuousOn hd.isHalfLineW21Loc hcont
    hd.ae_eq_halfLineW21FirstDeriv ht).symm

/-- `halfLineW21TraceZero (fun t ↦ u (b * t)) = halfLineW21TraceZero u` for `b > 0`. -/
theorem halfLineW21TraceZero_scale {u : ℝ → F} (hu : IsHalfLineW21Loc u) {b : ℝ} (hb : 0 < b) :
    halfLineW21TraceZero (fun t ↦ u (b * t)) = halfLineW21TraceZero u := by
  simpa using halfLineW21Rep_scale hu hb le_rfl

/-- `halfLineW21DerivTraceZero (fun t ↦ u (b * t)) = b • halfLineW21DerivTraceZero u` for
`b > 0`. -/
theorem halfLineW21DerivTraceZero_scale {u : ℝ → F} (hu : IsHalfLineW21Loc u) {b : ℝ}
    (hb : 0 < b) :
    halfLineW21DerivTraceZero (fun t ↦ u (b * t)) = b • halfLineW21DerivTraceZero u := by
  simpa using halfLineW21FirstDerivRep_scale hu hb le_rfl

/-- `halfLineW21SecondDeriv (fun t ↦ u (b * t)) =ᵐ (b ^ 2) • halfLineW21SecondDeriv u (b * ·)`
on `(0, ∞)`. -/
theorem halfLineW21SecondDeriv_ae_eq_scale {u : ℝ → F} (hu : IsHalfLineW21Loc u) {b : ℝ}
    (hb : 0 < b) :
    halfLineW21SecondDeriv (fun t ↦ u (b * t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ (b ^ 2) • halfLineW21SecondDeriv u (b * t) :=
  (hu.hasHalfLineW21LocDeriv_scale hb).ae_eq_halfLineW21SecondDeriv.symm

/-! ### Bounded-interval `W^{2,∞}((0, T); F)` and `W^{2,1}_{loc}` embedding -/

/-- `HasW2InfDerivOn u u' u'' T` states that `T > 0`, `u'` is the weak first derivative of `u` on
`(0, T)`, `u''` is the weak first derivative of `u'` on `(0, T)`, and `u`, `u'`, and `u''` all
belong to `L^∞((0, T); F)`. -/
structure HasW2InfDerivOn (u u' u'' : ℝ → F) (T : ℝ) : Prop where
  /-- Positivity of the right endpoint `T`. -/
  pos : 0 < T
  /-- `u'` is the weak first derivative of `u` on `(0, T)`. -/
  first_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1
  /-- `u''` is the weak first derivative of `u'` on `(0, T)`. -/
  second_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1
  /-- `u` belongs to `L^∞((0, T); F)`. -/
  memLp_val : MemLp u ∞ (volume.restrict (Ioo 0 T))
  /-- `u'` belongs to `L^∞((0, T); F)`. -/
  memLp_first : MemLp u' ∞ (volume.restrict (Ioo 0 T))
  /-- `u''` belongs to `L^∞((0, T); F)`. -/
  memLp_second : MemLp u'' ∞ (volume.restrict (Ioo 0 T))

/-- Characterization of `HasW2InfDerivOn` as a conjunction of its fields. -/
theorem hasW2InfDerivOn_iff (u u' u'' : ℝ → F) (T : ℝ) :
    HasW2InfDerivOn u u' u'' T ↔
      0 < T ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1 ∧
        MemLp u ∞ (volume.restrict (Ioo 0 T)) ∧
        MemLp u' ∞ (volume.restrict (Ioo 0 T)) ∧
        MemLp u'' ∞ (volume.restrict (Ioo 0 T)) :=
  ⟨fun h ↦ ⟨h.pos, h.first_weak, h.second_weak, h.memLp_val, h.memLp_first, h.memLp_second⟩,
    fun ⟨hpos, h1, h2, h0, h1m, h2m⟩ ↦ ⟨hpos, h1, h2, h0, h1m, h2m⟩⟩

/-- Replacing `u` by an a.e.-equal function on `(0, T)` preserves `HasW2InfDerivOn`. -/
theorem HasW2InfDerivOn.congr_ae {u₁ u₂ u' u'' : ℝ → F} {T : ℝ}
    (h : HasW2InfDerivOn u₁ u' u'' T) (hae : u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂) :
    HasW2InfDerivOn u₂ u' u'' T :=
  ⟨h.pos, h.first_weak.congr_ae hae, h.second_weak, h.memLp_val.ae_eq hae, h.memLp_first,
    h.memLp_second⟩

/-- Any two weak first derivatives of `u` in `HasW2InfDerivOn` agree a.e. on `(0, T)`. -/
theorem HasW2InfDerivOn.first_ae_eq {u u₁' u₂' u₁'' u₂'' : ℝ → F} {T : ℝ}
    (h₁ : HasW2InfDerivOn u u₁' u₁'' T) (h₂ : HasW2InfDerivOn u u₂' u₂'' T) :
    u₁' =ᵐ[volume.restrict (Ioo 0 T)] u₂' :=
  h₁.first_weak.ae_eq h₂.first_weak

/-- Any two weak second derivatives of `u` in `HasW2InfDerivOn` agree a.e. on `(0, T)`. -/
theorem HasW2InfDerivOn.second_ae_eq {u u₁' u₂' u₁'' u₂'' : ℝ → F} {T : ℝ}
    (h₁ : HasW2InfDerivOn u u₁' u₁'' T) (h₂ : HasW2InfDerivOn u u₂' u₂'' T) :
    u₁'' =ᵐ[volume.restrict (Ioo 0 T)] u₂'' :=
  (h₁.second_weak.congr_ae (h₁.first_ae_eq h₂)).ae_eq h₂.second_weak

/-- Every `u` satisfying `HasW2InfDerivOn u u' u'' T` agrees a.e. on `(0, T)` with a continuous
function on `[0, T]`. -/
theorem HasW2InfDerivOn.exists_continuousOn_ae_eq {u u' u'' : ℝ → F} {T : ℝ}
    (h : HasW2InfDerivOn u u' u'' T) :
    ∃ v : ℝ → F, ContinuousOn v (Icc 0 T) ∧ u =ᵐ[volume.restrict (Ioo 0 T)] v :=
  h.first_weak.exists_continuousOn_ae_eq (h.memLp_first.integrable le_top)

/-- `IsW2InfOn u T` means `u` belongs to `W^{2,∞}((0, T); F)`. -/
def IsW2InfOn (u : ℝ → F) (T : ℝ) : Prop :=
  ∃ u' u'' : ℝ → F, HasW2InfDerivOn u u' u'' T

/-- Definitional characterization of `IsW2InfOn`. -/
theorem isW2InfOn_iff (u : ℝ → F) (T : ℝ) :
    IsW2InfOn u T ↔ ∃ u' u'' : ℝ → F, HasW2InfDerivOn u u' u'' T :=
  Iff.rfl

/-- Constructor for `IsW2InfOn` from `HasW2InfDerivOn`. -/
theorem HasW2InfDerivOn.isW2InfOn {u u' u'' : ℝ → F} {T : ℝ}
    (h : HasW2InfDerivOn u u' u'' T) : IsW2InfOn u T :=
  ⟨u', u'', h⟩

/-- A function in `W^{2,∞}((0, T); F)` requires `0 < T`. -/
theorem IsW2InfOn.pos {u : ℝ → F} {T : ℝ} (h : IsW2InfOn u T) : 0 < T := by
  obtain ⟨_, _, hw⟩ := h
  exact hw.pos

/-- Replacing `u` by an a.e.-equal function on `(0, T)` preserves `IsW2InfOn`. -/
theorem IsW2InfOn.congr_ae {u₁ u₂ : ℝ → F} {T : ℝ} (h : IsW2InfOn u₁ T)
    (hae : u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂) : IsW2InfOn u₂ T := by
  obtain ⟨u', u'', hw⟩ := h
  exact (hw.congr_ae hae).isW2InfOn

/-- Embedding of `W^{2,1}_{loc}((0, ∞); F)` into `W^{2,∞}((0, T); F)` when the second weak
derivative is essentially bounded on `(0, T)`. -/
theorem IsHalfLineW21Loc.hasW2InfDerivOn_of_memLp_secondDeriv {u : ℝ → F}
    (hu : IsHalfLineW21Loc u) {T : ℝ} (hT : 0 < T)
    (hmem : MemLp (halfLineW21SecondDeriv u) ∞ (volume.restrict (Ioo 0 T))) :
    HasW2InfDerivOn u (halfLineW21FirstDeriv u) (halfLineW21SecondDeriv u) T := by
  have hd := hu.hasHalfLineW21LocDeriv
  have h0_mem : MemLp u ∞ (volume.restrict (Ioo 0 T)) := by
    have hcont : ContinuousOn (halfLineW21Rep u) (Icc 0 T) :=
      (continuousOn_halfLineW21Rep hu).mono Icc_subset_Ici_self
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hrep_mem : MemLp (halfLineW21Rep u) ∞ (volume.restrict (Ioo 0 T)) := by
      refine memLp_top_of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hM t (Ioo_subset_Icc_self ht)
    exact hrep_mem.ae_eq
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (ae_eq_halfLineW21Rep hu).symm)
  have h1_mem : MemLp (halfLineW21FirstDeriv u) ∞ (volume.restrict (Ioo 0 T)) := by
    have hcont : ContinuousOn (halfLineW21FirstDerivRep u) (Icc 0 T) :=
      (continuousOn_halfLineW21FirstDerivRep hu).mono Icc_subset_Ici_self
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hrep_mem : MemLp (halfLineW21FirstDerivRep u) ∞ (volume.restrict (Ioo 0 T)) := by
      refine memLp_top_of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hM t (Ioo_subset_Icc_self ht)
    exact hrep_mem.ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      (halfLineW21FirstDeriv_ae_eq_rep hu).symm)
  exact ⟨hT, hd.first_weak.mono Ioo_subset_Ioi_self, hd.second_weak.mono Ioo_subset_Ioi_self,
    h0_mem, h1_mem, hmem⟩

/-- If `u ∈ W^{2,1}_{loc}((0, ∞); F)` has `halfLineW21SecondDeriv u ∈ L^∞((0, T); F)`, then
`u ∈ W^{2,∞}((0, T); F)`. -/
theorem IsHalfLineW21Loc.isW2InfOn_of_memLp_secondDeriv {u : ℝ → F}
    (hu : IsHalfLineW21Loc u) {T : ℝ} (hT : 0 < T)
    (hmem : MemLp (halfLineW21SecondDeriv u) ∞ (volume.restrict (Ioo 0 T))) :
    IsW2InfOn u T :=
  (hu.hasW2InfDerivOn_of_memLp_secondDeriv hT hmem).isW2InfOn

/-! ### Sharpness and separation witnesses -/

/-- The function `u(t) = (4 / 3) * t^(3/2) • v` (`t > 0`, `v ≠ 0`) has second derivative
`t^(-1/2) • v ∈ L¹_{loc}([0, ∞); F)` and therefore belongs to `W^{2,1}_{loc}((0, ∞); F)`,
whereas its second derivative is unbounded near `0` so `u ∉ W^{2,∞}((0, T); F)` for any
`T > 0`. -/
theorem exists_isHalfLineW21Loc_not_isW2InfOn [CompleteSpace F] {v : F} (hv : v ≠ 0) :
    ∃ u : ℝ → F, IsHalfLineW21Loc u ∧ ∀ {T : ℝ}, 0 < T → ¬ IsW2InfOn u T := by
  let g : ℝ → F := fun t ↦ (t ^ (-(1 / 2 : ℝ))) • v
  let u : ℝ → F := halfLineW21FromSecondDeriv 0 0 g
  have hg_loc : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume := by
    intro T hT
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioo 0 T) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 (by norm_num)
    exact hrpow.smul_const v
  have hu : IsHalfLineW21Loc u :=
    (hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv (0 : F) 0 hg_loc).isHalfLineW21Loc
  refine ⟨u, hu, fun {T} hT hu_inf ↦ ?_⟩
  obtain ⟨u', u'', hw⟩ := hu_inf
  have hd := hu.hasHalfLineW21LocDeriv
  have h1_ae : halfLineW21FirstDeriv u =ᵐ[volume.restrict (Ioo 0 T)] u' :=
    (hd.first_weak.mono Ioo_subset_Ioi_self).ae_eq hw.first_weak
  have h2_ae : halfLineW21SecondDeriv u =ᵐ[volume.restrict (Ioo 0 T)] u'' :=
    ((hd.second_weak.mono Ioo_subset_Ioi_self).congr_ae h1_ae).ae_eq hw.second_weak
  have h_sec_ae : g =ᵐ[volume.restrict (Ioo 0 T)] halfLineW21SecondDeriv u :=
    EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self (a := T))
      (halfLineW21SecondDeriv_ae_eq_halfLineW21FromSecondDeriv (0 : F) 0 hg_loc))
  have hg_ae : g =ᵐ[volume.restrict (Ioo 0 T)] u'' := h_sec_ae.trans h2_ae
  have hg_mem : MemLp g ∞ (volume.restrict (Ioo 0 T)) := hw.memLp_second.ae_eq hg_ae.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hg_ess : eLpNorm g ∞ (volume.restrict (Ioo 0 T)) < ∞ := hg_mem.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hg_mem.aestronglyMeasurable] at hg_ess
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖g t‖ₑ ≤ eLpNormEssSup g (volume.restrict (Ioo 0 T)) :=
    ae_le_eLpNormEssSup
  have hne_top : eLpNormEssSup g (volume.restrict (Ioo 0 T)) ≠ ∞ := hg_ess.ne
  set M : ℝ := (eLpNormEssSup g (volume.restrict (Ioo 0 T))).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = eLpNormEssSup g (volume.restrict (Ioo 0 T)) :=
    ENNReal.ofReal_toReal hne_top
  set r : ℝ := (‖v‖ / (M + 1)) ^ (2 : ℕ)
  set δ : ℝ := min (r / 2) T
  have hr_pos : 0 < r := by positivity
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) hT
  have hsub : Ioo 0 δ ⊆ Ioo 0 T := Ioo_subset_Ioo_right (min_le_right _ _)
  have hvol : volume (Ioo (0 : ℝ) δ) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hne : (ae (volume.restrict (Ioo 0 δ))).NeBot := ae_restrict_neBot.mpr hvol
  have hae_δ := ae_restrict_of_ae_restrict_of_subset hsub hae_le
  obtain ⟨t, ht_le, ht_mem⟩ := (hae_δ.and (ae_restrict_mem measurableSet_Ioo)).exists
  have ht_pos : 0 < t := ht_mem.1
  have ht_lt_r : t < r :=
    lt_of_lt_of_le ht_mem.2 (le_trans (min_le_left _ _) (half_lt_self hr_pos).le)
  have hnorm_le : ‖g t‖ ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM_nonneg, ofReal_norm, hM_eq]
    exact ht_le
  have hsqrt : (r : ℝ) ^ (-(1 / 2 : ℝ)) = (M + 1) / ‖v‖ := by
    have hpos_q : 0 < ‖v‖ / (M + 1) := by positivity
    rw [show r = (‖v‖ / (M + 1)) ^ (2 : ℝ) by norm_num [r],
      ← Real.rpow_mul hpos_q.le]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  have hrpow_gt : (r : ℝ) ^ (-(1 / 2 : ℝ)) < t ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg ht_pos ht_lt_r (by norm_num)
  have hgt : M + 1 < ‖g t‖ := by
    have hmul : (M + 1) / ‖v‖ * ‖v‖ < t ^ (-(1 / 2 : ℝ)) * ‖v‖ :=
      mul_lt_mul_of_pos_right (hsqrt ▸ hrpow_gt) hv_pos
    rw [div_mul_cancel₀ _ hv_pos.ne'] at hmul
    simpa [g, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] using hmul
  linarith

/-- A jump step function `1_{(1, ∞)} v` (`v ≠ 0`) does not belong to `W^{2,∞}((0, 2); F)`,
since every function in `W^{2,∞}((0, 2); F)` has a continuous representative on `[0, 2]`. -/
theorem not_isW2InfOn_step {v : F} (hv : v ≠ 0) :
    ¬ IsW2InfOn (Set.indicator (Ioi 1) (fun _ ↦ v)) 2 := by
  intro h
  set u : ℝ → F := Set.indicator (Ioi 1) (fun _ ↦ v)
  obtain ⟨_, _, hw⟩ := h
  obtain ⟨w, hw_cont, hae⟩ := hw.exists_continuousOn_ae_eq
  have hae1 : w =ᵐ[volume.restrict (Icc 0 1)] (0 : ℝ → F) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo 0 2 := Ioo_subset_Ioo_right one_le_two
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae.symm,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hnot : t ∉ Ioi (1 : ℝ) := notMem_Ioi.mpr hmem.2.le
    simpa [u, Set.indicator_of_notMem hnot] using ht
  have hae2 : w =ᵐ[volume.restrict (Icc 1 2)] fun _ ↦ v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioo 0 2 := Ioo_subset_Ioo_left zero_le_one
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae.symm,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hmem1 : t ∈ Ioi (1 : ℝ) := mem_Ioi.mpr hmem.1
    simpa [u, Set.indicator_of_mem hmem1] using ht
  have h1 : w 1 = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae1
      (hw_cont.mono (Icc_subset_Icc_right one_le_two)) continuousOn_const ⟨zero_le_one, le_rfl⟩
  have h2 : w 1 = v :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hae2
      (hw_cont.mono (Icc_subset_Icc_left zero_le_one)) continuousOn_const ⟨le_rfl, one_le_two⟩
  exact hv (h2.symm.trans h1)

end HalfLineW21Calculus

end MeasureTheory
