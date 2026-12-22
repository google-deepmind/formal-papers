module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Half-Line Second-Order Local Sobolev Space `W^{2,1}_{loc}((0, ∞); F)`

Theory of the second-order local Sobolev space `W^{2,1}_{loc}((0, ∞); F)` on the positive
half-line `(0, ∞)` with values in an arbitrary real Banach space `F`: weak first and second
derivatives `u', u''`, right-hand boundary traces `u(0)` and `u'(0)`, canonical continuous and
`C¹([0, ∞); F)` representatives on `[0, ∞)` that are locally absolutely continuous up to `0`,
the second-order Taylor integral formula, local detection on bounded subintervals `(0, T)`,
and positive/negative witnesses.

## Main declarations

* `MeasureTheory.HasHalfLineW21LocDeriv`, `MeasureTheory.IsHalfLineW21Loc`:
  membership predicates for `W^{2,1}_{loc}((0, ∞); F)` with `u'' ∈ L¹((0, T))` for all `T > 0`.
* `MeasureTheory.halfLineW21FirstDeriv`, `MeasureTheory.halfLineW21SecondDeriv`:
  canonical weak first and second derivatives on `(0, ∞)`.
* `MeasureTheory.halfLineW21DerivTraceZero`, `MeasureTheory.halfLineW21FirstDerivRep`:
  right-hand trace `u'(0)` and continuous, locally absolutely continuous representative of `u'`.
* `MeasureTheory.halfLineW21TraceZero`, `MeasureTheory.halfLineW21Rep`:
  right-hand trace `u(0)` and `C¹([0, ∞); F)` representative of `u`, together with its
  pointwise second-order Taylor integral identity `halfLineW21Rep_eq_taylor_integral`.
* `MeasureTheory.hasWeakLineDerivOn_Ioi_of_forall_Ioo`,
  `MeasureTheory.isHalfLineW21Loc_iff_forall_Ioo`: gluing weak derivatives and `W^{2,1}_{loc}`
  membership from bounded intervals `(0, T)`.
* `MeasureTheory.isHalfLineW21Loc_const`, `MeasureTheory.not_isHalfLineW21Loc_step`:
  constant-function positive witness and jump-discontinuity negative witness.

## References

* Edoardo Mainini, Danilo Percivale, *Newton's second law as limit of variational problems*,
  arXiv:2304.15007 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Interval Topology

namespace MeasureTheory

section HalfLineW21Loc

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

private lemma ae_restrict_Ioi_of_forall_Ioo {p : ℝ → Prop}
    (hp : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂volume.restrict (Ioo 0 T), p t) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), p t := by
  rw [show Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, hn.trans (lt_add_one _)⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩]
  exact (ae_restrict_iUnion_iff (fun n : ℕ ↦ Ioo (0 : ℝ) ((n : ℝ) + 1)) _).2
    fun n ↦ hp ((n : ℝ) + 1) (by positivity)

/-! ### Core predicates and canonical weak derivatives -/

/-- `HasHalfLineW21LocDeriv u u' u''` states that `u'` is the weak first derivative of `u` on
`(0, ∞)`, `u''` is the weak first derivative of `u'` on `(0, ∞)`, and `u'' ∈ L¹((0, T))` for
every `T > 0`. This characterizes `u ∈ W^{2,1}_{loc}((0, ∞); F)` with integrable second
derivative near `0`, ensuring well-defined traces at `0`. -/
def HasHalfLineW21LocDeriv (u u' u'' : ℝ → F) : Prop :=
  TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u u' 1 ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u' u'' 1 ∧
    ∀ T : ℝ, 0 < T → IntegrableOn u'' (Ioo 0 T) volume

/-- Definitional characterization of `HasHalfLineW21LocDeriv`. -/
theorem hasHalfLineW21LocDeriv_iff (u u' u'' : ℝ → F) :
    HasHalfLineW21LocDeriv u u' u'' ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u u' 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u' u'' 1 ∧
        ∀ T : ℝ, 0 < T → IntegrableOn u'' (Ioo 0 T) volume :=
  Iff.rfl

/-- Accessor for the first weak derivative relation in `HasHalfLineW21LocDeriv`. -/
theorem HasHalfLineW21LocDeriv.first_weak {u u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u u' u'') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u u' 1 :=
  h.1

/-- Accessor for the second weak derivative relation in `HasHalfLineW21LocDeriv`. -/
theorem HasHalfLineW21LocDeriv.second_weak {u u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u u' u'') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u' u'' 1 :=
  h.2.1

/-- Accessor for local integrability up to `0` of the second weak derivative. -/
theorem HasHalfLineW21LocDeriv.integrableOn_Ioo {u u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u u' u'') {T : ℝ} (hT : 0 < T) :
    IntegrableOn u'' (Ioo 0 T) volume :=
  h.2.2 T hT

/-- Replacing `u` by an a.e.-equal function on `(0, ∞)` preserves `HasHalfLineW21LocDeriv`. -/
theorem HasHalfLineW21LocDeriv.congr_ae {u₁ u₂ u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u₁ u' u'') (hae : u₁ =ᵐ[volume.restrict (Ioi 0)] u₂) :
    HasHalfLineW21LocDeriv u₂ u' u'' :=
  ⟨h.first_weak.congr_ae hae, h.second_weak, h.2.2⟩

/-- `IsHalfLineW21Loc u` means `u` belongs to `W^{2,1}_{loc}((0, ∞); F)` with second derivative
integrable on `(0, T)` for every `T > 0`. -/
def IsHalfLineW21Loc (u : ℝ → F) : Prop :=
  ∃ u' u'' : ℝ → F, HasHalfLineW21LocDeriv u u' u''

/-- Characterization of `IsHalfLineW21Loc u`. -/
theorem isHalfLineW21Loc_iff (u : ℝ → F) :
    IsHalfLineW21Loc u ↔ ∃ u' u'', HasHalfLineW21LocDeriv u u' u'' :=
  Iff.rfl

/-- Constructor for `IsHalfLineW21Loc` from explicit `HasHalfLineW21LocDeriv`. -/
theorem HasHalfLineW21LocDeriv.isHalfLineW21Loc {u u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u u' u'') : IsHalfLineW21Loc u :=
  ⟨u', u'', h⟩

/-- Replacing `u` by an a.e.-equal function on `(0, ∞)` preserves `IsHalfLineW21Loc`. -/
theorem IsHalfLineW21Loc.congr_ae {u₁ u₂ : ℝ → F} (h : IsHalfLineW21Loc u₁)
    (hae : u₁ =ᵐ[volume.restrict (Ioi 0)] u₂) : IsHalfLineW21Loc u₂ := by
  obtain ⟨u', u'', hu⟩ := h
  exact (hu.congr_ae hae).isHalfLineW21Loc

/-- Canonical weak first derivative of `u ∈ W^{2,1}_{loc}((0, ∞); F)` (determined a.e. on
`(0, ∞)`). -/
def halfLineW21FirstDeriv (u : ℝ → F) : ℝ → F := by
  classical exact if h : IsHalfLineW21Loc u then h.choose else 0

/-- Canonical weak second derivative of `u ∈ W^{2,1}_{loc}((0, ∞); F)` (determined a.e. on
`(0, ∞)`). -/
def halfLineW21SecondDeriv (u : ℝ → F) : ℝ → F := by
  classical exact if h : IsHalfLineW21Loc u then h.choose_spec.choose else 0

/-- If `IsHalfLineW21Loc u`, then `halfLineW21FirstDeriv u` and `halfLineW21SecondDeriv u`
witness `HasHalfLineW21LocDeriv`. -/
theorem IsHalfLineW21Loc.hasHalfLineW21LocDeriv {u : ℝ → F} (h : IsHalfLineW21Loc u) :
    HasHalfLineW21LocDeriv u (halfLineW21FirstDeriv u) (halfLineW21SecondDeriv u) := by
  classical
  rw [halfLineW21FirstDeriv, halfLineW21SecondDeriv]
  split_ifs
  exact h.choose_spec.choose_spec

/-- Any candidate weak first derivative agrees a.e. on `(0, ∞)` with `halfLineW21FirstDeriv u`. -/
theorem HasHalfLineW21LocDeriv.ae_eq_halfLineW21FirstDeriv {u u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u u' u'') :
    u' =ᵐ[volume.restrict (Ioi 0)] halfLineW21FirstDeriv u :=
  h.first_weak.ae_eq h.isHalfLineW21Loc.hasHalfLineW21LocDeriv.first_weak

/-- Any candidate weak second derivative agrees a.e. on `(0, ∞)` with
`halfLineW21SecondDeriv u`. -/
theorem HasHalfLineW21LocDeriv.ae_eq_halfLineW21SecondDeriv {u u' u'' : ℝ → F}
    (h : HasHalfLineW21LocDeriv u u' u'') :
    u'' =ᵐ[volume.restrict (Ioi 0)] halfLineW21SecondDeriv u :=
  (h.second_weak.congr_ae h.ae_eq_halfLineW21FirstDeriv).ae_eq
    h.isHalfLineW21Loc.hasHalfLineW21LocDeriv.second_weak

/-- `halfLineW21SecondDeriv u` is `AEStronglyMeasurable` on `(0, ∞)` whenever
`IsHalfLineW21Loc u`. -/
theorem IsHalfLineW21Loc.aestronglyMeasurable_secondDeriv {u : ℝ → F}
    (h : IsHalfLineW21Loc u) :
    AEStronglyMeasurable (halfLineW21SecondDeriv u) (volume.restrict (Ioi 0)) :=
  h.hasHalfLineW21LocDeriv.second_weak.locallyIntegrableOn_deriv.aestronglyMeasurable

/-! ### Traces at zero and canonical continuous / `C¹` representatives -/

private lemma ae_eq_add_intervalIntegral_zero_of_hasWeakLineDerivOn {f g : ℝ → F}
    (hf : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ f g 1)
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    ∃ c : F, ∀ T : ℝ, 0 < T →
      f =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ c + ∫ s in (0 : ℝ)..t, g s := by
  have h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ f g 1 :=
    hf.mono fun _ ht ↦ ht.1
  obtain ⟨c, hc1⟩ := h1.exists_ae_eq_add_intervalIntegral_left (hg 1 zero_lt_one)
  refine ⟨c, fun T hT ↦ ?_⟩
  have hTweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f g 1 :=
    hf.mono fun _ ht ↦ ht.1
  obtain ⟨cT, hcT⟩ := hTweak.exists_ae_eq_add_intervalIntegral_left (hg T hT)
  have hmin : (0 : ℝ) < min 1 T := lt_min zero_lt_one hT
  have hvol : volume (Ioo (0 : ℝ) (min 1 T)) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hmin).ne'
  have hne : (ae (volume.restrict (Ioo 0 (min 1 T)))).NeBot := ae_restrict_neBot.mpr hvol
  have hc1' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left 1 T)) hc1
  have hcT' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_right 1 T)) hcT
  obtain ⟨t, ht1, htT⟩ := (hc1'.and hcT').exists
  have hceq : cT = c := add_right_cancel (htT.symm.trans ht1)
  rwa [hceq] at hcT

private lemma exists_unique_const_ae_eq_add_intervalIntegral {f g : ℝ → F}
    (hf : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ f g 1)
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    ∃! c : F, ∀ T : ℝ, 0 < T →
      f =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ c + ∫ s in (0 : ℝ)..t, g s := by
  obtain ⟨c, hc⟩ := ae_eq_add_intervalIntegral_zero_of_hasWeakLineDerivOn hf hg
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hvol : volume (Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.mpr hvol
  obtain ⟨t, ht1, ht2⟩ := ((hc' 1 zero_lt_one).and (hc 1 zero_lt_one)).exists
  exact add_right_cancel (ht1.symm.trans ht2)

/-- Right-hand trace `u'(0)` of the first weak derivative of `u ∈ W^{2,1}_{loc}((0, ∞); F)`. -/
def halfLineW21DerivTraceZero (u : ℝ → F) : F := by
  classical exact if h : IsHalfLineW21Loc u then
    (exists_unique_const_ae_eq_add_intervalIntegral
      h.hasHalfLineW21LocDeriv.second_weak h.hasHalfLineW21LocDeriv.2.2).choose
  else 0

/-- Canonical continuous representative of the first weak derivative `u'` on `[0, ∞)`. -/
def halfLineW21FirstDerivRep (u : ℝ → F) (t : ℝ) : F :=
  halfLineW21DerivTraceZero u + ∫ s in (0 : ℝ)..t, halfLineW21SecondDeriv u s

/-- Definitional integral formula for `halfLineW21FirstDerivRep`. -/
theorem halfLineW21FirstDerivRep_eq_add_intervalIntegral (u : ℝ → F) (t : ℝ) :
    halfLineW21FirstDerivRep u t =
      halfLineW21DerivTraceZero u + ∫ s in (0 : ℝ)..t, halfLineW21SecondDeriv u s := by
  rfl

private lemma halfLineW21FirstDeriv_ae_eq_rep_Ioo {u : ℝ → F} (h : IsHalfLineW21Loc u)
    {T : ℝ} (hT : 0 < T) :
    halfLineW21FirstDeriv u =ᵐ[volume.restrict (Ioo 0 T)] halfLineW21FirstDerivRep u := by
  classical
  have hspec := (exists_unique_const_ae_eq_add_intervalIntegral
    h.hasHalfLineW21LocDeriv.second_weak h.hasHalfLineW21LocDeriv.2.2).choose_spec.1 T hT
  have hw : halfLineW21DerivTraceZero u =
      (exists_unique_const_ae_eq_add_intervalIntegral
        h.hasHalfLineW21LocDeriv.second_weak h.hasHalfLineW21LocDeriv.2.2).choose := by
    rw [halfLineW21DerivTraceZero]
    split_ifs
    rfl
  rw [← hw] at hspec
  exact hspec

/-- On `(0, ∞)`, `halfLineW21FirstDeriv u` agrees a.e. with `halfLineW21FirstDerivRep u`. -/
theorem halfLineW21FirstDeriv_ae_eq_rep {u : ℝ → F} (h : IsHalfLineW21Loc u) :
    halfLineW21FirstDeriv u =ᵐ[volume.restrict (Ioi 0)] halfLineW21FirstDerivRep u :=
  ae_restrict_Ioi_of_forall_Ioo fun _ hT ↦ halfLineW21FirstDeriv_ae_eq_rep_Ioo h hT

/-- `halfLineW21FirstDerivRep u` is continuous on `[0, ∞)`. -/
theorem continuousOn_halfLineW21FirstDerivRep {u : ℝ → F} (h : IsHalfLineW21Loc u) :
    ContinuousOn (halfLineW21FirstDerivRep u) (Ici 0) :=
  continuousOn_add_intervalIntegral_of_forall_Ioo (halfLineW21DerivTraceZero u)
    fun _ hT ↦ h.hasHalfLineW21LocDeriv.integrableOn_Ioo hT

private lemma integrableOn_halfLineW21SecondDeriv_Icc {u : ℝ → F} (h : IsHalfLineW21Loc u)
    {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (halfLineW21SecondDeriv u) (Icc 0 T) volume := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp [IntegrableOn, Icc_self]
  · exact (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2
      (h.hasHalfLineW21LocDeriv.integrableOn_Ioo hTpos)

/-- At `t = 0`, `halfLineW21FirstDerivRep u 0 = halfLineW21DerivTraceZero u`. -/
@[simp, grind =]
theorem halfLineW21FirstDerivRep_zero (u : ℝ → F) :
    halfLineW21FirstDerivRep u 0 = halfLineW21DerivTraceZero u := by
  simp [halfLineW21FirstDerivRep]

/-- `halfLineW21FirstDerivRep u` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval_halfLineW21FirstDerivRep {u : ℝ → F}
    (h : IsHalfLineW21Loc u) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (halfLineW21FirstDerivRep u) 0 T :=
  have := h.hasHalfLineW21LocDeriv.first_weak.completeSpace
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (integrableOn_halfLineW21SecondDeriv_Icc h hT)).mpr fun t _ ↦ by
      rw [halfLineW21FirstDerivRep_zero, halfLineW21FirstDerivRep_eq_add_intervalIntegral]).1

/-- `halfLineW21FirstDerivRep u` has derivative `halfLineW21SecondDeriv u` a.e. on `[0, T]` for
`T ≥ 0`. -/
theorem ae_hasDerivAt_halfLineW21FirstDerivRep {u : ℝ → F} (h : IsHalfLineW21Loc u)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (halfLineW21FirstDerivRep u) (halfLineW21SecondDeriv u t) t :=
  have := h.hasHalfLineW21LocDeriv.first_weak.completeSpace
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (integrableOn_halfLineW21SecondDeriv_Icc h hT)).mpr fun t _ ↦ by
      rw [halfLineW21FirstDerivRep_zero, halfLineW21FirstDerivRep_eq_add_intervalIntegral]).2

/-- Any function `v` continuous on `[0, ∞)` agreeing a.e. on `(0, ∞)` with
`halfLineW21FirstDeriv u` satisfies `v t = halfLineW21FirstDerivRep u t` for all `t ≥ 0`, and in
particular `v 0 = halfLineW21DerivTraceZero u`. -/
theorem eqOn_halfLineW21FirstDerivRep_of_continuousOn {u v : ℝ → F} (h : IsHalfLineW21Loc u)
    (hv : ContinuousOn v (Ici 0))
    (hae : v =ᵐ[volume.restrict (Ioi 0)] halfLineW21FirstDeriv u) :
    EqOn v (halfLineW21FirstDerivRep u) (Ici 0) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hae' : v =ᵐ[volume.restrict (Ioo 0 (t + 1))] halfLineW21FirstDerivRep u :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      (hae.trans (halfLineW21FirstDeriv_ae_eq_rep h))
  rw [restrict_Ioo_eq_restrict_Icc] at hae'
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae' (hv.mono fun _ hI ↦ hI.1)
    ((continuousOn_halfLineW21FirstDerivRep h).mono fun _ hI ↦ hI.1)
    ⟨mem_Ici.mp ht, by linarith⟩

private lemma integrableOn_halfLineW21FirstDerivRep_Ioo {u : ℝ → F} (h : IsHalfLineW21Loc u)
    (T : ℝ) :
    IntegrableOn (halfLineW21FirstDerivRep u) (Ioo 0 T) volume :=
  (((continuousOn_halfLineW21FirstDerivRep h).mono Icc_subset_Ici_self).integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- Right-hand trace `u(0)` of `u ∈ W^{2,1}_{loc}((0, ∞); F)`. -/
def halfLineW21TraceZero (u : ℝ → F) : F := by
  classical exact if h : IsHalfLineW21Loc u then
    (exists_unique_const_ae_eq_add_intervalIntegral
      (h.hasHalfLineW21LocDeriv.first_weak.congr_ae_deriv (halfLineW21FirstDeriv_ae_eq_rep h))
      fun T _ ↦ integrableOn_halfLineW21FirstDerivRep_Ioo h T).choose
  else 0

/-- Canonical `C¹([0, ∞); F)` representative of `u ∈ W^{2,1}_{loc}((0, ∞); F)`. -/
def halfLineW21Rep (u : ℝ → F) (t : ℝ) : F :=
  halfLineW21TraceZero u + ∫ s in (0 : ℝ)..t, halfLineW21FirstDerivRep u s

/-- Definitional integral formula for `halfLineW21Rep`. -/
theorem halfLineW21Rep_eq_add_intervalIntegral (u : ℝ → F) (t : ℝ) :
    halfLineW21Rep u t =
      halfLineW21TraceZero u + ∫ s in (0 : ℝ)..t, halfLineW21FirstDerivRep u s := by
  rfl

/-- At `t = 0`, `halfLineW21Rep u 0 = halfLineW21TraceZero u`. -/
@[simp, grind =]
theorem halfLineW21Rep_zero (u : ℝ → F) : halfLineW21Rep u 0 = halfLineW21TraceZero u := by
  simp [halfLineW21Rep]

private lemma halfLineW21Rep_ae_eq_Ioo {u : ℝ → F} (h : IsHalfLineW21Loc u) {T : ℝ}
    (hT : 0 < T) : u =ᵐ[volume.restrict (Ioo 0 T)] halfLineW21Rep u := by
  classical
  have hspec := (exists_unique_const_ae_eq_add_intervalIntegral
    (h.hasHalfLineW21LocDeriv.first_weak.congr_ae_deriv (halfLineW21FirstDeriv_ae_eq_rep h))
    fun T' _ ↦ integrableOn_halfLineW21FirstDerivRep_Ioo h T').choose_spec.1 T hT
  have hw : halfLineW21TraceZero u =
      (exists_unique_const_ae_eq_add_intervalIntegral
        (h.hasHalfLineW21LocDeriv.first_weak.congr_ae_deriv (halfLineW21FirstDeriv_ae_eq_rep h))
        fun T' _ ↦ integrableOn_halfLineW21FirstDerivRep_Ioo h T').choose := by
    rw [halfLineW21TraceZero]
    split_ifs
    rfl
  rw [← hw] at hspec
  exact hspec

/-- On `(0, ∞)`, `u` agrees a.e. with its canonical representative `halfLineW21Rep u`. -/
theorem ae_eq_halfLineW21Rep {u : ℝ → F} (h : IsHalfLineW21Loc u) :
    u =ᵐ[volume.restrict (Ioi 0)] halfLineW21Rep u :=
  ae_restrict_Ioi_of_forall_Ioo fun _ hT ↦ halfLineW21Rep_ae_eq_Ioo h hT

/-- Any function `v` continuous on `[0, ∞)` agreeing a.e. on `(0, ∞)` with
`u ∈ W^{2,1}_{loc}((0, ∞); F)` satisfies `v t = halfLineW21Rep u t` for all `t ≥ 0`, and in
particular `v 0 = halfLineW21TraceZero u`. -/
theorem eqOn_halfLineW21Rep_of_continuousOn {u v : ℝ → F} (h : IsHalfLineW21Loc u)
    (hv : ContinuousOn v (Ici 0)) (hae : v =ᵐ[volume.restrict (Ioi 0)] u) :
    EqOn v (halfLineW21Rep u) (Ici 0) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hae' : v =ᵐ[volume.restrict (Ioo 0 (t + 1))] halfLineW21Rep u :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (hae.trans (ae_eq_halfLineW21Rep h))
  rw [restrict_Ioo_eq_restrict_Icc] at hae'
  have hcont : ContinuousOn (halfLineW21Rep u) (Icc 0 (t + 1)) :=
    (continuousOn_add_intervalIntegral_of_forall_Ioo (halfLineW21TraceZero u)
      fun T' _ ↦ integrableOn_halfLineW21FirstDerivRep_Ioo h T').mono Icc_subset_Ici_self
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae' (hv.mono fun _ hI ↦ hI.1)
    hcont ⟨mem_Ici.mp ht, by linarith⟩

/-- `halfLineW21Rep u` is continuous on `[0, ∞)` and everywhere right/interior differentiable on
`[0, ∞)` with derivative `halfLineW21FirstDerivRep u`. -/
theorem hasDerivWithinAt_halfLineW21Rep {u : ℝ → F} (h : IsHalfLineW21Loc u) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (halfLineW21Rep u) (halfLineW21FirstDerivRep u t) (Ici 0) t := by
  have := h.hasHalfLineW21LocDeriv.first_weak.completeSpace
  have hT : 0 < t + 1 := by linarith
  have hii : IntervalIntegrable (halfLineW21FirstDerivRep u) volume 0 (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      (integrableOn_halfLineW21FirstDerivRep_Ioo h (t + 1))
  have hcont : ContinuousWithinAt (halfLineW21FirstDerivRep u) (Ici 0) t :=
    (continuousOn_halfLineW21FirstDerivRep h) t ht
  have hder : HasDerivWithinAt
      (fun x ↦ halfLineW21TraceZero u + ∫ s in (0 : ℝ)..x, halfLineW21FirstDerivRep u s)
      (halfLineW21FirstDerivRep u t) (Icc 0 (t + 1)) t := by
    have : Fact (t ∈ Icc 0 (t + 1)) := ⟨⟨ht, by linarith⟩⟩
    refine (intervalIntegral.integral_hasDerivWithinAt_right ?_ ?_ ?_).const_add
      (halfLineW21TraceZero u)
    · exact hii.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hT.le]
        exact Icc_subset_Icc_right (by linarith))
    · exact ((continuousOn_halfLineW21FirstDerivRep h).mono
        Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    · exact hcont.mono Icc_subset_Ici_self
  have hIcc : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact hder.mono_of_mem_nhdsWithin hIcc

/-- At every `t > 0`, `halfLineW21Rep u` has classical derivative
`halfLineW21FirstDerivRep u t`. -/
theorem hasDerivAt_halfLineW21Rep {u : ℝ → F} (h : IsHalfLineW21Loc u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (halfLineW21Rep u) (halfLineW21FirstDerivRep u t) t :=
  (hasDerivWithinAt_halfLineW21Rep h ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- `halfLineW21Rep u` is continuous on `[0, ∞)`. -/
theorem continuousOn_halfLineW21Rep {u : ℝ → F} (h : IsHalfLineW21Loc u) :
    ContinuousOn (halfLineW21Rep u) (Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_halfLineW21Rep h ht).continuousWithinAt

private lemma integrableOn_halfLineW21FirstDerivRep_Icc {u : ℝ → F} (h : IsHalfLineW21Loc u)
    (T : ℝ) :
    IntegrableOn (halfLineW21FirstDerivRep u) (Icc 0 T) volume :=
  ((continuousOn_halfLineW21FirstDerivRep h).mono Icc_subset_Ici_self).integrableOn_compact
    isCompact_Icc

/-- `halfLineW21Rep u` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval_halfLineW21Rep {u : ℝ → F} (h : IsHalfLineW21Loc u)
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (halfLineW21Rep u) 0 T :=
  have := h.hasHalfLineW21LocDeriv.first_weak.completeSpace
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (integrableOn_halfLineW21FirstDerivRep_Icc h T)).mpr fun t _ ↦ by
      rw [halfLineW21Rep_zero, halfLineW21Rep_eq_add_intervalIntegral]).1

/-- `halfLineW21Rep u` has derivative `halfLineW21FirstDerivRep u` everywhere on `(0, ∞)` (hence
a.e. on `[0, T]`). -/
theorem ae_hasDerivAt_halfLineW21Rep {u : ℝ → F} (h : IsHalfLineW21Loc u) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (halfLineW21Rep u) (halfLineW21FirstDerivRep u t) t :=
  have := h.hasHalfLineW21LocDeriv.first_weak.completeSpace
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (integrableOn_halfLineW21FirstDerivRep_Icc h T)).mpr fun t _ ↦ by
      rw [halfLineW21Rep_zero, halfLineW21Rep_eq_add_intervalIntegral]).2

/-- Second-order Taylor integral formula for `halfLineW21Rep` on `[0, ∞)`:
`halfLineW21Rep u t = halfLineW21TraceZero u + t • halfLineW21DerivTraceZero u +
∫ s in 0..t, (t - s) • halfLineW21SecondDeriv u s`. -/
theorem halfLineW21Rep_eq_taylor_integral {u : ℝ → F} (h : IsHalfLineW21Loc u) {t : ℝ}
    (ht : 0 ≤ t) :
    halfLineW21Rep u t = halfLineW21TraceZero u + t • halfLineW21DerivTraceZero u +
      ∫ s in (0 : ℝ)..t, (t - s) • halfLineW21SecondDeriv u s := by
  have := h.hasHalfLineW21LocDeriv.first_weak.completeSpace
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hint2 : IntegrableOn (halfLineW21SecondDeriv u) (Icc 0 t) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2
      (h.hasHalfLineW21LocDeriv.integrableOn_Ioo htpos)
  have hii2 : IntervalIntegrable (halfLineW21SecondDeriv u) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htpos.le).2 hint2
  let P : ℝ → F := fun r ↦ ∫ s in (0 : ℝ)..r, halfLineW21SecondDeriv u s
  have hP_ac : AbsolutelyContinuousOnInterval P 0 t :=
    hii2.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hlin_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ t - r) 0 t :=
    ((LipschitzWith.const t).lipschitzOnWith.absolutelyContinuousOnInterval).sub
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
  have hsmul_cont : ContDiff ℝ 1 (fun p : ℝ × F ↦ p.1 • p.2) := contDiff_smul
  have hg_ac : AbsolutelyContinuousOnInterval (fun r ↦ (t - r) • P r) 0 t :=
    (hlin_ac.prodMk hP_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × F ↦ p.1 • p.2) fun _ _ ↦ hsmul_cont.contDiffAt
  have hP_deriv : ∀ᵐ r, r ∈ uIoc 0 t → HasDerivAt P (halfLineW21SecondDeriv u r) r := by
    filter_upwards [hii2.ae_hasDerivAt_integral] with r hr hmem
    exact hr (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
  have hg_deriv : ∀ᵐ r, r ∈ uIoc 0 t →
      HasDerivAt (fun s ↦ (t - s) • P s)
        ((-1 : ℝ) • P r + (t - r) • halfLineW21SecondDeriv u r) r := by
    filter_upwards [hP_deriv] with r hr hmem
    have h1 : HasDerivAt (fun s : ℝ ↦ t - s) (-1) r :=
      ((hasDerivAt_id r).const_sub t).congr_deriv (by simp)
    exact (h1.smul (hr hmem)).congr_deriv (add_comm _ _)
  have hiP : IntervalIntegrable P volume 0 t := by
    have hcont : ContinuousOn P (uIcc 0 t) := by
      simpa only [uIcc_of_le htpos.le] using
        intervalIntegral.continuousOn_primitive_interval' hii2 left_mem_uIcc
    exact hcont.intervalIntegrable
  have hi_tail : IntervalIntegrable (fun r ↦ (t - r) • halfLineW21SecondDeriv u r) volume 0 t :=
    hii2.continuousOn_smul (continuous_const.sub continuous_id).continuousOn
  have hi_neg : IntervalIntegrable (fun r ↦ (-1 : ℝ) • P r) volume 0 t := by
    have hP_neg : IntervalIntegrable (fun r ↦ -P r) volume 0 t := hiP.neg
    simpa only [neg_one_smul] using hP_neg
  have hg_int : IntegrableOn
      (fun r ↦ (-1 : ℝ) • P r + (t - r) • halfLineW21SecondDeriv u r) (Icc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htpos.le).1 (hi_neg.add hi_tail)
  have hg_deriv_Icc : ∀ᵐ r ∂volume.restrict (Icc 0 t),
      HasDerivAt (fun s ↦ (t - s) • P s)
        ((-1 : ℝ) • P r + (t - r) • halfLineW21SecondDeriv u r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hg_deriv, volume.ae_ne 0] with r hr hr0 hmem
    exact hr (by rw [uIoc_of_le htpos.le]; exact ⟨lt_of_le_of_ne hmem.1 hr0.symm, hmem.2⟩)
  have hibp := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htpos.le hg_int).1 ⟨hg_ac, hg_deriv_Icc⟩ t (right_mem_Icc.mpr htpos.le)).symm
  have hg_end : (t - t) • P t = 0 ∧ (t - 0) • P 0 = 0 := by simp [P]
  rw [hg_end.1, hg_end.2, zero_add] at hibp
  have hneg_smul_eq : (∫ r in (0 : ℝ)..t, (-1 : ℝ) • P r) = -∫ r in (0 : ℝ)..t, P r := by
    rw [intervalIntegral.integral_smul, neg_one_smul]
  rw [intervalIntegral.integral_add hi_neg hi_tail, hneg_smul_eq] at hibp
  have hP_eq : ∫ r in (0 : ℝ)..t, P r = ∫ r in (0 : ℝ)..t, (t - r) • halfLineW21SecondDeriv u r :=
    eq_of_neg_add_eq_zero hibp
  have hrep : halfLineW21Rep u t =
      halfLineW21TraceZero u + ∫ r in (0 : ℝ)..t, (halfLineW21DerivTraceZero u + P r) := by
    simp only [halfLineW21Rep_eq_add_intervalIntegral,
      halfLineW21FirstDerivRep_eq_add_intervalIntegral, P]
  rw [hrep, intervalIntegral.integral_add intervalIntegrable_const hiP,
    intervalIntegral.integral_const, sub_zero, hP_eq, add_assoc]

/-! ### Localization on bounded subintervals `(0, T)` -/

/-- A weak line derivative on `(0, T)` for every `T > 0` glues to a weak line derivative on the
half-line `(0, ∞)`. -/
theorem hasWeakLineDerivOn_Ioi_of_forall_Ioo {f g : ℝ → F}
    (hIoo : ∀ T : ℝ, 0 < T → TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f g 1) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ f g 1 := by
  have := (hIoo 1 zero_lt_one).completeSpace
  have hf_loc : LocallyIntegrableOn f (Ioi 0) volume := fun x hx ↦ by
    have hloc := (hIoo (x + 1) (by linarith [mem_Ioi.mp hx])).locallyIntegrableOn x
      ⟨mem_Ioi.mp hx, lt_add_one x⟩
    change IntegrableAtFilter f (𝓝[Ioo 0 (x + 1)] x) volume at hloc
    rw [isOpen_Ioo.nhdsWithin_eq ⟨mem_Ioi.mp hx, lt_add_one x⟩] at hloc
    exact hloc.filter_mono nhdsWithin_le_nhds
  have hg_loc : LocallyIntegrableOn g (Ioi 0) volume := fun x hx ↦ by
    have hloc := (hIoo (x + 1) (by linarith [mem_Ioi.mp hx])).locallyIntegrableOn_deriv x
      ⟨mem_Ioi.mp hx, lt_add_one x⟩
    change IntegrableAtFilter g (𝓝[Ioo 0 (x + 1)] x) volume at hloc
    rw [isOpen_Ioo.nhdsWithin_eq ⟨mem_Ioi.mp hx, lt_add_one x⟩] at hloc
    exact hloc.filter_mono nhdsWithin_le_nhds
  refine (TauCeti.hasWeakLineDerivOn_iff hf_loc hg_loc).2 fun φ hφ hφc hφs ↦ ?_
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : ℝ)
  set T : ℝ := max R 0 + 1
  have hT : 0 < T := by positivity
  have hsub : tsupport φ ⊆ Ioo 0 T := fun x hx ↦ by
    have hx_pos : 0 < x := mem_Ioi.mp (hφs hx)
    have hx_le : x ≤ R := by
      have hdist : dist x 0 ≤ R := hR hx
      rw [Real.dist_eq, sub_zero] at hdist
      exact le_trans (le_abs_self x) hdist
    exact ⟨hx_pos, lt_of_le_of_lt (hx_le.trans (le_max_left R 0)) (lt_add_one _)⟩
  exact (TauCeti.hasWeakLineDerivOn_iff (hf_loc.mono_set Ioo_subset_Ioi_self)
    (hg_loc.mono_set Ioo_subset_Ioi_self)).1 (hIoo T hT) φ hφ hφc hsub

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma ae_eq_piecewise_natFloor {w : ℕ → ℝ → F}
    (hw : ∀ {k n : ℕ}, k ≤ n → w k =ᵐ[volume.restrict (Ioo 0 ((k : ℝ) + 1))] w n) (n : ℕ) :
    (fun t ↦ w (Nat.floor (max t 0)) t) =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] w n := by
  have hfin : ∀ᵐ t ∂volume, ∀ k ≤ n, t ∈ Ioo 0 ((k : ℝ) + 1) → w k t = w n t := by
    rw [ae_all_iff]
    intro k
    by_cases hkn : k ≤ n
    · exact ((ae_restrict_iff' measurableSet_Ioo).mp (hw hkn)).mono fun t ht _ hmem ↦ ht hmem
    · exact Filter.Eventually.of_forall fun _ hk _ ↦ (hkn hk).elim
  change ∀ᵐ t ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)), w (Nat.floor (max t 0)) t = w n t
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hfin] with t ht hmem
  have hpos : 0 < t := hmem.1
  have hlt : Nat.floor (max t 0) < n + 1 := by
    rw [Nat.floor_lt (le_max_right t 0)]
    simpa [max_eq_left hpos.le] using hmem.2
  have hmem_idx : t ∈ Ioo 0 ((Nat.floor (max t 0) : ℝ) + 1) :=
    ⟨hpos, by simpa [max_eq_left hpos.le] using Nat.lt_floor_add_one t⟩
  exact ht (Nat.floor (max t 0)) (Nat.lt_succ_iff.mp hlt) hmem_idx

/-- Characterization of `IsHalfLineW21Loc u` by `W^{2,1}((0, T); F)` on every bounded initial
interval `(0, T)`. -/
theorem isHalfLineW21Loc_iff_forall_Ioo (u : ℝ → F) :
    IsHalfLineW21Loc u ↔
      ∀ T : ℝ, 0 < T → ∃ u' u'' : ℝ → F,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1 ∧
          TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1 ∧
          IntegrableOn u'' (Ioo 0 T) volume := by
  constructor
  · rintro ⟨u', u'', hu⟩ T hT
    exact ⟨u', u'', hu.first_weak.mono Ioo_subset_Ioi_self,
      hu.second_weak.mono Ioo_subset_Ioi_self, hu.integrableOn_Ioo hT⟩
  · intro h
    have hex : ∀ n : ℕ, ∃ u' u'' : ℝ → F,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 ((n : ℝ) + 1), isOpen_Ioo⟩ u u' 1 ∧
          TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 ((n : ℝ) + 1), isOpen_Ioo⟩ u' u'' 1 ∧
          IntegrableOn u'' (Ioo 0 ((n : ℝ) + 1)) volume :=
      fun n ↦ h ((n : ℝ) + 1) (by positivity)
    choose v₁ v₂ hv₁ hv₂ hint using hex
    let u' : ℝ → F := fun t ↦ v₁ (Nat.floor (max t 0)) t
    let u'' : ℝ → F := fun t ↦ v₂ (Nat.floor (max t 0)) t
    have hv₁_eq : ∀ {k n : ℕ}, k ≤ n →
        v₁ k =ᵐ[volume.restrict (Ioo 0 ((k : ℝ) + 1))] v₁ n := fun {k n} hkn ↦
      (hv₁ k).ae_eq ((hv₁ n).mono (Ioo_subset_Ioo_right (by gcongr)))
    have hv₂_eq : ∀ {k n : ℕ}, k ≤ n →
        v₂ k =ᵐ[volume.restrict (Ioo 0 ((k : ℝ) + 1))] v₂ n := fun {k n} hkn ↦
      ((hv₂ k).congr_ae (hv₁_eq hkn)).ae_eq ((hv₂ n).mono (Ioo_subset_Ioo_right (by gcongr)))
    have hu'_eq : ∀ n : ℕ, u' =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] v₁ n :=
      ae_eq_piecewise_natFloor hv₁_eq
    have hu''_eq : ∀ n : ℕ, u'' =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] v₂ n :=
      ae_eq_piecewise_natFloor hv₂_eq
    have h1_Ioo : ∀ T : ℝ, 0 < T →
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1 := by
      intro T _
      set n : ℕ := Nat.floor T
      have hsub : Ioo 0 T ⊆ Ioo 0 ((n : ℝ) + 1) :=
        Ioo_subset_Ioo_right (Nat.lt_floor_add_one T).le
      exact ((hv₁ n).mono hsub).congr_ae_deriv
        (ae_restrict_of_ae_restrict_of_subset hsub (hu'_eq n).symm)
    have h2_Ioo : ∀ T : ℝ, 0 < T →
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u' u'' 1 := by
      intro T _
      set n : ℕ := Nat.floor T
      have hsub : Ioo 0 T ⊆ Ioo 0 ((n : ℝ) + 1) :=
        Ioo_subset_Ioo_right (Nat.lt_floor_add_one T).le
      exact (((hv₂ n).mono hsub).congr_ae
        (ae_restrict_of_ae_restrict_of_subset hsub (hu'_eq n).symm)).congr_ae_deriv
        (ae_restrict_of_ae_restrict_of_subset hsub (hu''_eq n).symm)
    have hint_Ioo : ∀ T : ℝ, 0 < T → IntegrableOn u'' (Ioo 0 T) volume := by
      intro T _
      set n : ℕ := Nat.floor T
      have hsub : Ioo 0 T ⊆ Ioo 0 ((n : ℝ) + 1) :=
        Ioo_subset_Ioo_right (Nat.lt_floor_add_one T).le
      exact ((hint n).mono_set hsub).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset hsub (hu''_eq n).symm)
    exact ⟨u', u'', hasWeakLineDerivOn_Ioi_of_forall_Ioo h1_Ioo,
      hasWeakLineDerivOn_Ioi_of_forall_Ioo h2_Ioo, hint_Ioo⟩

/-! ### Positive and negative witnesses -/

/-- Any constant function belongs to `W^{2,1}_{loc}((0, ∞); F)`. -/
theorem isHalfLineW21Loc_const [CompleteSpace F] (c : F) : IsHalfLineW21Loc (fun _ : ℝ ↦ c) :=
  ⟨0, 0, TauCeti.hasWeakLineDerivOn_const c, TauCeti.hasWeakLineDerivOn_const 0,
    fun _ _ ↦ integrableOn_zero⟩

/-- A jump step function `1_{(1, ∞)} v` with `v ≠ 0` does not belong to `W^{2,1}_{loc}((0, ∞); F)`,
since every element of `W^{2,1}_{loc}((0, ∞); F)` admits a continuous representative on `[0, ∞)`. -/
theorem not_isHalfLineW21Loc_step {v : F} (hv : v ≠ 0) :
    ¬ IsHalfLineW21Loc (Set.indicator (Ioi 1) (fun _ ↦ v)) := by
  intro h
  set u : ℝ → F := Set.indicator (Ioi 1) (fun _ ↦ v)
  have hae : u =ᵐ[volume.restrict (Ioi 0)] halfLineW21Rep u := ae_eq_halfLineW21Rep h
  have hae1 : halfLineW21Rep u =ᵐ[volume.restrict (Icc 0 1)] (0 : ℝ → F) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae.symm,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hnot : t ∉ Ioi (1 : ℝ) := notMem_Ioi.mpr hmem.2.le
    simpa [u, Set.indicator_of_notMem hnot] using ht
  have hae2 : halfLineW21Rep u =ᵐ[volume.restrict (Icc 1 2)] fun _ ↦ v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun _ ht ↦ lt_trans zero_lt_one ht.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae.symm,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hmem1 : t ∈ Ioi (1 : ℝ) := mem_Ioi.mpr hmem.1
    simpa [u, Set.indicator_of_mem hmem1] using ht
  have h1 : halfLineW21Rep u 1 = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae1
      ((continuousOn_halfLineW21Rep h).mono fun _ hI ↦ hI.1) continuousOn_const
      ⟨zero_le_one, le_rfl⟩
  have h2 : halfLineW21Rep u 1 = v :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hae2
      ((continuousOn_halfLineW21Rep h).mono fun _ hI ↦ le_trans zero_le_one hI.1)
      continuousOn_const ⟨le_rfl, one_le_two⟩
  exact hv (h2.symm.trans h1)

end HalfLineW21Loc

end MeasureTheory
