module

public import PaperLib.Analysis.ODE.SobolevDelay.Extension

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local `H¹` Well-Posedness and Classical Regularity of Delay Differential Equations

Weak $H^1$ solution theory, restriction, time-shifting and adjacent-horizon gluing, classical
$C^1$ regularity, local existence and uniqueness via Grönwall estimates and Banach contraction on
bounded weak-derivative slices $V_\alpha$, and non-vacuity / hypothesis-sharpness witnesses for
delay differential equations $x'(t) = G(t, x_t)$, $x_0 = \Phi$.

## Main declarations

* Interval restriction & weak $H^1$ solutions: `ODE.restrictIntervalH1Vec`,
  `ODE.IsH1FDESolutionOn`, `ODE.isH1FDESolutionOn_def`, `ODE.isH1FDESolutionOn_iff`,
  `ODE.IsH1FDESolutionOn.restrict`.
* Classical $C^1$ regularity: `ODE.isH1FDESolutionOn_iff_hasDerivWithinAt`,
  `ODE.IsH1FDESolutionOn.hasDerivWithinAt`, `ODE.IsH1FDESolutionOn.hasDerivAt`,
  `ODE.IsH1FDESolutionOn.rep_eq_add_integral`, `ODE.IsH1FDESolutionOn.contDiffOn`,
  `ODE.IsH1FDESolutionOn.exists_hasBoundedWeakDerivVec`.
* Local $H^1$ well-posedness: `ODE.eq_of_isH1FDESolutionOn_on`, `ODE.eq_of_isH1FDESolutionOn`,
  `ODE.restrictIntervalH1Vec_eq_of_isH1FDESolutionOn`, `ODE.exists_isH1FDESolutionOn`,
  `ODE.existsUnique_isH1FDESolutionOn`.
* Non-vacuity & sharpness witnesses: `ODE.not_isH1FDESolutionOn_const_of_ne`,
  `ODE.exists_ne_isH1FDESolutionOn_two_smul_sqrtEvalVec`.

## References

* Bernhard Aigner, Marcus Waurick, *A simple way to well-posedness in $H^{1}$ of a delay
  differential equation from cell biology*, arXiv:2406.06630 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology
namespace ODE

local instance instSobolevDelayWellPosednessIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. Interval Restriction, Weak `H¹` Solutions, and Classical `C¹` Regularity -/

private lemma ae_comp_add_right_of_mapsTo {a b c d δ : ℝ}
    (hmap : MapsTo (· + δ) (Ioo a b) (Ioo c d)) {P : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict (Ioo c d)), P x) :
    ∀ᵐ s ∂(volume.restrict (Ioo a b)), P (s + δ) := by
  have hp' : ∀ᵐ x ∂volume, x ∈ Ioo c d → P x := (ae_restrict_iff' measurableSet_Ioo).mp hp
  have htr : ∀ᵐ s ∂volume, s + δ ∈ Ioo c d → P (s + δ) :=
    (measurePreserving_add_right volume δ).quasiMeasurePreserving.tendsto_ae.eventually hp'
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (htr.mono fun _ hs hs_mem ↦ hs (hmap hs_mem))

private lemma restrict_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.restrict (Ioo a c) = volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc (a := a) (b := b),
    restrict_Ioo_eq_restrict_Ioc (a := b) (b := c), ← Ioc_union_Ioc_eq_Ioc hab hbc,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

private lemma integrable_value_gradient_sq {a b : ℝ} (u : IntervalH1 a b) :
    Integrable (fun t ↦ TauCeti.W1p.value u t ^ 2) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t ↦ TauCeti.W1p.gradient u t ^ 2) (volume.restrict (Ioo a b)) :=
  ⟨by simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.value u)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.value u)),
   by simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.gradient u))⟩

section Restriction

variable {ι : Type*} {a b c d : ℝ}

/-- Right-endpoint restriction from `IntervalH1Vec ι a c` to `IntervalH1Vec ι a b` for `b ≤ c`. -/
@[expose] def restrictIntervalH1Vec (hbc : b ≤ c) (u : IntervalH1Vec ι a c) :
    IntervalH1Vec ι a b :=
  WithLp.toLp 2 fun i ↦
    TauCeti.W1p.restrictL (U := ⟨Ioo a b, isOpen_Ioo⟩) (Omega := ⟨Ioo a c, isOpen_Ioo⟩)
      (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc)) (u i)

/-- Unfolding identity for `ODE.restrictIntervalH1Vec`. -/
theorem restrictIntervalH1Vec_def (hbc : b ≤ c) (u : IntervalH1Vec ι a c) :
    restrictIntervalH1Vec hbc u =
      WithLp.toLp 2 fun i ↦
        TauCeti.W1p.restrictL (U := ⟨Ioo a b, isOpen_Ioo⟩) (Omega := ⟨Ioo a c, isOpen_Ioo⟩)
          (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc)) (u i) := rfl

@[simp, grind =] theorem restrictIntervalH1Vec_apply (hbc : b ≤ c) (u : IntervalH1Vec ι a c)
    (i : ι) :
    restrictIntervalH1Vec hbc u i =
      TauCeti.W1p.restrictL (U := ⟨Ioo a b, isOpen_Ioo⟩) (Omega := ⟨Ioo a c, isOpen_Ioo⟩)
        (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc)) (u i) := rfl

@[simp] theorem restrictIntervalH1Vec_self (u : IntervalH1Vec ι a b) :
    restrictIntervalH1Vec le_rfl u = u := by
  ext i : 1
  have hsub : SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right (le_rfl : b ≤ b)) =
      (le_rfl : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩) := rfl
  rw [restrictIntervalH1Vec_apply, hsub, TauCeti.W1p.restrictL_self]

@[simp] theorem restrictIntervalH1Vec_trans (hbc : b ≤ c) (hcd : c ≤ d)
    (u : IntervalH1Vec ι a d) :
    restrictIntervalH1Vec hbc (restrictIntervalH1Vec hcd u) =
      restrictIntervalH1Vec (hbc.trans hcd) u := by
  ext i : 1
  rw [restrictIntervalH1Vec_apply, restrictIntervalH1Vec_apply, restrictIntervalH1Vec_apply,
    TauCeti.W1p.restrictL_restrictL]

/-- Restricting the right endpoint preserves bounded weak-derivative slices `V_α`. -/
theorem hasBoundedWeakDerivVec_restrictIntervalH1Vec {α : ℝ} (hbc : b ≤ c)
    {u : IntervalH1Vec ι a c} (hu : HasBoundedWeakDerivVec α u) :
    HasBoundedWeakDerivVec α (restrictIntervalH1Vec hbc u) := fun i ↦ by
  rw [hasBoundedWeakDeriv_iff, restrictIntervalH1Vec_apply]
  have hgr := TauCeti.W1p.gradient_restrictL_ae (U := ⟨Ioo a b, isOpen_Ioo⟩)
    (Omega := ⟨Ioo a c, isOpen_Ioo⟩) (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc)) (u i)
  simp only [Opens.coe_mk] at hgr
  filter_upwards [hgr,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hbc)
      (hasBoundedWeakDeriv_iff.mp (hu i))] with t ht hbd
  exact ht.symm ▸ hbd

@[simp] theorem intervalH1VecRepL_restrictIntervalH1Vec [Fintype ι] (hab : a < b) (hbc : b ≤ c)
    (u : IntervalH1Vec ι a c) (t : Icc a b) :
    intervalH1VecRepL hab (restrictIntervalH1Vec hbc u) t =
      intervalH1VecRepL (hab.trans_le hbc) u
        ⟨t.val, mem_Icc.mpr ⟨(mem_Icc.mp t.property).1, (mem_Icc.mp t.property).2.trans hbc⟩⟩ := by
  have hac : a < c := hab.trans_le hbc
  ext i
  rw [intervalH1VecRepL_apply, restrictIntervalH1Vec_apply, intervalH1VecRepL_apply]
  let w : C(Icc a b, ℝ) :=
    ⟨fun s ↦ TauCeti.W1p.intervalRepresentativeL hac (u i)
        ⟨s.val, mem_Icc.mpr ⟨(mem_Icc.mp s.property).1, (mem_Icc.mp s.property).2.trans hbc⟩⟩,
      (TauCeti.W1p.intervalRepresentativeL hac (u i)).continuous.comp
        (continuous_subtypeVal.subtype_mk _)⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hab
      (TauCeti.W1p.restrictL (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc)) (u i)) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hval := TauCeti.W1p.value_restrictL_ae (U := ⟨Ioo a b, isOpen_Ioo⟩)
      (Omega := ⟨Ioo a c, isOpen_Ioo⟩) (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hbc)) (u i)
    simp only [Opens.coe_mk] at hval
    filter_upwards [hval,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hbc)
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hac (u i)),
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hs_mem
    rw [hs1, hs2]
    simp only [w, ContinuousMap.coe_mk, projIcc_of_mem hab.le (Ioo_subset_Icc_self hs_mem),
      projIcc_of_mem hac.le (Ioo_subset_Icc_self (Ioo_subset_Ioo_right hbc hs_mem))]
  exact congrArg (fun f : C(Icc a b, ℝ) ↦ f t) heq

@[simp] theorem historyH1VecSegment_restrictIntervalH1Vec {h T₁ T₂ t : ℝ} (hT₁₂ : T₁ ≤ T₂)
    (u : IntervalH1Vec ι (-h) T₂) (ht : t ∈ Icc 0 T₁) :
    historyH1VecSegment (restrictIntervalH1Vec hT₁₂ u) ht =
      historyH1VecSegment u (mem_Icc.mpr ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans hT₁₂⟩) := by
  let ht' : t ∈ Icc 0 T₂ := mem_Icc.mpr ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans hT₁₂⟩
  ext i : 1
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hval := TauCeti.W1p.value_restrictL_ae (U := ⟨Ioo (-h) T₁, isOpen_Ioo⟩)
    (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
    (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hT₁₂)) (u i)
  simp only [Opens.coe_mk] at hval
  filter_upwards [value_historyH1Segment_ae (restrictIntervalH1Vec hT₁₂ u i) ht,
    ae_comp_add_right_of_mapsTo (mapsTo_Ioo_shift ht) hval,
    value_historyH1Segment_ae (u i) ht'] with s h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

@[simp] theorem restrictIntervalH1Vec_glue_left [Fintype ι] {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : IntervalH1Vec ι a b) (u₂ : IntervalH1Vec ι b c)
    (hmatch : intervalH1VecRepL hab u₁ ⟨b, right_mem_Icc.2 hab.le⟩ =
      intervalH1VecRepL hbc u₂ ⟨b, left_mem_Icc.2 hbc.le⟩) :
    restrictIntervalH1Vec hbc.le (glueIntervalH1Vec hab hbc u₁ u₂ hmatch) = u₁ := by
  ext i : 1
  simp only [restrictIntervalH1Vec_apply, glueIntervalH1Vec_apply, restrictL_glueIntervalH1_left]

end Restriction

section WeakSolutionAndRegularity

/-- Weak $H^1$-solution on $[-h, T_1]$ of the delay differential equation
$x'(t) = G(t, x_t)$ with initial history $x_0 = \Phi$. -/
@[expose] def IsH1FDESolutionOn {ι : Type*} {h T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ) (Φ : IntervalH1Vec ι (-h) 0)
    (x : IntervalH1Vec ι (-h) T₁) : Prop :=
  historyH1VecSegment x (left_mem_Icc.mpr hT₁) = Φ ∧
    ∀ i : ι, ∀ᵐ t ∂(volume.restrict (Ioo 0 T₁)), ∀ ht : t ∈ Icc 0 T₁,
      TauCeti.W1p.gradient (x i) t = G t (historyH1VecSegment x ht) i

/-- Unfolding identity for `ODE.IsH1FDESolutionOn`. -/
theorem isH1FDESolutionOn_def {ι : Type*} {h T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ) (Φ : IntervalH1Vec ι (-h) 0)
    (x : IntervalH1Vec ι (-h) T₁) :
    IsH1FDESolutionOn hT₁ G Φ x =
      (historyH1VecSegment x (left_mem_Icc.mpr hT₁) = Φ ∧
        ∀ i : ι, ∀ᵐ t ∂(volume.restrict (Ioo 0 T₁)), ∀ ht : t ∈ Icc 0 T₁,
          TauCeti.W1p.gradient (x i) t = G t (historyH1VecSegment x ht) i) := rfl

/-- Logical equivalence unfolding `ODE.IsH1FDESolutionOn`. -/
@[grind =] theorem isH1FDESolutionOn_iff {ι : Type*} {h T₁ : ℝ} {hT₁ : 0 ≤ T₁}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x : IntervalH1Vec ι (-h) T₁} :
    IsH1FDESolutionOn hT₁ G Φ x ↔
      historyH1VecSegment x (left_mem_Icc.mpr hT₁) = Φ ∧
        ∀ i : ι, ∀ᵐ t ∂(volume.restrict (Ioo 0 T₁)), ∀ ht : t ∈ Icc 0 T₁,
          TauCeti.W1p.gradient (x i) t = G t (historyH1VecSegment x ht) i := Iff.rfl

/-- Initial-history projection of `ODE.IsH1FDESolutionOn`. -/
theorem IsH1FDESolutionOn.initial {ι : Type*} {h T₁ : ℝ} {hT₁ : 0 ≤ T₁}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x : IntervalH1Vec ι (-h) T₁} (hx : IsH1FDESolutionOn hT₁ G Φ x) :
    historyH1VecSegment x (left_mem_Icc.mpr hT₁) = Φ := hx.1

/-- Almost-everywhere coordinate weak-gradient equation from `ODE.IsH1FDESolutionOn`. -/
theorem IsH1FDESolutionOn.ae_gradient_eq {ι : Type*} {h T₁ : ℝ} {hT₁ : 0 ≤ T₁}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x : IntervalH1Vec ι (-h) T₁} (hx : IsH1FDESolutionOn hT₁ G Φ x) (i : ι) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T₁)), ∀ ht : t ∈ Icc 0 T₁,
      TauCeti.W1p.gradient (x i) t = G t (historyH1VecSegment x ht) i := hx.2 i

/-- Congruence of `ODE.IsH1FDESolutionOn` when two vector fields agree along all history segments
of `x` on `[0, T₁]`. -/
theorem IsH1FDESolutionOn.congr_field {ι : Type*} {h T₁ : ℝ} {hT₁ : 0 ≤ T₁}
    {G₁ G₂ : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x : IntervalH1Vec ι (-h) T₁} (hx : IsH1FDESolutionOn hT₁ G₁ Φ x)
    (hG : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
      G₁ t (historyH1VecSegment x ht) = G₂ t (historyH1VecSegment x ht)) :
    IsH1FDESolutionOn hT₁ G₂ Φ x :=
  ⟨hx.1, fun i ↦ (hx.2 i).mono fun t ht hmem ↦ (ht hmem).trans (congrFun (hG t hmem) i)⟩

/-- Restricting a weak $H^1$-solution from `[-h, T₁]` to `[-h, T₂]` (`-h ≤ 0 ≤ T₂ ≤ T₁`) yields a
weak $H^1$-solution on `[-h, T₂]`. -/
theorem IsH1FDESolutionOn.restrict {ι : Type*} {h T₁ T₂ : ℝ} (hneg : -h ≤ 0) {hT₁ : 0 ≤ T₁}
    (hT₂ : 0 ≤ T₂) (hT₂₁ : T₂ ≤ T₁) {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) :
    IsH1FDESolutionOn hT₂ G Φ (restrictIntervalH1Vec hT₂₁ x) := by
  refine ⟨by rw [historyH1VecSegment_restrictIntervalH1Vec]; exact hx.1, fun i ↦ ?_⟩
  have hgr := TauCeti.W1p.gradient_restrictL_ae (U := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
    (Omega := ⟨Ioo (-h) T₁, isOpen_Ioo⟩)
    (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hT₂₁)) (x i)
  simp only [Opens.coe_mk] at hgr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hneg) hgr,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hT₂₁) (hx.2 i)]
    with t hgt hxt ht
  rw [restrictIntervalH1Vec_apply, hgt, historyH1VecSegment_restrictIntervalH1Vec]
  exact hxt (mem_Icc.mpr ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans hT₂₁⟩)

private lemma restrictIntervalH1Vec_zero_eq_initial {ι : Type*} [Finite ι] {h T₁ : ℝ}
    (hneg : -h < 0) {hT₁ : 0 ≤ T₁} {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) :
    restrictIntervalH1Vec hT₁ x = Φ := by
  cases nonempty_fintype ι
  refine intervalH1VecRepL_injective hneg ?_
  ext s i
  have h_eq : intervalH1VecRepL hneg (restrictIntervalH1Vec hT₁ x) s =
      intervalH1VecRepL hneg Φ s := by
    rw [intervalH1VecRepL_restrictIntervalH1Vec hneg hT₁ x s, ← hx.1,
      intervalH1VecRepL_historyH1VecSegment]
    exact congrArg (intervalH1VecRepL (hneg.trans_le hT₁) x) (Subtype.ext (by dsimp; ring))
  exact congrFun h_eq i

section C1Regularity

variable {ι : Type*} [Fintype ι] {h T₁ : ℝ}

/-- Coordinatewise integral equation for the continuous representative of a weak $H^1$-solution on
`[0, T₁]`. -/
theorem IsH1FDESolutionOn.rep_eq_add_integral (hneg : -h < 0) {hT₁ : 0 ≤ T₁}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) (t : Icc 0 T₁) (i : ι) :
    intervalH1VecRepL (hneg.trans_le hT₁) x
        ⟨t.val, mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp t.property).1,
          (mem_Icc.mp t.property).2⟩⟩ i =
      intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ i +
        ∫ s in (0 : ℝ)..t.val,
          G (projIcc 0 T₁ hT₁ s).val (historyH1VecSegment x (projIcc 0 T₁ hT₁ s).property) i := by
  have hT₁' : -h < T₁ := hneg.trans_le hT₁
  have h0_eq : intervalH1VecRepL hT₁' x ⟨0, mem_Icc.mpr ⟨hneg.le, hT₁⟩⟩ =
      intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ := by
    have h0 := intervalH1VecRepL_historyH1VecSegment hneg x (left_mem_Icc.mpr hT₁)
      ⟨0, right_mem_Icc.2 hneg.le⟩
    rw [hx.1] at h0
    simpa only [add_zero] using h0.symm
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hT₁' (x i)
    ⟨0, mem_Icc.mpr ⟨hneg.le, hT₁⟩⟩
    ⟨t.val, mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp t.property).1, (mem_Icc.mp t.property).2⟩⟩
  rw [intervalH1VecRepL_apply, ← sub_add_cancel
      (TauCeti.W1p.intervalRepresentativeL hT₁' (x i) _)
      (TauCeti.W1p.intervalRepresentativeL hT₁' (x i) ⟨0, mem_Icc.mpr ⟨hneg.le, hT₁⟩⟩),
    ← hftc, add_comm]
  congr 1
  · simpa only [intervalH1VecRepL_apply] using congrFun h0_eq i
  · rcases (mem_Icc.mp t.property).1.eq_or_lt with ht0 | ht_pos
    · rw [← ht0, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
        ← restrict_Ioo_eq_restrict_Ioc (μ := volume)]
      have hsub : Ioo 0 t.val ⊆ Ioo 0 T₁ := Ioo_subset_Ioo_right (mem_Icc.mp t.property).2
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hx.2 i),
        ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
      have hs_cc : s ∈ Icc 0 T₁ := Ioo_subset_Icc_self (hsub hs_mem)
      simpa only [projIcc_of_mem hT₁ hs_cc] using hs hs_cc

private lemma hasDerivWithinAt_of_continuous_rhs (hneg : -h < 0) (hT₁ : 0 ≤ T₁)
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x : IntervalH1Vec ι (-h) T₁} (hx : IsH1FDESolutionOn hT₁ G Φ x)
    (hcont : Continuous (fun t : Icc 0 T₁ ↦ G t.val (historyH1VecSegment x t.property)))
    {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    HasDerivWithinAt
      (fun r ↦ intervalH1VecRepL (hneg.trans_le hT₁) x
        (projIcc (-h) T₁ (hneg.trans_le hT₁).le r))
      (G t (historyH1VecSegment x ht)) (Icc 0 T₁) t := by
  rw [hasDerivWithinAt_pi]; intro i
  let g : ℝ → ℝ := fun s ↦
    G (projIcc 0 T₁ hT₁ s).val (historyH1VecSegment x (projIcc 0 T₁ hT₁ s).property) i
  have hg_cont : Continuous g := ((continuous_apply i).comp hcont).comp continuous_projIcc
  let c₀ : ℝ := intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ i
  have hF_deriv : HasDerivWithinAt (fun r ↦ c₀ + ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 T₁) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add
      c₀).hasDerivWithinAt
  have hgt_eq : g t = G t (historyH1VecSegment x ht) i := by
    dsimp only [g]; simp only [projIcc_of_mem hT₁ ht]
  rw [← hgt_eq]
  refine hF_deriv.congr (fun r hr ↦ ?_) ?_
  · have hr' : r ∈ Icc (-h) T₁ := mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp hr).1, (mem_Icc.mp hr).2⟩
    simpa only [projIcc_of_mem (hneg.trans_le hT₁).le hr'] using
      hx.rep_eq_add_integral hneg ⟨r, hr⟩ i
  · have ht' : t ∈ Icc (-h) T₁ := mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp ht).1, (mem_Icc.mp ht).2⟩
    simpa only [projIcc_of_mem (hneg.trans_le hT₁).le ht'] using
      hx.rep_eq_add_integral hneg ⟨t, ht⟩ i

/-- **Classical $C^1$ regularity characterization of weak $H^1$-solutions**: when `G` is continuous
on `[0, T₁] × IntervalH1Vec ι (-h) 0` and `-h < 0 ≤ T₁`, a class `x : IntervalH1Vec ι (-h) T₁`
satisfies `IsH1FDESolutionOn hT₁ G Φ x` if and only if its continuous representative coincides
with that of `Φ` on `[-h, 0]` and has classical derivative `G t x_t` within `[0, T₁]` at every
`t ∈ [0, T₁]`. -/
theorem isH1FDESolutionOn_iff_hasDerivWithinAt (hneg : -h < 0) (hT₁ : 0 ≤ T₁)
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T₁ ×ˢ univ))
    (Φ : IntervalH1Vec ι (-h) 0) (x : IntervalH1Vec ι (-h) T₁) :
    IsH1FDESolutionOn hT₁ G Φ x ↔
      (∀ s : Icc (-h) 0,
        intervalH1VecRepL (hneg.trans_le hT₁) x
          ⟨s.val, mem_Icc.mpr ⟨(mem_Icc.mp s.property).1, (mem_Icc.mp s.property).2.trans hT₁⟩⟩ =
          intervalH1VecRepL hneg Φ s) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
        HasDerivWithinAt
          (fun r ↦ intervalH1VecRepL (hneg.trans_le hT₁) x
            (projIcc (-h) T₁ (hneg.trans_le hT₁).le r))
          (G t (historyH1VecSegment x ht)) (Icc 0 T₁) t := by
  have hcont : Continuous (fun t : Icc 0 T₁ ↦ G t.val (historyH1VecSegment x t.property)) :=
    hG.comp_continuous (continuous_subtypeVal.prodMk (continuous_historyH1VecSegment x))
      fun t ↦ mk_mem_prod t.property (mem_univ _)
  constructor
  · intro hx
    refine ⟨fun s ↦ ?_, fun t ht ↦ hasDerivWithinAt_of_continuous_rhs hneg hT₁ hx hcont ht⟩
    have h0 := intervalH1VecRepL_historyH1VecSegment hneg x (left_mem_Icc.mpr hT₁) s
    rw [hx.1] at h0
    simpa only [add_zero] using h0.symm
  · rintro ⟨hinit, hderiv⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · refine intervalH1VecRepL_injective hneg ?_
      ext s i; rw [intervalH1VecRepL_historyH1VecSegment]
      simpa only [add_zero] using congrFun (hinit s) i
    · rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL
        (hneg.trans_le hT₁) (x i)] with t ht_ae ht_oo
      intro ht_cc
      have ht_ioc : t ∈ uIoc (-h) T₁ :=
        uIoc_of_le (hneg.trans_le hT₁).le ▸
          ⟨hneg.trans (mem_Ioo.mp ht_oo).1, (mem_Ioo.mp ht_oo).2.le⟩
      have hd1 : HasDerivAt
          (fun r ↦ intervalH1VecRepL (hneg.trans_le hT₁) x
            (projIcc (-h) T₁ (hneg.trans_le hT₁).le r) i)
          (TauCeti.W1p.gradient (x i) t) t := by
        simpa only [intervalH1VecRepL_apply] using ht_ae ht_ioc
      have hd2 : HasDerivAt
          (fun r ↦ intervalH1VecRepL (hneg.trans_le hT₁) x
            (projIcc (-h) T₁ (hneg.trans_le hT₁).le r) i)
          (G t (historyH1VecSegment x ht_cc) i) t :=
        ((hasDerivWithinAt_pi.mp (hderiv t ht_cc) i).hasDerivAt
          (Icc_mem_nhds (mem_Ioo.mp ht_oo).1 (mem_Ioo.mp ht_oo).2))
      exact hd1.unique hd2

/-- Classical derivative within `[0, T₁]` at every `t ∈ [0, T₁]` for a weak $H^1$-solution when
`G` is continuous on `[0, T₁] × univ`. -/
theorem IsH1FDESolutionOn.hasDerivWithinAt (hneg : -h < 0) {hT₁ : 0 ≤ T₁}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T₁ ×ˢ univ))
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    HasDerivWithinAt
      (fun r ↦ intervalH1VecRepL (hneg.trans_le hT₁) x
        (projIcc (-h) T₁ (hneg.trans_le hT₁).le r))
      (G t (historyH1VecSegment x ht)) (Icc 0 T₁) t :=
  ((isH1FDESolutionOn_iff_hasDerivWithinAt hneg hT₁ hG Φ x).mp hx).2 t ht

/-- Interior two-sided `HasDerivAt` on `(0, T₁)` for a weak $H^1$-solution when `G` is continuous
on `[0, T₁] × univ`. -/
theorem IsH1FDESolutionOn.hasDerivAt (hneg : -h < 0) {hT₁ : 0 ≤ T₁}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T₁ ×ˢ univ))
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) {t : ℝ} (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt
      (fun r ↦ intervalH1VecRepL (hneg.trans_le hT₁) x
        (projIcc (-h) T₁ (hneg.trans_le hT₁).le r))
      (G t (historyH1VecSegment x (Ioo_subset_Icc_self ht))) t :=
  (hx.hasDerivWithinAt hneg hG (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds (mem_Ioo.mp ht).1 (mem_Ioo.mp ht).2)

/-- Classical `ContDiffOn ℝ 1` smoothness on `[0, T₁]` (`0 < T₁`) for the continuous representative
of any weak $H^1$-solution when `G` is continuous on `[0, T₁] × univ`. -/
theorem IsH1FDESolutionOn.contDiffOn (hneg : -h < 0) (hT₁ : 0 < T₁)
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T₁ ×ˢ univ))
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁.le G Φ x) :
    ContDiffOn ℝ 1
      (fun r ↦ intervalH1VecRepL (hneg.trans hT₁) x
        (projIcc (-h) T₁ (hneg.trans hT₁).le r)) (Icc 0 T₁) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 T₁) := uniqueDiffOn_Icc hT₁
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun t ht ↦ (hx.hasDerivWithinAt hneg hG ht).differentiableWithinAt, ?_⟩
  let g : ℝ → ι → ℝ := fun r ↦
    G (projIcc 0 T₁ hT₁.le r).val (historyH1VecSegment x (projIcc 0 T₁ hT₁.le r).property)
  have hg_cont : Continuous g :=
    (hG.comp_continuous (continuous_subtypeVal.prodMk (continuous_historyH1VecSegment x))
      fun s ↦ mk_mem_prod s.property (mem_univ _)).comp continuous_projIcc
  refine hg_cont.continuousOn.congr fun t ht ↦ ?_
  rw [(hx.hasDerivWithinAt hneg hG ht).derivWithin (huniq t ht)]
  dsimp only [g]; simp only [projIcc_of_mem hT₁.le ht]

private lemma hasBoundedWeakDerivVec_of_solution_bound (hneg : -h < 0) (hT₁ : 0 ≤ T₁) {α₀ M : ℝ}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    (hΦ : HasBoundedWeakDerivVec α₀ Φ) {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x)
    (hM : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), ‖G t (historyH1VecSegment x ht)‖ ≤ M) :
    HasBoundedWeakDerivVec (max (max α₀ 0) (max M 0)) x := by
  set α := max (max α₀ 0) (max M 0)
  have hres0 := restrictIntervalH1Vec_zero_eq_initial hneg hx
  intro i
  rw [hasBoundedWeakDeriv_iff, restrict_Ioo_split hneg.le hT₁, ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · have hgr := TauCeti.W1p.gradient_restrictL_ae (U := ⟨Ioo (-h) 0, isOpen_Ioo⟩)
      (Omega := ⟨Ioo (-h) T₁, isOpen_Ioo⟩)
      (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hT₁)) (x i)
    simp only [Opens.coe_mk] at hgr
    have hΦi : ∀ᵐ t ∂(volume.restrict (Ioo (-h) 0)), |TauCeti.W1p.gradient (Φ i) t| ≤ α :=
      (hasBoundedWeakDeriv_iff.mp (hΦ i)).mono fun _ ht ↦
        ht.trans ((le_max_left α₀ 0).trans (le_max_left _ _))
    filter_upwards [hgr, hΦi] with t hgt hbd
    have hxi : restrictIntervalH1Vec hT₁ x i = Φ i := congrArg (fun u ↦ u i) hres0
    rw [restrictIntervalH1Vec_apply] at hxi
    rw [← hgt, hxi]; exact hbd
  · filter_upwards [hx.2 i, ae_restrict_mem measurableSet_Ioo] with t hxt ht_oo
    have ht_cc : t ∈ Icc 0 T₁ := Ioo_subset_Icc_self ht_oo
    rw [hxt ht_cc]
    have hpi : |G t (historyH1VecSegment x ht_cc) i| ≤ ‖G t (historyH1VecSegment x ht_cc)‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (G t (historyH1VecSegment x ht_cc)) i
    exact (hpi.trans (hM t ht_cc)).trans ((le_max_left M 0).trans (le_max_right _ _))

end C1Regularity

/-- Every weak $H^1$-solution on `[-h, T₁]` with initial history `Φ ∈ V_{α₀}` and continuous
vector field `G` on `[0, T₁] × U` (containing all histories `x_t`) belongs to `V_α(-h, T₁)` for
some `α > 0`. -/
theorem IsH1FDESolutionOn.exists_hasBoundedWeakDerivVec {ι : Type*} [Finite ι] {h T₁ : ℝ}
    (hneg : -h < 0) {hT₁ : 0 ≤ T₁} {α₀ : ℝ}
    {U : Set (IntervalH1Vec ι (-h) 0)} {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T₁ ×ˢ U))
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    {x : IntervalH1Vec ι (-h) T₁} (hx : IsH1FDESolutionOn hT₁ G Φ x)
    (hxU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) :
    ∃ α : ℝ, 0 < α ∧ HasBoundedWeakDerivVec α x := by
  cases nonempty_fintype ι
  let g : C(Icc 0 T₁, ι → ℝ) :=
    ⟨fun t ↦ G t.val (historyH1VecSegment x t.property),
      hG.comp_continuous (continuous_subtypeVal.prodMk (continuous_historyH1VecSegment x))
        fun t ↦ mk_mem_prod t.property (hxU t.val t.property)⟩
  have hbd := hasBoundedWeakDerivVec_of_solution_bound hneg hT₁ hΦ hx
    (fun t ht ↦ g.norm_coe_le_norm ⟨t, ht⟩)
  refine ⟨max 1 (max (max α₀ 0) (max ‖g‖ 0)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  exact hasBoundedWeakDerivVec_mono (le_max_right _ _) hbd

end WeakSolutionAndRegularity

/-! ### 2. Local `H¹` Well-Posedness via Slice Grönwall Uniqueness and Banach Contraction -/

section LocalWellPosedness

private lemma sq_intervalIntegral_zero_le {r : ℝ} (hr : 0 ≤ r) {d : ℝ → ℝ} (hd : Continuous d) :
    (∫ σ in (0 : ℝ)..r, d σ) ^ 2 ≤ r * ∫ σ in (0 : ℝ)..r, d σ ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · set I := ∫ σ in (0 : ℝ)..r, d σ
    set c := I / r
    have hnn : 0 ≤ ∫ σ in (0 : ℝ)..r, (d σ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hr_pos.le fun _ _ ↦ sq_nonneg _
    have hsub_eq : (fun σ ↦ (d σ - c) ^ 2) = fun σ ↦ d σ ^ 2 - 2 * c * d σ + c ^ 2 :=
      funext fun _ ↦ by ring
    have hd_int : IntervalIntegrable d volume 0 r := hd.intervalIntegrable 0 r
    have hd2_int : IntervalIntegrable (fun σ ↦ d σ ^ 2) volume 0 r :=
      (hd.pow 2).intervalIntegrable 0 r
    rw [hsub_eq,
      intervalIntegral.integral_add (hd2_int.sub (hd_int.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hd2_int (hd_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hnn
    have hmul : 0 ≤ r * ((∫ σ in (0 : ℝ)..r, d σ ^ 2) - 2 * c * I + r * c ^ 2) :=
      mul_nonneg hr_pos.le hnn
    have hid : r * ((∫ σ in (0 : ℝ)..r, d σ ^ 2) - 2 * c * I + r * c ^ 2) =
        r * (∫ σ in (0 : ℝ)..r, d σ ^ 2) - I ^ 2 := by
      dsimp only [c]; have hr0 : r ≠ 0 := hr_pos.ne'; field_simp; ring
    linarith

variable {ι : Type*} [Fintype ι] {h T T₁ T₂ : ℝ}

/-- **Local-slice Grönwall uniqueness**: if `G` is continuous on `[0, T₂] × U` and uniformly
Lipschitz on `U ∩ V_α` for every `α > 0`, then any two weak $H^1$-solutions `x, y` on `[-h, T₂]`
sharing initial history `Φ ∈ V_{α₀}` whose history segments remain in `U` are equal. -/
theorem eq_of_isH1FDESolutionOn_on (hneg : -h < 0) (hT₂ : 0 ≤ T₂) {α₀ : ℝ}
    {U : Set (IntervalH1Vec ι (-h) 0)} {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T₂ ×ˢ U))
    (hG_lip : ∀ α : ℝ, 0 < α →
      ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T₂, LipschitzOnWith L (G t) (U ∩ {u | HasBoundedWeakDerivVec α u}))
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    {x y : IntervalH1Vec ι (-h) T₂}
    (hx : IsH1FDESolutionOn hT₂ G Φ x) (hy : IsH1FDESolutionOn hT₂ G Φ y)
    (hxU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₂), historyH1VecSegment x ht ∈ U)
    (hyU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₂), historyH1VecSegment y ht ∈ U) :
    x = y := by
  have hT₂' : -h < T₂ := hneg.trans_le hT₂
  obtain ⟨αx, hαx_pos, hαx⟩ := hx.exists_hasBoundedWeakDerivVec hneg hG_cont hΦ hxU
  obtain ⟨αy, _, hαy⟩ := hy.exists_hasBoundedWeakDerivVec hneg hG_cont hΦ hyU
  let α : ℝ := max αx αy
  have hα_pos : 0 < α := lt_of_lt_of_le hαx_pos (le_max_left αx αy)
  have hx_bd : HasBoundedWeakDerivVec α x := hasBoundedWeakDerivVec_mono (le_max_left αx αy) hαx
  have hy_bd : HasBoundedWeakDerivVec α y := hasBoundedWeakDerivVec_mono (le_max_right αx αy) hαy
  obtain ⟨L, hL⟩ := hG_lip α hα_pos
  let gx : C(Icc 0 T₂, ι → ℝ) :=
    ⟨fun t ↦ G t.val (historyH1VecSegment x t.property),
      hG_cont.comp_continuous (continuous_subtypeVal.prodMk (continuous_historyH1VecSegment x))
        fun t ↦ mk_mem_prod t.property (hxU t.val t.property)⟩
  let gy : C(Icc 0 T₂, ι → ℝ) :=
    ⟨fun t ↦ G t.val (historyH1VecSegment y t.property),
      hG_cont.comp_continuous (continuous_subtypeVal.prodMk (continuous_historyH1VecSegment y))
        fun t ↦ mk_mem_prod t.property (hyU t.val t.property)⟩
  let d : ℝ → ι → ℝ := fun r ↦ (gx - gy) (projIcc 0 T₂ hT₂ r)
  have hd_cont : Continuous d := (gx - gy).continuous.comp continuous_projIcc
  let ψ : ℝ → ℝ := fun r ↦ ‖d r‖ ^ 2
  have hψ_cont : Continuous ψ := hd_cont.norm.pow 2
  have hψ_nn : ∀ r, 0 ≤ ψ r := fun _ ↦ sq_nonneg _
  let f : ℝ → ℝ := fun t ↦ ∫ σ in (0 : ℝ)..t, ψ σ
  have hf_deriv : ∀ t, HasDerivAt f (ψ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
      hψ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hψ_cont.continuousAt
  have hf_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ f t := fun ht ↦
    intervalIntegral.integral_nonneg ht fun _ _ ↦ hψ_nn _
  set w : IntervalH1Vec ι (-h) T₂ := x - y
  have hw_res0 : restrictIntervalH1Vec hT₂ w = 0 := by
    ext i : 1
    have hx0 := congrArg (fun u ↦ u i) (restrictIntervalH1Vec_zero_eq_initial hneg hx)
    have hy0 := congrArg (fun u ↦ u i) (restrictIntervalH1Vec_zero_eq_initial hneg hy)
    simp only [restrictIntervalH1Vec_apply] at hx0 hy0 ⊢
    rw [PiLp.sub_apply, map_sub, hx0, hy0, sub_self, PiLp.zero_apply]
  have hw_rep_pos : ∀ (r : Icc 0 T₂) (i : ι),
      intervalH1VecRepL hT₂' w
        ⟨r.val, mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp r.property).1,
          (mem_Icc.mp r.property).2⟩⟩ i =
        ∫ σ in (0 : ℝ)..r.val, d σ i := fun r i ↦ by
    let r' : Icc (-h) T₂ :=
      ⟨r.val, mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp r.property).1, (mem_Icc.mp r.property).2⟩⟩
    have hrx : intervalH1VecRepL hT₂' x r' i =
        intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ i +
          ∫ σ in (0 : ℝ)..r.val, gx (projIcc 0 T₂ hT₂ σ) i := hx.rep_eq_add_integral hneg r i
    have hry : intervalH1VecRepL hT₂' y r' i =
        intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ i +
          ∫ σ in (0 : ℝ)..r.val, gy (projIcc 0 T₂ hT₂ σ) i := hy.rep_eq_add_integral hneg r i
    have hw_sub : intervalH1VecRepL hT₂' w r' i =
        intervalH1VecRepL hT₂' x r' i - intervalH1VecRepL hT₂' y r' i := by
      simp only [w, map_sub, sub_apply, Pi.sub_apply]
    have hgx_i : Continuous (fun σ ↦ gx (projIcc 0 T₂ hT₂ σ) i) :=
      ((continuous_apply i).comp gx.continuous).comp continuous_projIcc
    have hgy_i : Continuous (fun σ ↦ gy (projIcc 0 T₂ hT₂ σ) i) :=
      ((continuous_apply i).comp gy.continuous).comp continuous_projIcc
    have hsub_int : (∫ σ in (0 : ℝ)..r.val, gx (projIcc 0 T₂ hT₂ σ) i) -
        ∫ σ in (0 : ℝ)..r.val, gy (projIcc 0 T₂ hT₂ σ) i = ∫ σ in (0 : ℝ)..r.val, d σ i :=
      (intervalIntegral.integral_sub (hgx_i.intervalIntegrable 0 r.val)
        (hgy_i.intervalIntegrable 0 r.val)).symm
    change intervalH1VecRepL hT₂' w r' i = _
    linarith [hw_sub, hrx, hry, hsub_int]
  have hw_sq_pos : ∀ (r : Icc 0 T₂) (i : ι),
      intervalH1VecRepL hT₂' w
        ⟨r.val, mem_Icc.mpr ⟨hneg.le.trans (mem_Icc.mp r.property).1,
          (mem_Icc.mp r.property).2⟩⟩ i ^ 2 ≤
        T₂ * f r.val := fun r i ↦ by
    rw [hw_rep_pos r i]
    have hdi_cont : Continuous (fun σ ↦ d σ i) := (continuous_apply i).comp hd_cont
    have hdi_le : ∀ σ, (d σ i) ^ 2 ≤ ψ σ := fun σ ↦ by
      have hpi : |d σ i| ≤ ‖d σ‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (d σ) i
      simpa only [ψ, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpi 2
    have hint_le : ∫ σ in (0 : ℝ)..r.val, d σ i ^ 2 ≤ f r.val :=
      intervalIntegral.integral_mono_on (mem_Icc.mp r.property).1
        ((hdi_cont.pow 2).intervalIntegrable 0 r.val) (hψ_cont.intervalIntegrable 0 r.val)
        fun σ _ ↦ hdi_le σ
    calc (∫ σ in (0 : ℝ)..r.val, d σ i) ^ 2
        ≤ r.val * ∫ σ in (0 : ℝ)..r.val, d σ i ^ 2 :=
          sq_intervalIntegral_zero_le (mem_Icc.mp r.property).1 hdi_cont
      _ ≤ r.val * f r.val := mul_le_mul_of_nonneg_left hint_le (mem_Icc.mp r.property).1
      _ ≤ T₂ * f r.val :=
        mul_le_mul_of_nonneg_right (mem_Icc.mp r.property).2 (hf_nn (mem_Icc.mp r.property).1)
  have hseg_norm_sq : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₂),
      ‖historyH1VecSegment w ht‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (T₂ ^ 2 + 1) * f t := fun t ht ↦ by
    rw [norm_sq_intervalH1Vec]
    have hcoord : ∀ i : ι, ‖historyH1VecSegment w ht i‖ ^ 2 ≤ (T₂ ^ 2 + 1) * f t := fun i ↦ by
      let q : ℝ → ℝ := fun r ↦ TauCeti.W1p.value (w i) r ^ 2 + TauCeti.W1p.gradient (w i) r ^ 2
      have hq_int : IntegrableOn q (Ioo (-h) T₂) volume :=
        (integrable_value_gradient_sq (w i)).1.add (integrable_value_gradient_sq (w i)).2
      have hae_seg : ∫ s in Ioo (-h) 0,
            (TauCeti.W1p.value (historyH1Segment (w i) ht) s ^ 2 +
              TauCeti.W1p.gradient (historyH1Segment (w i) ht) s ^ 2) =
          ∫ s in Ioo (-h) 0, q (s + t) := by
        refine integral_congr_ae ?_
        filter_upwards [value_historyH1Segment_ae (w i) ht, gradient_historyH1Segment_ae (w i) ht]
          with s hv hg; dsimp only [q]; rw [hv, hg]
      have himg : (· + t) '' Ioo (-h) 0 = Ioo (-h + t) t := by
        ext r; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨s, hs, hsr⟩ ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          fun hr ↦ ⟨r - t, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by ring⟩⟩
      have hshift : ∫ s in Ioo (-h) 0, q (s + t) = ∫ r in Ioo (-h + t) t, q r := by
        rw [← himg, (measurePreserving_add_right volume t).setIntegral_image_emb
          (measurableEmbedding_addRight t)]
      have hsub1 : Ioo (-h + t) t ⊆ Ioo (-h) t := fun _ hr ↦
        mem_Ioo.mpr ⟨by linarith [(mem_Ioo.mp hr).1, (mem_Icc.mp ht).1], (mem_Ioo.mp hr).2⟩
      have hsub2 : Ioo (-h) t ⊆ Ioo (-h) T₂ := Ioo_subset_Ioo_right (mem_Icc.mp ht).2
      have hmono : ∫ r in Ioo (-h + t) t, q r ≤ ∫ r in Ioo (-h) t, q r :=
        setIntegral_mono_set (hq_int.mono_set hsub2)
          (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Eventually.of_forall hsub1)
      have hsplit : ∫ r in Ioo (-h) t, q r =
          (∫ r in Ioo (-h) 0, q r) + ∫ r in Ioo 0 t, q r := by
        have hq_t : Integrable q (volume.restrict (Ioo (-h) t)) := hq_int.mono_set hsub2
        rw [restrict_Ioo_split hneg.le (mem_Icc.mp ht).1] at hq_t ⊢
        exact integral_add_measure hq_t.left_of_add_measure hq_t.right_of_add_measure
      have hzero_left : ∫ r in Ioo (-h) 0, q r = 0 := by
        have hwi0 : restrictIntervalH1Vec hT₂ w i = 0 := by rw [hw_res0, PiLp.zero_apply]
        rw [restrictIntervalH1Vec_apply] at hwi0
        have hv_res := TauCeti.W1p.value_restrictL_ae (U := ⟨Ioo (-h) 0, isOpen_Ioo⟩)
          (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
          (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hT₂)) (w i)
        have hg_res := TauCeti.W1p.gradient_restrictL_ae (U := ⟨Ioo (-h) 0, isOpen_Ioo⟩)
          (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
          (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hT₂)) (w i)
        rw [hwi0, map_zero] at hv_res
        rw [hwi0, map_zero] at hg_res
        have hv0 :=
          Lp.coeFn_zero ℝ 2 (volume.restrict ((⟨Ioo (-h) 0, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
        simp only [Opens.coe_mk] at hv_res hg_res hv0
        have hq0 : q =ᵐ[volume.restrict (Ioo (-h) 0)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hv_res, hg_res, hv0] with r hvr hgr h0r
          dsimp only [q]; rw [← hvr, ← hgr, h0r]; simp
        exact (integral_congr_ae hq0).trans (by simp)
      have hpos_bound : ∫ r in Ioo 0 t, q r ≤ (T₂ ^ 2 + 1) * f t := by
        rcases (mem_Icc.mp ht).1.eq_or_lt with rfl | ht_pos
        · rw [Ioo_self, Measure.restrict_empty, integral_zero_measure]
          exact mul_nonneg (by positivity) (hf_nn le_rfl)
        · have hsub_0t : Ioo 0 t ⊆ Ioo 0 T₂ := Ioo_subset_Ioo_right (mem_Icc.mp ht).2
          have hsub_hT₂ : Ioo 0 t ⊆ Ioo (-h) T₂ :=
            (Ioo_subset_Ioo_left hneg.le).trans (Ioo_subset_Ioo_right (mem_Icc.mp ht).2)
          have hgrad_sub : TauCeti.W1p.gradient (w i) =
              TauCeti.W1p.gradient (x i) - TauCeti.W1p.gradient (y i) := by
            simp only [w, PiLp.sub_apply, map_sub]
          have hcoe_sub := Lp.coeFn_sub (TauCeti.W1p.gradient (x i)) (TauCeti.W1p.gradient (y i))
          simp only [Opens.coe_mk] at hcoe_sub
          have hq_le_ae : ∀ᵐ r ∂(volume.restrict (Ioo 0 t)), q r ≤ T₂ * f t + ψ r := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_hT₂
                (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT₂' (w i)),
              ae_restrict_of_ae_restrict_of_subset hsub_hT₂ hcoe_sub,
              ae_restrict_of_ae_restrict_of_subset hsub_0t (hx.2 i),
              ae_restrict_of_ae_restrict_of_subset hsub_0t (hy.2 i),
              ae_restrict_mem measurableSet_Ioo] with r hvr hgsub hxr hyr hr_oo
            have hr_cc : r ∈ Icc 0 T₂ := Ioo_subset_Icc_self (hsub_0t hr_oo)
            have hr_hcc : r ∈ Icc (-h) T₂ := Ioo_subset_Icc_self (hsub_hT₂ hr_oo)
            have hfr_le : f r ≤ f t :=
              intervalIntegral.integral_mono_interval le_rfl (mem_Ioo.mp hr_oo).1.le
                (mem_Ioo.mp hr_oo).2.le (Eventually.of_forall hψ_nn)
                (hψ_cont.intervalIntegrable 0 t)
            have hv_le : TauCeti.W1p.value (w i) r ^ 2 ≤ T₂ * f t := by
              rw [hvr, projIcc_of_mem hT₂'.le hr_hcc, ← intervalH1VecRepL_apply]
              exact (hw_sq_pos ⟨r, hr_cc⟩ i).trans (mul_le_mul_of_nonneg_left hfr_le hT₂)
            have hg_le : TauCeti.W1p.gradient (w i) r ^ 2 ≤ ψ r := by
              rw [hgrad_sub, hgsub, Pi.sub_apply, hxr hr_cc, hyr hr_cc]
              have hd_eq : G r (historyH1VecSegment x hr_cc) i -
                  G r (historyH1VecSegment y hr_cc) i = d r i := by
                dsimp only [d]; rw [projIcc_of_mem hT₂ hr_cc]; rfl
              rw [hd_eq]
              have hpi : |d r i| ≤ ‖d r‖ := by
                simpa only [Real.norm_eq_abs] using norm_le_pi_norm (d r) i
              simpa only [ψ, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpi 2
            exact add_le_add hv_le hg_le
          have hrhs_int : IntegrableOn (fun r ↦ T₂ * f t + ψ r) (Ioo 0 t) volume :=
            ((continuous_const.add hψ_cont).intervalIntegrable 0 t).1.mono_set Ioo_subset_Ioc_self
          calc ∫ r in Ioo 0 t, q r
              ≤ ∫ r in Ioo 0 t, (T₂ * f t + ψ r) :=
                setIntegral_mono_ae_restrict (hq_int.mono_set hsub_hT₂) hrhs_int hq_le_ae
            _ = ∫ r in (0 : ℝ)..t, (T₂ * f t + ψ r) := by
                rw [intervalIntegral.integral_of_le ht_pos.le,
                  ← restrict_Ioo_eq_restrict_Ioc (μ := volume)]
            _ = t * (T₂ * f t) + f t := by
                rw [intervalIntegral.integral_add intervalIntegrable_const
                  (hψ_cont.intervalIntegrable 0 t), intervalIntegral.integral_const, sub_zero,
                  smul_eq_mul]
            _ ≤ T₂ * (T₂ * f t) + f t := by
                gcongr
                · exact mul_nonneg hT₂ (hf_nn ht_pos.le)
                · exact (mem_Icc.mp ht).2
            _ = (T₂ ^ 2 + 1) * f t := by ring
      rw [historyH1VecSegment_apply, TauCeti.W1p.norm_sq_eq_setIntegral_Ioo, hae_seg, hshift]
      linarith
    calc ∑ i : ι, ‖historyH1VecSegment w ht i‖ ^ 2
        ≤ ∑ _i : ι, ((T₂ ^ 2 + 1) * f t) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (Fintype.card ι : ℝ) * (T₂ ^ 2 + 1) * f t := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let K : ℝ := (L : ℝ) ^ 2 * (Fintype.card ι : ℝ) * (T₂ ^ 2 + 1)
  have hψ_gronwall : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₂), ψ t ≤ K * f t := fun t ht ↦ by
    have hx_mem : historyH1VecSegment x ht ∈ U ∩ {u | HasBoundedWeakDerivVec α u} :=
      ⟨hxU t ht, hasBoundedWeakDerivVec_historyH1VecSegment hx_bd ht⟩
    have hy_mem : historyH1VecSegment y ht ∈ U ∩ {u | HasBoundedWeakDerivVec α u} :=
      ⟨hyU t ht, hasBoundedWeakDerivVec_historyH1VecSegment hy_bd ht⟩
    have hlip_t := (hL t ht).norm_sub_le hx_mem hy_mem
    have hd_eq : ‖d t‖ = ‖G t (historyH1VecSegment x ht) - G t (historyH1VecSegment y ht)‖ := by
      dsimp only [d]; rw [projIcc_of_mem hT₂ ht]; rfl
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hd_eq.trans_le hlip_t) 2
    rw [mul_pow, ← historyH1VecSegment_sub] at hsq
    calc ψ t ≤ (L : ℝ) ^ 2 * ‖historyH1VecSegment w ht‖ ^ 2 := hsq
      _ ≤ (L : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * (T₂ ^ 2 + 1) * f t) :=
          mul_le_mul_of_nonneg_left (hseg_norm_sq t ht) (sq_nonneg _)
      _ = K * f t := by dsimp only [K]; ring
  have hf_zero : ∀ t ∈ Icc 0 T₂, f t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
      intervalIntegral.integral_same
      (fun t ht ↦ by
        have ht_cc : t ∈ Icc 0 T₂ := Ico_subset_Icc_self ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hψ_nn t),
          abs_of_nonneg (hf_nn (mem_Icc.mp ht_cc).1)]
        exact hψ_gronwall t ht_cc)
  have hd_zero : ∀ t ∈ Icc 0 T₂, d t = 0 := fun t ht ↦ by
    have hle : ψ t ≤ 0 := by simpa only [hf_zero t ht, mul_zero] using hψ_gronwall t ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (hψ_nn t)))
  have hw_zero : w = 0 := by
    refine intervalH1VecRepL_injective hT₂' ?_
    ext s i
    rw [map_zero, zero_apply, Pi.zero_apply]
    rcases le_or_gt s.val 0 with hs0 | hs_pos
    · have hs_neg : s.val ∈ Icc (-h) 0 := mem_Icc.mpr ⟨(mem_Icc.mp s.property).1, hs0⟩
      have hres := congrFun (intervalH1VecRepL_restrictIntervalH1Vec hneg hT₂ w ⟨s.val, hs_neg⟩) i
      rw [hw_res0, map_zero, zero_apply, Pi.zero_apply] at hres
      exact hres.symm
    · have hs_cc : s.val ∈ Icc 0 T₂ := mem_Icc.mpr ⟨hs_pos.le, (mem_Icc.mp s.property).2⟩
      rw [hw_rep_pos ⟨s.val, hs_cc⟩ i]
      have h0_on : EqOn (fun σ ↦ d σ i) 0 (uIcc 0 s.val) := fun σ hσ ↦ by
        rw [uIcc_of_le hs_pos.le] at hσ
        exact congrFun (hd_zero σ (mem_Icc.mpr ⟨(mem_Icc.mp hσ).1,
          (mem_Icc.mp hσ).2.trans (mem_Icc.mp s.property).2⟩)) i
      exact (intervalIntegral.integral_congr h0_on).trans intervalIntegral.integral_zero
  exact sub_eq_zero.mp hw_zero

/-- **Global-slice uniqueness on any subinterval `[0, T₂] ⊆ [0, T]`**: if `G` satisfies
`ODE.IsAlmostUniformlyLipschitz h T G` and `Φ ∈ V_{α₀}`, then at most one weak $H^1$-solution
exists on `[-h, T₂]` for any `0 ≤ T₂ ≤ T`. -/
theorem eq_of_isH1FDESolutionOn (hneg : -h < 0) (hT₂ : 0 ≤ T₂) (hT₂T : T₂ ≤ T) {α₀ : ℝ}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} (hG : IsAlmostUniformlyLipschitz h T G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    {x y : IntervalH1Vec ι (-h) T₂}
    (hx : IsH1FDESolutionOn hT₂ G Φ x) (hy : IsH1FDESolutionOn hT₂ G Φ y) :
    x = y := by
  have hG₂ := hG.mono hT₂T
  exact eq_of_isH1FDESolutionOn_on hneg hT₂ hG₂.1
    (fun α hα ↦ by
      obtain ⟨L, hL⟩ := hG₂.2 α hα
      exact ⟨L, fun t ht ↦ by simpa only [univ_inter] using hL t ht⟩)
    hΦ hx hy (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)

/-- **Compatibility across horizons `0 ≤ T₁ ≤ T₂ ≤ T`**: restricting any weak $H^1$-solution on
`[-h, T₂]` to `[-h, T₁]` recovers the unique weak $H^1$-solution on `[-h, T₁]`. -/
theorem restrictIntervalH1Vec_eq_of_isH1FDESolutionOn (hneg : -h < 0) {hT₁ : 0 ≤ T₁}
    {hT₂ : 0 ≤ T₂} (hT₁₂ : T₁ ≤ T₂) (hT₂T : T₂ ≤ T) {α₀ : ℝ}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} (hG : IsAlmostUniformlyLipschitz h T G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    {x : IntervalH1Vec ι (-h) T₁} {y : IntervalH1Vec ι (-h) T₂}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) (hy : IsH1FDESolutionOn hT₂ G Φ y) :
    restrictIntervalH1Vec hT₁₂ y = x :=
  eq_of_isH1FDESolutionOn hneg hT₁ (hT₁₂.trans hT₂T) hG hΦ (hy.restrict hneg.le hT₁ hT₁₂) hx

end LocalWellPosedness

section PicardContractionHelpers

private lemma rightIntegralFun_hasDerivAt {ι : Type*} {T₁ : ℝ} (hT₁ : 0 < T₁) (c₀ : ι → ℝ)
    (v : C(Icc 0 T₁, ι → ℝ)) (i : ι) (t : ℝ) :
    HasDerivAt (fun r ↦ c₀ i + ∫ s in (0 : ℝ)..r, v (projIcc 0 T₁ hT₁.le s) i)
      (v (projIcc 0 T₁ hT₁.le t) i) t := by
  have hv_cont : Continuous (fun s ↦ v (projIcc 0 T₁ hT₁.le s) i) :=
    ((continuous_apply i).comp v.continuous).comp continuous_projIcc
  exact (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
    hv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hv_cont.continuousAt).const_add (c₀ i)

private lemma rightIntegralFun_ac {ι : Type*} [Finite ι] {T₁ : ℝ} (hT₁ : 0 < T₁) (c₀ : ι → ℝ)
    (v : C(Icc 0 T₁, ι → ℝ)) (i : ι) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ c₀ i + ∫ s in (0 : ℝ)..r, v (projIcc 0 T₁ hT₁.le s) i) 0 T₁ := by
  cases nonempty_fintype ι
  have hlip : LipschitzWith ‖v‖₊ (fun r ↦ c₀ i + ∫ s in (0 : ℝ)..r, v (projIcc 0 T₁ hT₁.le s) i) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (rightIntegralFun_hasDerivAt hT₁ c₀ v i t).differentiableAt) fun t ↦ by
        rw [(rightIntegralFun_hasDerivAt hT₁ c₀ v i t).deriv, ← NNReal.coe_le_coe,
          coe_nnNorm, coe_nnNorm, Real.norm_eq_abs]
        have hpi : |v (projIcc 0 T₁ hT₁.le t) i| ≤ ‖v (projIcc 0 T₁ hT₁.le t)‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v (projIcc 0 T₁ hT₁.le t)) i
        exact hpi.trans (v.norm_coe_le_norm _)
  exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma rightIntegralFun_memLp {ι : Type*} [Finite ι] {T₁ : ℝ} (hT₁ : 0 < T₁) (c₀ : ι → ℝ)
    (v : C(Icc 0 T₁, ι → ℝ)) (i : ι) :
    MemLp (deriv (fun r ↦ c₀ i + ∫ s in (0 : ℝ)..r, v (projIcc 0 T₁ hT₁.le s) i)) 2
      (volume.restrict (Ioo 0 T₁)) := by
  cases nonempty_fintype ι
  have hder_eq : deriv (fun r ↦ c₀ i + ∫ s in (0 : ℝ)..r, v (projIcc 0 T₁ hT₁.le s) i) =
      fun r ↦ v (projIcc 0 T₁ hT₁.le r) i :=
    funext fun r ↦ (rightIntegralFun_hasDerivAt hT₁ c₀ v i r).deriv
  rw [hder_eq]
  have hv_cont : Continuous (fun r ↦ v (projIcc 0 T₁ hT₁.le r) i) :=
    ((continuous_apply i).comp v.continuous).comp continuous_projIcc
  refine MemLp.of_bound hv_cont.aestronglyMeasurable ‖v‖ (Eventually.of_forall fun r ↦ ?_)
  have hpi : |v (projIcc 0 T₁ hT₁.le r) i| ≤ ‖v (projIcc 0 T₁ hT₁.le r)‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v (projIcc 0 T₁ hT₁.le r)) i
  simpa only [Real.norm_eq_abs] using hpi.trans (v.norm_coe_le_norm _)

end PicardContractionHelpers

section PicardContraction

variable {ι : Type*} [Fintype ι] {h T T₁ : ℝ}

private def rightIntegralH1Vec (hT₁ : 0 < T₁) (c₀ : ι → ℝ) (v : C(Icc 0 T₁, ι → ℝ)) :
    IntervalH1Vec ι 0 T₁ :=
  (existsUnique_intervalH1VecRepL_eq hT₁ (rightIntegralFun_ac hT₁ c₀ v)
    (rightIntegralFun_memLp hT₁ c₀ v)).choose

private lemma rep_rightIntegralH1Vec (hT₁ : 0 < T₁) (c₀ : ι → ℝ) (v : C(Icc 0 T₁, ι → ℝ))
    (t : Icc 0 T₁) :
    intervalH1VecRepL hT₁ (rightIntegralH1Vec hT₁ c₀ v) t =
      fun i ↦ c₀ i + ∫ s in (0 : ℝ)..t.val, v (projIcc 0 T₁ hT₁.le s) i :=
  (existsUnique_intervalH1VecRepL_eq hT₁ (rightIntegralFun_ac hT₁ c₀ v)
    (rightIntegralFun_memLp hT₁ c₀ v)).choose_spec.1 t

private lemma gradient_rightIntegralH1Vec_ae (hT₁ : 0 < T₁) (c₀ : ι → ℝ)
    (v : C(Icc 0 T₁, ι → ℝ)) (i : ι) :
    TauCeti.W1p.gradient (rightIntegralH1Vec hT₁ c₀ v i) =ᵐ[volume.restrict (Ioo 0 T₁)]
      fun t ↦ v (projIcc 0 T₁ hT₁.le t) i := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hT₁
    (rightIntegralH1Vec hT₁ c₀ v i)] with t ht_ae ht_oo
  have ht_ioc : t ∈ uIoc 0 T₁ := uIoc_of_le hT₁.le ▸ Ioo_subset_Ioc_self ht_oo
  have hd1 : HasDerivAt
      (fun r ↦ intervalH1VecRepL hT₁ (rightIntegralH1Vec hT₁ c₀ v) (projIcc 0 T₁ hT₁.le r) i)
      (TauCeti.W1p.gradient (rightIntegralH1Vec hT₁ c₀ v i) t) t := by
    simpa only [intervalH1VecRepL_apply] using ht_ae ht_ioc
  have hev : (fun r ↦ intervalH1VecRepL hT₁ (rightIntegralH1Vec hT₁ c₀ v)
        (projIcc 0 T₁ hT₁.le r) i) =ᶠ[𝓝 t]
      fun r ↦ c₀ i + ∫ s in (0 : ℝ)..r, v (projIcc 0 T₁ hT₁.le s) i := by
    filter_upwards [Ioo_mem_nhds (mem_Ioo.mp ht_oo).1 (mem_Ioo.mp ht_oo).2] with r hr
    have hr_cc : r ∈ Icc 0 T₁ := Ioo_subset_Icc_self hr
    simpa only [projIcc_of_mem hT₁.le hr_cc] using
      congrFun (rep_rightIntegralH1Vec hT₁ c₀ v ⟨r, hr_cc⟩) i
  exact (hd1.congr_of_eventuallyEq hev.symm).unique (rightIntegralFun_hasDerivAt hT₁ c₀ v i t)

private lemma hasBoundedWeakDerivVec_rightIntegralH1Vec {α : ℝ} (hT₁ : 0 < T₁) (c₀ : ι → ℝ)
    {v : C(Icc 0 T₁, ι → ℝ)} (hv : ‖v‖ ≤ α) :
    HasBoundedWeakDerivVec α (rightIntegralH1Vec hT₁ c₀ v) := fun i ↦ by
  rw [hasBoundedWeakDeriv_iff]
  filter_upwards [gradient_rightIntegralH1Vec_ae hT₁ c₀ v i] with t hgt
  rw [hgt]
  have hpi : |v (projIcc 0 T₁ hT₁.le t) i| ≤ ‖v (projIcc 0 T₁ hT₁.le t)‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v (projIcc 0 T₁ hT₁.le t)) i
  exact (hpi.trans (v.norm_coe_le_norm _)).trans hv

private lemma norm_rightIntegralH1Vec_sub_le (hT₁ : 0 < T₁) (c₀ : ι → ℝ)
    (v w : C(Icc 0 T₁, ι → ℝ)) :
    ‖rightIntegralH1Vec hT₁ c₀ v - rightIntegralH1Vec hT₁ c₀ w‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * T₁ * (1 + T₁ ^ 2)) * ‖v - w‖ := by
  set d := rightIntegralH1Vec hT₁ c₀ v - rightIntegralH1Vec hT₁ c₀ w
  have hcoord : ∀ i : ι, ‖d i‖ ^ 2 ≤ T₁ * (1 + T₁ ^ 2) * ‖v - w‖ ^ 2 := fun i ↦ by
    obtain ⟨hv_int, hg_int⟩ := integrable_value_gradient_sq (d i)
    have hfin : volume (Ioo 0 T₁) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hv_bd : ∀ᵐ s ∂(volume.restrict (Ioo 0 T₁)),
        TauCeti.W1p.value (d i) s ^ 2 ≤ (T₁ * ‖v - w‖) ^ 2 := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT₁ (d i),
        ae_restrict_mem measurableSet_Ioo] with s hvs hs_oo
      have hs_cc : s ∈ Icc 0 T₁ := Ioo_subset_Icc_self hs_oo
      rw [hvs, projIcc_of_mem hT₁.le hs_cc, ← intervalH1VecRepL_apply]
      have hrep_d : intervalH1VecRepL hT₁ d ⟨s, hs_cc⟩ i =
          ∫ r in (0 : ℝ)..s, (v - w) (projIcc 0 T₁ hT₁.le r) i := by
        have h1 := congrFun (rep_rightIntegralH1Vec hT₁ c₀ v ⟨s, hs_cc⟩) i
        have h2 := congrFun (rep_rightIntegralH1Vec hT₁ c₀ w ⟨s, hs_cc⟩) i
        have hvi : Continuous (fun r ↦ v (projIcc 0 T₁ hT₁.le r) i) :=
          ((continuous_apply i).comp v.continuous).comp continuous_projIcc
        have hwi : Continuous (fun r ↦ w (projIcc 0 T₁ hT₁.le r) i) :=
          ((continuous_apply i).comp w.continuous).comp continuous_projIcc
        have hsub_i := intervalIntegral.integral_sub (hvi.intervalIntegrable (μ := volume) 0 s)
          (hwi.intervalIntegrable (μ := volume) 0 s)
        simp only [d, map_sub, sub_apply, Pi.sub_apply]
        linarith [h1, h2, hsub_i]
      rw [hrep_d]
      have habs : |∫ r in (0 : ℝ)..s, (v - w) (projIcc 0 T₁ hT₁.le r) i| ≤ T₁ * ‖v - w‖ := by
        have hdiff_cont : Continuous (fun r ↦ |(v - w) (projIcc 0 T₁ hT₁.le r) i|) :=
          (((continuous_apply i).comp (v - w).continuous).comp continuous_projIcc).abs
        calc |∫ r in (0 : ℝ)..s, (v - w) (projIcc 0 T₁ hT₁.le r) i|
            ≤ ∫ r in (0 : ℝ)..s, |(v - w) (projIcc 0 T₁ hT₁.le r) i| :=
              intervalIntegral.abs_integral_le_integral_abs (mem_Ioo.mp hs_oo).1.le
          _ ≤ ∫ _ in (0 : ℝ)..s, ‖v - w‖ :=
              intervalIntegral.integral_mono_on (mem_Ioo.mp hs_oo).1.le
                (hdiff_cont.intervalIntegrable (μ := volume) 0 s)
                (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ ‖v - w‖) volume 0 s)
                fun r _ ↦ by
                  have hpi : |(v - w) (projIcc 0 T₁ hT₁.le r) i| ≤
                      ‖(v - w) (projIcc 0 T₁ hT₁.le r)‖ := by
                    simpa only [Real.norm_eq_abs] using
                      norm_le_pi_norm ((v - w) (projIcc 0 T₁ hT₁.le r)) i
                  exact hpi.trans ((v - w).norm_coe_le_norm _)
          _ = s * ‖v - w‖ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          _ ≤ T₁ * ‖v - w‖ := mul_le_mul_of_nonneg_right (mem_Ioo.mp hs_oo).2.le (norm_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hg_bd : ∀ᵐ s ∂(volume.restrict (Ioo 0 T₁)),
        TauCeti.W1p.gradient (d i) s ^ 2 ≤ ‖v - w‖ ^ 2 := by
      have hgsub : TauCeti.W1p.gradient (d i) =
          TauCeti.W1p.gradient (rightIntegralH1Vec hT₁ c₀ v i) -
            TauCeti.W1p.gradient (rightIntegralH1Vec hT₁ c₀ w i) := by
        simp only [d, PiLp.sub_apply, map_sub]
      have hcoe := Lp.coeFn_sub (TauCeti.W1p.gradient (rightIntegralH1Vec hT₁ c₀ v i))
        (TauCeti.W1p.gradient (rightIntegralH1Vec hT₁ c₀ w i))
      simp only [Opens.coe_mk] at hcoe
      filter_upwards [hcoe, gradient_rightIntegralH1Vec_ae hT₁ c₀ v i,
        gradient_rightIntegralH1Vec_ae hT₁ c₀ w i] with s hs hgv hgw
      rw [hgsub, hs, Pi.sub_apply, hgv, hgw]
      have hpi : |(v - w) (projIcc 0 T₁ hT₁.le s) i| ≤ ‖(v - w) (projIcc 0 T₁ hT₁.le s)‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm ((v - w) (projIcc 0 T₁ hT₁.le s)) i
      simpa only [sub_apply, Pi.sub_apply, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (hpi.trans ((v - w).norm_coe_le_norm _)) 2
    have hv_le :=
      (setIntegral_mono_ae_restrict hv_int (integrableOn_const hfin) hv_bd).trans_eq <| by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hT₁.le]
    have hg_le :=
      (setIntegral_mono_ae_restrict hg_int (integrableOn_const hfin) hg_bd).trans_eq <| by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hT₁.le]
    rw [TauCeti.W1p.norm_sq_eq_setIntegral_Ioo (d i), integral_add hv_int hg_int]
    calc (∫ s in Ioo 0 T₁, TauCeti.W1p.value (d i) s ^ 2) +
          ∫ s in Ioo 0 T₁, TauCeti.W1p.gradient (d i) s ^ 2
        ≤ T₁ * (T₁ * ‖v - w‖) ^ 2 + T₁ * ‖v - w‖ ^ 2 := add_le_add hv_le hg_le
      _ = T₁ * (1 + T₁ ^ 2) * ‖v - w‖ ^ 2 := by ring
  have hsq : ‖d‖ ^ 2 ≤ (Real.sqrt ((Fintype.card ι : ℝ) * T₁ * (1 + T₁ ^ 2)) * ‖v - w‖) ^ 2 := by
    rw [norm_sq_intervalH1Vec, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i : ι, ‖d i‖ ^ 2
        ≤ ∑ _i : ι, (T₁ * (1 + T₁ ^ 2) * ‖v - w‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (Fintype.card ι : ℝ) * T₁ * (1 + T₁ ^ 2) * ‖v - w‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma match_rightIntegralH1Vec (hneg : -h < 0) (hT₁ : 0 < T₁)
    (Φ : IntervalH1Vec ι (-h) 0) (v : C(Icc 0 T₁, ι → ℝ)) :
    intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.2 hneg.le⟩ =
      intervalH1VecRepL hT₁
        (rightIntegralH1Vec hT₁ (intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.2 hneg.le⟩) v)
        ⟨0, left_mem_Icc.2 hT₁.le⟩ := by
  rw [rep_rightIntegralH1Vec]; ext i; simp

private def picardCurve (hneg : -h < 0) (hT₁ : 0 < T₁) (Φ : IntervalH1Vec ι (-h) 0)
    (v : C(Icc 0 T₁, ι → ℝ)) : IntervalH1Vec ι (-h) T₁ :=
  glueIntervalH1Vec hneg hT₁ Φ
    (rightIntegralH1Vec hT₁ (intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.2 hneg.le⟩) v)
    (match_rightIntegralH1Vec hneg hT₁ Φ v)

private lemma norm_picardCurve_sub_le (hneg : -h < 0) (hT₁ : 0 < T₁)
    (Φ : IntervalH1Vec ι (-h) 0) (v w : C(Icc 0 T₁, ι → ℝ)) :
    ‖picardCurve hneg hT₁ Φ v - picardCurve hneg hT₁ Φ w‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * T₁ * (1 + T₁ ^ 2)) * ‖v - w‖ := by
  let c₀ := intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.2 hneg.le⟩
  let u_v := rightIntegralH1Vec hT₁ c₀ v
  let u_w := rightIntegralH1Vec hT₁ c₀ w
  have hmatch0 : intervalH1VecRepL hneg (0 : IntervalH1Vec ι (-h) 0) ⟨0, right_mem_Icc.2 hneg.le⟩ =
      intervalH1VecRepL hT₁ (u_v - u_w) ⟨0, left_mem_Icc.2 hT₁.le⟩ := by
    rw [map_zero, zero_apply, map_sub, sub_apply,
      ← match_rightIntegralH1Vec hneg hT₁ Φ v, ← match_rightIntegralH1Vec hneg hT₁ Φ w, sub_self]
  have hdiff_eq : picardCurve hneg hT₁ Φ v - picardCurve hneg hT₁ Φ w =
      glueIntervalH1Vec hneg hT₁ 0 (u_v - u_w) hmatch0 := by
    refine intervalH1VecRepL_injective (hneg.trans hT₁) ?_
    ext s i; rw [map_sub, sub_apply, Pi.sub_apply]
    rcases le_or_gt s.val 0 with hs0 | hs_pos
    · rw [picardCurve, picardCurve,
        intervalH1VecRepL_glueIntervalH1Vec_of_le hneg hT₁ _ _ _ _ hs0,
        intervalH1VecRepL_glueIntervalH1Vec_of_le hneg hT₁ _ _ _ _ hs0,
        intervalH1VecRepL_glueIntervalH1Vec_of_le hneg hT₁ _ _ _ _ hs0,
        sub_self, map_zero, zero_apply, Pi.zero_apply]
    · rw [picardCurve, picardCurve,
        intervalH1VecRepL_glueIntervalH1Vec_of_ge hneg hT₁ _ _ _ _ hs_pos.le,
        intervalH1VecRepL_glueIntervalH1Vec_of_ge hneg hT₁ _ _ _ _ hs_pos.le,
        intervalH1VecRepL_glueIntervalH1Vec_of_ge hneg hT₁ _ _ _ _ hs_pos.le,
        map_sub, sub_apply, Pi.sub_apply]
  have hnorm_eq : ‖picardCurve hneg hT₁ Φ v - picardCurve hneg hT₁ Φ w‖ = ‖u_v - u_w‖ := by
    have hsq : ‖picardCurve hneg hT₁ Φ v - picardCurve hneg hT₁ Φ w‖ ^ 2 = ‖u_v - u_w‖ ^ 2 := by
      rw [hdiff_eq, norm_sq_glueIntervalH1Vec, norm_zero, zero_pow two_ne_zero, zero_add]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm_eq]; exact norm_rightIntegralH1Vec_sub_le hT₁ c₀ v w

/-- **Local existence of weak $H^1$-solutions on bounded-derivative slices**: if `-h < 0 < T`,
`G` satisfies `ODE.IsAlmostUniformlyLipschitz h T G`, and `Φ ∈ V_{α₀}`, then there exist
`T₁ ∈ (0, T]`, `α > 0`, and `x ∈ V_α(-h, T₁)` solving `IsH1FDESolutionOn hT₁.le G Φ x`. -/
theorem exists_isH1FDESolutionOn (hneg : -h < 0) (hT : 0 < T) {α₀ : ℝ}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} (hG : IsAlmostUniformlyLipschitz h T G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) :
    ∃ (T₁ : ℝ) (hT₁ : 0 < T₁), T₁ ≤ T ∧
      ∃ (α : ℝ) (x : IntervalH1Vec ι (-h) T₁),
        0 < α ∧ HasBoundedWeakDerivVec α x ∧ IsH1FDESolutionOn hT₁.le G Φ x := by
  let g₀ : C(Icc 0 T, ι → ℝ) :=
    ⟨fun t ↦ G t.val Φ,
      hG.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        fun t ↦ mk_mem_prod t.property (mem_univ Φ)⟩
  let M : ℝ := ‖g₀‖
  have hM_nn : 0 ≤ M := norm_nonneg g₀
  let α : ℝ := max (max α₀ 0) (M + 1)
  have hα_pos : 0 < α := by dsimp only [α]; linarith [le_max_right (max α₀ 0) (M + 1)]
  have hΦ_α : HasBoundedWeakDerivVec α Φ :=
    hasBoundedWeakDerivVec_mono ((le_max_left α₀ 0).trans (le_max_left _ _)) hΦ
  obtain ⟨L, hL⟩ := hG.2 α hα_pos
  let c₀ : ι → ℝ := intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.2 hneg.le⟩
  have hmatch_const : intervalH1VecRepL hneg Φ ⟨0, right_mem_Icc.2 hneg.le⟩ =
      intervalH1VecRepL hT (intervalH1VecConst c₀) ⟨0, left_mem_Icc.2 hT.le⟩ := by
    rw [intervalH1VecRepL_const]; rfl
  let Φhat : IntervalH1Vec ι (-h) T :=
    glueIntervalH1Vec hneg hT Φ (intervalH1VecConst c₀) hmatch_const
  have hΦhat0 : historyH1VecSegment Φhat (left_mem_Icc.mpr hT.le) = Φ :=
    historyH1VecSegment_glue_zero hneg hT Φ (intervalH1VecConst c₀) hmatch_const
      (left_mem_Icc.mpr hT.le)
  have hshift_cont : ContinuousAt (fun t : Icc 0 T ↦ historyH1VecSegment Φhat t.property)
      ⟨0, left_mem_Icc.mpr hT.le⟩ := (continuous_historyH1VecSegment Φhat).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hshift_cont _ (by positivity : 0 < (2 * ((L : ℝ) + 1))⁻¹)
  let C_card : ℝ := Fintype.card ι
  let denom : ℝ := (2 * ((L : ℝ) + 1) * α) ^ 2 * (2 * C_card + 1)
  have hdenom_pos : 0 < denom := by dsimp only [denom, C_card]; positivity
  let T₁ : ℝ := min T (min 1 (min (δ₀ / 2) denom⁻¹))
  have hT₁_pos : 0 < T₁ :=
    lt_min hT (lt_min zero_lt_one (lt_min (half_pos hδ₀_pos) (inv_pos.mpr hdenom_pos)))
  have hT₁_le_T : T₁ ≤ T := min_le_left _ _
  have hT₁_le_one : T₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hT₁_lt_δ₀ : T₁ < δ₀ := by
    have hle : T₁ ≤ δ₀ / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hT₁_le_inv : T₁ ≤ denom⁻¹ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsqrt_bound : (L : ℝ) * Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * α ≤ 1 / 2 := by
    have h1 : C_card * T₁ * (1 + T₁ ^ 2) ≤ (2 * C_card + 1) * T₁ := by
      have hsq1 : 1 + T₁ ^ 2 ≤ 2 := by nlinarith
      calc C_card * T₁ * (1 + T₁ ^ 2)
          ≤ C_card * T₁ * 2 :=
            mul_le_mul_of_nonneg_left hsq1 (mul_nonneg (Nat.cast_nonneg _) hT₁_pos.le)
        _ ≤ (2 * C_card + 1) * T₁ := by linarith
    have h2 : (2 * C_card + 1) * T₁ ≤ ((2 * ((L : ℝ) + 1) * α) ^ 2)⁻¹ := by
      calc (2 * C_card + 1) * T₁ ≤ (2 * C_card + 1) * denom⁻¹ :=
            mul_le_mul_of_nonneg_left hT₁_le_inv (by dsimp only [C_card]; positivity)
        _ = ((2 * ((L : ℝ) + 1) * α) ^ 2)⁻¹ := by
            dsimp only [denom]
            have hne : 2 * C_card + 1 ≠ 0 := by dsimp only [C_card]; positivity
            field_simp
    have hsq_rt : Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) ≤ (2 * ((L : ℝ) + 1) * α)⁻¹ :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by rw [inv_pow]; exact h1.trans h2⟩
    calc (L : ℝ) * Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * α
        ≤ (L : ℝ) * (2 * ((L : ℝ) + 1) * α)⁻¹ * α := by gcongr
      _ ≤ ((L : ℝ) + 1) * α * (2 * ((L : ℝ) + 1) * α)⁻¹ := by
          have hinv_nn : 0 ≤ (2 * ((L : ℝ) + 1) * α)⁻¹ := by positivity
          nlinarith
      _ = 1 / 2 := by
          have hne : ((L : ℝ) + 1) * α ≠ 0 := by positivity
          rw [show 2 * ((L : ℝ) + 1) * α = 2 * (((L : ℝ) + 1) * α) by ring,
            mul_inv, mul_left_comm, mul_inv_cancel₀ hne, mul_one, one_div]
  have hcontr_bound : (L : ℝ) * Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) ≤ 1 / 2 := by
    have h1_le_α : 1 ≤ α := by dsimp only [α]; linarith [le_max_right (max α₀ 0) (M + 1)]
    have hprod_nn : 0 ≤ (L : ℝ) * Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) := by positivity
    nlinarith
  have hpicard0_eq : picardCurve hneg hT₁_pos Φ 0 = restrictIntervalH1Vec hT₁_le_T Φhat := by
    refine intervalH1VecRepL_injective (hneg.trans hT₁_pos) ?_
    ext s i
    rw [intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hT₁_pos) hT₁_le_T Φhat s]
    rcases le_or_gt s.val 0 with hs0 | hs_pos
    · rw [picardCurve, intervalH1VecRepL_glueIntervalH1Vec_of_le hneg hT₁_pos _ _ _ _ hs0,
        intervalH1VecRepL_glueIntervalH1Vec_of_le hneg hT _ _ _ _ hs0]
    · rw [picardCurve, intervalH1VecRepL_glueIntervalH1Vec_of_ge hneg hT₁_pos _ _ _ _ hs_pos.le,
        intervalH1VecRepL_glueIntervalH1Vec_of_ge hneg hT _ _ _ _ hs_pos.le,
        rep_rightIntegralH1Vec, intervalH1VecRepL_const]
      simp [c₀]
  let P : C(Icc 0 T₁, ι → ℝ) → C(Icc 0 T₁, ι → ℝ) := fun v ↦
    ⟨fun t ↦ G t.val (historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property),
      hG.continuousOn.comp_continuous
        (continuous_subtypeVal.prodMk
          (continuous_historyH1VecSegment (picardCurve hneg hT₁_pos Φ v)))
        fun t ↦ mk_mem_prod (Icc_subset_Icc_right hT₁_le_T t.property) (mem_univ _)⟩
  let B : Set C(Icc 0 T₁, ι → ℝ) := Metric.closedBall 0 α
  have hB_complete : IsComplete B := Metric.isClosed_closedBall.isComplete
  have h0_mem : (0 : C(Icc 0 T₁, ι → ℝ)) ∈ B := Metric.mem_closedBall_self hα_pos.le
  have hcurve_bd : ∀ {v : C(Icc 0 T₁, ι → ℝ)}, v ∈ B →
      HasBoundedWeakDerivVec α (picardCurve hneg hT₁_pos Φ v) := fun {v} hv ↦ by
    have hv_norm : ‖v‖ ≤ α := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hv
    exact (hasBoundedWeakDerivVec_glueIntervalH1Vec_iff hneg hT₁_pos Φ _ _).mpr
      ⟨hΦ_α, hasBoundedWeakDerivVec_rightIntegralH1Vec hT₁_pos c₀ hv_norm⟩
  have hmaps : MapsTo P B B := fun v hv ↦ by
    have hv_norm : ‖v‖ ≤ α := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hv
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (ContinuousMap.norm_le _ hα_pos.le).mpr fun t ↦ ?_
    have ht_T : t.val ∈ Icc 0 T := Icc_subset_Icc_right hT₁_le_T t.property
    have hseg_v_bd : HasBoundedWeakDerivVec α
        (historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property) :=
      hasBoundedWeakDerivVec_historyH1VecSegment (hcurve_bd hv) t.property
    have hG_lip_t := (hL t.val ht_T).norm_sub_le hseg_v_bd hΦ_α
    have hG_Phi : ‖G t.val Φ‖ ≤ M := g₀.norm_coe_le_norm ⟨t.val, ht_T⟩
    have hseg0_eq : historyH1VecSegment (picardCurve hneg hT₁_pos Φ 0) t.property =
        historyH1VecSegment Φhat ht_T := by
      rw [hpicard0_eq, historyH1VecSegment_restrictIntervalH1Vec]
    have hdist_0 : ‖historyH1VecSegment Φhat ht_T - Φ‖ < (2 * ((L : ℝ) + 1))⁻¹ := by
      have hdt : dist (⟨t.val, ht_T⟩ : Icc 0 T) ⟨0, left_mem_Icc.mpr hT.le⟩ < δ₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (mem_Icc.mp t.property).1]
        exact (mem_Icc.mp t.property).2.trans_lt hT₁_lt_δ₀
      have hd := hδ₀ hdt
      rwa [hΦhat0, dist_eq_norm] at hd
    have hL_shift : (L : ℝ) * ‖historyH1VecSegment Φhat ht_T - Φ‖ ≤ 1 / 2 := by
      calc (L : ℝ) * ‖historyH1VecSegment Φhat ht_T - Φ‖
          ≤ ((L : ℝ) + 1) * (2 * ((L : ℝ) + 1))⁻¹ :=
            mul_le_mul (by linarith) hdist_0.le (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by
            have hne : (L : ℝ) + 1 ≠ 0 := by positivity
            rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hne, mul_one, one_div]
    have hseg_diff : ‖historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property - Φ‖ ≤
        Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * α +
          ‖historyH1VecSegment Φhat ht_T - Φ‖ := by
      calc ‖historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property - Φ‖
          ≤ ‖historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property -
              historyH1VecSegment (picardCurve hneg hT₁_pos Φ 0) t.property‖ +
            ‖historyH1VecSegment (picardCurve hneg hT₁_pos Φ 0) t.property - Φ‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖picardCurve hneg hT₁_pos Φ v - picardCurve hneg hT₁_pos Φ 0‖ +
            ‖historyH1VecSegment Φhat ht_T - Φ‖ := by
            rw [← historyH1VecSegment_sub, hseg0_eq]
            exact add_le_add (norm_historyH1VecSegment_le _ t.property) le_rfl
        _ ≤ Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * ‖v - 0‖ +
            ‖historyH1VecSegment Φhat ht_T - Φ‖ :=
            add_le_add (norm_picardCurve_sub_le hneg hT₁_pos Φ v 0) le_rfl
        _ ≤ Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * α +
            ‖historyH1VecSegment Φhat ht_T - Φ‖ := by
            rw [sub_zero]
            exact add_le_add (mul_le_mul_of_nonneg_left hv_norm (Real.sqrt_nonneg _)) le_rfl
    have hL_tot : (L : ℝ) *
        ‖historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property - Φ‖ ≤ 1 := by
      calc (L : ℝ) * ‖historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property - Φ‖
          ≤ (L : ℝ) * (Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * α +
              ‖historyH1VecSegment Φhat ht_T - Φ‖) :=
            mul_le_mul_of_nonneg_left hseg_diff (NNReal.coe_nonneg L)
        _ = (L : ℝ) * Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * α +
              (L : ℝ) * ‖historyH1VecSegment Φhat ht_T - Φ‖ := by ring
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hsqrt_bound hL_shift
        _ = 1 := by norm_num
    have htri : ‖G t.val (historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property)‖ ≤
        ‖G t.val Φ‖ + ‖G t.val
          (historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property) - G t.val Φ‖ := by
      simpa only [add_sub_cancel] using norm_add_le (G t.val Φ)
        (G t.val (historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property) - G t.val Φ)
    have hM1_le_α : M + 1 ≤ α := le_max_right _ _
    change ‖G t.val (historyH1VecSegment (picardCurve hneg hT₁_pos Φ v) t.property)‖ ≤ α
    linarith [htri, hG_Phi, hG_lip_t, hL_tot]
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict P B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    push_cast
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have ht_T : t.val ∈ Icc 0 T := Icc_subset_Icc_right hT₁_le_T t.property
    have hlip_t := (hL t.val ht_T).norm_sub_le
      (hasBoundedWeakDerivVec_historyH1VecSegment (hcurve_bd v.property) t.property)
      (hasBoundedWeakDerivVec_historyH1VecSegment (hcurve_bd w.property) t.property)
    rw [← historyH1VecSegment_sub] at hlip_t
    calc ‖(P v.val - P w.val) t‖
        ≤ (L : ℝ) * ‖historyH1VecSegment
            (picardCurve hneg hT₁_pos Φ v.val - picardCurve hneg hT₁_pos Φ w.val)
            t.property‖ := hlip_t
      _ ≤ (L : ℝ) * ‖picardCurve hneg hT₁_pos Φ v.val - picardCurve hneg hT₁_pos Φ w.val‖ :=
          mul_le_mul_of_nonneg_left (norm_historyH1VecSegment_le _ t.property) (NNReal.coe_nonneg L)
      _ ≤ (L : ℝ) * (Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2)) * ‖v.val - w.val‖) :=
          mul_le_mul_of_nonneg_left (norm_picardCurve_sub_le hneg hT₁_pos Φ v.val w.val)
            (NNReal.coe_nonneg L)
      _ = ((L : ℝ) * Real.sqrt (C_card * T₁ * (1 + T₁ ^ 2))) * ‖v.val - w.val‖ := by ring
      _ ≤ (1 / 2) * ‖v.val - w.val‖ := mul_le_mul_of_nonneg_right hcontr_bound (norm_nonneg _)
  obtain ⟨v_star, hv_mem, hv_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' hB_complete hmaps h0_mem (edist_ne_top _ _)
  let x := picardCurve hneg hT₁_pos Φ v_star
  refine ⟨T₁, hT₁_pos, hT₁_le_T, α, x, hα_pos, hcurve_bd hv_mem, ?_, fun i ↦ ?_⟩
  · exact historyH1VecSegment_glue_zero hneg hT₁_pos Φ _ _ (left_mem_Icc.mpr hT₁_pos.le)
  · have hgr_r := gradient_glueIntervalH1_ae_right hneg hT₁_pos (Φ i)
      (rightIntegralH1Vec hT₁_pos c₀ v_star i)
      (by simpa only [intervalH1VecRepL_apply] using
        congrFun (match_rightIntegralH1Vec hneg hT₁_pos Φ v_star) i)
    filter_upwards [hgr_r, gradient_rightIntegralH1Vec_ae hT₁_pos c₀ v_star i,
      ae_restrict_mem measurableSet_Ioo] with t hgt1 hgt2 ht_oo
    intro ht_cc
    have hv_eq : v_star ⟨t, ht_cc⟩ = P v_star ⟨t, ht_cc⟩ :=
      congrArg (fun f : C(Icc 0 T₁, ι → ℝ) ↦ f ⟨t, ht_cc⟩) hv_fix.symm
    have hxi : x i = glueIntervalH1 hneg hT₁_pos (Φ i)
        (rightIntegralH1Vec hT₁_pos c₀ v_star i)
        (by simpa only [intervalH1VecRepL_apply] using
          congrFun (match_rightIntegralH1Vec hneg hT₁_pos Φ v_star) i) := by
      simp only [x, picardCurve, glueIntervalH1Vec_apply, c₀]
    rw [hxi, hgt1, hgt2, projIcc_of_mem hT₁_pos.le ht_cc, congrFun hv_eq i]
    rfl

/-- **Local $H^1$ well-posedness for almost uniformly Lipschitz delay differential equations**:
if `-h < 0 < T`, `G` satisfies `ODE.IsAlmostUniformlyLipschitz h T G`, and `Φ ∈ V_{α₀}`, then
there exists `T₁ ∈ (0, T]` admitting a unique weak $H^1$-solution `x : IntervalH1Vec ι (-h) T₁`
of `x'(t) = G(t, x_t)` with `x_0 = Φ`. -/
theorem existsUnique_isH1FDESolutionOn (hneg : -h < 0) (hT : 0 < T) {α₀ : ℝ}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} (hG : IsAlmostUniformlyLipschitz h T G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) :
    ∃ (T₁ : ℝ) (hT₁ : 0 < T₁), T₁ ≤ T ∧
      ∃! x : IntervalH1Vec ι (-h) T₁, IsH1FDESolutionOn hT₁.le G Φ x := by
  obtain ⟨T₁, hT₁, hT₁T, _, x, _, _, hx⟩ := exists_isH1FDESolutionOn hneg hT hG hΦ
  exact ⟨T₁, hT₁, hT₁T, x, hx, fun y hy ↦ eq_of_isH1FDESolutionOn hneg hT₁.le hT₁T hG hΦ hy hx⟩

end PicardContraction

/-! ### 3. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Negative non-tautology witness for `ODE.IsH1FDESolutionOn`**: when `-h < 0 ≤ T₁`, a constant
curve `intervalH1VecConst c₂` cannot solve `IsH1FDESolutionOn` with initial history
`intervalH1VecConst c₁` whenever `c₁ ≠ c₂`, whereas `intervalH1VecConst c₁` solves `x' = 0`. -/
theorem not_isH1FDESolutionOn_const_of_ne {ι : Type*} [Finite ι] {h T₁ : ℝ} {c₁ c₂ : ι → ℝ}
    (hneg : -h < 0) (hT₁ : 0 ≤ T₁) (hne : c₁ ≠ c₂)
    (G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ) :
    IsH1FDESolutionOn (h := h) hT₁ 0 (intervalH1VecConst c₁) (intervalH1VecConst c₁) ∧
      ¬ IsH1FDESolutionOn hT₁ G (intervalH1VecConst c₁) (intervalH1VecConst c₂) := by
  cases nonempty_fintype ι
  refine ⟨⟨historyH1VecSegment_const c₁ (left_mem_Icc.mpr hT₁), fun i ↦ ?_⟩, fun hsol ↦ hne ?_⟩
  · rw [intervalH1VecConst_apply, TauCeti.W1p.gradient_const]
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict ((⟨Ioo (-h) T₁, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
      |>.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_left hneg.le)))]
      with t ht _
    simpa only [Opens.coe_mk, Pi.zero_apply] using ht
  · have hinit := hsol.1
    rw [historyH1VecSegment_const] at hinit
    have hrep := congrArg (fun u ↦ intervalH1VecRepL hneg u ⟨0, right_mem_Icc.2 hneg.le⟩) hinit
    simpa only [intervalH1VecRepL_const, ContinuousMap.const_apply] using hrep.symm

/-- **Positive and hypothesis-sharpness witness (`x' = 2 √|x|`, `x_0 = 0`)**: dropping
`ODE.IsAlmostUniformlyLipschitz` while retaining continuity of `G` and `Φ ∈ V_0` destroys
uniqueness — both `0` and the quadratic continuation `t ↦ (max 0 t) ^ 2` belong to `V_2(-1, 1)`
and satisfy `ODE.IsH1FDESolutionOn` on `[-1, 1]` with `x_0 = 0`, yet are distinct. -/
theorem exists_ne_isH1FDESolutionOn_two_smul_sqrtEvalVec {ι : Type*} [Finite ι] (i₀ : ι) :
    ∃ x₁ x₂ : IntervalH1Vec ι (-1) 1,
      x₁ ≠ x₂ ∧ HasBoundedWeakDerivVec 2 x₁ ∧ HasBoundedWeakDerivVec 2 x₂ ∧
      IsH1FDESolutionOn zero_le_one (fun _ ↦ (2 : ℝ) • sqrtEvalVec (κ := ι) i₀) 0 x₁ ∧
      IsH1FDESolutionOn zero_le_one (fun _ ↦ (2 : ℝ) • sqrtEvalVec (κ := ι) i₀) 0 x₂ := by
  cases nonempty_fintype ι
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let v₂ : C(Icc (0 : ℝ) 1, ι → ℝ) :=
    ⟨fun t _ ↦ 2 * t.val, continuous_pi fun _ ↦ continuous_const.mul continuous_subtypeVal⟩
  let x₂ : IntervalH1Vec ι (-1) 1 := picardCurve hneg zero_lt_one 0 v₂
  have hv₂_norm : ‖v₂‖ ≤ 2 := (ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by
      dsimp only [v₂, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(mem_Icc.mp t.property).1])]
      linarith [(mem_Icc.mp t.property).2]
  have hx₂_bd : HasBoundedWeakDerivVec 2 x₂ :=
    (hasBoundedWeakDerivVec_glueIntervalH1Vec_iff hneg zero_lt_one 0 _ _).mpr
      ⟨hasBoundedWeakDerivVec_zero (by norm_num),
        hasBoundedWeakDerivVec_rightIntegralH1Vec zero_lt_one _ hv₂_norm⟩
  have hx₂_rep_pos : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : ι),
      intervalH1VecRepL (by norm_num : (-1 : ℝ) < 1) x₂
        ⟨t, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp ht).1], (mem_Icc.mp ht).2⟩⟩ i = t ^ 2 := by
    intro t ht i
    rw [show x₂ = picardCurve hneg zero_lt_one 0 v₂ from rfl, picardCurve,
      intervalH1VecRepL_glueIntervalH1Vec_of_ge hneg zero_lt_one _ _ _ _ (mem_Icc.mp ht).1,
      rep_rightIntegralH1Vec, map_zero, zero_apply]
    dsimp only
    rw [Pi.zero_apply, zero_add]
    have hcongr : ∫ s in (0 : ℝ)..t, v₂ (projIcc 0 1 zero_le_one s) i =
        ∫ s in (0 : ℝ)..t, 2 * s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.mp ht).1] at hs
      have hs_cc : s ∈ Icc (0 : ℝ) 1 :=
        mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (mem_Icc.mp ht).2⟩
      simp only [v₂, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one hs_cc]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
      (fun s _ ↦ by convert hasDerivAt_pow 2 s using 1; ring)
      (((continuous_const.mul continuous_id) : Continuous fun s : ℝ ↦ 2 * s).intervalIntegrable
        (μ := volume) 0 t)
    rw [hftc]; ring
  refine ⟨0, x₂, ?_, hasBoundedWeakDerivVec_zero (by norm_num), hx₂_bd, ?_, ?_⟩
  · intro h0_eq
    have h1 := hx₂_rep_pos 1 (right_mem_Icc.2 zero_le_one) i₀
    rw [← h0_eq, map_zero, zero_apply, Pi.zero_apply] at h1
    norm_num at h1
  · refine ⟨(historyH1VecSegment_zero (left_mem_Icc.mpr zero_le_one)).trans rfl, fun i ↦ ?_⟩
    have hg0 : TauCeti.W1p.gradient ((0 : IntervalH1Vec ι (-1) 1) i) = 0 := by
      rw [PiLp.zero_apply, map_zero]
    rw [hg0]
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict ((⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
      |>.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_left hneg.le)))]
      with t ht _
    simp only [Opens.coe_mk, Pi.zero_apply] at ht
    simp only [ht, historyH1VecSegment_zero, Pi.smul_apply, sqrtEvalVec_apply, PiLp.zero_apply,
      map_zero, zero_apply, abs_zero, Real.sqrt_zero, smul_eq_mul, mul_zero]
  · refine ⟨historyH1VecSegment_glue_zero hneg zero_lt_one 0 _ _ (left_mem_Icc.mpr zero_le_one),
      fun i ↦ ?_⟩
    have hgr_r := gradient_glueIntervalH1_ae_right hneg zero_lt_one ((0 : IntervalH1Vec ι (-1) 0) i)
      (rightIntegralH1Vec zero_lt_one _ v₂ i)
      (by simpa only [intervalH1VecRepL_apply] using
        congrFun (match_rightIntegralH1Vec hneg zero_lt_one 0 v₂) i)
    filter_upwards [hgr_r, gradient_rightIntegralH1Vec_ae zero_lt_one _ v₂ i,
      ae_restrict_mem measurableSet_Ioo] with t hgt1 hgt2 ht_oo
    intro ht_cc
    have hxi : x₂ i = glueIntervalH1 hneg zero_lt_one ((0 : IntervalH1Vec ι (-1) 0) i)
        (rightIntegralH1Vec zero_lt_one _ v₂ i)
        (by simpa only [intervalH1VecRepL_apply] using
          congrFun (match_rightIntegralH1Vec hneg zero_lt_one 0 v₂) i) := by
      simp only [x₂, picardCurve, glueIntervalH1Vec_apply]
    rw [hxi, hgt1, hgt2, projIcc_of_mem zero_le_one ht_cc]
    have hrep_seg : TauCeti.W1p.intervalRepresentativeL hneg (historyH1VecSegment x₂ ht_cc i₀)
        ⟨0, right_mem_Icc.2 hneg.le⟩ = t ^ 2 := by
      rw [← intervalH1VecRepL_apply, intervalH1VecRepL_historyH1VecSegment]
      have h_zero_add : (⟨(0 : ℝ) + t, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp ht_cc).1],
          by linarith [(mem_Icc.mp ht_cc).2]⟩⟩ : Icc (-1 : ℝ) 1) =
          ⟨t, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp ht_cc).1], (mem_Icc.mp ht_cc).2⟩⟩ :=
        Subtype.ext (zero_add t)
      rw [h_zero_add, hx₂_rep_pos t ht_cc i₀]
    simp only [v₂, ContinuousMap.coe_mk, Pi.smul_apply, sqrtEvalVec_apply, hrep_seg,
      abs_of_nonneg (sq_nonneg t), Real.sqrt_sq (mem_Icc.mp ht_cc).1, smul_eq_mul]

end Witnesses

end ODE

