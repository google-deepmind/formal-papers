module

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Sobolev.OneDimensionalHigher

/-!
# Complex Higher-Order Sobolev Spaces and `L²` Submodules on Bounded Intervals

Higher-order complex distributional Sobolev spaces `H²(a, b; ℂ)` and `H³(a, b; ℂ)` on bounded
intervals `[a, b]` (`a, b : ℝ`), together with their canonical complex `L²(a, b; ℂ)` submodules in
`MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo a b))`, continuous-derivative representatives,
uniform `L^∞` norm identity, componentwise bridge to `TauCeti.Wkp`, `ℂ`-linear first and second
weak derivative operators, sesquilinear Green / Dirichlet integration by parts, and positive and
sharpness witnesses.

## Main declarations

* Pointwise `H²` & `H³`: `IsInH2Interval`, `h2IntervalSubmodule`, `IsInH3Interval`,
  `h3IntervalSubmodule`, `isInH2Interval_of_contDiffOn`, `isInH3Interval_of_contDiffOn`.
* Derivative representative, `C¹` regularity & `L^∞` bridge: `IsInH2Interval.derivRep`,
  `eqOn_Icc_of_hasWeakLineDerivOn_continuousOn`, `IsInH2Interval.integral_derivRep_eq_sub`,
  `IsInH2Interval.integral_deriv_derivRep_eq_sub`, `IsInH2Interval.hasDerivWithinAt`,
  `IsInH2Interval.hasDerivAt`, `IsInH2Interval.deriv_eq_derivRep`, `IsInH2Interval.contDiffOn`,
  `IsInH3Interval.derivRep`, `IsInH3Interval.eqOn_derivRep_isInH2Interval`,
  `toReal_eLpNorm_top_Ioo_eq_sSup_of_continuousOn`,
  `exists_norm_eq_toReal_eLpNorm_top_Ioo_of_continuousOn`.
* `Lp ℂ 2` submodules, `Wkp` bridge & weak derivative operators: `h1IntervalLpSubmodule`,
  `h1ZeroIntervalLpSubmodule`, `h2IntervalLpSubmodule`, `h3IntervalLpSubmodule`,
  `h2DirichletLpSubmodule`, `mem_h2DirichletLpSubmodule_iff_of_lt`,
  `mem_h2IntervalLpSubmodule_iff_exists_wkp_re_im`, `h1WeakDerivLp`, `coeFn_h1WeakDerivLp`,
  `h2SecondDerivLp`, `coeFn_h2SecondDerivLp`.
* Sesquilinear Green identities on `Lp ℂ 2`: `inner_h2SecondDerivLp_right`,
  `inner_h2SecondDerivLp_left`, `inner_neg_h2SecondDerivLp_self`, `inner_neg_h2SecondDerivLp_symm`.
* Witnesses: `isInH3Interval_intervalArch`, `toLp_intervalArch_mem_h2DirichletLpSubmodule`,
  `toLp_intervalArch_ne_zero`, `unitTent`, `isInH1ZeroInterval_unitTent`,
  `not_toLp_unitTent_mem_h2IntervalLpSubmodule`, `not_isInH2Interval_unitTent`.

## References

* Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (`DOI: 10.1007/978-0-387-70914-7`).
* Lawrence C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010
  (`DOI: 10.1090/gsm/019`).
* J. H. Bramble and S. R. Hilbert, *Estimation of linear functionals on Sobolev spaces with
  application to Fourier transforms and spline interpolation*, SIAM Journal on Numerical Analysis,
  1970 (`DOI: 10.1137/0707006`).
* Lionel Rosier, *Exact boundary controllability for the Korteweg-de Vries equation on a bounded
  domain*, ESAIM: Control, Optimisation and Calculus of Variations, 1997
  (`DOI: 10.1051/cocv:1997102`).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

private def mulLeftCLM (c : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) c

private lemma eqOn_Icc_of_ae_eq {a b : ℝ} {f g : ℝ → ℂ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) : EqOn f g (Icc a b) :=
  (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)).of_subset_closure hf hg Ioo_subset_Icc_self
    (closure_Ioo hab.ne).ge

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma isInH1Interval_congr_on_Icc {a b : ℝ} {u v : ℝ → ℂ} (huv : EqOn u v (Icc a b))
    (hu : IsInH1Interval a b u) : IsInH1Interval a b v := by
  obtain ⟨hcu, u', hwd, hlp⟩ := isInH1Interval_iff.1 hu
  refine isInH1Interval_iff.2 ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hlp⟩
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

/-! ### Section 1: Pointwise Higher-Order Spaces `H²(a, b; ℂ)` and `H³(a, b; ℂ)` -/

section HigherOrderPointwise

variable {a b : ℝ} {u v w w' w₁ w₂ : ℝ → ℂ}

/-- Membership predicate for the second-order complex Sobolev space `H²(a, b; ℂ)`: functions
continuous on `Icc a b` admitting a weak line derivative on `Ioo a b` belonging to `H¹(a, b; ℂ)`. -/
def IsInH2Interval (a b : ℝ) (w : ℝ → ℂ) : Prop :=
  ContinuousOn w (Icc a b) ∧
    ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧ IsInH1Interval a b w'

theorem isInH2Interval_def (a b : ℝ) (w : ℝ → ℂ) :
    IsInH2Interval a b w = (ContinuousOn w (Icc a b) ∧
      ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
        IsInH1Interval a b w') := by rfl

@[simp, grind =] theorem isInH2Interval_iff :
    IsInH2Interval a b w ↔ ContinuousOn w (Icc a b) ∧
      ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
        IsInH1Interval a b w' := by rfl

theorem IsInH2Interval.continuousOn (hw : IsInH2Interval a b w) : ContinuousOn w (Icc a b) := hw.1

/-- Embedding `H²(a, b; ℂ) ⊆ H¹(a, b; ℂ)`. -/
theorem IsInH2Interval.isInH1Interval (hw : IsInH2Interval a b w) : IsInH1Interval a b w := by
  obtain ⟨w', hwd, hw1⟩ := hw.2
  exact isInH1Interval_iff.2 ⟨hw.1, w', hwd, isInL2Interval_iff.1 hw1.isInL2Interval⟩

/-- Embedding `H²(a, b; ℂ) ⊆ L²(a, b; ℂ)`. -/
theorem IsInH2Interval.isInL2Interval (hw : IsInH2Interval a b w) : IsInL2Interval a b w :=
  hw.isInH1Interval.isInL2Interval

theorem IsInH2Interval.congr_on_Icc (hu : IsInH2Interval a b u) (huv : EqOn u v (Icc a b)) :
    IsInH2Interval a b v := by
  obtain ⟨hcu, u', hwd, hu1⟩ := hu
  refine ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hu1⟩
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

theorem isInH2Interval_zero (a b : ℝ) : IsInH2Interval a b 0 :=
  ⟨continuousOn_const, 0, hasWeakLineDerivOn_zero, isInH1Interval_zero a b⟩

theorem isInH2Interval_const (a b : ℝ) (c : ℂ) : IsInH2Interval a b (fun _ ↦ c) :=
  ⟨continuousOn_const, 0, hasWeakLineDerivOn_const c, isInH1Interval_zero a b⟩

theorem IsInH2Interval.add : IsInH2Interval a b u → IsInH2Interval a b v →
    IsInH2Interval a b (u + v)
  | ⟨hcu, u', hwu, hu1⟩, ⟨hcv, v', hwv, hv1⟩ => ⟨hcu.add hcv, u' + v', hwu.add hwv, hu1.add hv1⟩

theorem IsInH2Interval.neg : IsInH2Interval a b u → IsInH2Interval a b (-u)
  | ⟨hcu, u', hwu, hu1⟩ => ⟨hcu.neg, -u', hwu.neg, hu1.neg⟩

theorem IsInH2Interval.sub : IsInH2Interval a b u → IsInH2Interval a b v →
    IsInH2Interval a b (u - v)
  | ⟨hcu, u', hwu, hu1⟩, ⟨hcv, v', hwv, hv1⟩ => ⟨hcu.sub hcv, u' - v', hwu.sub hwv, hu1.sub hv1⟩

theorem IsInH2Interval.const_smul : IsInH2Interval a b u → (c : ℂ) → IsInH2Interval a b (c • u)
  | ⟨hcu, u', hwu, hu1⟩, c =>
      ⟨hcu.const_smul c, c • u', hwu.clm_comp (mulLeftCLM c), hu1.const_smul c⟩

/-- `H²(a, b; ℂ)` is closed under pointwise complex conjugation. -/
theorem IsInH2Interval.star : IsInH2Interval a b u →
    IsInH2Interval a b (fun y ↦ Star.star (u y))
  | ⟨hcu, u', hwu, hu1⟩ => ⟨Complex.conjCLE.continuous.comp_continuousOn hcu,
      fun y ↦ Star.star (u' y), hwu.clm_comp Complex.conjCLE.toContinuousLinearMap, hu1.star⟩

/-- The complex Sobolev space `H²(a, b; ℂ)` as a complex `Submodule` of `ℝ → ℂ`. -/
def h2IntervalSubmodule (a b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {w | IsInH2Interval a b w}
  zero_mem' := isInH2Interval_zero a b
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun c _ hu ↦ hu.const_smul c

theorem h2IntervalSubmodule_def (a b : ℝ) :
    (h2IntervalSubmodule a b : Set (ℝ → ℂ)) = {w | IsInH2Interval a b w} := by rfl

@[simp, grind =] theorem mem_h2IntervalSubmodule_iff :
    w ∈ h2IntervalSubmodule a b ↔ IsInH2Interval a b w := by rfl

/-- Membership predicate for the third-order complex Sobolev space `H³(a, b; ℂ)`: functions
continuous on `Icc a b` admitting a weak line derivative on `Ioo a b` belonging to `H²(a, b; ℂ)`. -/
def IsInH3Interval (a b : ℝ) (w : ℝ → ℂ) : Prop :=
  ContinuousOn w (Icc a b) ∧
    ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧ IsInH2Interval a b w'

theorem isInH3Interval_def (a b : ℝ) (w : ℝ → ℂ) :
    IsInH3Interval a b w = (ContinuousOn w (Icc a b) ∧
      ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
        IsInH2Interval a b w') := by rfl

@[simp, grind =] theorem isInH3Interval_iff :
    IsInH3Interval a b w ↔ ContinuousOn w (Icc a b) ∧
      ∃ w' : ℝ → ℂ, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1 ∧
        IsInH2Interval a b w' := by rfl

theorem IsInH3Interval.continuousOn (hw : IsInH3Interval a b w) : ContinuousOn w (Icc a b) := hw.1

/-- Embedding `H³(a, b; ℂ) ⊆ H²(a, b; ℂ)`. -/
theorem IsInH3Interval.isInH2Interval (hw : IsInH3Interval a b w) : IsInH2Interval a b w := by
  obtain ⟨w', hwd, hw2⟩ := hw.2
  exact ⟨hw.1, w', hwd, hw2.isInH1Interval⟩

theorem IsInH3Interval.isInH1Interval (hw : IsInH3Interval a b w) : IsInH1Interval a b w :=
  hw.isInH2Interval.isInH1Interval

theorem IsInH3Interval.isInL2Interval (hw : IsInH3Interval a b w) : IsInL2Interval a b w :=
  hw.isInH2Interval.isInL2Interval

theorem IsInH3Interval.congr_on_Icc (hu : IsInH3Interval a b u) (huv : EqOn u v (Icc a b)) :
    IsInH3Interval a b v := by
  obtain ⟨hcu, u', hwd, hu2⟩ := hu
  refine ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hu2⟩
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

theorem isInH3Interval_zero (a b : ℝ) : IsInH3Interval a b 0 :=
  ⟨continuousOn_const, 0, hasWeakLineDerivOn_zero, isInH2Interval_zero a b⟩

theorem isInH3Interval_const (a b : ℝ) (c : ℂ) : IsInH3Interval a b (fun _ ↦ c) :=
  ⟨continuousOn_const, 0, hasWeakLineDerivOn_const c, isInH2Interval_zero a b⟩

theorem IsInH3Interval.add : IsInH3Interval a b u → IsInH3Interval a b v →
    IsInH3Interval a b (u + v)
  | ⟨hcu, u', hwu, hu2⟩, ⟨hcv, v', hwv, hv2⟩ => ⟨hcu.add hcv, u' + v', hwu.add hwv, hu2.add hv2⟩

theorem IsInH3Interval.neg : IsInH3Interval a b u → IsInH3Interval a b (-u)
  | ⟨hcu, u', hwu, hu2⟩ => ⟨hcu.neg, -u', hwu.neg, hu2.neg⟩

theorem IsInH3Interval.sub : IsInH3Interval a b u → IsInH3Interval a b v →
    IsInH3Interval a b (u - v)
  | ⟨hcu, u', hwu, hu2⟩, ⟨hcv, v', hwv, hv2⟩ => ⟨hcu.sub hcv, u' - v', hwu.sub hwv, hu2.sub hv2⟩

theorem IsInH3Interval.const_smul : IsInH3Interval a b u → (c : ℂ) → IsInH3Interval a b (c • u)
  | ⟨hcu, u', hwu, hu2⟩, c =>
      ⟨hcu.const_smul c, c • u', hwu.clm_comp (mulLeftCLM c), hu2.const_smul c⟩

/-- `H³(a, b; ℂ)` is closed under pointwise complex conjugation. -/
theorem IsInH3Interval.star : IsInH3Interval a b u →
    IsInH3Interval a b (fun y ↦ Star.star (u y))
  | ⟨hcu, u', hwu, hu2⟩ => ⟨Complex.conjCLE.continuous.comp_continuousOn hcu,
      fun y ↦ Star.star (u' y), hwu.clm_comp Complex.conjCLE.toContinuousLinearMap, hu2.star⟩

/-- The complex Sobolev space `H³(a, b; ℂ)` as a complex `Submodule` of `ℝ → ℂ`. -/
def h3IntervalSubmodule (a b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {w | IsInH3Interval a b w}
  zero_mem' := isInH3Interval_zero a b
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun c _ hu ↦ hu.const_smul c

theorem h3IntervalSubmodule_def (a b : ℝ) :
    (h3IntervalSubmodule a b : Set (ℝ → ℂ)) = {w | IsInH3Interval a b w} := by rfl

@[simp, grind =] theorem mem_h3IntervalSubmodule_iff :
    w ∈ h3IntervalSubmodule a b ↔ IsInH3Interval a b w := by rfl

private lemma hasWeakLineDerivOn_derivWithin_Icc_of_isInH1Interval {a b : ℝ} {w : ℝ → ℂ}
    (hw : IsInH1Interval a b w) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w (derivWithin w (Icc a b)) 1 := by
  refine hw.hasWeakLineDerivOn_deriv.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (derivWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).symm

/-- Every `C²` function on `Icc a b` belongs to `H²(a, b; ℂ)`. -/
theorem isInH2Interval_of_contDiffOn (hw : ContDiffOn ℝ 2 w (Icc a b)) : IsInH2Interval a b w := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨hw.continuousOn, 0,
      hasWeakLineDerivOn_zero.congr_ae (by simp [Ioo_eq_empty_of_le hba, EventuallyEq]),
      isInH1Interval_zero a b⟩
  refine ⟨hw.continuousOn, derivWithin w (Icc a b),
    hasWeakLineDerivOn_derivWithin_Icc_of_isInH1Interval
      (isInH1Interval_of_contDiffOn (hw.of_le one_le_two)),
    isInH1Interval_of_contDiffOn ?_⟩
  exact hw.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)

/-- Every globally `C²` function `ℝ → ℂ` belongs to `H²(a, b; ℂ)`. -/
theorem isInH2Interval_of_contDiff (hw : ContDiff ℝ 2 w) : IsInH2Interval a b w :=
  isInH2Interval_of_contDiffOn hw.contDiffOn

/-- Every `C³` function on `Icc a b` belongs to `H³(a, b; ℂ)`. -/
theorem isInH3Interval_of_contDiffOn (hw : ContDiffOn ℝ 3 w (Icc a b)) : IsInH3Interval a b w := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨hw.continuousOn, 0,
      hasWeakLineDerivOn_zero.congr_ae (by simp [Ioo_eq_empty_of_le hba, EventuallyEq]),
      isInH2Interval_zero a b⟩
  refine ⟨hw.continuousOn, derivWithin w (Icc a b),
    hasWeakLineDerivOn_derivWithin_Icc_of_isInH1Interval
      (isInH1Interval_of_contDiffOn (hw.of_le (by norm_num))),
    isInH2Interval_of_contDiffOn ?_⟩
  exact hw.derivWithin (uniqueDiffOn_Icc hab) (m := 2) (by norm_num)

/-- Every globally `C³` function `ℝ → ℂ` belongs to `H³(a, b; ℂ)`. -/
theorem isInH3Interval_of_contDiff (hw : ContDiff ℝ 3 w) : IsInH3Interval a b w :=
  isInH3Interval_of_contDiffOn hw.contDiffOn

/-! ### Continuous First-Derivative Representative, `C¹` Regularity, and `L^∞` Bridge -/

/-- Canonical `H¹(a, b; ℂ)` representative of the weak first derivative of `w ∈ H²(a, b; ℂ)`. -/
def IsInH2Interval.derivRep (hw : IsInH2Interval a b w) : ℝ → ℂ :=
  Classical.choose (isInH2Interval_iff.1 hw).2

theorem IsInH2Interval.derivRep_def (hw : IsInH2Interval a b w) :
    hw.derivRep = Classical.choose (isInH2Interval_iff.1 hw).2 := by rfl

theorem IsInH2Interval.hasWeakLineDerivOn_derivRep (hw : IsInH2Interval a b w) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w hw.derivRep 1 :=
  (Classical.choose_spec (isInH2Interval_iff.1 hw).2).1

theorem IsInH2Interval.isInH1Interval_derivRep (hw : IsInH2Interval a b w) :
    IsInH1Interval a b hw.derivRep :=
  (Classical.choose_spec (isInH2Interval_iff.1 hw).2).2

theorem IsInH2Interval.continuousOn_derivRep (hw : IsInH2Interval a b w) :
    ContinuousOn hw.derivRep (Icc a b) := hw.isInH1Interval_derivRep.continuousOn

/-- `hw.derivRep` agrees almost everywhere on `Ioo a b` with the classical derivative `deriv w`. -/
theorem IsInH2Interval.derivRep_ae_eq_deriv (hw : IsInH2Interval a b w) :
    hw.derivRep =ᵐ[volume.restrict (Ioo a b)] deriv w :=
  hw.isInH1Interval.ae_eq_deriv hw.hasWeakLineDerivOn_derivRep

/-- For `a < b`, any two weak line derivatives of `w` on `Ioo a b` that are continuous on `Icc a b`
coincide everywhere on `Icc a b`. -/
theorem eqOn_Icc_of_hasWeakLineDerivOn_continuousOn (hab : a < b)
    (hwd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w₁ 1)
    (hc₁ : ContinuousOn w₁ (Icc a b))
    (hwd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w₂ 1)
    (hc₂ : ContinuousOn w₂ (Icc a b)) : EqOn w₁ w₂ (Icc a b) :=
  eqOn_Icc_of_ae_eq hab hc₁ hc₂ (hwd₁.ae_eq hwd₂)

/-- Uniqueness on `Icc a b` of the continuous weak derivative representative of `w ∈ H²(a, b; ℂ)`
when `a < b`. -/
theorem IsInH2Interval.eqOn_derivRep_of_hasWeakLineDerivOn (hab : a < b) (hw : IsInH2Interval a b w)
    (hwd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1)
    (hc : ContinuousOn w' (Icc a b)) : EqOn w' hw.derivRep (Icc a b) :=
  eqOn_Icc_of_hasWeakLineDerivOn_continuousOn hab hwd hc
    hw.hasWeakLineDerivOn_derivRep hw.continuousOn_derivRep

/-- Fundamental theorem of calculus for `hw.derivRep`: `∫ t in s..r, hw.derivRep t = w r - w s`
for all `s, r ∈ Icc a b`. -/
theorem IsInH2Interval.integral_derivRep_eq_sub {s r : ℝ} (hw : IsInH2Interval a b w)
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) : ∫ t in s..r, hw.derivRep t = w r - w s :=
  hw.hasWeakLineDerivOn_derivRep.integral_eq_sub
    hw.isInH1Interval_derivRep.isInL2Interval.integrableOn hw.continuousOn EventuallyEq.rfl hs hr

/-- Fundamental theorem of calculus for `deriv hw.derivRep`:
`∫ t in s..r, deriv hw.derivRep t = hw.derivRep r - hw.derivRep s` for all `s, r ∈ Icc a b`. -/
theorem IsInH2Interval.integral_deriv_derivRep_eq_sub {s r : ℝ} (hw : IsInH2Interval a b w)
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) :
    ∫ t in s..r, deriv hw.derivRep t = hw.derivRep r - hw.derivRep s :=
  hw.isInH1Interval_derivRep.integral_deriv_eq_sub hs hr

private lemma exists_contDiff_eqOn_Icc_of_isInH2Interval {a b : ℝ} {w : ℝ → ℂ} (hab : a < b)
    (hw : IsInH2Interval a b w) :
    ∃ F : ℝ → ℂ, ContDiff ℝ 1 F ∧ EqOn w F (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivAt F (hw.derivRep x) x := by
  let G : ℝ → ℂ := fun t ↦ (Icc a b).domRestrict hw.derivRep (projIcc a b hab.le t)
  have hGcont : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.1 hw.continuousOn_derivRep).comp continuous_projIcc
  have hGeq : EqOn G hw.derivRep (Icc a b) := fun t ht ↦ by
    simp only [G, projIcc_of_mem hab.le ht]; rfl
  let F : ℝ → ℂ := fun t ↦ w a + ∫ s in a..t, G s
  have hFderiv : ∀ x : ℝ, HasDerivAt F (G x) x := fun x ↦ by
    simpa only [F, zero_add] using (intervalIntegral.integral_hasDerivAt_right
      (hGcont.intervalIntegrable a x) (hGcont.stronglyMeasurableAtFilter volume (𝓝 x))
      hGcont.continuousAt).const_add (w a)
  have hFcontDiff : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hFderiv x).differentiableAt, ?_⟩
    rwa [show deriv F = G from funext fun x ↦ (hFderiv x).deriv]
  have hEq : EqOn w F (Icc a b) := fun t ht ↦ by
    have hsub : uIcc a t ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 hab.le) ht
    have hint : ∫ s in a..t, G s = ∫ s in a..t, hw.derivRep s :=
      intervalIntegral.integral_congr fun s hs ↦ hGeq (hsub hs)
    dsimp only [F]
    rw [hint, hw.integral_derivRep_eq_sub (left_mem_Icc.2 hab.le) ht, add_sub_cancel]
  exact ⟨F, hFcontDiff, hEq, fun x hx ↦ hGeq hx ▸ hFderiv x⟩

/-- For `a < b`, every `w ∈ H²(a, b; ℂ)` has classical derivative `hw.derivRep x` within `Icc a b`
at every point `x ∈ Icc a b`, including both endpoints. -/
theorem IsInH2Interval.hasDerivWithinAt (hab : a < b) (hw : IsInH2Interval a b w)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt w (hw.derivRep x) (Icc a b) x := by
  obtain ⟨F, -, hEq, hFd⟩ := exists_contDiff_eqOn_Icc_of_isInH2Interval hab hw
  exact (hFd x hx).hasDerivWithinAt.congr hEq (hEq hx)

/-- For `a < b`, every `w ∈ H²(a, b; ℂ)` has two-sided classical derivative `hw.derivRep x` at
every interior point `x ∈ Ioo a b`. -/
theorem IsInH2Interval.hasDerivAt (hab : a < b) (hw : IsInH2Interval a b w)
    {x : ℝ} (hx : x ∈ Ioo a b) : HasDerivAt w (hw.derivRep x) x :=
  (hw.hasDerivWithinAt hab (Ioo_subset_Icc_self hx)).hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)

/-- For `a < b`, the classical derivative `deriv w` coincides with `hw.derivRep` at every
`x ∈ Ioo a b`. -/
theorem IsInH2Interval.deriv_eq_derivRep (hab : a < b) (hw : IsInH2Interval a b w)
    {x : ℝ} (hx : x ∈ Ioo a b) : deriv w x = hw.derivRep x :=
  (hw.hasDerivAt hab hx).deriv

/-- Sobolev `H²(a, b; ℂ) ⊆ C¹([a, b]; ℂ)` regularity: for `a < b`, every `w ∈ H²(a, b; ℂ)` is
`C¹` on the closed interval `Icc a b`. -/
theorem IsInH2Interval.contDiffOn (hab : a < b) (hw : IsInH2Interval a b w) :
    ContDiffOn ℝ 1 w (Icc a b) := by
  obtain ⟨F, hF, hEq, -⟩ := exists_contDiff_eqOn_Icc_of_isInH2Interval hab hw
  exact hF.contDiffOn.congr hEq

/-- For `a < b`, the closed-interval derivative `derivWithin w (Icc a b)` coincides everywhere on
`Icc a b` with `hw.derivRep`. -/
theorem IsInH2Interval.eqOn_derivWithin_derivRep (hab : a < b) (hw : IsInH2Interval a b w) :
    EqOn (derivWithin w (Icc a b)) hw.derivRep (Icc a b) := fun _ hx ↦
  (hw.hasDerivWithinAt hab hx).derivWithin (uniqueDiffOn_Icc hab _ hx)

/-- For `a < b`, every `w ∈ H²(a, b; ℂ)` has classical derivative `derivWithin w (Icc a b) x`
within `Icc a b` at every `x ∈ Icc a b`. -/
theorem IsInH2Interval.hasDerivWithinAt_derivWithin (hab : a < b) (hw : IsInH2Interval a b w)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt w (derivWithin w (Icc a b) x) (Icc a b) x :=
  (hw.eqOn_derivWithin_derivRep hab hx).symm ▸ hw.hasDerivWithinAt hab hx

/-- For `a < b` and `w ∈ H²(a, b; ℂ)`, `derivWithin w (Icc a b)` belongs to `H¹(a, b; ℂ)`. -/
theorem IsInH2Interval.isInH1Interval_derivWithin (hab : a < b) (hw : IsInH2Interval a b w) :
    IsInH1Interval a b (derivWithin w (Icc a b)) :=
  isInH1Interval_congr_on_Icc (hw.eqOn_derivWithin_derivRep hab).symm hw.isInH1Interval_derivRep

/-- For every `w ∈ H²(a, b; ℂ)`, `deriv (deriv w)` belongs to `L²(a, b; ℂ)`. -/
theorem IsInH2Interval.isInL2Interval_deriv2 (hw : IsInH2Interval a b w) :
    IsInL2Interval a b (deriv (deriv w)) := by
  rcases le_or_gt b a with hba | hab
  · exact isInL2Interval_iff.2 (by simp [Ioo_eq_empty_of_le hba])
  refine isInL2Interval_iff.2 (hw.isInH1Interval_derivRep.memLp_deriv.ae_eq ?_)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ Filter.EventuallyEq.deriv_eq ?_
  exact Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
    (hw.deriv_eq_derivRep hab ht).symm

/-- For `a < b`, constructor for `H²(a, b; ℂ)` from `u ∈ H¹(a, b; ℂ)` and `g ∈ H¹(a, b; ℂ)`
agreeing almost everywhere on `Ioo a b` with `deriv u`. -/
theorem isInH2Interval_of_deriv_ae_eq (hab : a < b) {g : ℝ → ℂ}
    (hu : IsInH1Interval a b u) (hg : IsInH1Interval a b g)
    (hae : g =ᵐ[volume.restrict (Ioo a b)] deriv u) :
    IsInH2Interval a b u ∧ EqOn (derivWithin u (Icc a b)) g (Icc a b) := by
  have hwd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u g 1 :=
    hu.hasWeakLineDerivOn_deriv.congr_ae_deriv hae.symm
  have hu2 : IsInH2Interval a b u := ⟨hu.continuousOn, g, hwd, hg⟩
  exact ⟨hu2, fun x hx ↦ (hu2.eqOn_derivWithin_derivRep hab hx).trans
    (hu2.eqOn_derivRep_of_hasWeakLineDerivOn hab hwd hg.continuousOn hx).symm⟩

/-- For `a < b`, `w ∈ H²(a, b; ℂ)` if and only if `w ∈ H¹(a, b; ℂ)` and
`derivWithin w (Icc a b) ∈ H¹(a, b; ℂ)`. -/
theorem isInH2Interval_iff_isInH1Interval_derivWithin (hab : a < b) :
    IsInH2Interval a b w ↔ IsInH1Interval a b w ∧ IsInH1Interval a b (derivWithin w (Icc a b)) :=
  ⟨fun hw ↦ ⟨hw.isInH1Interval, hw.isInH1Interval_derivWithin hab⟩,
    fun ⟨hw1, hw2⟩ ↦
      ⟨hw1.continuousOn, derivWithin w (Icc a b),
        hasWeakLineDerivOn_derivWithin_Icc_of_isInH1Interval hw1, hw2⟩⟩

/-- Canonical `H²(a, b; ℂ)` representative of the weak first derivative of `w ∈ H³(a, b; ℂ)`. -/
def IsInH3Interval.derivRep (hw : IsInH3Interval a b w) : ℝ → ℂ :=
  Classical.choose (isInH3Interval_iff.1 hw).2

theorem IsInH3Interval.derivRep_def (hw : IsInH3Interval a b w) :
    hw.derivRep = Classical.choose (isInH3Interval_iff.1 hw).2 := by rfl

theorem IsInH3Interval.hasWeakLineDerivOn_derivRep (hw : IsInH3Interval a b w) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w hw.derivRep 1 :=
  (Classical.choose_spec (isInH3Interval_iff.1 hw).2).1

theorem IsInH3Interval.isInH2Interval_derivRep (hw : IsInH3Interval a b w) :
    IsInH2Interval a b hw.derivRep :=
  (Classical.choose_spec (isInH3Interval_iff.1 hw).2).2

/-- For `a < b` and `w ∈ H³(a, b; ℂ)`, `hw.derivRep` agrees on `Icc a b` with
`hw.isInH2Interval.derivRep`. -/
theorem IsInH3Interval.eqOn_derivRep_isInH2Interval (hab : a < b) (hw : IsInH3Interval a b w) :
    EqOn hw.derivRep hw.isInH2Interval.derivRep (Icc a b) :=
  hw.isInH2Interval.eqOn_derivRep_of_hasWeakLineDerivOn hab
    hw.hasWeakLineDerivOn_derivRep hw.isInH2Interval_derivRep.continuousOn

/-- For `a < b` and `w ∈ H³(a, b; ℂ)`, `derivWithin w (Icc a b)` belongs to `H²(a, b; ℂ)`. -/
theorem IsInH3Interval.isInH2Interval_derivWithin (hab : a < b) (hw : IsInH3Interval a b w) :
    IsInH2Interval a b (derivWithin w (Icc a b)) :=
  hw.isInH2Interval_derivRep.congr_on_Icc fun _ hx ↦
    (hw.eqOn_derivRep_isInH2Interval hab hx).trans
      (hw.isInH2Interval.eqOn_derivWithin_derivRep hab hx).symm

/-- For `a < b`, constructor for `H³(a, b; ℂ)` from `u ∈ H²(a, b; ℂ)` and `g ∈ H¹(a, b; ℂ)`
agreeing almost everywhere on `Ioo a b` with `deriv (deriv u)`. -/
theorem isInH3Interval_of_deriv2_ae_eq (hab : a < b) {g : ℝ → ℂ}
    (hu : IsInH2Interval a b u) (hg : IsInH1Interval a b g)
    (hae : g =ᵐ[volume.restrict (Ioo a b)] deriv (deriv u)) : IsInH3Interval a b u := by
  have hae' : g =ᵐ[volume.restrict (Ioo a b)] deriv (derivWithin u (Icc a b)) := hae.trans <| by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ Filter.EventuallyEq.deriv_eq ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
      (derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).symm
  exact ⟨hu.continuousOn, derivWithin u (Icc a b),
    hasWeakLineDerivOn_derivWithin_Icc_of_isInH1Interval hu.isInH1Interval,
    (isInH2Interval_of_deriv_ae_eq hab (hu.isInH1Interval_derivWithin hab) hg hae').1⟩

/-- For `a < b`, `w ∈ H³(a, b; ℂ)` if and only if `w ∈ H²(a, b; ℂ)` and
`derivWithin (derivWithin w (Icc a b)) (Icc a b) ∈ H¹(a, b; ℂ)`. -/
theorem isInH3Interval_iff_isInH2Interval_derivWithin (hab : a < b) :
    IsInH3Interval a b w ↔ IsInH2Interval a b w ∧
      IsInH1Interval a b (derivWithin (derivWithin w (Icc a b)) (Icc a b)) :=
  ⟨fun hw ↦ ⟨hw.isInH2Interval, (hw.isInH2Interval_derivWithin hab).isInH1Interval_derivWithin hab⟩,
    fun ⟨hw2, hw3⟩ ↦ ⟨hw2.continuousOn, derivWithin w (Icc a b),
      hasWeakLineDerivOn_derivWithin_Icc_of_isInH1Interval hw2.isInH1Interval,
      (isInH2Interval_iff_isInH1Interval_derivWithin hab).2
        ⟨hw2.isInH1Interval_derivWithin hab, hw3⟩⟩⟩

/-- Every function continuous on `Icc a b` belongs to `L^∞` on `Ioo a b`. -/
theorem memLp_top_Ioo_of_continuousOn (hw : ContinuousOn w (Icc a b)) :
    MemLp w ⊤ (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hw.norm
  exact memLp_top_of_bound ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      hC (mem_image_of_mem _ (Ioo_subset_Icc_self hx)))

/-- Every function continuous on `Icc a b` has finite `L^∞` seminorm on `Ioo a b`. -/
theorem eLpNorm_top_Ioo_ne_top_of_continuousOn (hw : ContinuousOn w (Icc a b)) :
    eLpNorm w ⊤ (volume.restrict (Ioo a b)) ≠ ⊤ :=
  (memLp_top_Ioo_of_continuousOn hw).eLpNorm_ne_top

/-- For `a < b` and `w` continuous on `Icc a b`, `‖w x‖` is bounded at every `x ∈ Icc a b`
(including the endpoints) by `(eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal`. -/
theorem norm_le_toReal_eLpNorm_top_Ioo_of_continuousOn (hab : a < b)
    (hw : ContinuousOn w (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖w x‖ ≤ (eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal := by
  set L := (eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal
  have htop := eLpNorm_top_Ioo_ne_top_of_continuousOn hw
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖w t‖ ≤ L := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict (Ioo a b))] with t ht
    have hle : ENNReal.ofReal ‖w t‖ ≤ ENNReal.ofReal L := by
      rw [ofReal_norm, ENNReal.ofReal_toReal htop]
      exact ht.trans eLpNormEssSup_le_eLpNorm_top
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
  have hIoo : ∀ t ∈ Ioo a b, ‖w t‖ ≤ L := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    have hcont := (hw.mono Ioo_subset_Icc_self).norm.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1
      ((hcont.eventually (Ioi_mem_nhds hgt)).and (Ioo_mem_nhds ht.1 ht.2))
    have hJsub : Ioo (t - δ / 2) (t + δ / 2) ⊆ {s ∈ Ioo a b | L < ‖w s‖} := fun s hs ↦ by
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      exact ⟨(hδ hdist).2, (hδ hdist).1⟩
    have hJpos : volume (Ioo (t - δ / 2) (t + δ / 2)) ≠ 0 := by
      rw [Real.volume_Ioo]; exact ne_of_gt (ENNReal.ofReal_pos.2 (by linarith))
    rw [ae_restrict_iff' measurableSet_Ioo, eventually_iff_exists_mem] at hae
    obtain ⟨S, hSnull, hS⟩ := hae
    have hsubS : {s ∈ Ioo a b | L < ‖w s‖} ⊆ Sᶜ :=
      fun s hs hsS ↦ not_le_of_gt hs.2 (hS s hsS hs.1)
    exact hJpos (measure_mono_null hJsub (measure_mono_null hsubS (mem_ae_iff.1 hSnull)))
  have hxcl : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  exact le_of_tendsto ((hw x hx).norm.mono Ioo_subset_Icc_self)
    (eventually_nhdsWithin_of_forall hIoo)

/-- For `a < b` and `w` continuous on `Icc a b`, the `L^∞(a, b)` norm equals the uniform supremum
`sSup ((fun x ↦ ‖w x‖) '' Icc a b)` on the closed interval. -/
theorem toReal_eLpNorm_top_Ioo_eq_sSup_of_continuousOn (hab : a < b)
    (hw : ContinuousOn w (Icc a b)) :
    (eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal = sSup ((fun x ↦ ‖w x‖) '' Icc a b) := by
  set S := (fun x ↦ ‖w x‖) '' Icc a b
  have hne : S.Nonempty := (nonempty_Icc.2 hab.le).image _
  have hbdd : BddAbove S := isCompact_Icc.bddAbove_image hw.norm
  refine le_antisymm ?_ (csSup_le hne <| by
    rintro _ ⟨x, hx, rfl⟩; exact norm_le_toReal_eLpNorm_top_Ioo_of_continuousOn hab hw hx)
  have hM_nonneg : 0 ≤ sSup S := le_trans (norm_nonneg (w a))
    (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.2 hab.le)))
  have hm : AEStronglyMeasurable w (volume.restrict (Ioo a b)) :=
    (hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  refine ENNReal.toReal_le_of_le_ofReal hM_nonneg ?_
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_bound (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
    le_csSup hbdd (mem_image_of_mem _ (Ioo_subset_Icc_self hx)))

/-- For `a < b` and `w` continuous on `Icc a b`, the `L^∞(a, b)` norm is attained at some point
`x ∈ Icc a b`. -/
theorem exists_norm_eq_toReal_eLpNorm_top_Ioo_of_continuousOn (hab : a < b)
    (hw : ContinuousOn w (Icc a b)) :
    ∃ x ∈ Icc a b, ‖w x‖ = (eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hw.norm
  refine ⟨x, hx, le_antisymm (norm_le_toReal_eLpNorm_top_Ioo_of_continuousOn hab hw hx) ?_⟩
  rw [toReal_eLpNorm_top_Ioo_eq_sSup_of_continuousOn hab hw]
  exact csSup_le ((nonempty_Icc.2 hab.le).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

end HigherOrderPointwise

/-! ### Section 2: `Lp ℂ 2` Submodules, `Wkp` Equivalence, Weak Derivatives, and Green's Identity -/

section LpSubmodulesAndOperators

variable {a b : ℝ} {u v : Lp ℂ 2 (volume.restrict (Ioo a b))} {w : ℝ → ℂ}

private def mkLpRepresentativeSubmodule (a b : ℝ) (P : Submodule ℂ (ℝ → ℂ)) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) where
  carrier := {u | ∃ w ∈ P, (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w}
  zero_mem' := ⟨0, P.zero_mem, Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u₁ u₂} ⟨w₁, hw₁, hae₁⟩ ⟨w₂, hw₂, hae₂⟩ ↦
    ⟨w₁ + w₂, P.add_mem hw₁ hw₂, (Lp.coeFn_add u₁ u₂).trans (hae₁.add hae₂)⟩
  smul_mem' := fun c {u} ⟨w, hw, hae⟩ ↦
    ⟨c • w, P.smul_mem c hw, (Lp.coeFn_smul c u).trans (hae.const_smul c)⟩

/-- Complex `Submodule` of `Lp ℂ 2 (volume.restrict (Ioo a b))` consisting of equivalence classes
admitting a representative in `H¹(a, b; ℂ)`. -/
def h1IntervalLpSubmodule (a b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) :=
  mkLpRepresentativeSubmodule a b (h1IntervalSubmodule a b)

theorem h1IntervalLpSubmodule_def (a b : ℝ) :
    (h1IntervalLpSubmodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) =
      {u : Lp ℂ 2 (volume.restrict (Ioo a b)) |
        ∃ w, IsInH1Interval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w} := by
  ext u; simp [h1IntervalLpSubmodule, mkLpRepresentativeSubmodule]

@[simp, grind =] theorem mem_h1IntervalLpSubmodule_iff :
    u ∈ h1IntervalLpSubmodule a b ↔
      ∃ w, IsInH1Interval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w := by
  simp [h1IntervalLpSubmodule, mkLpRepresentativeSubmodule]

/-- Complex `Submodule` of `Lp ℂ 2 (volume.restrict (Ioo a b))` consisting of equivalence classes
admitting a representative in `H₀¹(a, b; ℂ)`. -/
def h1ZeroIntervalLpSubmodule (a b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) :=
  mkLpRepresentativeSubmodule a b (h1ZeroIntervalSubmodule a b)

theorem h1ZeroIntervalLpSubmodule_def (a b : ℝ) :
    (h1ZeroIntervalLpSubmodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) =
      {u : Lp ℂ 2 (volume.restrict (Ioo a b)) |
        ∃ w, IsInH1ZeroInterval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w} := by
  ext u; simp [h1ZeroIntervalLpSubmodule, mkLpRepresentativeSubmodule]

@[simp, grind =] theorem mem_h1ZeroIntervalLpSubmodule_iff :
    u ∈ h1ZeroIntervalLpSubmodule a b ↔
      ∃ w, IsInH1ZeroInterval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w := by
  simp [h1ZeroIntervalLpSubmodule, mkLpRepresentativeSubmodule]

/-- Complex `Submodule` of `Lp ℂ 2 (volume.restrict (Ioo a b))` consisting of equivalence classes
admitting a representative in `H²(a, b; ℂ)`. -/
def h2IntervalLpSubmodule (a b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) :=
  mkLpRepresentativeSubmodule a b (h2IntervalSubmodule a b)

theorem h2IntervalLpSubmodule_def (a b : ℝ) :
    (h2IntervalLpSubmodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) =
      {u : Lp ℂ 2 (volume.restrict (Ioo a b)) |
        ∃ w, IsInH2Interval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w} := by
  ext u; simp [h2IntervalLpSubmodule, mkLpRepresentativeSubmodule]

@[simp, grind =] theorem mem_h2IntervalLpSubmodule_iff :
    u ∈ h2IntervalLpSubmodule a b ↔
      ∃ w, IsInH2Interval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w := by
  simp [h2IntervalLpSubmodule, mkLpRepresentativeSubmodule]

/-- Complex `Submodule` of `Lp ℂ 2 (volume.restrict (Ioo a b))` consisting of equivalence classes
admitting a representative in `H³(a, b; ℂ)`. -/
def h3IntervalLpSubmodule (a b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) :=
  mkLpRepresentativeSubmodule a b (h3IntervalSubmodule a b)

theorem h3IntervalLpSubmodule_def (a b : ℝ) :
    (h3IntervalLpSubmodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) =
      {u : Lp ℂ 2 (volume.restrict (Ioo a b)) |
        ∃ w, IsInH3Interval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w} := by
  ext u; simp [h3IntervalLpSubmodule, mkLpRepresentativeSubmodule]

@[simp, grind =] theorem mem_h3IntervalLpSubmodule_iff :
    u ∈ h3IntervalLpSubmodule a b ↔
      ∃ w, IsInH3Interval a b w ∧ (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w := by
  simp [h3IntervalLpSubmodule, mkLpRepresentativeSubmodule]

/-- Homogeneous Dirichlet second-order `L²` domain `H²(a, b; ℂ) ∩ H₀¹(a, b; ℂ)` in
`Lp ℂ 2 (volume.restrict (Ioo a b))`. -/
def h2DirichletLpSubmodule (a b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) :=
  h2IntervalLpSubmodule a b ⊓ h1ZeroIntervalLpSubmodule a b

theorem h2DirichletLpSubmodule_def (a b : ℝ) :
    h2DirichletLpSubmodule a b = h2IntervalLpSubmodule a b ⊓ h1ZeroIntervalLpSubmodule a b := by
  rfl

@[simp, grind =] theorem mem_h2DirichletLpSubmodule_iff :
    u ∈ h2DirichletLpSubmodule a b ↔
      u ∈ h2IntervalLpSubmodule a b ∧ u ∈ h1ZeroIntervalLpSubmodule a b := by rfl

theorem h3IntervalLpSubmodule_le_h2IntervalLpSubmodule (a b : ℝ) :
    h3IntervalLpSubmodule a b ≤ h2IntervalLpSubmodule a b := fun _ ⟨w, hw, hae⟩ ↦
  ⟨w, (mem_h3IntervalSubmodule_iff.1 hw).isInH2Interval, hae⟩

theorem h2IntervalLpSubmodule_le_h1IntervalLpSubmodule (a b : ℝ) :
    h2IntervalLpSubmodule a b ≤ h1IntervalLpSubmodule a b := fun _ ⟨w, hw, hae⟩ ↦
  ⟨w, mem_h1IntervalSubmodule_iff.2 (mem_h2IntervalSubmodule_iff.1 hw).isInH1Interval, hae⟩

theorem h3IntervalLpSubmodule_le_h1IntervalLpSubmodule (a b : ℝ) :
    h3IntervalLpSubmodule a b ≤ h1IntervalLpSubmodule a b :=
  (h3IntervalLpSubmodule_le_h2IntervalLpSubmodule a b).trans
    (h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b)

theorem h2DirichletLpSubmodule_le_h2IntervalLpSubmodule (a b : ℝ) :
    h2DirichletLpSubmodule a b ≤ h2IntervalLpSubmodule a b := inf_le_left

theorem h2DirichletLpSubmodule_le_h1ZeroIntervalLpSubmodule (a b : ℝ) :
    h2DirichletLpSubmodule a b ≤ h1ZeroIntervalLpSubmodule a b := inf_le_right

theorem h1ZeroIntervalLpSubmodule_le_h1IntervalLpSubmodule (a b : ℝ) :
    h1ZeroIntervalLpSubmodule a b ≤ h1IntervalLpSubmodule a b := fun _ ⟨w, hw, hae⟩ ↦
  ⟨w, mem_h1IntervalSubmodule_iff.2 (mem_h1ZeroIntervalSubmodule_iff.1 hw).isInH1Interval, hae⟩

theorem h2DirichletLpSubmodule_le_h1IntervalLpSubmodule (a b : ℝ) :
    h2DirichletLpSubmodule a b ≤ h1IntervalLpSubmodule a b :=
  (h2DirichletLpSubmodule_le_h1ZeroIntervalLpSubmodule a b).trans
    (h1ZeroIntervalLpSubmodule_le_h1IntervalLpSubmodule a b)

/-- For `a < b`, membership in `h2DirichletLpSubmodule a b` is equivalent to admitting a single
representative `w ∈ H²(a, b; ℂ)` vanishing at both `a` and `b`. -/
theorem mem_h2DirichletLpSubmodule_iff_of_lt (hab : a < b) :
    u ∈ h2DirichletLpSubmodule a b ↔
      ∃ w, IsInH2Interval a b w ∧ w a = 0 ∧ w b = 0 ∧
        (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w := by
  rw [mem_h2DirichletLpSubmodule_iff, mem_h2IntervalLpSubmodule_iff,
    mem_h1ZeroIntervalLpSubmodule_iff]
  constructor
  · rintro ⟨⟨w₂, hw₂, hae₂⟩, ⟨w₀, hw₀, hae₀⟩⟩
    have hEq := eqOn_Icc_of_ae_eq hab hw₂.continuousOn hw₀.isInH1Interval.continuousOn
      (hae₂.symm.trans hae₀)
    exact ⟨w₂, hw₂, (hEq (left_mem_Icc.2 hab.le)).trans hw₀.left_eq_zero,
      (hEq (right_mem_Icc.2 hab.le)).trans hw₀.right_eq_zero, hae₂⟩
  · rintro ⟨w, hw₂, hwa, hwb, hae⟩
    exact ⟨⟨w, hw₂, hae⟩, ⟨w, isInH1ZeroInterval_iff.2 ⟨hw₂.isInH1Interval, hwa, hwb⟩, hae⟩⟩

private lemma exists_isInH2Interval_of_wkp (hab : a < b)
    (q : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ∃ f : ℝ → ℂ, IsInH2Interval a b f ∧
      f =ᵐ[volume.restrict (Ioo a b)] fun x ↦ ((Wkp.value 2 q x : ℝ) : ℂ) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let F : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 q) (projIcc a b hab.le t)
  let G : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab q (projIcc a b hab.le t)
  let H : ℝ → ℝ := W1p.gradient (Wkp.derivW1pL a b 2 q)
  have hFcont : Continuous F :=
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 q)).continuous.comp continuous_projIcc
  have hGcont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab q).continuous.comp continuous_projIcc
  have hFae : (W1p.value (Wkp.lowerOrder 1 q) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] F :=
    W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 q)
  have hGae : (W1p.gradient (Wkp.lowerOrder 1 q) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G :=
    Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab q
  have hFG : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F G 1 := by
    have h0 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (W1p.value (Wkp.lowerOrder 1 q)) (W1p.gradient (Wkp.lowerOrder 1 q)) 1 := by
      simpa using (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 q)).hasWeakLineDerivOn (1 : ℝ)
    exact (h0.congr_ae hFae).congr_ae_deriv hGae
  have hGH : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ G H 1 := by
    have h0 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (W1p.value (Wkp.derivW1pL a b 2 q)) H 1 := by
      simpa [H] using (W1p.hasWeakFDerivOn (Wkp.derivW1pL a b 2 q)).hasWeakLineDerivOn (1 : ℝ)
    rw [Wkp.value_derivW1pL] at h0
    exact h0.congr_ae hGae
  have hHlp : MemLp H 2 (volume.restrict (Ioo a b)) :=
    Lp.memLp (W1p.gradient (Wkp.derivW1pL a b 2 q))
  refine ⟨fun t ↦ (F t : ℂ), ⟨Complex.ofRealCLM.continuous.comp_continuousOn hFcont.continuousOn,
    fun t ↦ (G t : ℂ), hFG.clm_comp Complex.ofRealCLM,
    isInH1Interval_iff.2 ⟨Complex.ofRealCLM.continuous.comp_continuousOn hGcont.continuousOn,
      fun t ↦ (H t : ℂ), hGH.clm_comp Complex.ofRealCLM, Complex.ofRealCLM.comp_memLp' hHlp⟩⟩, ?_⟩
  rw [Wkp.value_lowerOrder_one] at hFae
  filter_upwards [hFae] with x hx
  exact congrArg Complex.ofReal hx.symm

/-- **Exact bridge between `h2IntervalLpSubmodule` and `TauCeti.Wkp`:** for `a < b`,
`u ∈ h2IntervalLpSubmodule a b` if and only if its real and imaginary parts each admit a canonical
real `W^{2,2}(a, b)` class in `TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2`. -/
theorem mem_h2IntervalLpSubmodule_iff_exists_wkp_re_im (hab : a < b) :
    u ∈ h2IntervalLpSubmodule a b ↔
      ∃ u_re u_im : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        (Wkp.value 2 u_re : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ (u x).re) ∧
        (Wkp.value 2 u_im : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ (u x).im) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  rw [mem_h2IntervalLpSubmodule_iff]
  constructor
  · rintro ⟨w, hw, hae⟩
    have hw0 : MemLp w 2 (volume.restrict (Ioo a b)) := isInL2Interval_iff.1 hw.isInL2Interval
    have hw1 : MemLp hw.derivRep 2 (volume.restrict (Ioo a b)) :=
      isInL2Interval_iff.1 hw.isInH1Interval_derivRep.isInL2Interval
    have hw2 : MemLp (deriv hw.derivRep) 2 (volume.restrict (Ioo a b)) :=
      hw.isInH1Interval_derivRep.memLp_deriv
    have hd1 := hw.hasWeakLineDerivOn_derivRep
    have hd2 := hw.isInH1Interval_derivRep.hasWeakLineDerivOn_deriv
    obtain ⟨u_re, hre, -, -⟩ := Wkp.exists_two_of_hasWeakLineDerivOn (p := 2)
      (Complex.reCLM.comp_memLp' hw0) (Complex.reCLM.comp_memLp' hw1)
      (Complex.reCLM.comp_memLp' hw2) (hd1.clm_comp Complex.reCLM) (hd2.clm_comp Complex.reCLM)
    obtain ⟨u_im, him, -, -⟩ := Wkp.exists_two_of_hasWeakLineDerivOn (p := 2)
      (Complex.imCLM.comp_memLp' hw0) (Complex.imCLM.comp_memLp' hw1)
      (Complex.imCLM.comp_memLp' hw2) (hd1.clm_comp Complex.imCLM) (hd2.clm_comp Complex.imCLM)
    refine ⟨u_re, u_im, ?_, ?_⟩
    · filter_upwards [hre, hae] with x hx1 hx2
      exact hx1.trans (congrArg Complex.re hx2.symm)
    · filter_upwards [him, hae] with x hx1 hx2
      exact hx1.trans (congrArg Complex.im hx2.symm)
  · rintro ⟨u_re, u_im, hre, him⟩
    obtain ⟨f_re, hfre, hae_re⟩ := exists_isInH2Interval_of_wkp hab u_re
    obtain ⟨f_im, hfim, hae_im⟩ := exists_isInH2Interval_of_wkp hab u_im
    refine ⟨f_re + Complex.I • f_im, hfre.add (hfim.const_smul Complex.I), ?_⟩
    filter_upwards [hae_re, hae_im, hre, him] with x hx1 hx2 hx3 hx4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1, hx2, hx3, hx4]
    rw [mul_comm Complex.I, Complex.re_add_im]

private def h1WeakDerivLpAux (z : ↥(h1IntervalLpSubmodule a b)) :
    Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (Classical.choose_spec (mem_h1IntervalLpSubmodule_iff.1 z.property)).1.memLp_deriv.toLp
    (deriv (Classical.choose (mem_h1IntervalLpSubmodule_iff.1 z.property)))

private lemma coeFn_h1WeakDerivLpAux (z : ↥(h1IntervalLpSubmodule a b))
    (hw : IsInH1Interval a b w) (hae : (z.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w) :
    (h1WeakDerivLpAux z : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] deriv w := by
  let h := mem_h1IntervalLpSubmodule_iff.1 z.property
  have hw₀ : IsInH1Interval a b (Classical.choose h) := (Classical.choose_spec h).1
  have hae₀ : (z.val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] Classical.choose h :=
    (Classical.choose_spec h).2
  exact hw₀.memLp_deriv.coeFn_toLp.trans
    (hw.ae_eq_deriv (hw₀.hasWeakLineDerivOn_deriv.congr_ae (hae₀.symm.trans hae)))

/-- The `ℂ`-linear first weak derivative operator on `h1IntervalLpSubmodule a b`. -/
def h1WeakDerivLp (a b : ℝ) :
    ↥(h1IntervalLpSubmodule a b) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) where
  toFun := h1WeakDerivLpAux
  map_add' u₁ u₂ := by
    obtain ⟨w₁, hw₁, hae₁⟩ := mem_h1IntervalLpSubmodule_iff.1 u₁.property
    obtain ⟨w₂, hw₂, hae₂⟩ := mem_h1IntervalLpSubmodule_iff.1 u₂.property
    have hsum : ((u₁ + u₂).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w₁ + w₂ :=
      (Lp.coeFn_add u₁.val u₂.val).trans (hae₁.add hae₂)
    have hwd := (hw₁.add hw₂).ae_eq_deriv
      (hw₁.hasWeakLineDerivOn_deriv.add hw₂.hasWeakLineDerivOn_deriv)
    apply Lp.ext
    filter_upwards [coeFn_h1WeakDerivLpAux (u₁ + u₂) (hw₁.add hw₂) hsum, hwd,
      Lp.coeFn_add (h1WeakDerivLpAux u₁) (h1WeakDerivLpAux u₂),
      coeFn_h1WeakDerivLpAux u₁ hw₁ hae₁, coeFn_h1WeakDerivLpAux u₂ hw₂ hae₂]
      with x hx hxwd hxadd hx1 hx2
    rw [hx, ← hxwd, hxadd, Pi.add_apply, Pi.add_apply, hx1, hx2]
  map_smul' c z := by
    obtain ⟨w, hw, hae⟩ := mem_h1IntervalLpSubmodule_iff.1 z.property
    have hsm : ((c • z).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] c • w :=
      (Lp.coeFn_smul c z.val).trans (hae.const_smul c)
    have hwd := (hw.const_smul c).ae_eq_deriv (hw.hasWeakLineDerivOn_deriv.clm_comp (mulLeftCLM c))
    apply Lp.ext
    filter_upwards [coeFn_h1WeakDerivLpAux (c • z) (hw.const_smul c) hsm, hwd,
      Lp.coeFn_smul c (h1WeakDerivLpAux z), coeFn_h1WeakDerivLpAux z hw hae]
      with x hx hxwd hxsm hx1
    rw [RingHom.id_apply, hx, ← hxwd, hxsm]
    simp only [mulLeftCLM, ContinuousLinearMap.mul_apply', Pi.smul_apply, smul_eq_mul, hx1]

theorem h1WeakDerivLp_def (a b : ℝ) (z : ↥(h1IntervalLpSubmodule a b)) :
    h1WeakDerivLp a b z =
      (Classical.choose_spec (mem_h1IntervalLpSubmodule_iff.1 z.property)).1.memLp_deriv.toLp
        (deriv (Classical.choose (mem_h1IntervalLpSubmodule_iff.1 z.property))) := by rfl

/-- Almost-everywhere specification of `h1WeakDerivLp` against any `H¹(a, b; ℂ)` representative. -/
theorem coeFn_h1WeakDerivLp (hu : u ∈ h1IntervalLpSubmodule a b) (hw : IsInH1Interval a b w)
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w) :
    (h1WeakDerivLp a b ⟨u, hu⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] deriv w :=
  coeFn_h1WeakDerivLpAux ⟨u, hu⟩ hw hae

/-- For `u ∈ h2IntervalLpSubmodule a b` represented by `w ∈ H²(a, b; ℂ)`, `h1WeakDerivLp` agrees
almost everywhere on `Ioo a b` with `hw.derivRep`. -/
theorem coeFn_h1WeakDerivLp_derivRep (hu : u ∈ h1IntervalLpSubmodule a b)
    (hw : IsInH2Interval a b w) (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w) :
    (h1WeakDerivLp a b ⟨u, hu⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] hw.derivRep :=
  (coeFn_h1WeakDerivLp hu hw.isInH1Interval hae).trans hw.derivRep_ae_eq_deriv.symm

/-- For every `u ∈ h2IntervalLpSubmodule a b`, its weak first derivative `h1WeakDerivLp` belongs
to `h1IntervalLpSubmodule a b`. -/
theorem h1WeakDerivLp_mem_h1IntervalLpSubmodule (hu : u ∈ h2IntervalLpSubmodule a b) :
    h1WeakDerivLp a b ⟨u, h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b hu⟩ ∈
      h1IntervalLpSubmodule a b := by
  obtain ⟨w, hw, hae⟩ := mem_h2IntervalLpSubmodule_iff.1 hu
  exact mem_h1IntervalLpSubmodule_iff.2 ⟨hw.derivRep, hw.isInH1Interval_derivRep,
    coeFn_h1WeakDerivLp_derivRep (h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b hu) hw hae⟩

/-- The `ℂ`-linear second weak derivative operator on `h2IntervalLpSubmodule a b`, defined as the
iterated weak derivative via `h1WeakDerivLp`. -/
def h2SecondDerivLp (a b : ℝ) :
    ↥(h2IntervalLpSubmodule a b) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (h1WeakDerivLp a b).comp <| LinearMap.codRestrict (h1IntervalLpSubmodule a b)
    ((h1WeakDerivLp a b).comp
      (Submodule.inclusion (h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b)))
    fun z ↦ h1WeakDerivLp_mem_h1IntervalLpSubmodule z.property

theorem h2SecondDerivLp_def (a b : ℝ) (z : ↥(h2IntervalLpSubmodule a b)) :
    h2SecondDerivLp a b z = h1WeakDerivLp a b
      ⟨h1WeakDerivLp a b ⟨z.val, h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b z.property⟩,
        h1WeakDerivLp_mem_h1IntervalLpSubmodule z.property⟩ := by rfl

/-- Almost-everywhere specification of `h2SecondDerivLp` against any `H²(a, b; ℂ)` representative:
`h2SecondDerivLp a b ⟨u, hu⟩` agrees almost everywhere on `Ioo a b` with `deriv hw.derivRep`. -/
theorem coeFn_h2SecondDerivLp (hu : u ∈ h2IntervalLpSubmodule a b) (hw : IsInH2Interval a b w)
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w) :
    (h2SecondDerivLp a b ⟨u, hu⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] deriv hw.derivRep :=
  coeFn_h1WeakDerivLp (h1WeakDerivLp_mem_h1IntervalLpSubmodule hu) hw.isInH1Interval_derivRep
    (coeFn_h1WeakDerivLp_derivRep (h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b hu) hw hae)

/-! ### Sesquilinear Integration by Parts on `Lp ℂ 2 (volume.restrict (Ioo a b))` -/

private lemma inner_lp_eq_l2IntervalPairing (hab : a ≤ b) {w_u w_v : ℝ → ℂ}
    (hu : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w_u)
    (hv : (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] w_v) :
    ⟪u, v⟫_ℂ = l2IntervalPairing a b w_v w_u := by
  rw [L2.inner_def, l2IntervalPairing_apply, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hxu hxv
  rw [hxu, hxv, RCLike.inner_apply, Complex.star_def]

/-- **Second-order sesquilinear integration by parts (right slot):** for `a ≤ b`,
`u ∈ h2IntervalLpSubmodule a b`, and `v ∈ h1ZeroIntervalLpSubmodule a b`,
`⟪v, u''⟫_ℂ = -⟪v', u'⟫_ℂ`. -/
theorem inner_h2SecondDerivLp_right (hab : a ≤ b)
    (hu : u ∈ h2IntervalLpSubmodule a b) (hv : v ∈ h1ZeroIntervalLpSubmodule a b) :
    ⟪v, h2SecondDerivLp a b ⟨u, hu⟩⟫_ℂ =
      -⟪h1WeakDerivLp a b ⟨v, h1ZeroIntervalLpSubmodule_le_h1IntervalLpSubmodule a b hv⟩,
        h1WeakDerivLp a b ⟨u, h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b hu⟩⟫_ℂ := by
  obtain ⟨w_u, hw_u, hae_u⟩ := mem_h2IntervalLpSubmodule_iff.1 hu
  obtain ⟨w_v, hw_v, hae_v⟩ := mem_h1ZeroIntervalLpSubmodule_iff.1 hv
  have hu' := coeFn_h1WeakDerivLp_derivRep
    (h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b hu) hw_u hae_u
  have hv' := coeFn_h1WeakDerivLp
    (h1ZeroIntervalLpSubmodule_le_h1IntervalLpSubmodule a b hv) hw_v.isInH1Interval hae_v
  have hu'' := coeFn_h2SecondDerivLp hu hw_u hae_u
  rw [inner_lp_eq_l2IntervalPairing hab hae_v hu'', inner_lp_eq_l2IntervalPairing hab hv' hu']
  exact l2IntervalPairing_deriv_of_h1Zero hab hw_u.isInH1Interval_derivRep hw_v

/-- **Second-order sesquilinear integration by parts (left slot):** for `a ≤ b`,
`u ∈ h2IntervalLpSubmodule a b`, and `v ∈ h1ZeroIntervalLpSubmodule a b`,
`⟪u'', v⟫_ℂ = -⟪u', v'⟫_ℂ`. -/
theorem inner_h2SecondDerivLp_left (hab : a ≤ b)
    (hu : u ∈ h2IntervalLpSubmodule a b) (hv : v ∈ h1ZeroIntervalLpSubmodule a b) :
    ⟪h2SecondDerivLp a b ⟨u, hu⟩, v⟫_ℂ =
      -⟪h1WeakDerivLp a b ⟨u, h2IntervalLpSubmodule_le_h1IntervalLpSubmodule a b hu⟩,
        h1WeakDerivLp a b ⟨v, h1ZeroIntervalLpSubmodule_le_h1IntervalLpSubmodule a b hv⟩⟫_ℂ := by
  rw [← inner_conj_symm, inner_h2SecondDerivLp_right hab hu hv, map_neg, inner_conj_symm]

/-- **Dirichlet Laplacian energy identity:** for `a ≤ b` and `u ∈ h2DirichletLpSubmodule a b`,
`⟪u, -u''⟫_ℂ = (‖u'‖ ^ 2 : ℂ)`. -/
theorem inner_neg_h2SecondDerivLp_self (hab : a ≤ b) (hu : u ∈ h2DirichletLpSubmodule a b) :
    ⟪u, -h2SecondDerivLp a b ⟨u, h2DirichletLpSubmodule_le_h2IntervalLpSubmodule a b hu⟩⟫_ℂ =
      ((‖h1WeakDerivLp a b ⟨u, h2DirichletLpSubmodule_le_h1IntervalLpSubmodule a b hu⟩‖ ^ 2 : ℝ) :
        ℂ) := by
  rw [inner_neg_right, inner_h2SecondDerivLp_right hab
    (h2DirichletLpSubmodule_le_h2IntervalLpSubmodule a b hu)
    (h2DirichletLpSubmodule_le_h1ZeroIntervalLpSubmodule a b hu), neg_neg,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- **Formal symmetry of `-d²/dx²` on `h2DirichletLpSubmodule a b`:** for `a ≤ b` and
`u, v ∈ h2DirichletLpSubmodule a b`, `⟪-u'', v⟫_ℂ = ⟪u, -v''⟫_ℂ`. -/
theorem inner_neg_h2SecondDerivLp_symm (hab : a ≤ b)
    (hu : u ∈ h2DirichletLpSubmodule a b) (hv : v ∈ h2DirichletLpSubmodule a b) :
    ⟪-h2SecondDerivLp a b ⟨u, h2DirichletLpSubmodule_le_h2IntervalLpSubmodule a b hu⟩, v⟫_ℂ =
      ⟪u, -h2SecondDerivLp a b ⟨v, h2DirichletLpSubmodule_le_h2IntervalLpSubmodule a b hv⟩⟫_ℂ := by
  rw [inner_neg_left, inner_neg_right, inner_h2SecondDerivLp_left hab
    (h2DirichletLpSubmodule_le_h2IntervalLpSubmodule a b hu)
    (h2DirichletLpSubmodule_le_h1ZeroIntervalLpSubmodule a b hv),
    inner_h2SecondDerivLp_right hab
    (h2DirichletLpSubmodule_le_h2IntervalLpSubmodule a b hv)
    (h2DirichletLpSubmodule_le_h1ZeroIntervalLpSubmodule a b hu)]

end LpSubmodulesAndOperators

/-! ### Section 3: Concrete Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

/-- The parabolic arch `intervalArch a b` (`x ↦ (((x - a) * (b - x) : ℝ) : ℂ)`) belongs to
`H³(a, b; ℂ)`. -/
theorem isInH3Interval_intervalArch (a b : ℝ) : IsInH3Interval a b (intervalArch a b) := by
  refine isInH3Interval_of_contDiff ?_
  rw [show intervalArch a b = fun x : ℝ ↦ (((x - a) * (b - x) : ℝ) : ℂ) from
    funext (intervalArch_apply a b)]
  exact Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ 3 fun x : ℝ ↦ (x - a) * (b - x) by fun_prop)

theorem isInH2Interval_intervalArch (a b : ℝ) : IsInH2Interval a b (intervalArch a b) :=
  (isInH3Interval_intervalArch a b).isInH2Interval

theorem memLp_intervalArch (a b : ℝ) :
    MemLp (intervalArch a b) 2 (volume.restrict (Ioo a b)) :=
  isInL2Interval_iff.1 (isInH2Interval_intervalArch a b).isInL2Interval

theorem toLp_intervalArch_mem_h3IntervalLpSubmodule (a b : ℝ) :
    (memLp_intervalArch a b).toLp (intervalArch a b) ∈ h3IntervalLpSubmodule a b :=
  mem_h3IntervalLpSubmodule_iff.2
    ⟨intervalArch a b, isInH3Interval_intervalArch a b, (memLp_intervalArch a b).coeFn_toLp⟩

/-- The `Lp` class of `intervalArch a b` belongs to `h2DirichletLpSubmodule a b`. -/
theorem toLp_intervalArch_mem_h2DirichletLpSubmodule (a b : ℝ) :
    (memLp_intervalArch a b).toLp (intervalArch a b) ∈ h2DirichletLpSubmodule a b :=
  ⟨mem_h2IntervalLpSubmodule_iff.2
      ⟨intervalArch a b, isInH2Interval_intervalArch a b, (memLp_intervalArch a b).coeFn_toLp⟩,
    mem_h1ZeroIntervalLpSubmodule_iff.2
      ⟨intervalArch a b, isInH1ZeroInterval_intervalArch a b, (memLp_intervalArch a b).coeFn_toLp⟩⟩

/-- When `a < b`, the `Lp` class of `intervalArch a b` is nonzero. -/
theorem toLp_intervalArch_ne_zero {a b : ℝ} (hab : a < b) :
    (memLp_intervalArch a b).toLp (intervalArch a b) ≠ 0 := by
  intro hzero
  have hae : intervalArch a b =ᵐ[volume.restrict (Ioo a b)] (fun _ ↦ (0 : ℂ)) :=
    (memLp_intervalArch a b).coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero ℂ 2 _)
  have hEq := eqOn_Icc_of_ae_eq hab (isInH2Interval_intervalArch a b).continuousOn
    continuousOn_const hae
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hval := congrArg Complex.re (hEq hmid)
  simp only [intervalArch_apply, Complex.ofReal_re, Complex.zero_re] at hval
  have hpos : 0 < ((a + b) / 2 - a) * (b - (a + b) / 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- Symmetric piecewise-linear tent function `x ↦ ((max (1 / 2 - |x - 1 / 2|) 0 : ℝ) : ℂ)` on
`[0, 1]`, witnessing `H₀¹(0, 1; ℂ) \ H²(0, 1; ℂ)`. -/
def unitTent (x : ℝ) : ℂ := ((max (1 / 2 - |x - 1 / 2|) 0 : ℝ) : ℂ)

theorem unitTent_def (x : ℝ) : unitTent x = ((max (1 / 2 - |x - 1 / 2|) 0 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem unitTent_apply (x : ℝ) :
    unitTent x = ((max (1 / 2 - |x - 1 / 2|) 0 : ℝ) : ℂ) := by rfl

private lemma unitTent_eq_of_mem_left {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    unitTent x = (x : ℂ) := by
  rw [unitTent_apply, abs_of_neg (by linarith [hx.2] : x - 1 / 2 < 0)]
  congr 1; rw [show 1 / 2 - -(x - 1 / 2) = x by ring, max_eq_left hx.1.le]

private lemma unitTent_eq_of_mem_right {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    unitTent x = ((1 - x : ℝ) : ℂ) := by
  rw [unitTent_apply, abs_of_pos (by linarith [hx.1] : 0 < x - 1 / 2)]
  congr 1; rw [show 1 / 2 - (x - 1 / 2) = 1 - x by ring, max_eq_left (by linarith [hx.2])]

/-- `MeasureTheory.unitTent` belongs to `H₀¹(0, 1; ℂ)`. -/
theorem isInH1ZeroInterval_unitTent : IsInH1ZeroInterval 0 1 unitTent := by
  have hcont : Continuous unitTent := by unfold unitTent; fun_prop
  let g : ℝ → ℂ := fun t ↦ if t < 1 / 2 then 1 else -1
  have hglp : MemLp g 2 (volume.restrict (Ioo 0 1)) := by
    have hm : Measurable g := .ite measurableSet_Iio measurable_const measurable_const
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    have hnorm : (fun y ↦ ‖g y‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      dsimp only [g]; split_ifs <;> simp
    rw [hnorm]; exact integrableOn_const measure_Ioo_lt_top.ne
  refine isInH1ZeroInterval_iff.2 ⟨isInH1Interval_of_hasDerivAt_off_countable (s := {(1 / 2 : ℝ)})
    hcont.continuousOn (countable_singleton _) (fun t ht ↦ ?_) hglp,
    by norm_num [unitTent_apply], by norm_num [unitTent_apply]⟩
  rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 ht.2) with hlt | hgt
  · have hEq : unitTent =ᶠ[𝓝 t] fun s : ℝ ↦ (s : ℂ) :=
      eventuallyEq_of_mem (Ioo_mem_nhds ht.1.1 hlt) fun s hs ↦ unitTent_eq_of_mem_left hs
    have hgt_eq : g t = (1 : ℝ) := by
      dsimp only [g]; rw [ite_eq_left_iff.2 fun h ↦ (h hlt).elim, Complex.ofReal_one]
    rw [hgt_eq]
    exact (hasDerivAt_ofReal_comp (hasDerivAt_id t)).congr_of_eventuallyEq hEq
  · have hEq : unitTent =ᶠ[𝓝 t] fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) :=
      eventuallyEq_of_mem (Ioo_mem_nhds hgt ht.1.2) fun s hs ↦ unitTent_eq_of_mem_right hs
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hgt_eq : g t = ((-1 : ℝ) : ℂ) := by
      dsimp only [g]
      rw [ite_eq_right_iff.2 fun h ↦ (not_lt.2 hgt.le h).elim, Complex.ofReal_neg,
        Complex.ofReal_one]
    rw [hgt_eq]; exact (hasDerivAt_ofReal_comp hd).congr_of_eventuallyEq hEq

theorem memLp_unitTent : MemLp unitTent 2 (volume.restrict (Ioo 0 1)) :=
  isInL2Interval_iff.1 isInH1ZeroInterval_unitTent.isInH1Interval.isInL2Interval

/-- The `Lp` class of `MeasureTheory.unitTent` belongs to `h1ZeroIntervalLpSubmodule 0 1`. -/
theorem toLp_unitTent_mem_h1ZeroIntervalLpSubmodule :
    memLp_unitTent.toLp unitTent ∈ h1ZeroIntervalLpSubmodule 0 1 :=
  mem_h1ZeroIntervalLpSubmodule_iff.2
    ⟨unitTent, isInH1ZeroInterval_unitTent, memLp_unitTent.coeFn_toLp⟩

/-- **Sharpness witness in `Lp`:** the `Lp` class of `MeasureTheory.unitTent` does not belong to
`h2IntervalLpSubmodule 0 1` because its derivative jumps from `1` to `-1` across `1 / 2`. -/
theorem not_toLp_unitTent_mem_h2IntervalLpSubmodule :
    memLp_unitTent.toLp unitTent ∉ h2IntervalLpSubmodule 0 1 := by
  intro hmem
  obtain ⟨w, hw, hae⟩ := mem_h2IntervalLpSubmodule_iff.1 hmem
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hEq : EqOn w unitTent (Icc 0 1) := eqOn_Icc_of_ae_eq hab hw.continuousOn
    isInH1ZeroInterval_unitTent.isInH1Interval.continuousOn
    (hae.symm.trans memLp_unitTent.coeFn_toLp)
  have hcont := (hw.continuousOn_derivRep.mono Ioo_subset_Icc_self).continuousAt
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  have hL : Tendsto hw.derivRep (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 : ℂ)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      refine ((hw.hasDerivAt hab ⟨hx.1, hx.2.trans (by norm_num)⟩).unique ?_).symm
      simpa using (hasDerivAt_ofReal_comp (hasDerivAt_id x)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦
          (hEq (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans (by norm_num)⟩)).trans
            (unitTent_eq_of_mem_left hs))
  have hR : Tendsto hw.derivRep (𝓝[>] (1 / 2 : ℝ)) (𝓝 (-1 : ℂ)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      refine ((hw.hasDerivAt hab ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩).unique ?_).symm
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using (hasDerivAt_ofReal_comp hd).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦
          (hEq (Ioo_subset_Icc_self ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hs.1, hs.2⟩)).trans
            (unitTent_eq_of_mem_right hs))
  have h1 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hL
  have h2 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hR
  have hcontra := congrArg Complex.re (h1.symm.trans h2)
  norm_num at hcontra

/-- **Sharpness witness:** `MeasureTheory.unitTent` does not belong to `H²(0, 1; ℂ)`. -/
theorem not_isInH2Interval_unitTent : ¬ IsInH2Interval 0 1 unitTent := fun hw ↦
  not_toLp_unitTent_mem_h2IntervalLpSubmodule
    (mem_h2IntervalLpSubmodule_iff.2 ⟨unitTent, hw, memLp_unitTent.coeFn_toLp⟩)

end Witnesses

end MeasureTheory

end
