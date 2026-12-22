module

public import PaperLib.Analysis.Sobolev.IntervalWeakDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Sobolev.OneEndpointWirtinger
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Clamped Second-Order Sobolev Subspaces and Cantilever Fourth-Order Operators on `(a, b)`

This module develops the one-dimensional Euler--Bernoulli cantilever Sobolev spaces and operators
on bounded open intervals `(a, b)` (`a < b`):

1. **Left-clamped subspace `W^{2,p}_cl(a, b)` (`1 ≤ p ≤ ∞`) and Taylor representations**:
   closedness and completeness of
   `Sobolev.clampedW2pSubmodule hab p = {u ∈ W^{2,p}(a, b) : u(a) = u'(a) = 0}`, together with
   exact first-derivative and Taylor integral representations
   `u'(x) = ∫_a^x u''(s) ds` and `u(x) = ∫_a^x (x - s) u''(s) ds` on `[a, b]`.
2. **Hilbert clamped space `H^2_cl(a, b)`, cantilever inequalities, and Volterra isomorphism**:
   the `p = 2` specialization `Sobolev.clampedH2Submodule hab = clampedW2pSubmodule hab 2`,
   sharp Cauchy--Schwarz pointwise and `L²` cantilever trace and Poincaré bounds with quadratic
   sharpness and constant non-clamped counterexample, iterated one-endpoint Wirtinger coercivity
   (`Sobolev.norm_sq_le_clampedH2`), and the continuous linear isomorphism
   `Sobolev.clampedH2EquivLp hab : clampedH2Submodule hab ≃L[ℝ] L^2(a, b)` inverted by the double
   Volterra integral operator (`Sobolev.norm_clampedH2EquivLp_symm_le`).
3. **Twice-iterated Sobolev IBP, cantilever fourth-order domain `H^4_cant(a, b)`, and density**:
   general twice-iterated Sobolev integration by parts on `(a, b)`
   (`Sobolev.integral_secondDeriv_mul_intervalRepresentativeL_eq`), closedness and completeness of
   `Sobolev.cantileverH4Submodule hab = {u ∈ H^4(a, b) : u(a) = u'(a) = u''(b) = u'''(b) = 0}`,
   injective embedding `Sobolev.cantileverToClampedH2L hab`, fourth-order integration by parts
   `⟨D⁴ u, v⟩_{L²} = ⟨D² u, D² v⟩_{L²}` (`Sobolev.inner_fourthDerivLp_eq`), symmetry and
   nonnegativity (`Sobolev.inner_fourthDerivLp_symm`, `Sobolev.inner_fourthDerivLp_self`), density
   of `H^4_cant(a, b)` in `H^2_cl(a, b)` (`Sobolev.denseRange_cantileverToClampedH2L`), and the
   uniform-load quartic cantilever deflection profile (`Sobolev.exists_cantilever_quartic`).

## Main declarations

* `Sobolev.clampedW2pSubmodule`, `Sobolev.mem_clampedW2pSubmodule_iff`,
  `Sobolev.isClosed_clampedW2pSubmodule`,
  `Sobolev.derivIntervalRepresentativeL_eq_integral_of_mem_clampedW2p`,
  `Sobolev.intervalRepresentativeL_eq_taylor_integral_of_mem_clampedW2p`.
* `Sobolev.clampedH2Submodule`, `Sobolev.mem_clampedH2Submodule_iff`,
  `Sobolev.isClosed_clampedH2Submodule`, `Sobolev.sq_derivIntervalRepresentativeL_le_clampedH2`,
  `Sobolev.sq_derivIntervalRepresentativeL_right_le_clampedH2`,
  `Sobolev.integral_sq_gradient_le_clampedH2`,
  `Sobolev.sq_intervalRepresentativeL_le_clampedH2`,
  `Sobolev.sq_intervalRepresentativeL_right_le_clampedH2`,
  `Sobolev.integral_sq_value_le_clampedH2`, `Sobolev.exists_mem_clampedH2_sq_sub`,
  `Sobolev.exists_not_mem_clampedH2_violating_poincare`, `Sobolev.norm_sq_le_clampedH2`,
  `Sobolev.clampedSecondDerivL`, `Sobolev.clampedLpToH2L`, `Sobolev.clampedLpToH2L_apply`,
  `Sobolev.clampedH2EquivLp`, `Sobolev.norm_clampedH2EquivLp_symm_le`.
* `Sobolev.integral_secondDeriv_mul_intervalRepresentativeL_eq`,
  `Sobolev.cantileverH4Submodule`, `Sobolev.mem_cantileverH4Submodule_iff`,
  `Sobolev.isClosed_cantileverH4Submodule`, `Sobolev.cantileverToClampedH2L`,
  `Sobolev.cantileverToClampedH2L_injective`, `Sobolev.inner_fourthDerivLp_eq`,
  `Sobolev.integral_fourthDerivLp_mul_eq`, `Sobolev.inner_fourthDerivLp_symm`,
  `Sobolev.inner_fourthDerivLp_self`, `Sobolev.denseRange_cantileverToClampedH2L`,
  `Sobolev.exists_cantilever_quartic`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`).
* G. Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017
  (DOI: `10.1090/gsm/181`).
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983 (DOI: `10.1007/978-1-4612-5561-1`).
* Julia Kalosha, Yevgeniia Yevgenieva, Alexander Zuyev, *Partial Stabilization of an Orbiting
  Satellite Model with a Flexible Attachment*, arXiv:2311.09691 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

namespace Sobolev

open TauCeti

local instance instIsFiniteMeasureRestrictIooCantilever (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab]

/-! ### Section 1: Clamped second-order subspaces `W^{2,p}_cl(a, b)` and `H^2_cl(a, b)` -/

section ClampedW2p

variable {a b : ℝ}

/-- Left-clamped second-order Sobolev subspace
`W^{2,p}_cl(a, b) = {u ∈ W^{2,p}(a, b) : u(a) = u'(a) = 0}` for `1 ≤ p ≤ ∞`. -/
def clampedW2pSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :=
  (traceLeft0L hab).ker ⊓ (traceLeft1L hab).ker

/-- Membership characterization for `clampedW2pSubmodule hab p`: `u ∈ W^{2,p}_cl(a, b)` iff both
left endpoint traces `traceLeft0L hab u` and `traceLeft1L hab u` vanish. -/
theorem mem_clampedW2pSubmodule_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} :
    u ∈ clampedW2pSubmodule hab p ↔ traceLeft0L hab u = 0 ∧ traceLeft1L hab u = 0 := by
  change u ∈ (traceLeft0L hab).ker ⊓ (traceLeft1L hab).ker ↔ _
  simp [Submodule.mem_inf, LinearMap.mem_ker]

/-- `W^{2,p}_cl(a, b)` is a closed linear subspace of `W^{2,p}(a, b)`. -/
theorem isClosed_clampedW2pSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (clampedW2pSubmodule hab p : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2)) :=
  IsClosed.inter (traceLeft0L hab).isClosed_ker (traceLeft1L hab).isClosed_ker

/-- `CompleteSpace` instance on `clampedW2pSubmodule hab p` induced by closedness in
`W^{2,p}(a, b)`. -/
instance instCompleteSpace_clampedW2pSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (clampedW2pSubmodule hab p) :=
  (isClosed_clampedW2pSubmodule hab p).completeSpace_coe

/-- **First-derivative integral representation on `W^{2,p}_cl(a, b)`:** for `u` clamped at `a`
and `x ∈ [a, b]`, `u'(x) = ∫ s in a..x, D²_{L^p} u(s)`. -/
theorem derivIntervalRepresentativeL_eq_integral_of_mem_clampedW2p
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hu : u ∈ clampedW2pSubmodule hab p)
    (x : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab u x =
      ∫ s in a..x.val, Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s := by
  obtain ⟨_, hu1⟩ := mem_clampedW2pSubmodule_iff.mp hu
  rw [traceLeft1L_apply] at hu1
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.derivW1pL a b p u)
    ⟨a, left_mem_Icc.2 hab.le⟩ x
  rw [Wkp.derivIntervalRepresentativeL_def] at hu1 ⊢
  rw [hu1, sub_zero] at hftc
  rw [iteratedLineDerivZeroL_two_eq_gradient]
  exact hftc.symm

/-- **Taylor integral representation on `W^{2,p}_cl(a, b)` (`1 ≤ p ≤ ∞`):** for every
`u ∈ clampedW2pSubmodule hab p` and `x ∈ [a, b]`, `u(x) = ∫ s in a..x, (x - s) * D²_{L^p} u(s)`. -/
theorem intervalRepresentativeL_eq_taylor_integral_of_mem_clampedW2p
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hu : u ∈ clampedW2pSubmodule hab p)
    (x : Icc a b) :
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x =
      ∫ s in a..x.val, (x.val - s) * Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s := by
  obtain ⟨hu0, hu1⟩ := mem_clampedW2pSubmodule_iff.mp hu
  rw [traceLeft0L_apply] at hu0
  rw [traceLeft1L_apply] at hu1
  rw [iteratedLineDerivZeroL_two_eq_gradient]
  rcases eq_or_lt_of_le x.property.1 with hxa | hax
  · have hxEq : x = ⟨a, left_mem_Icc.2 hab.le⟩ := Subtype.ext hxa.symm
    rw [hxEq, hu0]; simp
  · set G : ℝ → ℝ := fun s ↦
      W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b p u) (projIcc a b hab.le s)
    have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ x.val - s) a x.val :=
      (LipschitzWith.const x.val).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hG_ac : AbsolutelyContinuousOnInterval G a x.val :=
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab
        (Wkp.derivW1pL a b p u)).mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc x.property))
    have hφ_der : ∀ᵐ s, s ∈ uIoc a x.val → HasDerivAt (fun r ↦ x.val - r) (-1) s :=
      Eventually.of_forall fun s _ ↦ by simpa using (hasDerivAt_id' s).const_sub x.val
    have hG_der : ∀ᵐ s, s ∈ uIoc a x.val →
        HasDerivAt G (W1p.gradient (Wkp.derivW1pL a b p u) s) s := by
      filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b p u)]
        with s hs hsI
      rw [uIoc_of_le hax.le] at hsI
      exact hs (by rw [uIoc_of_le hab.le]; exact ⟨hsI.1, hsI.2.trans x.property.2⟩)
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hφ_ac hG_ac hφ_der hG_der
    have hGa : G a = 0 := by
      rw [Wkp.derivIntervalRepresentativeL_def] at hu1
      simpa only [G, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] using hu1
    rw [sub_self, zero_mul, hGa, mul_zero, sub_zero, zero_sub] at hibp
    have hcongr : ∫ s in a..x.val, G s =
        ∫ s in a..x.val, (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) s :=
      intervalIntegral_congr_ae_Ioo hax.le <|
        ((Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u).symm.filter_mono
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right x.property.2) le_rfl))).mono
          fun s hs ↦ by
            dsimp only [G] at hs ⊢
            rwa [Wkp.derivIntervalRepresentativeL_def] at hs
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.firstOrder 1 u)
      ⟨a, left_mem_Icc.2 hab.le⟩ x
    rw [Wkp.firstOrder_one u, hu0, sub_zero] at hftc
    have hneg : -∫ s in a..x.val, (-1 : ℝ) * G s = ∫ s in a..x.val, G s := by simp [neg_mul]
    rw [hibp, hneg, hcongr, hftc]

end ClampedW2p

section ClampedH2

variable {a b : ℝ}

/-- Left-clamped Sobolev subspace `H^2_cl(a, b) = {u ∈ H^2(a, b) : u(a) = u'(a) = 0}`. -/
@[expose] def clampedH2Submodule (hab : a < b) :
    Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :=
  clampedW2pSubmodule hab 2

/-- Membership characterization for `clampedH2Submodule hab`: `u ∈ H^2_cl(a, b)` iff both left
endpoint traces `traceLeft0L hab u` and `traceLeft1L hab u` vanish. -/
theorem mem_clampedH2Submodule_iff {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} :
    u ∈ clampedH2Submodule hab ↔ traceLeft0L hab u = 0 ∧ traceLeft1L hab u = 0 :=
  mem_clampedW2pSubmodule_iff

/-- Left endpoint value trace vanishes for every element of `clampedH2Submodule hab`. -/
theorem clampedH2Submodule.traceLeft0_eq_zero {hab : a < b} (u : clampedH2Submodule hab) :
    traceLeft0L hab u.val = 0 :=
  (mem_clampedH2Submodule_iff.mp u.property).1

/-- Left endpoint first-derivative trace vanishes for every element of `clampedH2Submodule hab`. -/
theorem clampedH2Submodule.traceLeft1_eq_zero {hab : a < b} (u : clampedH2Submodule hab) :
    traceLeft1L hab u.val = 0 :=
  (mem_clampedH2Submodule_iff.mp u.property).2

/-- `H^2_cl(a, b)` is a closed linear subspace of `H^2(a, b)`, hence a complete Banach space. -/
theorem isClosed_clampedH2Submodule (hab : a < b) :
    IsClosed (clampedH2Submodule hab : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)) :=
  isClosed_clampedW2pSubmodule hab 2

/-- `CompleteSpace` instance on `clampedH2Submodule hab` induced by closedness in `H^2(a, b)`. -/
instance instCompleteSpace_clampedH2Submodule (hab : a < b) :
    CompleteSpace (clampedH2Submodule hab) :=
  instCompleteSpace_clampedW2pSubmodule hab 2

private lemma sq_intervalIntegral_mul_le_of_lp_two (hab : a < b) {y : ℝ} (hy : y ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (∫ s in a..y, φ s * g s) ^ 2 ≤ (∫ s in a..y, (φ s) ^ 2) * ∫ s in a..b, (g s) ^ 2 := by
  have hsub : uIcc a y ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hy)
  have hφ2 : IntervalIntegrable (fun s ↦ (φ s) ^ 2) volume a y := (hφ.pow 2).intervalIntegrable a y
  have hg1 : IntervalIntegrable (g : ℝ → ℝ) volume a y :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp g).integrable Fact.out)).mono_set hsub
  have hφg : IntervalIntegrable (fun s ↦ φ s * g s) volume a y :=
    hg1.continuousOn_mul hφ.continuousOn
  have hg2_ab : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (Lp.memLp g).integrable_sq
  have hg2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume a y := hg2_ab.mono_set hsub
  set A := ∫ s in a..y, (φ s) ^ 2
  set B := ∫ s in a..y, φ s * g s
  set C := ∫ s in a..y, (g s) ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hrew : A - 2 * t * B + t ^ 2 * C = ∫ s in a..y, (φ s - t * g s) ^ 2 := by
      have hlin : (fun s ↦ (φ s - t * g s) ^ 2) =
          fun s ↦ ((φ s) ^ 2 - (2 * t) * (φ s * g s)) + t ^ 2 * (g s) ^ 2 := by ext s; ring
      rw [hlin, intervalIntegral.integral_add (hφ2.sub (hφg.const_mul (2 * t)))
        (hg2.const_mul (t ^ 2)), intervalIntegral.integral_sub hφ2 (hφg.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrew]; exact intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
  have hBC : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC0 with hCeq | hCpos
    · rw [← hCeq, mul_zero]
      have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((A + 1) / (2 * B))
        rw [← hCeq, mul_zero, add_zero] at hq
        have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
        linarith
      simp [hB0]
    · have hmul := mul_le_mul_of_nonneg_left (hquad (B / C)) hCpos.le
      have hsimpl : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
        field_simp [hCpos.ne']; ring
      linarith
  exact hBC.trans <| mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hg2_ab) hA0

/-- **Pointwise first-derivative cantilever bound:** for `u ∈ clampedH2Submodule hab` and
`x ∈ [a, b]`, `(u'(x)) ^ 2 ≤ (x - a) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem sq_derivIntervalRepresentativeL_le_clampedH2 (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ clampedH2Submodule hab) (x : Icc a b) :
    (Wkp.derivIntervalRepresentativeL hab u x) ^ 2 ≤
      (x.val - a) * ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 := by
  rw [derivIntervalRepresentativeL_eq_integral_of_mem_clampedW2p hab hu x]
  simpa only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    sq_intervalIntegral_mul_le_of_lp_two hab x.property
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
      (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u)

/-- **Right-endpoint first-derivative cantilever trace bound:** for `u ∈ clampedH2Submodule hab`,
`(u'(b)) ^ 2 ≤ (b - a) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem sq_derivIntervalRepresentativeL_right_le_clampedH2 (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ clampedH2Submodule hab) :
    (Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 ≤
      (b - a) * ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 :=
  sq_derivIntervalRepresentativeL_le_clampedH2 hab hu ⟨b, right_mem_Icc.2 hab.le⟩

/-- **First-derivative cantilever Poincaré inequality:** for `u ∈ clampedH2Submodule hab`,
`∫_a^b (u') ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem integral_sq_gradient_le_clampedH2 (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ clampedH2Submodule hab) :
    ∫ x in a..b, (W1p.gradient (Wkp.lowerOrder 1 u) x) ^ 2 ≤
      (b - a) ^ 2 / 2 *
        ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 := by
  set I₂ := ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2
  set G : ℝ → ℝ := fun x ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
  have hGcont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hcongr : ∫ x in a..b, (W1p.gradient (Wkp.lowerOrder 1 u) x) ^ 2 = ∫ x in a..b, (G x) ^ 2 :=
    intervalIntegral_congr_ae_Ioo hab.le <|
      (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u).mono fun x hx ↦
        congrArg (· ^ 2) hx
  have hmono : ∫ x in a..b, (G x) ^ 2 ≤ ∫ x in a..b, (x - a) * I₂ :=
    intervalIntegral.integral_mono_on hab.le ((hGcont.pow 2).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) * I₂).intervalIntegrable a b) fun x hx ↦ by
      simpa only [G, projIcc_of_mem hab.le hx] using
        sq_derivIntervalRepresentativeL_le_clampedH2 hab hu ⟨x, hx⟩
  have hpoly : ∫ x in a..b, (x - a) * I₂ = (b - a) ^ 2 / 2 * I₂ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (x - a) ^ 2 / 2 * I₂) (f' := fun x ↦ (x - a) * I₂)
      (fun x _ ↦ by
        convert (((((hasDerivAt_id' x).sub_const a).pow 2).div_const 2).mul_const I₂) using 1
        ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) * I₂).intervalIntegrable a b)]
    ring
  linarith

/-- **Pointwise value cantilever bound:** for `u ∈ clampedH2Submodule hab` and `x ∈ [a, b]`,
`(u(x)) ^ 2 ≤ ((x - a) ^ 3 / 3) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem sq_intervalRepresentativeL_le_clampedH2 (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ clampedH2Submodule hab) (x : Icc a b) :
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x) ^ 2 ≤
      (x.val - a) ^ 3 / 3 *
        ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 := by
  rw [intervalRepresentativeL_eq_taylor_integral_of_mem_clampedW2p hab hu x]
  have hcs := sq_intervalIntegral_mul_le_of_lp_two hab x.property
    (by fun_prop : Continuous fun s : ℝ ↦ x.val - s)
    (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u)
  have hpoly : ∫ s in a..x.val, (x.val - s) ^ 2 = (x.val - a) ^ 3 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -(x.val - s) ^ 3 / 3) (f' := fun s ↦ (x.val - s) ^ 2)
      (fun s _ ↦ by
        convert ((((hasDerivAt_id' s).const_sub x.val).pow 3).neg.div_const 3) using 1
        ring)
      ((by fun_prop : Continuous fun s : ℝ ↦ (x.val - s) ^ 2).intervalIntegrable a x.val)]
    ring
  rwa [hpoly] at hcs

/-- **Right-endpoint value cantilever trace bound:** for `u ∈ clampedH2Submodule hab`,
`(u(b)) ^ 2 ≤ ((b - a) ^ 3 / 3) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem sq_intervalRepresentativeL_right_le_clampedH2 (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ clampedH2Submodule hab) :
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 ≤
      (b - a) ^ 3 / 3 *
        ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 :=
  sq_intervalRepresentativeL_le_clampedH2 hab hu ⟨b, right_mem_Icc.2 hab.le⟩

/-- **Value cantilever Poincaré inequality:** for `u ∈ clampedH2Submodule hab`,
`∫_a^b u ^ 2 ≤ ((b - a) ^ 4 / 12) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem integral_sq_value_le_clampedH2 (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ clampedH2Submodule hab) :
    ∫ x in a..b, (Wkp.value 2 u x) ^ 2 ≤
      (b - a) ^ 4 / 12 *
        ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 := by
  set I₂ := ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2
  set F : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
  have hFcont : Continuous F :=
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)).continuous.comp continuous_projIcc
  have hcongr : ∫ x in a..b, (Wkp.value 2 u x) ^ 2 = ∫ x in a..b, (F x) ^ 2 := by
    rw [← Wkp.value_lowerOrder_one u]
    exact intervalIntegral_congr_ae_Ioo hab.le <|
      (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 u)).mono fun _ hx ↦
        congrArg (· ^ 2) hx
  have hmono : ∫ x in a..b, (F x) ^ 2 ≤ ∫ x in a..b, (x - a) ^ 3 / 3 * I₂ :=
    intervalIntegral.integral_mono_on hab.le ((hFcont.pow 2).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ 3 / 3 * I₂).intervalIntegrable a b)
      fun x hx ↦ by
      simpa only [F, projIcc_of_mem hab.le hx] using
        sq_intervalRepresentativeL_le_clampedH2 hab hu ⟨x, hx⟩
  have hpoly : ∫ x in a..b, (x - a) ^ 3 / 3 * I₂ = (b - a) ^ 4 / 12 * I₂ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (x - a) ^ 4 / 12 * I₂) (f' := fun x ↦ (x - a) ^ 3 / 3 * I₂)
      (fun x _ ↦ by
        convert (((((hasDerivAt_id' x).sub_const a).pow 4).div_const 12).mul_const I₂) using 1
        ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ 3 / 3 * I₂).intervalIntegrable a b)]
    ring
  linarith

/-- **Sharpness profile for the clamped cantilever inequality:** the quadratic function
`x ↦ (x - a) ^ 2` defines a nonzero element of `clampedH2Submodule hab` attaining exact equality
`(u'(b)) ^ 2 = (b - a) * ∫_a^b (D²_{L²} u) ^ 2`. -/
theorem exists_mem_clampedH2_sq_sub (hab : a < b) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      u ∈ clampedH2Submodule hab ∧
      u ≠ 0 ∧
      (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ (x - a) ^ 2) ∧
      (Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 =
        (b - a) * ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (x - a) ^ 2
  have hf : ContDiff ℝ 4 f := (contDiff_id.sub contDiff_const).pow 2
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdf : deriv f = fun x ↦ 2 * (x - a) := by
    ext x
    have hd : HasDerivAt f (2 * (x - a) ^ (2 - 1) * 1) x := ((hasDerivAt_id' x).sub_const a).pow 2
    rw [hd.deriv]; ring
  have hd2f : iteratedDeriv 2 f = fun _ ↦ 2 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hdf]
    rw [((((hasDerivAt_id' x).sub_const a).const_mul 2)).deriv]; ring
  obtain ⟨w, hc0, hc1, hc2, -, -⟩ := exists_four_of_contDiffOn_Icc (p := 2) hab hf.contDiffOn
  set u := Wkp.toOrderL (by decide : 2 ≤ 4) w
  have hc0' : ∀ x : Icc a b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x = f x.val :=
    fun x ↦ by simpa only [iteratedDerivWithin_zero] using hc0 x
  have hc1' : ∀ x : Icc a b, Wkp.derivIntervalRepresentativeL hab u x = 2 * (x.val - a) :=
    fun x ↦ by
      rw [hc1 x, iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num))
        x.property, iteratedDeriv_one, hdf]
  have hc2' : ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)) x = 2 :=
    fun x ↦ by
      rw [hc2 x, iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num))
        x.property, hd2f]
  have hu_clamp : u ∈ clampedH2Submodule hab := by
    rw [mem_clampedH2Submodule_iff, traceLeft0L_apply, traceLeft1L_apply,
      hc0' ⟨a, left_mem_Icc.2 hab.le⟩, hc1' ⟨a, left_mem_Icc.2 hab.le⟩]
    simp [f]
  have hub_der := hc1' ⟨b, right_mem_Icc.2 hab.le⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hzb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
      rw [h0, map_zero, zero_apply]
    linarith [hub_der, hzb, hab]
  have hu_val : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f := by
    rw [← Wkp.value_lowerOrder_one u]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 u),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hc0', projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)]
  have hu_sec : (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 2 := by
    rw [← Wkp.value_iteratedLineDerivL_eq_iteratedLineDerivZeroL 2 2 (fun _ ↦ (1 : ℝ)) w,
      ← Wkp.value_lowerOrder_one (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))] with x hx
    rw [hx, hc2']
  have hint :
      ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 = 4 * (b - a) := by
    have hcongr :
        ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 =
          ∫ _ in a..b, (4 : ℝ) :=
      intervalIntegral_congr_ae_Ioo hab.le <|
        hu_sec.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [hs]; norm_num
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨u, hu_clamp, hu_ne, hu_val, ?_⟩
  rw [hub_der, hint]; ring

/-- **Non-clamped counterexample:** the constant function `1` defines an element of `W^{2,2}(a, b)`
outside `clampedH2Submodule hab` that violates the clamped cantilever Poincaré inequality. -/
theorem exists_not_mem_clampedH2_violating_poincare (hab : a < b) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      u ∉ clampedH2Submodule hab ∧
      ¬ (∫ x in a..b, (Wkp.value 2 u x) ^ 2 ≤
        (b - a) ^ 4 / 12 *
          ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨w, hc0, -, hc2, -, -⟩ := exists_four_of_contDiffOn_Icc (p := 2) hab
    (contDiffOn_const : ContDiffOn ℝ 4 (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b))
  set u := Wkp.toOrderL (by decide : 2 ≤ 4) w
  have hc0' : ∀ x : Icc a b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x = 1 :=
    fun x ↦ by simpa only [iteratedDerivWithin_zero] using hc0 x
  have hnot : u ∉ clampedH2Submodule hab := by
    rw [mem_clampedH2Submodule_iff, traceLeft0L_apply, hc0' ⟨a, left_mem_Icc.2 hab.le⟩]
    norm_num
  have hu_val : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 1 := by
    rw [← Wkp.value_lowerOrder_one u]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 u)] with x hx
    rw [hx, hc0']
  have hval_int : ∫ x in a..b, (Wkp.value 2 u x) ^ 2 = b - a := by
    rw [intervalIntegral_congr_ae_Ioo hab.le (g := fun _ ↦ (1 : ℝ))
      (hu_val.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext x; simp [iteratedDeriv_succ]
  have hu_sec : (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 0 := by
    rw [← Wkp.value_iteratedLineDerivL_eq_iteratedLineDerivZeroL 2 2 (fun _ ↦ (1 : ℝ)) w,
      ← Wkp.value_lowerOrder_one (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))] with x hx
    rw [hx, hc2, iteratedDerivWithin_eq_iteratedDeriv hud
      (contDiff_const (n := 2)).contDiffAt (projIcc a b hab.le x).property, hd2]
  have hsec_int :
      ∫ s in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u s) ^ 2 = 0 := by
    rw [intervalIntegral_congr_ae_Ioo hab.le (g := fun _ ↦ (0 : ℝ))
      (hu_sec.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [hs]; norm_num),
      intervalIntegral.integral_zero]
  refine ⟨u, hnot, ?_⟩
  rw [hval_int, hsec_int, mul_zero]; linarith

/-- First-order Wirtinger inequality on `H^2_cl(a, b)`:
`‖u'‖_{L²(a, b)}² ≤ (4 (b - a)² / π²) ‖D²_{L²} u‖_{L²(a, b)}²`. -/
theorem norm_gradient_sq_le_clampedH2 (hab : a < b) (u : clampedH2Submodule hab) :
    ‖W1p.gradient (Wkp.lowerOrder 1 u.val)‖ ^ 2 ≤
      4 * (b - a) ^ 2 / Real.pi ^ 2 *
        ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val‖ ^ 2 := by
  have ha1 : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u.val)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← Wkp.derivIntervalRepresentativeL_def, ← traceLeft1L_apply]
    exact clampedH2Submodule.traceLeft1_eq_zero u
  have hw := norm_value_sq_le_wirtinger_of_left_eq_zero hab (Wkp.derivW1pL a b 2 u.val) ha1
  rwa [Wkp.value_derivW1pL, ← iteratedLineDerivZeroL_two_eq_gradient] at hw

/-- Zero-order iterated Wirtinger inequality on `H^2_cl(a, b)`:
`‖u‖_{L²(a, b)}² ≤ (16 (b - a)⁴ / π⁴) ‖D²_{L²} u‖_{L²(a, b)}²`. -/
theorem norm_value_sq_le_clampedH2 (hab : a < b) (u : clampedH2Submodule hab) :
    ‖Wkp.value 2 u.val‖ ^ 2 ≤
      16 * (b - a) ^ 4 / Real.pi ^ 4 *
        ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val‖ ^ 2 := by
  have ha0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u.val)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← traceLeft0L_apply]; exact clampedH2Submodule.traceLeft0_eq_zero u
  have hw0 := norm_value_sq_le_wirtinger_of_left_eq_zero hab (Wkp.lowerOrder 1 u.val) ha0
  rw [Wkp.value_lowerOrder_one] at hw0
  have hw1 := norm_gradient_sq_le_clampedH2 hab u
  have hc : 0 ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 := by positivity
  calc ‖Wkp.value 2 u.val‖ ^ 2
      ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient (Wkp.lowerOrder 1 u.val)‖ ^ 2 := hw0
    _ ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 *
          (4 * (b - a) ^ 2 / Real.pi ^ 2 *
            ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw1 hc
    _ = 16 * (b - a) ^ 4 / Real.pi ^ 4 *
          ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val‖ ^ 2 := by ring

/-- **Iterated Wirtinger coercivity on `H^2_cl(a, b)`:**
`‖u‖_{H²(a, b)}² ≤ (1 + 4 (b - a)² / π² + 16 (b - a)⁴ / π⁴) ‖D²_{L²} u‖_{L²(a, b)}²`. -/
theorem norm_sq_le_clampedH2 (hab : a < b) (u : clampedH2Submodule hab) :
    ‖u.val‖ ^ 2 ≤
      (1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4) *
        ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val‖ ^ 2 := by
  have hpyth := norm_sq_h2_eq_pythagorean a b u.val
  have h1 := norm_gradient_sq_le_clampedH2 hab u
  have h0 := norm_value_sq_le_clampedH2 hab u
  linarith

/-- Restricted scalar second-derivative operator `D^2_cl : H^2_cl(a, b) →L[ℝ] L^2(a, b)`. -/
def clampedSecondDerivL (hab : a < b) :
    clampedH2Submodule hab →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ))).comp (clampedH2Submodule hab).subtypeL

/-- Evaluation formula for `clampedSecondDerivL`. -/
theorem clampedSecondDerivL_apply (hab : a < b) (u : clampedH2Submodule hab) :
    clampedSecondDerivL hab u = Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val := by
  rfl

/-- Scalar second derivative `D^2_cl u ∈ L^2(a, b)` for `u ∈ H^2_cl(a, b)`. -/
def clampedSecondDeriv (hab : a < b) (u : clampedH2Submodule hab) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  clampedSecondDerivL hab u

/-- Definitional characterization of `clampedSecondDeriv`. -/
theorem clampedSecondDeriv_def (hab : a < b) (u : clampedH2Submodule hab) :
    clampedSecondDeriv hab u = Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val := by
  exact clampedSecondDerivL_apply hab u

private lemma exists_doubleVolterraLift (hab : a < b) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∃ u : clampedH2Submodule hab, clampedSecondDerivL hab u = g := by
  have hprim : ∀ f : ℝ → ℝ, IntegrableOn f (Ioo a b) volume →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ s in a..t, f s) f 1 ∧
      ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) ∧
      MemLp (fun t ↦ ∫ s in a..t, f s) 2 (volume.restrict (Ioo a b)) ∧
      IntegrableOn (fun t ↦ ∫ s in a..t, f s) (Ioo a b) volume := fun f hf ↦ by
    have hc : ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf
        (left_mem_Icc.2 hab.le)
    have hm : MemLp (fun t ↦ ∫ s in a..t, f s) 2 (volume.restrict (Ioo a b)) :=
      hc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    exact ⟨hasWeakLineDerivOn_intervalIntegral_left hf, hc, hm, hm.integrable one_le_two⟩
  obtain ⟨hG₁_weak, hG₁_cont, hG₁_memLp, hG₁_int⟩ :=
    hprim (g : ℝ → ℝ) ((Lp.memLp g).integrable one_le_two)
  obtain ⟨hG₀_weak, hG₀_cont, hG₀_memLp, _⟩ := hprim _ hG₁_int
  obtain ⟨u, hu0, hu1, hu2⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hG₀_memLp hG₁_memLp (Lp.memLp g) hG₀_weak hG₁_weak
  have hrep0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) =
      ⟨fun t : Icc a b ↦ ∫ s in a..t.val, ∫ r in a..s, (g : ℝ → ℝ) r, hG₀_cont.domRestrict⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff hab (Wkp.lowerOrder 1 u) _).2 ?_
    rw [Wkp.value_lowerOrder_one]
    filter_upwards [hu0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
  have hrep1 : Wkp.derivIntervalRepresentativeL hab u =
      ⟨fun t : Icc a b ↦ ∫ s in a..t.val, (g : ℝ → ℝ) s, hG₁_cont.domRestrict⟩ := by
    rw [Wkp.derivIntervalRepresentativeL_def]
    refine (W1p.intervalRepresentativeL_eq_iff hab (Wkp.derivW1pL a b 2 u) _).2 ?_
    rw [Wkp.value_derivW1pL]
    filter_upwards [hu1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
  have hmem : u ∈ clampedH2Submodule hab := by
    refine mem_clampedH2Submodule_iff.mpr ⟨?_, ?_⟩
    · rw [traceLeft0L_apply, hrep0]; exact intervalIntegral.integral_same
    · rw [traceLeft1L_apply, hrep1]; exact intervalIntegral.integral_same
  refine ⟨⟨u, hmem⟩, Lp.ext ?_⟩
  rw [clampedSecondDerivL_apply, iteratedLineDerivZeroL_two_eq_gradient]
  filter_upwards [Wkp.gradient_derivW1pL_ae u, hu2] with x hx1 hx2; rw [hx1, hx2]

private lemma bijective_clampedSecondDerivL (hab : a < b) :
    Function.Bijective (clampedSecondDerivL hab).toLinearMap :=
  ⟨fun u v huv ↦ by
    have hsub : clampedSecondDerivL hab (u - v) = 0 := by
      change (clampedSecondDerivL hab).toLinearMap (u - v) = 0
      rw [map_sub]; exact sub_eq_zero.mpr huv
    rw [clampedSecondDerivL_apply] at hsub
    have hnorm := norm_sq_le_clampedH2 hab (u - v)
    rw [hsub, norm_zero, sq] at hnorm
    have hu0 : ‖(u - v).val‖ = 0 := by nlinarith [norm_nonneg (u - v).val]
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hu0)), exists_doubleVolterraLift hab⟩

/-- Continuous linear double-Volterra inverse `L^2(a, b) →L[ℝ] H^2_cl(a, b)`. -/
def clampedLpToH2L (hab : a < b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] clampedH2Submodule hab :=
  let linEquiv := LinearEquiv.ofBijective (clampedSecondDerivL hab).toLinearMap
    (bijective_clampedSecondDerivL hab)
  let C : ℝ := 1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  linEquiv.symm.toLinearMap.mkContinuous (Real.sqrt C) fun g ↦ by
    have hsq := norm_sq_le_clampedH2 hab (linEquiv.symm g)
    have happ : Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) (linEquiv.symm g).val = g := by
      rw [← clampedSecondDerivL_apply hab]
      exact linEquiv.apply_symm_apply g
    have hCsq : C * ‖g‖ ^ 2 = (Real.sqrt C * ‖g‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
    rw [happ, hCsq] at hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Submodule.norm_coe, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg g))] at hsqrt

/-- **Volterra second-derivative Banach isomorphism `H^2_cl(a, b) ≃L[ℝ] L^2(a, b)`:**
restricting `D^2_{L^2}` to `H^2_cl(a, b)` defines a continuous linear isomorphism onto `L^2(a, b)`
inverted by the double Volterra integral operator. -/
def clampedH2EquivLp (hab : a < b) :
    clampedH2Submodule hab ≃L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) where
  toLinearEquiv := LinearEquiv.ofBijective (clampedSecondDerivL hab).toLinearMap
    (bijective_clampedSecondDerivL hab)
  continuous_toFun := (clampedSecondDerivL hab).continuous
  continuous_invFun := (clampedLpToH2L hab).continuous

/-- `clampedLpToH2L hab` agrees pointwise with `(clampedH2EquivLp hab).symm`. -/
theorem clampedLpToH2L_apply (hab : a < b) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    clampedLpToH2L hab g = (clampedH2EquivLp hab).symm g := by
  rfl

/-- Evaluation of `clampedH2EquivLp` equals `Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ 1) u.val`. -/
theorem clampedH2EquivLp_apply (hab : a < b) (u : clampedH2Submodule hab) :
    clampedH2EquivLp hab u = Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val := by
  change clampedSecondDerivL hab u = _
  exact clampedSecondDerivL_apply hab u

/-- Explicit Volterra integral formula for the continuous first-derivative representative of
`(clampedH2EquivLp hab).symm g` on `[a, b]`. -/
theorem derivIntervalRepresentativeL_clampedH2EquivLp_symm (hab : a < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) (x : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab ((clampedH2EquivLp hab).symm g).val x =
      ∫ s in a..x.val, (g : ℝ → ℝ) s := by
  let u : clampedH2Submodule hab := (clampedH2EquivLp hab).symm g
  have hu_sec : Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u.val = g :=
    (clampedH2EquivLp_apply hab u).symm.trans ((clampedH2EquivLp hab).apply_symm_apply g)
  rw [derivIntervalRepresentativeL_eq_integral_of_mem_clampedW2p hab u.property x, hu_sec]

/-- Explicit Volterra integral formula for the continuous representative of
`(clampedH2EquivLp hab).symm g` on `[a, b]`. -/
theorem intervalRepresentativeL_clampedH2EquivLp_symm (hab : a < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) (x : Icc a b) :
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ((clampedH2EquivLp hab).symm g).val) x =
      ∫ t in a..x.val, ∫ s in a..t, (g : ℝ → ℝ) s := by
  let u : clampedH2Submodule hab := (clampedH2EquivLp hab).symm g
  have hftc0 := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 u.val)
    ⟨a, left_mem_Icc.2 hab.le⟩ x
  have ha0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u.val)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← traceLeft0L_apply]; exact clampedH2Submodule.traceLeft0_eq_zero u
  rw [ha0, sub_zero] at hftc0; rw [← hftc0]
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le x.property.1]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
    (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u.val),
    volume.ae_ne b] with t ht hne hmem
  have hmemIoo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans x.property.2) hne⟩
  rw [ht hmemIoo, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmemIoo),
    derivIntervalRepresentativeL_clampedH2EquivLp_symm hab g ⟨t, Ioo_subset_Icc_self hmemIoo⟩]

/-- Explicit operator-norm bound for the double Volterra inverse `(clampedH2EquivLp hab).symm`:
`‖(clampedH2EquivLp hab).symm‖ ≤ √(1 + 4 (b - a)² / π² + 16 (b - a)⁴ / π⁴)`. -/
theorem norm_clampedH2EquivLp_symm_le (hab : a < b) :
    ‖((clampedH2EquivLp hab).symm :
        Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] clampedH2Submodule hab)‖ ≤
      Real.sqrt (1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4) := by
  set C : ℝ := 1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun g ↦ ?_
  have hsq := norm_sq_le_clampedH2 hab ((clampedH2EquivLp hab).symm g)
  have hCsq : C * ‖g‖ ^ 2 = (Real.sqrt C * ‖g‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
  have happ : Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) ((clampedH2EquivLp hab).symm g).val =
      g :=
    (clampedH2EquivLp_apply hab _).symm.trans ((clampedH2EquivLp hab).apply_symm_apply g)
  rw [happ, hCsq] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Submodule.norm_coe, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg g))] at hsqrt

end ClampedH2

/-! ### Section 2: Twice-iterated IBP and cantilever domain `H^4_cant(a, b)` -/

section TwiceIteratedIBP

/-- **Twice-iterated Sobolev integration by parts on `(a, b)`.**
For `1 ≤ p, q ≤ ∞`, `m ∈ W^{2,p}(a, b)`, and `v ∈ W^{2,q}(a, b)`,
`∫_a^b m'' v = (m'(b) v(b) - m'(a) v(a)) - (m(b) v'(b) - m(a) v'(a)) + ∫_a^b m v''`. -/
theorem integral_secondDeriv_mul_intervalRepresentativeL_eq
    {a b : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hab : a < b)
    (m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q 2) :
    ∫ x in a..b,
        (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) m x) *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      (traceRight1L hab m * traceRight0L hab v - traceLeft1L hab m * traceLeft0L hab v) -
      (traceRight0L hab m * traceRight1L hab v - traceLeft0L hab m * traceLeft1L hab v) +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) (projIcc a b hab.le x) *
          (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) v x) := by
  rw [iteratedLineDerivZeroL_two_eq_gradient a b p m,
    iteratedLineDerivZeroL_two_eq_gradient a b q v,
    traceRight1L_apply, traceRight0L_apply, traceLeft1L_apply, traceLeft0L_apply,
    traceRight0L_apply, traceRight1L_apply, traceLeft0L_apply, traceLeft1L_apply]
  have hgm := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab m
  have hgv := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab v
  rw [← Wkp.firstOrder_one m] at hgm ⊢
  rw [← Wkp.firstOrder_one v] at hgv ⊢
  have hibp₁ := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab (Wkp.firstOrder 1 v)
    (Wkp.derivW1pL a b p m)
  have hibp₂ := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab
    (Wkp.derivW1pL a b q v) (Wkp.firstOrder 1 m)
  rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply,
    ← Wkp.derivIntervalRepresentativeL_def hab m] at hibp₁
  rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply,
    ← Wkp.derivIntervalRepresentativeL_def hab v] at hibp₂
  dsimp only at hibp₁ hibp₂
  have hswapL : ∫ x in a..b,
      W1p.gradient (Wkp.derivW1pL a b p m) x *
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 v) (projIcc a b hab.le x) =
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 v) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b p m) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hmid : ∫ x in a..b,
      W1p.gradient (Wkp.firstOrder 1 v) x *
        Wkp.derivIntervalRepresentativeL hab m (projIcc a b hab.le x) =
      ∫ x in a..b,
        Wkp.derivIntervalRepresentativeL hab v (projIcc a b hab.le x) *
          W1p.gradient (Wkp.firstOrder 1 m) x :=
    intervalIntegral_congr_ae_Ioo hab.le <|
      (hgm.and hgv).mono fun x ⟨hmx, hvx⟩ ↦ by dsimp only at hmx hvx ⊢; rw [← hmx, hvx]
  have hswapR : ∫ x in a..b,
      W1p.gradient (Wkp.derivW1pL a b q v) x *
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 m) (projIcc a b hab.le x) =
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 m) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b q v) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hswapL, hibp₁, hmid, hibp₂, hswapR]
  ring

end TwiceIteratedIBP

section CantileverH4

variable {a b : ℝ}

/-- **Cantilever fourth-order Sobolev subspace**
`H^4_cant(a, b) = {u ∈ H^4(a, b) : u(a) = u'(a) = u''(b) = u'''(b) = 0}`. -/
def cantileverH4Submodule (hab : a < b) : Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4) :=
  (trace4Left0L hab).ker ⊓ (trace4Left1L hab).ker ⊓
    (trace4Right2L hab).ker ⊓ (trace4Right3L hab).ker

/-- Membership characterization for `cantileverH4Submodule hab`: `u ∈ H^4_cant(a, b)` iff its
clamped left traces (`u(a) = u'(a) = 0`) and free right traces (`u''(b) = u'''(b) = 0`) vanish. -/
theorem mem_cantileverH4Submodule_iff {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4} :
    u ∈ cantileverH4Submodule hab ↔
      trace4Left0L hab u = 0 ∧ trace4Left1L hab u = 0 ∧
        trace4Right2L hab u = 0 ∧ trace4Right3L hab u = 0 := by
  change u ∈ (trace4Left0L hab).ker ⊓ (trace4Left1L hab).ker ⊓
      (trace4Right2L hab).ker ⊓ (trace4Right3L hab).ker ↔ _
  simp [Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- Left endpoint value trace vanishes for every element of `cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Left0_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Left0L hab u.val = 0 := by
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp u.property).1).1).1

/-- Left endpoint first-derivative trace vanishes for every element of
`cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Left1_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Left1L hab u.val = 0 := by
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp u.property).1).1).2

/-- Right endpoint second-derivative trace vanishes for every element of
`cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Right2_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Right2L hab u.val = 0 := by
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp u.property).1).2

/-- Right endpoint third-derivative trace vanishes for every element of
`cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Right3_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Right3L hab u.val = 0 := by
  exact (Submodule.mem_inf.mp u.property).2

/-- `H^4_cant(a, b)` is a closed linear subspace of `H^4(a, b)`, hence a complete Banach space. -/
theorem isClosed_cantileverH4Submodule (hab : a < b) :
    IsClosed (cantileverH4Submodule hab : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)) := by
  exact (((trace4Left0L hab).isClosed_ker.inter (trace4Left1L hab).isClosed_ker).inter
    (trace4Right2L hab).isClosed_ker).inter (trace4Right3L hab).isClosed_ker

/-- `CompleteSpace` instance on `cantileverH4Submodule hab` induced by closedness in
`H^4(a, b)`. -/
instance instCompleteSpace_cantileverH4Submodule (hab : a < b) :
    CompleteSpace (cantileverH4Submodule hab) :=
  (isClosed_cantileverH4Submodule hab).completeSpace_coe

/-- Canonical injective continuous linear inclusion
`ι_cant : H^4_cant(a, b) →L[ℝ] H^2_cl(a, b)` induced by `Wkp.toOrderL`. -/
def cantileverToClampedH2L (hab : a < b) :
    cantileverH4Submodule hab →L[ℝ] clampedH2Submodule hab :=
  ContinuousLinearMap.codRestrict
    ((Wkp.toOrderL (by decide : 2 ≤ 4)).comp (cantileverH4Submodule hab).subtypeL)
    (clampedH2Submodule hab) fun u ↦ mem_clampedH2Submodule_iff.mpr
      ⟨by change traceLeft0L hab (Wkp.toOrderL (by decide : 2 ≤ 4) u.val) = 0
          rw [← trace4Left0L_eq hab u.val]; exact cantileverH4Submodule.trace4Left0_eq_zero u,
       by change traceLeft1L hab (Wkp.toOrderL (by decide : 2 ≤ 4) u.val) = 0
          rw [← trace4Left1L_eq hab u.val]; exact cantileverH4Submodule.trace4Left1_eq_zero u⟩

/-- Underlying `H^2(a, b)` value of `cantileverToClampedH2L hab u` equals
`Wkp.toOrderL (by decide : 2 ≤ 4) u.val`. -/
theorem cantileverToClampedH2L_apply (hab : a < b) (u : cantileverH4Submodule hab) :
    (cantileverToClampedH2L hab u).val = Wkp.toOrderL (by decide : 2 ≤ 4) u.val := by
  rfl

private lemma value_cantileverToClampedH2L {hab : a < b} (u : cantileverH4Submodule hab) :
    Wkp.value 2 (cantileverToClampedH2L hab u).val = Wkp.value 4 u.val :=
  Wkp.value_toOrderL (by decide : 2 ≤ 4) u.val

/-- `cantileverToClampedH2L hab` is injective. -/
theorem cantileverToClampedH2L_injective (hab : a < b) :
    Function.Injective (cantileverToClampedH2L hab) := by
  intro u v huv; apply Subtype.ext; apply Wkp.ext 4
  rw [← value_cantileverToClampedH2L u, ← value_cantileverToClampedH2L v]
  exact congrArg (Wkp.value 2) (congrArg Subtype.val huv)

/-- **Fourth-order Sobolev integration by parts for cantilever beams:**
for every `u ∈ H^4_cant(a, b)` and every `v ∈ H^2_cl(a, b)`,
`⟨D^4_{L^2} u, v⟩_{L^2(a, b)} = ⟨D^2_{L^2}(ι_cant u), D^2_{L^2} v⟩_{L^2(a, b)}`. -/
theorem inner_fourthDerivLp_eq (hab : a < b) (u : cantileverH4Submodule hab)
    (v : clampedH2Submodule hab) :
    inner ℝ (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val) (Wkp.value 2 v.val) =
      inner ℝ (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) (cantileverToClampedH2L hab u).val)
        (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) v.val) := by
  let m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u.val
  have hibp := integral_secondDeriv_mul_intervalRepresentativeL_eq hab m v.val
  have hm_r0 : traceRight0L hab m = 0 := by
    rw [traceRight0L_apply, ← trace4Right2L_apply]
    exact cantileverH4Submodule.trace4Right2_eq_zero u
  have hm_r1 : traceRight1L hab m = 0 := by
    rw [traceRight1L_apply, ← trace4Right3L_apply]
    exact cantileverH4Submodule.trace4Right3_eq_zero u
  have hv_l0 : traceLeft0L hab v.val = 0 := clampedH2Submodule.traceLeft0_eq_zero v
  have hv_l1 : traceLeft1L hab v.val = 0 := clampedH2Submodule.traceLeft1_eq_zero v
  rw [hm_r0, hm_r1, hv_l0, hv_l1] at hibp
  simp only [zero_mul, mul_zero, sub_self, zero_add] at hibp
  have h_inner_rep : ∀ (p q : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2),
      inner ℝ (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) p) (Wkp.value 2 q) =
        ∫ t in a..b, (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) p t) *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 q) (projIcc a b hab.le t) :=
    fun p q ↦ by
      rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1
        (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 q))
      filter_upwards [hae] with t ht hmem
      rw [Wkp.value_lowerOrder_one] at ht
      rw [ht hmem, RCLike.inner_apply, conj_trivial, mul_comm]
  have hval_m : Wkp.value 2 m =
      Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) (cantileverToClampedH2L hab u).val := by
    rw [cantileverToClampedH2L_apply]
    exact Wkp.value_iteratedLineDerivL_eq_iteratedLineDerivZeroL 2 2 (fun _ ↦ (1 : ℝ)) u.val
  rw [iteratedLineDerivZeroL_four_eq, h_inner_rep m v.val, hibp, real_inner_comm, ← hval_m,
    h_inner_rep v.val m]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Integral form of fourth-order Sobolev integration by parts on `(a, b)`:
`∫_{(a, b)} (D^4_{L^2} u)(x) v(x) dx = ∫_{(a, b)} (D^2_{L^2}(ι_cant u))(x) (D^2_{L^2} v)(x) dx`. -/
theorem integral_fourthDerivLp_mul_eq (hab : a < b) (u : cantileverH4Submodule hab)
    (v : clampedH2Submodule hab) :
    ∫ x in Ioo a b,
        (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val x) * (Wkp.value 2 v.val x) =
      ∫ x in Ioo a b,
        (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) (cantileverToClampedH2L hab u).val x) *
          (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) v.val x) := by
  have h := inner_fourthDerivLp_eq hab u v
  rw [L2.inner_def, L2.inner_def] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  calc ∫ x in Ioo a b,
        (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val x) * (Wkp.value 2 v.val x)
      = ∫ x in Ioo a b,
          (Wkp.value 2 v.val x) * (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val x) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
    _ = ∫ x in Ioo a b,
          (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) v.val x) *
            (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ))
              (cantileverToClampedH2L hab u).val x) := h
    _ = _ := setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _

/-- Symmetry of the fourth-order cantilever operator in `L^2(a, b)`:
`⟨D^4_{L^2} u, w⟩_{L^2(a, b)} = ⟨u, D^4_{L^2} w⟩_{L^2(a, b)}` for all `u, w ∈ H^4_cant(a, b)`. -/
theorem inner_fourthDerivLp_symm (hab : a < b) (u w : cantileverH4Submodule hab) :
    inner ℝ (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val) (Wkp.value 4 w.val) =
      inner ℝ (Wkp.value 4 u.val) (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) w.val) := by
  rw [← value_cantileverToClampedH2L w, ← value_cantileverToClampedH2L u,
    inner_fourthDerivLp_eq hab u (cantileverToClampedH2L hab w),
    real_inner_comm, ← inner_fourthDerivLp_eq hab w (cantileverToClampedH2L hab u), real_inner_comm]

/-- Nonnegativity and flexural energy identity for the fourth-order cantilever operator:
`⟨D^4_{L^2} u, u⟩_{L^2(a, b)} = ‖D^2_{L^2}(ι_cant u)‖_{L^2(a, b)}^2 ≥ 0`. -/
theorem inner_fourthDerivLp_self (hab : a < b) (u : cantileverH4Submodule hab) :
    inner ℝ (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val) (Wkp.value 4 u.val) =
      ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) (cantileverToClampedH2L hab u).val‖ ^ 2 ∧
      0 ≤ inner ℝ (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u.val) (Wkp.value 4 u.val) := by
  rw [← value_cantileverToClampedH2L u, inner_fourthDerivLp_eq hab u (cantileverToClampedH2L hab u),
    real_inner_self_eq_norm_sq]
  exact ⟨rfl, sq_nonneg _⟩

private noncomputable def smoothPrimitive1 (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ ∫ s in a..t, f s

private lemma hasDerivAt_smoothPrimitive1 {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (smoothPrimitive1 a f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt

private lemma contDiff_succ_smoothPrimitive1 {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (a : ℝ) :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (smoothPrimitive1 a f) := by
  rw [show (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl,
    contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothPrimitive1 hf.continuous a t).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (smoothPrimitive1 a f) = f :=
    funext fun t ↦ (hasDerivAt_smoothPrimitive1 hf.continuous a t).deriv
  rwa [hderiv]

private lemma value_ae_eq_of_traceLeft_eq_zero {hab : a < b}
    (m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hm0 : traceLeft0L hab m = 0) (hm1 : traceLeft1L hab m = 0) {ψ : ℝ → ℝ}
    (hsec : (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) m : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] ψ) :
    (Wkp.value 2 m : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      smoothPrimitive1 a (smoothPrimitive1 a ψ) := by
  let G₁ : ℝ → ℝ := smoothPrimitive1 a ψ
  have hrep1_Ioo : ∀ t (ht : t ∈ Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 m)
        ⟨t, Ioo_subset_Icc_self ht⟩ = G₁ t := by
    intro t ht
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.derivW1pL a b 2 m)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have ha1 : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 m)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
      rw [← Wkp.derivIntervalRepresentativeL_def, ← traceLeft1L_apply]; exact hm1
    have hint : ∫ s in a..t, (W1p.gradient (Wkp.derivW1pL a b 2 m) : ℝ → ℝ) s = G₁ t := by
      dsimp [G₁, smoothPrimitive1]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hsec] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI; rw [iteratedLineDerivZeroL_two_eq_gradient] at hs
      exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    linarith
  have hg1_ae : (W1p.gradient (Wkp.lowerOrder 1 m) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₁ := by
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 m))
    have hvg := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (Wkp.value_derivW1pL m)
    rw [hvg] at hae; change ∀ᵐ t ∂volume.restrict (Ioo a b), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht hmem
    rw [ht hmem, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact hrep1_Ioo t hmem
  have hrep0_Ioo : ∀ t (ht : t ∈ Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) ⟨t, Ioo_subset_Icc_self ht⟩ =
        smoothPrimitive1 a G₁ t := by
    intro t ht
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 m)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have ha0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by rw [← traceLeft0L_apply]; exact hm0
    have hint : ∫ s in a..t, (W1p.gradient (Wkp.lowerOrder 1 m) : ℝ → ℝ) s =
        smoothPrimitive1 a G₁ t := by
      dsimp [smoothPrimitive1]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hg1_ae] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI; exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    linarith
  have hae0 := (ae_restrict_iff' measurableSet_Ioo).1
    (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 m))
  have hv0 := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
    (Wkp.value_lowerOrder_one m)
  rw [hv0] at hae0; change ∀ᵐ t ∂volume.restrict (Ioo a b), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae0] with t ht hmem
  rw [ht hmem, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact hrep0_Ioo t hmem

private lemma exists_cantilever_lift_test {hab : a < b} (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∃ u : cantileverH4Submodule hab, clampedH2EquivLp hab (cantileverToClampedH2L hab u) =
        testFunctionLp (mu := volume) 2 φ := by
  let U₁ : ℝ → ℝ := smoothPrimitive1 a (φ : ℝ → ℝ)
  let U₀ : ℝ → ℝ := smoothPrimitive1 a U₁
  have hφ_cd2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hU₁_cd : ContDiff ℝ 3 U₁ := by simpa using contDiff_succ_smoothPrimitive1 hφ_cd2 a
  have hU₀_cd : ContDiff ℝ 4 U₀ := by simpa using contDiff_succ_smoothPrimitive1 hU₁_cd a
  have hd1 : deriv U₀ = U₁ :=
    funext fun x ↦ (hasDerivAt_smoothPrimitive1 hU₁_cd.continuous a x).deriv
  have hd2 : iteratedDeriv 2 U₀ = (φ : ℝ → ℝ) := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (hasDerivAt_smoothPrimitive1 hφ_cd1.continuous a x).deriv
  have hd3 : iteratedDeriv 3 U₀ = deriv (φ : ℝ → ℝ) := by ext x; rw [iteratedDeriv_succ, hd2]
  have hd4 : iteratedDeriv 4 U₀ = iteratedDeriv 2 (φ : ℝ → ℝ) := by
    ext x; rw [iteratedDeriv_succ, hd3, iteratedDeriv_succ, iteratedDeriv_one]
  have ha_not_supp : a ∉ tsupport (φ : ℝ → ℝ) := fun ha ↦ by
    have hmem := φ.tsupport_subset ha; simp at hmem
  have hb_not_supp : b ∉ tsupport (φ : ℝ → ℝ) := fun hb ↦ by
    have hmem := φ.tsupport_subset hb; simp at hmem
  have hφ_ev_a : (φ : ℝ → ℝ) =ᶠ[𝓝 a] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ha_not_supp] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hφ_ev_b : (φ : ℝ → ℝ) =ᶠ[𝓝 b] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hb_not_supp] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  obtain ⟨u, h0a, _, h1a, _, h2a, h2b, h3a, h3b, h4⟩ := exists_four_of_contDiff (p := 2) hab hU₀_cd
  have hmem : u ∈ cantileverH4Submodule hab := by
    refine mem_cantileverH4Submodule_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · exact h0a.trans (by simp [U₀, smoothPrimitive1])
    · exact h1a.trans (by rw [hd1]; simp [U₁, smoothPrimitive1])
    · exact h2b.trans (by rw [hd2]; exact hφ_ev_b.eq_of_nhds)
    · exact h3b.trans (by rw [hd3, hφ_ev_b.deriv_eq]; simp)
  let uc : cantileverH4Submodule hab := ⟨u, hmem⟩
  refine ⟨uc, Lp.ext ?_⟩
  let m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u
  have hm0 : traceLeft0L hab m = 0 := by
    rw [← trace4Left2L_eq hab u]
    exact h2a.trans (by rw [hd2]; exact hφ_ev_a.eq_of_nhds)
  have hm1 : traceLeft1L hab m = 0 := by
    rw [← trace4Left3L_eq hab u]
    exact h3a.trans (by rw [hd3, hφ_ev_a.deriv_eq]; simp)
  have hφ2_cont : Continuous (iteratedDeriv 2 (φ : ℝ → ℝ)) :=
    hφ_cd2.continuous_iteratedDeriv (m := 2) le_rfl
  have hm_sec : (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) m : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 (φ : ℝ → ℝ) := by
    rw [← iteratedLineDerivZeroL_four_eq]; rwa [← hd4]
  have hm_val := value_ae_eq_of_traceLeft_eq_zero m hm0 hm1 hm_sec
  have hprim_eq : ∀ t : ℝ,
      smoothPrimitive1 a (smoothPrimitive1 a (iteratedDeriv 2 (φ : ℝ → ℝ))) t = (φ : ℝ → ℝ) t :=
    fun t ↦ by
      have hinner : ∀ s : ℝ, smoothPrimitive1 a (iteratedDeriv 2 (φ : ℝ → ℝ)) s =
          deriv (φ : ℝ → ℝ) s := fun s ↦ by
        dsimp [smoothPrimitive1]
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ HasDerivAt.congr_deriv
            ((hφ_cd2.differentiable_iteratedDeriv (m := 1)
              (by exact_mod_cast (by omega : 1 < 2)) r).hasDerivAt)
            (congrFun (iteratedDeriv_succ (n := 1)).symm r)) (hφ2_cont.intervalIntegrable a s)
        rw [show (2 : ℕ) = 1 + 1 from rfl, hsub, iteratedDeriv_one, hφ_ev_a.deriv_eq,
          show deriv (0 : ℝ → ℝ) a = 0 from deriv_const a 0, sub_zero]
      have hinner_fn : smoothPrimitive1 a (iteratedDeriv 2 (φ : ℝ → ℝ)) = deriv (φ : ℝ → ℝ) :=
        funext hinner
      rw [hinner_fn]; dsimp [smoothPrimitive1]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hφ_cd1.differentiable (by simp) s).hasDerivAt)
        ((hφ_cd1.continuous_deriv le_rfl).intervalIntegrable a t)
      rw [hsub, hφ_ev_a.eq_of_nhds]; exact sub_zero _
  have hval_m_eq : (Wkp.value 2 m : ℝ → ℝ) =
      (Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ))
        (cantileverToClampedH2L hab uc).val : ℝ → ℝ) := by
    rw [cantileverToClampedH2L_apply]
    exact congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (Wkp.value_iteratedLineDerivL_eq_iteratedLineDerivZeroL 2 2 (fun _ ↦ (1 : ℝ)) u)
  rw [clampedH2EquivLp_apply]
  filter_upwards [hm_val, testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
  rw [← hval_m_eq, hx1, hprim_eq, hx2]

/-- **Density of `H^4_cant(a, b)` in `H^2_cl(a, b)`:**
the canonical inclusion `ι_cant : H^4_cant(a, b) →L[ℝ] H^2_cl(a, b)` has dense range. -/
theorem denseRange_cantileverToClampedH2L (hab : a < b) :
    DenseRange (cantileverToClampedH2L hab) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
    Submodule.span ℝ (Set.range (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ))
  have hdense_lp : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) := by
    have hsub_dense : Dense (S : Set (Lp ℝ 2 (volume.restrict (Ioo a b)))) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top,
        Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro f hf; apply Lp.ext
      change ∀ᵐ x ∂volume.restrict (Ioo a b), (f : ℝ → ℝ) x = (0 : Lp ℝ 2 _) x
      rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
      have h0 := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
        (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
      · filter_upwards [h0, (ae_restrict_iff' isOpen_Ioo.measurableSet).1
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b)))] with x hx1 hx2 hmem
        rw [hx1 hmem, hx2 hmem]; rfl
      · let phi : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
        have hinner : inner ℝ (testFunctionLp (mu := volume) 2 phi) f = 0 :=
          hf _ (Submodule.subset_span ⟨phi, rfl⟩)
        rw [L2.inner_def] at hinner
        have hint_eq : ∫ x, g x • f x ∂volume = ∫ x in Ioo a b, g x • f x ∂volume := by
          rw [← MeasureTheory.integral_indicator isOpen_Ioo.measurableSet]
          congr 1; symm; apply Set.indicator_eq_self.2
          exact (Function.support_smul_subset_left g fun x ↦ f x).trans
            ((Function.support_subset_iff'.2 fun x hx ↦
              image_eq_zero_of_notMem_tsupport (fun hc ↦ hx (hgs hc))).trans (subset_refl _))
        rw [hint_eq]
        have hcongr : ∫ x in Ioo a b, (testFunctionLp (mu := volume) 2 phi x) * f x =
            ∫ x in Ioo a b, g x • f x := by
          refine setIntegral_congr_ae isOpen_Ioo.measurableSet ?_
          filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).1
            (testFunctionLp_apply_ae (mu := volume) 2 phi)] with x hx hmem
          rw [hx hmem, smul_eq_mul]; rfl
        change ∫ x in Ioo a b, (f : ℝ → ℝ) x * (testFunctionLp (mu := volume) 2 phi) x = 0 at hinner
        rw [← hcongr]; simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hinner
    have hrange_eq : (S : Set (Lp ℝ 2 (volume.restrict (Ioo a b)))) =
        Set.range (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) := by
      refine subset_antisymm ?_ Submodule.subset_span
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h => exact h
      | zero =>
          refine ⟨0, Lp.ext ?_⟩
          filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Ω, ℝ)),
            Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with t ht h0
          rw [ht, h0]; simp
      | add _ _ _ _ h1 h2 =>
          rcases h1 with ⟨φ₁, rfl⟩; rcases h2 with ⟨φ₂, rfl⟩
          exact ⟨φ₁ + φ₂, testFunctionLp_add 2 φ₁ φ₂⟩
      | smul c _ _ h1 =>
          rcases h1 with ⟨φ₁, rfl⟩; exact ⟨c • φ₁, testFunctionLp_smul 2 c φ₁⟩
    rw [denseRange_iff_closure_range, ← hrange_eq, ← Submodule.topologicalClosure_coe,
      Submodule.dense_iff_topologicalClosure_eq_top.mp hsub_dense]
    simp
  have hcomp_dense : DenseRange ((clampedH2EquivLp hab).symm ∘
      fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) :=
    (clampedH2EquivLp hab).symm.surjective.denseRange.comp hdense_lp
      (clampedH2EquivLp hab).symm.continuous
  refine hcomp_dense.mono ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨uc, huc⟩ := exists_cantilever_lift_test (hab := hab) φ
  exact ⟨uc, by rw [Function.comp_apply, ← huc, ContinuousLinearEquiv.symm_apply_apply]⟩

/-- **Uniform-load quartic cantilever deflection witness:** for `a < b` and `L = b - a > 0`,
`p(x) = 6 L² (x - a)² - 4 L (x - a)³ + (x - a)⁴` lifts to a nonzero element
`w ∈ H^4_cant(a, b)` with tip deflection `w(b) = 3 (b - a)⁴ > 0` and constant fourth derivative
`D^4_{L^2} w = 24` almost everywhere on `(a, b)`. -/
theorem exists_cantilever_quartic (hab : a < b) :
    ∃ w : cantileverH4Submodule hab, w ≠ 0 ∧
      trace4Right0L hab w.val = 3 * (b - a) ^ 4 ∧
      (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) w.val : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 24 := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let p : ℝ → ℝ := fun x ↦ 6 * L ^ 2 * (x - a) ^ 2 - 4 * L * (x - a) ^ 3 + (x - a) ^ 4
  let p₁ : ℝ → ℝ := fun x ↦ 12 * L ^ 2 * (x - a) - 12 * L * (x - a) ^ 2 + 4 * (x - a) ^ 3
  let p₂ : ℝ → ℝ := fun x ↦ 12 * L ^ 2 - 24 * L * (x - a) + 12 * (x - a) ^ 2
  let p₃ : ℝ → ℝ := fun x ↦ -24 * L + 24 * (x - a)
  have hp_cd : ContDiff ℝ 4 p := by
    have hxa : ContDiff ℝ 4 (fun x : ℝ ↦ x - a) := contDiff_id.sub contDiff_const
    exact ((contDiff_const.mul (hxa.pow 2)).sub (contDiff_const.mul (hxa.pow 3))).add (hxa.pow 4)
  have hd1 : deriv p = p₁ := by
    ext x; have hxa : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    exact ((((hxa.pow 2).const_mul (6 * L ^ 2)).sub ((hxa.pow 3).const_mul (4 * L))).add
      (hxa.pow 4)).deriv.trans (by dsimp [p₁]; ring)
  have hd2 : iteratedDeriv 2 p = p₂ := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hxa : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    exact (((hxa.const_mul (12 * L ^ 2)).sub ((hxa.pow 2).const_mul (12 * L))).add
      ((hxa.pow 3).const_mul (4 : ℝ))).deriv.trans (by dsimp [p₂]; ring)
  have hd3 : iteratedDeriv 3 p = p₃ := by
    ext x; rw [iteratedDeriv_succ, hd2]
    exact (((hasDerivAt_const x (12 * L ^ 2)).sub (((hasDerivAt_id x).sub_const a).const_mul
      (24 * L))).add ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (12 : ℝ))).deriv.trans
      (by dsimp [p₃]; ring)
  have hd4 : iteratedDeriv 4 p = fun _ ↦ 24 := by
    ext x; rw [iteratedDeriv_succ, hd3]
    have hxa := ((hasDerivAt_id x).sub_const a).const_mul (24 : ℝ)
    exact ((hasDerivAt_const x (-24 * L)).add hxa).deriv.trans (by ring)
  obtain ⟨u, h0a, h0b, h1a, _, _, h2b, _, h3b, h4⟩ := exists_four_of_contDiff (p := 2) hab hp_cd
  have hmem : u ∈ cantileverH4Submodule hab :=
    mem_cantileverH4Submodule_iff.mpr ⟨h0a.trans (by simp [p]),
      h1a.trans (by rw [hd1]; simp [p₁]),
      h2b.trans (by rw [hd2]; dsimp [p₂, L]; ring),
      h3b.trans (by rw [hd3]; dsimp [p₃, L]; ring)⟩
  have htip : trace4Right0L hab (⟨u, hmem⟩ : cantileverH4Submodule hab).val = 3 * (b - a) ^ 4 := by
    change trace4Right0L hab u = 3 * (b - a) ^ 4; rw [h0b]; dsimp [p, L]; ring
  rw [hd4] at h4
  refine ⟨⟨u, hmem⟩, fun hw0 ↦ ?_, htip, h4⟩
  have h0 : trace4Right0L hab (⟨u, hmem⟩ : cantileverH4Submodule hab).val = 0 := by rw [hw0]; simp
  linarith [htip.symm.trans h0, show 0 < 3 * (b - a) ^ 4 by positivity]

end CantileverH4

end Sobolev
