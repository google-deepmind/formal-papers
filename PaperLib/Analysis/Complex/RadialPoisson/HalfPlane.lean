/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Upper Half-Plane Radial-Limit Algebra $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ and Poisson Formula

This module develops the radial-limit bounded holomorphic algebra
$H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ (`Complex.HalfPlaneRadialAlg`) on the closed upper
half-plane `Complex.closedUpperHalfPlane` and its Poisson integral representation:

1. **Closed upper half-plane and vertical shifts**: `Complex.closedUpperHalfPlane`,
   `Complex.ofRealClosedUHP`, `Complex.ofOpenUHPClosed`, `Complex.shiftClosedUHP`,
   `Complex.shiftOpenUHP`, and `Complex.uhpZeroExtend`.
2. **Radial-limit algebra $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$**: `Complex.MemHalfPlaneRadial`
   and the closed unital Banach subalgebra `Complex.HalfPlaneRadialAlg` inside
   `lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞`, with vertical-limit preservation under uniform
   convergence (`Complex.isClosed_halfPlaneRadialAlg`).
3. **Vertical-shift Poisson integral representation and boundary inequalities**:
   `Complex.poissonIntegral_shift_eq_of_memHalfPlaneRadial`,
   `Complex.poissonIntegral_eq_of_memHalfPlaneRadial`, Borel measurability of boundary traces
   (`Complex.measurable_restrict_of_memHalfPlaneRadial`), uniqueness from $\mathbb{C}_+$ or a.e.
   boundary equality (`Complex.eq_of_eqOn_uhp_halfPlaneRadialAlg`,
   `Complex.eq_of_ae_eq_ofReal_halfPlaneRadialAlg`), the boundary supremum norm identity
   (`Complex.norm_le_of_forall_ofReal_norm_le_halfPlaneRadial`,
   `Complex.norm_halfPlaneRadialAlg_eq_iSup_ofReal`), the sum-of-squares Poisson inequality
   (`Complex.tsum_norm_sq_le_of_forall_ofReal_halfPlaneRadial`), and the isometric norm-closed
   embedding into $\ell^\infty(\mathbb{R})$ (`Complex.HalfPlaneRadialAlg.toBoundaryLp`,
   `Complex.isClosed_memHalfPlaneRadial_ofReal`).

## Main declarations

* `Complex.closedUpperHalfPlane`, `Complex.ofRealClosedUHP`, `Complex.ofOpenUHPClosed`,
  `Complex.shiftClosedUHP`, `Complex.shiftOpenUHP`, `Complex.uhpZeroExtend`.
* `Complex.MemHalfPlaneRadial`, `Complex.HalfPlaneRadialAlg`, `Complex.isClosed_halfPlaneRadialAlg`,
  `Complex.instCompleteSpaceHalfPlaneRadialAlg`, `Complex.eq_of_eqOn_uhp_halfPlaneRadialAlg`,
  `Complex.eq_of_ae_eq_ofReal_halfPlaneRadialAlg`.
* `Complex.poissonIntegral_shift_eq_of_memHalfPlaneRadial`,
  `Complex.poissonIntegral_eq_of_memHalfPlaneRadial`,
  `Complex.measurable_restrict_of_memHalfPlaneRadial`,
  `Complex.norm_le_of_forall_ofReal_norm_le_halfPlaneRadial`,
  `Complex.norm_halfPlaneRadialAlg_eq_iSup_ofReal`,
  `Complex.tsum_norm_sq_le_of_forall_ofReal_halfPlaneRadial`,
  `Complex.HalfPlaneRadialAlg.toBoundaryLp`, `Complex.isometry_halfPlaneRadialAlg_toBoundaryLp`,
  `Complex.isClosed_range_halfPlaneRadialAlg_toBoundaryLp`,
  `Complex.isClosed_memHalfPlaneRadial_ofReal`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex

open PaperLib.Analysis.Complex

/-! ### Closed Upper Half-Plane and Vertical Shifts -/

section ClosedUpperHalfPlane

/-- The closed upper half-plane
$\overline{\mathbb{C}_+} = \{z \in \mathbb{C} \mid 0 \le \mathrm{Im}\, z\}$,
defined as the closure of `UpperHalfPlane.upperHalfPlaneSet`. -/
abbrev closedUpperHalfPlane : Set ℂ :=
  closure UpperHalfPlane.upperHalfPlaneSet

/-- Definitional formula for `Complex.closedUpperHalfPlane`. -/
lemma closedUpperHalfPlane_def :
    closedUpperHalfPlane = closure UpperHalfPlane.upperHalfPlaneSet := rfl

/-- Membership in `Complex.closedUpperHalfPlane` is equivalent to `0 ≤ z.im`. -/
lemma mem_closedUpperHalfPlane_iff {z : ℂ} :
    z ∈ closedUpperHalfPlane ↔ 0 ≤ z.im := by
  rw [closedUpperHalfPlane_def, UpperHalfPlane.upperHalfPlaneSet, closure_setOfPred_lt_im]
  rfl

/-- `Complex.closedUpperHalfPlane` is a closed subset of `ℂ`. -/
theorem isClosed_closedUpperHalfPlane : IsClosed closedUpperHalfPlane :=
  isClosed_closure

/-- The open upper half-plane is contained in `Complex.closedUpperHalfPlane`. -/
lemma upperHalfPlaneSet_subset_closedUpperHalfPlane :
    UpperHalfPlane.upperHalfPlaneSet ⊆ closedUpperHalfPlane :=
  subset_closure

/-- Canonical embedding of `ℝ` as the boundary of `Complex.closedUpperHalfPlane`. -/
def ofRealClosedUHP (x : ℝ) : closedUpperHalfPlane :=
  ⟨(x : ℂ), mem_closedUpperHalfPlane_iff.mpr (by simp)⟩

/-- Explicit definition of `Complex.ofRealClosedUHP`. -/
lemma ofRealClosedUHP_def (x : ℝ) :
    ofRealClosedUHP x = ⟨(x : ℂ), mem_closedUpperHalfPlane_iff.mpr (by simp)⟩ := rfl

@[simp, grind =]
lemma coe_ofRealClosedUHP (x : ℝ) : (ofRealClosedUHP x : ℂ) = x := rfl

/-- `Complex.ofRealClosedUHP` is injective. -/
lemma ofRealClosedUHP_injective : Function.Injective ofRealClosedUHP := fun _ _ h ↦
  Complex.ofReal_injective (congrArg (Subtype.val : closedUpperHalfPlane → ℂ) h)

/-- `Complex.ofRealClosedUHP` is an isometry `ℝ → closedUpperHalfPlane`. -/
lemma isometry_ofRealClosedUHP : Isometry ofRealClosedUHP :=
  Isometry.of_dist_eq fun x y ↦ by
    simp [Subtype.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub, Real.dist_eq]

/-- `Complex.ofRealClosedUHP` is continuous. -/
@[continuity, fun_prop]
lemma continuous_ofRealClosedUHP : Continuous ofRealClosedUHP :=
  isometry_ofRealClosedUHP.continuous

instance instNonemptyClosedUpperHalfPlane : Nonempty closedUpperHalfPlane :=
  ⟨ofRealClosedUHP 0⟩

/-- Canonical inclusion of the open upper half-plane into `Complex.closedUpperHalfPlane`. -/
def ofOpenUHPClosed (z : UpperHalfPlane.upperHalfPlaneSet) : closedUpperHalfPlane :=
  ⟨z.val, upperHalfPlaneSet_subset_closedUpperHalfPlane z.property⟩

/-- Explicit definition of `Complex.ofOpenUHPClosed`. -/
lemma ofOpenUHPClosed_def (z : UpperHalfPlane.upperHalfPlaneSet) :
    ofOpenUHPClosed z = ⟨z.val, upperHalfPlaneSet_subset_closedUpperHalfPlane z.property⟩ := rfl

@[simp, grind =]
lemma coe_ofOpenUHPClosed (z : UpperHalfPlane.upperHalfPlaneSet) :
    (ofOpenUHPClosed z : ℂ) = z.val := rfl

/-- `Complex.ofOpenUHPClosed` is injective. -/
lemma ofOpenUHPClosed_injective : Function.Injective ofOpenUHPClosed := fun _ _ h ↦
  Subtype.ext (congrArg (Subtype.val : closedUpperHalfPlane → ℂ) h)

/-- `Complex.ofOpenUHPClosed` is continuous. -/
@[continuity, fun_prop]
lemma continuous_ofOpenUHPClosed : Continuous ofOpenUHPClosed :=
  continuous_subtypeVal.subtype_mk _

/-- Vertical translation `z ↦ z + t * I` on `Complex.closedUpperHalfPlane` for `0 ≤ t`. -/
def shiftClosedUHP (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 ≤ t) :
    closedUpperHalfPlane :=
  ⟨z.val + (t : ℂ) * I, mem_closedUpperHalfPlane_iff.mpr (by
    simpa [Complex.add_im, Complex.mul_im] using
      add_nonneg (mem_closedUpperHalfPlane_iff.mp z.property) ht)⟩

/-- Explicit definition of `Complex.shiftClosedUHP`. -/
lemma shiftClosedUHP_def (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 ≤ t) :
    shiftClosedUHP z ht =
      ⟨z.val + (t : ℂ) * I, mem_closedUpperHalfPlane_iff.mpr (by
        simpa [Complex.add_im, Complex.mul_im] using
          add_nonneg (mem_closedUpperHalfPlane_iff.mp z.property) ht)⟩ := rfl

@[simp, grind =]
lemma coe_shiftClosedUHP (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 ≤ t) :
    (shiftClosedUHP z ht : ℂ) = z.val + (t : ℂ) * I := rfl

@[simp]
lemma shiftClosedUHP_zero (z : closedUpperHalfPlane) : shiftClosedUHP z le_rfl = z :=
  Subtype.ext (by simp)

/-- Vertical translation `z ↦ z + t * I` is continuous on `Complex.closedUpperHalfPlane`. -/
lemma continuous_shiftClosedUHP {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun z : closedUpperHalfPlane ↦ shiftClosedUHP z ht) :=
  (continuous_subtypeVal.add continuous_const).subtype_mk _

/-- Vertical translation `z ↦ z + t * I` from `Complex.closedUpperHalfPlane` into
`UpperHalfPlane.upperHalfPlaneSet` for `0 < t`. -/
def shiftOpenUHP (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 < t) :
    UpperHalfPlane.upperHalfPlaneSet :=
  ⟨z.val + (t : ℂ) * I, by
    change 0 < (z.val + (t : ℂ) * I).im
    simpa [Complex.add_im, Complex.mul_im] using add_pos_of_nonneg_of_pos
      (mem_closedUpperHalfPlane_iff.mp z.property) ht⟩

/-- Explicit definition of `Complex.shiftOpenUHP`. -/
lemma shiftOpenUHP_def (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 < t) :
    shiftOpenUHP z ht = ⟨z.val + (t : ℂ) * I, by
      change 0 < (z.val + (t : ℂ) * I).im
      simpa [Complex.add_im, Complex.mul_im] using add_pos_of_nonneg_of_pos
        (mem_closedUpperHalfPlane_iff.mp z.property) ht⟩ := rfl

@[simp, grind =]
lemma coe_shiftOpenUHP (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 < t) :
    (shiftOpenUHP z ht : ℂ) = z.val + (t : ℂ) * I := rfl

@[simp, grind =]
lemma ofOpenUHPClosed_shiftOpenUHP (z : closedUpperHalfPlane) {t : ℝ} (ht : 0 < t) :
    ofOpenUHPClosed (shiftOpenUHP z ht) = shiftClosedUHP z ht.le := rfl

/-- Extension by zero to `ℂ` of a function defined on `Complex.closedUpperHalfPlane`. -/
noncomputable def uhpZeroExtend (f : closedUpperHalfPlane → ℂ) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ closedUpperHalfPlane then f ⟨z, hz⟩ else 0

/-- Explicit formula for `Complex.uhpZeroExtend`. -/
lemma uhpZeroExtend_def (f : closedUpperHalfPlane → ℂ) (z : ℂ) :
    uhpZeroExtend f z =
      by classical exact if hz : z ∈ closedUpperHalfPlane then f ⟨z, hz⟩ else 0 := rfl

@[grind =]
lemma uhpZeroExtend_of_mem (f : closedUpperHalfPlane → ℂ) {z : ℂ}
    (hz : z ∈ closedUpperHalfPlane) :
    uhpZeroExtend f z = f ⟨z, hz⟩ := by
  classical rw [uhpZeroExtend_def, dite_eq_left hz]

@[grind =]
lemma uhpZeroExtend_of_notMem (f : closedUpperHalfPlane → ℂ) {z : ℂ}
    (hz : z ∉ closedUpperHalfPlane) :
    uhpZeroExtend f z = 0 := by
  classical rw [uhpZeroExtend_def, dite_eq_right hz]

@[simp, grind =]
lemma uhpZeroExtend_coe (f : closedUpperHalfPlane → ℂ) (z : closedUpperHalfPlane) :
    uhpZeroExtend f z.val = f z :=
  uhpZeroExtend_of_mem f z.property

end ClosedUpperHalfPlane

/-! ### The Radial-Limit Bounded Analytic Algebra $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ -/

section HalfPlaneRadialAlg

/-- Predicate characterizing elements of $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$: functions
`f : closedUpperHalfPlane → ℂ` that are uniformly bounded on `closedUpperHalfPlane`, holomorphic on
`UpperHalfPlane.upperHalfPlaneSet`, and satisfy $\lim_{t \to 0^+} f(x + it) = f(x)$ for every
$x \in \mathbb{R}$. -/
def MemHalfPlaneRadial (f : closedUpperHalfPlane → ℂ) : Prop :=
  Memℓp f ∞ ∧
    DifferentiableOn ℂ (uhpZeroExtend f) UpperHalfPlane.upperHalfPlaneSet ∧
    ∀ x : ℝ, Tendsto
      (fun t : ℝ ↦ if ht : 0 < t then f (shiftClosedUHP (ofRealClosedUHP x) ht.le) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (f (ofRealClosedUHP x)))

/-- Definitional characterization of `Complex.MemHalfPlaneRadial`. -/
lemma memHalfPlaneRadial_iff (f : closedUpperHalfPlane → ℂ) :
    MemHalfPlaneRadial f ↔
      Memℓp f ∞ ∧
        DifferentiableOn ℂ (uhpZeroExtend f) UpperHalfPlane.upperHalfPlaneSet ∧
        ∀ x : ℝ, Tendsto
          (fun t : ℝ ↦ if ht : 0 < t then f (shiftClosedUHP (ofRealClosedUHP x) ht.le) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (f (ofRealClosedUHP x))) :=
  Iff.rfl

/-- Every function satisfying `Complex.MemHalfPlaneRadial` lies in $\ell^\infty$. -/
lemma MemHalfPlaneRadial.memℓp {f : closedUpperHalfPlane → ℂ} (hf : MemHalfPlaneRadial f) :
    Memℓp f ∞ := hf.1

/-- Every function satisfying `Complex.MemHalfPlaneRadial` admits a nonnegative uniform bound. -/
lemma MemHalfPlaneRadial.exists_norm_le {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : closedUpperHalfPlane, ‖f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hf.memℓp.bddAbove
  exact ⟨max B 0, le_max_right B 0, fun z ↦ (hB ⟨z, rfl⟩).trans (le_max_left B 0)⟩

/-- Every function satisfying `Complex.MemHalfPlaneRadial` is complex differentiable on
`UpperHalfPlane.upperHalfPlaneSet`. -/
lemma MemHalfPlaneRadial.differentiableOn {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) :
    DifferentiableOn ℂ (uhpZeroExtend f) UpperHalfPlane.upperHalfPlaneSet := hf.2.1

/-- Vertical limit property of `Complex.MemHalfPlaneRadial` at $x \in \mathbb{R}$. -/
lemma MemHalfPlaneRadial.tendsto_vertical {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) (x : ℝ) :
    Tendsto
      (fun t : ℝ ↦ if ht : 0 < t then f (shiftClosedUHP (ofRealClosedUHP x) ht.le) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (f (ofRealClosedUHP x))) := hf.2.2 x

/-- Vertical limit property of `Complex.MemHalfPlaneRadial` at every point $z \in
\overline{\mathbb{C}_+}$. -/
theorem MemHalfPlaneRadial.tendsto_vertical_closedUpperHalfPlane {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) (z : closedUpperHalfPlane) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then f (shiftClosedUHP z ht.le) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
  rcases eq_or_lt_of_le (mem_closedUpperHalfPlane_iff.mp z.property) with h0 | hpos
  · have hz : z = ofRealClosedUHP z.val.re := Subtype.ext (Complex.ext rfl (by simp [h0]))
    rw [hz]
    exact hf.tendsto_vertical z.val.re
  · have hcont : ContinuousAt (uhpZeroExtend f) z.val :=
      hf.differentiableOn.continuousOn.continuousAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hpos)
    have hlim : Tendsto (fun t : ℝ ↦ z.val + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 z.val) := by
      simpa using tendsto_const_nhds.add
        (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const I)
    have hcomp : Tendsto (fun t : ℝ ↦ uhpZeroExtend f (z.val + (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
      simpa only [uhpZeroExtend_coe, Function.comp_def] using hcont.tendsto.comp hlim
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte, ← coe_shiftClosedUHP z ht.le, uhpZeroExtend_coe]

/-- Constant functions satisfy `Complex.MemHalfPlaneRadial`. -/
lemma memHalfPlaneRadial_const (c : ℂ) :
    MemHalfPlaneRadial (fun _ : closedUpperHalfPlane ↦ c) := by
  refine ⟨memℓp_infty ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    (differentiableOn_const c).congr fun z hz ↦
      uhpZeroExtend_of_mem _ (upperHalfPlaneSet_subset_closedUpperHalfPlane hz),
    fun x ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [ht]

lemma memHalfPlaneRadial_zero : MemHalfPlaneRadial (0 : closedUpperHalfPlane → ℂ) :=
  memHalfPlaneRadial_const 0

lemma memHalfPlaneRadial_one : MemHalfPlaneRadial (1 : closedUpperHalfPlane → ℂ) :=
  memHalfPlaneRadial_const 1

/-- Pointwise sum preserves `Complex.MemHalfPlaneRadial`. -/
lemma MemHalfPlaneRadial.add {f g : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) (hg : MemHalfPlaneRadial g) :
    MemHalfPlaneRadial (f + g) := by
  refine ⟨hf.memℓp.add hg.memℓp, (hf.differentiableOn.add hg.differentiableOn).congr fun z hz ↦ ?_,
    fun x ↦ ?_⟩
  · have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    simp only [uhpZeroExtend_of_mem _ hzc, Pi.add_apply]
  · refine ((hf.tendsto_vertical x).add (hg.tendsto_vertical x)).congr fun t ↦ ?_
    by_cases ht : 0 < t <;> simp [ht]

/-- Pointwise negation preserves `Complex.MemHalfPlaneRadial`. -/
lemma MemHalfPlaneRadial.neg {f : closedUpperHalfPlane → ℂ} (hf : MemHalfPlaneRadial f) :
    MemHalfPlaneRadial (-f) := by
  refine ⟨hf.memℓp.neg, hf.differentiableOn.neg.congr fun z hz ↦ ?_, fun x ↦ ?_⟩
  · have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    simp only [uhpZeroExtend_of_mem _ hzc, Pi.neg_apply]
  · refine (hf.tendsto_vertical x).neg.congr fun t ↦ ?_
    by_cases ht : 0 < t <;> simp [ht]

/-- Pointwise difference preserves `Complex.MemHalfPlaneRadial`. -/
lemma MemHalfPlaneRadial.sub {f g : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) (hg : MemHalfPlaneRadial g) :
    MemHalfPlaneRadial (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise product preserves `Complex.MemHalfPlaneRadial`. -/
lemma MemHalfPlaneRadial.mul {f g : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) (hg : MemHalfPlaneRadial g) :
    MemHalfPlaneRadial (f * g) := by
  refine ⟨hf.memℓp.infty_mul hg.memℓp,
    (hf.differentiableOn.mul hg.differentiableOn).congr fun z hz ↦ ?_, fun x ↦ ?_⟩
  · have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    simp only [uhpZeroExtend_of_mem _ hzc, Pi.mul_apply]
  · refine ((hf.tendsto_vertical x).mul (hg.tendsto_vertical x)).congr fun t ↦ ?_
    by_cases ht : 0 < t <;> simp [ht]

/-- Scalar multiplication preserves `Complex.MemHalfPlaneRadial`. -/
lemma MemHalfPlaneRadial.smul (c : ℂ) {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) :
    MemHalfPlaneRadial (c • f) := by
  refine ⟨hf.memℓp.const_smul c, (hf.differentiableOn.const_smul c).congr fun z hz ↦ ?_,
    fun x ↦ ?_⟩
  · have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    simp only [uhpZeroExtend_of_mem _ hzc, Pi.smul_apply, smul_eq_mul]
  · refine ((hf.tendsto_vertical x).const_smul c).congr fun t ↦ ?_
    by_cases ht : 0 < t <;> simp [ht]

/-- The Banach subalgebra $H^\infty_{\mathrm{r}}(\mathbb{C}_+) \subseteq
\ell^\infty(\overline{\mathbb{C}_+})$ of bounded analytic functions with vertical boundary
limits everywhere on $\mathbb{R}$. -/
noncomputable def HalfPlaneRadialAlg :
    Subalgebra ℂ (lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞) where
  carrier := {f : lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞ | MemHalfPlaneRadial f}
  mul_mem' {f g} hf hg := by simpa only [Set.mem_ofPred_eq, FunLike.coe_mul] using hf.mul hg
  one_mem' := by simpa only [Set.mem_ofPred_eq, FunLike.coe_one] using memHalfPlaneRadial_one
  add_mem' {f g} hf hg := by simpa only [Set.mem_ofPred_eq, FunLike.coe_add] using hf.add hg
  zero_mem' := by simpa only [Set.mem_ofPred_eq, FunLike.coe_zero] using memHalfPlaneRadial_zero
  algebraMap_mem' c := by
    have hconst : ⇑(algebraMap ℂ (lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞) c) =
        fun _ : closedUpperHalfPlane ↦ c := by
      ext z; simp [Algebra.algebraMap_eq_smul_one]
    simpa only [Set.mem_ofPred_eq, hconst] using memHalfPlaneRadial_const c

/-- Explicit carrier formula for `Complex.HalfPlaneRadialAlg`. -/
lemma halfPlaneRadialAlg_def :
    (HalfPlaneRadialAlg : Set (lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞)) =
      {f : lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞ | MemHalfPlaneRadial f} := rfl

@[simp, grind =]
lemma mem_halfPlaneRadialAlg_iff {f : lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞} :
    f ∈ HalfPlaneRadialAlg ↔ MemHalfPlaneRadial f := Iff.rfl

/-- `Complex.HalfPlaneRadialAlg` is norm-closed in $\ell^\infty(\overline{\mathbb{C}_+})$. -/
theorem isClosed_halfPlaneRadialAlg :
    IsClosed (HalfPlaneRadialAlg : Set (lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  have hunif : TendstoUniformly (fun n z ↦ F n z) f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z
    rw [dist_comm, dist_eq_norm, ← Pi.sub_apply, ← FunLike.coe_sub]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (F n - f) z).trans_lt
      (by simpa only [dist_eq_norm] using hn)
  have hunifOn : TendstoUniformlyOn (fun n ↦ uhpZeroExtend (F n)) (uhpZeroExtend f) atTop
      UpperHalfPlane.upperHalfPlaneSet := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn z hz
    have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
    rw [uhpZeroExtend_of_mem _ hzc, uhpZeroExtend_of_mem _ hzc]
    exact hn ⟨z, hzc⟩
  refine ⟨lp.memℓp f, hunifOn.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ (hF n).differentiableOn)
    UpperHalfPlane.isOpen_upperHalfPlaneSet, fun x ↦ ?_⟩
  let G : ℕ → ℝ → ℂ := fun n t ↦
    if ht : 0 < t then F n (shiftClosedUHP (ofRealClosedUHP x) ht.le) else 0
  let g : ℝ → ℂ := fun t ↦
    if ht : 0 < t then f (shiftClosedUHP (ofRealClosedUHP x) ht.le) else 0
  have hG_unif : TendstoUniformly G g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn t
    dsimp [G, g]
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceDIte]
      exact hn (shiftClosedUHP (ofRealClosedUHP x) ht.le)
    · simp [ht, hε]
  exact hG_unif.tendsto_of_eventually_tendsto
    (Eventually.of_forall fun n ↦ (hF n).tendsto_vertical x)
    (hunif.tendsto_at (ofRealClosedUHP x))

/-- Complete Banach-algebra instance on $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$. -/
instance instCompleteSpaceHalfPlaneRadialAlg : CompleteSpace HalfPlaneRadialAlg :=
  isClosed_halfPlaneRadialAlg.completeSpace_coe

/-- Construct an element of `Complex.HalfPlaneRadialAlg` from a function satisfying
`Complex.MemHalfPlaneRadial`. -/
noncomputable def HalfPlaneRadialAlg.of {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) : HalfPlaneRadialAlg :=
  ⟨⟨f, hf.memℓp⟩, hf⟩

@[simp, grind =]
lemma HalfPlaneRadialAlg.of_apply {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) (z : closedUpperHalfPlane) :
    (HalfPlaneRadialAlg.of hf).val z = f z := rfl

/-- Pointwise evaluation bound `‖f.1 z‖ ≤ ‖f‖` for `f : Complex.HalfPlaneRadialAlg`. -/
lemma norm_halfPlaneRadialAlg_apply_le (f : HalfPlaneRadialAlg) (z : closedUpperHalfPlane) :
    ‖f.val z‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.val z

/-- Two elements of `Complex.HalfPlaneRadialAlg` agreeing on `UpperHalfPlane.upperHalfPlaneSet`
are equal on all of `Complex.closedUpperHalfPlane`. -/
theorem eq_of_eqOn_uhp_halfPlaneRadialAlg {f g : HalfPlaneRadialAlg}
    (h : ∀ z : UpperHalfPlane.upperHalfPlaneSet,
      f.val (ofOpenUHPClosed z) = g.val (ofOpenUHPClosed z)) : f = g := by
  apply Subtype.ext; apply lp.ext; funext z
  rcases eq_or_lt_of_le (mem_closedUpperHalfPlane_iff.mp z.property) with h0 | hpos
  · have hz : z = ofRealClosedUHP z.val.re :=
      Subtype.ext (Complex.ext rfl (by simp [h0]))
    rw [hz]
    have hfg : (fun t : ℝ ↦
          if ht : 0 < t then f.val (shiftClosedUHP (ofRealClosedUHP z.val.re) ht.le) else 0) =
        fun t : ℝ ↦
          if ht : 0 < t then g.val (shiftClosedUHP (ofRealClosedUHP z.val.re) ht.le) else 0 := by
      funext t
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]
        exact h (shiftOpenUHP (ofRealClosedUHP z.val.re) ht)
      · simp [ht]
    exact tendsto_nhds_unique (f.property.tendsto_vertical z.val.re)
      (hfg ▸ g.property.tendsto_vertical z.val.re)
  · exact h ⟨z.val, hpos⟩

end HalfPlaneRadialAlg

/-! ### Poisson Representation, Measurability, Supremum Norm, and $L^2$ Inequalities -/

section PoissonRepresentation

private lemma continuousOn_shift_uhpZeroExtend {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun z : ℂ ↦ uhpZeroExtend f (z + (δ : ℂ) * I)) {z : ℂ | 0 ≤ z.im} ∧
      HarmonicOnNhd (fun z : ℂ ↦ (uhpZeroExtend f (z + (δ : ℂ) * I)).re) {z : ℂ | 0 < z.im} ∧
      HarmonicOnNhd (fun z : ℂ ↦ (uhpZeroExtend f (z + (δ : ℂ) * I)).im) {z : ℂ | 0 < z.im} := by
  let U : Set ℂ := {z : ℂ | -δ < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hmaps : MapsTo (fun z : ℂ ↦ z + (δ : ℂ) * I) U UpperHalfPlane.upperHalfPlaneSet :=
    fun z hz ↦ by
      change 0 < (z + (δ : ℂ) * I).im
      have hzim : -δ < z.im := hz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ uhpZeroExtend f (z + (δ : ℂ) * I)) U :=
    hf.differentiableOn.comp (differentiableOn_id.add (differentiableOn_const _)) hmaps
  have hana : AnalyticOnNhd ℂ (fun z : ℂ ↦ uhpZeroExtend f (z + (δ : ℂ) * I)) U :=
    (analyticOnNhd_iff_differentiableOn hU_open).mpr hdiff
  refine ⟨hana.continuousOn.mono fun z (hz : 0 ≤ z.im) ↦ ?_,
    fun z (hz : 0 < z.im) ↦ (hana z ?_).harmonicAt_re,
    fun z (hz : 0 < z.im) ↦ (hana z ?_).harmonicAt_im⟩
  · change -δ < z.im; linarith
  · change -δ < z.im; linarith
  · change -δ < z.im; linarith

/-- **Vertical-shift Poisson integral representation**: for `f` satisfying `MemHalfPlaneRadial` and
any `δ > 0`, `f (w + δ * I)` equals the Poisson integral of `t ↦ f (t + δ * I)` for `0 < w.im`. -/
theorem poissonIntegral_shift_eq_of_memHalfPlaneRadial {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : 0 < w.im) :
    f (shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ hδ.le) =
      ∫ t : ℝ, (poissonKernelUHP w t : ℂ) *
        f (shiftClosedUHP (ofRealClosedUHP t) hδ.le) := by
  let g : ℂ → ℂ := fun z ↦ uhpZeroExtend f (z + (δ : ℂ) * I)
  obtain ⟨hg_cont, hre_harm, him_harm⟩ := continuousOn_shift_uhpZeroExtend hf hδ
  obtain ⟨B, _, hB⟩ := hf.exists_norm_le
  have hg_bdd : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ B := fun z hz ↦ by
    have hmem : z + (δ : ℂ) * I ∈ closedUpperHalfPlane := by
      rw [mem_closedUpperHalfPlane_iff, Complex.add_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero]
      linarith
    simpa only [g, uhpZeroExtend_of_mem _ hmem] using hB ⟨z + (δ : ℂ) * I, hmem⟩
  have hre_eq : (g w).re = ∫ x : ℝ, poissonKernelUHP w x * (g x).re :=
    harmonic_eq_poissonIntegral_of_bounded (v := fun z : ℂ ↦ (g z).re)
      hre_harm (Complex.continuous_re.comp_continuousOn hg_cont)
      (fun z hz ↦ (Complex.abs_re_le_norm (g z)).trans (hg_bdd z hz)) hw
  have him_eq : (g w).im = ∫ x : ℝ, poissonKernelUHP w x * (g x).im :=
    harmonic_eq_poissonIntegral_of_bounded (v := fun z : ℂ ↦ (g z).im)
      him_harm (Complex.continuous_im.comp_continuousOn hg_cont)
      (fun z hz ↦ (Complex.abs_im_le_norm (g z)).trans (hg_bdd z hz)) hw
  have hint_P := integrable_poissonKernelUHP hw
  have hg_real_cont : Continuous (fun t : ℝ ↦ g t) :=
    hg_cont.comp_continuous Complex.continuous_ofReal fun t ↦ by simp
  have hint_Pg : Integrable (fun t : ℝ ↦ (poissonKernelUHP w t : ℂ) * g t) := by
    refine (hint_P.const_mul B).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hint_P.aestronglyMeasurable).mul
        hg_real_cont.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hw t),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bdd t (by simp)) (poissonKernelUHP_nonneg hw t)
  have hgw_eq : g w = ∫ t : ℝ, (poissonKernelUHP w t : ℂ) * g t := by
    apply Complex.ext
    · rw [hre_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_Pg]
      exact integral_congr_ae (.of_forall fun t ↦ by simp [Complex.reCLM_apply])
    · rw [him_eq, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_Pg]
      exact integral_congr_ae (.of_forall fun t ↦ by simp [Complex.imCLM_apply])
  have hlhs : g w = f (shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ hδ.le) := by
    dsimp [g]
    rw [← coe_shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ hδ.le, uhpZeroExtend_coe]
  rw [← hlhs, hgw_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp [g]
  rw [← coe_ofRealClosedUHP t, ← coe_shiftClosedUHP (ofRealClosedUHP t) hδ.le, uhpZeroExtend_coe]

/-- **Borel measurability of boundary traces** of functions in
$H^\infty_{\mathrm{r}}(\mathbb{C}_+)$. -/
theorem measurable_restrict_of_memHalfPlaneRadial {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) :
    Measurable (fun x : ℝ ↦ f (ofRealClosedUHP x)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun _ ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hδ_pos)
  refine measurable_of_tendsto_metrizable (f := fun n x ↦
      f (shiftClosedUHP (ofRealClosedUHP x) (hδ_pos n).le)) (fun n ↦ ?_) ?_
  · refine Continuous.measurable ?_
    have hcont_shift : Continuous (fun x : ℝ ↦ (x : ℂ) + (δ n : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have heq : (fun x : ℝ ↦ f (shiftClosedUHP (ofRealClosedUHP x) (hδ_pos n).le)) =
        fun x : ℝ ↦ uhpZeroExtend f ((x : ℂ) + (δ n : ℂ) * I) := by
      funext x
      rw [← coe_ofRealClosedUHP x, ← coe_shiftClosedUHP (ofRealClosedUHP x) (hδ_pos n).le,
        uhpZeroExtend_coe]
    rw [heq]
    exact hf.differentiableOn.continuousOn.comp_continuous hcont_shift fun x ↦ by
      change 0 < ((x : ℂ) + (δ n : ℂ) * I).im
      simpa using hδ_pos n
  · rw [tendsto_pi_nhds]
    intro x
    exact ((hf.tendsto_vertical x).comp hδ_lim).congr fun n ↦ dite_eq_left (hδ_pos n)

/-- **Poisson integral representation** for `f` satisfying `Complex.MemHalfPlaneRadial`:
$f(w) = \int_{-\infty}^\infty P_w(t) f(t)\,dt$ for every $w \in \mathbb{C}_+$. -/
theorem poissonIntegral_eq_of_memHalfPlaneRadial {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {w : ℂ} (hw : 0 < w.im) :
    f ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ =
      ∫ t : ℝ, (poissonKernelUHP w t : ℂ) * f (ofRealClosedUHP t) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun _ ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hδ_pos)
  have hδ_zero : Tendsto δ atTop (𝓝 (0 : ℝ)) := hδ_lim.mono_right nhdsWithin_le_nhds
  obtain ⟨B, _, hB⟩ := hf.exists_norm_le
  have hint_P := integrable_poissonKernelUHP hw
  have hrhs : Tendsto (fun n : ℕ ↦
      ∫ t : ℝ, (poissonKernelUHP w t : ℂ) *
        f (shiftClosedUHP (ofRealClosedUHP t) (hδ_pos n).le))
      atTop (𝓝 (∫ t : ℝ, (poissonKernelUHP w t : ℂ) * f (ofRealClosedUHP t))) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ B * poissonKernelUHP w t)
      (fun n ↦ ?_) (hint_P.const_mul B) (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · have hcont_t : Continuous (fun t : ℝ ↦
          f (shiftClosedUHP (ofRealClosedUHP t) (hδ_pos n).le)) := by
        have heq : (fun t : ℝ ↦ f (shiftClosedUHP (ofRealClosedUHP t) (hδ_pos n).le)) =
            fun t : ℝ ↦ uhpZeroExtend f ((t : ℂ) + (δ n : ℂ) * I) := by
          funext t
          rw [← coe_ofRealClosedUHP t, ← coe_shiftClosedUHP (ofRealClosedUHP t) (hδ_pos n).le,
            uhpZeroExtend_coe]
        rw [heq]
        exact hf.differentiableOn.continuousOn.comp_continuous
          (Complex.continuous_ofReal.add continuous_const) fun t ↦ by
            change 0 < ((t : ℂ) + (δ n : ℂ) * I).im
            simpa using hδ_pos n
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hint_P.aestronglyMeasurable).mul
        hcont_t.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hw t),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _) (poissonKernelUHP_nonneg hw t)
    · have ht : Tendsto (fun n ↦ f (shiftClosedUHP (ofRealClosedUHP t) (hδ_pos n).le))
          atTop (𝓝 (f (ofRealClosedUHP t))) :=
        ((hf.tendsto_vertical t).comp hδ_lim).congr fun n ↦ dite_eq_left (hδ_pos n)
      exact tendsto_const_nhds.mul ht
  have hlhs : Tendsto (fun n : ℕ ↦
      f (shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ (hδ_pos n).le))
      atTop (𝓝 (f ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩)) := by
    have hcont_w : ContinuousAt (uhpZeroExtend f) w :=
      hf.differentiableOn.continuousOn.continuousAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
    have hw_lim : Tendsto (fun n : ℕ ↦ w + (δ n : ℂ) * I) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        hδ_zero).mul_const I)
    have heq : (fun n : ℕ ↦
          f (shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ (hδ_pos n).le)) =
        fun n : ℕ ↦ uhpZeroExtend f (w + (δ n : ℂ) * I) := by
      funext n
      rw [← coe_shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ (hδ_pos n).le,
        uhpZeroExtend_coe]
    rw [heq, ← uhpZeroExtend_of_mem f (mem_closedUpperHalfPlane_iff.mpr hw.le)]
    exact hcont_w.tendsto.comp hw_lim
  have heq_seq : (fun n : ℕ ↦
      f (shiftClosedUHP ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ (hδ_pos n).le)) =
      fun n : ℕ ↦ ∫ t : ℝ, (poissonKernelUHP w t : ℂ) *
        f (shiftClosedUHP (ofRealClosedUHP t) (hδ_pos n).le) :=
    funext fun n ↦ poissonIntegral_shift_eq_of_memHalfPlaneRadial hf (hδ_pos n) hw
  exact tendsto_nhds_unique hlhs (heq_seq ▸ hrhs)

/-- Integrability of $t \mapsto P_w(t) f(t)$ for `f` satisfying `Complex.MemHalfPlaneRadial` and
`0 < w.im`. -/
theorem integrable_poissonKernelUHP_mul_ofReal {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ (poissonKernelUHP w t : ℂ) * f (ofRealClosedUHP t)) := by
  obtain ⟨B, _, hB⟩ := hf.exists_norm_le
  have hint_P := integrable_poissonKernelUHP hw
  refine (hint_P.const_mul B).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hint_P.aestronglyMeasurable).mul
      (measurable_restrict_of_memHalfPlaneRadial hf).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hw t),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (poissonKernelUHP_nonneg hw t)

/-- **Almost-everywhere boundary uniqueness** on $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$:
two elements whose real-line traces agree almost everywhere on $\mathbb{R}$ are identical on
$\overline{\mathbb{C}_+}$. -/
theorem eq_of_ae_eq_ofReal_halfPlaneRadialAlg {f g : HalfPlaneRadialAlg}
    (h : (fun t : ℝ ↦ f.val (ofRealClosedUHP t)) =ᵐ[volume] fun t : ℝ ↦ g.val (ofRealClosedUHP t)) :
    f = g := by
  refine eq_of_eqOn_uhp_halfPlaneRadialAlg fun w ↦ ?_
  have hw : 0 < w.val.im := w.property
  have hof : ofOpenUHPClosed w = ⟨w.val, mem_closedUpperHalfPlane_iff.mpr hw.le⟩ := rfl
  rw [hof, poissonIntegral_eq_of_memHalfPlaneRadial f.property hw,
    poissonIntegral_eq_of_memHalfPlaneRadial g.property hw]
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- **Boundary supremum principle** for $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$: if
$\|f(x)\| \le M$ for all $x \in \mathbb{R}$, then $\|f(z)\| \le M$ for all
$z \in \overline{\mathbb{C}_+}$. -/
theorem norm_le_of_forall_ofReal_norm_le_halfPlaneRadial {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {M : ℝ} (hM : ∀ x : ℝ, ‖f (ofRealClosedUHP x)‖ ≤ M)
    (z : closedUpperHalfPlane) : ‖f z‖ ≤ M := by
  rcases eq_or_lt_of_le (mem_closedUpperHalfPlane_iff.mp z.property) with h0 | hpos
  · have hz : z = ofRealClosedUHP z.val.re := Subtype.ext (Complex.ext rfl (by simp [h0]))
    rw [hz]
    exact hM z.val.re
  · have hz_eq : z = ⟨z.val, mem_closedUpperHalfPlane_iff.mpr hpos.le⟩ := rfl
    rw [hz_eq, poissonIntegral_eq_of_memHalfPlaneRadial hf hpos]
    have hint_P := integrable_poissonKernelUHP hpos
    have hint_Pf := integrable_poissonKernelUHP_mul_ofReal hf hpos
    calc ‖∫ t : ℝ, (poissonKernelUHP z.val t : ℂ) * f (ofRealClosedUHP t)‖
        ≤ ∫ t : ℝ, ‖(poissonKernelUHP z.val t : ℂ) * f (ofRealClosedUHP t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, poissonKernelUHP z.val t * M := by
          refine integral_mono hint_Pf.norm (hint_P.mul_const M) fun t ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (poissonKernelUHP_nonneg hpos t)]
          exact mul_le_mul_of_nonneg_left (hM t) (poissonKernelUHP_nonneg hpos t)
      _ = M := by rw [integral_mul_const, integral_poissonKernelUHP hpos, one_mul]

/-- **Boundary supremum norm identity** on $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$:
$\|f\|_{H^\infty_{\mathrm{r}}} = \sup_{x \in \mathbb{R}} \|f(x)\|$. -/
theorem norm_halfPlaneRadialAlg_eq_iSup_ofReal (f : HalfPlaneRadialAlg) :
    ‖f‖ = ⨆ x : ℝ, ‖f.val (ofRealClosedUHP x)‖ := by
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖f.val (ofRealClosedUHP x)‖) :=
    ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact norm_halfPlaneRadialAlg_apply_le f (ofRealClosedUHP x)⟩
  refine le_antisymm ?_ (ciSup_le fun x ↦ norm_halfPlaneRadialAlg_apply_le f (ofRealClosedUHP x))
  refine lp.norm_le_of_forall_le (Real.iSup_nonneg fun x ↦ norm_nonneg _) fun z ↦ ?_
  exact norm_le_of_forall_ofReal_norm_le_halfPlaneRadial f.property (fun x ↦ le_ciSup hbdd x) z

/-- Canonical boundary restriction homomorphism
$H^\infty_{\mathrm{r}}(\mathbb{C}_+) \hookrightarrow \ell^\infty(\mathbb{R})$. -/
noncomputable def HalfPlaneRadialAlg.toBoundaryLp :
    HalfPlaneRadialAlg →ₐ[ℂ] lp (fun _ : ℝ ↦ ℂ) ∞ where
  toFun f := ⟨fun x : ℝ ↦ f.val (ofRealClosedUHP x), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨x, rfl⟩; exact norm_halfPlaneRadialAlg_apply_le f (ofRealClosedUHP x)⟩⟩
  map_one' := by apply lp.ext; funext x; rfl
  map_mul' _ _ := by apply lp.ext; funext x; rfl
  map_zero' := by apply lp.ext; funext x; rfl
  map_add' _ _ := by apply lp.ext; funext x; rfl
  commutes' c := by
    apply lp.ext; funext x
    simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
lemma HalfPlaneRadialAlg.toBoundaryLp_apply (f : HalfPlaneRadialAlg) (x : ℝ) :
    HalfPlaneRadialAlg.toBoundaryLp f x = f.val (ofRealClosedUHP x) := rfl

/-- Boundary restriction `Complex.HalfPlaneRadialAlg.toBoundaryLp` preserves the supremum norm. -/
theorem norm_halfPlaneRadialAlg_toBoundaryLp (f : HalfPlaneRadialAlg) :
    ‖HalfPlaneRadialAlg.toBoundaryLp f‖ = ‖f‖ := by
  rw [norm_halfPlaneRadialAlg_eq_iSup_ofReal f, lp.norm_eq_ciSup]
  rfl

/-- Boundary restriction
$H^\infty_{\mathrm{r}}(\mathbb{C}_+) \hookrightarrow \ell^\infty(\mathbb{R})$
is an isometry. -/
theorem isometry_halfPlaneRadialAlg_toBoundaryLp :
    Isometry HalfPlaneRadialAlg.toBoundaryLp :=
  Isometry.of_dist_eq fun f g ↦ by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub HalfPlaneRadialAlg.toBoundaryLp f g]
    exact norm_halfPlaneRadialAlg_toBoundaryLp (f - g)

/-- The image of $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ in $\ell^\infty(\mathbb{R})$ is
norm-closed. -/
theorem isClosed_range_halfPlaneRadialAlg_toBoundaryLp :
    IsClosed (Set.range HalfPlaneRadialAlg.toBoundaryLp) :=
  isometry_halfPlaneRadialAlg_toBoundaryLp.isClosedEmbedding.isClosed_range

private lemma integrable_poissonKernelUHP_mul_norm_sq {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖ ^ 2) := by
  obtain ⟨B, _, hB⟩ := hf.exists_norm_le
  have hint_P := integrable_poissonKernelUHP hw
  refine (hint_P.const_mul (B ^ 2)).mono'
    (hint_P.aestronglyMeasurable.mul
      ((measurable_restrict_of_memHalfPlaneRadial hf).norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw t),
    abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB _) 2)
    (poissonKernelUHP_nonneg hw t)

private lemma norm_sq_le_poissonIntegral_norm_sq {f : closedUpperHalfPlane → ℂ}
    (hf : MemHalfPlaneRadial f) {w : ℂ} (hw : 0 < w.im) :
    ‖f ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩‖ ^ 2 ≤
      ∫ t : ℝ, poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖ ^ 2 := by
  obtain ⟨B, _, hB⟩ := hf.exists_norm_le
  have hint_P := integrable_poissonKernelUHP hw
  have hmeas_n : Measurable (fun t : ℝ ↦ ‖f (ofRealClosedUHP t)‖) :=
    (measurable_restrict_of_memHalfPlaneRadial hf).norm
  have hint_norm : Integrable (fun t : ℝ ↦ poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖) :=
    (hint_P.const_mul B).mono' (hint_P.aestronglyMeasurable.mul hmeas_n.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw t),
          abs_of_nonneg (norm_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB _) (poissonKernelUHP_nonneg hw t))
  let c : ℝ := ∫ t : ℝ, poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖
  have hfw_le_c : ‖f ⟨w, mem_closedUpperHalfPlane_iff.mpr hw.le⟩‖ ≤ c := by
    rw [poissonIntegral_eq_of_memHalfPlaneRadial hf hw]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hw t)]
  have hvar_nonneg : 0 ≤
      ∫ t : ℝ, poissonKernelUHP w t * (‖f (ofRealClosedUHP t)‖ - c) ^ 2 :=
    integral_nonneg fun t ↦ mul_nonneg (poissonKernelUHP_nonneg hw t) (sq_nonneg _)
  let f₁ : ℝ → ℝ := fun t ↦ poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖ ^ 2
  let f₂ : ℝ → ℝ := fun t ↦ (2 * c) * (poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖)
  let f₃ : ℝ → ℝ := fun t ↦ c ^ 2 * poissonKernelUHP w t
  have hexpand : (fun t : ℝ ↦ poissonKernelUHP w t * (‖f (ofRealClosedUHP t)‖ - c) ^ 2) =
      fun t : ℝ ↦ (f₁ t - f₂ t) + f₃ t := by
    funext t; dsimp only [f₁, f₂, f₃]; ring
  have hf₁_int : Integrable f₁ := integrable_poissonKernelUHP_mul_norm_sq hf hw
  have hf₂_int : Integrable f₂ := hint_norm.const_mul (2 * c)
  have hf₃_int : Integrable f₃ := hint_P.const_mul (c ^ 2)
  rw [hexpand, integral_add (f := fun t : ℝ ↦ f₁ t - f₂ t) (hf₁_int.sub hf₂_int) hf₃_int,
    integral_sub hf₁_int hf₂_int] at hvar_nonneg
  have hf₂_eq : ∫ t : ℝ, f₂ t = 2 * c * c := by
    dsimp [f₂]; rw [integral_const_mul]
  have hf₃_eq : ∫ t : ℝ, f₃ t = c ^ 2 := by
    dsimp [f₃]; rw [integral_const_mul, integral_poissonKernelUHP hw, mul_one]
  rw [hf₂_eq, hf₃_eq] at hvar_nonneg
  have hcs : c ^ 2 ≤ ∫ t : ℝ, poissonKernelUHP w t * ‖f (ofRealClosedUHP t)‖ ^ 2 := by
    change c ^ 2 ≤ ∫ t : ℝ, f₁ t
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hfw_le_c 2).trans hcs

/-- **Sum-of-squares Poisson inequality** for $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$:
if $\sum_{n=0}^\infty \|f_n(x)\|^2 \le M^2$ for every $x \in \mathbb{R}$, then
$\sum_{n=0}^\infty \|f_n(z)\|^2 \le M^2$ for every $z \in \overline{\mathbb{C}_+}$. -/
theorem tsum_norm_sq_le_of_forall_ofReal_halfPlaneRadial
    {f : ℕ → closedUpperHalfPlane → ℂ} (hf : ∀ n : ℕ, MemHalfPlaneRadial (f n)) {M : ℝ}
    (hsum : ∀ x : ℝ, Summable (fun n ↦ ‖f n (ofRealClosedUHP x)‖ ^ 2) ∧
      ∑' n, ‖f n (ofRealClosedUHP x)‖ ^ 2 ≤ M ^ 2)
    (z : closedUpperHalfPlane) :
    Summable (fun n ↦ ‖f n z‖ ^ 2) ∧ ∑' n, ‖f n z‖ ^ 2 ≤ M ^ 2 := by
  rcases eq_or_lt_of_le (mem_closedUpperHalfPlane_iff.mp z.property) with h0 | hpos
  · have hz : z = ofRealClosedUHP z.val.re := Subtype.ext (Complex.ext rfl (by simp [h0]))
    rw [hz]
    exact hsum z.val.re
  · have hint_term : ∀ n : ℕ,
        Integrable (fun t : ℝ ↦ poissonKernelUHP z.val t * ‖f n (ofRealClosedUHP t)‖ ^ 2) :=
      fun n ↦ integrable_poissonKernelUHP_mul_norm_sq (hf n) hpos
    have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖f n z‖ ^ 2 ≤ M ^ 2 := fun N ↦ by
      have hz_eq : z = ⟨z.val, mem_closedUpperHalfPlane_iff.mpr hpos.le⟩ := rfl
      calc ∑ n ∈ Finset.range N, ‖f n z‖ ^ 2
          ≤ ∑ n ∈ Finset.range N,
              ∫ t : ℝ, poissonKernelUHP z.val t * ‖f n (ofRealClosedUHP t)‖ ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ by
              rw [hz_eq]; exact norm_sq_le_poissonIntegral_norm_sq (hf n) hpos
        _ = ∫ t : ℝ, ∑ n ∈ Finset.range N,
              poissonKernelUHP z.val t * ‖f n (ofRealClosedUHP t)‖ ^ 2 :=
            (integral_finsetSum (Finset.range N) fun n _ ↦ hint_term n).symm
        _ ≤ ∫ t : ℝ, poissonKernelUHP z.val t * M ^ 2 := by
            refine integral_mono
              (integrable_finsetSum (Finset.range N) fun n _ ↦ hint_term n)
              ((integrable_poissonKernelUHP hpos).mul_const (M ^ 2)) fun t ↦ ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (poissonKernelUHP_nonneg hpos t)
            exact ((hsum t).1.sum_le_tsum (Finset.range N) fun n _ ↦ sq_nonneg _).trans
              (hsum t).2
        _ = M ^ 2 := by rw [integral_mul_const, integral_poissonKernelUHP hpos, one_mul]
    have hsumm : Summable (fun n : ℕ ↦ ‖f n z‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hfin⟩

/-- **Boundary uniform-limit completeness** for $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$:
if a sequence $f_k \in H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ converges uniformly on $\mathbb{R}$
to $g : \mathbb{R} \to \mathbb{C}$, then $g$ is the boundary trace of some
$f \in H^\infty_{\mathrm{r}}(\mathbb{C}_+)$. -/
theorem isClosed_memHalfPlaneRadial_ofReal {f : ℕ → HalfPlaneRadialAlg} {g : ℝ → ℂ}
    (hunif : TendstoUniformly (fun k x ↦ (f k).val (ofRealClosedUHP x)) g atTop) :
    ∃ h : HalfPlaneRadialAlg, ∀ x : ℝ, h.val (ofRealClosedUHP x) = g x := by
  have hcauchy_bdry : CauchySeq (fun k ↦ HalfPlaneRadialAlg.toBoundaryLp (f k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (ε / 4) (by positivity))
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖HalfPlaneRadialAlg.toBoundaryLp (f k) - HalfPlaneRadialAlg.toBoundaryLp (f m)‖ ≤
        ε / 2 := by
      refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
      change ‖(f k).val (ofRealClosedUHP x) - (f m).val (ofRealClosedUHP x)‖ ≤ ε / 2
      have hk' := hN k hk x
      have hm' := hN m hm x
      rw [dist_eq_norm] at hk' hm'
      calc ‖(f k).val (ofRealClosedUHP x) - (f m).val (ofRealClosedUHP x)‖
          = ‖((f k).val (ofRealClosedUHP x) - g x) + (g x - (f m).val (ofRealClosedUHP x))‖ := by
            congr 1; ring
        _ ≤ ‖(f k).val (ofRealClosedUHP x) - g x‖ + ‖g x - (f m).val (ofRealClosedUHP x)‖ :=
            norm_add_le _ _
        _ = ‖g x - (f k).val (ofRealClosedUHP x)‖ + ‖g x - (f m).val (ofRealClosedUHP x)‖ := by
            rw [norm_sub_rev ((f k).val (ofRealClosedUHP x)) (g x)]
        _ ≤ ε / 4 + ε / 4 := add_le_add hk'.le hm'.le
        _ = ε / 2 := by ring
    exact hle.trans_lt (half_lt_self hε)
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff] at hcauchy_bdry ⊢
    simpa only [isometry_halfPlaneRadialAlg_toBoundaryLp.dist_eq] using hcauchy_bdry
  obtain ⟨h, hh⟩ := CompleteSpace.complete hcauchy
  refine ⟨h, fun x ↦ ?_⟩
  have heval : Continuous (fun u : HalfPlaneRadialAlg ↦ u.val (ofRealClosedUHP x)) :=
    (lp.lipschitzWith_one_eval ∞ (ofRealClosedUHP x)).continuous.comp
      continuous_subtypeVal
  exact tendsto_nhds_unique ((heval.tendsto h).comp hh) (hunif.tendsto_at x)

end PoissonRepresentation

end Complex
