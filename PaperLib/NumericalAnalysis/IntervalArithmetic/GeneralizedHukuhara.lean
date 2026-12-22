module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Generalized Hukuhara Interval Calculus

Generalized Hukuhara ($gH$) difference, $LU$-orders, interval and vector norms, interval inner
products, $gH$-continuity, $gH$-Lipschitz continuity, $gH$-differentiability on normed spaces and
`EuclideanSpace ℝ (Fin n)`, and extended interval functions (`E → WithTop RealInterval`),
including convexity, lower semicontinuity, interior local $gH$-Lipschitz regularity, and existence
of finite forward directional $gH$-derivatives in the interior of the effective domain.

## Main declarations

- `NumericalAnalysis.RealInterval.gHSub`, `NumericalAnalysis.RealInterval.leLU`,
  `NumericalAnalysis.RealInterval.ltLU`, `NumericalAnalysis.RealInterval.strictLtLU`,
  `NumericalAnalysis.RealInterval.ivfNorm`, `NumericalAnalysis.RealInterval.add_gHSub_add_eq`,
  `NumericalAnalysis.RealInterval.exists_add_gHSub_add_ne`.
- `NumericalAnalysis.ivfVecNorm`, `NumericalAnalysis.ivfDot`,
  `NumericalAnalysis.ivfDot_lo_eq`, `NumericalAnalysis.ivfDot_hi_eq`,
  `NumericalAnalysis.abs_ivfDot_hi_sub_le`.
- `NumericalAnalysis.GHContinuousAt`, `NumericalAnalysis.GHLipschitzOn`,
  `NumericalAnalysis.HasGHDerivAt`, `NumericalAnalysis.HasGHDirDerivAt`,
  `NumericalAnalysis.HasGHGradAt`, `NumericalAnalysis.IsGHLinear`,
  `NumericalAnalysis.HasGHDiffAt`, `NumericalAnalysis.HasGHDiffAt.eq_ivfDot`.
- `NumericalAnalysis.extLo`, `NumericalAnalysis.extHi`, `NumericalAnalysis.extAdd`,
  `NumericalAnalysis.extLeLU`, `NumericalAnalysis.extLtLU`, `NumericalAnalysis.extDom`,
  `NumericalAnalysis.extVal`, `NumericalAnalysis.IsProperExtIVF`,
  `NumericalAnalysis.IsConvexExtIVF`, `NumericalAnalysis.IsGHLowerSemicontinuousAt`,
  `NumericalAnalysis.convex_extIVF_locally_gHLipschitzOn_interior`,
  `NumericalAnalysis.convex_extIVF_exists_ghDirDeriv_le`,
  `NumericalAnalysis.not_exists_ghDirDeriv_at_boundary_sqrt`.

## References

* Wei Liu, Muhammad Aamir Ali, Yanrong An, *New Interval Calculus with Application to Interval
  Differential Equations*, arXiv:2511.21696 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal Topology

namespace NumericalAnalysis

noncomputable section

namespace RealInterval

/-! ### Generalized Hukuhara difference -/

/-- Generalized Hukuhara difference `I ⊖_{gH} J = [min (I.lo - J.lo) (I.hi - J.hi),
max (I.lo - J.lo) (I.hi - J.hi)]`. -/
def gHSub (I J : RealInterval) : RealInterval :=
  ⟨Min.min (I.lo - J.lo) (I.hi - J.hi), Max.max (I.lo - J.lo) (I.hi - J.hi), min_le_max⟩

/-- Definitional formula for the generalized Hukuhara difference. -/
theorem gHSub_def (I J : RealInterval) :
    I.gHSub J =
      ⟨Min.min (I.lo - J.lo) (I.hi - J.hi),
        Max.max (I.lo - J.lo) (I.hi - J.hi), min_le_max⟩ :=
  rfl

/-- Lower endpoint of `I.gHSub J`. -/
@[simp, grind =]
lemma gHSub_lo (I J : RealInterval) :
    (I.gHSub J).lo = Min.min (I.lo - J.lo) (I.hi - J.hi) := rfl

/-- Upper endpoint of `I.gHSub J`. -/
@[simp, grind =]
lemma gHSub_hi (I J : RealInterval) :
    (I.gHSub J).hi = Max.max (I.lo - J.lo) (I.hi - J.hi) := rfl

/-- Generalized Hukuhara difference of an interval with itself is `[0, 0]`. -/
@[simp]
theorem gHSub_self (I : RealInterval) : I.gHSub I = singleton 0 := by
  ext <;> simp

/-- Lower endpoint of `I.gHSub (singleton x)`. -/
theorem gHSub_singleton_lo (I : RealInterval) (x : ℝ) :
    (I.gHSub (singleton x)).lo = I.lo - x := by
  simp [min_eq_left (sub_le_sub I.le (le_refl x))]

/-- Upper endpoint of `I.gHSub (singleton x)`. -/
theorem gHSub_singleton_hi (I : RealInterval) (x : ℝ) :
    (I.gHSub (singleton x)).hi = I.hi - x := by
  simp [max_eq_right (sub_le_sub I.le (le_refl x))]

/-- Subtracting a singleton `singleton x` in the `gH`-sense shifts both endpoints by `-x`. -/
theorem gHSub_singleton (I : RealInterval) (x : ℝ) :
    I.gHSub (singleton x) = I.add (singleton (-x)) :=
  RealInterval.ext (by simp [I.le, sub_eq_add_neg]) (by simp [I.le, sub_eq_add_neg])

/-- Subtracting `[0, 0]` leaves an interval unchanged. -/
@[simp]
theorem gHSub_singleton_zero (I : RealInterval) : I.gHSub (singleton 0) = I :=
  RealInterval.ext (by simp [I.le]) (by simp [I.le])

/-- Generalized Hukuhara difference from a singleton equals ordinary interval subtraction. -/
theorem singleton_gHSub (x : ℝ) (J : RealInterval) :
    (singleton x).gHSub J = (singleton x).sub J :=
  RealInterval.ext
    (by simp [min_eq_right (sub_le_sub_left J.le x)])
    (by simp [max_eq_left (sub_le_sub_left J.le x)])

/-- Generalized Hukuhara difference from `[0, 0]` equals interval negation. -/
@[simp]
theorem zero_gHSub (J : RealInterval) : (singleton 0).gHSub J = J.neg :=
  RealInterval.ext
    (by simp [min_eq_right (neg_le_neg J.le)])
    (by simp [max_eq_left (neg_le_neg J.le)])

/-- Width of a generalized Hukuhara difference equals `|I.wid - J.wid|`. -/
theorem gHSub_wid (I J : RealInterval) : (I.gHSub J).wid = |I.wid - J.wid| := by
  rw [wid_def, gHSub_hi, gHSub_lo, wid_def, wid_def]
  rcases le_total (I.lo - J.lo) (I.hi - J.hi) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring

/-- Explicit endpoints of `I.gHSub J` when `J.wid ≤ I.wid`. -/
theorem gHSub_eq_of_wid_ge {I J : RealInterval} (h : J.wid ≤ I.wid) :
    (I.gHSub J).lo = I.lo - J.lo ∧ (I.gHSub J).hi = I.hi - J.hi := by
  rw [wid_def, wid_def] at h; have hle : I.lo - J.lo ≤ I.hi - J.hi := by linarith
  exact ⟨by simp [hle], by simp [hle]⟩

/-- Explicit endpoints of `I.gHSub J` when `I.wid ≤ J.wid`. -/
theorem gHSub_eq_of_wid_le {I J : RealInterval} (h : I.wid ≤ J.wid) :
    (I.gHSub J).lo = I.hi - J.hi ∧ (I.gHSub J).hi = I.lo - J.lo := by
  rw [wid_def, wid_def] at h; have hle : I.hi - J.hi ≤ I.lo - J.lo := by linarith
  exact ⟨by simp [hle], by simp [hle]⟩

/-- Scalar multiplication distributes over generalized Hukuhara difference for all `c : ℝ`. -/
theorem smul_gHSub (c : ℝ) (I J : RealInterval) :
    smul c (I.gHSub J) = (smul c I).gHSub (smul c J) := by
  rw [RealInterval.ext_iff]
  rcases le_total 0 c with hc | hc <;> rcases le_total (I.lo - J.lo) (I.hi - J.hi) with h | h
  · have h' : c * I.lo - c * J.lo ≤ c * I.hi - c * J.hi := by nlinarith
    simp only [smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, gHSub_lo, gHSub_hi,
      min_eq_left h, min_eq_left h', max_eq_right h, max_eq_right h']
    exact ⟨by ring, by ring⟩
  · have h' : c * I.hi - c * J.hi ≤ c * I.lo - c * J.lo := by nlinarith
    simp only [smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, gHSub_lo, gHSub_hi,
      min_eq_right h, min_eq_right h', max_eq_left h, max_eq_left h']
    exact ⟨by ring, by ring⟩
  · have h' : c * I.hi - c * J.hi ≤ c * I.lo - c * J.lo := by nlinarith
    simp only [smul_lo_of_nonpos hc, smul_hi_of_nonpos hc, gHSub_lo, gHSub_hi,
      max_eq_right h, min_eq_left h', min_eq_left h, max_eq_right h']
    exact ⟨by ring, by ring⟩
  · have h' : c * I.lo - c * J.lo ≤ c * I.hi - c * J.hi := by nlinarith
    simp only [smul_lo_of_nonpos hc, smul_hi_of_nonpos hc, gHSub_lo, gHSub_hi,
      max_eq_left h, min_eq_right h', min_eq_right h, max_eq_left h']
    exact ⟨by ring, by ring⟩

/-- Interval negation commutes with generalized Hukuhara difference. -/
theorem neg_gHSub (I J : RealInterval) : (I.gHSub J).neg = I.neg.gHSub J.neg := by
  rw [RealInterval.ext_iff]
  rcases le_total (I.lo - J.lo) (I.hi - J.hi) with h | h
  · have h' : -I.hi - -J.hi ≤ -I.lo - -J.lo := by linarith
    simp only [neg_lo, neg_hi, gHSub_lo, gHSub_hi,
      max_eq_right h, min_eq_left h, min_eq_left h', max_eq_right h']
    exact ⟨by ring, by ring⟩
  · have h' : -I.lo - -J.lo ≤ -I.hi - -J.hi := by linarith
    simp only [neg_lo, neg_hi, gHSub_lo, gHSub_hi,
      max_eq_left h, min_eq_right h, min_eq_right h', max_eq_left h']
    exact ⟨by ring, by ring⟩

/-- Scalar multiplication on `RealInterval` is associative in the scalar factor. -/
theorem smul_smul (a b : ℝ) (I : RealInterval) : smul a (smul b I) = smul (a * b) I := by
  rw [RealInterval.ext_iff]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp only [smul_lo_of_nonneg ha, smul_hi_of_nonneg ha, smul_lo_of_nonneg hb,
      smul_hi_of_nonneg hb, smul_lo_of_nonneg (mul_nonneg ha hb),
      smul_hi_of_nonneg (mul_nonneg ha hb)]; exact ⟨by ring, by ring⟩
  · simp only [smul_lo_of_nonneg ha, smul_hi_of_nonneg ha, smul_lo_of_nonpos hb,
      smul_hi_of_nonpos hb, smul_lo_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb),
      smul_hi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb)]; exact ⟨by ring, by ring⟩
  · simp only [smul_lo_of_nonpos ha, smul_hi_of_nonpos ha, smul_lo_of_nonneg hb,
      smul_hi_of_nonneg hb, smul_lo_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb),
      smul_hi_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb)]; exact ⟨by ring, by ring⟩
  · simp only [smul_lo_of_nonpos ha, smul_hi_of_nonpos ha, smul_lo_of_nonpos hb,
      smul_hi_of_nonpos hb, smul_lo_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb),
      smul_hi_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb)]; exact ⟨by ring, by ring⟩

/-- Scalar multiplication by `1` is the identity on `RealInterval`. -/
@[simp]
theorem smul_one (I : RealInterval) : smul 1 I = I :=
  RealInterval.ext
    ((smul_lo_of_nonneg zero_le_one I).trans (one_mul I.lo))
    ((smul_hi_of_nonneg zero_le_one I).trans (one_mul I.hi))

/-- Scalar multiplication by `0` gives `[0, 0]`. -/
@[simp]
theorem smul_zero (I : RealInterval) : smul 0 I = singleton 0 :=
  RealInterval.ext (by simp) (by simp)

/-! ### LU-orders and compatibility laws -/

/-- Weak lower-upper partial order `I ≤_{LU} J` on real intervals:
`I.lo ≤ J.lo ∧ I.hi ≤ J.hi`. -/
def leLU (I J : RealInterval) : Prop := I.lo ≤ J.lo ∧ I.hi ≤ J.hi

/-- Endpoint characterization of `leLU`. -/
@[simp, grind =]
theorem leLU_iff (I J : RealInterval) : I.leLU J ↔ I.lo ≤ J.lo ∧ I.hi ≤ J.hi := Iff.rfl

/-- Reflexivity of `leLU`. -/
theorem leLU_refl (I : RealInterval) : I.leLU I := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `leLU`. -/
theorem leLU_trans {I J K : RealInterval} (hIJ : I.leLU J) (hJK : J.leLU K) : I.leLU K :=
  ⟨hIJ.1.trans hJK.1, hIJ.2.trans hJK.2⟩

/-- Antisymmetry of `leLU`. -/
theorem leLU_antisymm {I J : RealInterval} (hIJ : I.leLU J) (hJI : J.leLU I) : I = J :=
  RealInterval.ext (le_antisymm hIJ.1 hJI.1) (le_antisymm hIJ.2 hJI.2)

/-- Strict lower-upper order `I <_{LU} J` on real intervals: `I ≤_{LU} J` and `I ≠ J`. -/
def ltLU (I J : RealInterval) : Prop := I.leLU J ∧ I ≠ J

/-- Equivalence for `ltLU`. -/
@[simp, grind =]
theorem ltLU_iff (I J : RealInterval) : I.ltLU J ↔ I.leLU J ∧ I ≠ J := Iff.rfl

/-- Endpoint-case characterization of `ltLU`: `I.leLU J` with strict inequality in at least one
endpoint. -/
theorem ltLU_iff_cases (I J : RealInterval) :
    I.ltLU J ↔ (I.lo < J.lo ∧ I.hi ≤ J.hi) ∨ (I.lo ≤ J.lo ∧ I.hi < J.hi) := by
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    rcases lt_or_eq_of_le hlo with hlo' | hlo'
    · exact Or.inl ⟨hlo', hhi⟩
    · rcases lt_or_eq_of_le hhi with hhi' | hhi'
      · exact Or.inr ⟨hlo, hhi'⟩
      · exact absurd (RealInterval.ext hlo' hhi') hne
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · exact ⟨⟨hlo.le, hhi⟩, fun h ↦ by subst h; exact lt_irrefl _ hlo⟩
    · exact ⟨⟨hlo, hhi.le⟩, fun h ↦ by subst h; exact lt_irrefl _ hhi⟩

/-- Irreflexivity of `ltLU`. -/
theorem ltLU_irrefl (I : RealInterval) : ¬ I.ltLU I := fun h ↦ h.2 rfl

/-- Transitivity of `ltLU`. -/
theorem ltLU_trans {I J K : RealInterval} (hIJ : I.ltLU J) (hJK : J.ltLU K) : I.ltLU K := by
  refine ⟨leLU_trans hIJ.1 hJK.1, fun hIK ↦ ?_⟩
  subst hIK
  exact hIJ.2 (leLU_antisymm hIJ.1 hJK.1)

/-- Asymmetry of `ltLU`. -/
theorem ltLU_asymm {I J : RealInterval} (hIJ : I.ltLU J) : ¬ J.ltLU I := fun hJI ↦
  ltLU_irrefl I (ltLU_trans hIJ hJI)

/-- Weakening from `ltLU` to `leLU`. -/
theorem ltLU.leLU {I J : RealInterval} (h : I.ltLU J) : RealInterval.leLU I J := h.1

/-- Strongly strict lower-upper order `I ≺_{LU} J`: both `I.lo < J.lo` and `I.hi < J.hi`. -/
def strictLtLU (I J : RealInterval) : Prop := I.lo < J.lo ∧ I.hi < J.hi

/-- Endpoint characterization of `strictLtLU`. -/
@[simp, grind =]
theorem strictLtLU_iff (I J : RealInterval) : I.strictLtLU J ↔ I.lo < J.lo ∧ I.hi < J.hi :=
  Iff.rfl

/-- Irreflexivity of `strictLtLU`. -/
theorem strictLtLU_irrefl (I : RealInterval) : ¬ I.strictLtLU I := fun h ↦ lt_irrefl _ h.1

/-- Transitivity of `strictLtLU`. -/
theorem strictLtLU_trans {I J K : RealInterval}
    (hIJ : I.strictLtLU J) (hJK : J.strictLtLU K) : I.strictLtLU K :=
  ⟨hIJ.1.trans hJK.1, hIJ.2.trans hJK.2⟩

/-- Weakening from `strictLtLU` to `ltLU`. -/
theorem strictLtLU.ltLU {I J : RealInterval} (h : I.strictLtLU J) : RealInterval.ltLU I J :=
  (ltLU_iff_cases I J).mpr (Or.inl ⟨h.1, h.2.le⟩)

/-- Weakening from `strictLtLU` to `leLU`. -/
theorem strictLtLU.leLU {I J : RealInterval} (h : I.strictLtLU J) : RealInterval.leLU I J :=
  ⟨h.1.le, h.2.le⟩

/-- `I ≤_{LU} J` if and only if `I ⊖_{gH} J ≤_{LU} [0, 0]`. -/
theorem gHSub_leLU_zero_iff (I J : RealInterval) :
    (I.gHSub J).leLU (singleton 0) ↔ I.leLU J := by
  simp only [leLU_iff, gHSub_lo, gHSub_hi, singleton_lo, singleton_hi, max_le_iff, sub_nonpos]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨le_trans (min_le_left _ _) (sub_nonpos.mpr h1), h1, h2⟩⟩

/-- `I <_{LU} J` if and only if `I ⊖_{gH} J <_{LU} [0, 0]`. -/
theorem gHSub_ltLU_zero_iff (I J : RealInterval) :
    (I.gHSub J).ltLU (singleton 0) ↔ I.ltLU J := by
  rw [ltLU_iff, gHSub_leLU_zero_iff, ltLU_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · intro h
    have hlo := congrArg lo h
    have hhi := congrArg hi h
    simp only [gHSub_lo, gHSub_hi, singleton_lo, singleton_hi] at hlo hhi
    exact RealInterval.ext
      (sub_eq_zero.mp (by
        linarith [min_le_left (I.lo - J.lo) (I.hi - J.hi),
          le_max_left (I.lo - J.lo) (I.hi - J.hi)]))
      (sub_eq_zero.mp (by
        linarith [min_le_right (I.lo - J.lo) (I.hi - J.hi),
          le_max_right (I.lo - J.lo) (I.hi - J.hi)]))
  · intro h; subst h; exact gHSub_self I

/-- `I ≺_{LU} J` if and only if `I ⊖_{gH} J ≺_{LU} [0, 0]`. -/
theorem gHSub_strictLtLU_zero_iff (I J : RealInterval) :
    (I.gHSub J).strictLtLU (singleton 0) ↔ I.strictLtLU J := by
  simp only [strictLtLU_iff, gHSub_lo, gHSub_hi, singleton_lo, singleton_hi, max_lt_iff, sub_neg]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr h1), h1, h2⟩⟩

/-- Cancellation of interval addition under `leLU`. -/
theorem add_leLU_add_iff (I J K : RealInterval) : (I.add K).leLU (J.add K) ↔ I.leLU J := by
  simp only [leLU_iff, add_lo, add_hi, add_le_add_iff_right]

/-- Compatibility between `leLU` and `gHSub` under width dominance `J.wid ≤ I.wid`. -/
theorem leLU_add_iff_gHSub {I J : RealInterval} (h : J.wid ≤ I.wid) (K : RealInterval) :
    I.leLU (J.add K) ↔ (I.gHSub J).leLU K := by
  obtain ⟨hlo, hhi⟩ := gHSub_eq_of_wid_ge h
  simp only [leLU_iff, add_lo, add_hi, hlo, hhi, sub_le_iff_le_add']

/-- Exact translation invariance `(I + K) ⊖_{gH} (J + K) = I ⊖_{gH} J`. -/
theorem add_gHSub_add_right (I J K : RealInterval) :
    (I.add K).gHSub (J.add K) = I.gHSub J := by
  ext <;> simp [add_sub_add_right_eq_sub]

/-- Distributivity of `gHSub` over `add` under width compatibility:
`(J.wid ≤ I.wid ∧ L.wid ≤ K.wid) ∨ (I.wid ≤ J.wid ∧ K.wid ≤ L.wid)`. -/
theorem add_gHSub_add_eq {I J K L : RealInterval}
    (h : (J.wid ≤ I.wid ∧ L.wid ≤ K.wid) ∨ (I.wid ≤ J.wid ∧ K.wid ≤ L.wid)) :
    (I.add K).gHSub (J.add L) = (I.gHSub J).add (K.gHSub L) := by
  rw [RealInterval.ext_iff]
  rcases h with ⟨hIJ, hKL⟩ | ⟨hIJ, hKL⟩
  · obtain ⟨h1, h2⟩ := gHSub_eq_of_wid_ge hIJ
    obtain ⟨h3, h4⟩ := gHSub_eq_of_wid_ge hKL
    have hsum : (J.add L).wid ≤ (I.add K).wid := by
      rw [wid_def, wid_def, add_lo, add_hi, add_lo, add_hi]
      rw [wid_def, wid_def] at hIJ hKL; linarith
    obtain ⟨h5, h6⟩ := gHSub_eq_of_wid_ge hsum
    exact ⟨by rw [h5, add_lo, add_lo, add_lo, h1, h3]; ring,
      by rw [h6, add_hi, add_hi, add_hi, h2, h4]; ring⟩
  · obtain ⟨h1, h2⟩ := gHSub_eq_of_wid_le hIJ
    obtain ⟨h3, h4⟩ := gHSub_eq_of_wid_le hKL
    have hsum : (I.add K).wid ≤ (J.add L).wid := by
      rw [wid_def, wid_def, add_lo, add_hi, add_lo, add_hi]
      rw [wid_def, wid_def] at hIJ hKL; linarith
    obtain ⟨h5, h6⟩ := gHSub_eq_of_wid_le hsum
    exact ⟨by rw [h5, add_hi, add_hi, add_lo, h1, h3]; ring,
      by rw [h6, add_lo, add_lo, add_hi, h2, h4]; ring⟩

/-- Sharpness counterexample showing
`(I + K) ⊖_{gH} (J + L) ≠ (I ⊖_{gH} J) + (K ⊖_{gH} L)` when width compatibility fails. -/
theorem exists_add_gHSub_add_ne :
    ∃ I J K L : RealInterval,
      (I.add K).gHSub (J.add L) ≠ (I.gHSub J).add (K.gHSub L) := by
  refine ⟨⟨0, 2, by norm_num⟩, singleton 0, singleton 0, ⟨0, 2, by norm_num⟩,
    fun h ↦ ?_⟩
  have hlo := congrArg lo h
  norm_num [add_lo, add_hi, gHSub_lo, gHSub_hi] at hlo

/-! ### Interval norm -/

/-- Interval norm `‖I‖ = max |I.lo| |I.hi|`. -/
def ivfNorm (I : RealInterval) : ℝ := Max.max |I.lo| |I.hi|

/-- Definitional formula for `ivfNorm`. -/
theorem ivfNorm_def (I : RealInterval) : I.ivfNorm = Max.max |I.lo| |I.hi| := rfl

/-- The interval norm equals the upper endpoint of `I.abs`. -/
theorem ivfNorm_eq_abs_hi (I : RealInterval) : I.ivfNorm = I.abs.hi :=
  I.abs_hi_eq_max_abs.symm

/-- Nonnegativity of `ivfNorm`. -/
theorem ivfNorm_nonneg (I : RealInterval) : 0 ≤ I.ivfNorm :=
  le_max_of_le_left (abs_nonneg _)

/-- Definiteness of `ivfNorm`. -/
theorem ivfNorm_eq_zero_iff (I : RealInterval) : I.ivfNorm = 0 ↔ I = singleton 0 := by
  rw [ivfNorm_def]
  refine ⟨fun h ↦ RealInterval.ext
      (abs_nonpos_iff.mp (le_trans (le_max_left _ _) h.le))
      (abs_nonpos_iff.mp (le_trans (le_max_right _ _) h.le)),
    fun h ↦ by subst h; simp⟩

/-- Norm of a singleton interval. -/
@[simp]
theorem ivfNorm_singleton (x : ℝ) : (singleton x).ivfNorm = |x| := by
  simp [ivfNorm_def]

/-- Interval negation preserves `ivfNorm`. -/
@[simp]
theorem ivfNorm_neg (I : RealInterval) : I.neg.ivfNorm = I.ivfNorm := by
  simp [ivfNorm_def, max_comm]

/-- Positive homogeneity of `ivfNorm` under real scalar multiplication. -/
theorem ivfNorm_smul (c : ℝ) (I : RealInterval) : (smul c I).ivfNorm = |c| * I.ivfNorm := by
  rcases le_total 0 c with hc | hc
  · rw [ivfNorm_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, ivfNorm_def,
      abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg c)]
  · rw [ivfNorm_def, smul_lo_of_nonpos hc, smul_hi_of_nonpos hc, ivfNorm_def,
      abs_mul, abs_mul, max_comm, ← mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Triangle inequality for `ivfNorm` under interval addition. -/
theorem ivfNorm_add_le (I J : RealInterval) : (I.add J).ivfNorm ≤ I.ivfNorm + J.ivfNorm := by
  rw [ivfNorm_def, add_lo, add_hi]
  exact max_le
    ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Endpoint formula `(I.gHSub J).ivfNorm = max |I.lo - J.lo| |I.hi - J.hi|`. -/
theorem ivfNorm_gHSub_eq (I J : RealInterval) :
    (I.gHSub J).ivfNorm = Max.max |I.lo - J.lo| |I.hi - J.hi| := by
  rw [ivfNorm_def, gHSub_lo, gHSub_hi]
  rcases le_total (I.lo - J.lo) (I.hi - J.hi) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, max_comm]

/-- Symmetry of the `gH`-metric `(I ⊖_{gH} J).ivfNorm`. -/
theorem ivfNorm_gHSub_symm (I J : RealInterval) : (I.gHSub J).ivfNorm = (J.gHSub I).ivfNorm := by
  rw [ivfNorm_gHSub_eq, ivfNorm_gHSub_eq, abs_sub_comm I.lo J.lo, abs_sub_comm I.hi J.hi]

/-- Triangle inequality for the `gH`-metric. -/
theorem ivfNorm_gHSub_triangle (I J K : RealInterval) :
    (I.gHSub K).ivfNorm ≤ (I.gHSub J).ivfNorm + (J.gHSub K).ivfNorm := by
  rw [ivfNorm_gHSub_eq, ivfNorm_gHSub_eq, ivfNorm_gHSub_eq]
  exact max_le
    ((abs_sub_le I.lo J.lo K.lo).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_le I.hi J.hi K.hi).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Lower endpoint difference bounded by `(I.gHSub J).ivfNorm`. -/
theorem abs_lo_sub_le_ivfNorm_gHSub (I J : RealInterval) :
    |I.lo - J.lo| ≤ (I.gHSub J).ivfNorm := by
  rw [ivfNorm_gHSub_eq]; exact le_max_left _ _

/-- Upper endpoint difference bounded by `(I.gHSub J).ivfNorm`. -/
theorem abs_hi_sub_le_ivfNorm_gHSub (I J : RealInterval) :
    |I.hi - J.hi| ≤ (I.gHSub J).ivfNorm := by
  rw [ivfNorm_gHSub_eq]; exact le_max_right _ _

/-- Lower endpoint bound for scalar multiples under `ivfNorm ∘ gHSub`. -/
theorem abs_smul_lo_sub_le (c : ℝ) (I J : RealInterval) :
    |(smul c I).lo - (smul c J).lo| ≤ |c| * (I.gHSub J).ivfNorm := by
  rcases le_total 0 c with hc | hc
  · rw [smul_lo_of_nonneg hc, smul_lo_of_nonneg hc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_lo_sub_le_ivfNorm_gHSub I J) (abs_nonneg c)
  · rw [smul_lo_of_nonpos hc, smul_lo_of_nonpos hc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_hi_sub_le_ivfNorm_gHSub I J) (abs_nonneg c)

/-- Upper endpoint bound for scalar multiples under `ivfNorm ∘ gHSub`. -/
theorem abs_smul_hi_sub_le (c : ℝ) (I J : RealInterval) :
    |(smul c I).hi - (smul c J).hi| ≤ |c| * (I.gHSub J).ivfNorm := by
  rcases le_total 0 c with hc | hc
  · rw [smul_hi_of_nonneg hc, smul_hi_of_nonneg hc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_hi_sub_le_ivfNorm_gHSub I J) (abs_nonneg c)
  · rw [smul_hi_of_nonpos hc, smul_hi_of_nonpos hc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_lo_sub_le_ivfNorm_gHSub I J) (abs_nonneg c)

/-- Subadditivity of `ivfNorm` along `gHSub`. -/
theorem ivfNorm_le_gHSub_add (I J : RealInterval) :
    I.ivfNorm ≤ (I.gHSub J).ivfNorm + J.ivfNorm := by
  simpa using ivfNorm_gHSub_triangle I J (singleton 0)

end RealInterval

/-! ### Interval vector norms and interval inner products -/

/-- Sum norm `‖u‖ = ∑ i, (u i).ivfNorm` on finite families of intervals. -/
def ivfVecNorm {ι : Type*} [Fintype ι] (u : ι → RealInterval) : ℝ :=
  ∑ i, (u i).ivfNorm

/-- Definitional formula for `ivfVecNorm`. -/
theorem ivfVecNorm_def {ι : Type*} [Fintype ι] (u : ι → RealInterval) :
    ivfVecNorm u = ∑ i, (u i).ivfNorm := rfl

/-- Nonnegativity of `ivfVecNorm`. -/
theorem ivfVecNorm_nonneg {ι : Type*} [Fintype ι] (u : ι → RealInterval) :
    0 ≤ ivfVecNorm u :=
  Finset.sum_nonneg fun i _ ↦ (u i).ivfNorm_nonneg

/-- Definiteness of `ivfVecNorm`. -/
theorem ivfVecNorm_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → RealInterval) :
    ivfVecNorm u = 0 ↔ ∀ i, u i = RealInterval.singleton 0 := by
  rw [ivfVecNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (u i).ivfNorm_nonneg)]
  simp [RealInterval.ivfNorm_eq_zero_iff]

/-- Interval inner product `u ⊙ d = ∑ j, (u j).smul (d j)` for `u : Fin n → RealInterval`
and `d : EuclideanSpace ℝ (Fin n)`. -/
def ivfDot {n : ℕ} (u : Fin n → RealInterval) (d : EuclideanSpace ℝ (Fin n)) :
    RealInterval :=
  ⟨∑ j, ((u j).smul (d j)).lo, ∑ j, ((u j).smul (d j)).hi,
    Finset.sum_le_sum fun j _ ↦ ((u j).smul (d j)).le⟩

/-- Definitional formula for `ivfDot`. -/
theorem ivfDot_def {n : ℕ} (u : Fin n → RealInterval) (d : EuclideanSpace ℝ (Fin n)) :
    ivfDot u d =
      ⟨∑ j, ((u j).smul (d j)).lo, ∑ j, ((u j).smul (d j)).hi,
        Finset.sum_le_sum fun j _ ↦ ((u j).smul (d j)).le⟩ :=
  rfl

/-- Lower endpoint of `ivfDot u d`. -/
@[simp, grind =]
lemma ivfDot_lo {n : ℕ} (u : Fin n → RealInterval) (d : EuclideanSpace ℝ (Fin n)) :
    (ivfDot u d).lo = ∑ j, ((u j).smul (d j)).lo := rfl

/-- Upper endpoint of `ivfDot u d`. -/
@[simp, grind =]
lemma ivfDot_hi {n : ℕ} (u : Fin n → RealInterval) (d : EuclideanSpace ℝ (Fin n)) :
    (ivfDot u d).hi = ∑ j, ((u j).smul (d j)).hi := rfl

/-- Evaluating `ivfDot u` on a standard basis vector `EuclideanSpace.single j 1` yields `u j`. -/
@[simp]
theorem ivfDot_single {n : ℕ} (u : Fin n → RealInterval) (j : Fin n) :
    ivfDot u (EuclideanSpace.single j 1) = u j := by
  rw [RealInterval.ext_iff, ivfDot_lo, ivfDot_hi]
  exact ⟨by rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp,
    by rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp⟩

/-- `ivfDot u` commutes with arbitrary real scalar multiplication in the direction argument. -/
theorem ivfDot_smul {n : ℕ} (u : Fin n → RealInterval) (t : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ivfDot u (t • d) = RealInterval.smul t (ivfDot u d) := by
  rw [RealInterval.ext_iff]
  rcases le_total 0 t with ht | ht
  · constructor
    · rw [ivfDot_lo, RealInterval.smul_lo_of_nonneg ht, ivfDot_lo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, ← RealInterval.smul_smul,
        RealInterval.smul_lo_of_nonneg ht]
    · rw [ivfDot_hi, RealInterval.smul_hi_of_nonneg ht, ivfDot_hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, ← RealInterval.smul_smul,
        RealInterval.smul_hi_of_nonneg ht]
  · constructor
    · rw [ivfDot_lo, RealInterval.smul_lo_of_nonpos ht, ivfDot_hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, ← RealInterval.smul_smul,
        RealInterval.smul_lo_of_nonpos ht]
    · rw [ivfDot_hi, RealInterval.smul_hi_of_nonpos ht, ivfDot_lo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, ← RealInterval.smul_smul,
        RealInterval.smul_hi_of_nonpos ht]

/-- Midpoint-radius expansion of `(ivfDot u d).lo`. -/
theorem ivfDot_lo_eq {n : ℕ} (u : Fin n → RealInterval) (d : EuclideanSpace ℝ (Fin n)) :
    (ivfDot u d).lo =
      (1 / 2 : ℝ) * ∑ j, ((u j).lo + (u j).hi) * d j -
        (1 / 2 : ℝ) * ∑ j, ((u j).hi - (u j).lo) * |d j| := by
  rw [ivfDot_lo, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RealInterval.lo_eq_mid_sub_rad, RealInterval.mid_smul, RealInterval.rad_smul,
    RealInterval.mid_def, RealInterval.rad_def]; ring

/-- Midpoint-radius expansion of `(ivfDot u d).hi`. -/
theorem ivfDot_hi_eq {n : ℕ} (u : Fin n → RealInterval) (d : EuclideanSpace ℝ (Fin n)) :
    (ivfDot u d).hi =
      (1 / 2 : ℝ) * ∑ j, ((u j).lo + (u j).hi) * d j +
        (1 / 2 : ℝ) * ∑ j, ((u j).hi - (u j).lo) * |d j| := by
  rw [ivfDot_hi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RealInterval.hi_eq_mid_add_rad, RealInterval.mid_smul, RealInterval.rad_smul,
    RealInterval.mid_def, RealInterval.rad_def]; ring

/-- Sensitivity bound for `(ivfDot u d).lo` with respect to `u`. -/
theorem abs_ivfDot_lo_sub_le {n : ℕ} (u v : Fin n → RealInterval)
    (d : EuclideanSpace ℝ (Fin n)) :
    |(ivfDot u d).lo - (ivfDot v d).lo| ≤
      ‖d‖ * ivfVecNorm (fun j ↦ (u j).gHSub (v j)) := by
  rw [ivfDot_lo, ivfDot_lo, ← Finset.sum_sub_distrib, ivfVecNorm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (RealInterval.abs_smul_lo_sub_le (d j) (u j) (v j)).trans
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le d j) ((u j).gHSub (v j)).ivfNorm_nonneg)

/-- Sensitivity bound for `(ivfDot u d).hi` with respect to `u`. -/
theorem abs_ivfDot_hi_sub_le {n : ℕ} (u v : Fin n → RealInterval)
    (d : EuclideanSpace ℝ (Fin n)) :
    |(ivfDot u d).hi - (ivfDot v d).hi| ≤
      ‖d‖ * ivfVecNorm (fun j ↦ (u j).gHSub (v j)) := by
  rw [ivfDot_hi, ivfDot_hi, ← Finset.sum_sub_distrib, ivfVecNorm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (RealInterval.abs_smul_hi_sub_le (d j) (u j) (v j)).trans
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le d j) ((u j).gHSub (v j)).ivfNorm_nonneg)

/-- Joint `ivfNorm` sensitivity bound for `ivfDot`. -/
theorem ivfNorm_ivfDot_gHSub_le {n : ℕ} (u v : Fin n → RealInterval)
    (d : EuclideanSpace ℝ (Fin n)) :
    ((ivfDot u d).gHSub (ivfDot v d)).ivfNorm ≤
      ‖d‖ * ivfVecNorm (fun j ↦ (u j).gHSub (v j)) := by
  rw [RealInterval.ivfNorm_gHSub_eq]
  exact max_le (abs_ivfDot_lo_sub_le u v d) (abs_ivfDot_hi_sub_le u v d)

/-- Norm bound for `ivfDot u d`. -/
theorem ivfNorm_ivfDot_le {n : ℕ} (u : Fin n → RealInterval)
    (d : EuclideanSpace ℝ (Fin n)) :
    (ivfDot u d).ivfNorm ≤ ‖d‖ * ivfVecNorm u := by
  have h := ivfNorm_ivfDot_gHSub_le u (fun _ ↦ RealInterval.singleton 0) d
  have h0 : ivfDot (fun _ : Fin n ↦ RealInterval.singleton 0) d = RealInterval.singleton 0 :=
    RealInterval.ext (by simp [ivfDot_lo]) (by simp [ivfDot_hi])
  simpa [h0, RealInterval.gHSub_singleton_zero] using h

/-! ### gH-continuity, gH-Lipschitzness, and gH-differentiability -/

/-- `gH`-continuity of `F : E → RealInterval` at `x`:
`‖F y ⊖_{gH} F x‖ → 0` as `y → x`. -/
def GHContinuousAt {E : Type*} [TopologicalSpace E] (F : E → RealInterval) (x : E) : Prop :=
  Filter.Tendsto (fun y ↦ ((F y).gHSub (F x)).ivfNorm) (𝓝 x) (𝓝 0)

/-- Definitional characterization of `GHContinuousAt`. -/
theorem ghContinuousAt_def {E : Type*} [TopologicalSpace E]
    (F : E → RealInterval) (x : E) :
    GHContinuousAt F x ↔
      Filter.Tendsto (fun y ↦ ((F y).gHSub (F x)).ivfNorm) (𝓝 x) (𝓝 0) :=
  Iff.rfl

/-- `gH`-continuity at `x` is equivalent to continuity of both endpoint functions at `x`. -/
theorem ghContinuousAt_iff_endpoints {E : Type*} [TopologicalSpace E]
    (F : E → RealInterval) (x : E) :
    GHContinuousAt F x ↔
      ContinuousAt (fun y ↦ (F y).lo) x ∧ ContinuousAt (fun y ↦ (F y).hi) x := by
  rw [ghContinuousAt_def]
  simp_rw [RealInterval.ivfNorm_gHSub_eq]
  constructor
  · intro h
    have hlo : Filter.Tendsto (fun y ↦ |(F y).lo - (F x).lo|) (𝓝 x) (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_left _ _) h
    have hhi : Filter.Tendsto (fun y ↦ |(F y).hi - (F x).hi|) (𝓝 x) (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_right _ _) h
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hlo,
      tendsto_iff_norm_sub_tendsto_zero.mpr hhi⟩
  · rintro ⟨hlo, hhi⟩
    simpa only [max_self, Real.norm_eq_abs] using Filter.Tendsto.max
      (tendsto_iff_norm_sub_tendsto_zero.mp hlo) (tendsto_iff_norm_sub_tendsto_zero.mp hhi)

/-- `L`-Lipschitz continuity of `F : E → RealInterval` on `s` in the `gH`-metric. -/
def GHLipschitzOn {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (F : E → RealInterval) (s : Set E) : Prop :=
  0 ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s, ((F x).gHSub (F y)).ivfNorm ≤ L * dist x y

/-- Definitional characterization of `GHLipschitzOn`. -/
theorem ghLipschitzOn_def {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (F : E → RealInterval) (s : Set E) :
    GHLipschitzOn L F s ↔
      0 ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s, ((F x).gHSub (F y)).ivfNorm ≤ L * dist x y :=
  Iff.rfl

/-- Endpoint Lipschitz characterization of `GHLipschitzOn`. -/
theorem ghLipschitzOn_iff_endpoints {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (F : E → RealInterval) (s : Set E) :
    GHLipschitzOn L F s ↔
      0 ≤ L ∧
        (∀ x ∈ s, ∀ y ∈ s, |(F x).lo - (F y).lo| ≤ L * dist x y) ∧
        (∀ x ∈ s, ∀ y ∈ s, |(F x).hi - (F y).hi| ≤ L * dist x y) := by
  rw [ghLipschitzOn_def]
  simp_rw [RealInterval.ivfNorm_gHSub_eq, max_le_iff]
  exact ⟨fun ⟨hL, h⟩ ↦
      ⟨hL, fun x hx y hy ↦ (h x hx y hy).1, fun x hx y hy ↦ (h x hx y hy).2⟩,
    fun ⟨hL, hlo, hhi⟩ ↦ ⟨hL, fun x hx y hy ↦ ⟨hlo x hx y hy, hhi x hx y hy⟩⟩⟩

/-- Equivalence between `GHLipschitzOn` and Mathlib's `LipschitzOnWith` on both endpoints. -/
theorem ghLipschitzOn_iff_lipschitzOnWith {E : Type*} [PseudoMetricSpace E]
    (L : ℝ≥0) (F : E → RealInterval) (s : Set E) :
    GHLipschitzOn (L : ℝ) F s ↔
      LipschitzOnWith L (fun x ↦ (F x).lo) s ∧ LipschitzOnWith L (fun x ↦ (F x).hi) s := by
  rw [ghLipschitzOn_iff_endpoints]
  simp only [L.coe_nonneg, true_and, lipschitzOnWith_iff_dist_le_mul, Real.dist_eq]

/-- A `gH`-Lipschitz function on a neighborhood of `x` is `gH`-continuous at `x`. -/
theorem GHLipschitzOn.ghContinuousAt {E : Type*} [PseudoMetricSpace E]
    {L : ℝ} {F : E → RealInterval} {s : Set E} {x : E}
    (hF : GHLipschitzOn L F s) (hs : s ∈ 𝓝 x) : GHContinuousAt F x := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ RealInterval.ivfNorm_nonneg _)
    (g := fun y ↦ L * dist y x) ?_ ?_
  · filter_upwards [hs] with y hy
    exact hF.2 y hy x hx
  · have ht : Filter.Tendsto (fun y ↦ L * dist y x) (𝓝 x) (𝓝 (L * dist x x)) :=
      (continuous_const.mul (continuous_id.dist continuous_const)).continuousAt
    simpa using ht

/-- Generalized Hukuhara derivative of `F : ℝ → RealInterval` at `x`:
`lim_{h → 0} h⁻¹ • (F (x + h) ⊖_{gH} F x) = F'`. -/
def HasGHDerivAt (F : ℝ → RealInterval) (F' : RealInterval) (x : ℝ) : Prop :=
  Filter.Tendsto
    (fun h : ℝ ↦ ((RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))).gHSub F').ivfNorm)
    (𝓝[≠] 0) (𝓝 0)

/-- Definitional characterization of `HasGHDerivAt`. -/
theorem hasGHDerivAt_def (F : ℝ → RealInterval) (F' : RealInterval) (x : ℝ) :
    HasGHDerivAt F F' x ↔
      Filter.Tendsto
        (fun h : ℝ ↦ ((RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))).gHSub F').ivfNorm)
        (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- Uniqueness of the `gH`-derivative. -/
theorem HasGHDerivAt.eq {F : ℝ → RealInterval} {F₁' F₂' : RealInterval} {x : ℝ}
    (h₁ : HasGHDerivAt F F₁' x) (h₂ : HasGHDerivAt F F₂' x) : F₁' = F₂' := by
  have hlim :
      Filter.Tendsto (fun _ : ℝ ↦ (F₁'.gHSub F₂').ivfNorm) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ RealInterval.ivfNorm_nonneg _) (fun h ↦ ?_)
      (by simpa using h₁.add h₂)
    calc
      (F₁'.gHSub F₂').ivfNorm
        ≤ (F₁'.gHSub (RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x)))).ivfNorm +
            ((RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))).gHSub F₂').ivfNorm :=
          RealInterval.ivfNorm_gHSub_triangle _ _ _
      _ = ((RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))).gHSub F₁').ivfNorm +
            ((RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))).gHSub F₂').ivfNorm := by
          rw [RealInterval.ivfNorm_gHSub_symm F₁']
  have heq : (F₁'.gHSub F₂').ivfNorm = 0 := tendsto_const_nhds_iff.mp hlim
  rw [RealInterval.ivfNorm_gHSub_eq] at heq
  exact RealInterval.ext
    (sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) heq.le)))
    (sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) heq.le)))

/-- A `gH`-differentiable function `F : ℝ → RealInterval` at `x` is `gH`-continuous at `x`. -/
theorem HasGHDerivAt.ghContinuousAt {F : ℝ → RealInterval} {F' : RealInterval} {x : ℝ}
    (hF : HasGHDerivAt F F' x) : GHContinuousAt F x := by
  have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ((RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))).gHSub F').ivfNorm < 1 :=
    hF (Iio_mem_nhds zero_lt_one)
  have hzero : Filter.Tendsto
      (fun h : ℝ ↦ ((F (x + h)).gHSub (F x)).ivfNorm) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ RealInterval.ivfNorm_nonneg _)
      (g := fun h : ℝ ↦ |h| * (F'.ivfNorm + 1)) ?_ ?_
    · filter_upwards [hbd, self_mem_nhdsWithin] with h hh hne
      have htri := RealInterval.ivfNorm_le_gHSub_add
        (RealInterval.smul h⁻¹ ((F (x + h)).gHSub (F x))) F'
      rw [RealInterval.ivfNorm_smul, abs_inv] at htri
      have hpos : 0 < |h| := abs_pos.mpr hne
      calc ((F (x + h)).gHSub (F x)).ivfNorm
          = |h| * (|h|⁻¹ * ((F (x + h)).gHSub (F x)).ivfNorm) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ |h| * (F'.ivfNorm + 1) := mul_le_mul_of_nonneg_left (by linarith) hpos.le
    · have hc : ContinuousAt (fun h : ℝ ↦ |h| * (F'.ivfNorm + 1)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnhds :
      Filter.Tendsto (fun h : ℝ ↦ ((F (x + h)).gHSub (F x)).ivfNorm) (𝓝 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hzero (Metric.ball_mem_nhds 0 hε))
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
    by_cases h0 : h = 0
    · subst h0; simpa using hε
    · exact hball ⟨hh, h0⟩
  have hshift : Filter.Tendsto (fun y : ℝ ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa using (by fun_prop : ContinuousAt (fun y : ℝ ↦ y - x) x).tendsto
  simpa only [GHContinuousAt, Function.comp_def, add_sub_cancel] using hnhds.comp hshift

/-- Forward directional generalized Hukuhara derivative of `F : E → RealInterval` at `x`
in direction `d`: `lim_{t → 0⁺} t⁻¹ • (F (x + t • d) ⊖_{gH} F x) = v`. -/
def HasGHDirDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → RealInterval) (v : RealInterval) (x d : E) : Prop :=
  Filter.Tendsto
    (fun t : ℝ ↦ ((RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x))).gHSub v).ivfNorm)
    (𝓝[>] 0) (𝓝 0)

/-- Definitional characterization of `HasGHDirDerivAt`. -/
theorem hasGHDirDerivAt_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → RealInterval) (v : RealInterval) (x d : E) :
    HasGHDirDerivAt F v x d ↔
      Filter.Tendsto
        (fun t : ℝ ↦
          ((RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x))).gHSub v).ivfNorm)
        (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Uniqueness of the forward directional `gH`-derivative. -/
theorem HasGHDirDerivAt.eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → RealInterval} {v₁ v₂ : RealInterval} {x d : E}
    (h₁ : HasGHDirDerivAt F v₁ x d) (h₂ : HasGHDirDerivAt F v₂ x d) : v₁ = v₂ := by
  have hlim :
      Filter.Tendsto (fun _ : ℝ ↦ (v₁.gHSub v₂).ivfNorm) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ RealInterval.ivfNorm_nonneg _) (fun t ↦ ?_)
      (by simpa using h₁.add h₂)
    calc (v₁.gHSub v₂).ivfNorm
        ≤ (v₁.gHSub (RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x)))).ivfNorm +
            ((RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x))).gHSub v₂).ivfNorm :=
          RealInterval.ivfNorm_gHSub_triangle _ _ _
      _ = ((RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x))).gHSub v₁).ivfNorm +
            ((RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x))).gHSub v₂).ivfNorm := by
          rw [RealInterval.ivfNorm_gHSub_symm v₁]
  have h0 : (v₁.gHSub v₂).ivfNorm = 0 := tendsto_const_nhds_iff.mp hlim
  rw [RealInterval.ivfNorm_gHSub_eq] at h0
  exact RealInterval.ext
    (sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) h0.le)))
    (sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) h0.le)))

/-- A scalar `gH`-derivative induces the forward directional `gH`-derivative along `1`. -/
theorem HasGHDerivAt.hasGHDirDerivAt {F : ℝ → RealInterval} {F' : RealInterval} {x : ℝ}
    (hF : HasGHDerivAt F F' x) : HasGHDirDerivAt F F' x 1 := by
  rw [hasGHDirDerivAt_def]
  simpa [smul_eq_mul, mul_one] using hF.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)

/-- `gH`-gradient of `F : EuclideanSpace ℝ (Fin n) → RealInterval` at `x`:
coordinatewise forward directional `gH`-derivatives along `EuclideanSpace.single j 1`. -/
def HasGHGradAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → RealInterval)
    (g : Fin n → RealInterval) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j : Fin n, HasGHDirDerivAt F (g j) x (EuclideanSpace.single j 1)

/-- Definitional characterization of `HasGHGradAt`. -/
theorem hasGHGradAt_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → RealInterval)
    (g : Fin n → RealInterval) (x : EuclideanSpace ℝ (Fin n)) :
    HasGHGradAt F g x ↔ ∀ j : Fin n, HasGHDirDerivAt F (g j) x (EuclideanSpace.single j 1) :=
  Iff.rfl

/-- An interval functional `Q : EuclideanSpace ℝ (Fin n) → RealInterval` is `gH`-linear
if it is represented as `ivfDot u` for some `u : Fin n → RealInterval`. -/
def IsGHLinear {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → RealInterval) : Prop :=
  ∃ u : Fin n → RealInterval, ∀ d, Q d = ivfDot u d

/-- Definitional characterization of `IsGHLinear`. -/
theorem isGHLinear_def {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → RealInterval) :
    IsGHLinear Q ↔ ∃ u : Fin n → RealInterval, ∀ d, Q d = ivfDot u d :=
  Iff.rfl

/-- Coordinate characterization of `IsGHLinear`: real scalar homogeneity and coordinatewise
sum decomposition along `EuclideanSpace.single j 1`. -/
theorem isGHLinear_iff_coord {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → RealInterval) :
    IsGHLinear Q ↔
      (∀ (t : ℝ) (d : EuclideanSpace ℝ (Fin n)),
        Q (t • d) = RealInterval.smul t (Q d)) ∧
      (∀ d : EuclideanSpace ℝ (Fin n),
        (Q d).lo = ∑ j, (Q (d j • EuclideanSpace.single j 1)).lo ∧
        (Q d).hi = ∑ j, (Q (d j • EuclideanSpace.single j 1)).hi) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun t d ↦ by rw [hu, hu, ivfDot_smul], fun d ↦ ⟨?_, ?_⟩⟩
    · rw [hu d, ivfDot_lo]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hu (d j • EuclideanSpace.single j 1), ivfDot_smul, ivfDot_single]
    · rw [hu d, ivfDot_hi]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hu (d j • EuclideanSpace.single j 1), ivfDot_smul, ivfDot_single]
  · rintro ⟨hsmul, hsum⟩
    refine ⟨fun j ↦ Q (EuclideanSpace.single j 1), fun d ↦ RealInterval.ext ?_ ?_⟩
    · rw [(hsum d).1, ivfDot_lo]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsmul]
    · rw [(hsum d).2, ivfDot_hi]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsmul]

/-- Generalized Hukuhara differentiability of `F : EuclideanSpace ℝ (Fin n) → RealInterval` at
`x`: `Q` is `gH`-linear and
`(F (x + d) ⊖_{gH} F x) ⊖_{gH} Q d = ‖d‖ • P d` with `‖P d‖ → 0` as `d → 0`. -/
def HasGHDiffAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → RealInterval)
    (Q : EuclideanSpace ℝ (Fin n) → RealInterval)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsGHLinear Q ∧
    ∃ P : EuclideanSpace ℝ (Fin n) → RealInterval,
      (∀ d, ((F (x + d)).gHSub (F x)).gHSub (Q d) = RealInterval.smul ‖d‖ (P d)) ∧
      Filter.Tendsto (fun d ↦ (P d).ivfNorm) (𝓝 0) (𝓝 0)

/-- Definitional characterization of `HasGHDiffAt`. -/
theorem hasGHDiffAt_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → RealInterval)
    (Q : EuclideanSpace ℝ (Fin n) → RealInterval)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGHDiffAt F Q x ↔
      IsGHLinear Q ∧
        ∃ P : EuclideanSpace ℝ (Fin n) → RealInterval,
          (∀ d, ((F (x + d)).gHSub (F x)).gHSub (Q d) = RealInterval.smul ‖d‖ (P d)) ∧
          Filter.Tendsto (fun d ↦ (P d).ivfNorm) (𝓝 0) (𝓝 0) :=
  Iff.rfl

/-- Characterization of `HasGHDiffAt` via
`‖(F (x + d) ⊖_{gH} F x) ⊖_{gH} Q d‖ / ‖d‖ → 0`. -/
theorem hasGHDiffAt_iff_tendsto {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → RealInterval)
    (Q : EuclideanSpace ℝ (Fin n) → RealInterval)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGHDiffAt F Q x ↔
      IsGHLinear Q ∧
      Filter.Tendsto (fun d ↦ (((F (x + d)).gHSub (F x)).gHSub (Q d)).ivfNorm / ‖d‖)
        (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · rintro ⟨hQ, P, hP, hPt⟩
    refine ⟨hQ, (hPt.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun d (hd : d ≠ 0) ↦ ?_)⟩
    dsimp only
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rw [hP d, RealInterval.ivfNorm_smul, abs_of_nonneg hdpos.le,
      mul_div_cancel_left₀ _ hdpos.ne']
  · rintro ⟨hQ, ht⟩
    refine ⟨hQ, fun d ↦ if d = 0 then RealInterval.singleton 0 else
      RealInterval.smul ‖d‖⁻¹ (((F (x + d)).gHSub (F x)).gHSub (Q d)), fun d ↦ ?_, ?_⟩
    · by_cases hd : d = 0
      · subst hd; obtain ⟨u, hu⟩ := hQ
        have hQ0 : Q 0 = RealInterval.singleton 0 := by
          rw [hu 0, ← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin n)), ivfDot_smul,
            RealInterval.smul_zero]
        simp [hQ0]
      · simp only [hd, ↓reduceIte, RealInterval.smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd), RealInterval.smul_one]
    · have ht' : Filter.Tendsto
          (fun d ↦ (if d = 0 then RealInterval.singleton 0 else
            RealInterval.smul ‖d‖⁻¹ (((F (x + d)).gHSub (F x)).gHSub (Q d))).ivfNorm)
          (𝓝[≠] 0) (𝓝 0) := by
        refine ht.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun d (hd : d ≠ 0) ↦ ?_)
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
          RealInterval.ivfNorm_smul, abs_inv, abs_norm, div_eq_inv_mul]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhdsWithin_iff.mp (ht' (Metric.ball_mem_nhds 0 hε))
      refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun d hd ↦ ?_⟩
      by_cases h0 : d = 0
      · subst h0; simpa using hε
      · exact hball ⟨hd, h0⟩

/-- A `gH`-differentiable function at `x` is `gH`-continuous at `x`. -/
theorem HasGHDiffAt.ghContinuousAt {n : ℕ} {F Q : EuclideanSpace ℝ (Fin n) → RealInterval}
    {x : EuclideanSpace ℝ (Fin n)} (hF : HasGHDiffAt F Q x) : GHContinuousAt F x := by
  obtain ⟨⟨u, hu⟩, P, hP, hPt⟩ := hF
  have hd_tendsto : Filter.Tendsto (fun d : EuclideanSpace ℝ (Fin n) ↦
      ((F (x + d)).gHSub (F x)).ivfNorm) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ RealInterval.ivfNorm_nonneg _)
      (g := fun d : EuclideanSpace ℝ (Fin n) ↦
        ‖d‖ * (P d).ivfNorm + ‖d‖ * ivfVecNorm u) (fun d ↦ ?_) ?_
    · calc ((F (x + d)).gHSub (F x)).ivfNorm
          ≤ (((F (x + d)).gHSub (F x)).gHSub (Q d)).ivfNorm + (Q d).ivfNorm :=
            RealInterval.ivfNorm_le_gHSub_add _ _
        _ = ‖d‖ * (P d).ivfNorm + (Q d).ivfNorm := by
            rw [hP d, RealInterval.ivfNorm_smul, abs_norm]
        _ ≤ ‖d‖ * (P d).ivfNorm + ‖d‖ * ivfVecNorm u := by
            gcongr; rw [hu d]; exact ivfNorm_ivfDot_le u d
    · simpa using (tendsto_norm_zero.mul hPt).add (tendsto_norm_zero.mul tendsto_const_nhds)
  have hshift :
      Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x) x := by fun_prop
    simpa using hc.tendsto
  simpa only [GHContinuousAt, Function.comp_def, add_sub_cancel] using hd_tendsto.comp hshift

/-- A `gH`-differentiable function at `x` has forward directional `gH`-derivative `Q d` in
every direction `d`. -/
theorem HasGHDiffAt.hasGHDirDerivAt {n : ℕ} {F Q : EuclideanSpace ℝ (Fin n) → RealInterval}
    {x : EuclideanSpace ℝ (Fin n)} (hF : HasGHDiffAt F Q x) (d : EuclideanSpace ℝ (Fin n)) :
    HasGHDirDerivAt F (Q d) x d := by
  obtain ⟨hQ, P, hP, hPt⟩ := hF
  have hsmul := (isGHLinear_iff_coord Q).mp hQ |>.1
  rw [hasGHDirDerivAt_def]
  have hbound :
      (fun t : ℝ ↦
        ((RealInterval.smul t⁻¹ ((F (x + t • d)).gHSub (F x))).gHSub (Q d)).ivfNorm)
        =ᶠ[𝓝[>] 0] fun t : ℝ ↦ ‖d‖ * (P (t • d)).ivfNorm := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hQd : Q d = RealInterval.smul t⁻¹ (Q (t • d)) := by
      rw [hsmul t d, RealInterval.smul_smul, inv_mul_cancel₀ ht.ne', RealInterval.smul_one]
    rw [hQd, ← RealInterval.smul_gHSub, hP (t • d), RealInterval.smul_smul,
      RealInterval.ivfNorm_smul, norm_smul, Real.norm_of_nonneg ht.le, abs_mul, abs_inv,
      abs_of_nonneg ht.le, abs_mul, abs_of_nonneg ht.le, abs_norm, ← mul_assoc,
      inv_mul_cancel₀ ht.ne', one_mul]
  have ht0 :
      Filter.Tendsto (fun t : ℝ ↦ ‖d‖ * (P (t • d)).ivfNorm) (𝓝[>] 0) (𝓝 0) := by
    have htd : Filter.Tendsto (fun t : ℝ ↦ t • d) (𝓝[>] 0) (𝓝 ((0 : ℝ) • d)) :=
      ((continuous_id.smul continuous_const).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_smul] at htd
    simpa using tendsto_const_nhds.mul (hPt.comp htd)
  exact ht0.congr' hbound.symm

/-- A `gH`-differentiable function at `x` has `gH`-gradient
`j ↦ Q (EuclideanSpace.single j 1)`. -/
theorem HasGHDiffAt.hasGHGradAt {n : ℕ} {F Q : EuclideanSpace ℝ (Fin n) → RealInterval}
    {x : EuclideanSpace ℝ (Fin n)} (hF : HasGHDiffAt F Q x) :
    HasGHGradAt F (fun j ↦ Q (EuclideanSpace.single j 1)) x :=
  fun j ↦ hF.hasGHDirDerivAt (EuclideanSpace.single j 1)

/-- If `HasGHDiffAt F Q x` and `HasGHGradAt F g x`, then `Q d = ivfDot g d` for all `d`. -/
theorem HasGHDiffAt.eq_ivfDot {n : ℕ} {F Q : EuclideanSpace ℝ (Fin n) → RealInterval}
    {g : Fin n → RealInterval} {x : EuclideanSpace ℝ (Fin n)}
    (hF : HasGHDiffAt F Q x) (hg : HasGHGradAt F g x) (d : EuclideanSpace ℝ (Fin n)) :
    Q d = ivfDot g d := by
  have ⟨⟨u, hu⟩, _⟩ := hF
  have hug : ∀ j : Fin n, u j = g j := fun j ↦ by
    have hdir := hF.hasGHDirDerivAt (EuclideanSpace.single j 1)
    rw [hu (EuclideanSpace.single j 1), ivfDot_single] at hdir
    exact hdir.eq (hg j)
  rw [hu d]
  exact congrArg (fun v ↦ ivfDot v d) (funext hug)

/-- Uniqueness of the `gH`-differential `Q` at `x`. -/
theorem HasGHDiffAt.eq {n : ℕ} {F Q₁ Q₂ : EuclideanSpace ℝ (Fin n) → RealInterval}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : HasGHDiffAt F Q₁ x) (h₂ : HasGHDiffAt F Q₂ x) :
    Q₁ = Q₂ := by
  funext d
  have ⟨u, hu⟩ := h₂.1
  rw [h₁.eq_ivfDot h₂.hasGHGradAt d, hu d]
  exact congrArg (fun v ↦ ivfDot v d) (funext fun j ↦ by rw [hu, ivfDot_single])

/-! ### Extended interval functions (`E → WithTop RealInterval`) -/

/-- Extended lower endpoint `WithTop RealInterval → EReal`. -/
def extLo (A : WithTop RealInterval) : EReal :=
  match A with
  | ⊤ => ⊤
  | (I : RealInterval) => (I.lo : EReal)

/-- Lower endpoint of a finite interval in `WithTop RealInterval`. -/
@[simp, grind =]
lemma extLo_coe (I : RealInterval) : extLo (I : WithTop RealInterval) = (I.lo : EReal) := rfl

/-- Lower endpoint of `⊤` in `WithTop RealInterval`. -/
@[simp, grind =]
lemma extLo_top : extLo (⊤ : WithTop RealInterval) = ⊤ := rfl

/-- `extLo A` never takes the value `⊥`. -/
theorem extLo_ne_bot (A : WithTop RealInterval) : extLo A ≠ ⊥ := by cases A <;> simp

/-- Extended upper endpoint `WithTop RealInterval → EReal`. -/
def extHi (A : WithTop RealInterval) : EReal :=
  match A with | ⊤ => ⊤ | (I : RealInterval) => (I.hi : EReal)

/-- Upper endpoint of a finite interval in `WithTop RealInterval`. -/
@[simp, grind =]
lemma extHi_coe (I : RealInterval) : extHi (I : WithTop RealInterval) = (I.hi : EReal) := rfl

/-- Upper endpoint of `⊤` in `WithTop RealInterval`. -/
@[simp, grind =]
lemma extHi_top : extHi (⊤ : WithTop RealInterval) = ⊤ := rfl

/-- `extHi A` never takes the value `⊥`. -/
theorem extHi_ne_bot (A : WithTop RealInterval) : extHi A ≠ ⊥ := by cases A <;> simp

/-- Ordering `extLo A ≤ extHi A` holds for all `A : WithTop RealInterval`. -/
theorem extLo_le_extHi (A : WithTop RealInterval) : extLo A ≤ extHi A := by
  cases A with | top => simp | coe I => exact EReal.coe_le_coe_iff.mpr I.le

/-- Addition on `WithTop RealInterval`, sending `(I, J) ↦ I.add J` and `⊤` absorbing. -/
def extAdd (A B : WithTop RealInterval) : WithTop RealInterval :=
  match A, B with
  | (I : RealInterval), (J : RealInterval) => ((I.add J : RealInterval) : WithTop RealInterval)
  | _, _ => ⊤

/-- `extAdd` on finite intervals. -/
@[simp, grind =]
lemma extAdd_coe_coe (I J : RealInterval) :
    extAdd (I : WithTop RealInterval) (J : WithTop RealInterval) =
      ((I.add J : RealInterval) : WithTop RealInterval) := rfl

/-- `extAdd` absorbs `⊤` on the right. -/
@[simp, grind =]
lemma extAdd_top (A : WithTop RealInterval) : extAdd A ⊤ = ⊤ := by cases A <;> rfl

/-- `extAdd` absorbs `⊤` on the left. -/
@[simp, grind =]
lemma top_extAdd (A : WithTop RealInterval) : extAdd ⊤ A = ⊤ := rfl

/-- Lower endpoint of `extAdd A B`. -/
theorem extLo_extAdd (A B : WithTop RealInterval) : extLo (extAdd A B) = extLo A + extLo B := by
  cases A with
  | top => simp [EReal.top_add_of_ne_bot (extLo_ne_bot B)]
  | coe I => cases B with | top => simp | coe J => simp [RealInterval.add_lo, EReal.coe_add]

/-- Upper endpoint of `extAdd A B`. -/
theorem extHi_extAdd (A B : WithTop RealInterval) : extHi (extAdd A B) = extHi A + extHi B := by
  cases A with
  | top => simp [EReal.top_add_of_ne_bot (extHi_ne_bot B)]
  | coe I => cases B with | top => simp | coe J => simp [RealInterval.add_hi, EReal.coe_add]

/-- Weak `LU`-order on `WithTop RealInterval`: `extLo A ≤ extLo B ∧ extHi A ≤ extHi B`. -/
def extLeLU (A B : WithTop RealInterval) : Prop := extLo A ≤ extLo B ∧ extHi A ≤ extHi B

/-- Definitional characterization of `extLeLU`. -/
theorem extLeLU_def (A B : WithTop RealInterval) :
    extLeLU A B ↔ extLo A ≤ extLo B ∧ extHi A ≤ extHi B := Iff.rfl

/-- `extLeLU` on finite intervals coincides with `RealInterval.leLU`. -/
@[simp, grind =]
theorem extLeLU_coe_coe (I J : RealInterval) :
    extLeLU (I : WithTop RealInterval) (J : WithTop RealInterval) ↔ I.leLU J := by
  simp [extLeLU_def, RealInterval.leLU_iff]

/-- Every `A : WithTop RealInterval` satisfies `extLeLU A ⊤`. -/
@[simp]
theorem extLeLU_top (A : WithTop RealInterval) : extLeLU A ⊤ := ⟨le_top, le_top⟩

/-- Reflexivity of `extLeLU`. -/
theorem extLeLU_refl (A : WithTop RealInterval) : extLeLU A A := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `extLeLU`. -/
theorem extLeLU_trans {A B C : WithTop RealInterval}
    (hAB : extLeLU A B) (hBC : extLeLU B C) : extLeLU A C :=
  ⟨hAB.1.trans hBC.1, hAB.2.trans hBC.2⟩

/-- Antisymmetry of `extLeLU`. -/
theorem extLeLU_antisymm {A B : WithTop RealInterval}
    (hAB : extLeLU A B) (hBA : extLeLU B A) : A = B := by
  cases A with
  | top => cases B with | top => rfl | coe J => simpa using hAB.1
  | coe I =>
    cases B with
    | top => simpa using hBA.1
    | coe J =>
      exact congrArg WithTop.some (RealInterval.leLU_antisymm
        ((extLeLU_coe_coe I J).mp hAB) ((extLeLU_coe_coe J I).mp hBA))

/-- Strict `LU`-order on `WithTop RealInterval`: `extLeLU A B ∧ A ≠ B`. -/
def extLtLU (A B : WithTop RealInterval) : Prop := extLeLU A B ∧ A ≠ B

/-- Definitional characterization of `extLtLU`. -/
theorem extLtLU_def (A B : WithTop RealInterval) :
    extLtLU A B ↔ extLeLU A B ∧ A ≠ B := Iff.rfl

/-- `extLtLU` on finite intervals coincides with `RealInterval.ltLU`. -/
@[simp, grind =]
theorem extLtLU_coe_coe (I J : RealInterval) :
    extLtLU (I : WithTop RealInterval) (J : WithTop RealInterval) ↔ I.ltLU J := by
  simp [extLtLU_def, RealInterval.ltLU_iff, WithTop.coe_inj]

/-- `extLtLU A ⊤` holds if and only if `A ≠ ⊤`. -/
theorem extLtLU_top_iff (A : WithTop RealInterval) : extLtLU A ⊤ ↔ A ≠ ⊤ := by
  simp [extLtLU_def]

/-- Nothing is strictly greater than `⊤` in `extLtLU`. -/
theorem not_top_extLtLU (B : WithTop RealInterval) : ¬ extLtLU ⊤ B :=
  fun ⟨h1, h2⟩ ↦ h2 (extLeLU_antisymm h1 (extLeLU_top B))

/-- Effective domain `{x | F x ≠ ⊤}` of an extended interval-valued function. -/
def extDom {E : Type*} (F : E → WithTop RealInterval) : Set E := {x | F x ≠ ⊤}

/-- Definitional characterization of `extDom`. -/
theorem extDom_def {E : Type*} (F : E → WithTop RealInterval) :
    extDom F = {x | F x ≠ ⊤} := rfl

/-- Membership in `extDom F`. -/
@[simp, grind =]
theorem mem_extDom_iff {E : Type*} (F : E → WithTop RealInterval) (x : E) :
    x ∈ extDom F ↔ F x ≠ ⊤ := Iff.rfl

/-- Safe finite representative of `F x`, defaulting to `[0, 0]` when `F x = ⊤`. -/
def extVal {E : Type*} (F : E → WithTop RealInterval) (x : E) : RealInterval :=
  WithTop.untopD (RealInterval.singleton 0) (F x)

/-- `extVal` on a finite value `I`. -/
@[simp]
lemma extVal_of_eq_coe {E : Type*} {F : E → WithTop RealInterval} {x : E} {I : RealInterval}
    (h : F x = (I : WithTop RealInterval)) : extVal F x = I := by simp [extVal, h]

/-- `extVal` on `⊤` equals `singleton 0`. -/
@[simp]
lemma extVal_of_eq_top {E : Type*} {F : E → WithTop RealInterval} {x : E} (h : F x = ⊤) :
    extVal F x = RealInterval.singleton 0 := by simp [extVal, h]

/-- `(extVal F x).lo` equals `(extLo (F x)).toReal` unconditionally. -/
theorem extVal_lo {E : Type*} (F : E → WithTop RealInterval) (x : E) :
    (extVal F x).lo = (extLo (F x)).toReal := by cases h : F x <;> simp [extVal, h]

/-- `(extVal F x).hi` equals `(extHi (F x)).toReal` unconditionally. -/
theorem extVal_hi {E : Type*} (F : E → WithTop RealInterval) (x : E) :
    (extVal F x).hi = (extHi (F x)).toReal := by cases h : F x <;> simp [extVal, h]

/-- On `extDom F`, coercing `extVal F x` back to `WithTop RealInterval` recovers `F x`. -/
theorem coe_extVal_of_mem {E : Type*} {F : E → WithTop RealInterval} {x : E}
    (hx : x ∈ extDom F) : (extVal F x : WithTop RealInterval) = F x := by
  cases h : F x with | top => exact absurd h hx | coe I => simp [extVal, h]

/-- Properness of an extended interval-valued function: its effective domain is nonempty. -/
def IsProperExtIVF {E : Type*} (F : E → WithTop RealInterval) : Prop := (extDom F).Nonempty

/-- Unfolding characterization of `IsProperExtIVF`. -/
theorem isProperExtIVF_iff {E : Type*} (F : E → WithTop RealInterval) :
    IsProperExtIVF F ↔ ∃ x : E, F x ≠ ⊤ := Iff.rfl

/-- Convexity of an extended interval-valued function `F : E → WithTop RealInterval`:
its effective domain is convex, and on `extDom F` it satisfies
`extVal F (a • x + b • y) ≤_{LU} a • extVal F x + b • extVal F y` for convex weights. -/
def IsConvexExtIVF {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : E → WithTop RealInterval) : Prop :=
  Convex ℝ (extDom F) ∧
    ∀ ⦃x y : E⦄, x ∈ extDom F → y ∈ extDom F →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (extVal F (a • x + b • y)).leLU
          ((RealInterval.smul a (extVal F x)).add (RealInterval.smul b (extVal F y)))

/-- Definitional characterization of `IsConvexExtIVF`. -/
theorem isConvexExtIVF_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : E → WithTop RealInterval) :
    IsConvexExtIVF F ↔
      Convex ℝ (extDom F) ∧
        ∀ ⦃x y : E⦄, x ∈ extDom F → y ∈ extDom F →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            (extVal F (a • x + b • y)).leLU
              ((RealInterval.smul a (extVal F x)).add (RealInterval.smul b (extVal F y))) :=
  Iff.rfl

/-- Characterization of `IsConvexExtIVF` as convexity of both real endpoint representatives on
`extDom F`. -/
theorem isConvexExtIVF_iff_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : E → WithTop RealInterval) :
    IsConvexExtIVF F ↔
      ConvexOn ℝ (extDom F) (fun x ↦ (extLo (F x)).toReal) ∧
      ConvexOn ℝ (extDom F) (fun x ↦ (extHi (F x)).toReal) := by
  constructor
  · rintro ⟨hdom, hle⟩
    refine ⟨⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
    · have h := (hle hx hy ha hb hab).1
      rw [RealInterval.add_lo, RealInterval.smul_lo_of_nonneg ha,
        RealInterval.smul_lo_of_nonneg hb, extVal_lo, extVal_lo, extVal_lo] at h
      simpa [smul_eq_mul] using h
    · have h := (hle hx hy ha hb hab).2
      rw [RealInterval.add_hi, RealInterval.smul_hi_of_nonneg ha,
        RealInterval.smul_hi_of_nonneg hb, extVal_hi, extVal_hi, extVal_hi] at h
      simpa [smul_eq_mul] using h
  · rintro ⟨⟨hdom, hlo⟩, ⟨_, hhi⟩⟩
    refine ⟨hdom, fun {x y} hx hy {a b} ha hb hab ↦ ?_⟩
    rw [RealInterval.leLU_iff, RealInterval.add_lo, RealInterval.add_hi,
      RealInterval.smul_lo_of_nonneg ha, RealInterval.smul_lo_of_nonneg hb,
      RealInterval.smul_hi_of_nonneg ha, RealInterval.smul_hi_of_nonneg hb,
      extVal_lo, extVal_lo, extVal_lo, extVal_hi, extVal_hi, extVal_hi]
    exact ⟨by simpa [smul_eq_mul] using hlo hx hy ha hb hab,
      by simpa [smul_eq_mul] using hhi hx hy ha hb hab⟩

/-- Epigraph characterization of `IsConvexExtIVF`: both endpoint epigraphs in `E × ℝ` are
convex sets. -/
theorem isConvexExtIVF_iff_endpoints {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : E → WithTop RealInterval) :
    IsConvexExtIVF F ↔
      Convex ℝ {p : E × ℝ | extLo (F p.1) ≤ (p.2 : EReal)} ∧
      Convex ℝ {p : E × ℝ | extHi (F p.1) ≤ (p.2 : EReal)} := by
  classical
  have hdom_lo : {x | extLo (F x) ≠ ⊤} = extDom F := by ext x; cases h : F x <;> simp [h]
  have hdom_hi : {x | extHi (F x) ≠ ⊤} = extDom F := by ext x; cases h : F x <;> simp [h]
  have hext_lo (x : E) :
      (if x ∈ extDom F then ((extLo (F x)).toReal : EReal) else ⊤) = extLo (F x) := by
    cases h : F x <;> simp [h]
  have hext_hi (x : E) :
      (if x ∈ extDom F then ((extHi (F x)).toReal : EReal) else ⊤) = extHi (F x) := by
    cases h : F x <;> simp [h]
  rw [isConvexExtIVF_iff_convexOn]
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [TauCeti.convexOn_iff_convex_epigraph_ite] at hlo hhi
    simp_rw [hext_lo] at hlo; simp_rw [hext_hi] at hhi
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by simpa [hdom_lo] using TauCeti.convexOn_toReal hlo (fun x ↦ extLo_ne_bot (F x)),
      by simpa [hdom_hi] using TauCeti.convexOn_toReal hhi (fun x ↦ extHi_ne_bot (F x))⟩

/-- Generalized Hukuhara lower semicontinuity at `x` of `F : E → WithTop RealInterval`:
both extended endpoints `extLo ∘ F` and `extHi ∘ F` are lower semicontinuous at `x`. -/
def IsGHLowerSemicontinuousAt {E : Type*} [TopologicalSpace E]
    (F : E → WithTop RealInterval) (x : E) : Prop :=
  LowerSemicontinuousAt (fun y ↦ extLo (F y)) x ∧
    LowerSemicontinuousAt (fun y ↦ extHi (F y)) x

/-- Unfolding characterization of `IsGHLowerSemicontinuousAt`. -/
theorem isGHLowerSemicontinuousAt_iff {E : Type*} [TopologicalSpace E]
    (F : E → WithTop RealInterval) (x : E) :
    IsGHLowerSemicontinuousAt F x ↔
      (∀ y : EReal, y < extLo (F x) → ∀ᶠ z in 𝓝 x, y < extLo (F z)) ∧
      (∀ y : EReal, y < extHi (F x) → ∀ᶠ z in 𝓝 x, y < extHi (F z)) :=
  Iff.rfl

/-- On a finite-dimensional real normed space, a convex extended interval-valued function is
`gH`-Lipschitz on every compact subset `W` of the interior of its effective domain. -/
theorem convex_extIVF_locally_gHLipschitzOn_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → WithTop RealInterval} (hF : IsConvexExtIVF F)
    {W : Set E} (hW_compact : IsCompact W) (hW_sub : W ⊆ interior (extDom F)) :
    ∃ L : ℝ, GHLipschitzOn L (extVal F) W := by
  obtain ⟨hlo_conv, hhi_conv⟩ := (isConvexExtIVF_iff_convexOn F).mp hF
  obtain ⟨K₁, hK₁⟩ :=
    (by simpa only [extVal_lo] using hlo_conv.locallyLipschitzOn_interior.mono hW_sub :
      LocallyLipschitzOn W (fun x ↦ (extVal F x).lo)).exists_lipschitzOnWith_of_compact
      hW_compact
  obtain ⟨K₂, hK₂⟩ :=
    (by simpa only [extVal_hi] using hhi_conv.locallyLipschitzOn_interior.mono hW_sub :
      LocallyLipschitzOn W (fun x ↦ (extVal F x).hi)).exists_lipschitzOnWith_of_compact
      hW_compact
  exact ⟨((max K₁ K₂ : ℝ≥0) : ℝ),
    (ghLipschitzOn_iff_lipschitzOnWith (max K₁ K₂) (extVal F) W).mpr
      ⟨hK₁.weaken (le_max_left K₁ K₂), hK₂.weaken (le_max_right K₁ K₂)⟩⟩

/-- Existence and secant upper bound for the forward directional `gH`-derivative of a convex
extended IVF `F` along `y - x`, assuming `x, y ∈ extDom F` and `x - δ • (y - x) ∈ extDom F`
for some `δ > 0`. -/
theorem convex_extIVF_exists_ghDirDeriv_le_of_mem_neg_ray
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → WithTop RealInterval} (hF : IsConvexExtIVF F)
    {x y : E} (hx : x ∈ extDom F) (hy : y ∈ extDom F)
    {δ : ℝ} (hδ : 0 < δ) (hx_opp : x - δ • (y - x) ∈ extDom F) :
    ∃ v : RealInterval,
      HasGHDirDerivAt (extVal F) v x (y - x) ∧
      v.leLU ((extVal F y).gHSub (extVal F x)) := by
  obtain ⟨hlo_conv, hhi_conv⟩ := (isConvexExtIVF_iff_convexOn F).mp hF
  let d : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • d
  have hγ_mem : ∀ t ∈ Set.Icc (-δ) 1, γ t ∈ extDom F := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · rw [show γ t = (1 - t) • x + t • y by
        simp only [γ, d, sub_smul, one_smul, smul_sub]; abel]
      exact hF.1 hx hy (sub_nonneg.mpr ht.2) ht0 (by ring)
    · let a : ℝ := -t / δ
      have ha0 : 0 ≤ a := div_nonneg (neg_nonneg.mpr ht0) hδ.le
      have ha1 : a ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.1])
      have haδ : a * δ = -t := div_mul_cancel₀ (-t) hδ.ne'
      rw [show γ t = (1 - a) • x + a • (x - δ • d) by
        calc γ t = x - (-t) • d := by simp [γ, neg_smul]
          _ = x - (a * δ) • d := by rw [haδ]
          _ = (1 - a) • x + a • (x - δ • d) := by rw [← smul_smul]; module]
      exact hF.1 hx hx_opp (sub_nonneg.mpr ha1) ha0 (by ring)
  let f_lo : ℝ → ℝ := fun t ↦ (extVal F (γ t)).lo
  let f_hi : ℝ → ℝ := fun t ↦ (extVal F (γ t)).hi
  let L : ℝ →ₗ[ℝ] E :=
    { toFun := fun t ↦ t • d, map_add' := fun _ _ ↦ add_smul _ _ d,
      map_smul' := fun _ _ ↦ mul_smul _ _ d }
  let φ : ℝ →ᵃ[ℝ] E := ⟨fun t ↦ x + t • d, L, fun t₁ t₂ ↦ by
    simp only [vadd_eq_add, add_smul, L, LinearMap.coe_mk, AddHom.coe_mk]; abel⟩
  have hsub : Set.Icc (-δ) 1 ⊆ φ ⁻¹' extDom F := fun t ht ↦ hγ_mem t ht
  have hlo_Icc : ConvexOn ℝ (Set.Icc (-δ) 1) f_lo :=
    (show f_lo = (fun z ↦ (extLo (F z)).toReal) ∘ φ by
        ext t; simp [f_lo, extVal_lo, φ, γ]) ▸
      (hlo_conv.comp_affineMap φ).subset hsub (convex_Icc (-δ) 1)
  have hhi_Icc : ConvexOn ℝ (Set.Icc (-δ) 1) f_hi :=
    (show f_hi = (fun z ↦ (extHi (F z)).toReal) ∘ φ by
        ext t; simp [f_hi, extVal_hi, φ, γ]) ▸
      (hhi_conv.comp_affineMap φ).subset hsub (convex_Icc (-δ) 1)
  have h0_int : (0 : ℝ) ∈ interior (Set.Icc (-δ) 1) := by
    rw [interior_Icc]; exact ⟨neg_lt_zero.mpr hδ, zero_lt_one⟩
  let d_lo : ℝ := sInf (slope f_lo 0 '' {t ∈ Set.Icc (-δ) 1 | 0 < t})
  let d_hi : ℝ := sInf (slope f_hi 0 '' {t ∈ Set.Icc (-δ) 1 | 0 < t})
  have htend_lo : Filter.Tendsto (slope f_lo 0) (𝓝[>] 0) (𝓝 d_lo) := by
    have hd := hlo_Icc.hasDerivWithinAt_sInf_slope_of_mem_interior h0_int
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hd; exact hd
  have htend_hi : Filter.Tendsto (slope f_hi 0) (𝓝[>] 0) (𝓝 d_hi) := by
    have hd := hhi_Icc.hasDerivWithinAt_sInf_slope_of_mem_interior h0_int
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hd; exact hd
  let v : RealInterval := ⟨Min.min d_lo d_hi, Max.max d_lo d_hi, min_le_max⟩
  refine ⟨v, ?_, ?_⟩
  · rw [hasGHDirDerivAt_def]
    have hEq :
        (fun t : ℝ ↦ ((RealInterval.smul t⁻¹
          ((extVal F (x + t • d)).gHSub (extVal F x))).gHSub v).ivfNorm) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ Max.max |Min.min (slope f_lo 0 t) (slope f_hi 0 t) - v.lo|
          |Max.max (slope f_lo 0 t) (slope f_hi 0 t) - v.hi| := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [RealInterval.ivfNorm_gHSub_eq, RealInterval.smul_lo_of_nonneg (inv_pos.mpr ht).le,
        RealInterval.smul_hi_of_nonneg (inv_pos.mpr ht).le,
        RealInterval.gHSub_lo, RealInterval.gHSub_hi,
        mul_min_of_nonneg _ _ (inv_pos.mpr ht).le,
        mul_max_of_nonneg _ _ (inv_pos.mpr ht).le]
      simp only [f_lo, f_hi, γ, slope_def_field, sub_zero, zero_smul, add_zero, inv_mul_eq_div]
    have ht_lo : Filter.Tendsto
        (fun t ↦ |Min.min (slope f_lo 0 t) (slope f_hi 0 t) - v.lo|) (𝓝[>] 0) (𝓝 0) := by
      simpa [v] using
        ((htend_lo.min htend_hi).sub (tendsto_const_nhds (x := Min.min d_lo d_hi))).abs
    have ht_hi : Filter.Tendsto
        (fun t ↦ |Max.max (slope f_lo 0 t) (slope f_hi 0 t) - v.hi|) (𝓝[>] 0) (𝓝 0) := by
      simpa [v] using
        ((htend_lo.max htend_hi).sub (tendsto_const_nhds (x := Max.max d_lo d_hi))).abs
    have ht_max : Filter.Tendsto
        (fun t ↦ Max.max |Min.min (slope f_lo 0 t) (slope f_hi 0 t) - v.lo|
          |Max.max (slope f_lo 0 t) (slope f_hi 0 t) - v.hi|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [max_self] using ht_lo.max ht_hi
    exact ht_max.congr' hEq.symm
  · have h1_mem : (1 : ℝ) ∈ {t ∈ Set.Icc (-δ) 1 | 0 < t} :=
      ⟨⟨by linarith, le_rfl⟩, zero_lt_one⟩
    have hd_lo_le : d_lo ≤ (extVal F y).lo - (extVal F x).lo := by
      dsimp only [d_lo]
      simpa [slope_def_field, f_lo, γ, d] using
        csInf_le (bddBelow_slope_lt_of_mem_interior hlo_Icc h0_int) ⟨1, h1_mem, rfl⟩
    have hd_hi_le : d_hi ≤ (extVal F y).hi - (extVal F x).hi := by
      dsimp only [d_hi]
      simpa [slope_def_field, f_hi, γ, d] using
        csInf_le (bddBelow_slope_lt_of_mem_interior hhi_Icc h0_int) ⟨1, h1_mem, rfl⟩
    rw [RealInterval.leLU_iff, RealInterval.gHSub_lo, RealInterval.gHSub_hi]
    exact ⟨min_le_min hd_lo_le hd_hi_le, max_le_max hd_lo_le hd_hi_le⟩

/-- Existence and secant upper bound for the forward directional `gH`-derivative of a convex
extended IVF `F : E → WithTop RealInterval` at an interior domain point
`x ∈ interior (extDom F)` toward any `y ∈ extDom F`. -/
theorem convex_extIVF_exists_ghDirDeriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → WithTop RealInterval} (hF : IsConvexExtIVF F)
    {x y : E} (hx : x ∈ interior (extDom F)) (hy : y ∈ extDom F) :
    ∃ v : RealInterval,
      HasGHDirDerivAt (extVal F) v x (y - x) ∧
      v.leLU ((extVal F y).gHSub (extVal F x)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ x - t • (y - x)) 0 := by fun_prop
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x - t • (y - x) ∈ extDom F :=
    hcont (by simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨δ, hδ, hx_opp⟩ := hmem.exists_gt
  exact convex_extIVF_exists_ghDirDeriv_le_of_mem_neg_ray hF (interior_subset hx) hy hδ hx_opp

/-- Boundary sharpness: for the proper convex extended IVF `F(t) = [-√t, -√t]` on `[0, 1]`
and `⊤` elsewhere, the forward directional `gH`-derivative at the boundary point
`x = 0 ∈ extDom F` toward `y = 1 ∈ extDom F` does not exist in `RealInterval`. -/
theorem not_exists_ghDirDeriv_at_boundary_sqrt :
    let F : ℝ → WithTop RealInterval :=
      fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1
        then (RealInterval.singleton (-Real.sqrt t) : WithTop RealInterval) else ⊤
    IsProperExtIVF F ∧ IsConvexExtIVF F ∧
      (0 : ℝ) ∈ extDom F ∧ (1 : ℝ) ∈ extDom F ∧
      ¬ ∃ v : RealInterval, HasGHDirDerivAt (extVal F) v 0 (1 - 0) := by
  intro F
  have hdom : extDom F = Set.Icc (0 : ℝ) 1 := by
    ext t; simp only [mem_extDom_iff, F]; split_ifs with ht <;> simp [ht]
  have hconv_sqrt : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
    refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
    apply Real.le_sqrt_of_sq_le
    have hdiff : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
    have hsq : a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      have h1 : x = (a + b) * Real.sqrt x ^ 2 := by rw [hab, one_mul, Real.sq_sqrt hx]
      have h2 : y = (a + b) * Real.sqrt y ^ 2 := by rw [hab, one_mul, Real.sq_sqrt hy]
      calc a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = a * ((a + b) * Real.sqrt x ^ 2) + b * ((a + b) * Real.sqrt y ^ 2) -
              (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by rw [← h1, ← h2]
        _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    simpa [smul_eq_mul] using sub_nonneg.mp (hsq ▸ hdiff)
  have hneg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ -Real.sqrt t) :=
    (hconv_sqrt.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)).neg
  have hconv : IsConvexExtIVF F := by
    rw [isConvexExtIVF_iff_convexOn, hdom]
    have hlo : (fun x ↦ (extLo (F x)).toReal) = fun x ↦
        if x ∈ Set.Icc (0 : ℝ) 1 then -Real.sqrt x else 0 := by
      ext x; simp only [F]; split_ifs with hx <;> simp
    have hhi : (fun x ↦ (extHi (F x)).toReal) = fun x ↦ (extLo (F x)).toReal := by
      ext x; simp only [F]; split_ifs with hx <;> simp
    have hcongr : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then -Real.sqrt x else 0) :=
      hneg_conv.congr fun x hx ↦ by simp [hx]
    rw [hhi, hlo]; exact ⟨hcongr, hcongr⟩
  refine ⟨⟨0, by simp [F]⟩, hconv, by simp [F], by simp [F], ?_⟩
  rintro ⟨v, hv⟩
  rw [hasGHDirDerivAt_def, sub_zero] at hv
  have hsmall :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (min 1 (1 / (|v.lo| + 2) ^ 2)) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity))
  obtain ⟨t, ⟨htpos, htmin⟩, htv⟩ := (hsmall.and (hv (Iio_mem_nhds zero_lt_one))).exists
  have hF0 : extVal F 0 = RealInterval.singleton 0 := by simp [extVal, F]
  have hmem : 0 ≤ t ∧ t ≤ 1 := ⟨htpos.le, (htmin.trans_le (min_le_left _ _)).le⟩
  have hFt : extVal F t = RealInterval.singleton (-Real.sqrt t) := by simp [extVal, F, hmem]
  have hnorm_eq :
      ((RealInterval.smul t⁻¹ ((extVal F (0 + t • (1 : ℝ))).gHSub
        (extVal F 0))).gHSub v).ivfNorm =
        Max.max |-(Real.sqrt t / t) - v.lo| |-(Real.sqrt t / t) - v.hi| := by
    simp only [smul_eq_mul, mul_one, zero_add, hFt, hF0, RealInterval.gHSub_singleton_zero,
      RealInterval.ivfNorm_gHSub_eq, RealInterval.smul_lo_of_nonneg (inv_pos.mpr htpos).le,
      RealInterval.smul_hi_of_nonneg (inv_pos.mpr htpos).le,
      RealInterval.singleton_lo, RealInterval.singleton_hi, inv_mul_eq_div, neg_div]
  dsimp only at htv
  rw [hnorm_eq] at htv
  have hlo_lt : |-(Real.sqrt t / t) - v.lo| < 1 := (le_max_left _ _).trans_lt htv
  have hsqrt_inv : Real.sqrt t / t = 1 / Real.sqrt t := by
    conv_lhs => rhs; rw [← Real.mul_self_sqrt htpos.le]
    rw [div_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr htpos), one_div]
  have ht_small : t < (1 / (|v.lo| + 2)) ^ 2 := by
    simpa [one_div, inv_pow] using htmin.trans_le (min_le_right _ _)
  have hsq : Real.sqrt t < 1 / (|v.lo| + 2) := by
    calc Real.sqrt t < Real.sqrt ((1 / (|v.lo| + 2)) ^ 2) := Real.sqrt_lt_sqrt htpos.le ht_small
      _ = 1 / (|v.lo| + 2) := Real.sqrt_sq (by positivity)
  have hgt : |v.lo| + 2 < 1 / Real.sqrt t := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr htpos), mul_comm]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < |v.lo| + 2)).mp hsq
  have hcontra : 1 ≤ |-(Real.sqrt t / t) - v.lo| := by
    rw [hsqrt_inv, show -(1 / Real.sqrt t) - v.lo = -(1 / Real.sqrt t + v.lo) by ring, abs_neg]
    exact (by linarith [neg_abs_le v.lo] : 1 ≤ 1 / Real.sqrt t + v.lo).trans (le_abs_self _)
  linarith

end

end NumericalAnalysis
