module

public import PaperLib.Analysis.PDE.ParabolicCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Rescaled Time and Subcritical Radial Spatial Cutoffs for Parabolic Capacity

Explicit smooth bump and transition profiles, power-rescaled time cutoffs, radial power-cutoff
Laplacian factorizations, and subcritical algebraic radial cutoffs for the Mitidieri--Pohozaev
parabolic capacity method on a finite-dimensional real inner product space `E`.

## Main declarations

* `TauCeti.PDE.parabolicCapBumpUnit`, `TauCeti.PDE.radialCutoffProfile`,
  `TauCeti.PDE.logCutoffProfile`: explicit smooth bump on `[5/4, 7/4] ⊂ (1, 2)` and smooth
  transition step cutoffs on `[1, 2]` and `[0, 1]`.
* `TauCeti.PDE.timePowerCutoff`, `TauCeti.PDE.timeProfileCapI0_timePowerCutoff`,
  `TauCeti.PDE.setIntegral_Ioo_pow_pos`, `TauCeti.PDE.timeProfileCapI1_timePowerCutoff`:
  power-rescaled time cutoffs $\eta(t / T)^k$, positivity, and exact scaling of $I_0$ and $I_1$.
* `TauCeti.PDE.radialPowerProfile`, `TauCeti.PDE.radialPowerQuadFactor`,
  `TauCeti.PDE.radialPowerCapConst`, `TauCeti.PDE.laplacian_radialPowerProfile`,
  `TauCeti.PDE.capDensity_radialPowerProfile`, `TauCeti.PDE.capDensity_radialPowerProfile_le`:
  Laplacian factorization and pointwise capacity density bound for $\rho(|x|^2)^k$.
* `TauCeti.PDE.subcriticalRadialCutoff`, `TauCeti.PDE.spaceProfileCapK0_subcriticalRadialCutoff`,
  `TauCeti.PDE.spaceProfileCapK2_subcriticalRadialCutoff`: subcritical radial cutoffs
  $\xi(|x|^2 / R^2)^k$ with $K_0$ and $K_2$ scaling.

## References

* Mohamed Jleli, Bessem Samet, *On the Zero-Mass Problem of Bandle, Levine, and Zhang*,
  arXiv:2609.22458 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian

namespace TauCeti.PDE

/-! ### 1. Smooth Bump and Transition Profiles -/

section SmoothProfiles

/-- Explicit smooth bump function on `ℝ` supported on `[5 / 4, 7 / 4] ⊂ (1, 2)`, built from
`expNegInvGlue`. -/
def parabolicCapBumpUnit (s : ℝ) : ℝ :=
  expNegInvGlue (s - 5 / 4) * expNegInvGlue (7 / 4 - s)

lemma parabolicCapBumpUnit_def (s : ℝ) :
    parabolicCapBumpUnit s = expNegInvGlue (s - 5 / 4) * expNegInvGlue (7 / 4 - s) :=
  rfl

/-- `parabolicCapBumpUnit` is everywhere nonnegative. -/
theorem parabolicCapBumpUnit_nonneg (s : ℝ) : 0 ≤ parabolicCapBumpUnit s :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- `parabolicCapBumpUnit` is bounded above by `1`. -/
theorem parabolicCapBumpUnit_le_one (s : ℝ) : parabolicCapBumpUnit s ≤ 1 := by
  rw [parabolicCapBumpUnit_def]
  calc
    expNegInvGlue (s - 5 / 4) * expNegInvGlue (7 / 4 - s)
      ≤ 1 * 1 := mul_le_mul (expNegInvGlue.lt_one _).le (expNegInvGlue.lt_one _).le
        (expNegInvGlue.nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- `parabolicCapBumpUnit` is strictly positive precisely on `(5 / 4, 7 / 4)`. -/
theorem parabolicCapBumpUnit_pos_iff {s : ℝ} :
    0 < parabolicCapBumpUnit s ↔ s ∈ Set.Ioo (5 / 4 : ℝ) (7 / 4) := by
  constructor
  · intro h
    rw [parabolicCapBumpUnit_def, mul_pos_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · constructor <;>
        [exact lt_of_not_ge fun hs ↦
          (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)).symm.not_lt h1;
         exact lt_of_not_ge fun hs ↦
          (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)).symm.not_lt h2]
    · exact False.elim ((expNegInvGlue.nonneg _).not_gt h1)
  · intro hs
    exact mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hs.1))
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hs.2))

/-- `parabolicCapBumpUnit` vanishes precisely outside `(5 / 4, 7 / 4)`. -/
@[simp]
theorem parabolicCapBumpUnit_eq_zero_iff {s : ℝ} :
    parabolicCapBumpUnit s = 0 ↔ s ≤ 5 / 4 ∨ 7 / 4 ≤ s := by
  rw [parabolicCapBumpUnit_def, mul_eq_zero, expNegInvGlue.zero_iff_nonpos,
    expNegInvGlue.zero_iff_nonpos, sub_nonpos, sub_nonpos]

/-- `parabolicCapBumpUnit` vanishes on `(-∞, 5 / 4]`. -/
theorem parabolicCapBumpUnit_eq_zero_of_le {s : ℝ} (hs : s ≤ 5 / 4) :
    parabolicCapBumpUnit s = 0 :=
  parabolicCapBumpUnit_eq_zero_iff.mpr (Or.inl hs)

/-- `parabolicCapBumpUnit` vanishes on `[7 / 4, ∞)`. -/
theorem parabolicCapBumpUnit_eq_zero_of_ge {s : ℝ} (hs : 7 / 4 ≤ s) :
    parabolicCapBumpUnit s = 0 :=
  parabolicCapBumpUnit_eq_zero_iff.mpr (Or.inr hs)

/-- `parabolicCapBumpUnit` vanishes outside `[5 / 4, 7 / 4]`. -/
@[simp]
theorem parabolicCapBumpUnit_eq_zero_of_notMem {s : ℝ}
    (hs : s ∉ Set.Icc (5 / 4 : ℝ) (7 / 4)) : parabolicCapBumpUnit s = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  exact parabolicCapBumpUnit_eq_zero_iff.mpr (hs.imp le_of_lt le_of_lt)

/-- `parabolicCapBumpUnit` is infinitely smooth on `ℝ`. -/
theorem contDiff_parabolicCapBumpUnit {n : ℕ∞} : ContDiff ℝ n parabolicCapBumpUnit :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The open support of `parabolicCapBumpUnit` is `(5 / 4, 7 / 4)`. -/
theorem support_parabolicCapBumpUnit :
    Function.support parabolicCapBumpUnit = Set.Ioo (5 / 4 : ℝ) (7 / 4) := by
  ext s
  simp only [Function.mem_support, ne_eq, parabolicCapBumpUnit_eq_zero_iff, not_or, not_le,
    mem_Ioo]

/-- The topological support of `parabolicCapBumpUnit` is `[5 / 4, 7 / 4]`. -/
theorem tsupport_parabolicCapBumpUnit :
    tsupport parabolicCapBumpUnit = Set.Icc (5 / 4 : ℝ) (7 / 4) := by
  rw [tsupport, support_parabolicCapBumpUnit, closure_Ioo (by norm_num)]

/-- `parabolicCapBumpUnit` has compact support. -/
theorem hasCompactSupport_parabolicCapBumpUnit : HasCompactSupport parabolicCapBumpUnit :=
  HasCompactSupport.intro isCompact_Icc fun _ hs ↦ parabolicCapBumpUnit_eq_zero_of_notMem hs

/-- The topological support of `parabolicCapBumpUnit` is contained in `(1, 2)`. -/
theorem tsupport_parabolicCapBumpUnit_subset_Ioo :
    tsupport parabolicCapBumpUnit ⊆ Set.Ioo (1 : ℝ) 2 := by
  rw [tsupport_parabolicCapBumpUnit]
  intro s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The topological support of `parabolicCapBumpUnit` is contained in `(0, ∞)`. -/
theorem tsupport_parabolicCapBumpUnit_subset_Ioi :
    tsupport parabolicCapBumpUnit ⊆ Set.Ioi (0 : ℝ) :=
  tsupport_parabolicCapBumpUnit_subset_Ioo.trans fun _ hs ↦ zero_lt_one.trans hs.1

/-- `parabolicCapBumpUnit` is strictly positive at `3 / 2`. -/
theorem parabolicCapBumpUnit_three_halves_pos : 0 < parabolicCapBumpUnit (3 / 2) :=
  parabolicCapBumpUnit_pos_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `parabolicCapBumpUnit` is not identically zero. -/
theorem parabolicCapBumpUnit_ne_zero : parabolicCapBumpUnit ≠ 0 := fun h ↦
  lt_irrefl 0 (h ▸ parabolicCapBumpUnit_three_halves_pos)

/-- Explicit smooth radial cutoff step profile on `ℝ`, equal to `1` on `(-∞, 1]` and `0` on
`[2, ∞)`. -/
def radialCutoffProfile (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

lemma radialCutoffProfile_def (s : ℝ) :
    radialCutoffProfile s = Real.smoothTransition (2 - s) := rfl

/-- `radialCutoffProfile` is infinitely smooth on `ℝ`. -/
theorem contDiff_radialCutoffProfile {n : ℕ∞} : ContDiff ℝ n radialCutoffProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `radialCutoffProfile` is everywhere nonnegative. -/
theorem radialCutoffProfile_nonneg (s : ℝ) : 0 ≤ radialCutoffProfile s :=
  Real.smoothTransition.nonneg _

/-- `radialCutoffProfile` is bounded above by `1`. -/
theorem radialCutoffProfile_le_one (s : ℝ) : radialCutoffProfile s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `radialCutoffProfile s = 1` if and only if `s ≤ 1`. -/
@[simp]
theorem radialCutoffProfile_eq_one_iff {s : ℝ} : radialCutoffProfile s = 1 ↔ s ≤ 1 := by
  rw [radialCutoffProfile_def, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- `radialCutoffProfile s = 0` if and only if `2 ≤ s`. -/
@[simp]
theorem radialCutoffProfile_eq_zero_iff {s : ℝ} : radialCutoffProfile s = 0 ↔ 2 ≤ s := by
  rw [radialCutoffProfile_def, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- `radialCutoffProfile` equals `1` on `(-∞, 1]`. -/
theorem radialCutoffProfile_eq_one_of_le {s : ℝ} (hs : s ≤ 1) : radialCutoffProfile s = 1 :=
  radialCutoffProfile_eq_one_iff.mpr hs

/-- `radialCutoffProfile` equals `0` on `[2, ∞)`. -/
theorem radialCutoffProfile_eq_zero_of_ge {s : ℝ} (hs : 2 ≤ s) : radialCutoffProfile s = 0 :=
  radialCutoffProfile_eq_zero_iff.mpr hs

/-- Explicit smooth logarithmic cutoff step profile on `ℝ`, equal to `1` on `(-∞, 0]` and `0` on
`[1, ∞)`. -/
def logCutoffProfile (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

lemma logCutoffProfile_def (s : ℝ) : logCutoffProfile s = Real.smoothTransition (1 - s) := rfl

/-- `logCutoffProfile` is infinitely smooth on `ℝ`. -/
theorem contDiff_logCutoffProfile {n : ℕ∞} : ContDiff ℝ n logCutoffProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `logCutoffProfile` is everywhere nonnegative. -/
theorem logCutoffProfile_nonneg (s : ℝ) : 0 ≤ logCutoffProfile s :=
  Real.smoothTransition.nonneg _

/-- `logCutoffProfile` is bounded above by `1`. -/
theorem logCutoffProfile_le_one (s : ℝ) : logCutoffProfile s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `logCutoffProfile s = 1` if and only if `s ≤ 0`. -/
@[simp]
theorem logCutoffProfile_eq_one_iff {s : ℝ} : logCutoffProfile s = 1 ↔ s ≤ 0 := by
  rw [logCutoffProfile_def, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- `logCutoffProfile s = 0` if and only if `1 ≤ s`. -/
@[simp]
theorem logCutoffProfile_eq_zero_iff {s : ℝ} : logCutoffProfile s = 0 ↔ 1 ≤ s := by
  rw [logCutoffProfile_def, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- `logCutoffProfile` equals `1` on `(-∞, 0]`. -/
theorem logCutoffProfile_eq_one_of_le {s : ℝ} (hs : s ≤ 0) : logCutoffProfile s = 1 :=
  logCutoffProfile_eq_one_iff.mpr hs

/-- `logCutoffProfile` equals `0` on `[1, ∞)`. -/
theorem logCutoffProfile_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : logCutoffProfile s = 0 :=
  logCutoffProfile_eq_zero_iff.mpr hs

end SmoothProfiles

/-! ### 2. Rescaled Power Time Cutoff -/

section TimeCutoff

/-- Rescaled power time cutoff `η_T(t) = (η (t / T)) ^ k`. -/
def timePowerCutoff (η : ℝ → ℝ) (k : ℕ) (T t : ℝ) : ℝ := η (t / T) ^ k

lemma timePowerCutoff_def (η : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    timePowerCutoff η k T = fun t ↦ η (t / T) ^ k := rfl

@[simp, grind =]
theorem timePowerCutoff_apply (η : ℝ → ℝ) (k : ℕ) (T t : ℝ) :
    timePowerCutoff η k T t = η (t / T) ^ k := rfl

/-- `timePowerCutoff η k T` is nonnegative when `η` is nonnegative. -/
theorem timePowerCutoff_nonneg {η : ℝ → ℝ} (hη : ∀ s, 0 ≤ η s) (k : ℕ) (T t : ℝ) :
    0 ≤ timePowerCutoff η k T t := pow_nonneg (hη _) k

/-- `timePowerCutoff η k T` inherits `ContDiff ℝ n` regularity from `η`. -/
theorem contDiff_timePowerCutoff {n : WithTop ℕ∞} {η : ℝ → ℝ} (hη : ContDiff ℝ n η)
    (k : ℕ) (T : ℝ) : ContDiff ℝ n (timePowerCutoff η k T) :=
  (hη.comp (contDiff_id.div_const T)).pow k

/-- Topological support preimage inclusion for `timePowerCutoff` when `0 < k`. -/
theorem tsupport_timePowerCutoff_subset_preimage {η : ℝ → ℝ} {k : ℕ} (hk : 0 < k) (T : ℝ) :
    tsupport (timePowerCutoff η k T) ⊆ (fun t ↦ t / T) ⁻¹' tsupport η := by
  refine closure_minimal (fun t ht ↦ ?_)
    ((isClosed_tsupport η).preimage (continuous_id.div_const T))
  rw [Function.mem_support, timePowerCutoff_apply] at ht
  exact subset_tsupport η fun h0 ↦ ht (by simp [h0, hk.ne'])

/-- When `tsupport η ⊆ (1, 2)`, `0 < k`, and `0 < T`,
`tsupport (timePowerCutoff η k T) ⊆ (T, 2 * T)`. -/
theorem tsupport_timePowerCutoff_subset_Ioo {η : ℝ → ℝ}
    (hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2) {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    tsupport (timePowerCutoff η k T) ⊆ Set.Ioo T (2 * T) := by
  intro t ht
  have hmem := hη_supp (tsupport_timePowerCutoff_subset_preimage hk T ht)
  exact ⟨(one_lt_div hT).mp hmem.1, (div_lt_iff₀ hT).mp hmem.2⟩

/-- When `tsupport η ⊆ (1, 2)`, `0 < k`, and `0 < T`,
`tsupport (timePowerCutoff η k T) ⊆ (0, ∞)`. -/
theorem tsupport_timePowerCutoff_subset_Ioi {η : ℝ → ℝ}
    (hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2) {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    tsupport (timePowerCutoff η k T) ⊆ Set.Ioi (0 : ℝ) :=
  (tsupport_timePowerCutoff_subset_Ioo hη_supp hk hT).trans fun _ ht ↦ hT.trans ht.1

/-- `timePowerCutoff η k T` has compact support when `η` has compact support, `0 < k`, and
`T ≠ 0`. -/
theorem hasCompactSupport_timePowerCutoff {η : ℝ → ℝ} (hη_cs : HasCompactSupport η)
    {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : T ≠ 0) :
    HasCompactSupport (timePowerCutoff η k T) := by
  refine (hη_cs.isCompact.image (continuous_const_mul T)).of_isClosed_subset
    (isClosed_tsupport _) fun t ht ↦ ?_
  exact ⟨t / T, tsupport_timePowerCutoff_subset_preimage hk T ht, mul_div_cancel₀ t hT⟩

/-- Scaling of the temporal mass $I_0(\eta_T) = \bigl(\int_1^2 \eta(s)^k\,ds\bigr) T$. -/
theorem timeProfileCapI0_timePowerCutoff {η : ℝ → ℝ}
    (hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2) {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    timeProfileCapI0 (timePowerCutoff η k T) = (∫ s in Set.Ioo (1 : ℝ) 2, η s ^ k) * T := by
  rw [timeProfileCapI0_def]
  have hzero_Ioi : ∀ t ∉ Set.Ioi (0 : ℝ), timePowerCutoff η k T t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport
      fun hmem ↦ ht (tsupport_timePowerCutoff_subset_Ioi hη_supp hk hT hmem)
  have hzero_Ioo : ∀ s ∉ Set.Ioo (1 : ℝ) 2, η s ^ k = 0 := fun s hs ↦ by
    have hs0 : η s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hs (hη_supp hmem)
    simp [hs0, hk.ne']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_Ioi]
  simp_rw [timePowerCutoff_apply]
  rw [Measure.integral_comp_div (fun s ↦ η s ^ k) T, smul_eq_mul, abs_of_pos hT, mul_comm T,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_Ioo]

/-- Positivity of $\int_1^2 \eta(s)^k\,ds$ for continuous nonnegative nonzero $\eta$ supported in
`(1, 2)`. -/
theorem setIntegral_Ioo_pow_pos {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_nn : ∀ s, 0 ≤ η s)
    (hη_ne : η ≠ 0) (hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2) (k : ℕ) :
    0 < ∫ s in Set.Ioo (1 : ℝ) 2, η s ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hcs : HasCompactSupport (fun s ↦ η s ^ k) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun s hs ↦ ?_
    have hs0 : η s = 0 := image_eq_zero_of_notMem_tsupport
      fun hmem ↦ hs (Ioo_subset_Icc_self (hη_supp hmem))
    simp [hs0, hk.ne']
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hη_ne
  have hzero : ∀ s ∉ Set.Ioo (1 : ℝ) 2, η s ^ k = 0 := fun s hs ↦ by
    have hs' : η s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hs (hη_supp hmem)
    simp [hs', hk.ne']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact (hη_cont.pow k).integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs
    (fun s ↦ pow_nonneg (hη_nn s) k) (x := s₀) (pow_ne_zero k hs₀)

/-- Scaling identity for the temporal capacity $I_1(\eta_T) = C_\eta\,T^{1 - p'}$ for any
`C^1` nonnegative profile `η` supported in `(1, 2)` and `p' < k`. -/
theorem timeProfileCapI1_timePowerCutoff {p : ℝ} (hp : 1 < p) {η : ℝ → ℝ}
    (hη_cd : ContDiff ℝ 1 η) (hη_nn : ∀ s, 0 ≤ η s)
    (hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2) {k : ℕ}
    (hkp : Real.conjExponent p < k) {T : ℝ} (hT : 0 < T) :
    timeProfileCapI1 p (timePowerCutoff η k T) =
      ENNReal.ofReal ((k : ℝ) ^ Real.conjExponent p *
        ∫ s in Set.Ioo (1 : ℝ) 2,
          η s ^ ((k : ℝ) - Real.conjExponent p) * |deriv η s| ^ Real.conjExponent p) *
        ENNReal.ofReal (T ^ (1 - Real.conjExponent p)) := by
  have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq0 : 0 < Real.conjExponent p := zero_lt_one.trans hq1
  have hk2 : 2 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hq1.trans hkp)
  have hk1 : 1 ≤ k := by omega
  have hkq_pos : 0 < (k : ℝ) - Real.conjExponent p := sub_pos.mpr hkp
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable one_ne_zero
  have hderiv : ∀ t : ℝ, deriv (timePowerCutoff η k T) t =
      (k : ℝ) * η (t / T) ^ (k - 1) * deriv η (t / T) * T⁻¹ := fun t ↦ by
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / T) T⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const T
    simpa [timePowerCutoff_def, mul_assoc] using
      (((hη_diff (t / T)).hasDerivAt.comp t hdiv).fun_pow k).deriv
  have hpt : ∀ t : ℝ, capDensity p (deriv (timePowerCutoff η k T) t) (timePowerCutoff η k T t) =
      ENNReal.ofReal (T ^ (-Real.conjExponent p)) *
        ENNReal.ofReal ((k : ℝ) ^ Real.conjExponent p *
          η (t / T) ^ ((k : ℝ) - Real.conjExponent p) *
          |deriv η (t / T)| ^ Real.conjExponent p) := by
    intro t
    rw [hderiv t, timePowerCutoff_apply]
    rcases (hη_nn (t / T)).eq_or_lt with h0 | hpos
    · simp [← h0, zero_pow (by omega : k - 1 ≠ 0), zero_pow (by omega : k ≠ 0), hp,
        Real.zero_rpow hkq_pos.ne']
    · rw [capDensity_of_pos hp (pow_pos hpos k), ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      congr 1
      set s := t / T
      set q := Real.conjExponent p
      have hk0 : (0 : ℝ) < k := by positivity
      have habs : |(k : ℝ) * η s ^ (k - 1) * deriv η s * T⁻¹| =
          (k : ℝ) * η s ^ (k - 1) * |deriv η s| * T⁻¹ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (pow_pos hpos _),
          abs_of_pos (inv_pos.mpr hT)]
      rw [habs, Real.mul_rpow (by positivity) (inv_nonneg.mpr hT.le),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow hk0.le (pow_nonneg hpos.le _), Real.inv_rpow hT.le, ← Real.rpow_neg hT.le,
        ← Real.rpow_natCast (η s) (k - 1), ← Real.rpow_mul hpos.le,
        ← Real.rpow_natCast (η s) k, ← Real.rpow_mul hpos.le, Nat.cast_sub hk1, Nat.cast_one]
      have hexp : η s ^ (((k : ℝ) - 1) * q) / η s ^ ((k : ℝ) * (q - 1)) =
          η s ^ ((k : ℝ) - q) := by
        rw [← Real.rpow_sub hpos]; congr 1; ring
      calc
        ((k : ℝ) ^ q * η s ^ (((k : ℝ) - 1) * q) * |deriv η s| ^ q * T ^ (-q)) /
            η s ^ ((k : ℝ) * (q - 1))
          = T ^ (-q) * ((k : ℝ) ^ q *
              (η s ^ (((k : ℝ) - 1) * q) / η s ^ ((k : ℝ) * (q - 1))) * |deriv η s| ^ q) := by ring
        _ = T ^ (-q) * ((k : ℝ) ^ q * η s ^ ((k : ℝ) - q) * |deriv η s| ^ q) := by rw [hexp]
  let g : ℝ → ℝ := fun s ↦
    (k : ℝ) ^ Real.conjExponent p * η s ^ ((k : ℝ) - Real.conjExponent p) *
      |deriv η s| ^ Real.conjExponent p
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Real.rpow_nonneg (hη_nn s) _))
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hg_supp : ∀ s ∉ Set.Ioo (1 : ℝ) 2, g s = 0 := fun s hs ↦ by
    have hs0 : η s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hs (hη_supp hmem)
    simp [g, hs0, Real.zero_rpow hkq_pos.ne']
  have hg_cont : Continuous g :=
    (continuous_const.mul (hη_cd.continuous.rpow_const fun _ ↦ Or.inr hkq_pos.le)).mul
      ((hη_cd.continuous_deriv le_rfl).abs.rpow_const fun _ ↦ Or.inr hq0.le)
  have hg_int : IntegrableOn g (Set.Ioo (1 : ℝ) 2) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hIoi : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (t / T))) =
      ∫⁻ t : ℝ, ENNReal.ofReal (g (t / T)) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
    · have ht_le : t / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hT.le
      rw [indicator_of_notMem ht, hg_supp _ fun hmem ↦ by linarith [hmem.1], ENNReal.ofReal_zero]
  rw [timeProfileCapI1_def]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hIoi]
  have hscale : (∫⁻ t : ℝ, ENNReal.ofReal (g (t / T))) =
      ENNReal.ofReal T * ∫⁻ s : ℝ, ENNReal.ofReal (g s) := by
    have hdiv : (fun t : ℝ ↦ ENNReal.ofReal (g (t / T))) =
        fun t : ℝ ↦ ENNReal.ofReal (g (T⁻¹ • t)) := by
      ext t; simp [div_eq_mul_inv, mul_comm]
    rw [hdiv, Measure.lintegral_comp_inv_smul volume (fun s ↦ ENNReal.ofReal (g s)) hT.ne',
      Module.finrank_self, pow_one, abs_of_pos hT]
  have hIoo_lint : (∫⁻ s : ℝ, ENNReal.ofReal (g s)) =
      ∫⁻ s in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (g s) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioo (1 : ℝ) 2
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, hg_supp s hs, ENNReal.ofReal_zero]
  rw [hscale, hIoo_lint, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  have hg_mul : (∫ s in Set.Ioo (1 : ℝ) 2, g s) =
      (k : ℝ) ^ Real.conjExponent p *
        ∫ s in Set.Ioo (1 : ℝ) 2,
          η s ^ ((k : ℝ) - Real.conjExponent p) * |deriv η s| ^ Real.conjExponent p := by
    simp_rw [g, mul_assoc]; exact integral_const_mul _ _
  have hT_pow : ENNReal.ofReal (T ^ (-Real.conjExponent p)) * ENNReal.ofReal T =
      ENNReal.ofReal (T ^ (1 - Real.conjExponent p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add_one hT.ne',
      neg_add_eq_sub]
  rw [← mul_assoc, hT_pow, mul_comm, hg_mul]

/-- Finiteness of $I_1(\eta_T)$ for `timePowerCutoff`. -/
theorem timeProfileCapI1_timePowerCutoff_lt_top {p : ℝ} (hp : 1 < p) {η : ℝ → ℝ}
    (hη_cd : ContDiff ℝ 1 η) (hη_nn : ∀ s, 0 ≤ η s)
    (hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2) {k : ℕ}
    (hkp : Real.conjExponent p < k) {T : ℝ} (hT : 0 < T) :
    timeProfileCapI1 p (timePowerCutoff η k T) < ⊤ := by
  rw [timeProfileCapI1_timePowerCutoff hp hη_cd hη_nn hη_supp hkp hT]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end TimeCutoff

/-! ### 3. Radial Power-Cutoff Laplacian Factorization -/

section RadialLaplacian

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial power profile `x ↦ (ρ (‖x‖ ^ 2)) ^ k` on `E`. -/
def radialPowerProfile (ρ : ℝ → ℝ) (k : ℕ) (x : E) : ℝ := ρ (‖x‖ ^ 2) ^ k

lemma radialPowerProfile_def (ρ : ℝ → ℝ) (k : ℕ) :
    radialPowerProfile ρ k = fun x : E ↦ ρ (‖x‖ ^ 2) ^ k := rfl

@[simp, grind =]
theorem radialPowerProfile_apply (ρ : ℝ → ℝ) (k : ℕ) (x : E) :
    radialPowerProfile ρ k x = ρ (‖x‖ ^ 2) ^ k := rfl

/-- `radialPowerProfile ρ k` is nonnegative whenever `ρ ≥ 0` on `[0, ∞)`. -/
theorem radialPowerProfile_nonneg {ρ : ℝ → ℝ} (hρ : ∀ s ≥ 0, 0 ≤ ρ s) (k : ℕ) (x : E) :
    0 ≤ radialPowerProfile ρ k x := pow_nonneg (hρ _ (sq_nonneg _)) k

/-- Quadratic radial Laplacian factor $Q_\rho(x)$ appearing in
$\Delta(\rho(|x|^2)^k) = \rho(|x|^2)^{k - 2} Q_\rho(x)$. -/
def radialPowerQuadFactor (N k : ℕ) (ρ : ℝ → ℝ) (x : E) : ℝ :=
  2 * (k : ℝ) * (N : ℝ) * ρ (‖x‖ ^ 2) * deriv ρ (‖x‖ ^ 2) +
    4 * (k : ℝ) * ((k : ℝ) - 1) * ‖x‖ ^ 2 * deriv ρ (‖x‖ ^ 2) ^ 2 +
    4 * (k : ℝ) * ‖x‖ ^ 2 * ρ (‖x‖ ^ 2) * deriv (deriv ρ) (‖x‖ ^ 2)

lemma radialPowerQuadFactor_def (N k : ℕ) (ρ : ℝ → ℝ) (x : E) :
    radialPowerQuadFactor N k ρ x =
      2 * (k : ℝ) * (N : ℝ) * ρ (‖x‖ ^ 2) * deriv ρ (‖x‖ ^ 2) +
        4 * (k : ℝ) * ((k : ℝ) - 1) * ‖x‖ ^ 2 * deriv ρ (‖x‖ ^ 2) ^ 2 +
        4 * (k : ℝ) * ‖x‖ ^ 2 * ρ (‖x‖ ^ 2) * deriv (deriv ρ) (‖x‖ ^ 2) := rfl

/-- Constant $C_0(N, k, p) = 3^{p' - 1} \max((2kN)^{p'}, (4k(k-1))^{p'}, (4k)^{p'})$ in the
pointwise radial capacity density bound. -/
def radialPowerCapConst (N k : ℕ) (p : ℝ) : ℝ :=
  3 ^ (Real.conjExponent p - 1) *
    max ((2 * (k : ℝ) * (N : ℝ)) ^ Real.conjExponent p)
      (max ((4 * (k : ℝ) * ((k : ℝ) - 1)) ^ Real.conjExponent p)
        ((4 * (k : ℝ)) ^ Real.conjExponent p))

lemma radialPowerCapConst_def (N k : ℕ) (p : ℝ) :
    radialPowerCapConst N k p =
      3 ^ (Real.conjExponent p - 1) *
        max ((2 * (k : ℝ) * (N : ℝ)) ^ Real.conjExponent p)
          (max ((4 * (k : ℝ) * ((k : ℝ) - 1)) ^ Real.conjExponent p)
            ((4 * (k : ℝ)) ^ Real.conjExponent p)) := rfl

/-- Positivity of `radialPowerCapConst N k p` when `0 < k`. -/
theorem radialPowerCapConst_pos (N : ℕ) {k : ℕ} (hk : 0 < k) (p : ℝ) :
    0 < radialPowerCapConst N k p := by
  rw [radialPowerCapConst_def]
  have h4k : 0 < (4 * (k : ℝ)) ^ Real.conjExponent p := by positivity
  exact mul_pos (by positivity) (lt_of_lt_of_le h4k ((le_max_right _ _).trans (le_max_right _ _)))

end RadialLaplacian

section RadialLaplacianInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `radialPowerProfile ρ k` inherits `ContDiff ℝ n` regularity from `ρ`. -/
theorem contDiff_radialPowerProfile {n : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ n ρ)
    (k : ℕ) : ContDiff ℝ n (radialPowerProfile (E := E) ρ k) :=
  (hρ.comp (contDiff_norm_sq ℝ)).pow k

variable [FiniteDimensional ℝ E]

/-- Factorization of the Laplacian of `x ↦ (ρ (‖x‖ ^ 2)) ^ k` for `C^2` functions `ρ` and
`2 ≤ k`. -/
theorem laplacian_radialPowerProfile {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) {k : ℕ} (hk : 2 ≤ k)
    (x : E) :
    Δ (radialPowerProfile (E := E) ρ k) x =
      ρ (‖x‖ ^ 2) ^ (k - 2) * radialPowerQuadFactor (Module.finrank ℝ E) k ρ x := by
  have hk1 : 1 ≤ k := by omega
  have hρ_diff : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ'_diff : Differentiable ℝ (deriv ρ) := hρ.deriv'.differentiable one_ne_zero
  have hg_cd : ContDiff ℝ 2 (fun s ↦ ρ s ^ k) := hρ.pow k
  have hrad : radialPowerProfile (E := E) ρ k = fun y : E ↦ (fun s ↦ ρ s ^ k) (‖y‖ ^ 2) := rfl
  have hd1 : deriv (fun s ↦ ρ s ^ k) = fun s ↦ (k : ℝ) * ρ s ^ (k - 1) * deriv ρ s := by
    ext s; exact ((hρ_diff s).hasDerivAt.fun_pow k).deriv
  have hd2 : ∀ s : ℝ, deriv (deriv (fun t ↦ ρ t ^ k)) s =
      (k : ℝ) * (((k - 1 : ℕ) : ℝ) * ρ s ^ (k - 2) * deriv ρ s * deriv ρ s +
        ρ s ^ (k - 1) * deriv (deriv ρ) s) := by
    intro s
    rw [hd1]
    have ha : HasDerivAt (fun t ↦ (k : ℝ) * ρ t ^ (k - 1))
        ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * ρ s ^ (k - 1 - 1) * deriv ρ s)) s :=
      ((hρ_diff s).hasDerivAt.fun_pow (k - 1)).const_mul (k : ℝ)
    have hab := ha.fun_mul (hρ'_diff s).hasDerivAt
    convert hab.deriv using 1
    simp only [Nat.sub_sub]
    ring
  rw [hrad, hg_cd.contDiffAt.laplacian_comp_norm_sq, hd2 (‖x‖ ^ 2), hd1]
  have hpow1 : ρ (‖x‖ ^ 2) ^ (k - 1) = ρ (‖x‖ ^ 2) ^ (k - 2) * ρ (‖x‖ ^ 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  rw [radialPowerQuadFactor_def, Nat.cast_sub hk1, Nat.cast_one]
  simp_rw [hpow1]
  ring

/-- Pointwise capacity density identity for `radialPowerProfile ρ k` when `1 < p` and
`2 * p' < k`. -/
theorem capDensity_radialPowerProfile {p : ℝ} (hp : 1 < p) {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ 2 ρ)
    (hρ_nn : ∀ s ≥ 0, 0 ≤ ρ s) {k : ℕ} (hkp : 2 * Real.conjExponent p < k) (x : E) :
    capDensity p (Δ (radialPowerProfile (E := E) ρ k) x) (radialPowerProfile ρ k x) =
      ENNReal.ofReal (ρ (‖x‖ ^ 2) ^ ((k : ℝ) - 2 * Real.conjExponent p) *
        |radialPowerQuadFactor (Module.finrank ℝ E) k ρ x| ^ Real.conjExponent p) := by
  have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hk3 : 3 ≤ k := by
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (by linarith : (2 : ℝ) < k))
  have hk2 : 2 ≤ k := by omega
  have hkq_pos : 0 < (k : ℝ) - 2 * Real.conjExponent p := sub_pos.mpr hkp
  rw [laplacian_radialPowerProfile hρ_cd hk2 x, radialPowerProfile_apply]
  rcases (hρ_nn (‖x‖ ^ 2) (sq_nonneg _)).eq_or_lt with h0 | hpos
  · simp [← h0, zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 2 ≠ 0), hp,
      Real.zero_rpow hkq_pos.ne']
  · rw [capDensity_of_pos hp (pow_pos hpos k)]
    congr 1
    set r := ρ (‖x‖ ^ 2)
    set Q := radialPowerQuadFactor (Module.finrank ℝ E) k ρ x
    set q := Real.conjExponent p
    have habs : |r ^ (k - 2) * Q| = r ^ (k - 2) * |Q| := by
      rw [abs_mul, abs_of_pos (pow_pos hpos _)]
    rw [habs, Real.mul_rpow (pow_nonneg hpos.le _) (abs_nonneg _),
      ← Real.rpow_natCast r (k - 2), ← Real.rpow_mul hpos.le,
      ← Real.rpow_natCast r k, ← Real.rpow_mul hpos.le, Nat.cast_sub hk2, Nat.cast_ofNat]
    have hexp : r ^ (((k : ℝ) - 2) * q) / r ^ ((k : ℝ) * (q - 1)) = r ^ ((k : ℝ) - 2 * q) := by
      rw [← Real.rpow_sub hpos]; congr 1; ring
    calc
      r ^ (((k : ℝ) - 2) * q) * |Q| ^ q / r ^ ((k : ℝ) * (q - 1))
        = (r ^ (((k : ℝ) - 2) * q) / r ^ ((k : ℝ) * (q - 1))) * |Q| ^ q := by ring
      _ = r ^ ((k : ℝ) - 2 * q) * |Q| ^ q := by rw [hexp]

/-- Pointwise three-term convexity upper bound on the capacity density of
`radialPowerProfile ρ k`. -/
theorem capDensity_radialPowerProfile_le {p : ℝ} (hp : 1 < p) {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ 2 ρ)
    (hρ_nn : ∀ s ≥ 0, 0 ≤ ρ s) {k : ℕ} (hkp : 2 * Real.conjExponent p < k) (x : E) :
    capDensity p (Δ (radialPowerProfile (E := E) ρ k) x) (radialPowerProfile ρ k x) ≤
      ENNReal.ofReal (radialPowerCapConst (Module.finrank ℝ E) k p *
        ρ (‖x‖ ^ 2) ^ ((k : ℝ) - 2 * Real.conjExponent p) *
        (|ρ (‖x‖ ^ 2) * deriv ρ (‖x‖ ^ 2)| ^ Real.conjExponent p +
          ‖x‖ ^ (2 * Real.conjExponent p) * |deriv ρ (‖x‖ ^ 2)| ^ (2 * Real.conjExponent p) +
          ‖x‖ ^ (2 * Real.conjExponent p) *
            |ρ (‖x‖ ^ 2) * deriv (deriv ρ) (‖x‖ ^ 2)| ^ Real.conjExponent p)) := by
  rw [capDensity_radialPowerProfile hp hρ_cd hρ_nn hkp x]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq0 : 0 < Real.conjExponent p := zero_lt_one.trans hq1
  have hk3 : 3 ≤ k := by
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (by linarith : (2 : ℝ) < k))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  set q := Real.conjExponent p
  set r := ρ (‖x‖ ^ 2)
  set d1 := deriv ρ (‖x‖ ^ 2)
  set d2 := deriv (deriv ρ) (‖x‖ ^ 2)
  set N := Module.finrank ℝ E
  set a₁ : ℝ := 2 * (k : ℝ) * (N : ℝ) * |r * d1|
  set a₂ : ℝ := 4 * (k : ℝ) * ((k : ℝ) - 1) * (‖x‖ ^ 2 * |d1| ^ 2)
  set a₃ : ℝ := 4 * (k : ℝ) * (‖x‖ ^ 2 * |r * d2|)
  have ha₁ : 0 ≤ a₁ := mul_nonneg (by positivity) (abs_nonneg _)
  have ha₂ : 0 ≤ a₂ := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk_ge1))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha₃ : 0 ≤ a₃ := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hQ_le : |radialPowerQuadFactor N k ρ x| ≤ a₁ + a₂ + a₃ := by
    rw [radialPowerQuadFactor_def]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
    have h1 : |2 * (k : ℝ) * (N : ℝ) * r * d1| = a₁ := by
      rw [show 2 * (k : ℝ) * (N : ℝ) * r * d1 = (2 * (k : ℝ) * (N : ℝ)) * (r * d1) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    have h2 : |4 * (k : ℝ) * ((k : ℝ) - 1) * ‖x‖ ^ 2 * d1 ^ 2| = a₂ := by
      rw [show 4 * (k : ℝ) * ((k : ℝ) - 1) * ‖x‖ ^ 2 * d1 ^ 2 =
          (4 * (k : ℝ) * ((k : ℝ) - 1)) * (‖x‖ ^ 2 * d1 ^ 2) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk_ge1)),
        abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
    have h3 : |4 * (k : ℝ) * ‖x‖ ^ 2 * r * d2| = a₃ := by
      rw [show 4 * (k : ℝ) * ‖x‖ ^ 2 * r * d2 = (4 * (k : ℝ)) * (‖x‖ ^ 2 * (r * d2)) by ring,
        abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg _)]
    rw [h1, h2, h3]
  have hsum_pow : (a₁ + a₂ + a₃) ^ q ≤ (3 : ℝ) ^ (q - 1) * (a₁ ^ q + a₂ ^ q + a₃ ^ q) := by
    let f : Fin 3 → ℝ := ![a₁, a₂, a₃]
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := f) hq1.le
      fun i _ ↦ by fin_cases i <;> [exact ha₁; exact ha₂; exact ha₃]
    simpa [f, Fin.sum_univ_three, add_assoc] using h
  set M := max ((2 * (k : ℝ) * (N : ℝ)) ^ q)
    (max ((4 * (k : ℝ) * ((k : ℝ) - 1)) ^ q) ((4 * (k : ℝ)) ^ q))
  have hx2 : (‖x‖ ^ 2) ^ q = ‖x‖ ^ (2 * q) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
  have hd1_2 : (|d1| ^ 2) ^ q = |d1| ^ (2 * q) := by
    rw [← Real.rpow_natCast |d1| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
  have ha₁_pow : a₁ ^ q ≤ M * |r * d1| ^ q := by
    dsimp [a₁]; rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have ha₂_pow : a₂ ^ q ≤ M * (‖x‖ ^ (2 * q) * |d1| ^ (2 * q)) := by
    dsimp [a₂]
    rw [Real.mul_rpow (mul_nonneg (by positivity) (sub_nonneg.mpr hk_ge1))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
      hx2, hd1_2]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have ha₃_pow : a₃ ^ q ≤ M * (‖x‖ ^ (2 * q) * |r * d2| ^ q) := by
    dsimp [a₃]
    rw [Real.mul_rpow (by positivity) (mul_nonneg (sq_nonneg _) (abs_nonneg _)),
      Real.mul_rpow (sq_nonneg _) (abs_nonneg _), hx2]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have hQ_pow : |radialPowerQuadFactor N k ρ x| ^ q ≤ radialPowerCapConst N k p *
      (|r * d1| ^ q + ‖x‖ ^ (2 * q) * |d1| ^ (2 * q) + ‖x‖ ^ (2 * q) * |r * d2| ^ q) := by
    calc
      |radialPowerQuadFactor N k ρ x| ^ q ≤ (a₁ + a₂ + a₃) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) hQ_le hq0.le
      _ ≤ (3 : ℝ) ^ (q - 1) * (a₁ ^ q + a₂ ^ q + a₃ ^ q) := hsum_pow
      _ ≤ (3 : ℝ) ^ (q - 1) * (M * |r * d1| ^ q + M * (‖x‖ ^ (2 * q) * |d1| ^ (2 * q)) +
          M * (‖x‖ ^ (2 * q) * |r * d2| ^ q)) :=
        mul_le_mul_of_nonneg_left (by linarith [ha₁_pow, ha₂_pow, ha₃_pow]) (by positivity)
      _ = _ := by rw [radialPowerCapConst_def]; ring
  have hr_pow : 0 ≤ r ^ ((k : ℝ) - 2 * q) :=
    Real.rpow_nonneg (hρ_nn (‖x‖ ^ 2) (sq_nonneg _)) _
  exact (mul_le_mul_of_nonneg_left hQ_pow hr_pow).trans_eq (by ring)

end RadialLaplacianInner

/-! ### 4. Subcritical Radial Cutoff -/

section SubcriticalCutoff

variable {E : Type*} [NormedAddCommGroup E]

/-- Subcritical rescaled radial cutoff `θ_R(x) = (ξ (‖x‖ ^ 2 / R ^ 2)) ^ k`. -/
def subcriticalRadialCutoff (ξ : ℝ → ℝ) (k : ℕ) (R : ℝ) (x : E) : ℝ :=
  radialPowerProfile (fun s ↦ ξ (s / R ^ 2)) k x

lemma subcriticalRadialCutoff_def (ξ : ℝ → ℝ) (k : ℕ) (R : ℝ) :
    subcriticalRadialCutoff (E := E) ξ k R = radialPowerProfile (fun s ↦ ξ (s / R ^ 2)) k := rfl

@[simp, grind =]
theorem subcriticalRadialCutoff_apply (ξ : ℝ → ℝ) (k : ℕ) (R : ℝ) (x : E) :
    subcriticalRadialCutoff ξ k R x = ξ (‖x‖ ^ 2 / R ^ 2) ^ k := rfl

/-- `subcriticalRadialCutoff ξ k R` is nonnegative when `ξ` is nonnegative. -/
theorem subcriticalRadialCutoff_nonneg {ξ : ℝ → ℝ} (hξ_nn : ∀ s, 0 ≤ ξ s)
    (k : ℕ) (R : ℝ) (x : E) : 0 ≤ subcriticalRadialCutoff ξ k R x := pow_nonneg (hξ_nn _) k

/-- `subcriticalRadialCutoff ξ k R` is bounded above by `1` when `0 ≤ ξ ≤ 1`. -/
theorem subcriticalRadialCutoff_le_one {ξ : ℝ → ℝ} (hξ_nn : ∀ s, 0 ≤ ξ s)
    (hξ_le : ∀ s, ξ s ≤ 1) (k : ℕ) (R : ℝ) (x : E) :
    subcriticalRadialCutoff ξ k R x ≤ 1 := pow_le_one₀ (hξ_nn _) (hξ_le _)

/-- `subcriticalRadialCutoff ξ k R x = 1` on `closedBall 0 R`. -/
theorem subcriticalRadialCutoff_eq_one_of_norm_le {ξ : ℝ → ℝ} (hξ_one : ∀ s ≤ 1, ξ s = 1)
    (k : ℕ) {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    subcriticalRadialCutoff ξ k R x = 1 := by
  have hdiv : ‖x‖ ^ 2 / R ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hR)).mpr (sq_le_sq' (by linarith [norm_nonneg x]) hx)
  rw [subcriticalRadialCutoff_apply, hξ_one _ hdiv, one_pow]

/-- `subcriticalRadialCutoff ξ k R x = 0` outside `ball 0 (√2 * R)`. -/
theorem subcriticalRadialCutoff_eq_zero_of_le_norm {ξ : ℝ → ℝ} (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0)
    {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {x : E} (hx : Real.sqrt 2 * R ≤ ‖x‖) :
    subcriticalRadialCutoff ξ k R x = 0 := by
  have hsq : 2 * R ^ 2 ≤ ‖x‖ ^ 2 := by
    calc
      2 * R ^ 2 = (Real.sqrt 2 * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ ≤ ‖x‖ ^ 2 := sq_le_sq' (by nlinarith [Real.sqrt_nonneg 2, norm_nonneg x]) hx
  rw [subcriticalRadialCutoff_apply, hξ_zero _ ((le_div_iff₀ (sq_pos_of_pos hR)).mpr hsq),
    zero_pow hk.ne']

/-- `tsupport (subcriticalRadialCutoff ξ k R) ⊆ closedBall 0 (√2 * R)`. -/
theorem tsupport_subcriticalRadialCutoff_subset_closedBall {ξ : ℝ → ℝ}
    (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    tsupport (subcriticalRadialCutoff (E := E) ξ k R) ⊆
      Metric.closedBall (0 : E) (Real.sqrt 2 * R) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun hgt ↦ hx (subcriticalRadialCutoff_eq_zero_of_le_norm hξ_zero hk hR hgt.le)

/-- `subcriticalRadialCutoff ξ k R` has compact support in a proper space. -/
theorem hasCompactSupport_subcriticalRadialCutoff [ProperSpace E] {ξ : ℝ → ℝ}
    (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (subcriticalRadialCutoff (E := E) ξ k R) :=
  (isCompact_closedBall (0 : E) (Real.sqrt 2 * R)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_subcriticalRadialCutoff_subset_closedBall hξ_zero hk hR)

/-- Scaling identity `subcriticalRadialCutoff ξ k R x = subcriticalRadialCutoff ξ k 1 (R⁻¹ • x)`.
-/
theorem subcriticalRadialCutoff_eq_comp_inv_smul [NormedSpace ℝ E] (ξ : ℝ → ℝ) (k : ℕ)
    (R : ℝ) (x : E) :
    subcriticalRadialCutoff ξ k R x = subcriticalRadialCutoff ξ k 1 (R⁻¹ • x) := by
  rw [subcriticalRadialCutoff_apply, subcriticalRadialCutoff_apply, norm_smul, Real.norm_eq_abs,
    abs_inv, mul_pow, inv_pow, sq_abs, one_pow, div_one, div_eq_inv_mul]

end SubcriticalCutoff

section SubcriticalCutoffInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `subcriticalRadialCutoff ξ k R` inherits `ContDiff ℝ n` regularity from `ξ`. -/
theorem contDiff_subcriticalRadialCutoff {n : WithTop ℕ∞} {ξ : ℝ → ℝ} (hξ : ContDiff ℝ n ξ)
    (k : ℕ) (R : ℝ) : ContDiff ℝ n (subcriticalRadialCutoff (E := E) ξ k R) :=
  contDiff_radialPowerProfile (hξ.comp (contDiff_id.div_const (R ^ 2))) k

variable [FiniteDimensional ℝ E]

/-- `Δ (subcriticalRadialCutoff ξ k R) = 0` on `ball 0 R`. -/
theorem laplacian_subcriticalRadialCutoff_eq_zero_of_norm_lt {ξ : ℝ → ℝ}
    (hξ_one : ∀ s ≤ 1, ξ s = 1) (k : ℕ) {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) :
    Δ (subcriticalRadialCutoff (E := E) ξ k R) x = 0 := by
  have hev : subcriticalRadialCutoff (E := E) ξ k R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact subcriticalRadialCutoff_eq_one_of_norm_le hξ_one k hR (mem_ball_zero_iff.mp hy).le
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

/-- `Δ (subcriticalRadialCutoff ξ k R) = 0` outside `closedBall 0 (√2 * R)`. -/
theorem laplacian_subcriticalRadialCutoff_eq_zero_of_lt_norm {ξ : ℝ → ℝ}
    (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : Real.sqrt 2 * R < ‖x‖) :
    Δ (subcriticalRadialCutoff (E := E) ξ k R) x = 0 := by
  have hev : subcriticalRadialCutoff (E := E) ξ k R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact subcriticalRadialCutoff_eq_zero_of_le_norm hξ_zero hk hR (le_of_lt hy)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

variable [MeasurableSpace E] [BorelSpace E]

/-- Spatial mass scaling $K_0(\theta_R) = K_0(\theta_1) R^N$ for `R > 0`. -/
theorem spaceProfileCapK0_subcriticalRadialCutoff (ξ : ℝ → ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    spaceProfileCapK0 (subcriticalRadialCutoff (E := E) ξ k R) =
      spaceProfileCapK0 (subcriticalRadialCutoff (E := E) ξ k 1) * R ^ Module.finrank ℝ E := by
  rw [spaceProfileCapK0_def, spaceProfileCapK0_def,
    show subcriticalRadialCutoff (E := E) ξ k R =
        fun x ↦ subcriticalRadialCutoff (E := E) ξ k 1 (R⁻¹ • x) from
      funext (subcriticalRadialCutoff_eq_comp_inv_smul ξ k R),
    Measure.integral_comp_inv_smul_of_nonneg volume _ hR.le, smul_eq_mul, mul_comm]

/-- Lower bound $\omega_N R^N \le K_0(\theta_R)$ for `subcriticalRadialCutoff`. -/
theorem volume_ball_one_le_spaceProfileCapK0_subcriticalRadialCutoff {ξ : ℝ → ℝ}
    (hξ_cont : Continuous ξ) (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_one : ∀ s ≤ 1, ξ s = 1)
    (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    (volume : Measure E).real (Metric.ball (0 : E) 1) * R ^ Module.finrank ℝ E ≤
      spaceProfileCapK0 (subcriticalRadialCutoff (E := E) ξ k R) := by
  rw [spaceProfileCapK0_subcriticalRadialCutoff ξ k hR]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR.le _)
  rw [spaceProfileCapK0_def]
  have hint1 : Integrable (subcriticalRadialCutoff (E := E) ξ k 1) :=
    (hξ_cont.comp ((continuous_norm.pow 2).div_const _)).pow k
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_subcriticalRadialCutoff hξ_zero hk one_pos)
  have hle := setIntegral_le_integral hint1
    (ae_of_all _ (subcriticalRadialCutoff_nonneg hξ_nn k 1)) (s := Metric.ball (0 : E) 1)
  have hball : ∫ x in Metric.ball (0 : E) 1, subcriticalRadialCutoff ξ k 1 x =
      (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    rw [setIntegral_congr_fun measurableSet_ball fun x hx ↦
      subcriticalRadialCutoff_eq_one_of_norm_le hξ_one k one_pos (mem_ball_zero_iff.mp hx).le]
    simp
  linarith

/-- Upper bound $K_0(\theta_R) \le 2^{N / 2} \omega_N R^N$ for `subcriticalRadialCutoff`. -/
theorem spaceProfileCapK0_subcriticalRadialCutoff_le {ξ : ℝ → ℝ}
    (hξ_cont : Continuous ξ) (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_le : ∀ s, ξ s ≤ 1)
    (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    spaceProfileCapK0 (subcriticalRadialCutoff (E := E) ξ k R) ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (volume : Measure E).real (Metric.ball (0 : E) 1) * R ^ Module.finrank ℝ E := by
  rw [spaceProfileCapK0_subcriticalRadialCutoff ξ k hR]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR.le _)
  rw [spaceProfileCapK0_def]
  have hzero : ∀ x ∉ Metric.ball (0 : E) (Real.sqrt 2),
      subcriticalRadialCutoff ξ k 1 x = 0 := fun x hx ↦
    subcriticalRadialCutoff_eq_zero_of_le_norm hξ_zero hk one_pos
      (by simpa [mem_ball_zero_iff] using hx)
  have hint_b : IntegrableOn (subcriticalRadialCutoff (E := E) ξ k 1)
      (Metric.ball (0 : E) (Real.sqrt 2)) :=
    ((hξ_cont.comp ((continuous_norm.pow 2).div_const _)).pow k).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hle_b : ∫ x in Metric.ball (0 : E) (Real.sqrt 2), subcriticalRadialCutoff ξ k 1 x ≤
      (volume : Measure E).real (Metric.ball (0 : E) (Real.sqrt 2)) :=
    (setIntegral_mono_on hint_b (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
      fun x _ ↦ subcriticalRadialCutoff_le_one hξ_nn hξ_le k 1 x).trans_eq (by simp)
  have hvol : (volume : Measure E).real (Metric.ball (0 : E) (Real.sqrt 2)) =
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, measureReal_def,
      Measure.addHaar_ball_of_pos volume (0 : E) (Real.sqrt_pos.mpr zero_lt_two),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg 2) _),
      ← Real.rpow_natCast (Real.sqrt 2), Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
    ring_nf
  exact hle_b.trans_eq hvol

/-- Scaling identity $K_2(\theta_R) = K_2(\theta_1) R^{N - 2p'}$ for `subcriticalRadialCutoff`. -/
theorem spaceProfileCapK2_subcriticalRadialCutoff {p : ℝ} (hp : 1 < p) (ξ : ℝ → ℝ)
    (k : ℕ) {R : ℝ} (hR : 0 < R) :
    spaceProfileCapK2 p (subcriticalRadialCutoff (E := E) ξ k R) =
      spaceProfileCapK2 p (subcriticalRadialCutoff (E := E) ξ k 1) *
        ENNReal.ofReal (R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p)) := by
  have hq0 : 0 ≤ Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.nonneg
  have hfun : subcriticalRadialCutoff (E := E) ξ k R =
      fun x ↦ subcriticalRadialCutoff (E := E) ξ k 1 (R⁻¹ • x) :=
    funext (subcriticalRadialCutoff_eq_comp_inv_smul ξ k R)
  have hlap : ∀ x : E, Δ (subcriticalRadialCutoff (E := E) ξ k R) x =
      (R⁻¹) ^ 2 * Δ (subcriticalRadialCutoff (E := E) ξ k 1) (R⁻¹ • x) := fun x ↦ by
    have hcomp := congrFun
      (laplacian_comp_smul_right R⁻¹ (subcriticalRadialCutoff (E := E) ξ k 1)) x
    rw [← hfun] at hcomp
    simpa [smul_eq_mul] using hcomp
  have hpt : ∀ x : E,
      capDensity p (Δ (subcriticalRadialCutoff (E := E) ξ k R) x)
        (subcriticalRadialCutoff (E := E) ξ k R x) =
      ENNReal.ofReal (R ^ (-2 * Real.conjExponent p)) *
        capDensity p (Δ (subcriticalRadialCutoff (E := E) ξ k 1) (R⁻¹ • x))
          (subcriticalRadialCutoff (E := E) ξ k 1 (R⁻¹ • x)) := fun x ↦ by
    rw [capDensity_def, capDensity_def, hlap x, hfun]
    dsimp only
    have habs : |(R⁻¹) ^ 2 * Δ (subcriticalRadialCutoff (E := E) ξ k 1) (R⁻¹ • x)| =
        R ^ (-2 : ℝ) * |Δ (subcriticalRadialCutoff (E := E) ξ k 1) (R⁻¹ • x)| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, ← Real.rpow_natCast R 2,
        ← Real.rpow_neg hR.le, Nat.cast_ofNat]
    rw [habs, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ENNReal.mul_rpow_of_nonneg _ _ hq0,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le, mul_assoc]
  rw [spaceProfileCapK2_def, spaceProfileCapK2_def]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul volume
      (fun y : E ↦ capDensity p (Δ (subcriticalRadialCutoff (E := E) ξ k 1) y)
        (subcriticalRadialCutoff (E := E) ξ k 1 y)) hR.ne',
    abs_of_nonneg (pow_nonneg hR.le _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    ← Real.rpow_natCast R (Module.finrank ℝ E), ← Real.rpow_add hR,
    neg_mul, neg_add_eq_sub, mul_comm (ENNReal.ofReal _)]

/-- Finiteness of $K_2(\theta_R)$ for `subcriticalRadialCutoff` when `ξ` is `C^2` and
`2 * p' < k`. -/
theorem spaceProfileCapK2_subcriticalRadialCutoff_lt_top {p : ℝ} (hp : 1 < p) {ξ : ℝ → ℝ}
    (hξ_cd : ContDiff ℝ 2 ξ) (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_zero : ∀ s, 2 ≤ s → ξ s = 0)
    {k : ℕ} (hkp : 2 * Real.conjExponent p < k) {R : ℝ} (hR : 0 < R) :
    spaceProfileCapK2 p (subcriticalRadialCutoff (E := E) ξ k R) < ⊤ := by
  rw [spaceProfileCapK2_subcriticalRadialCutoff hp ξ k hR]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [spaceProfileCapK2_def,
    show subcriticalRadialCutoff (E := E) ξ k 1 = radialPowerProfile (E := E) ξ k from by
      ext x; simp [div_one]]
  have hq0 : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hkq_pos : 0 < (k : ℝ) - 2 * Real.conjExponent p := sub_pos.mpr hkp
  simp_rw [fun x ↦ capDensity_radialPowerProfile (E := E) hp hξ_cd (fun s _ ↦ hξ_nn s) hkp x]
  let f : E → ℝ := fun x ↦
    ξ (‖x‖ ^ 2) ^ ((k : ℝ) - 2 * Real.conjExponent p) *
      |radialPowerQuadFactor (E := E) (Module.finrank ℝ E) k ξ x| ^ Real.conjExponent p
  have hf_cont : Continuous f := by
    have hξ1 : ContDiff ℝ 1 (deriv ξ) := hξ_cd.deriv'
    have hQ : Continuous (fun x : E ↦
        radialPowerQuadFactor (E := E) (Module.finrank ℝ E) k ξ x) := by
      simp_rw [radialPowerQuadFactor_def]
      exact (((((continuous_const.mul (hξ_cd.continuous.comp (continuous_norm.pow 2))).mul
        (hξ1.continuous.comp (continuous_norm.pow 2))).add
        ((continuous_const.mul (continuous_norm.pow 2)).mul
          ((hξ1.continuous.comp (continuous_norm.pow 2)).pow 2)))).add
        (((continuous_const.mul (continuous_norm.pow 2)).mul
          (hξ_cd.continuous.comp (continuous_norm.pow 2))).mul
          ((hξ1.continuous_deriv le_rfl).comp (continuous_norm.pow 2))))
    exact ((hξ_cd.continuous.comp (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr hkq_pos.le).mul
      (hQ.abs.rpow_const fun _ ↦ Or.inr hq0.le)
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (Real.sqrt 2)) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    have h2 : 2 ≤ ‖x‖ ^ 2 := (Real.sq_sqrt zero_le_two).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hx.le)
    simp [f, hξ_zero _ h2, Real.zero_rpow hkq_pos.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_cont.integrable_of_hasCompactSupport hf_cs)
    (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hξ_nn _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))]
  exact ENNReal.ofReal_lt_top

end SubcriticalCutoffInner

end TauCeti.PDE
