module

public import PaperLib.Probability.Diffusion.TwoBarrierSDE
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Topology.ConstrainedRoughPaths.TwoBarrierSkorokhod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.UniformLimit

/-!
# Two-Barrier Reflected Brownian SDEs: Existence and Pathwise Uniqueness

`L²` Grönwall pathwise uniqueness criterion (`indist_zero_of_ito_diff_sSup`), Picard strong
existence and uniqueness for Lipschitz and `C¹` coefficients on a nondegenerate compact interval
$[\alpha, \beta]$ ($\alpha < \beta$), and Wiener-space non-vacuity and barrier-sharpness witnesses,
proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.indist_zero_of_ito_diff_sSup`: `L²` Grönwall pathwise uniqueness criterion
  for continuous Itô difference processes controlled by the running supremum.
* `ProbabilityTheory.indist_of_isTwoBarrierReflectedSDESolution`,
  `ProbabilityTheory.exists_isTwoBarrierReflectedSDESolution`,
  `ProbabilityTheory.existsUnique_twoBarrierReflectedSDESolution`,
  `ProbabilityTheory.existsUnique_twoBarrierReflectedSDESolution_of_contDiffOn`,
  `ProbabilityTheory.existsUnique_twoBarrierReflectedSDESolution_of_contDiff`: `L²` pathwise
  uniqueness and Picard existence for Lipschitz and `C¹` coefficients on $[\alpha, \beta]$.
* `ProbabilityTheory.exists_isTwoBarrierReflectedSDESolution_brownian`,
  `ProbabilityTheory.exists_isTwoBarrierReflectedSDESolution_initialJump`,
  `ProbabilityTheory.not_isTwoBarrierReflectedSDESolution_of_le`: non-vacuity and sharpness
  witnesses.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real RoughPath TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section L2Infrastructure

private lemma nnvolume_real_Ioc (t : ℝ≥0) : nnvolume.real (Ioc 0 t) = (t : ℝ) := by
  simp [Measure.real, nnvolume_Ioc]

private lemma pwLinear_continuousOn (a : ℕ → ℝ) :
    ContinuousOn (fun x : ℝ ↦ (1 - (x - (⌊x⌋₊ : ℝ))) * a ⌊x⌋₊ +
      (x - (⌊x⌋₊ : ℝ)) * a (⌊x⌋₊ + 1)) (Ici 0) := by
  let seg (k : ℕ) (y : ℝ) : ℝ := (1 - (y - k)) * a k + (y - k) * a (k + 1)
  have hseg (k : ℕ) : Continuous (seg k) := by fun_prop
  intro x (hx : 0 ≤ x)
  rcases (Nat.floor_le hx).eq_or_lt with hEq | hlt
  · rcases eq_or_ne ⌊x⌋₊ 0 with hk0 | hk0
    · obtain rfl : x = 0 := by rw [← hEq, hk0, Nat.cast_zero]
      refine (hseg 0).continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [seg])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with y hy
      simp [seg, Nat.floor_eq_zero.mpr hy]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      obtain rfl : x = (j : ℝ) + 1 := by rw [← hEq, hj]; push_cast; rfl
      have hj1 : ⌊(j : ℝ) + 1⌋₊ = j + 1 := by exact_mod_cast Nat.floor_natCast (j + 1)
      refine (continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩).continuousWithinAt
      · refine (hseg j).continuousWithinAt.congr_of_eventuallyEq ?_
          (by simp only [seg, hj1]; push_cast; ring)
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (j : ℝ) < j + 1)] with y hy
        simp [seg, (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hy.1.le)).mpr
          ⟨hy.1.le, by linarith [hy.2]⟩]
      · refine (hseg (j + 1)).continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [seg, hj1])
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (j : ℝ) + 1 < j + 2)] with y hy
        have hf : ⌊y⌋₊ = j + 1 := (Nat.floor_eq_iff ((Nat.cast_nonneg (α := ℝ) j).trans
          (by linarith [hy.1]))).mpr ⟨by push_cast; exact hy.1.le, by push_cast; linarith [hy.2]⟩
        simp only [seg, hf]
  · refine ((hseg ⌊x⌋₊).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds hlt (Nat.lt_floor_add_one x)] with y hy
    simp [seg, (Nat.floor_eq_iff (by linarith [hy.1])).mpr ⟨hy.1.le, hy.2⟩]

private def leftInterpNode {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (m k : ℕ) (ω : Ω) : ℝ :=
  if k = 0 then Y 0 ω else Y (((k - 1 : ℕ) : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) ω

private def leftInterp {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let x := (t : ℝ) * ((m : ℝ) + 1)
  (1 - (x - (⌊x⌋₊ : ℝ))) * leftInterpNode Y m ⌊x⌋₊ ω +
    (x - (⌊x⌋₊ : ℝ)) * leftInterpNode Y m (⌊x⌋₊ + 1) ω

private lemma stronglyAdapted_leftInterp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (m : ℕ) :
    StronglyAdapted ℱ (leftInterp Y m) := fun t ↦ by
  let k : ℕ := ⌊(t : ℝ) * ((m : ℝ) + 1)⌋₊; let θ : ℝ := (t : ℝ) * ((m : ℝ) + 1) - (k : ℝ)
  have hle_k : ((k : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) ≤ t := by
    rw [div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
    push_cast; exact Nat.floor_le (mul_nonneg t.coe_nonneg (by positivity))
  have hnode (j : ℕ) (hj : j ≤ k + 1) : StronglyMeasurable[ℱ t] (leftInterpNode Y m j) := by
    change StronglyMeasurable[ℱ t] (fun ω ↦ if j = 0 then Y 0 ω
      else Y (((j - 1 : ℕ) : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) ω)
    split_ifs
    · exact (hY 0).mono (ℱ.mono zero_le)
    · exact (hY _).mono (ℱ.mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.sub_le_of_le_add hj) zero_le).trans hle_k))
  exact ((hnode k (Nat.le_succ k)).const_mul (1 - θ)).add ((hnode (k + 1) le_rfl).const_mul θ)

private lemma continuous_leftInterp {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    Continuous (fun t ↦ leftInterp Y m t ω) :=
  (pwLinear_continuousOn (fun k ↦ leftInterpNode Y m k ω)).comp_continuous
    (NNReal.continuous_coe.mul continuous_const) fun t ↦ mul_nonneg t.coe_nonneg (by positivity)

private lemma tendstoUniformlyOn_leftInterp {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY : Continuous (fun t ↦ Y t ω)) (T : ℝ≥0) :
    TendstoUniformlyOn (fun m t ↦ leftInterp Y m t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 (T + 1)) hY.continuousOn) ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
  filter_upwards [eventually_ge_atTop M] with m hm t (ht : t ≤ T)
  have hm_lt : 2 / ((m : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity)).mpr <| by
    have hM' : 2 / δ < (m : ℝ) + 1 := hM.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
    linarith [(div_mul_cancel₀ 2 hδ.ne').symm, mul_lt_mul_of_pos_right hM' hδ]
  let k : ℕ := ⌊(t : ℝ) * ((m : ℝ) + 1)⌋₊; let θ : ℝ := (t : ℝ) * ((m : ℝ) + 1) - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg t.coe_nonneg (by positivity)))
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one ((t : ℝ) * ((m : ℝ) + 1))]
  let s₀ : ℝ≥0 := if k = 0 then 0 else ((k - 1 : ℕ) : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
  let s₁ : ℝ≥0 := (k : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
  have hs1_le : s₁ ≤ t := by
    rw [div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]; push_cast
    exact Nat.floor_le (mul_nonneg t.coe_nonneg (by positivity))
  have hs0_le : s₀ ≤ s₁ := by
    dsimp only [s₀, s₁]; split_ifs
    exacts [zero_le, div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) zero_le]
  have hlt1 : (t : ℝ) - (s₁ : ℝ) < 1 / ((m : ℝ) + 1) := by
    dsimp only [s₁]; push_cast; rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]
    linarith [Nat.lt_floor_add_one ((t : ℝ) * ((m : ℝ) + 1))]
  have hle01 : (s₁ : ℝ) - (s₀ : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    dsimp only [s₀, s₁]; split_ifs with hk0
    · simp only [hk0, Nat.cast_zero, zero_div, NNReal.coe_zero, sub_zero]; positivity
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
        NNReal.coe_natCast, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_add, Nat.cast_one,
        ← sub_div, sub_sub_cancel]
  have h2m : (1 : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
  have hd (s : ℝ≥0) (hst : s ≤ t) (hlt : (t : ℝ) - (s : ℝ) < 2 / ((m : ℝ) + 1)) :
      |Y s ω - Y t ω| < ε := Real.dist_eq _ _ ▸ huc s ⟨zero_le, hst.trans (ht.trans le_self_add)⟩
    t ⟨zero_le, ht.trans le_self_add⟩ (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
      exact hlt.trans hm_lt)
  have he0 := hd s₀ (hs0_le.trans hs1_le) (by linarith [hlt1, hle01, h2m])
  have he1 := hd s₁ hs1_le (by linarith [hlt1, h2m, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  rw [Real.dist_eq, abs_sub_comm]
  change |(1 - θ) * leftInterpNode Y m k ω + θ * leftInterpNode Y m (k + 1) ω - Y t ω| < ε
  rw [show leftInterpNode Y m k ω = Y s₀ ω by dsimp [leftInterpNode, s₀]; split_ifs <;> rfl,
    show leftInterpNode Y m (k + 1) ω = Y s₁ ω by simp [leftInterpNode, s₁],
    show (1 - θ) * Y s₀ ω + θ * Y s₁ ω - Y t ω =
      (1 - θ) * (Y s₀ ω - Y t ω) + θ * (Y s₁ ω - Y t ω) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  nlinarith [max_lt he0 he1, le_max_left |Y s₀ ω - Y t ω| |Y s₁ ω - Y t ω|,
    le_max_right |Y s₀ ω - Y t ω| |Y s₁ ω - Y t ω|]

private def adaptedReflect {Ω : Type*} (α β : ℝ) (hαβ : α < β)
    (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Set.projIcc α β hαβ.le
    (limUnder atTop (fun m : ℕ ↦ RoughPath.twoBarrierReflect α β (fun s ↦ leftInterp Y m s ω) t))

private def adaptedRegPos {Ω : Type*} (α β : ℝ) (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun m : ℕ ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ leftInterp Y m s ω) t)

private def adaptedRegNeg {Ω : Type*} (α β : ℝ) (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun m : ℕ ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ leftInterp Y m s ω) t)

private lemma stronglyAdapted_adaptedReflect {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β : ℝ} (hαβ : α < β) {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) : StronglyAdapted ℱ (adaptedReflect α β hαβ Y) := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t
  exact (continuous_subtypeVal.comp continuous_projIcc).comp_stronglyMeasurable
    (StronglyMeasurable.limUnder fun m ↦ RoughPath.StronglyAdapted.twoBarrierReflect hαβ
      (stronglyAdapted_leftInterp hY m) (continuous_leftInterp Y m) t)

private lemma stronglyAdapted_adaptedRegPos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β : ℝ} (hαβ : α < β) {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) : StronglyAdapted ℱ (adaptedRegPos α β Y) := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder fun m ↦ RoughPath.StronglyAdapted.twoBarrierRegPos hαβ
    (stronglyAdapted_leftInterp hY m) (continuous_leftInterp Y m) t

private lemma stronglyAdapted_adaptedRegNeg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β : ℝ} (hαβ : α < β) {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) : StronglyAdapted ℱ (adaptedRegNeg α β Y) := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder fun m ↦ RoughPath.StronglyAdapted.twoBarrierRegNeg hαβ
    (stronglyAdapted_leftInterp hY m) (continuous_leftInterp Y m) t

private lemma twoBarrierOp_limUnder_eq {Ω : Type*} {F : (ℝ → ℝ) → ℝ → ℝ}
    {G : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY : Continuous fun t ↦ Y t ω) (t : ℝ≥0)
    (hFG : ∀ {f : ℝ≥0 → ℝ}, Continuous f → G f t = F (fun s : ℝ ↦ f s.toNNReal) t)
    (htend : ∀ {f : ℝ → ℝ} {fn : ℕ → ℝ → ℝ}, ContinuousOn f (Icc 0 (t : ℝ)) →
      (∀ᶠ m in atTop, ContinuousOn (fn m) (Icc 0 (t : ℝ))) →
      TendstoUniformlyOn fn f atTop (Icc 0 (t : ℝ)) →
      TendstoUniformlyOn (fun m s ↦ F (fn m) s) (F f) atTop (Icc 0 (t : ℝ))) :
    limUnder atTop (fun m : ℕ ↦ G (fun s ↦ leftInterp Y m s ω) t) = G (fun s ↦ Y s ω) t := by
  have hunif : TendstoUniformlyOn (fun m (s : ℝ) ↦ leftInterp Y m s.toNNReal ω)
      (fun s : ℝ ↦ Y s.toNNReal ω) atTop (Icc 0 (t : ℝ)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_leftInterp hY t) ε hε]
      with m hm s hs using hm s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  refine Tendsto.limUnder_eq ?_; rw [hFG hY]
  exact ((htend (hY.comp continuous_real_toNNReal).continuousOn (Eventually.of_forall fun m ↦
    ((continuous_leftInterp Y m ω).comp continuous_real_toNNReal).continuousOn) hunif).tendsto_at
      ⟨t.coe_nonneg, le_rfl⟩).congr fun m ↦ (hFG (continuous_leftInterp Y m ω)).symm

private lemma adaptedReflect_eq_of_continuous {Ω : Type*} {α β : ℝ} (hαβ : α < β)
    {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hY : Continuous fun t ↦ Y t ω) (t : ℝ≥0) :
    adaptedReflect α β hαβ Y t ω = RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) t := by
  dsimp only [adaptedReflect]
  rw [twoBarrierOp_limUnder_eq hY t
      (fun hc ↦ twoBarrierReflect_eq_twoBarrierReflectOn hαβ hc (le_rfl : t ≤ t))
      fun hf hfn hu ↦ RoughPath.tendstoUniformlyOn_twoBarrierReflectOn hαβ hf hfn hu,
    Set.projIcc_of_mem hαβ.le (RoughPath.twoBarrierReflect_mem_Icc hαβ hY t)]

private lemma adaptedRegPos_eq_of_continuous {Ω : Type*} {α β : ℝ} (hαβ : α < β)
    {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hY : Continuous fun t ↦ Y t ω) (t : ℝ≥0) :
    adaptedRegPos α β Y t ω = RoughPath.twoBarrierRegPos α β (fun s ↦ Y s ω) t :=
  twoBarrierOp_limUnder_eq hY t
    (fun hc ↦ twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hc (le_rfl : t ≤ t))
    fun hf hfn hu ↦ RoughPath.tendstoUniformlyOn_twoBarrierRegPosOn hαβ hf hfn hu

private lemma adaptedRegNeg_eq_of_continuous {Ω : Type*} {α β : ℝ} (hαβ : α < β)
    {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hY : Continuous fun t ↦ Y t ω) (t : ℝ≥0) :
    adaptedRegNeg α β Y t ω = RoughPath.twoBarrierRegNeg α β (fun s ↦ Y s ω) t :=
  twoBarrierOp_limUnder_eq hY t
    (fun hc ↦ twoBarrierRegNeg_eq_twoBarrierRegNegOn hαβ hc (le_rfl : t ≤ t))
    fun hf hfn hu ↦ RoughPath.tendstoUniformlyOn_twoBarrierRegNegOn hαβ hf hfn hu

private def ratSup {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ t}, |f ⟨(q.val : ℝ), Rat.cast_nonneg.mpr q.property.1⟩ ω|

private lemma ratSup_nonneg {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ ratSup f t ω := Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma stronglyMeasurable_ratSup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : StronglyAdapted ℱ f) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (ratSup f t) := by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.iSup fun q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ t} ↦
    ((hf _).mono (ℱ.mono (q.property.2 : (⟨(q.val : ℝ), _⟩ : ℝ≥0) ≤
        t))).norm.measurable).stronglyMeasurable

private lemma ratSup_eq_sSup {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous fun s ↦ f s ω) (t : ℝ≥0) :
    ratSup f t ω = sSup ((fun s ↦ |f s ω|) '' Icc 0 t) := by
  have : Nonempty {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ t} := ⟨⟨0, le_rfl, by simp⟩⟩
  have hbdd : BddAbove ((fun s ↦ |f s ω|) '' Icc 0 t) := (isCompact_Icc.image hf.abs).bddAbove
  have hbdd_q : BddAbove (range fun q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ t} ↦
      |f ⟨(q.val : ℝ), Rat.cast_nonneg.mpr q.property.1⟩ ω|) :=
    ⟨sSup _, by rintro _ ⟨q, rfl⟩; exact le_csSup hbdd ⟨_, ⟨zero_le, q.property.2⟩, rfl⟩⟩
  refine le_antisymm (ciSup_le fun q ↦ le_csSup hbdd ⟨_, ⟨zero_le, q.property.2⟩, rfl⟩)
    (csSup_le ⟨|f 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
  · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have h0 := le_ciSup hbdd_q ⟨0, le_rfl, by simp⟩
    rwa [show (⟨((0 : ℚ) : ℝ), Rat.cast_nonneg.mpr le_rfl⟩ : ℝ≥0) = 0 by ext; simp] at h0
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, _, hclose⟩ := Metric.continuousAt_iff.mp (hf.abs.continuousAt (x := s)) ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (0 : ℝ) ((s : ℝ) - δ) < min (t : ℝ) (s + δ)
      from lt_min (max_lt (NNReal.coe_pos.mpr ht0) (by linarith [NNReal.coe_le_coe.mpr hs.2]))
        (max_lt (by positivity) (by linarith)))
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left (0 : ℝ) _).trans hq1.le)
    let qnn : ℝ≥0 := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq0⟩
    have hlt : abs (|f qnn ω| - |f s ω|) < ε := Real.dist_eq _ _ ▸ hclose (by
      rw [NNReal.dist_eq, abs_lt]; change -δ < (q : ℝ) - s ∧ (q : ℝ) - s < δ
      exact ⟨by linarith [(le_max_right (0 : ℝ) _).trans_lt hq1],
        by linarith [hq2.trans_le (min_le_right (t : ℝ) _)]⟩)
    have hq_le : |f qnn ω| ≤ ratSup f t ω :=
      le_ciSup hbdd_q ⟨q, hq0, hq2.le.trans (min_le_left _ _)⟩
    change |f s ω| < ratSup f t ω + ε; linarith [(abs_lt.mp hlt).1]

private lemma abs_le_ratSup_of_continuous {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous fun s ↦ f s ω) {s t : ℝ≥0} (hst : s ≤ t) : |f s ω| ≤ ratSup f t ω :=
  ratSup_eq_sSup hf t ▸ le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨s, ⟨zero_le, hst⟩, rfl⟩

private lemma ratSup_le_of_continuous {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous fun s ↦ f s ω) {t : ℝ≥0} {C : ℝ} (hC : ∀ s ≤ t, |f s ω| ≤ C) :
    ratSup f t ω ≤ C :=
  ratSup_eq_sSup hf t ▸ csSup_le ⟨|f 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    (by rintro _ ⟨s, hs, rfl⟩; exact hC s hs.2)

private lemma ratSup_mono_of_continuous {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous fun s ↦ f s ω) {s t : ℝ≥0} (hst : s ≤ t) : ratSup f s ω ≤ ratSup f t ω :=
  ratSup_le_of_continuous hf fun _ hu ↦ abs_le_ratSup_of_continuous hf (hu.trans hst)

private lemma continuous_ratSup_of_continuous {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous fun s ↦ f s ω) : Continuous (fun t : ℝ ↦ ratSup f t.toNNReal ω) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  let T : ℝ≥0 := t₀.toNNReal + 1
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.abs.continuousOn)
    (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun {t} ht ↦ ?_⟩; rw [Real.dist_eq] at ht ⊢
  have ht_le : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr <| by
    linarith [(abs_lt.mp ht).2, min_le_right δ 1, Real.le_coe_toNNReal t₀,
      show (t₀.toNNReal : ℝ) + 1 = (T : ℝ) by simp [T]]
  have hδ' : |(t.toNNReal : ℝ) - t₀.toNNReal| < δ :=
    (by simpa [Real.dist_eq, NNReal.dist_eq] using Real.lipschitzWith_toNNReal.dist_le_mul t t₀
      : |(t.toNNReal : ℝ) - t₀.toNNReal| ≤ |t - t₀|).trans_lt (ht.trans_le (min_le_left _ _))
  have hstep (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (hba : (b : ℝ) - a < δ) :
      |ratSup f b ω - ratSup f a ω| < ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr (ratSup_mono_of_continuous hf hab))]
    have hsub : ratSup f b ω - ratSup f a ω ≤ ε / 2 := sub_le_iff_le_add'.mpr <|
      ratSup_le_of_continuous hf fun s hs ↦ by
        rcases le_or_gt s a with hsa | has
        · exact (abs_le_ratSup_of_continuous hf hsa).trans (by linarith)
        · have hc := huc s ⟨zero_le, hs.trans hb⟩ a ⟨zero_le, hab.trans hb⟩ (by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr has.le))]
            exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hs) _).trans_lt hba)
          rw [Real.dist_eq, abs_lt] at hc
          linarith [abs_le_ratSup_of_continuous hf (le_rfl : a ≤ a)]
    linarith
  rcases le_total t.toNNReal t₀.toNNReal with hle | hle
  · rw [abs_sub_comm]; exact hstep _ _ hle le_self_add (by
      rwa [← abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)), abs_sub_comm])
  · exact hstep _ _ hle ht_le (by
      rwa [← abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))])

private lemma continuous_ratSup_nnreal_of_continuous {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous fun s ↦ f s ω) : Continuous (fun s : ℝ≥0 ↦ ratSup f s ω) := by
  simpa only [Function.comp_def, Real.toNNReal_coe] using
    (continuous_ratSup_of_continuous hf).comp NNReal.continuous_coe

private lemma integral_timeMeasure_eq {f : ℝ≥0 → ℝ} (hf : StronglyMeasurable f) (t : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure t) = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  have hmap := integral_map (μ := timeMeasure t) (φ := ((↑) : ℝ≥0 → ℝ))
    NNReal.continuous_coe.aemeasurable
    (hf.comp_measurable continuous_real_toNNReal.measurable).aestronglyMeasurable
  rw [TauCeti.Probability.map_coe_timeMeasure, ← intervalIntegral.integral_of_le t.coe_nonneg]
    at hmap
  simpa only [Function.comp_apply, Real.toNNReal_coe] using hmap.symm

private lemma memLp_ratSup_of_ito_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {D H : ℝ≥0 → Ω → ℝ} (hD_sa : StronglyAdapted ℱ D)
    (hD_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω) (hH : BrownianIntegrable ℱ P H)
    {M : ℝ} (hM : 0 ≤ M)
    (hD_bdd : ∀ᵐ ω ∂P, ∀ t, |D t ω| ≤ M * (t : ℝ) + |hW.itoIntegral H t ω|) (T : ℝ≥0) :
    MemLp (ratSup D T) 2 P ∧
      ContinuousOn (fun t : ℝ ↦ ∫ ω, (ratSup D t.toNNReal ω) ^ 2 ∂P) (Icc 0 (T : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let B : Ω → ℝ := fun ω ↦ M * (T : ℝ) + sSup ((fun r ↦ |hW.itoIntegral H r ω|) '' Icc 0 T)
  have hB : MemLp B 2 P := (memLp_const _).add (hW.memLp_sSup_abs_itoIntegral hcW hH T)
  have hbound : ∀ᵐ ω ∂P, ∀ t ≤ T, ratSup D t ω ≤ B ω := by
    filter_upwards [hD_cont, hW.ae_continuous_itoIntegral hcW hH, hD_bdd] with ω hcD hcI hbdd t ht
    exact ratSup_le_of_continuous hcD fun s hs ↦ (hbdd s).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hs.trans ht) hM)
      (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨s, ⟨zero_le, hs.trans ht⟩, rfl⟩))
  refine ⟨hB.mono (((stronglyMeasurable_ratSup hD_sa T).mono (ℱ.le T)).aestronglyMeasurable)
    (hbound.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (ratSup_nonneg _ _ _),
      Real.norm_of_nonneg ((ratSup_nonneg _ _ _).trans (hω T le_rfl))]; exact hω T le_rfl),
    continuousOn_of_dominated (bound := fun ω ↦ (B ω) ^ 2)
      (fun t _ ↦ (((stronglyMeasurable_ratSup hD_sa t.toNNReal).mono (ℱ.le _)).pow 2
        ).aestronglyMeasurable) (fun t ht ↦ hbound.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (ratSup_nonneg _ _ _)
          (hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)) 2)
      hB.integrable_sq (hD_cont.mono fun ω hω ↦
        ((continuous_ratSup_of_continuous hω).pow 2).continuousOn)⟩

private lemma integral_sq_ratSup_step_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {D₁ D₀ H H₀ : ℝ≥0 → Ω → ℝ} (hD₁_sa : StronglyAdapted ℱ D₁) (hD₀_sa : StronglyAdapted ℱ D₀)
    (hD₁_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D₁ t ω)
    (hD₀_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D₀ t ω)
    (hH : BrownianIntegrable ℱ P H) (hH₀ : BrownianIntegrable ℱ P H₀)
    {C_d C_σ M₀ : ℝ} (hCd : 0 ≤ C_d) (hM₀ : 0 ≤ M₀)
    (hD₀_bdd : ∀ᵐ ω ∂P, ∀ t, |D₀ t ω| ≤ M₀ * (t : ℝ) + |hW.itoIntegral H₀ t ω|)
    (hD₁_bound : ∀ᵐ ω ∂P, ∀ t,
      |D₁ t ω| ≤ (∫ s in Ioc 0 t, C_d * ratSup D₀ s ω ∂nnvolume) + |hW.itoIntegral H t ω|)
    (hH_bound : ∀ᵐ ω ∂P, ∀ t, |H t ω| ≤ C_σ * ratSup D₀ t ω) {T t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (ratSup D₁ t ω) ^ 2 ∂P ≤ (2 * C_d ^ 2 * (T : ℝ) + 8 * C_σ ^ 2) *
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ ω, (ratSup D₀ r.toNNReal ω) ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Rpred := predictableLeftSample (ratSup D₀)
  have hRpred_sp := isStronglyPredictable_predictableLeftSample (stronglyMeasurable_ratSup hD₀_sa)
  have hRpred_eq : ∀ᵐ ω ∂P, ∀ s, Rpred s ω = ratSup D₀ s ω := hD₀_cont.mono fun ω hω s ↦
    predictableLeftSample_eq_of_continuous (continuous_ratSup_nnreal_of_continuous hω) s
  have hRprod_sm : StronglyMeasurable (Function.uncurry Rpred) :=
    hRpred_sp.mono ℱ.predictable_le_prod
  have hRpred_int :
      Integrable (fun p : ℝ≥0 × Ω ↦ (Rpred p.1 p.2) ^ 2) ((timeMeasure t).prod P) := by
    refine ((memLp_ratSup_of_ito_bound hW hcW hD₀_sa hD₀_cont hH₀ hM₀ hD₀_bdd t).1.integrable_sq
      |>.comp_snd (timeMeasure t)).mono' (hRprod_sm.measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s ∂timeMeasure t, s ≤ t by
        rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2),
      Measure.quasiMeasurePreserving_snd.ae hD₀_cont,
      Measure.quasiMeasurePreserving_snd.ae hRpred_eq] with ⟨s, ω⟩ hst hcω heq
    rw [Real.norm_of_nonneg (sq_nonneg _), heq s]
    exact pow_le_pow_left₀ (ratSup_nonneg _ _ _) (ratSup_mono_of_continuous hcω hst) 2
  have hrat_eq : (fun p : ℝ≥0 × Ω ↦ (ratSup D₀ p.1 p.2) ^ 2) =ᵐ[(timeMeasure t).prod P]
      fun p ↦ (Rpred p.1 p.2) ^ 2 :=
    (Measure.quasiMeasurePreserving_snd.ae hRpred_eq).mono fun ⟨s, ω⟩ h ↦ by simp [h s]
  have hFubini : ∫ p, (ratSup D₀ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ ω, (ratSup D₀ r.toNNReal ω) ^ 2 ∂P := by
    rw [integral_congr_ae hrat_eq, integral_prod _ hRpred_int]
    have htm : (fun s ↦ ∫ ω, (Rpred s ω) ^ 2 ∂P) = fun s ↦ ∫ ω, (ratSup D₀ s ω) ^ 2 ∂P :=
      funext fun s ↦ integral_congr_ae (hRpred_eq.mono fun ω h ↦ by simp [h s])
    rw [htm, integral_timeMeasure_eq (htm ▸ (hRprod_sm.pow 2).integral_prod_right) t]
  let A_sq : Ω → ℝ :=
    fun ω ↦ 2 * C_d ^ 2 * (T : ℝ) * ∫ s in Ioc 0 t, (ratSup D₀ s ω) ^ 2 ∂nnvolume
  let B : Ω → ℝ := fun ω ↦ sSup ((fun q ↦ |hW.itoIntegral H q ω|) '' Icc 0 t)
  have hpoint : ∀ᵐ ω ∂P, (ratSup D₁ t ω) ^ 2 ≤ A_sq ω + 2 * B ω ^ 2 := by
    filter_upwards [hD₁_cont, hD₀_cont, hW.ae_continuous_itoIntegral hcW hH, hD₁_bound]
      with ω hc₁ hc₀ hcI hbdd
    let aω : ℝ := C_d * ∫ s in Ioc 0 t, ratSup D₀ s ω ∂nnvolume
    have hrat_le : ratSup D₁ t ω ≤ aω + B ω := ratSup_le_of_continuous hc₁ fun q hq ↦
      (hbdd q).trans (add_le_add (by
        dsimp only [aω]; rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
          ((continuous_ratSup_nnreal_of_continuous hc₀).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self) (.of_forall fun _ ↦ ratSup_nonneg _ _ _)
          (.of_forall fun _ hs ↦ Ioc_subset_Ioc_right hq hs)) hCd)
        (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨q, ⟨zero_le, hq⟩, rfl⟩))
    have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (fun s ↦ ratSup D₀ s ω) (Ioc 0 t) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      (((continuous_ratSup_nnreal_of_continuous hc₀).pow 2
        ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [nnvolume_real_Ioc] at hcs
    have ha_le :
        aω ^ 2 ≤ C_d ^ 2 * ((T : ℝ) * ∫ s in Ioc 0 t, (ratSup D₀ s ω) ^ 2 ∂nnvolume) := by
      dsimp only [aω]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hcs.trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _))) (sq_nonneg _)
    nlinarith [pow_le_pow_left₀ (ratSup_nonneg _ _ _) hrat_le 2, sq_nonneg (aω - B ω)]
  have heq_f : (fun ω ↦ ∫ s in Ioc 0 t, (ratSup D₀ s ω) ^ 2 ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∫ s, (Rpred s ω) ^ 2 ∂(timeMeasure t) := hRpred_eq.mono fun ω hω ↦ by
    rw [timeMeasure_def, ← nnvolume_def]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [hω s]
  have hA_int : Integrable A_sq P :=
    (hRpred_int.integral_prod_right.const_mul (2 * C_d ^ 2 * (T : ℝ))).congr
      (heq_f.symm.mono fun ω h ↦ by dsimp only [A_sq]; dsimp only at h; rw [h])
  have hB_int : Integrable (fun ω ↦ 2 * B ω ^ 2) P :=
    (hW.memLp_sSup_abs_itoIntegral hcW hH t).integrable_sq.const_mul 2
  have hA_eq : ∫ ω, A_sq ω ∂P = 2 * C_d ^ 2 * (T : ℝ) *
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ ω, (ratSup D₀ r.toNNReal ω) ^ 2 ∂P := by
    dsimp only [A_sq]; rw [integral_const_mul, ← hFubini, integral_congr_ae hrat_eq,
      integral_prod_symm _ hRpred_int, integral_congr_ae heq_f]
  have hB_bound : ∫ ω, 2 * B ω ^ 2 ∂P ≤
      8 * C_σ ^ 2 * ∫ r in (0 : ℝ)..(t : ℝ), ∫ ω, (ratSup D₀ r.toNNReal ω) ^ 2 ∂P := by
    have hH2 := integral_mono_ae (by
        simpa only [Function.uncurry_def] using (hH.memLp_timeMeasure t).integrable_sq)
      ((hRpred_int.congr hrat_eq.symm).const_mul (C_σ ^ 2))
      ((Measure.quasiMeasurePreserving_snd.ae hH_bound).mono fun p hω ↦ by
        dsimp only; rw [← sq_abs (H p.1 p.2), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω p.1) 2)
    rw [integral_const_mul, hFubini] at hH2
    linarith [hW.integral_sq_sSup_abs_itoIntegral_le hcW hH t,
      integral_const_mul (μ := P) (2 : ℝ) (fun ω ↦ B ω ^ 2)]
  have hmain := integral_mono_ae (Integrable.mono' (hA_int.add hB_int)
    (((stronglyMeasurable_ratSup hD₁_sa t).mono (ℱ.le t)).pow 2).aestronglyMeasurable
    (hpoint.mono fun ω hp ↦ by
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]; exact hp))
    (hA_int.add hB_int) hpoint
  change ∫ ω, (ratSup D₁ t ω) ^ 2 ∂P ≤ ∫ ω, (A_sq ω + 2 * B ω ^ 2) ∂P at hmain
  rw [integral_add hA_int hB_int, hA_eq] at hmain; linarith

private lemma indist_zero_of_ratSup_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {D H : ℝ≥0 → Ω → ℝ} (hD_sa : StronglyAdapted ℱ D)
    (hD_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω) (hH : BrownianIntegrable ℱ P H)
    {C_d C_σ M₀ : ℝ} (hCd : 0 ≤ C_d) (hM₀ : 0 ≤ M₀)
    (hD_bdd : ∀ᵐ ω ∂P, ∀ t, |D t ω| ≤ M₀ * (t : ℝ) + |hW.itoIntegral H t ω|)
    (hD_bound : ∀ᵐ ω ∂P, ∀ t,
      |D t ω| ≤ (∫ s in Ioc 0 t, C_d * ratSup D s ω ∂nnvolume) + |hW.itoIntegral H t ω|)
    (hH_bound : ∀ᵐ ω ∂P, ∀ t, |H t ω| ≤ C_σ * ratSup D t ω) : D ≡ᵐ[P] 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hT_zero : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T, D t ω = 0 := fun T ↦ by
    obtain ⟨hT_lp, hu_cont⟩ := memLp_ratSup_of_ito_bound hW hcW hD_sa hD_cont hH hM₀ hD_bdd T
    let u : ℝ → ℝ := fun t ↦ ∫ ω, (ratSup D t.toNNReal ω) ^ 2 ∂P
    have hu_le : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), u t ≤ 0 + (2 * C_d ^ 2 * (T : ℝ) + 8 * C_σ ^ 2) *
        ∫ r in (0 : ℝ)..t, u r := fun t ht ↦ by
      simpa only [u, Real.coe_toNNReal t ht.1, zero_add] using
        integral_sq_ratSup_step_le hW hcW hD_sa hD_sa hD_cont hD_cont hH hH hCd hM₀ hD_bdd
          hD_bound hH_bound (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral (φ := u) (a := 0) (b := (T : ℝ))
      (c := 0) (K := 2 * C_d ^ 2 * (T : ℝ) + 8 * C_σ ^ 2) hu_cont.integrableOn_Icc (by positivity)
      ((ae_restrict_mem measurableSet_Icc).mono hu_le) ⟨T.coe_nonneg, le_rfl⟩
      (hu_le (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)
    simp only [u, Real.toNNReal_coe, zero_mul] at hgron
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hT_lp.integrable_sq).mp (le_antisymm hgron (integral_nonneg fun _ ↦ sq_nonneg _))
    filter_upwards [hae_sq, hD_cont] with ω hω hcD t ht
    exact abs_nonpos_iff.mp ((sq_eq_zero_iff.mp hω) ▸ abs_le_ratSup_of_continuous hcD ht)
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ hT_zero (n : ℝ≥0)] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t; exact hω n t hn

private lemma continuousOn_of_lipschitzOn_Icc {α β K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |f x - f y| ≤ K * |x - y|) : ContinuousOn f (Icc α β) :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun x hx y hy ↦ by
    simpa [Real.coe_toNNReal K hK, Real.dist_eq] using hf x hx y hy).continuousOn

private lemma exists_bound_clamp_of_lipschitz {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |f x - f y| ≤ K * |x - y|) :
    Continuous (fun y ↦ f (Set.projIcc α β hαβ.le y : ℝ)) ∧
      (∀ y₁ y₂ : ℝ, |f (Set.projIcc α β hαβ.le y₁ : ℝ) -
        f (Set.projIcc α β hαβ.le y₂ : ℝ)| ≤ K * |y₁ - y₂|) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |f (Set.projIcc α β hαβ.le y : ℝ)| ≤ M := by
  have hf_cont := continuousOn_of_lipschitzOn_Icc hK hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine ⟨hf_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun y ↦ (Set.projIcc α β hαβ.le y).property,
    fun y₁ y₂ ↦ (hf _ (Set.projIcc α β hαβ.le y₁).property _
        (Set.projIcc α β hαβ.le y₂).property).trans
      (mul_le_mul_of_nonneg_left (by simpa [Subtype.dist_eq, Real.dist_eq] using
        (LipschitzWith.projIcc hαβ.le).dist_le_mul y₁ y₂) hK),
    max M 0, le_max_right _ _, fun y ↦ (show |f (Set.projIcc α β hαβ.le y : ℝ)| ≤ M by
      simpa [Real.norm_eq_abs] using hM _ (Set.projIcc α β hαβ.le y).property).trans
          (le_max_left _ _)⟩

private lemma brownianIntegrable_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (H - K) :=
  (hH.add (hK.const_mul (-1))).congr (hH.isStronglyPredictable.sub hK.isStronglyPredictable)
    fun _ ↦ .of_forall fun p ↦ by
      change H p.1 p.2 + (-1) * K p.1 p.2 = (H - K) p.1 p.2; simp [sub_eq_add_neg]

private lemma isStronglyPredictable_comp_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {f : ℝ → ℝ} (hf : Continuous f) : IsStronglyPredictable ℱ (fun t ω ↦ f (X t ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hf.comp_stronglyMeasurable hX

private lemma integrableOn_of_stronglyPredictable_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    {M : ℝ} (hM : ∀ s ω, |H s ω| ≤ M) (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume :=
  Integrable.mono'
    (integrableOn_const (C := M) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    (((hH.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hM s ω)

private lemma integrableOn_comp_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (ω : Ω) (T : ℝ≥0) : IntegrableOn (fun s ↦ f (X s ω)) (Ioc 0 T) nnvolume :=
  integrableOn_of_stronglyPredictable_bound (isStronglyPredictable_comp_of_continuous hX hf)
    (fun s ω ↦ hM (X s ω)) ω T

private lemma localIto_clamp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α β : ℝ} (hαβ : α < β) {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc α β))
    {X : ℝ≥0 → Ω → ℝ} (hX_sa : StronglyAdapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hX_mem : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc α β)
    (hσ_loc : LocallyBrownianIntegrable ℱ P (fun t ω ↦ σ (X t ω))) :
    BrownianIntegrable ℱ P
        (fun t ω ↦ σ (Set.projIcc α β hαβ.le (predictableLeftSample X t ω) : ℝ)) ∧
      hW.localItoIntegral (fun t ω ↦ σ (X t ω)) ≡ᵐ[P] hW.itoIntegral
        (fun t ω ↦ σ (Set.projIcc α β hαβ.le (predictableLeftSample X t ω) : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σC : ℝ → ℝ := fun y ↦ σ (Set.projIcc α β hαβ.le y : ℝ)
  have hσc : Continuous σC := hσ_cont.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun y ↦ (Set.projIcc α β hαβ.le y).property
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ_cont
  have hH_sp := isStronglyPredictable_comp_of_continuous
    (isStronglyPredictable_predictableLeftSample hX_sa) hσc
  have hH_bi : BrownianIntegrable ℱ P (fun t ω ↦ σC (predictableLeftSample X t ω)) :=
    brownianIntegrable_of_bound hH_sp fun t ω ↦ by
      simpa [σC, Real.norm_eq_abs] using hM _ (Set.projIcc α β hαβ.le _).property
  refine ⟨hH_bi, (hW.localItoIntegral_congr_indist hcW hσ_loc hH_sp fun _ ↦ ?_).trans
    (hW.localItoIntegral_eq_itoIntegral_indist hcW hH_bi)⟩
  filter_upwards [hX_cont, hX_mem] with ω hcX hmem
  exact .of_forall fun s ↦ by
    dsimp only [σC]
    rw [predictableLeftSample_eq_of_continuous hcX s, Set.projIcc_of_mem hαβ.le (hmem s)]

private lemma setIntegral_Ioc_abs_le {M : ℝ} (f : ℝ≥0 → ℝ) (hf : ∀ s, |f s| ≤ M) (t : ℝ≥0) :
    |∫ s in Ioc 0 t, f s ∂nnvolume| ≤ M * (t : ℝ) := by
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Ioc 0 t) (C := M)
    (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) (f := f) fun s _ ↦
      (Real.norm_eq_abs _).trans_le (hf s)
  rwa [Real.norm_eq_abs, nnvolume_real_Ioc] at h1

private lemma setIntegral_Ioc_diff_le_ratSup {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcD : Continuous fun t ↦ D t ω) {t : ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Ioc 0 t) nnvolume) (hg : IntegrableOn g (Ioc 0 t) nnvolume)
    {C : ℝ} (hC : ∀ s ∈ Ioc 0 t, |f s - g s| ≤ C * ratSup D s ω) :
    |∫ s in Ioc 0 t, (f s - g s) ∂nnvolume| ≤ ∫ s in Ioc 0 t, C * ratSup D s ω ∂nnvolume :=
  (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hf.sub hg).norm
    (((continuous_ratSup_nnreal_of_continuous hcD).const_mul C).continuousOn.integrableOn_Icc
      (a := 0) (b := t) |>.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc fun s hs ↦ (Real.norm_eq_abs _).trans_le (hC s hs))

private lemma indist_zero_of_ito_diff_ratSup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {D b₁ b₂ H₁ H₂ : ℝ≥0 → Ω → ℝ} (hD_sa : StronglyAdapted ℱ D)
    (hD_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω)
    (hH₁ : BrownianIntegrable ℱ P H₁) (hH₂ : BrownianIntegrable ℱ P H₂)
    (hb₁_int : ∀ ω t, IntegrableOn (fun s ↦ b₁ s ω) (Ioc 0 t) nnvolume)
    (hb₂_int : ∀ ω t, IntegrableOn (fun s ↦ b₂ s ω) (Ioc 0 t) nnvolume)
    (C_d C_σ M₀ : ℝ) (hCd : 0 ≤ C_d) (hM₀ : 0 ≤ M₀)
    (hD_eq : ∀ᵐ ω ∂P, ∀ t, D t ω =
      (∫ s in Ioc 0 t, (b₁ s ω - b₂ s ω) ∂nnvolume) + hW.itoIntegral (H₁ - H₂) t ω)
    (hb_bdd : ∀ s ω, |b₁ s ω - b₂ s ω| ≤ M₀)
    (hb_rat : ∀ᵐ ω ∂P, ∀ s, |b₁ s ω - b₂ s ω| ≤ C_d * ratSup D s ω)
    (hH_rat : ∀ᵐ ω ∂P, ∀ s, |H₁ s ω - H₂ s ω| ≤ C_σ * ratSup D s ω) : D ≡ᵐ[P] 0 :=
  indist_zero_of_ratSup_bound hW hcW hD_sa hD_cont (brownianIntegrable_sub hH₁ hH₂) hCd hM₀
    (hD_eq.mono fun ω hω t ↦ hω t ▸ (abs_add_le _ _).trans
      (add_le_add (setIntegral_Ioc_abs_le _ (fun s ↦ hb_bdd s ω) t) le_rfl))
    (by filter_upwards [hD_eq, hb_rat, hD_cont] with ω hω hbr hcD t
        rw [hω t]; exact (abs_add_le _ _).trans (add_le_add
          (setIntegral_Ioc_diff_le_ratSup hcD (hb₁_int ω t) (hb₂_int ω t) fun s _ ↦ hbr s)
          le_rfl)) hH_rat


/-- **`L²` Grönwall pathwise uniqueness criterion** for a continuous Itô difference process
controlled in running supremum norm over `[0, s]`. -/
theorem indist_zero_of_ito_diff_sSup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {D b₁ b₂ H₁ H₂ : ℝ≥0 → Ω → ℝ} (hD_sa : StronglyAdapted ℱ D)
    (hD_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω)
    (hH₁ : BrownianIntegrable ℱ P H₁) (hH₂ : BrownianIntegrable ℱ P H₂)
    (hb₁_int : ∀ ω t, IntegrableOn (fun s ↦ b₁ s ω) (Ioc 0 t) nnvolume)
    (hb₂_int : ∀ ω t, IntegrableOn (fun s ↦ b₂ s ω) (Ioc 0 t) nnvolume)
    (C_d C_σ M₀ : ℝ) (hCd : 0 ≤ C_d) (hM₀ : 0 ≤ M₀)
    (hD_eq : ∀ᵐ ω ∂P, ∀ t, D t ω =
      (∫ s in Ioc 0 t, (b₁ s ω - b₂ s ω) ∂nnvolume) + hW.itoIntegral (H₁ - H₂) t ω)
    (hb_bdd : ∀ s ω, |b₁ s ω - b₂ s ω| ≤ M₀)
    (hb_sup : ∀ᵐ ω ∂P, ∀ s, |b₁ s ω - b₂ s ω| ≤ C_d * sSup ((fun q ↦ |D q ω|) '' Icc 0 s))
    (hH_sup : ∀ᵐ ω ∂P, ∀ s, |H₁ s ω - H₂ s ω| ≤ C_σ * sSup ((fun q ↦ |D q ω|) '' Icc 0 s)) :
    D ≡ᵐ[P] 0 :=
  indist_zero_of_ito_diff_ratSup hW hcW hD_sa hD_cont hH₁ hH₂ hb₁_int hb₂_int
    C_d C_σ M₀ hCd hM₀ hD_eq hb_bdd
    ((hD_cont.and hb_sup).mono fun _ ⟨hcD, hbs⟩ s ↦ (ratSup_eq_sSup hcD s).symm ▸ hbs s)
    ((hD_cont.and hH_sup).mono fun _ ⟨hcD, hHs⟩ s ↦ (ratSup_eq_sSup hcD s).symm ▸ hHs s)

end L2Infrastructure

section UniquenessAndExistence

/-- **`L²` Grönwall pathwise uniqueness** for two-barrier reflected Brownian SDEs on
$[\alpha, \beta]$ ($\alpha < \beta$): when both $b$ and $\sigma$ are $K$-Lipschitz on
$[\alpha, \beta]$, any two solutions starting from the same pre-jump value $x$ are
$P$-indistinguishable in all four components $(X, Y, \ell^+, \ell^-)$. -/
theorem indist_of_isTwoBarrierReflectedSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β K : ℝ} {b σ : ℝ → ℝ} {x : ℝ}
    {X₁ Y₁ ℓ₁Pos ℓ₁Neg X₂ Y₂ ℓ₂Pos ℓ₂Neg : ℝ≥0 → Ω → ℝ}
    (hK : 0 ≤ K) (hb_lip : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (hσ_lip : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |σ x - σ y| ≤ K * |x - y|)
    (h₁ : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X₁ Y₁ ℓ₁Pos ℓ₁Neg)
    (h₂ : IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X₂ Y₂ ℓ₂Pos ℓ₂Neg) :
    X₁ ≡ᵐ[P] X₂ ∧ Y₁ ≡ᵐ[P] Y₂ ∧ ℓ₁Pos ≡ᵐ[P] ℓ₂Pos ∧ ℓ₁Neg ≡ᵐ[P] ℓ₂Neg := by
  have hW := h₁.isFilteredPreBrownian; have hcW := h₁.isItoProcess.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; have hαβ : α < β := h₁.lt
  obtain ⟨hb_cont, hb_glip, Mb, _, hb_bdd⟩ := exists_bound_clamp_of_lipschitz hαβ hK hb_lip
  obtain ⟨_, hσ_glip, _, _, _⟩ := exists_bound_clamp_of_lipschitz hαβ hK hσ_lip
  let bC : ℝ → ℝ := fun y ↦ b (Set.projIcc α β hαβ.le y : ℝ)
  let σC : ℝ → ℝ := fun y ↦ σ (Set.projIcc α β hαβ.le y : ℝ)
  let Xp₁ := predictableLeftSample X₁; let Xp₂ := predictableLeftSample X₂
  have hXp₁_sp := isStronglyPredictable_predictableLeftSample h₁.stronglyAdapted_X
  have hXp₂_sp := isStronglyPredictable_predictableLeftSample h₂.stronglyAdapted_X
  have hσc := continuousOn_of_lipschitzOn_Icc hK hσ_lip
  obtain ⟨hH₁_bi, hloc₁⟩ := localIto_clamp_eq hW hcW hαβ hσc h₁.stronglyAdapted_X
    h₁.ae_continuous_X h₁.ae_mem_Icc h₁.isItoProcess.locallyBrownianIntegrable_diff
  obtain ⟨hH₂_bi, hloc₂⟩ := localIto_clamp_eq hW hcW hαβ hσc h₂.stronglyAdapted_X
    h₂.ae_continuous_X h₂.ae_mem_Icc h₂.isItoProcess.locallyBrownianIntegrable_diff
  have hD_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ (Y₁ - Y₂) t ω :=
    (h₁.ae_continuous_Y.and h₂.ae_continuous_Y).mono fun _ ⟨c1, c2⟩ ↦ c1.sub c2
  have hY_diff_ae : ∀ᵐ ω ∂P, ∀ t, (Y₁ - Y₂) t ω =
      (∫ s in Ioc 0 t, (bC (Xp₁ s ω) - bC (Xp₂ s ω)) ∂nnvolume) +
        hW.itoIntegral ((fun t ω ↦ σC (Xp₁ t ω)) - fun t ω ↦ σC (Xp₂ t ω)) t ω := by
    filter_upwards [h₁.isItoProcess.eq_indist, h₂.isItoProcess.eq_indist, h₁.y_zero_ae_eq,
      h₂.y_zero_ae_eq, h₁.ae_continuous_X, h₂.ae_continuous_X, h₁.ae_mem_Icc, h₂.ae_mem_Icc,
      hloc₁, hloc₂, hW.itoIntegral_sub_indist hcW hH₁_bi hH₂_bi] with
      ω e1 e2 y01 y02 hcX1 hcX2 hm1 hm2 hl1 hl2 hsub t
    have hbc (X : ℝ≥0 → Ω → ℝ) (hcX : Continuous fun s ↦ X s ω) (hm : ∀ s, X s ω ∈ Icc α β) :
        (∫ s in Ioc 0 t, b (X s ω) ∂nnvolume) =
          ∫ s in Ioc 0 t, bC (predictableLeftSample X s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        dsimp only [bC]; rw [predictableLeftSample_eq_of_continuous hcX s,
          Set.projIcc_of_mem hαβ.le (hm s)]
    change Y₁ t ω - Y₂ t ω = _
    rw [e1 t, e2 t, y01, y02, hbc X₁ hcX1 hm1, hbc X₂ hcX2 hm2, hl1 t, hl2 t, hsub t,
      integral_sub (integrableOn_comp_predictable hXp₁_sp hb_cont hb_bdd ω t)
        (integrableOn_comp_predictable hXp₂_sp hb_cont hb_bdd ω t)]
    dsimp only [Xp₁, Xp₂, Pi.sub_apply]; ring
  have hX_rat : ∀ᵐ ω ∂P, ∀ s, |Xp₁ s ω - Xp₂ s ω| ≤ 2 * ratSup (Y₁ - Y₂) s ω := by
    filter_upwards [h₁.ae_continuous_Y, h₂.ae_continuous_Y, h₁.ae_continuous_X,
      h₂.ae_continuous_X, h₁.ae_eq_twoBarrierReflect, h₂.ae_eq_twoBarrierReflect]
      with ω hcY₁ hcY₂ hcX₁ hcX₂ href₁ href₂ s
    dsimp only [Xp₁, Xp₂]
    rw [predictableLeftSample_eq_of_continuous hcX₁ s,
      predictableLeftSample_eq_of_continuous hcX₂ s, href₁ s, href₂ s]
    exact RoughPath.abs_twoBarrierReflect_sub_le hαβ hcY₁ hcY₂ fun _ hq ↦
      abs_le_ratSup_of_continuous (f := Y₁ - Y₂) (hcY₁.sub hcY₂) hq
  have hY_ind : Y₁ ≡ᵐ[P] Y₂ := (indist_zero_of_ito_diff_ratSup hW hcW
    (h₁.isItoProcess.stronglyAdapted_X.sub h₂.isItoProcess.stronglyAdapted_X) hD_cont
    hH₁_bi hH₂_bi (integrableOn_comp_predictable hXp₁_sp hb_cont hb_bdd)
    (integrableOn_comp_predictable hXp₂_sp hb_cont hb_bdd) (2 * K) (2 * K) (2 * Mb)
    (by positivity) (by positivity) hY_diff_ae
    (fun s ω ↦ (abs_sub _ _).trans (by linarith [hb_bdd (Xp₁ s ω), hb_bdd (Xp₂ s ω)]))
    (hX_rat.mono fun ω hXr s ↦
      (hb_glip _ _).trans ((mul_le_mul_of_nonneg_left (hXr s) hK).trans_eq (by ring)))
    (hX_rat.mono fun ω hXr s ↦
      (hσ_glip _ _).trans ((mul_le_mul_of_nonneg_left (hXr s) hK).trans_eq (by ring)))).mono
    fun ω hω t ↦ sub_eq_zero.mp (hω t)
  have hcongr {A₁ A₂ : ℝ≥0 → Ω → ℝ} {F : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ}
      (ha₁ : A₁ ≡ᵐ[P] fun t ω ↦ F (fun s ↦ Y₁ s ω) t)
      (ha₂ : A₂ ≡ᵐ[P] fun t ω ↦ F (fun s ↦ Y₂ s ω) t) : A₁ ≡ᵐ[P] A₂ :=
    (ha₁.and (ha₂.and hY_ind)).mono fun _ ⟨e1, e2, hy⟩ t ↦
      (e1 t).trans ((congrArg (fun f ↦ F f t) (funext hy)).trans (e2 t).symm)
  exact ⟨hcongr h₁.ae_eq_twoBarrierReflect h₂.ae_eq_twoBarrierReflect, hY_ind,
    hcongr h₁.ae_eq_twoBarrierRegPos h₂.ae_eq_twoBarrierRegPos,
    hcongr h₁.ae_eq_twoBarrierRegNeg h₂.ae_eq_twoBarrierRegNeg⟩

private def twoBarrierPicard {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (α β : ℝ) (hαβ : α < β)
    (b σ : ℝ → ℝ) (x : ℝ) : ℕ → ℝ≥0 → Ω → ℝ
  | 0 => fun _ _ ↦ x
  | n + 1 => fun t ω ↦
      let Xp :=
        predictableLeftSample (adaptedReflect α β hαβ (twoBarrierPicard hW α β hαβ b σ x n))
      x + (∫ s in Ioc 0 t, b (Xp s ω) ∂nnvolume) + hW.itoIntegral (fun s ω' ↦ σ (Xp s ω')) t ω

private def picardXp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (α β : ℝ) (hαβ : α < β)
    (b σ : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  predictableLeftSample (adaptedReflect α β hαβ (twoBarrierPicard hW α β hαβ b σ x n))

private def picardH {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (α β : ℝ) (hαβ : α < β)
    (b σ : ℝ → ℝ) (x : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  σ (picardXp hW α β hαβ b σ x n t ω)

private lemma twoBarrierPicard_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α β : ℝ} (hαβ : α < β) {b σ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ)
    {Mb Mσ : ℝ} (hb_bdd : ∀ y, |b y| ≤ Mb) (hσ_bdd : ∀ y, |σ y| ≤ Mσ) (x : ℝ) (n : ℕ) :
    StronglyAdapted ℱ (twoBarrierPicard hW α β hαβ b σ x n) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ twoBarrierPicard hW α β hαβ b σ x n t ω) ∧
      (twoBarrierPicard hW α β hαβ b σ x n 0 =ᵐ[P] fun _ ↦ x) ∧
      BrownianIntegrable ℱ P (picardH hW α β hαβ b σ x n) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi (m : ℕ) (hY : StronglyAdapted ℱ (twoBarrierPicard hW α β hαβ b σ x m)) :
      BrownianIntegrable ℱ P (picardH hW α β hαβ b σ x m) :=
    brownianIntegrable_of_bound (isStronglyPredictable_comp_of_continuous
      (isStronglyPredictable_predictableLeftSample (stronglyAdapted_adaptedReflect hαβ hY)) hσ)
      fun t ω ↦ by simpa [picardH, Real.norm_eq_abs] using hσ_bdd _
  induction n with
  | zero => exact ⟨fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const,
      EventuallyEq.rfl, hbi 0 fun _ ↦ stronglyMeasurable_const⟩
  | succ n ih =>
    rcases ih with ⟨hYn_sa, _, _, hσn_bi⟩
    have hXpn_sp :=
      isStronglyPredictable_predictableLeftSample (stronglyAdapted_adaptedReflect hαβ hYn_sa)
    have hYn1_sa : StronglyAdapted ℱ (twoBarrierPicard hW α β hαβ b σ x (n + 1)) := fun t ↦
      (stronglyMeasurable_const.add ((isStronglyPredictable_integral_Ioc
        (isStronglyPredictable_comp_of_continuous hXpn_sp hb)).stronglyAdapted t)).add
        ((hW.isStronglyPredictable_itoIntegral hcW hσn_bi).stronglyAdapted t)
    refine ⟨hYn1_sa, (hW.ae_continuous_itoIntegral hcW hσn_bi).mono fun ω hIω ↦
      (continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun T ↦
        integrableOn_comp_predictable hXpn_sp hb hb_bdd ω T)).add hIω,
      (hW.itoIntegral_zero_ae_eq hcW hσn_bi).mono fun ω h0 ↦ by
        change x + (∫ s in Ioc 0 0, _ ∂nnvolume) +
          hW.itoIntegral (picardH hW α β hαβ b σ x n) 0 ω = x; rw [h0]; simp, hbi _ hYn1_sa⟩

private lemma twoBarrierPicard_factorial_step {f : ℝ → ℝ} {C A r : ℝ} {n : ℕ}
    (hf : ContinuousOn f (Icc 0 r)) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hf_le : ∀ s ∈ Icc (0 : ℝ) r, f s ≤ C * (A * s) ^ n / (n.factorial : ℝ)) :
    A * ∫ s in (0 : ℝ)..r, f s ≤ C * (A * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr
    (hf.intervalIntegrable_of_Icc hr) ((by fun_prop : Continuous fun s : ℝ ↦
      C * (A * s) ^ n / (n.factorial : ℝ)).intervalIntegrable 0 r) hf_le) hA).trans_eq ?_
  rw [show (fun s : ℝ ↦ C * (A * s) ^ n / (n.factorial : ℝ)) =
      fun s : ℝ ↦ (C * A ^ n / (n.factorial : ℝ)) * s ^ n from funext fun s ↦ by
        rw [mul_pow]; ring, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, mul_pow]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]; ring

private lemma picardXp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α β : ℝ} (hαβ : α < β) {b σ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ)
    {Mb Mσ : ℝ} (hb_bdd : ∀ y, |b y| ≤ Mb) (hσ_bdd : ∀ y, |σ y| ≤ Mσ) (x : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, picardXp hW α β hαβ b σ x n t ω =
      RoughPath.twoBarrierReflect α β (fun s ↦ twoBarrierPicard hW α β hαβ b σ x n s ω) t := by
  filter_upwards [(twoBarrierPicard_props hW hcW hαβ hb hσ hb_bdd hσ_bdd x n).2.1] with ω hcY t
  rw [picardXp, predictableLeftSample_eq_of_continuous ((continuous_twoBarrierReflect hαβ hcY
    ).congr fun s ↦ (adaptedReflect_eq_of_continuous hαβ hcY s).symm) t,
    adaptedReflect_eq_of_continuous hαβ hcY t]

private lemma twoBarrierPicard_summable_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α β K Mb Mσ : ℝ} (hαβ : α < β) (hK : 0 ≤ K) (hMb : 0 ≤ Mb)
    {b σ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ)
    (hb_glip : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (hσ_glip : ∀ y₁ y₂, |σ y₁ - σ y₂| ≤ K * |y₁ - y₂|)
    (hb_bdd : ∀ y, |b y| ≤ Mb) (hσ_bdd : ∀ y, |σ y| ≤ Mσ) (x : ℝ) :
    (∀ n, StronglyAdapted ℱ (twoBarrierPicard hW α β hαβ b σ x n)) ∧
    (∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ twoBarrierPicard hW α β hαβ b σ x n t ω) ∧
    (∀ T : ℕ, (∑' n, P {ω | ∃ t ≤ (T : ℝ≥0),
      (1 / 2 : ℝ) ^ n < |twoBarrierPicard hW α β hαβ b σ x (n + 1) t ω -
        twoBarrierPicard hW α β hαβ b σ x n t ω|}) ≠ ∞) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Yseq := twoBarrierPicard hW α β hαβ b σ x
  let Xp := picardXp hW α β hαβ b σ x; let Hseq := picardH hW α β hαβ b σ x
  let Hdiff : ℕ → ℝ≥0 → Ω → ℝ | 0 => Hseq 0 | m + 1 => Hseq (m + 1) - Hseq m
  have hprops := fun n ↦ twoBarrierPicard_props hW hcW hαβ hb hσ hb_bdd hσ_bdd x n
  have hHdiff_bi : ∀ n, BrownianIntegrable ℱ P (Hdiff n)
    | 0 => (hprops 0).2.2.2
    | m + 1 => brownianIntegrable_sub (hprops (m + 1)).2.2.2 (hprops m).2.2.2
  have hXp_sp : ∀ k, IsStronglyPredictable ℱ (Xp k) := fun k ↦
    isStronglyPredictable_predictableLeftSample (stronglyAdapted_adaptedReflect hαβ (hprops k).1)
  have hXp_eq := fun n ↦ picardXp_ae_eq hW hcW hαβ hb hσ hb_bdd hσ_bdd x n
  have hdiff_cont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ (Yseq (n + 1) - Yseq n) t ω := fun n ↦
    ((hprops (n + 1)).2.1.and (hprops n).2.1).mono fun _ ⟨c1, c0⟩ ↦ c1.sub c0
  have hdiff_sa : ∀ n, StronglyAdapted ℱ (Yseq (n + 1) - Yseq n) :=
    fun n ↦ (hprops (n + 1)).1.sub (hprops n).1
  have hdiff_succ : ∀ m, ∀ᵐ ω ∂P, ∀ t, (Yseq (m + 2) - Yseq (m + 1)) t ω =
      (∫ s in Ioc 0 t, (b (Xp (m + 1) s ω) - b (Xp m s ω)) ∂nnvolume) +
        hW.itoIntegral (Hdiff (m + 1)) t ω := fun m ↦
    (hW.itoIntegral_sub_indist hcW (hprops (m + 1)).2.2.2 (hprops m).2.2.2).mono fun ω hsub t ↦ by
      have hi := integral_sub (integrableOn_comp_predictable (hXp_sp (m + 1)) hb hb_bdd ω t)
        (integrableOn_comp_predictable (hXp_sp m) hb hb_bdd ω t)
      rw [show Hdiff (m + 1) = Hseq (m + 1) - Hseq m from rfl, hsub t]
      change (x + (∫ s in Ioc 0 t, b (Xp (m + 1) s ω) ∂nnvolume) +
        hW.itoIntegral (Hseq (m + 1)) t ω) - (x + (∫ s in Ioc 0 t, b (Xp m s ω) ∂nnvolume) +
        hW.itoIntegral (Hseq m) t ω) = _; rw [hi]; dsimp only [Hseq, Pi.sub_apply]; ring
  have hdiff_bdd : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      |(Yseq (n + 1) - Yseq n) t ω| ≤ (2 * Mb) * (t : ℝ) + |hW.itoIntegral (Hdiff n) t ω|
    | 0 => .of_forall fun ω t ↦ by
        change |(x + (∫ s in Ioc 0 t, b (Xp 0 s ω) ∂nnvolume) +
          hW.itoIntegral (Hseq 0) t ω) - x| ≤ _; rw [add_assoc, add_sub_cancel_left]
        exact (abs_add_le _ _).trans (add_le_add ((setIntegral_Ioc_abs_le _
          (fun _ ↦ hb_bdd _) t).trans (mul_le_mul_of_nonneg_right (by linarith) t.coe_nonneg))
          le_rfl)
    | m + 1 => (hdiff_succ m).mono fun ω heq t ↦ heq t ▸ (abs_add_le _ _).trans
        (add_le_add (setIntegral_Ioc_abs_le _ (fun s ↦ (abs_sub _ _).trans
          (by linarith [hb_bdd (Xp (m + 1) s ω), hb_bdd (Xp m s ω)])) t) le_rfl)
  have hstep_bound : ∀ n, ∀ᵐ ω ∂P, ∀ t, |(Yseq (n + 2) - Yseq (n + 1)) t ω| ≤
      (∫ s in Ioc 0 t, (2 * K) * ratSup (Yseq (n + 1) - Yseq n) s ω ∂nnvolume) +
        |hW.itoIntegral (Hdiff (n + 1)) t ω| := fun n ↦ by
    filter_upwards [hdiff_succ n, hXp_eq (n + 1), hXp_eq n, (hprops (n + 1)).2.1,
      (hprops n).2.1, hdiff_cont n] with ω heq hxp1 hxp0 hcY1 hcY0 hcD t
    rw [heq t]
    exact (abs_add_le _ _).trans (add_le_add (setIntegral_Ioc_diff_le_ratSup hcD
      (integrableOn_comp_predictable (hXp_sp (n + 1)) hb hb_bdd ω t)
      (integrableOn_comp_predictable (hXp_sp n) hb hb_bdd ω t) fun s _ ↦ by
        have href := RoughPath.abs_twoBarrierReflect_sub_le hαβ hcY1 hcY0 (T := s) fun _ hq ↦
          abs_le_ratSup_of_continuous hcD hq
        dsimp only [Xp]; rw [← hxp1 s, ← hxp0 s] at href
        exact (hb_glip _ _).trans ((mul_le_mul_of_nonneg_left href hK).trans_eq (by ring))) le_rfl)
  have hHdiff_bound : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      |Hdiff (n + 1) t ω| ≤ (2 * K) * ratSup (Yseq (n + 1) - Yseq n) t ω := fun n ↦ by
    filter_upwards [hXp_eq (n + 1), hXp_eq n, (hprops (n + 1)).2.1, (hprops n).2.1,
      hdiff_cont n] with ω hxp1 hxp0 hcY1 hcY0 hcD t
    have href := RoughPath.abs_twoBarrierReflect_sub_le hαβ hcY1 hcY0 (T := t)
      fun _ hq ↦ abs_le_ratSup_of_continuous hcD hq
    change |Hseq (n + 1) t ω - Hseq n t ω| ≤ _; dsimp only [Hseq, picardH, Xp]
    rw [← hxp1 t, ← hxp0 t] at href
    exact (hσ_glip _ _).trans ((mul_le_mul_of_nonneg_left href hK).trans_eq (by ring))
  have h_fac : ∀ T : ℝ≥0, ∃ C₀ A_T : ℝ, 0 ≤ C₀ ∧ 0 ≤ A_T ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      ∫ ω, (ratSup (Yseq (n + 1) - Yseq n) t.toNNReal ω) ^ 2 ∂P ≤
        C₀ * (A_T * t) ^ n / (n.factorial : ℝ) := fun T ↦ by
    let C₀ : ℝ := 2 * (Mb * (T : ℝ)) ^ 2 + 8 * Mσ ^ 2 * (T : ℝ)
    let A_T : ℝ := 2 * (2 * K) ^ 2 * (T : ℝ) + 8 * (2 * K) ^ 2
    refine ⟨C₀, A_T, by positivity, by positivity, fun n ↦ ?_⟩
    induction n with
    | zero =>
      intro t ht
      let B : Ω → ℝ := fun ω ↦ sSup ((fun q ↦ |hW.itoIntegral (Hseq 0) q ω|) '' Icc 0 T)
      have h_int_H0 : ∫ p, (Hseq 0 p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ Mσ ^ 2 * (T : ℝ) :=
        (integral_mono_ae
          (by simpa only [Function.uncurry_def] using
            ((hprops 0).2.2.2.memLp_timeMeasure T).integrable_sq)
          (integrable_const (Mσ ^ 2))
          (.of_forall fun p ↦ by
            dsimp only; rw [← sq_abs (Hseq 0 p.1 p.2), ← sq_abs Mσ]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((hσ_bdd (Xp 0 p.1 p.2)).trans (le_abs_self Mσ)) 2)).trans_eq
          (by simp [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ,
            mul_comm])
      have hpoint : ∀ᵐ ω ∂P,
          (ratSup (Yseq 1 - Yseq 0) t.toNNReal ω) ^ 2 ≤ 2 * (Mb * (T : ℝ)) ^ 2 + 2 * B ω ^ 2 := by
        filter_upwards [hdiff_cont 0, hW.ae_continuous_itoIntegral hcW (hprops 0).2.2.2]
          with ω hc0 hcI
        have hle := ratSup_le_of_continuous hc0 (t := t.toNNReal) (C := Mb * (T : ℝ) + B ω)
          fun q hq ↦ by
            have hqT := hq.trans (Real.toNNReal_le_iff_le_coe.mpr ht.2)
            change |(x + (∫ s in Ioc 0 q, b (Xp 0 s ω) ∂nnvolume) +
              hW.itoIntegral (Hseq 0) q ω) - x| ≤ _; rw [add_assoc, add_sub_cancel_left]
            exact (abs_add_le _ _).trans (add_le_add ((setIntegral_Ioc_abs_le _
              (fun _ ↦ hb_bdd _) q).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hqT)
                hMb)) (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨q, ⟨zero_le, hqT⟩, rfl⟩))
        nlinarith [pow_le_pow_left₀ (ratSup_nonneg _ _ _) hle 2, sq_nonneg (Mb * (T : ℝ) - B ω)]
      have hB_int : Integrable (fun ω ↦ 2 * B ω ^ 2) P :=
        (hW.memLp_sSup_abs_itoIntegral hcW (hprops 0).2.2.2 T).integrable_sq.const_mul 2
      have h_int_le := (integral_mono_ae (memLp_ratSup_of_ito_bound hW hcW (hdiff_sa 0)
          (hdiff_cont 0) (hHdiff_bi 0) (by positivity) (hdiff_bdd 0) t.toNNReal).1.integrable_sq
        ((integrable_const _).add hB_int) hpoint).trans_eq <| by
          change (∫ ω, ((fun _ ↦ 2 * (Mb * (T : ℝ)) ^ 2) ω + (fun ω ↦ 2 * B ω ^ 2) ω) ∂P) = _
          rw [integral_add (integrable_const _) hB_int, integral_const, integral_const_mul,
            Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      dsimp only [C₀]; linarith [hW.integral_sq_sSup_abs_itoIntegral_le hcW (hprops 0).2.2.2 T]
    | succ n ih =>
      intro t ht
      have hstep := integral_sq_ratSup_step_le hW hcW (hdiff_sa (n + 1)) (hdiff_sa n)
        (hdiff_cont (n + 1)) (hdiff_cont n) (hHdiff_bi (n + 1)) (hHdiff_bi n) (by positivity)
        (by positivity) (hdiff_bdd n) (hstep_bound n) (hHdiff_bound n)
        (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      rw [Real.coe_toNNReal t ht.1] at hstep
      exact hstep.trans (twoBarrierPicard_factorial_step ((memLp_ratSup_of_ito_bound hW hcW
        (hdiff_sa n) (hdiff_cont n) (hHdiff_bi n) (by positivity) (hdiff_bdd n) T).2.mono
          (Icc_subset_Icc_right ht.2)) ht.1 (by positivity : 0 ≤ A_T)
        fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩)
  refine ⟨fun n ↦ (hprops n).1, fun n ↦ (hprops n).2.1, fun T ↦ ?_⟩
  obtain ⟨C₀, A_T, _, _, h_fac⟩ := h_fac (T : ℝ≥0)
  have hP_le (n : ℕ) : P {ω | ∃ t ≤ (T : ℝ≥0),
      (1 / 2 : ℝ) ^ n < |Yseq (n + 1) t ω - Yseq n t ω|} ≤
      ENNReal.ofReal (C₀ * (4 * A_T * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
    let E := {ω | (1 / 4 : ℝ) ^ n ≤ (ratSup (Yseq (n + 1) - Yseq n) (T : ℝ≥0) ω) ^ 2}
    let B := {ω | ¬ Continuous fun t ↦ (Yseq (n + 1) - Yseq n) t ω}
    have hSE : P {ω | ∃ t ≤ (T : ℝ≥0), (1 / 2 : ℝ) ^ n < |Yseq (n + 1) t ω - Yseq n t ω|} ≤ P E :=
      (measure_mono fun ω hω ↦ by
        by_cases hωB : ω ∈ B
        · exact Or.inr hωB
        · obtain ⟨t, ht, hlt⟩ := hω; refine Or.inl ?_
          have hsq := pow_le_pow_left₀ (by positivity)
            (hlt.le.trans (abs_le_ratSup_of_continuous (not_not.mp hωB) ht)) 2
          rwa [← pow_mul, mul_comm n 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at hsq
        ).trans ((measure_union_le E B).trans (by rw [ae_iff.mp (hdiff_cont n), add_zero]))
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (memLp_ratSup_of_ito_bound hW hcW (hdiff_sa n) (hdiff_cont n) (hHdiff_bi n)
          (by positivity) (hdiff_bdd n) (T : ℝ≥0)).1.integrable_sq ((1 / 4 : ℝ) ^ n)).trans
        (by simpa using h_fac n (T : ℝ) ⟨T.cast_nonneg, le_rfl⟩)) (by positivity : (0 : ℝ) ≤ 4 ^ n)
    rw [← mul_assoc, ← mul_pow, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_pow, one_mul,
      Measure.real_def] at hmul
    exact hSE.trans ((ENNReal.ofReal_toReal (measure_ne_top P E)).symm ▸
      ENNReal.ofReal_le_ofReal (hmul.trans_eq (by
        rw [show 4 * A_T * (T : ℝ) = 4 * (A_T * (T : ℝ)) by ring, mul_pow]; ring)))
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hP_le)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (by
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (4 * A_T * (T : ℝ))).mul_left C₀)]
  exact ENNReal.ofReal_ne_top

private lemma exists_isTwoBarrierReflectedSDESolution_of_global {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α β K Mb Mσ : ℝ} (hαβ : α < β) (hK : 0 ≤ K) (hMb : 0 ≤ Mb)
    {b σ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ)
    (hb_glip : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|)
    (hσ_glip : ∀ y₁ y₂, |σ y₁ - σ y₂| ≤ K * |y₁ - y₂|)
    (hb_bdd : ∀ y, |b y| ≤ Mb) (hσ_bdd : ∀ y, |σ y| ≤ Mσ) (x : ℝ) :
    ∃ X Y ℓPos ℓNeg, (∀ t ω, X t ω ∈ Icc α β) ∧
      IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hprops := fun n ↦ twoBarrierPicard_props hW hcW hαβ hb hσ hb_bdd hσ_bdd x n
  obtain ⟨hsa_seq, hcont_seq, herr⟩ :=
    twoBarrierPicard_summable_tail hW hcW hαβ hK hMb hb hσ hb_glip hσ_glip hb_bdd hσ_bdd x
  obtain ⟨Y_lim, hY_lim_sa, hY_lim_ae⟩ :=
    TauCeti.Probability.exists_stronglyAdapted_tendstoUniformlyOn_of_summable
      hsa_seq hcont_seq summable_geometric_two herr
  let Y := predictableLeftSample Y_lim
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (Set.projIcc α β hαβ.le (predictableLeftSample (adaptedReflect α β hαβ Y_lim) t ω) : ℝ)
  let ℓPos := adaptedRegPos α β Y_lim; let ℓNeg := adaptedRegNeg α β Y_lim
  have hY_sp := isStronglyPredictable_predictableLeftSample hY_lim_sa
  have hX_sp : IsStronglyPredictable ℱ X := isStronglyPredictable_comp_of_continuous
    (isStronglyPredictable_predictableLeftSample (stronglyAdapted_adaptedReflect hαβ hY_lim_sa))
    (continuous_subtypeVal.comp continuous_projIcc)
  have hX_mem : ∀ t ω, X t ω ∈ Icc α β := fun t ω ↦ (Set.projIcc α β hαβ.le _).property
  have hY_eq_lim : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y_lim t ω :=
    hY_lim_ae.mono fun ω ⟨hc, _⟩ t ↦ predictableLeftSample_eq_of_continuous hc t
  have hY_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω :=
    (hY_lim_ae.and hY_eq_lim).mono fun _ ⟨⟨hc, _⟩, heq⟩ ↦ hc.congr fun t ↦ (heq t).symm
  have hX_eq : X ≡ᵐ[P] fun t ω ↦ RoughPath.twoBarrierReflect α β (fun s ↦ Y s ω) t := by
    filter_upwards [hY_lim_ae, hY_eq_lim] with ω ⟨hc, _⟩ heq t
    dsimp only [X]
    rw [predictableLeftSample_eq_of_continuous ((continuous_twoBarrierReflect hαβ hc).congr
      fun s ↦ (adaptedReflect_eq_of_continuous hαβ hc s).symm) t,
      adaptedReflect_eq_of_continuous hαβ hc t,
      Set.projIcc_of_mem hαβ.le (RoughPath.twoBarrierReflect_mem_Icc hαβ hc t)]
    exact congrArg (fun f ↦ RoughPath.twoBarrierReflect α β f t) (funext fun s ↦ (heq s).symm)
  have hP_eq : ℓPos ≡ᵐ[P] fun t ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ Y s ω) t :=
    (hY_lim_ae.and hY_eq_lim).mono fun _ ⟨⟨hc, _⟩, heq⟩ t ↦ (adaptedRegPos_eq_of_continuous
      hαβ hc t).trans (congrArg (fun f ↦ RoughPath.twoBarrierRegPos α β f t)
        (funext fun s ↦ (heq s).symm))
  have hN_eq : ℓNeg ≡ᵐ[P] fun t ω ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ Y s ω) t :=
    (hY_lim_ae.and hY_eq_lim).mono fun _ ⟨⟨hc, _⟩, heq⟩ t ↦ (adaptedRegNeg_eq_of_continuous
      hαβ hc t).trans (congrArg (fun f ↦ RoughPath.twoBarrierRegNeg α β f t)
        (funext fun s ↦ (heq s).symm))
  have hbX_sp := isStronglyPredictable_comp_of_continuous hX_sp hb
  have hσX_bi : BrownianIntegrable ℱ P (fun t ω ↦ σ (X t ω)) :=
    brownianIntegrable_of_bound (isStronglyPredictable_comp_of_continuous hX_sp hσ)
      fun t ω ↦ by simpa [Real.norm_eq_abs] using hσ_bdd (X t ω)
  have hbX_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ b (X s ω)) (Ioc 0 T) nnvolume :=
    fun ω T ↦ integrableOn_comp_predictable hX_sp hb hb_bdd ω T
  have hY0_ae : Y 0 =ᵐ[P] fun _ ↦ x := by
    filter_upwards [hY_lim_ae, hY_eq_lim, ae_all_iff.mpr fun n ↦ (hprops n).2.2.1]
      with ω ⟨_, hunif⟩ heq hn0
    rw [heq 0]; exact tendsto_nhds_unique ((hunif 0).tendsto_at (le_rfl : (0 : ℝ≥0) ≤ 0))
      (by simp_rw [hn0]; exact tendsto_const_nhds)
  let rhs : ℝ≥0 → Ω → ℝ := fun t ω ↦
    x + (∫ s in Ioc 0 t, b (X s ω) ∂nnvolume) + hW.itoIntegral (fun t ω ↦ σ (X t ω)) t ω
  have hrhs_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ rhs t ω :=
    (hW.ae_continuous_itoIntegral hcW hσX_bi).mono fun ω hcI ↦
      (continuous_const.add (continuous_integral_Ioc_of_forall_integrable (hbX_int ω))).add hcI
  have hrhs_at : ∀ t : ℝ≥0, Y t =ᵐ[P] rhs t := fun t ↦ by
    have hXp_eq := fun n ↦ picardXp_ae_eq hW hcW hαβ hb hσ hb_bdd hσ_bdd x n
    have hXp_sp := fun n ↦ isStronglyPredictable_predictableLeftSample
      (stronglyAdapted_adaptedReflect hαβ (hprops n).1)
    have hX_tend : ∀ᵐ ω ∂P, ∀ s ≤ t,
        Tendsto (fun n ↦ picardXp hW α β hαβ b σ x n s ω) atTop (𝓝 (X s ω)) := by
      filter_upwards [hY_lim_ae, hY_eq_lim, hX_eq, ae_all_iff.mpr hXp_eq,
        ae_all_iff.mpr hcont_seq] with ω ⟨hcY, hunif⟩ heq hXω hXpn hcYn s hs
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif t) (ε / 3) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      have href := RoughPath.abs_twoBarrierReflect_sub_le hαβ (hcYn n)
        (hcY.congr fun q ↦ (heq q).symm) fun q hq ↦ by
          rw [heq q, ← Real.dist_eq, dist_comm]; exact (hN n hn q (hq.trans hs)).le
      rw [← hXpn n s, ← hXω s, ← Real.dist_eq] at href; linarith
    have hdrift_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦
        ∫ s in Ioc 0 t, b (picardXp hW α β hαβ b σ x n s ω) ∂nnvolume)
        atTop (𝓝 (∫ s in Ioc 0 t, b (X s ω) ∂nnvolume)) := hX_tend.mono fun ω hXt ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ Mb)
        (fun n ↦ (integrableOn_comp_predictable (hXp_sp n) hb hb_bdd ω t).aestronglyMeasurable)
        (integrableOn_const (C := Mb) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        (fun n ↦ .of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hb_bdd _)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          (hb.continuousAt.tendsto).comp (hXt s hs.2))
    let Herr : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω ↦ picardH hW α β hαβ b σ x n s ω - σ (X s ω)
    have hHerr_bi : ∀ n, BrownianIntegrable ℱ P (Herr n) := fun n ↦
      brownianIntegrable_sub (hprops n).2.2.2 hσX_bi
    have hL2_lim : Tendsto (fun n ↦ ∫ ω, (hW.itoIntegral (picardH hW α β hαβ b σ x n) t ω -
        hW.itoIntegral (fun s ω ↦ σ (X s ω)) t ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have heq_sq (n : ℕ) : ∫ ω, (hW.itoIntegral (picardH hW α β hαβ b σ x n) t ω -
          hW.itoIntegral (fun s ω ↦ σ (X s ω)) t ω) ^ 2 ∂P =
          ∫ p, (Herr n p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        rw [← hW.integral_sq_itoIntegral hcW (hHerr_bi n) t]
        refine integral_congr_ae ((hW.itoIntegral_sub_indist hcW (hprops n).2.2.2 hσX_bi).mono
          fun ω hω ↦ ?_)
        have h := hω t; dsimp only [Pi.sub_apply] at h ⊢
        rw [show Herr n = picardH hW α β hαβ b σ x n - fun t ω ↦ σ (X t ω) from rfl, h]
      simp_rw [heq_sq]
      refine (tendsto_integral_of_dominated_convergence (μ := (timeMeasure t).prod P)
        (f := fun _ : ℝ≥0 × Ω ↦ (0 : ℝ)) (fun _ ↦ (2 * Mσ) ^ 2)
        (fun n ↦ (((hHerr_bi n).isStronglyPredictable.mono
          ℱ.predictable_le_prod).pow 2).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun p ↦ ?_) ?_).trans_eq (by simp)
      · dsimp only [Pi.pow_apply, Function.uncurry_apply_pair, Herr, picardH]
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
          linarith [hσ_bdd (picardXp hW α β hαβ b σ x n p.1 p.2), hσ_bdd (X p.1 p.2)])) 2
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s ∂timeMeasure t, s ≤ t by
            rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2),
          Measure.quasiMeasurePreserving_snd.ae hX_tend] with ⟨s, ω⟩ hst hXt
        simpa [Herr, picardH, sub_self, Function.comp_def] using (continuous_pow 2).continuousAt
          |>.tendsto.comp (((hσ.continuousAt.tendsto).comp (hXt s hst)).sub_const (σ (X s ω)))
    obtain ⟨φ, hφ, hIto_sub⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun n ↦
        (hW.memLp_itoIntegral hcW (hprops n).2.2.2 t).sub
          (hW.memLp_itoIntegral hcW hσX_bi t)) hL2_lim)).exists_seq_tendsto_ae
    filter_upwards [(hY_lim_ae.and hY_eq_lim).mono fun ω ⟨⟨_, hunif⟩, heq⟩ ↦ heq t ▸
        ((hunif t).tendsto_at (le_rfl : t ≤ t)).comp
          ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop),
      hdrift_lim, hIto_sub] with ω hYω hDω hIω
    exact tendsto_nhds_unique (hYω.congr fun _ ↦ rfl)
      ((tendsto_const_nhds.add (hDω.comp hφ.tendsto_atTop)).add hIω)
  have hY_rhs : Y ≡ᵐ[P] rhs := by
    filter_upwards [hY_cont, hrhs_cont, ae_all_iff.mpr fun q : ℚ ↦ hrhs_at (q : ℝ).toNNReal]
      with ω hcY hcR hq t
    simpa only [Function.comp_apply, Real.toNNReal_coe] using congrFun
      (Rat.denseRange_cast.equalizer (hcY.comp continuous_real_toNNReal)
        (hcR.comp continuous_real_toNNReal) (funext fun q ↦ hq q)) (t : ℝ)
  have h_eq : Y ≡ᵐ[P] fun t ω ↦ Y 0 ω + (∫ s in Ioc 0 t, b (X s ω) ∂nnvolume) +
      hW.localItoIntegral (fun t ω ↦ σ (X t ω)) t ω := by
    filter_upwards [hY_rhs, hY0_ae, hW.localItoIntegral_eq_itoIntegral_indist hcW hσX_bi]
      with ω h1 h0 hloc t; rw [h1 t, h0, hloc t]
  exact ⟨X, Y, ℓPos, ℓNeg, hX_mem,
    (isTwoBarrierReflectedSDESolution_iff_eq_twoBarrierReflect ℱ W P α β b σ x X Y ℓPos ℓNeg).mpr
      ⟨hαβ, hX_sp.stronglyAdapted, stronglyAdapted_adaptedRegPos hαβ hY_lim_sa,
        stronglyAdapted_adaptedRegNeg hαβ hY_lim_sa, ⟨hW, hcW, hY_sp, hY_cont, hbX_sp,
          .of_forall hbX_int, hσX_bi.locallyBrownianIntegrable, h_eq⟩,
        hY0_ae, hX_eq, hP_eq, hN_eq⟩⟩

/-- **Strong Picard existence** for two-barrier reflected Brownian SDEs on $[\alpha, \beta]$
($\alpha < \beta$) when $b$ and $\sigma$ are $K$-Lipschitz on $[\alpha, \beta]$ and $W$ is an
a.s. continuous filtered Brownian motion on a raw filtration $(\mathcal{F}_t)$. -/
theorem exists_isTwoBarrierReflectedSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b σ : ℝ → ℝ} (hb_lip : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (hσ_lip : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |σ x - σ y| ≤ K * |x - y|) (x : ℝ) :
    ∃ X Y ℓPos ℓNeg, IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg := by
  obtain ⟨hb_cont, hb_glip, Mb, hMb, hb_bdd⟩ := exists_bound_clamp_of_lipschitz hαβ hK hb_lip
  obtain ⟨hσ_cont, hσ_glip, Mσ, _, hσ_bdd⟩ := exists_bound_clamp_of_lipschitz hαβ hK hσ_lip
  obtain ⟨X, Y, ℓPos, ℓNeg, hX_mem, hsol⟩ := exists_isTwoBarrierReflectedSDESolution_of_global
    hW hcW hαβ hK hMb hb_cont hσ_cont hb_glip hσ_glip hb_bdd hσ_bdd x
  exact ⟨X, Y, ℓPos, ℓNeg, (isTwoBarrierReflectedSDESolution_clamp ℱ W P hαβ b σ x hX_mem).mp hsol⟩

/-- **Strong existence and pathwise uniqueness** for two-barrier reflected Brownian SDEs on
$[\alpha, \beta]$ ($\alpha < \beta$) with $K$-Lipschitz coefficients on $[\alpha, \beta]$. -/
theorem existsUnique_twoBarrierReflectedSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b σ : ℝ → ℝ} (hb_lip : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (hσ_lip : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |σ x - σ y| ≤ K * |x - y|) (x : ℝ) :
    ∃ X Y ℓPos ℓNeg, IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg ∧
      ∀ X' Y' ℓPos' ℓNeg', IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X' Y' ℓPos' ℓNeg' →
        X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧ ℓPos' ≡ᵐ[P] ℓPos ∧ ℓNeg' ≡ᵐ[P] ℓNeg := by
  obtain ⟨X, Y, ℓPos, ℓNeg, hsol⟩ :=
    exists_isTwoBarrierReflectedSDESolution hW hcW hαβ hK hb_lip hσ_lip x
  exact ⟨X, Y, ℓPos, ℓNeg, hsol, fun _ _ _ _ hsol' ↦
    indist_of_isTwoBarrierReflectedSDESolution hK hb_lip hσ_lip hsol' hsol⟩

private lemma lipschitz_on_Icc_of_contDiffOn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ K * |u - v|) ∧
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ K * |u - v|) := by
  obtain ⟨Kf, hKf⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  obtain ⟨Kg, hKg⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  refine ⟨(max Kf Kg : ℝ≥0), NNReal.coe_nonneg _, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · simpa [Real.dist_eq] using (hKf.dist_le_mul u hu v hv).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left Kf Kg)) (abs_nonneg _))
  · simpa [Real.dist_eq] using (hKg.dist_le_mul u hu v hv).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right Kf Kg)) (abs_nonneg _))

/-- Smoothness specialization of `ProbabilityTheory.existsUnique_twoBarrierReflectedSDESolution`
for $C^1$ coefficients on $[\alpha, \beta]$. -/
theorem existsUnique_twoBarrierReflectedSDESolution_of_contDiffOn {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α β : ℝ} (hαβ : α < β) {b σ : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc α β)) (hσ : ContDiffOn ℝ 1 σ (Icc α β)) (x : ℝ) :
    ∃ X Y ℓPos ℓNeg, IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg ∧
      ∀ X' Y' ℓPos' ℓNeg', IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X' Y' ℓPos' ℓNeg' →
        X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧ ℓPos' ≡ᵐ[P] ℓPos ∧ ℓNeg' ≡ᵐ[P] ℓNeg := by
  obtain ⟨K, hK, hb_lip, hσ_lip⟩ := lipschitz_on_Icc_of_contDiffOn hb hσ
  exact existsUnique_twoBarrierReflectedSDESolution hW hcW hαβ hK hb_lip hσ_lip x

/-- Smoothness specialization of `ProbabilityTheory.existsUnique_twoBarrierReflectedSDESolution`
for globally $C^1$ coefficients `ContDiff ℝ 1 b` and `ContDiff ℝ 1 σ`. -/
theorem existsUnique_twoBarrierReflectedSDESolution_of_contDiff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α β : ℝ} (hαβ : α < β) {b σ : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ) (x : ℝ) :
    ∃ X Y ℓPos ℓNeg, IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg ∧
      ∀ X' Y' ℓPos' ℓNeg', IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X' Y' ℓPos' ℓNeg' →
        X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧ ℓPos' ≡ᵐ[P] ℓPos ∧ ℓNeg' ≡ᵐ[P] ℓNeg :=
  existsUnique_twoBarrierReflectedSDESolution_of_contDiffOn hW hcW hαβ hb.contDiffOn
    hσ.contDiffOn x

end UniquenessAndExistence

section Witnesses

/-- Non-vacuity witness on `ProbabilityTheory.SingleWienerSpace` with ambient null-augmented
natural filtration: zero-drift unit-diffusion two-barrier reflected Brownian SDE on `[-1, 1]`
starting at `0`. -/
theorem exists_isTwoBarrierReflectedSDESolution_brownian :
    let ℱ := singleWienerFiltration.ambientNullAugmentation stdWienerInfinitePi
    (∀ s : Set SingleWienerSpace, MeasurableSet s → stdWienerInfinitePi s = 0 →
      MeasurableSet[ℱ 0] s) ∧
    ∃ X Y ℓPos ℓNeg,
      IsTwoBarrierReflectedSDESolution ℱ gluedWienerProcess stdWienerInfinitePi
        (-1) 1 (fun _ ↦ 0) (fun _ ↦ 1) 0 X Y ℓPos ℓNeg :=
  ⟨fun _ hs hP ↦ Filtration.measurableSet_ambientNullAugmentation_of_null _ _ 0 hs hP,
    exists_isTwoBarrierReflectedSDESolution
      isFilteredPreBrownianReal_singleGluedWiener.ambientNullAugmentation
      (.of_forall continuous_gluedWienerProcess) (K := 0) (by norm_num) le_rfl
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) 0⟩

/-- Initial-jump witness on `ProbabilityTheory.SingleWienerSpace` starting at `x = -2` below
the lower barrier `-1` on `[-1, 1]`, producing `X 0 = -1`, `ℓPos 0 = 1`, `ℓNeg 0 = 0` a.s. -/
theorem exists_isTwoBarrierReflectedSDESolution_initialJump :
    let ℱ := singleWienerFiltration.ambientNullAugmentation stdWienerInfinitePi
    ∃ X Y ℓPos ℓNeg,
      IsTwoBarrierReflectedSDESolution ℱ gluedWienerProcess stdWienerInfinitePi
        (-1) 1 (fun _ ↦ 0) (fun _ ↦ 1) (-2) X Y ℓPos ℓNeg ∧
      X 0 =ᵐ[stdWienerInfinitePi] (fun _ ↦ -1) ∧
      ℓPos 0 =ᵐ[stdWienerInfinitePi] (fun _ ↦ 1) ∧
      ℓNeg 0 =ᵐ[stdWienerInfinitePi] (fun _ ↦ 0) := by
  obtain ⟨X, Y, ℓPos, ℓNeg, hsol⟩ := exists_isTwoBarrierReflectedSDESolution
    isFilteredPreBrownianReal_singleGluedWiener.ambientNullAugmentation
    (.of_forall continuous_gluedWienerProcess) (K := 0) (α := -1) (β := 1)
    (b := fun _ ↦ 0) (σ := fun _ ↦ 1) (by norm_num) le_rfl
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (-2)
  exact ⟨X, Y, ℓPos, ℓNeg, hsol,
    hsol.ae_X_zero_eq.mono fun _ h ↦ by rw [h]; norm_num,
    hsol.ae_ℓPos_zero_eq.mono fun _ h ↦ by rw [h]; norm_num,
    hsol.ae_ℓNeg_zero_eq.mono fun _ h ↦ by rw [h]; norm_num⟩

/-- Sharpness negative witness: no two-barrier reflected SDE solution exists when `β ≤ α`. -/
theorem not_isTwoBarrierReflectedSDESolution_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α β : ℝ} (hβα : β ≤ α) {b σ : ℝ → ℝ} {x : ℝ}
    {X Y ℓPos ℓNeg : ℝ≥0 → Ω → ℝ} :
    ¬ IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x X Y ℓPos ℓNeg :=
  fun h ↦ not_lt_of_ge hβα h.lt

end Witnesses

end ProbabilityTheory
