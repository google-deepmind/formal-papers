module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Integral Grönwall Inequality, Vector Brownian Itô Calculus, and Global Lipschitz Picard Theory

Under standard Lean axioms, this module develops:
1. **Continuous-time integral Grönwall inequality** (`ProbabilityTheory.gronwall_integral_le`,
   `ProbabilityTheory.gronwall_integral_le_of_monotoneOn`) by iterated integration without
   requiring differentiability or continuity.
2. **Vector Brownian Itô integral** on `EuclideanSpace ℝ (Fin m)`
   (`ProbabilityTheory.BrownianIntegrableVec`, `ProbabilityTheory.itoIntegralVec`), exact vector
   Itô isometry (`ProbabilityTheory.integral_norm_sq_itoIntegralVec`), and exact-constant `4`
   vector Doob `L²` maximal bounds (`ProbabilityTheory.integral_sq_sSup_norm_itoIntegralVec_le`,
   `ProbabilityTheory.integral_sq_sSup_norm_stopped_itoIntegralVec_le`).
3. **Strong Itô SDE well-posedness** (`ProbabilityTheory.SolvesItoSDE`): pathwise uniqueness and
   global strong existence (`ProbabilityTheory.existsUnique_solvesItoSDE_of_lipschitz`,
   `ProbabilityTheory.existsUnique_solvesItoSDE_of_lipschitz_of_ae_continuous`) via Picard
   iteration, factorial `L²` contraction, and Borel–Cantelli locally uniform a.s. convergence,
   with a canonical Wiener witness (`ProbabilityTheory.exists_solvesItoSDE_linear_wiener_witness`).

## References
* K. Itô, *On a stochastic integral equation*, Proc. Imp. Acad. Tokyo 22 (1946), 32–35.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Theorem 5.2.9.
* Sahani Pathiraja, Wilhelm Stannat, *Analysis of the feedback particle filter with diffusion
  map based approximation of the gain*, arXiv:2109.02761 (2021) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Continuous-Time Integral Grönwall Inequality -/

section Gronwall

private lemma integral_pow_div_factorial_mul (b t : ℝ) (j : ℕ) :
    b * ∫ s in (0 : ℝ)..t, (b * s) ^ j / (j.factorial : ℝ) =
      (b * t) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  rw [show (fun s : ℝ ↦ (b * s) ^ j / (j.factorial : ℝ)) =
      fun s ↦ (b ^ j / (j.factorial : ℝ)) * s ^ j by ext s; rw [mul_pow]; ring,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ', pow_succ]
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  push_cast at hj1 ⊢; field_simp [hf, hj1]

/-- **Continuous-time integral Grönwall inequality**: if `u : ℝ → ℝ` is nonnegative and
integrable on `[0, T]` with `u t ≤ a + b * ∫ s in 0..t, u s` on `[0, T]` and `b ≥ 0`, then
`u t ≤ a * Real.exp (b * t)` for all `t ∈ [0, T]`. -/
theorem gronwall_integral_le {T a b : ℝ} (_hT : 0 ≤ T) (hb : 0 ≤ b) {u : ℝ → ℝ}
    (hu_int : IntegrableOn u (Set.Icc 0 T) volume)
    (_hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
    (hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ a + b * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ a * Real.exp (b * t) := fun t ht ↦ by
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hu_int hb
    (ae_restrict_of_forall_mem measurableSet_Icc hu_le) ht (hu_le t ht)

/-- Monotone corollary of `gronwall_integral_le` on `[0, T]`. -/
theorem gronwall_integral_le_of_monotoneOn {T a b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    {u : ℝ → ℝ} (hu_mono : MonotoneOn u (Set.Icc 0 T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
    (hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ a + b * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ a * Real.exp (b * t) :=
  gronwall_integral_le hT hb (hu_mono.integrableOn_isCompact isCompact_Icc) hu_nonneg hu_le

end Gronwall

/-! ### Part 2: Vector-Valued Brownian Itô Integral on `EuclideanSpace ℝ (Fin m)` -/

section VectorIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {H K : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}

private abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Proc (Ω : Type*) (m : ℕ) := ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)
private abbrev runSup {E : Type*} [SeminormedAddCommGroup E] (f : ℝ≥0 → E) (T : ℝ≥0) : ℝ :=
  sSup ((fun s ↦ ‖f s‖) '' Set.Icc 0 T)
private lemma sm_euc_iff {α : Type*} {mα : MeasurableSpace α} {f : α → Vec m} :
    StronglyMeasurable[mα] f ↔ ∀ i : Fin m, StronglyMeasurable[mα] (fun x ↦ f x i) :=
  ⟨fun hf i ↦ (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hf, fun hf ↦
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (hf i).measurable)).stronglyMeasurable⟩
private lemma cont_euc_iff {α : Type*} [TopologicalSpace α] {f : α → Vec m} :
    Continuous f ↔ ∀ i : Fin m, Continuous (fun x ↦ f x i) :=
  ⟨fun hf i ↦ (EuclideanSpace.proj i).continuous.comp hf,
   fun hf ↦ (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi hf)⟩
private lemma norm_sq_euc (v : Vec m) : ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
private lemma norm_le_sum_abs_euc (v : Vec m) : ‖v‖ ≤ ∑ i : Fin m, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin m, |v i|) ^ 2 := by
    rw [norm_sq_euc]; simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : Fin m ↦ |v i|) fun i _ ↦ abs_nonneg (v i)
  nlinarith [norm_nonneg v, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (v i),
    sq_nonneg (‖v‖ - ∑ i : Fin m, |v i|)]
private lemma runSup_nonneg {E : Type*} [SeminormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) (T : ℝ≥0) : 0 ≤ runSup f T :=
  le_csSup_of_le (isCompact_Icc.image hf.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩ (norm_nonneg _)
private lemma norm_le_runSup {E : Type*} [SeminormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) {s T : ℝ≥0} (hs : s ∈ Set.Icc 0 T) : ‖f s‖ ≤ runSup f T :=
  le_csSup (isCompact_Icc.image hf.norm).bddAbove ⟨s, hs, rfl⟩
private lemma runSup_le {E : Type*} [SeminormedAddCommGroup E] {f : ℝ≥0 → E}
    {T : ℝ≥0} {c : ℝ} (h : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ c) : runSup f T ≤ c :=
  csSup_le ⟨‖f 0‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ fun _ ⟨s, hs, hr⟩ ↦ hr ▸ h s hs

private lemma dyadic_sSup_Icc_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) = ⨆ k : ℕ, partialSups
      (fun j ↦ f (((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k)) (2 ^ k) := by
  let dy (k j : ℕ) : ℝ≥0 := ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k
  have hdy_le (k j : ℕ) : dy k j ≤ T := by
    dsimp [dy]; rw [div_le_iff₀ (by positivity)]; simpa [mul_comm] using mul_le_mul_right
      (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ 2 ^ k) T
  have hle (k j : ℕ) : f (dy k j) ≤ sSup (f '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hf).bddAbove ⟨dy k j, ⟨zero_le, hdy_le k j⟩, rfl⟩
  have hbdd_k : BddAbove (Set.range fun k : ℕ ↦ partialSups (fun j ↦ f (dy k j)) (2 ^ k)) :=
    ⟨sSup (f '' Set.Icc 0 T), by
      rintro _ ⟨k, rfl⟩; dsimp only; rw [partialSups_apply]
      exact Finset.sup'_le _ _ fun j _ ↦ hle k j⟩
  refine le_antisymm (csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ fun _ ⟨t, ht, hr⟩ ↦
    hr ▸ le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (ciSup_le fun k ↦ by rw [partialSups_apply]; exact Finset.sup'_le _ _ fun j _ ↦ hle k j)
  let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    ((hf.comp continuous_real_toNNReal).comp continuous_subtypeVal).continuousAt ε hε
  obtain ⟨_, hdist, hx_mem⟩ :=
    Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
  obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
  have hval : (dyadicPoint T.coe_nonneg k j : ℝ).toNNReal = dy k j.val := by
    ext; rw [Real.coe_toNNReal _ (dyadicPoint T.coe_nonneg k j).property.1]
    dsimp [dy]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
    simp [coe_dyadicPoint, dyadicNode_def, mul_div_assoc]
  have hclose' : |f (dy k j.val) - f t| < ε := by
    have h1 := hclose (Metric.mem_ball.mp hdist)
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Real.dist_eq, hval, show (t_real : ℝ).toNNReal = t from Real.toNNReal_coe] at h1
    exact h1
  have hle_sup : f (dy k j.val) ≤ ⨆ n : ℕ, partialSups (fun i ↦ f (dy n i)) (2 ^ n) := by
    have hstep : f (dy k j.val) ≤ partialSups (fun i ↦ f (dy k i)) (2 ^ k) := by
      rw [partialSups_apply]
      exact Finset.le_sup' (fun i ↦ f (dy k i)) (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
    exact hstep.trans (le_ciSup hbdd_k k)
  linarith [(abs_lt.mp hclose').1]

private lemma aestronglyMeasurable_runSup {X : Proc Ω m}
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ runSup (fun s ↦ X s ω) T) P := by
  let dy (k j : ℕ) : ℝ≥0 := ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k
  have hps (k N : ℕ) : Measurable (fun ω ↦ partialSups (fun j ↦ ‖X (dy k j) ω‖) N) := by
    induction N with
    | zero => exact ((hX_sa _).mono (ℱ.le _)).norm.measurable
    | succ N ih =>
      rw [show (fun ω ↦ partialSups (fun j ↦ ‖X (dy k j) ω‖) (N + 1)) =
        fun ω ↦ partialSups (fun j ↦ ‖X (dy k j) ω‖) N ⊔ ‖X (dy k (N + 1)) ω‖ from
        funext fun ω ↦ partialSups_succ _ N]
      exact ih.sup ((hX_sa _).mono (ℱ.le _)).norm.measurable
  exact (Measurable.iSup fun k ↦ hps k (2 ^ k)).aestronglyMeasurable.congr
    (hX_cont.mono fun ω hω ↦ (dyadic_sSup_Icc_eq hω.norm T).symm)

/-- Coordinatewise Brownian integrability for vector processes on `EuclideanSpace ℝ (Fin m)`. -/
def BrownianIntegrableVec (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i : Fin m, BrownianIntegrable ℱ P (fun t ω ↦ H t ω i)
/-- Definitional unfolding of `BrownianIntegrableVec`. -/
theorem brownianIntegrableVec_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    BrownianIntegrableVec (m := m) ℱ P =
      fun H ↦ ∀ i : Fin m, BrownianIntegrable ℱ P (fun t ω ↦ H t ω i) := by rfl
/-- Coordinatewise characterization of `BrownianIntegrableVec`. -/
theorem brownianIntegrableVec_iff :
    BrownianIntegrableVec ℱ P H ↔
      ∀ i : Fin m, BrownianIntegrable ℱ P (fun t ω ↦ H t ω i) := by rfl
/-- Extract coordinate Brownian integrability from `BrownianIntegrableVec`. -/
theorem BrownianIntegrableVec.coord (hH : BrownianIntegrableVec ℱ P H) (i : Fin m) :
    BrownianIntegrable ℱ P (fun t ω ↦ H t ω i) := hH i
/-- A `BrownianIntegrableVec` process is strongly predictable. -/
theorem BrownianIntegrableVec.isStronglyPredictable (hH : BrownianIntegrableVec ℱ P H) :
    IsStronglyPredictable ℱ H := sm_euc_iff.mpr fun i ↦ (hH i).isStronglyPredictable
/-- A `BrownianIntegrableVec` process has integrable squared norm on `(timeMeasure T).prod P`. -/
theorem BrownianIntegrableVec.integrable_norm_sq (hH : BrownianIntegrableVec ℱ P H) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
  simp_rw [norm_sq_euc]
  exact integrable_finsetSum _ fun i _ ↦ ((hH i).memLp_timeMeasure T).integrable_sq
/-- A `BrownianIntegrableVec` process belongs to `L²((timeMeasure T).prod P)` for every `T`. -/
theorem BrownianIntegrableVec.memLp_timeMeasure (hH : BrownianIntegrableVec ℱ P H) (T : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) :=
  (memLp_two_iff_integrable_sq_norm
    (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr
    (by simpa only [Function.uncurry_def] using hH.integrable_norm_sq T)
/-- A strongly predictable vector process with integrable squared norm on every finite horizon is
`BrownianIntegrableVec`. -/
theorem BrownianIntegrableVec.of_isStronglyPredictable (hHp : IsStronglyPredictable ℱ H)
    (hHint : ∀ T : ℝ≥0, Integrable (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ ^ 2) ((timeMeasure T).prod P)) :
    BrownianIntegrableVec ℱ P H := fun i ↦ by
  have hpi : IsStronglyPredictable ℱ (fun t ω ↦ H t ω i) := (sm_euc_iff.mp hHp) i
  refine ⟨hpi, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact (memLp_two_iff_integrable_sq (hpi.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr
    ((hHint T).mono' ((hpi.mono ℱ.predictable_le_prod).pow 2).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Function.uncurry_def, ← sq_abs (H p.1 p.2 i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (H p.1 p.2) i) 2))
/-- A strongly adapted, continuous vector process with finite `L²` norm on every finite horizon is
`BrownianIntegrableVec`. -/
theorem BrownianIntegrableVec.of_continuous_adapted_memLp (hH_sa : StronglyAdapted ℱ H)
    (hH_cont : ∀ ω, Continuous (fun t ↦ H t ω))
    (hHint : ∀ T : ℝ≥0, Integrable (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ ^ 2) ((timeMeasure T).prod P)) :
    BrownianIntegrableVec ℱ P H :=
  .of_isStronglyPredictable (hH_sa.isStronglyPredictable_of_continuous hH_cont) hHint
/-- The zero vector process is `BrownianIntegrableVec`. -/
theorem BrownianIntegrableVec.zero :
    BrownianIntegrableVec (m := m) ℱ P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :=
  fun _ ↦ ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
/-- `BrownianIntegrableVec` is closed under addition. -/
theorem BrownianIntegrableVec.add (hH : BrownianIntegrableVec ℱ P H)
    (hK : BrownianIntegrableVec ℱ P K) : BrownianIntegrableVec ℱ P (fun t ω ↦ H t ω + K t ω) :=
  fun i ↦ by simpa [PiLp.add_apply] using (hH i).add (hK i)
/-- `BrownianIntegrableVec` is closed under subtraction. -/
theorem BrownianIntegrableVec.sub (hH : BrownianIntegrableVec ℱ P H)
    (hK : BrownianIntegrableVec ℱ P K) : BrownianIntegrableVec ℱ P (fun t ω ↦ H t ω - K t ω) :=
  fun i ↦ (hH i).sub (hK i)
/-- `BrownianIntegrableVec` is closed under scalar multiplication. -/
theorem BrownianIntegrableVec.const_smul (hH : BrownianIntegrableVec ℱ P H) (c : ℝ) :
    BrownianIntegrableVec ℱ P (fun t ω ↦ c • H t ω) :=
  fun i ↦ by simpa [PiLp.smul_apply, smul_eq_mul] using (hH i).const_mul c
/-- Truncating at an `ℱ`-stopping time preserves `BrownianIntegrableVec`. -/
theorem BrownianIntegrableVec.ite_le (hH : BrownianIntegrableVec ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    BrownianIntegrableVec ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  refine fun i ↦ ?_; rw [show (fun (t : ℝ≥0) ω ↦ (if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) i) =
    fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω i else 0 by ext; split_ifs <;> rfl]
  exact (hH i).ite_le hτ
/-- Product-a.e. replacement by a strongly predictable process preserves
`BrownianIntegrableVec`. -/
theorem BrownianIntegrableVec.congr (hH : BrownianIntegrableVec ℱ P H)
    (hKp : IsStronglyPredictable ℱ K)
    (heq : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure T).prod P] Function.uncurry K) :
    BrownianIntegrableVec ℱ P K := fun i ↦
  (hH i).congr ((sm_euc_iff.mp hKp) i) fun T ↦ by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact (heq T).mono fun p hp ↦ congrArg (fun v : Vec m ↦ v i) hp
/-- Coordinatewise vector-valued Brownian Itô integral on `EuclideanSpace ℝ (Fin m)`. -/
def itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ hW.itoIntegral (fun s ω' ↦ H s ω' i) t ω)
/-- Definitional unfolding of `itoIntegralVec`. -/
theorem itoIntegralVec_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    itoIntegralVec hW H = fun t ω ↦
      WithLp.toLp 2 (fun i : Fin m ↦ hW.itoIntegral (fun s ω' ↦ H s ω' i) t ω) := by rfl
/-- Evaluation of the `i`-th coordinate of `itoIntegralVec`. -/
@[simp] theorem itoIntegralVec_apply_coord (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) (i : Fin m) :
    itoIntegralVec hW H t ω i = hW.itoIntegral (fun s ω' ↦ H s ω' i) t ω := by rfl
/-- The vector Brownian Itô integral is strongly predictable. -/
theorem isStronglyPredictable_itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) :
    IsStronglyPredictable ℱ (itoIntegralVec hW H) :=
  sm_euc_iff.mpr fun i ↦ hW.isStronglyPredictable_itoIntegral hc (hH i)
/-- The vector Brownian Itô integral is strongly adapted. -/
theorem stronglyAdapted_itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) :
    StronglyAdapted ℱ (itoIntegralVec hW H) :=
  (isStronglyPredictable_itoIntegralVec hW hc hH).stronglyAdapted
/-- The vector Brownian Itô integral has `P`-almost surely continuous sample paths. -/
theorem ae_continuous_itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ itoIntegralVec hW H t ω) :=
  (ae_all_iff.mpr fun i ↦ hW.ae_continuous_itoIntegral hc (hH i)).mono fun _ hω ↦
    cont_euc_iff.mpr hω
/-- The vector Brownian Itô integral vanishes `P`-almost surely at time `0`. -/
theorem itoIntegralVec_zero_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) :
    itoIntegralVec hW H 0 =ᵐ[P] 0 :=
  (ae_all_iff.mpr fun i ↦ hW.itoIntegral_zero_ae_eq hc (hH i)).mono fun _ hω ↦
    by ext i; exact hω i
/-- Additivity of the vector Brownian Itô integral up to indistinguishability. -/
theorem itoIntegralVec_add_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrableVec ℱ P H) (hK : BrownianIntegrableVec ℱ P K) :
    itoIntegralVec hW (fun t ω ↦ H t ω + K t ω) ≡ᵐ[P]
      fun t ω ↦ itoIntegralVec hW H t ω + itoIntegralVec hW K t ω :=
  (ae_all_iff.mpr fun i ↦ hW.itoIntegral_add_indist hc (hH i) (hK i)).mono fun _ hω t ↦
    by ext i; exact hω i t
/-- Subtractivity of the vector Brownian Itô integral up to indistinguishability. -/
theorem itoIntegralVec_sub_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrableVec ℱ P H) (hK : BrownianIntegrableVec ℱ P K) :
    itoIntegralVec hW (fun t ω ↦ H t ω - K t ω) ≡ᵐ[P]
      fun t ω ↦ itoIntegralVec hW H t ω - itoIntegralVec hW K t ω :=
  (ae_all_iff.mpr fun i ↦ hW.itoIntegral_sub_indist hc (hH i) (hK i)).mono fun _ hω t ↦
    by ext i; exact hω i t
/-- Scalar linearity of the vector Brownian Itô integral up to indistinguishability. -/
theorem itoIntegralVec_const_smul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) (c : ℝ) :
    itoIntegralVec hW (fun t ω ↦ c • H t ω) ≡ᵐ[P] fun t ω ↦ c • itoIntegralVec hW H t ω :=
  (ae_all_iff.mpr fun i ↦ hW.itoIntegral_const_mul_indist hc (hH i) c).mono fun _ hω t ↦
    by ext i; simpa [PiLp.smul_apply, smul_eq_mul] using hω i t

/-- Stopping-time consistency of the vector Brownian Itô integral. -/
theorem stoppedProcess_itoIntegralVec_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (itoIntegralVec hW H) τ ≡ᵐ[P]
      itoIntegralVec hW (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  refine (ae_all_iff.mpr fun i ↦ hW.stoppedProcess_itoIntegral_indist hc (hH i) hτ).mono
    fun ω hω t ↦ ?_; ext i
  rw [show stoppedProcess (itoIntegralVec hW H) τ t ω i =
    stoppedProcess (hW.itoIntegral (fun s ω' ↦ H s ω' i)) τ t ω by
      simp only [stoppedProcess]; rfl, hω i t, itoIntegralVec_apply_coord]
  congr 1; ext s ω'; split_ifs <;> rfl

/-- **Vector Brownian Itô isometry** on `(timeMeasure t).prod P`. -/
theorem integral_norm_sq_itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) (t : ℝ≥0) :
    ∫ ω, ‖itoIntegralVec hW H t ω‖ ^ 2 ∂P = ∫ p, ‖H p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) := by
  simp_rw [norm_sq_euc, itoIntegralVec_apply_coord]
  rw [integral_finsetSum _ fun i _ ↦ (hW.memLp_itoIntegral hc (hH i) t).integrable_sq,
    integral_finsetSum _ fun i _ ↦
      (by simpa only [Function.uncurry_def] using ((hH i).memLp_timeMeasure t).integrable_sq :
        Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2 i) ^ 2) ((timeMeasure t).prod P))]
  exact Finset.sum_congr rfl fun i _ ↦ hW.integral_sq_itoIntegral hc (hH i) t

/-- The running supremum of `‖itoIntegralVec hW H‖` on `[0, T]` belongs to `L²(P)`. -/
theorem memLp_sSup_norm_itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ ‖itoIntegralVec hW H s ω‖) '' Set.Icc 0 T)) 2 P := by
  refine (memLp_finsetSum Finset.univ fun i _ ↦ hW.memLp_sSup_abs_itoIntegral hc (hH i) T).mono'
    (aestronglyMeasurable_runSup (stronglyAdapted_itoIntegralVec hW hc hH)
      (ae_continuous_itoIntegralVec hW hc hH) T) ?_
  filter_upwards [ae_continuous_itoIntegralVec hW hc hH,
    ae_all_iff.mpr fun i : Fin m ↦ hW.ae_continuous_itoIntegral hc (hH i)] with ω hcont hconti
  rw [Real.norm_of_nonneg (runSup_nonneg hcont T)]
  exact runSup_le fun s hs ↦ (norm_le_sum_abs_euc _).trans (Finset.sum_le_sum
    fun i _ ↦ le_csSup (isCompact_Icc.image (hconti i).abs).bddAbove ⟨s, hs, rfl⟩)

/-- **Vector Doob `L²` maximal inequality** (with sharp dimension-independent constant `4`). -/
theorem integral_sq_sSup_norm_itoIntegralVec_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun s ↦ ‖itoIntegralVec hW H s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      4 * ∫ p, ‖H p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  have hint_coord (i : Fin m) := (hW.memLp_sSup_abs_itoIntegral hc (hH i) T).integrable_sq
  have hpt : ∀ᵐ ω ∂P, (runSup (fun s ↦ itoIntegralVec hW H s ω) T) ^ 2 ≤ ∑ i : Fin m,
      (sSup ((fun s ↦ |hW.itoIntegral (fun r ω' ↦ H r ω' i) s ω|) '' Set.Icc 0 T)) ^ 2 := by
    filter_upwards [ae_continuous_itoIntegralVec hW hc hH,
      ae_all_iff.mpr fun i : Fin m ↦ hW.ae_continuous_itoIntegral hc (hH i)] with ω hcont hconti
    refine (pow_le_pow_left₀ (runSup_nonneg hcont T) (runSup_le fun s hs ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_; rw [norm_sq_euc]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image (hconti i).abs).bddAbove ⟨s, hs, rfl⟩) 2) 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∫ ω, (runSup (fun s ↦ itoIntegralVec hW H s ω) T) ^ 2 ∂P
      ≤ ∑ i : Fin m, ∫ ω, (sSup ((fun s ↦ |hW.itoIntegral (fun r ω' ↦ H r ω' i) s ω|) ''
          Set.Icc 0 T)) ^ 2 ∂P :=
        (integral_mono_ae (memLp_sSup_norm_itoIntegralVec hW hc hH T).integrable_sq
          (integrable_finsetSum _ fun i _ ↦ hint_coord i) hpt).trans_eq
          (integral_finsetSum _ fun i _ ↦ hint_coord i)
    _ ≤ ∑ i : Fin m, 4 * ∫ p, (H p.1 p.2 i) ^ 2 ∂((timeMeasure T).prod P) :=
        Finset.sum_le_sum fun i _ ↦ hW.integral_sq_sSup_abs_itoIntegral_le hc (hH i) T
    _ = 4 * ∫ p, ‖H p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
        simp_rw [norm_sq_euc]; rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦
          (by simpa only [Function.uncurry_def] using ((hH i).memLp_timeMeasure T).integrable_sq)]

/-- The running supremum of a stopped vector Brownian Itô integral on `[0, T]` is in `L²(P)`. -/
theorem memLp_sSup_norm_stopped_itoIntegralVec (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    MemLp (fun ω ↦
      sSup ((fun s ↦ ‖stoppedProcess (itoIntegralVec hW H) τ s ω‖) '' Set.Icc 0 T)) 2 P := by
  classical
  refine (memLp_sSup_norm_itoIntegralVec hW hc (hH.ite_le hτ) T).ae_eq ?_
  filter_upwards [stoppedProcess_itoIntegralVec_indist hW hc hH hτ] with ω hω
  congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [hω s]

/-- **Stopped vector Doob `L²` maximal inequality** for any `ℱ`-stopping time `τ`. -/
theorem integral_sq_sSup_norm_stopped_itoIntegralVec_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrableVec ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun s ↦ ‖stoppedProcess (itoIntegralVec hW H) τ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      4 * ∫ p, (if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then ‖H p.1 p.2‖ ^ 2 else 0)
        ∂((timeMeasure T).prod P) := by
  classical
  have heq : (fun ω ↦ (runSup (fun s ↦ stoppedProcess (itoIntegralVec hW H) τ s ω) T) ^ 2) =ᵐ[P]
      fun ω ↦ (runSup (fun s ↦ itoIntegralVec hW
        (fun (t : ℝ≥0) ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H t ω' else 0) s ω) T) ^ 2 := by
    filter_upwards [stoppedProcess_itoIntegralVec_indist hW hc hH hτ] with ω hω
    simp_rw [hω]
  rw [integral_congr_ae heq]
  refine (integral_sq_sSup_norm_itoIntegralVec_le hW hc (hH.ite_le hτ) T).trans_eq ?_
  congr 2; ext p; split_ifs <;> simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]

end VectorIto

/-! ### Part 3: Strong Itô SDE Solutions and Global Picard–Bielecki Well-Posedness -/

section GlobalLipschitzPicard

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private structure GoodProc (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : Proc Ω m) : Prop where
  sa : StronglyAdapted ℱ X
  cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  lp : ∀ T : ℝ≥0, MemLp (fun ω ↦ runSup (fun s ↦ X s ω) T) 2 P

private lemma goodProc_zero : GoodProc (m := m) ℱ P (0 : Proc Ω m) :=
  ⟨fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const, fun T ↦ by
    rw [show (fun ω : Ω ↦ runSup (fun s ↦ (0 : Proc Ω m) s ω) T) = 0 from funext fun _ ↦ by
      simp [runSup, Set.Nonempty.image_const
        (⟨0, le_rfl, zero_le⟩ : (Set.Icc (0 : ℝ≥0) T).Nonempty)]]
    exact MemLp.zero⟩
private lemma isStronglyPredictable_sub {X Y : Proc Ω m}
    (hX : IsStronglyPredictable ℱ X) (hY : IsStronglyPredictable ℱ Y) :
    IsStronglyPredictable ℱ (fun t ω ↦ X t ω - Y t ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact StronglyMeasurable.sub hX hY
private lemma sq_intervalIntegral_le {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · set c : ℝ := (∫ s in (0 : ℝ)..t, f s) / t
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - c) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    rw [show (fun s ↦ (f s - c) ^ 2) = fun s ↦ f s ^ 2 - (2 * c) * f s + c ^ 2 by ext; ring,
      intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
    have hct : c * t = ∫ s in (0 : ℝ)..t, f s := div_mul_cancel₀ _ ht_pos.ne'
    nlinarith [mul_le_mul_of_nonneg_left hnn ht_pos.le, show t * (c ^ 2 * t) = (c * t) ^ 2 by ring]
private lemma continuous_of_lipschitz {f : Vec m → Vec m} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) : Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩; rw [dist_eq_norm] at hy ⊢
  have h3 := (mul_lt_mul_of_pos_left hy (by positivity : 0 < L + 1)).trans_eq
    (mul_div_cancel₀ _ (by positivity))
  exact (hf y x).trans_lt (lt_of_le_of_lt (by nlinarith [norm_nonneg (y - x)]) h3)
private lemma isStronglyPredictable_comp_lipschitz {f : ℝ≥0 → Ω → Vec m → Vec m} {L : ℝ}
    (hL : 0 ≤ L) (hf_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ f t ω x))
    (hf_lip : ∀ t ω x y, ‖f t ω x - f t ω y‖ ≤ L * ‖x - y‖) {Y : Proc Ω m}
    (hY : IsStronglyPredictable ℱ Y) : IsStronglyPredictable ℱ (fun t ω ↦ f t ω (Y t ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n (p : ℝ≥0 × Ω) ↦ f p.1 p.2 (hY.approx n p)) (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun p ↦
      ((continuous_of_lipschitz hL (hf_lip p.1 p.2)).tendsto _).comp (hY.tendsto_approx p))
  rw [show (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (hY.approx n p)) = ∑ x ∈ (hY.approx n).range,
      Set.indicator ((hY.approx n) ⁻¹' {x}) (fun q : ℝ≥0 × Ω ↦ f q.1 q.2 x) from funext fun p ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single (hY.approx n p)]
    · simp
    · intro x _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
    · intro hnot; exact absurd ((hY.approx n).mem_range_self p) hnot]
  exact Finset.stronglyMeasurable_sum _ fun x _ ↦
    (hf_pred x).indicator ((hY.approx n).measurableSet_fiber x)
private lemma isStronglyPredictable_intervalIntegral_vec {F : Proc Ω m}
    (hF : IsStronglyPredictable ℱ F) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), F s.toNNReal ω) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hL_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∫⁻ s in Set.Iic t, ‖F s ω‖ₑ ∂nnvolume) :=
    IsProgressive.isStronglyPredictable_setLIntegral_Iic
      (fun t ↦ by let : MeasurableSpace Ω := ℱ t; exact (hF.isStronglyProgressive t).eNorm) nnvolume
  have hvec_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∫ s in Set.Ioc 0 t, F s ω i ∂nnvolume)) :=
    sm_euc_iff.mpr fun i ↦ isStronglyPredictable_integral_Ioc
      (show IsStronglyPredictable ℱ (fun t ω ↦ F t ω i) from (sm_euc_iff.mp hF) i)
  have heq : (fun p : ℝ≥0 × Ω ↦ ∫ s in (0 : ℝ)..(p.1 : ℝ), F s.toNNReal p.2) =
      fun p ↦ if (∫⁻ s in Set.Iic p.1, ‖F s p.2‖ₑ ∂nnvolume) < ∞ then
        WithLp.toLp 2 (fun i : Fin m ↦ ∫ s in Set.Ioc 0 p.1, F s p.2 i ∂nnvolume) else 0 := by
    funext ⟨t, ω⟩
    rw [← integral_timeMeasure t (fun s ↦ F s ω), timeMeasure_def,
      ← nnvolume_def]
    have hsm : StronglyMeasurable (fun s ↦ F s ω) :=
      (hF.mono ℱ.predictable_le_prod).comp_measurable (measurable_id.prodMk measurable_const)
    have hIoc_eq : nnvolume.restrict (Set.Ioc 0 t) = nnvolume.restrict (Set.Iic t) :=
      Measure.restrict_congr_set <| ae_iff.mpr <| measure_mono_null (t := {0}) (fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        by_contra hx0; exact hx ⟨fun h ↦ h.2, fun h ↦ ⟨pos_iff_ne_zero.mpr hx0, h⟩⟩)
        (measure_singleton 0)
    have hint_iff : Integrable (fun s ↦ F s ω) (nnvolume.restrict (Set.Ioc 0 t)) ↔
        ∫⁻ s in Set.Iic t, ‖F s ω‖ₑ ∂nnvolume < ∞ := by
      rw [hIoc_eq]; exact ⟨fun h ↦ hasFiniteIntegral_iff_eNorm.mp h.2,
        fun h ↦ ⟨hsm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr h⟩⟩
    split_ifs with hfin
    · ext i; exact ((EuclideanSpace.proj i).integral_comp_comm (hint_iff.mpr hfin)).symm
    · exact integral_undef (fun hi ↦ hfin (hint_iff.mp hi))
  change StronglyMeasurable[ℱ.predictable]
    (fun p : ℝ≥0 × Ω ↦ ∫ s in (0 : ℝ)..(p.1 : ℝ), F s.toNNReal p.2)
  rw [heq]; exact hvec_pred.ite (measurableSet_lt hL_pred.measurable measurable_const)
    stronglyMeasurable_zero

private lemma memLp_runSup_sub {X Y : Proc Ω m}
    (hX : GoodProc ℱ P X) (hY : GoodProc ℱ P Y) (T : ℝ≥0) :
    MemLp (fun ω ↦ runSup (fun s ↦ X s ω - Y s ω) T) 2 P := by
  refine ((hX.lp T).add (hY.lp T)).mono' (aestronglyMeasurable_runSup
    (fun t ↦ (hX.sa t).sub (hY.sa t)) ((hX.cont.and hY.cont).mono fun _ ⟨hx, hy⟩ ↦ hx.sub hy) T) ?_
  filter_upwards [hX.cont, hY.cont] with ω hx hy
  rw [Real.norm_of_nonneg (runSup_nonneg (f := fun s ↦ X s ω - Y s ω) (hx.sub hy) T)]
  exact runSup_le fun s hs ↦
    (norm_sub_le _ _).trans (add_le_add (norm_le_runSup hx hs) (norm_le_runSup hy hs))

private lemma integrable_norm_sq_sub_prod {X Y : Proc Ω m}
    (hX : GoodProc ℱ P X) (hY : GoodProc ℱ P Y) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2 - Y p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
  have hXY_cont := (hX.cont.and hY.cont).mono fun _ ⟨hx, hy⟩ ↦ hx.sub hy
  have hXY_sa : StronglyAdapted ℱ (fun t ω ↦ X t ω - Y t ω) := fun t ↦ (hX.sa t).sub (hY.sa t)
  obtain ⟨Z', hZ'_pred, hZ'_ind⟩ :=
    hXY_sa.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hXY_cont.mono fun _ hω ↦ hω.isLeftContinuous)
  have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Y p.1 p.2)
      ((timeMeasure T).prod P) :=
    (hZ'_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr
      (((Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).ae hZ'_ind).mono
        fun p hp ↦ hp p.1)
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ (runSup (fun s ↦ X s p.2 - Y s p.2) T) ^ 2)
      ((timeMeasure T).prod P) :=
    ((integrable_const (1 : ℝ)).mul_prod
      (memLp_runSup_sub hX hY T).integrable_sq).congr (.of_forall fun _ ↦ one_mul _)
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  have hIcc : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Icc 0 T := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ ⟨zero_le, hs.2⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae hIcc,
    (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).ae hXY_cont] with p hp hcp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_runSup hcp hp) 2

private lemma monotoneOn_integral_sq_runSup_sub {X Y : Proc Ω m}
    (hX : GoodProc ℱ P X) (hY : GoodProc ℱ P Y) (T : ℝ≥0) :
    MonotoneOn (fun r : ℝ ↦ ∫ ω, (runSup (fun s ↦ X s ω - Y s ω) r.toNNReal) ^ 2 ∂P)
      (Set.Icc 0 (T : ℝ)) := fun r₁ _ r₂ _ hr ↦ by
  refine integral_mono_ae (memLp_runSup_sub hX hY r₁.toNNReal).integrable_sq
    (memLp_runSup_sub hX hY r₂.toNNReal).integrable_sq ?_
  filter_upwards [hX.cont, hY.cont] with ω hx hy
  exact pow_le_pow_left₀ (runSup_nonneg (f := fun s ↦ X s ω - Y s ω) (hx.sub hy) _)
    (csSup_le_csSup (isCompact_Icc.image (hx.sub hy).norm).bddAbove
      ⟨‖X 0 ω - Y 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal hr)))) 2

private lemma intervalIntegrable_toNNReal_of_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} {t : ℝ≥0} (hf : Integrable f (timeMeasure t)) :
    IntervalIntegrable (fun r : ℝ ↦ f r.toNNReal) volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg, IntegrableOn,
    ← map_coe_timeMeasure t, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simpa only [Function.comp_def, Real.toNNReal_coe] using hf

private lemma integral_sq_runSup_sdeDiff_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → Vec m → Vec m} {A : Proc Ω m} {X₀ : Ω → Vec m} {L_b L_σ : ℝ} (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t ω x y, ‖b t ω x - b t ω y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ω x y, ‖σ t ω x - σ t ω y‖ ≤ L_σ * ‖x - y‖) {X Y X' Y' : Proc Ω m}
    (hX : GoodProc ℱ P X) (hY : GoodProc ℱ P Y) (hX' : GoodProc ℱ P X') (hY' : GoodProc ℱ P Y')
    (hσX : BrownianIntegrableVec ℱ P (fun t ω ↦ σ t ω (X t ω)))
    (hσY : BrownianIntegrableVec ℱ P (fun t ω ↦ σ t ω (Y t ω)))
    (hbX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω (X s.toNNReal ω)) volume 0 (t : ℝ))
    (hbY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω (Y s.toNNReal ω)) volume 0 (t : ℝ))
    (hX'_eq : X' ≡ᵐ[P] fun t ω ↦ X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (X s.toNNReal ω)) +
      (A t ω - A 0 ω) + itoIntegralVec hW (fun s ω ↦ σ s ω (X s ω)) t ω)
    (hY'_eq : Y' ≡ᵐ[P] fun t ω ↦ X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (Y s.toNNReal ω)) +
      (A t ω - A 0 ω) + itoIntegralVec hW (fun s ω ↦ σ s ω (Y s ω)) t ω)
    {T t : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, (runSup (fun s ↦ X' s ω - Y' s ω) t) ^ 2 ∂P ≤
      (2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2) * ∫ r in (0 : ℝ)..(t : ℝ),
        ∫ ω, (runSup (fun s ↦ X s ω - Y s ω) r.toNNReal) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Δσ : Proc Ω m := fun s ω ↦ σ s ω (X s ω) - σ s ω (Y s ω)
  have hΔσ := hσX.sub hσY
  let M : Proc Ω m := itoIntegralVec hW Δσ
  have hint_prod := integrable_norm_sq_sub_prod hX hY t
  have hdrift_int : Integrable
      (fun ω ↦ ∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2) P := by
    simpa only [integral_timeMeasure] using hint_prod.integral_prod_right
  have hM_int : Integrable (fun ω ↦ (runSup (fun s ↦ M s ω) t) ^ 2) P :=
    (memLp_sSup_norm_itoIntegralVec hW hWc hΔσ t).integrable_sq
  have hpt : ∀ᵐ ω ∂P, (runSup (fun s ↦ X' s ω - Y' s ω) t) ^ 2 ≤
      (2 * L_b ^ 2 * (T : ℝ)) * (∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2) +
        2 * (runSup (fun s ↦ M s ω) t) ^ 2 := by
    filter_upwards [hX.cont, hY.cont, hX'.cont, hY'.cont, hbX, hbY, hX'_eq, hY'_eq,
      itoIntegralVec_sub_indist hW hWc hσX hσY, ae_continuous_itoIntegralVec hW hWc hΔσ] with
      ω hcX hcY hcX' hcY' hbiX hbiY heqX' heqY' hMsub hcM
    have hi_nn : 0 ≤ ∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2 :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
    have hcont_xy : Continuous (fun r : ℝ ↦ ‖X r.toNNReal ω - Y r.toNNReal ω‖) :=
      ((hcX.sub hcY).norm).comp continuous_real_toNNReal
    have hcs := sq_intervalIntegral_le t.coe_nonneg (hcont_xy.intervalIntegrable (μ := volume) 0 t)
      ((hcont_xy.pow 2).intervalIntegrable (μ := volume) 0 t)
    refine (pow_le_pow_left₀ (runSup_nonneg (f := fun s ↦ X' s ω - Y' s ω) (hcX'.sub hcY') t)
      (runSup_le fun s hs ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
      set D_s := ∫ r in (0 : ℝ)..(s : ℝ),
        (b r.toNNReal ω (X r.toNNReal ω) - b r.toNNReal ω (Y r.toNNReal ω))
      have hdiff : X' s ω - Y' s ω = D_s + M s ω := by
        dsimp only [M, Δσ, D_s]
        rw [heqX' s, heqY' s, hMsub s, intervalIntegral.integral_sub (hbiX s) (hbiY s)]; abel
      have hnorm_drift : ‖D_s‖ ≤
          L_b * ∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun r : ℝ ↦ b r.toNNReal ω (X r.toNNReal ω) - b r.toNNReal ω (Y r.toNNReal ω))
          s.coe_nonneg
        have h2 : ∫ r in (0 : ℝ)..(s : ℝ),
              ‖b r.toNNReal ω (X r.toNNReal ω) - b r.toNNReal ω (Y r.toNNReal ω)‖ ≤
            L_b * ∫ r in (0 : ℝ)..(s : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on s.coe_nonneg ((hbiX s).sub (hbiY s)).norm
            ((continuous_const.mul hcont_xy).intervalIntegrable (μ := volume) 0 s)
            fun r _ ↦ hb_lip r.toNNReal ω _ _
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hcont_xy.intervalIntegrable (μ := volume) 0 s)
          (hcont_xy.intervalIntegrable (μ := volume) s t)
        have hrest : 0 ≤ ∫ r in (s : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ :=
          intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hs.2) fun _ _ ↦ norm_nonneg _
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hLb))
      have hdrift_sq : ‖D_s‖ ^ 2 ≤
          L_b ^ 2 * (T : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_drift 2; rw [mul_pow] at h1
        linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg L_b), mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr htT) hi_nn) (sq_nonneg L_b)]
      have hM_sq : ‖M s ω‖ ^ 2 ≤ (runSup (fun r ↦ M r ω) t) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_runSup hcM hs) 2
      have htri : ‖X' s ω - Y' s ω‖ ≤ ‖D_s‖ + ‖M s ω‖ := hdiff ▸ norm_add_le _ _
      nlinarith [norm_nonneg (X' s ω - Y' s ω), norm_nonneg D_s, norm_nonneg (M s ω),
        sq_nonneg (‖D_s‖ - ‖M s ω‖)]) 2).trans_eq
      (Real.sq_sqrt (by have : (0 : ℝ) ≤ T := T.coe_nonneg; positivity))
  have hdoob : ∫ ω, (runSup (fun s ↦ M s ω) t) ^ 2 ∂P ≤
      4 * L_σ ^ 2 * ∫ p, ‖X p.1 p.2 - Y p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) := by
    refine (integral_sq_sSup_norm_itoIntegralVec_le hW hWc hΔσ t).trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num); rw [← integral_const_mul]
    exact integral_mono (hΔσ.integrable_norm_sq t) (hint_prod.const_mul (L_σ ^ 2)) fun p ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hσ_lip p.1 p.2 _ _) 2).trans_eq (mul_pow _ _ _)
  have hfubini_drift : ∫ ω, (∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2) ∂P =
      ∫ p, ‖X p.1 p.2 - Y p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) := by
    rw [show (fun ω ↦ ∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2) =
      fun ω ↦ ∫ s, ‖X s ω - Y s ω‖ ^ 2 ∂(timeMeasure t) from funext fun ω ↦
      (integral_timeMeasure t (fun s ↦ ‖X s ω - Y s ω‖ ^ 2)).symm]
    exact (integral_prod_symm _ hint_prod).symm
  have hfubini_prod : ∫ p, ‖X p.1 p.2 - Y p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) ≤
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ ω, (runSup (fun s ↦ X s ω - Y s ω) r.toNNReal) ^ 2 ∂P := by
    rw [integral_prod _ hint_prod, integral_timeMeasure]
    refine intervalIntegral.integral_mono_on t.coe_nonneg
      (intervalIntegrable_toNNReal_of_integrable hint_prod.integral_prod_left)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
        ((monotoneOn_integral_sq_runSup_sub hX hY t).integrableOn_isCompact isCompact_Icc))
      fun r _ ↦ ?_
    have hD_lp := memLp_runSup_sub hX hY r.toNNReal
    have hle_ae : ∀ᵐ ω ∂P, ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2 ≤
        (runSup (fun s ↦ X s ω - Y s ω) r.toNNReal) ^ 2 :=
      (hX.cont.and hY.cont).mono fun _ ⟨hx, hy⟩ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_runSup (hx.sub hy) ⟨zero_le, le_rfl⟩) 2
    exact integral_mono_ae (hD_lp.integrable_sq.mono'
      ((((hX.sa r.toNNReal).sub (hY.sa r.toNNReal)).mono (ℱ.le _)).norm.pow 2).aestronglyMeasurable
      (hle_ae.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
      hD_lp.integrable_sq hle_ae
  have hmono_int : ∫ ω, (runSup (fun s ↦ X' s ω - Y' s ω) t) ^ 2 ∂P ≤
      (2 * L_b ^ 2 * (T : ℝ)) * (∫ p, ‖X p.1 p.2 - Y p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P)) +
        2 * ∫ ω, (runSup (fun s ↦ M s ω) t) ^ 2 ∂P :=
    (integral_mono_ae (memLp_runSup_sub hX' hY' t).integrable_sq
      ((hdrift_int.const_mul _).add (hM_int.const_mul 2)) hpt).trans_eq (by
        change ∫ ω, ((2 * L_b ^ 2 * (T : ℝ)) *
          (∫ r in (0 : ℝ)..(t : ℝ), ‖X r.toNNReal ω - Y r.toNNReal ω‖ ^ 2) +
            2 * (runSup (fun s ↦ M s ω) t) ^ 2) ∂P = _
        rw [integral_add (hdrift_int.const_mul _) (hM_int.const_mul 2), integral_const_mul,
          integral_const_mul, hfubini_drift])
  exact (show ∫ ω, (runSup (fun s ↦ X' s ω - Y' s ω) t) ^ 2 ∂P ≤
      (2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2) *
        ∫ p, ‖X p.1 p.2 - Y p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) by linarith).trans
    (mul_le_mul_of_nonneg_left hfubini_prod (by have : (0 : ℝ) ≤ T := T.coe_nonneg; positivity))

/-- **Strong solution predicate for a vector Itô stochastic differential equation**:
`X t = X₀ + ∫_0^t b(s, X_s) ds + (A_t - A_0) + ∫_0^t σ(s, X_s) dW_s`. -/
def SolvesItoSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
  (∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P) ∧
  BrownianIntegrableVec ℱ P (fun t ω ↦ σ t ω (X t ω)) ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
  (X ≡ᵐ[P] fun t ω ↦ X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (X s.toNNReal ω)) +
    (A t ω - A 0 ω) + itoIntegralVec hW (fun s ω ↦ σ s ω (X s ω)) t ω)

/-- Definitional unfolding of `SolvesItoSDE`. -/
theorem solvesItoSDE_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (X₀ : Ω → EuclideanSpace ℝ (Fin m)) :
    SolvesItoSDE hW b σ A X₀ = fun X ↦
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P) ∧
      BrownianIntegrableVec ℱ P (fun t ω ↦ σ t ω (X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
      (X ≡ᵐ[P] fun t ω ↦ X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (X s.toNNReal ω)) +
        (A t ω - A 0 ω) + itoIntegralVec hW (fun s ω ↦ σ s ω (X s ω)) t ω) := by rfl

/-- Componentwise characterization of `SolvesItoSDE`. -/
theorem solvesItoSDE_iff {hW : IsFilteredPreBrownianReal ℱ W P}
    {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} :
    SolvesItoSDE hW b σ A X₀ X ↔
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P) ∧
      BrownianIntegrableVec ℱ P (fun t ω ↦ σ t ω (X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
      (X ≡ᵐ[P] fun t ω ↦ X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (X s.toNNReal ω)) +
        (A t ω - A 0 ω) + itoIntegralVec hW (fun s ω ↦ σ s ω (X s ω)) t ω) := by rfl

private lemma indist_of_forall_integral_sq_runSup_zero {X Y : Proc Ω m}
    (hX : GoodProc ℱ P X) (hY : GoodProc ℱ P Y)
    (h0 : ∀ N : ℕ, ∫ ω, (runSup (fun s ↦ X s ω - Y s ω) N) ^ 2 ∂P = 0) : X ≡ᵐ[P] Y := by
  have hzero_on (N : ℕ) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) (N : ℝ≥0), X s ω = Y s ω := by
    have hD0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (memLp_runSup_sub hX hY N).integrable_sq).mp (h0 N)
    filter_upwards [hD0, hX.cont, hY.cont] with ω hω hx hy s hs
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      ((sq_eq_zero_iff.mp hω) ▸ norm_le_runSup (hx.sub hy) hs))
  filter_upwards [ae_all_iff.mpr hzero_on] with ω hω s
  exact hω ⌈(s : ℝ)⌉₊ s ⟨zero_le, by exact_mod_cast Nat.le_ceil (s : ℝ)⟩

/-- **Pathwise uniqueness for globally Lipschitz Itô SDEs**: any two strong solutions with the
same initial condition `X₀` and forcing `A` are `P`-indistinguishable. -/
theorem indist_of_solvesItoSDE_of_lipschitz
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {L_b L_σ : ℝ} (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t ω x y, ‖b t ω x - b t ω y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ω x y, ‖σ t ω x - σ t ω y‖ ≤ L_σ * ‖x - y‖)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : SolvesItoSDE hW b σ A X₀ X) (hY : SolvesItoSDE hW b σ A X₀ Y) : X ≡ᵐ[P] Y := by
  rcases hX with ⟨hX_sa, hX_cont, hX_lp, hσX, hbX, hX_eq⟩
  rcases hY with ⟨hY_sa, hY_cont, hY_lp, hσY, hbY, hY_eq⟩
  let gX : GoodProc ℱ P X := ⟨hX_sa, hX_cont, hX_lp⟩
  let gY : GoodProc ℱ P Y := ⟨hY_sa, hY_cont, hY_lp⟩
  refine indist_of_forall_integral_sq_runSup_zero gX gY fun N ↦ le_antisymm ?_
    (integral_nonneg fun _ ↦ sq_nonneg _)
  let T : ℝ≥0 := (N : ℝ≥0)
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      ∫ ω, (runSup (fun s ↦ X s ω - Y s ω) r.toNNReal) ^ 2 ∂P ≤
        0 + (2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2) * ∫ s in (0 : ℝ)..r,
          ∫ ω, (runSup (fun u ↦ X u ω - Y u ω) s.toNNReal) ^ 2 ∂P := fun r hr ↦ by
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
    simpa only [zero_add, hcoe] using integral_sq_runSup_sdeDiff_le hW hWc hLb hb_lip hσ_lip
      gX gY gX gY hσX hσY hbX hbY hX_eq hY_eq (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  simpa only [Real.toNNReal_coe, zero_mul, sub_zero] using
    TauCeti.le_mul_exp_of_le_add_mul_integral
      ((monotoneOn_integral_sq_runSup_sub gX gY T).integrableOn_isCompact isCompact_Icc)
      (by have : (0 : ℝ) ≤ T := T.coe_nonneg; positivity :
        0 ≤ 2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2)
      (ae_restrict_of_forall_mem measurableSet_Icc hgron)
      ⟨T.coe_nonneg, le_rfl⟩ (hgron (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)

private lemma continuous_intervalIntegral_toNNReal {f : ℝ≥0 → Vec m}
    (hf : ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ ↦ f s.toNNReal) volume 0 (t : ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal) := by
  refine (intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0).comp NNReal.continuous_coe
  let M : ℝ := max (|a|) (|b|)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hneg : IntervalIntegrable (fun s : ℝ ↦ f s.toNNReal) volume (-M) 0 :=
    (intervalIntegrable_const (c := f 0)).congr fun s hs ↦ by
      rw [Set.uIoc_of_le (neg_nonpos.mpr hM0)] at hs; simp [Real.toNNReal_of_nonpos hs.2]
  refine (hneg.trans (by simpa only [Real.coe_toNNReal M hM0] using hf M.toNNReal)).mono_set
    (Set.uIcc_subset_uIcc ?_ ?_) <;> rw [Set.uIcc_of_le (by linarith)]
  · exact ⟨by linarith [neg_abs_le a, le_max_left (|a|) (|b|)],
      (le_abs_self a).trans (le_max_left _ _)⟩
  · exact ⟨by linarith [neg_abs_le b, le_max_right (|a|) (|b|)],
      (le_abs_self b).trans (le_max_right _ _)⟩

private lemma picard_integrable_comp {f : ℝ≥0 → Ω → Vec m → Vec m}
    {L : ℝ} (hL : 0 ≤ L) (hf_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ f t ω x))
    (hf_lip : ∀ t ω x y, ‖f t ω x - f t ω y‖ ≤ L * ‖x - y‖)
    (hf₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖f p.1 p.2 0‖) 2 ((timeMeasure T).prod P))
    {Y : Proc Ω m} (hYp : IsStronglyPredictable ℱ Y) (hYg : GoodProc ℱ P Y) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖f p.1 p.2 (Y p.1 p.2)‖ ^ 2) ((timeMeasure T).prod P) := by
  have hfp := isStronglyPredictable_comp_lipschitz hL hf_pred hf_lip hYp
  have hY_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    simpa only [Pi.zero_apply, sub_zero] using integrable_norm_sq_sub_prod hYg goodProc_zero T
  refine (((hf₀_lp T).integrable_sq.const_mul 2).add (hY_sq.const_mul (2 * L ^ 2))).mono'
    ((hfp.mono ℱ.predictable_le_prod).norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  have htri : ‖f p.1 p.2 (Y p.1 p.2)‖ ≤ ‖f p.1 p.2 0‖ + L * ‖Y p.1 p.2‖ := by
    have h1 := norm_add_le (f p.1 p.2 (Y p.1 p.2) - f p.1 p.2 0) (f p.1 p.2 0)
    have h2 := hf_lip p.1 p.2 (Y p.1 p.2) 0; rw [sub_add_cancel] at h1; rw [sub_zero] at h2
    linarith
  nlinarith [norm_nonneg (f p.1 p.2 (Y p.1 p.2)), norm_nonneg (f p.1 p.2 0),
    norm_nonneg (Y p.1 p.2), sq_nonneg (‖f p.1 p.2 0‖ - L * ‖Y p.1 p.2‖)]

private lemma picard_ae_intervalIntegrable [IsProbabilityMeasure P] {F : Proc Ω m}
    (hFp : IsStronglyPredictable ℱ F)
    (hF_sq : ∀ T : ℝ≥0, Integrable (fun p : ℝ≥0 × Ω ↦ ‖F p.1 p.2‖ ^ 2) ((timeMeasure T).prod P)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ ↦ F s.toNNReal ω) volume 0 (t : ℝ) := by
  have hnat (N : ℕ) : ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s : ℝ ↦ F s.toNNReal ω) volume 0 (N : ℝ) := by
    have hnorm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖F p.1 p.2‖) ((timeMeasure N).prod P) :=
      ((integrable_const (1 : ℝ)).add (hF_sq N)).mono'
        (hFp.mono ℱ.predictable_le_prod).norm.aestronglyMeasurable (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; simp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖F p.1 p.2‖ - 1)])
    filter_upwards [hnorm.prod_left_ae] with ω hω
    have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦ F s ω) :=
      (hFp.mono ℱ.predictable_le_prod).comp_measurable (measurable_id.prodMk measurable_const)
    simpa only [NNReal.coe_natCast] using intervalIntegrable_toNNReal_of_integrable
      ((integrable_norm_iff hsm.aestronglyMeasurable).mp hω)
  filter_upwards [ae_all_iff.mpr hnat] with ω hω t
  exact (hω ⌈(t : ℝ)⌉₊).mono_set (Set.uIcc_subset_uIcc_left
    (Set.mem_uIcc_of_le t.coe_nonneg (Nat.le_ceil (t : ℝ))))

private lemma picard_step_good (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {b σ : ℝ≥0 → Ω → Vec m → Vec m}
    {base Y : Proc Ω m} (hbase_p : IsStronglyPredictable ℱ base) (hbase_g : GoodProc ℱ P base)
    (hb_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ b t ω x))
    (hσ_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x)) {L_b L_σ : ℝ} (hLb : 0 ≤ L_b)
    (hLσ : 0 ≤ L_σ) (hb_lip : ∀ t ω x y, ‖b t ω x - b t ω y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ω x y, ‖σ t ω x - σ t ω y‖ ≤ L_σ * ‖x - y‖)
    (hb₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2 0‖) 2 ((timeMeasure T).prod P))
    (hσ₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖σ p.1 p.2 0‖) 2 ((timeMeasure T).prod P))
    (hYp : IsStronglyPredictable ℱ Y) (hYg : GoodProc ℱ P Y) :
    let ΦY := fun t ω ↦ base t ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (Y s.toNNReal ω)) +
      itoIntegralVec hW (fun s ω ↦ σ s ω (Y s ω)) t ω
    IsStronglyPredictable ℱ ΦY ∧ GoodProc ℱ P ΦY ∧
      BrownianIntegrableVec ℱ P (fun t ω ↦ σ t ω (Y t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω (Y s.toNNReal ω)) volume 0 (t : ℝ)) := by
  dsimp only; have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbY_pred := isStronglyPredictable_comp_lipschitz hLb hb_pred hb_lip hYp
  have hbY_sq := picard_integrable_comp hLb hb_pred hb_lip hb₀_lp hYp hYg
  have hσY_bi := BrownianIntegrableVec.of_isStronglyPredictable
    (isStronglyPredictable_comp_lipschitz hLσ hσ_pred hσ_lip hYp)
    (picard_integrable_comp hLσ hσ_pred hσ_lip hσ₀_lp hYp hYg)
  have hbY_ii := picard_ae_intervalIntegrable hbY_pred hbY_sq
  have hΦ_pred := (hbase_p.add (isStronglyPredictable_intervalIntegral_vec hbY_pred)).add
    (isStronglyPredictable_itoIntegralVec hW hWc hσY_bi)
  have hΦ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ base t ω +
      (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (Y s.toNNReal ω)) +
        itoIntegralVec hW (fun s ω ↦ σ s ω (Y s ω)) t ω) :=
    (hbase_g.cont.and (hbY_ii.and (ae_continuous_itoIntegralVec hW hWc hσY_bi))).mono
      fun ω ⟨hcb, hbi, hcM⟩ ↦ (hcb.add
        (continuous_intervalIntegral_toNNReal (f := fun s ↦ b s ω (Y s ω)) hbi)).add hcM
  have hΦ_lp (T : ℝ≥0) : MemLp (fun ω ↦ runSup (fun s ↦ base s ω +
      (∫ r in (0 : ℝ)..(s : ℝ), b r.toNNReal ω (Y r.toNNReal ω)) +
        itoIntegralVec hW (fun r ω' ↦ σ r ω' (Y r ω')) s ω) T) 2 P := by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ∫ r in (0 : ℝ)..(T : ℝ), ‖b r.toNNReal ω (Y r.toNNReal ω)‖) P := by
      rw [show (fun ω ↦ ∫ r in (0 : ℝ)..(T : ℝ), ‖b r.toNNReal ω (Y r.toNNReal ω)‖) =
        fun ω ↦ ∫ s, ‖b s ω (Y s ω)‖ ∂(timeMeasure T) from funext fun ω ↦
        (integral_timeMeasure T (fun s ↦ ‖b s ω (Y s ω)‖)).symm]
      exact ((hbY_pred.mono ℱ.predictable_le_prod).norm.integral_prod_left).aestronglyMeasurable
    have hdrift_lp : MemLp
        (fun ω ↦ ∫ r in (0 : ℝ)..(T : ℝ), ‖b r.toNNReal ω (Y r.toNNReal ω)‖) 2 P :=
      (memLp_two_iff_integrable_sq hmeas).mpr <| (show Integrable
          (fun ω ↦ (T : ℝ) * ∫ r in (0 : ℝ)..(T : ℝ),
            ‖b r.toNNReal ω (Y r.toNNReal ω)‖ ^ 2) P by
          simpa only [integral_timeMeasure] using
            (hbY_sq T).integral_prod_right.const_mul (T : ℝ)).mono' (hmeas.pow 2) <| by
        filter_upwards [hbY_ii, (hbY_sq T).prod_left_ae] with ω hbi hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_intervalIntegral_le T.coe_nonneg (hbi T).norm
          (intervalIntegrable_toNNReal_of_integrable hω)
    refine (((hbase_g.lp T).add hdrift_lp).add
      (memLp_sSup_norm_itoIntegralVec hW hWc hσY_bi T)).mono'
      (aestronglyMeasurable_runSup hΦ_pred.stronglyAdapted hΦ_cont T) ?_
    filter_upwards [hΦ_cont, hbase_g.cont, hbY_ii, ae_continuous_itoIntegralVec hW hWc hσY_bi]
      with ω hcΦ hcb hbi hcM
    rw [Real.norm_of_nonneg (runSup_nonneg hcΦ T)]; refine runSup_le fun s hs ↦ ?_
    have hb_le : ‖∫ r in (0 : ℝ)..(s : ℝ), b r.toNNReal ω (Y r.toNNReal ω)‖ ≤
        ∫ r in (0 : ℝ)..(T : ℝ), ‖b r.toNNReal ω (Y r.toNNReal ω)‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun r : ℝ ↦ b r.toNNReal ω (Y r.toNNReal ω)) s.coe_nonneg
      have hrest : 0 ≤ ∫ r in (s : ℝ)..(T : ℝ), ‖b r.toNNReal ω (Y r.toNNReal ω)‖ :=
        intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hs.2) fun _ _ ↦ norm_nonneg _
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hbi s).norm
        ((hbi T).norm.mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc_of_le s.coe_nonneg (NNReal.coe_le_coe.mpr hs.2))))
      linarith
    have h1 := norm_le_runSup hcb hs; have h2 := norm_le_runSup hcM hs; simp only [Pi.add_apply]
    linarith [norm_add_le (base s ω + ∫ r in (0 : ℝ)..(s : ℝ), b r.toNNReal ω (Y r.toNNReal ω))
      (itoIntegralVec hW (fun r ω' ↦ σ r ω' (Y r ω')) s ω),
      norm_add_le (base s ω) (∫ r in (0 : ℝ)..(s : ℝ), b r.toNNReal ω (Y r.toNNReal ω))]
  exact ⟨hΦ_pred, ⟨hΦ_pred.stronglyAdapted, hΦ_cont, hΦ_lp⟩, hσY_bi, hbY_ii⟩

private lemma tendsto_tsum_tail {d : ℕ → ℝ} (hd : Summable d) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, d (n + k)) atTop (𝓝 0) := by
  have heq (n : ℕ) : (∑' k : ℕ, d (n + k)) = (∑' k : ℕ, d k) - ∑ k ∈ Finset.range n, d k := by
    simpa only [add_comm] using eq_sub_of_add_eq' (Summable.sum_add_tsum_nat_add n hd)
  simp_rw [heq]; simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' k, d k)).sub hd.hasSum.tendsto_sum_nat

private lemma picard_ae_summable_of_factorial [IsProbabilityMeasure P] {picard : ℕ → Proc Ω m}
    (hgood : ∀ k, GoodProc ℱ P (picard k)) {T : ℝ≥0} {C₀ r : ℝ} (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r)
    (hfac : ∀ k : ℕ, ∫ ω, (runSup (fun s ↦ picard (k + 1) s ω - picard k s ω) T) ^ 2 ∂P ≤
        C₀ * r ^ k / (k.factorial : ℝ)) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ runSup (fun s ↦ picard (k + 1) s ω - picard k s ω) T) := by
  set D : ℕ → Ω → ℝ := fun k ω ↦ runSup (fun s ↦ picard (k + 1) s ω - picard k s ω) T
  let E : ℕ → Set Ω := fun k ↦ {ω | (2⁻¹ : ℝ) ^ k < D k ω}
  have hE_le (k : ℕ) : P (E k) ≤ ENNReal.ofReal (C₀ * (4 * r) ^ k / (k.factorial : ℝ)) := by
    have hε : 0 < ((2⁻¹ : ℝ) ^ k) ^ 2 := by positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (memLp_runSup_sub (hgood (k + 1)) (hgood k) T).integrable_sq (((2⁻¹ : ℝ) ^ k) ^ 2)
    have hreal : P.real {ω | ((2⁻¹ : ℝ) ^ k) ^ 2 ≤ (D k ω) ^ 2} ≤
        C₀ * (4 * r) ^ k / (k.factorial : ℝ) := by
      refine ((le_div_iff₀' hε).mpr hmarkov).trans
        (((div_le_div_iff_of_pos_right hε).mpr (hfac k)).trans_eq ?_)
      have h4 : ((2⁻¹ : ℝ) ^ k) ^ 2 = ((4 : ℝ) ^ k)⁻¹ := by
        rw [← inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4, div_div, mul_comm (k.factorial : ℝ), ← div_div, div_inv_eq_mul, mul_pow]; ring
    exact (measure_mono fun ω hω ↦ pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k)
      (le_of_lt hω) 2).trans ((ofReal_measureReal (measure_ne_top P _)).symm ▸
        ENNReal.ofReal_le_ofReal hreal)
  have hsum_real : Summable (fun k : ℕ ↦ C₀ * (4 * r) ^ k / (k.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using
      (NormedSpace.expSeries_div_hasSum_exp (4 * r)).summable.mul_left C₀
  have htsum_ne_top : ∑' k : ℕ, P (E k) ≠ ∞ := ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top) (tsum_le_tsum hE_le)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, D k ω ≤ (2⁻¹ : ℝ) ^ k :=
    (show ∀ᵐ ω ∂P, ω ∉ limsup E atTop by
      rw [ae_iff]; simp only [not_not]; exact measure_limsup_atTop_eq_zero htsum_ne_top).mono
    fun ω hω ↦ (Filter.not_frequently.mp (Filter.mem_limsup_iff_frequently_mem.not.mp hω)).mono
      fun _ hk ↦ not_lt.mp hk
  filter_upwards [hbc, ae_all_iff.mpr fun k ↦ (hgood k).cont] with ω hω hc
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    (hω.mono fun k hk ↦ by
      rwa [Real.norm_of_nonneg (runSup_nonneg (f := fun s ↦ picard (k + 1) s ω - picard k s ω)
        ((hc (k + 1)).sub (hc k)) T)])

private lemma picard_tail_unif_of_summable {picard : ℕ → Proc Ω m} {ω : Ω} {T : ℝ≥0}
    (hc : ∀ k, Continuous (fun t ↦ picard k t ω))
    (hsum : Summable (fun k : ℕ ↦ runSup (fun r ↦ picard (k + 1) r ω - picard k r ω) T)) :
    let X : ℝ≥0 → Vec m := fun s ↦ limUnder atTop (fun k ↦ picard k s ω)
    ContinuousOn X (Set.Icc 0 T) ∧ ∀ (n : ℕ) (s : ℝ≥0), s ∈ Set.Icc 0 T → ‖X s - picard n s ω‖ ≤
      ∑' k : ℕ, runSup (fun r ↦ picard (n + k + 1) r ω - picard (n + k) r ω) T := by
  dsimp only; set D : ℕ → ℝ := fun k ↦ runSup (fun r ↦ picard (k + 1) r ω - picard k r ω) T
  have hunif (n : ℕ) (s : ℝ≥0) (hs : s ∈ Set.Icc 0 T) :
      ‖limUnder atTop (fun k ↦ picard k s ω) - picard n s ω‖ ≤ ∑' k : ℕ, D (n + k) := by
    have hstep_le (k : ℕ) : ‖picard (k + 1) s ω - picard k s ω‖ ≤ D k :=
      norm_le_runSup ((hc (k + 1)).sub (hc k)) hs
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist
      (f := fun k ↦ picard k s ω) (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
        (fun k ↦ by rw [dist_eq_norm, norm_sub_rev]; exact hstep_le k) hsum)
    have hfin (M : ℕ) : ‖picard (n + M) s ω - picard n s ω‖ ≤ ∑ k ∈ Finset.range M, D (n + k) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, add_comm (∑ k ∈ Finset.range M, D (n + k))]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (picard (n + M) s ω) _).trans
          (add_le_add (hstep_le (n + M)) ih)
    rw [hL.limUnder_eq]
    exact le_of_tendsto_of_tendsto
      (((hL.comp ((tendsto_add_atTop_nat n).congr fun M ↦ add_comm M n)).sub
        tendsto_const_nhds).norm)
      (hsum.comp_injective (add_right_injective n)).hasSum.tendsto_sum_nat (.of_forall hfin)
  refine ⟨(TendstoUniformlyOn.continuousOn (p := atTop) (Metric.tendstoUniformlyOn_iff.mpr
    fun ε hε ↦ Filter.Eventually.mono ((tendsto_tsum_tail hsum).eventually (Iio_mem_nhds hε))
      fun n hn s hs ↦ by rw [dist_eq_norm]; exact (hunif n s hs).trans_lt hn)
    (.of_forall fun n ↦ (hc n).continuousOn)), hunif⟩

private lemma ofReal_sq_tsum_le {d : ℕ → ℝ} (hd : Summable d) :
    ENNReal.ofReal ((∑' k : ℕ, d k) ^ 2) ≤ 2 * ∑' k : ℕ, ENNReal.ofReal (4 ^ k * d k ^ 2) := by
  have hgeom (M : ℕ) : ∑ k ∈ Finset.range M, (4⁻¹ : ℝ) ^ k ≤ 2 - 2 * (4⁻¹ : ℝ) ^ M := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) M]
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    (hd.hasSum.tendsto_sum_nat.pow 2)) (.of_forall fun M ↦ ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
    (fun k ↦ (2⁻¹ : ℝ) ^ k) (fun k ↦ 2 ^ k * d k)
  rw [Finset.sum_congr rfl fun k _ ↦ show (2⁻¹ : ℝ) ^ k * (2 ^ k * d k) = d k by
        rw [← mul_assoc, ← mul_pow]; norm_num,
    Finset.sum_congr rfl fun k _ ↦ show (2 ^ k * d k) ^ 2 = 4 ^ k * d k ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num,
    Finset.sum_congr rfl fun k _ ↦ show ((2⁻¹ : ℝ) ^ k) ^ 2 = (4⁻¹ : ℝ) ^ k by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num] at hcs
  have h2 : ∑ k ∈ Finset.range M, (4⁻¹ : ℝ) ^ k ≤ 2 := by
    linarith [hgeom M, pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) M]
  refine (ENNReal.ofReal_le_ofReal (hcs.trans (mul_le_mul_of_nonneg_right h2
    (Finset.sum_nonneg fun _ _ ↦ by positivity)))).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact mul_le_mul_of_nonneg_left (sum_le_tsum (Finset.range M)) (by positivity)

private lemma picard_tail_memLp_and_tendsto [IsProbabilityMeasure P] {picard : ℕ → Proc Ω m}
    (hpred : ∀ k, IsStronglyPredictable ℱ (picard k)) (hgood : ∀ k, GoodProc ℱ P (picard k))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ limUnder atTop (fun k ↦ picard k t ω)))
    {T : ℝ≥0} {C₀ r : ℝ} (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r)
    (hfac : ∀ k : ℕ, ∫ ω, (runSup (fun s ↦ picard (k + 1) s ω - picard k s ω) T) ^ 2 ∂P ≤
        C₀ * r ^ k / (k.factorial : ℝ)) :
    let X : Proc Ω m := fun t ω ↦ limUnder atTop (fun k ↦ picard k t ω)
    (∀ n : ℕ, MemLp (fun ω ↦ runSup (fun s ↦ X s ω - picard n s ω) T) 2 P) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2 ∂P) atTop (𝓝 0) := by
  dsimp only
  let X : Proc Ω m := fun t ω ↦ limUnder atTop (fun k ↦ picard k t ω)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact StronglyMeasurable.limUnder hpred
  set D : ℕ → Ω → ℝ := fun k ω ↦ runSup (fun s ↦ picard (k + 1) s ω - picard k s ω) T
  let c : ℕ → ℝ := fun k ↦ C₀ * (4 * r) ^ k / (k.factorial : ℝ)
  have hc_sum : Summable c := by
    simpa only [c, mul_div_assoc] using
      (NormedSpace.expSeries_div_hasSum_exp (4 * r)).summable.mul_left C₀
  have hae_sum := picard_ae_summable_of_factorial hgood hC₀ hr hfac
  have hbound (n : ℕ) : MemLp (fun ω ↦ runSup (fun s ↦ X s ω - picard n s ω) T) 2 P ∧
      ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2 ∂P ≤ 2 * ∑' k : ℕ, c (n + k) := by
    have hmeas := aestronglyMeasurable_runSup
      (fun t ↦ (hX_pred.stronglyAdapted t).sub ((hgood n).sa t))
      ((hX_cont.and (hgood n).cont).mono fun _ ⟨hx, hp⟩ ↦ hx.sub hp) T
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2) ≤
        2 * ∑' k : ℕ, ENNReal.ofReal (4 ^ k * (D (n + k) ω) ^ 2) := by
      filter_upwards [hae_sum, hX_cont, ae_all_iff.mpr fun k ↦ (hgood k).cont] with ω hsum hcX hc
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (runSup_nonneg (hcX.sub (hc n)) T)
        (runSup_le ((picard_tail_unif_of_summable hc hsum).2 n)) 2)).trans
        (ofReal_sq_tsum_le (hsum.comp_injective (add_right_injective n)))
    have hlint : ∫⁻ ω, ENNReal.ofReal ((runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * ∑' k : ℕ, c (n + k)) := by
      calc ∫⁻ ω, ENNReal.ofReal ((runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2) ∂P
          ≤ 2 * ∑' k : ℕ, ENNReal.ofReal (4 ^ k * ∫ ω, (D (n + k) ω) ^ 2 ∂P) :=
            (lintegral_mono_ae hpt).trans_eq <| by
              rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum fun k ↦
                ((memLp_runSup_sub (hgood _) (hgood _) T).integrable_sq.const_mul
                  (4 ^ k)).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
              congr 1; refine tsum_congr fun k ↦ ?_
              rw [← ofReal_integral_eq_lintegral_ofReal
                ((memLp_runSup_sub (hgood _) (hgood _) T).integrable_sq.const_mul (4 ^ k))
                (.of_forall fun _ ↦ by positivity), integral_const_mul]
        _ ≤ 2 * ∑' k : ℕ, ENNReal.ofReal (c (n + k)) := by
            refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_)
              (by positivity)
            refine (mul_le_mul_of_nonneg_left (hfac (n + k)) (by positivity)).trans ?_
            have hpow : (4 : ℝ) ^ k ≤ 4 ^ (n + k) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_add_left k n)
            exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq
              (by dsimp [c]; rw [mul_pow]; ring)
        _ = ENNReal.ofReal (2 * ∑' k : ℕ, c (n + k)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_tsum_of_nonneg (f := fun k ↦ c (n + k))
                (fun _ ↦ by dsimp [c]; positivity) (hc_sum.comp_injective (add_right_injective n))]
    have hint_sq : Integrable (fun ω ↦ (runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2) P :=
      ⟨hmeas.pow 2, by
        rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
        exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hint_sq, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (tsum_nonneg fun _ ↦ by dsimp [c]; positivity))).mp hlint
  exact ⟨fun n ↦ (hbound n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_tsum_tail hc_sum))
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ (hbound n).2)⟩

/-- **Global strong existence for globally Lipschitz Itô SDEs**: constructs a strong solution via
Picard iteration, factorial `L²` contraction, and Borel–Cantelli locally uniform almost-sure
convergence. -/
theorem exists_solvesItoSDE_of_lipschitz
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    (hA_sa : StronglyAdapted ℱ A) (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hA_lp : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖A s ω‖) '' Set.Icc 0 T)) 2 P)
    (hb_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ b t ω x))
    (hσ_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x))
    {L_b L_σ : ℝ} (hLb : 0 ≤ L_b) (hLσ : 0 ≤ L_σ)
    (hb_lip : ∀ t ω x y, ‖b t ω x - b t ω y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ω x y, ‖σ t ω x - σ t ω y‖ ≤ L_σ * ‖x - y‖)
    (hb₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2 0‖) 2 ((timeMeasure T).prod P))
    (hσ₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖σ p.1 p.2 0‖) 2 ((timeMeasure T).prod P)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), SolvesItoSDE hW b σ A X₀ X := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨A', hA'_pred, hA'_ind⟩ :=
    hA_sa.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hA_cont.mono fun _ hω ↦ hω.isLeftContinuous)
  let base : Proc Ω m := fun t ω ↦ X₀ ω + (A' t ω - A' 0 ω)
  have hbase_p : IsStronglyPredictable ℱ base :=
    (StronglyAdapted.isStronglyPredictable_of_continuous (u := fun _ ω ↦ X₀ ω)
      (fun t ↦ hX₀_meas.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))) (fun _ ↦ continuous_const)).add
      (isStronglyPredictable_sub hA'_pred (StronglyAdapted.isStronglyPredictable_of_continuous
        (u := fun _ ω ↦ A' 0 ω) (fun t ↦ (hA'_pred.stronglyAdapted 0).mono (ℱ.mono bot_le))
        (fun _ ↦ continuous_const)))
  have hbase_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ base t ω) :=
    (hA_cont.and hA'_ind).mono fun _ ⟨hω, heq⟩ ↦
      continuous_const.add ((hω.congr fun t ↦ (heq t).symm).sub continuous_const)
  have hbase_g : GoodProc ℱ P base := ⟨hbase_p.stronglyAdapted, hbase_cont, fun T ↦ by
    refine (hX₀_lp.norm.add ((hA_lp T).const_mul 2)).mono'
      (aestronglyMeasurable_runSup hbase_p.stronglyAdapted hbase_cont T) ?_
    filter_upwards [hA_cont, hA'_ind, hbase_cont] with ω hAc hAeq hbc
    rw [Real.norm_of_nonneg (runSup_nonneg hbc T)]; refine runSup_le fun s hs ↦ ?_
    have hsA := hAeq s ▸ norm_le_runSup hAc hs
    have h0A := hAeq 0 ▸ norm_le_runSup hAc (T := T) ⟨le_rfl, zero_le⟩; simp only [Pi.add_apply]
    linarith [norm_add_le (X₀ ω) (A' s ω - A' 0 ω), norm_sub_le (A' s ω) (A' 0 ω)]⟩
  let Φ (Y : Proc Ω m) (t : ℝ≥0) (ω : Ω) : Vec m := base t ω +
    (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (Y s.toNNReal ω)) +
    itoIntegralVec hW (fun s ω ↦ σ s ω (Y s ω)) t ω
  have hΦ_eq (Y : Proc Ω m) : Φ Y ≡ᵐ[P] fun t ω ↦ X₀ ω +
      (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω (Y s.toNNReal ω)) + (A' t ω - A' 0 ω) +
      itoIntegralVec hW (fun s ω ↦ σ s ω (Y s ω)) t ω :=
    .of_forall fun _ _ ↦ by dsimp only [Φ, base]; abel
  let picard : ℕ → Proc Ω m := Nat.rec base (fun _ prev ↦ Φ prev)
  have hstep {Y : Proc Ω m} (hYp : IsStronglyPredictable ℱ Y) (hYg : GoodProc ℱ P Y) :=
    picard_step_good hW hWc hbase_p hbase_g hb_pred hσ_pred hLb hLσ hb_lip hσ_lip
      hb₀_lp hσ₀_lp hYp hYg
  have hpicard (k : ℕ) : IsStronglyPredictable ℱ (picard k) ∧ GoodProc ℱ P (picard k) := by
    induction k with
    | zero => exact ⟨hbase_p, hbase_g⟩
    | succ k ih => exact ⟨(hstep ih.1 ih.2).1, (hstep ih.1 ih.2).2.1⟩
  have hfac (T : ℝ≥0) (k : ℕ) : ∀ t ≤ T,
      ∫ ω, (runSup (fun s ↦ picard (k + 1) s ω - picard k s ω) t) ^ 2 ∂P ≤
        (∫ ω, (runSup (fun s ↦ picard 1 s ω - picard 0 s ω) T) ^ 2 ∂P) *
          ((2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2) * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
    set C₀ := ∫ ω, (runSup (fun s ↦ picard 1 s ω - picard 0 s ω) T) ^ 2 ∂P
    set C_L := 2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2
    have hCL : 0 ≤ C_L := by have : (0 : ℝ) ≤ T := T.coe_nonneg; positivity
    induction k with
    | zero =>
      intro t ht; simp only [zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      simpa only [Real.toNNReal_coe] using monotoneOn_integral_sq_runSup_sub
        (hpicard 1).2 (hpicard 0).2 T ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
        ⟨T.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.mpr ht)
    | succ k ih =>
      intro t ht
      have hdiff := integral_sq_runSup_sdeDiff_le hW hWc hLb hb_lip hσ_lip
        (hpicard (k + 1)).2 (hpicard k).2 (hpicard (k + 2)).2 (hpicard (k + 1)).2
        (hstep (hpicard (k + 1)).1 (hpicard (k + 1)).2).2.2.1
        (hstep (hpicard k).1 (hpicard k).2).2.2.1
        (hstep (hpicard (k + 1)).1 (hpicard (k + 1)).2).2.2.2
        (hstep (hpicard k).1 (hpicard k).2).2.2.2 (hΦ_eq (picard (k + 1))) (hΦ_eq (picard k)) ht
      have hmono := intervalIntegral.integral_mono_on (μ := volume) t.coe_nonneg
        ((intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
          ((monotoneOn_integral_sq_runSup_sub (hpicard (k + 1)).2 (hpicard k).2 t
            ).integrableOn_isCompact isCompact_Icc))
        ((by fun_prop : Continuous fun r : ℝ ↦ C₀ * (C_L * r) ^ k / (k.factorial : ℝ)
          ).intervalIntegrable 0 t) fun r hr ↦ by
          simpa only [Real.coe_toNNReal r hr.1] using
            ih r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)
      refine (hdiff.trans (mul_le_mul_of_nonneg_left hmono hCL)).trans_eq ?_
      rw [show (fun r : ℝ ↦ C₀ * (C_L * r) ^ k / (k.factorial : ℝ)) =
        fun r ↦ C₀ * ((C_L * r) ^ k / (k.factorial : ℝ)) by ext; ring,
        intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm C_L C₀, mul_assoc,
        integral_pow_div_factorial_mul, mul_div_assoc]
  let X : Proc Ω m := fun t ω ↦ limUnder atTop (fun k ↦ picard k t ω)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun k ↦ (hpicard k).1
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    have hsum_nat (N : ℕ) := picard_ae_summable_of_factorial (fun k ↦ (hpicard k).2)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (by have : (0 : ℝ) ≤ (N : ℝ≥0) := NNReal.coe_nonneg _; positivity) (fun k ↦ hfac N k N le_rfl)
    filter_upwards [ae_all_iff.mpr hsum_nat, ae_all_iff.mpr fun k ↦ (hpicard k).2.cont]
      with ω hsum hc
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hlt : t < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]; push_cast; linarith [Nat.le_ceil (t : ℝ)]
    exact (picard_tail_unif_of_summable hc (hsum (⌈(t : ℝ)⌉₊ + 1))).1.continuousAt
      (Filter.mem_of_superset (Iio_mem_nhds hlt) fun _ hs ↦ ⟨zero_le, le_of_lt hs⟩)
  have hX_tail (T : ℝ≥0) := picard_tail_memLp_and_tendsto (fun k ↦ (hpicard k).1)
    (fun k ↦ (hpicard k).2) hX_cont (integral_nonneg fun _ ↦ sq_nonneg _)
    (by have : (0 : ℝ) ≤ T := T.coe_nonneg; positivity) (fun k ↦ hfac T k T le_rfl)
  have hX_lp (T : ℝ≥0) : MemLp (fun ω ↦ runSup (fun s ↦ X s ω) T) 2 P := by
    refine (((hX_tail T).1 0).add (hbase_g.lp T)).mono'
      (aestronglyMeasurable_runSup hX_pred.stronglyAdapted hX_cont T) ?_
    filter_upwards [hX_cont, hbase_g.cont] with ω hcX hc0
    rw [Real.norm_of_nonneg (runSup_nonneg hcX T)]; refine runSup_le fun s hs ↦ ?_
    have htri : ‖X s ω‖ ≤ ‖X s ω - base s ω‖ + ‖base s ω‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X s ω - base s ω) (base s ω)
    have h1 : ‖X s ω - base s ω‖ ≤ runSup (fun r ↦ X r ω - base r ω) T :=
      norm_le_runSup (f := fun r ↦ X r ω - base r ω) (hcX.sub hc0) hs
    have h2 := norm_le_runSup hc0 hs
    simp only [Pi.add_apply]; change _ ≤ runSup (fun r ↦ X r ω - base r ω) T + _; linarith
  have gX : GoodProc ℱ P X := ⟨hX_pred.stronglyAdapted, hX_cont, hX_lp⟩
  have hΦX := hstep hX_pred gX
  have hX_eq_ΦX : X ≡ᵐ[P] Φ X := by
    refine indist_of_forall_integral_sq_runSup_zero gX hΦX.2.1 fun N ↦ ?_
    set T : ℝ≥0 := (N : ℝ≥0); set C_L := 2 * L_b ^ 2 * (T : ℝ) + 8 * L_σ ^ 2
    have hCL : 0 ≤ C_L := by have : (0 : ℝ) ≤ T := T.coe_nonneg; positivity
    have hbound (n : ℕ) : ∫ ω, (runSup (fun s ↦ X s ω - Φ X s ω) T) ^ 2 ∂P ≤
        2 * (∫ ω, (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T) ^ 2 ∂P) +
          2 * (C_L * (T : ℝ)) * ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2 ∂P := by
      have hdiff : ∫ ω, (runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T) ^ 2 ∂P ≤
          C_L * ∫ r in (0 : ℝ)..(T : ℝ),
            ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) r.toNNReal) ^ 2 ∂P :=
        integral_sq_runSup_sdeDiff_le hW hWc hLb hb_lip hσ_lip
          gX (hpicard n).2 hΦX.2.1 (hpicard (n + 1)).2
          hΦX.2.2.1 (hstep (hpicard n).1 (hpicard n).2).2.2.1
          hΦX.2.2.2 (hstep (hpicard n).1 (hpicard n).2).2.2.2
          (hΦ_eq X) (hΦ_eq (picard n)) (le_refl T)
      have hmon_int : ∫ r in (0 : ℝ)..(T : ℝ),
          ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) r.toNNReal) ^ 2 ∂P ≤
          (T : ℝ) * ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2 ∂P := by
        simpa [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg
            ((intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr
              ((monotoneOn_integral_sq_runSup_sub gX (hpicard n).2 T).integrableOn_isCompact
                isCompact_Icc))
            intervalIntegrable_const fun r hr ↦ by
              simpa only [Real.toNNReal_coe] using
                monotoneOn_integral_sq_runSup_sub gX (hpicard n).2 T hr ⟨T.coe_nonneg, le_rfl⟩ hr.2
      have htri : ∀ᵐ ω ∂P, (runSup (fun s ↦ X s ω - Φ X s ω) T) ^ 2 ≤
          2 * (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T) ^ 2 +
            2 * (runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T) ^ 2 := by
        filter_upwards [hX_cont, hΦX.2.1.cont, (hpicard (n + 1)).2.cont] with ω hcX hcΦ hcp
        have hsup_le : runSup (fun s ↦ X s ω - Φ X s ω) T ≤
            runSup (fun s ↦ X s ω - picard (n + 1) s ω) T +
              runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T :=
          runSup_le fun s hs ↦ by
            have h1 : ‖X s ω - Φ X s ω‖ ≤ ‖X s ω - picard (n + 1) s ω‖ +
                ‖Φ X s ω - picard (n + 1) s ω‖ := by
              rw [norm_sub_rev (Φ X s ω)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
            exact h1.trans (add_le_add
              (norm_le_runSup (f := fun r ↦ X r ω - picard (n + 1) r ω) (hcX.sub hcp) hs)
              (norm_le_runSup (f := fun r ↦ Φ X r ω - picard (n + 1) r ω) (hcΦ.sub hcp) hs))
        nlinarith [sq_nonneg (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T -
          runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T),
          pow_le_pow_left₀ (runSup_nonneg (f := fun r ↦ X r ω - Φ X r ω) (hcX.sub hcΦ) T) hsup_le 2]
      have hint1 : Integrable (fun ω ↦ (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T) ^ 2) P :=
        (memLp_runSup_sub gX (hpicard (n + 1)).2 T).integrable_sq
      have hint2 : Integrable (fun ω ↦ (runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T) ^ 2) P :=
        (memLp_runSup_sub hΦX.2.1 (hpicard (n + 1)).2 T).integrable_sq
      have hstep1 : ∫ ω, (runSup (fun s ↦ X s ω - Φ X s ω) T) ^ 2 ∂P ≤
          2 * (∫ ω, (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T) ^ 2 ∂P) +
            2 * ∫ ω, (runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T) ^ 2 ∂P :=
        (integral_mono_ae (memLp_runSup_sub gX hΦX.2.1 T).integrable_sq
          ((hint1.const_mul 2).add (hint2.const_mul 2)) htri).trans_eq (by
            change ∫ ω, (2 * (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T) ^ 2 +
              2 * (runSup (fun s ↦ Φ X s ω - picard (n + 1) s ω) T) ^ 2) ∂P = _
            rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
              integral_const_mul])
      linarith [hdiff.trans (mul_le_mul_of_nonneg_left hmon_int hCL)]
    have hlim0 : Tendsto (fun n : ℕ ↦
        2 * (∫ ω, (runSup (fun s ↦ X s ω - picard (n + 1) s ω) T) ^ 2 ∂P) +
          2 * (C_L * (T : ℝ)) * ∫ ω, (runSup (fun s ↦ X s ω - picard n s ω) T) ^ 2 ∂P)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((hX_tail T).2.comp (tendsto_add_atTop_nat 1))).add
        ((tendsto_const_nhds (x := 2 * (C_L * (T : ℝ)))).mul (hX_tail T).2)
    exact le_antisymm (ge_of_tendsto hlim0 (.of_forall hbound))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨X, hX_pred.stronglyAdapted, hX_cont, hX_lp, hΦX.2.2.1, hΦX.2.2.2, ?_⟩
  filter_upwards [hX_eq_ΦX, hA'_ind] with ω hω hAeq t
  have h1 := hω t; dsimp only [Φ, base] at h1; rw [hAeq t, hAeq 0] at h1; rw [h1]; abel

/-- **Global strong existence and pathwise uniqueness for globally Lipschitz Itô SDEs**
(Itô 1946; Karatzas–Shreve, Theorem 5.2.9). -/
theorem existsUnique_solvesItoSDE_of_lipschitz
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    (hA_sa : StronglyAdapted ℱ A) (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hA_lp : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖A s ω‖) '' Set.Icc 0 T)) 2 P)
    (hb_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ b t ω x))
    (hσ_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x))
    {L_b L_σ : ℝ} (hLb : 0 ≤ L_b) (hLσ : 0 ≤ L_σ)
    (hb_lip : ∀ t ω x y, ‖b t ω x - b t ω y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ω x y, ‖σ t ω x - σ t ω y‖ ≤ L_σ * ‖x - y‖)
    (hb₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2 0‖) 2 ((timeMeasure T).prod P))
    (hσ₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖σ p.1 p.2 0‖) 2 ((timeMeasure T).prod P)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m),
      SolvesItoSDE hW b σ A X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), SolvesItoSDE hW b σ A X₀ Y → Y ≡ᵐ[P] X := by
  obtain ⟨X, hX⟩ := exists_solvesItoSDE_of_lipschitz hW hWc hX₀_meas hX₀_lp hA_sa hA_cont hA_lp
    hb_pred hσ_pred hLb hLσ hb_lip hσ_lip hb₀_lp hσ₀_lp
  exact ⟨X, hX, fun Y hY ↦ indist_of_solvesItoSDE_of_lipschitz hW hWc hLb hb_lip hσ_lip hY hX⟩

/-- **Global strong well-posedness with strongly adapted, a.s.-continuous drift**: constructs an
indistinguishable predictable Lipschitz version of `b` via a countable dense subset of
`EuclideanSpace ℝ (Fin m)`. -/
theorem existsUnique_solvesItoSDE_of_lipschitz_of_ae_continuous
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    (hA_sa : StronglyAdapted ℱ A) (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hA_lp : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖A s ω‖) '' Set.Icc 0 T)) 2 P)
    (hb_sa : ∀ x, StronglyAdapted ℱ (fun t ω ↦ b t ω x))
    (hb_cont : ∀ x, ∀ᵐ ω ∂P, Continuous (fun t ↦ b t ω x))
    (hσ_pred : ∀ x, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x))
    {L_b L_σ : ℝ} (hLb : 0 ≤ L_b) (hLσ : 0 ≤ L_σ)
    (hb_lip : ∀ t ω x y, ‖b t ω x - b t ω y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ω x y, ‖σ t ω x - σ t ω y‖ ≤ L_σ * ‖x - y‖)
    (hb₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖b p.1 p.2 0‖) 2 ((timeMeasure T).prod P))
    (hσ₀_lp : ∀ T : ℝ≥0, MemLp (fun p : ℝ≥0 × Ω ↦ ‖σ p.1 p.2 0‖) 2 ((timeMeasure T).prod P)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m),
      SolvesItoSDE hW b σ A X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), SolvesItoSDE hW b σ A X₀ Y → Y ≡ᵐ[P] X := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Vec m)
  choose v hv_pred hv_ind using fun j : ℕ ↦
    (hb_sa (d j)).exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hb_cont (d j)).mono fun _ hω ↦ hω.isLeftContinuous)
  choose idx hidx using fun x : Vec m ↦ show ∃ idx : ℕ → ℕ,
      Tendsto (fun n ↦ d (idx n)) atTop (𝓝 x) by
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hd.closure_eq ▸ Set.mem_univ x)
    choose idx hidx using hu_mem; exact ⟨idx, hu_tend.congr fun n ↦ (hidx n).symm⟩
  let S : Set (ℝ≥0 × Ω) :=
    ⋂ j : ℕ, ⋂ k : ℕ, {p : ℝ≥0 × Ω | ‖v j p.1 p.2 - v k p.1 p.2‖ ≤ L_b * ‖d j - d k‖}
  have hS_meas : MeasurableSet[ℱ.predictable] S := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact .iInter fun j ↦ .iInter fun k ↦
      measurableSet_le ((hv_pred j).sub (hv_pred k)).norm.measurable measurable_const
  let b' : ℝ≥0 → Ω → Vec m → Vec m :=
    fun t ω x ↦ if (t, ω) ∈ S then limUnder atTop (fun n ↦ v (idx x n) t ω) else 0
  have hb'_pred (x : Vec m) : IsStronglyPredictable ℱ (fun t ω ↦ b' t ω x) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (StronglyMeasurable.limUnder fun n ↦ hv_pred (idx x n)).ite hS_meas
      stronglyMeasurable_zero
  have hb'_lip : ∀ t ω x y, ‖b' t ω x - b' t ω y‖ ≤ L_b * ‖x - y‖ := fun t ω x y ↦ by
    dsimp only [b']; split_ifs with hmem
    · have hlip_d (j k : ℕ) : ‖v j t ω - v k t ω‖ ≤ L_b * ‖d j - d k‖ :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hmem j) k
      have hcauchy (z : Vec m) : CauchySeq (fun n ↦ v (idx z n) t ω) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hidx z).cauchySeq (ε / (L_b + 1)) (by positivity)
        refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
        have h2 : ‖d (idx z m) - d (idx z n)‖ < ε / (L_b + 1) := by
          simpa [dist_eq_norm] using hN m hm n hn
        have h3 := (mul_lt_mul_of_pos_left h2 (by positivity : 0 < L_b + 1)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
        have h1 := hlip_d (idx z m) (idx z n); nlinarith [norm_nonneg (d (idx z m) - d (idx z n))]
      obtain ⟨Lx, hLx⟩ := cauchySeq_tendsto_of_complete (hcauchy x)
      obtain ⟨Ly, hLy⟩ := cauchySeq_tendsto_of_complete (hcauchy y)
      rw [hLx.limUnder_eq, hLy.limUnder_eq]
      exact le_of_tendsto_of_tendsto (hLx.sub hLy).norm
        (tendsto_const_nhds.mul ((hidx x).sub (hidx y)).norm)
        (.of_forall fun n ↦ hlip_d (idx x n) (idx y n))
    · simp only [sub_self, norm_zero]; exact mul_nonneg hLb (norm_nonneg _)
  have hb'_ae : ∀ᵐ ω ∂P, ∀ t x, b' t ω x = b t ω x := by
    filter_upwards [ae_all_iff.mpr hv_ind] with ω hω t x
    have hmem : (t, ω) ∈ S := Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun k ↦ by
      simpa only [Set.mem_ofPred_eq, hω j t, hω k t] using hb_lip t ω (d j) (d k)
    dsimp only [b']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    exact ((((continuous_of_lipschitz hLb (hb_lip t ω)).tendsto x).comp (hidx x)).congr
      fun n ↦ (hω (idx x n) t).symm).limUnder_eq
  have hb'₀_lp (T : ℝ≥0) : MemLp (fun p : ℝ≥0 × Ω ↦ ‖b' p.1 p.2 0‖) 2 ((timeMeasure T).prod P) :=
    (hb₀_lp T).ae_eq (((Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)
      (ν := P)).ae hb'_ae).mono fun p hp ↦ by dsimp only; rw [hp p.1 0])
  obtain ⟨X, ⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := existsUnique_solvesItoSDE_of_lipschitz hW hWc
    hX₀_meas hX₀_lp hA_sa hA_cont hA_lp hb'_pred hσ_pred hLb hLσ hb'_lip hσ_lip hb'₀_lp hσ₀_lp
  have hX : SolvesItoSDE hW b σ A X₀ X :=
    ⟨h1, h2, h3, h4, (h5.and hb'_ae).mono fun _ ⟨hω, heq⟩ t ↦ by simpa only [heq] using hω t,
      (h6.and hb'_ae).mono fun _ ⟨hω, heq⟩ t ↦ by simpa only [heq] using hω t⟩
  exact ⟨X, hX, fun Y hY ↦ indist_of_solvesItoSDE_of_lipschitz hW hWc hLb hb_lip hσ_lip hY hX⟩

end GlobalLipschitzPicard

/-! ### Part 4: Non-Degenerate Canonical Wiener Witness -/

section WienerWitness

/-- **Non-degenerate canonical Wiener witness**: on the canonical glued Wiener probability space,
the linear SDE `dX_t = -X_t dt + (1 + X_t) dW_t` with `X_0 = 1` admits a unique strong solution
`X`, and the zero process is not a solution. -/
theorem exists_solvesItoSDE_linear_wiener_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ x ↦ -x
      let σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ x ↦ e₁ + x
      SolvesItoSDE hW b σ 0 (fun _ ↦ e₁) X ∧
      (∀ Y, SolvesItoSDE hW b σ 0 (fun _ ↦ e₁) Y → Y ≡ᵐ[P] X) ∧
      ¬ SolvesItoSDE hW b σ 0 (fun _ ↦ e₁) 0 := by
  let hm (t : ℝ≥0) := (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  let e₁ : Vec 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let b : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → Vec 1 → Vec 1 := fun _ _ x ↦ -x
  let σ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → Vec 1 → Vec 1 := fun _ _ x ↦ e₁ + x
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩
  have hA0 := goodProc_zero (m := 1) (ℱ := ℱ) (P := stdWienerInfinitePi)
  obtain ⟨X, hX, huniq⟩ := existsUnique_solvesItoSDE_of_lipschitz (b := b) (σ := σ) (A := 0)
    (X₀ := fun _ ↦ e₁) (L_b := 1) (L_σ := 1) hW (.of_forall continuous_gluedWienerProcess)
    stronglyMeasurable_const (memLp_const e₁) hA0.sa hA0.cont hA0.lp
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const) zero_le_one zero_le_one
    (fun _ _ x y ↦ by dsimp [b]; rw [show -x - -y = -(x - y) by abel, norm_neg, one_mul])
    (fun _ _ x y ↦ by simp [σ]) (fun _ ↦ by simp [b])
    (fun _ ↦ by simpa [σ] using (memLp_const ‖e₁‖))
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hW, X, hnt, continuous_gluedWienerProcess, hX, huniq, fun h0 ↦ ?_⟩
  have hbi : BrownianIntegrableVec ℱ stdWienerInfinitePi (fun _ _ ↦ e₁) := by
    simpa [σ] using h0.2.2.2.1
  obtain ⟨ω, hω⟩ := (show (0 : (ℕ → C(unitInterval, ℝ)) → Vec 1) =ᵐ[stdWienerInfinitePi]
      fun _ ↦ e₁ from (h0.2.2.2.2.2.and (itoIntegralVec_zero_ae_eq hW
        (.of_forall continuous_gluedWienerProcess) hbi)).mono fun ω ⟨hω, hI0⟩ ↦ by
      have h0' := hω 0
      simp only [Pi.zero_apply, NNReal.coe_zero, intervalIntegral.integral_same, add_zero,
        sub_self] at h0' hI0
      rwa [hI0, add_zero] at h0').exists
  exact zero_ne_one (congrArg (fun v : Vec 1 ↦ v 0) hω)

end WienerWitness

end ProbabilityTheory

end
end
