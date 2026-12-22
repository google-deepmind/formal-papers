module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Analysis.ODE.DecomposableSelection
import PaperLib.Analysis.ODE.MeasurableSelection
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Bressan's Non-Convex Differential Inclusion Existence Theorem

This module proves Bressan's local existence theorem for autonomous set-valued differential
inclusions $\dot{\varphi}(s) \in F(\varphi(s))$ on finite-dimensional real normed spaces without
convexity of the velocity sets (A. Bressan, *On differential relations with lower continuous
right-hand side. An existence theorem*, J. Differential Equations **37** (1980), 89–97), under
standard Lean axioms:

1. **Closed-ball and ambient existence theorems**
   (`ODE.exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous`,
   `ODE.exists_lipschitzWith_deriv_mem_of_lowerHemicontinuousOn`): every uniformly bounded lower
   hemicontinuous correspondence with nonempty closed values on $\overline{B}(y_0, r) \subseteq E$
   admits a local horizon $a > 0$ and a globally Lipschitz curve $\varphi : \mathbb{R} \to E$,
   absolutely continuous on $[0, a]$, satisfying $\varphi(0) = y_0$,
   $\varphi([0, a]) \subseteq \overline{B}(y_0, r)$, and $\dot{\varphi}(s) \in F(\varphi(s))$
   almost everywhere on $[0, a]$.
2. **Non-convex benchmark and lower-hemicontinuity sharpness**
   (`ODE.witness_bressan_nonconvex_twoPoint_real`,
   `ODE.not_exists_caratheodory_sol_discontinuous_sign_real`): genuine existence for the
   non-convex bang-bang correspondence $F(y) = \{-1, 1\}$ on $\mathbb{R}$, contrasted with total
   nonexistence of Carathéodory solutions starting at $0$ for the discontinuous-sign
   correspondence $F(y) = \{1\}$ ($y \le 0$), $\{-1\}$ ($y > 0$).

## Main declarations

- `ODE.exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous`: Bressan's non-convex differential
  inclusion existence theorem on $\overline{B}(y_0, r)$.
- `ODE.exists_lipschitzWith_deriv_mem_of_lowerHemicontinuousOn`: ambient-space corollary for
  `LowerHemicontinuousOn F (Metric.closedBall y₀ r)`.
- `ODE.witness_bressan_nonconvex_twoPoint_real`: non-convex two-point velocity benchmark
  $F(y) = \{-1, 1\}$ on $\mathbb{R}$.
- `ODE.not_exists_caratheodory_sol_discontinuous_sign_real`: sharpness witness demonstrating that
  lower hemicontinuity cannot be dropped even for nonempty compact bounded values in $\mathbb{R}$.

## References

* Biagio Ricceri, *A constrained approximation theorem for integral functionals on $L^p$*,
  arXiv:2512.08347 (2025) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace ODE

/-! ## Internal Trajectory Space and Nemytskii Selection Infrastructure -/

section BressanInternal

private def clampIcc {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : Set.Icc (0 : ℝ) a :=
  ⟨max 0 (min a s), le_max_left _ _, max_le ha (min_le_left _ _)⟩

private lemma clampIcc_coe_of_mem {a : ℝ} (ha : 0 ≤ a) {s : ℝ} (hs : s ∈ Set.Icc 0 a) :
    (clampIcc ha s : ℝ) = s := by
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

private lemma clampIcc_eq_of_mem {a : ℝ} (ha : 0 ≤ a) {s : ℝ} (hs : s ∈ Set.Icc 0 a) :
    clampIcc ha s = ⟨s, hs⟩ :=
  Subtype.ext (clampIcc_coe_of_mem ha hs)

private lemma clampIcc_zero {a : ℝ} (ha : 0 ≤ a) :
    clampIcc ha 0 = ⟨0, left_mem_Icc.mpr ha⟩ :=
  clampIcc_eq_of_mem ha (left_mem_Icc.mpr ha)

private lemma lipschitzWith_clampIcc {a : ℝ} (ha : 0 ≤ a) :
    LipschitzWith 1 (clampIcc ha) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |max 0 (min a s₁) - max 0 (min a s₂)| ≤ |s₁ - s₂|
  have hmin : |min a s₁ - min a s₂| ≤ |s₁ - s₂| := by
    rcases le_total a s₁ with h₁ | h₁ <;> rcases le_total a s₂ with h₂ | h₂
    · rw [min_eq_left h₁, min_eq_left h₂, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left h₁, min_eq_right h₂, abs_le]
      exact ⟨by linarith [le_abs_self (s₁ - s₂), neg_abs_le (s₁ - s₂)],
        by linarith [le_abs_self (s₁ - s₂), neg_abs_le (s₁ - s₂)]⟩
    · rw [min_eq_right h₁, min_eq_left h₂, abs_le]
      exact ⟨by linarith [le_abs_self (s₁ - s₂), neg_abs_le (s₁ - s₂)],
        by linarith [le_abs_self (s₁ - s₂), neg_abs_le (s₁ - s₂)]⟩
    · rw [min_eq_right h₁, min_eq_right h₂]
  refine le_trans ?_ hmin
  set u₁ := min a s₁
  set u₂ := min a s₂
  rcases le_total 0 u₁ with h₁ | h₁ <;> rcases le_total 0 u₂ with h₂ | h₂
  · rw [max_eq_right h₁, max_eq_right h₂]
  · rw [max_eq_right h₁, max_eq_left h₂, abs_le]
    exact ⟨by linarith [le_abs_self (u₁ - u₂), neg_abs_le (u₁ - u₂)],
      by linarith [le_abs_self (u₁ - u₂), neg_abs_le (u₁ - u₂)]⟩
  · rw [max_eq_left h₁, max_eq_right h₂, abs_le]
    exact ⟨by linarith [le_abs_self (u₁ - u₂), neg_abs_le (u₁ - u₂)],
      by linarith [le_abs_self (u₁ - u₂), neg_abs_le (u₁ - u₂)]⟩
  · rw [max_eq_left h₁, max_eq_left h₂, sub_self, abs_zero]
    exact abs_nonneg _

private def trajSet {E : Type*} [NormedAddCommGroup E] (y₀ : E) {a : ℝ} (ha : 0 ≤ a)
    (M₁ : ℝ≥0) : Set (Set.Icc (0 : ℝ) a →ᵇ E) :=
  {γ | γ ⟨0, left_mem_Icc.mpr ha⟩ = y₀ ∧ LipschitzWith M₁ γ}

private lemma trajSet_mem_closedBall {E : Type*} [NormedAddCommGroup E] {y₀ : E} {r a : ℝ}
    {ha : 0 ≤ a} {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r) {γ : Set.Icc (0 : ℝ) a →ᵇ E}
    (hγ : γ ∈ trajSet y₀ ha M₁) (t : Set.Icc (0 : ℝ) a) :
    γ t ∈ Metric.closedBall y₀ r := by
  rw [Metric.mem_closedBall, ← hγ.1]
  calc
    dist (γ t) (γ ⟨0, left_mem_Icc.mpr ha⟩)
        ≤ (M₁ : ℝ) * dist t ⟨0, left_mem_Icc.mpr ha⟩ := hγ.2.dist_le_mul _ _
    _ = (M₁ : ℝ) * t.val := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
    _ ≤ (M₁ : ℝ) * a := mul_le_mul_of_nonneg_left t.property.2 M₁.val_nonneg
    _ ≤ r := hMa

private lemma nonempty_trajSet {E : Type*} [NormedAddCommGroup E] (y₀ : E) {a : ℝ} (ha : 0 ≤ a)
    (M₁ : ℝ≥0) : (trajSet y₀ ha M₁).Nonempty :=
  ⟨BoundedContinuousFunction.const _ y₀, rfl, (LipschitzWith.const y₀).weaken M₁.val_nonneg⟩

private lemma convex_trajSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : E) {a : ℝ} (ha : 0 ≤ a) (M₁ : ℝ≥0) :
    Convex ℝ (trajSet y₀ ha M₁) := by
  intro γ₁ hγ₁ γ₂ hγ₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ ?_⟩
  · simp [hγ₁.1, hγ₂.1, ← add_smul, hsum]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, dist_eq_norm]
    have hsplit : (c₁ • γ₁ t₁ + c₂ • γ₂ t₁) - (c₁ • γ₁ t₂ + c₂ • γ₂ t₂) =
        c₁ • (γ₁ t₁ - γ₁ t₂) + c₂ • (γ₂ t₁ - γ₂ t₂) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hsplit]
    calc
      ‖c₁ • (γ₁ t₁ - γ₁ t₂) + c₂ • (γ₂ t₁ - γ₂ t₂)‖
          ≤ ‖c₁ • (γ₁ t₁ - γ₁ t₂)‖ + ‖c₂ • (γ₂ t₁ - γ₂ t₂)‖ := norm_add_le _ _
      _ = c₁ * dist (γ₁ t₁) (γ₁ t₂) + c₂ * dist (γ₂ t₁) (γ₂ t₂) := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₁, abs_of_nonneg hc₂, dist_eq_norm]
      _ ≤ c₁ * ((M₁ : ℝ) * dist t₁ t₂) + c₂ * ((M₁ : ℝ) * dist t₁ t₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (hγ₁.2.dist_le_mul _ _) hc₁)
            (mul_le_mul_of_nonneg_left (hγ₂.2.dist_le_mul _ _) hc₂)
      _ = (c₁ + c₂) * ((M₁ : ℝ) * dist t₁ t₂) := (add_mul _ _ _).symm
      _ = (M₁ : ℝ) * dist t₁ t₂ := by rw [hsum, one_mul]

private lemma isClosed_trajSet {E : Type*} [NormedAddCommGroup E] (y₀ : E) {a : ℝ} (ha : 0 ≤ a)
    (M₁ : ℝ≥0) : IsClosed (trajSet y₀ ha M₁) := by
  have heval_cont : ∀ t : Set.Icc (0 : ℝ) a,
      Continuous (fun γ : Set.Icc (0 : ℝ) a →ᵇ E ↦ γ t) := fun t ↦
    ((lipschitzWith_iff_dist_le_mul (K := 1)).mpr fun γ₁ γ₂ ↦ by
      simpa using BoundedContinuousFunction.dist_coe_le_dist (f := γ₁) (g := γ₂) t).continuous
  have h1 : IsClosed {γ : Set.Icc (0 : ℝ) a →ᵇ E | γ ⟨0, left_mem_Icc.mpr ha⟩ = y₀} :=
    isClosed_eq (heval_cont _) continuous_const
  have h2 : IsClosed {γ : Set.Icc (0 : ℝ) a →ᵇ E | LipschitzWith M₁ γ} := by
    have heq : {γ : Set.Icc (0 : ℝ) a →ᵇ E | LipschitzWith M₁ γ} =
        ⋂ (t₁ : Set.Icc (0 : ℝ) a) (t₂ : Set.Icc (0 : ℝ) a),
          {γ | dist (γ t₁) (γ t₂) ≤ (M₁ : ℝ) * dist t₁ t₂} := by
      ext γ
      simp only [lipschitzWith_iff_dist_le_mul, mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦
      isClosed_le ((heval_cont t₁).dist (heval_cont t₂)) continuous_const
  exact h1.inter h2

private lemma isCompact_trajSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (y₀ : E) {a : ℝ} (ha : 0 ≤ a) (M₁ : ℝ≥0) :
    IsCompact (trajSet y₀ ha M₁) := by
  have : CompactSpace (Set.Icc (0 : ℝ) a) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.arzela_ascoli₂
    (Metric.closedBall y₀ ((M₁ : ℝ) * a)) (isCompact_closedBall _ _)
    (trajSet y₀ ha M₁) (isClosed_trajSet y₀ ha M₁)
    (fun _ t hγ ↦ trajSet_mem_closedBall le_rfl hγ t)
    ((LipschitzWith.uniformEquicontinuous _ M₁ fun γ ↦ γ.property.2).equicontinuous)

private def pullF {E : Type*} [NormedAddCommGroup E] {y₀ : E} {r a : ℝ} (ha : 0 ≤ a) {M₁ : ℝ≥0}
    (hMa : (M₁ : ℝ) * a ≤ r) (F : Metric.closedBall y₀ r → Set E)
    (γ : trajSet y₀ ha M₁) (s : ℝ) : Set E :=
  F ⟨γ.val (clampIcc ha s), trajSet_mem_closedBall hMa γ.property (clampIcc ha s)⟩

private lemma lowerHemicontinuous_pullF {E : Type*} [NormedAddCommGroup E] {y₀ : E} {r a : ℝ}
    (ha : 0 ≤ a) {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r) {F : Metric.closedBall y₀ r → Set E}
    (hlhc : LowerHemicontinuous F) (γ : trajSet y₀ ha M₁) :
    LowerHemicontinuous (pullF ha hMa F γ) := by
  have hcont : Continuous (fun s : ℝ ↦ (⟨γ.val (clampIcc ha s),
      trajSet_mem_closedBall hMa γ.property (clampIcc ha s)⟩ : Metric.closedBall y₀ r)) :=
    (γ.val.continuous.comp (lipschitzWith_clampIcc ha).continuous).subtype_mk _
  exact hlhc.comp hcont

private def nemytskiiSet {E : Type*} [NormedAddCommGroup E] {y₀ : E} {r a : ℝ} (ha : 0 ≤ a)
    {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r) (F : Metric.closedBall y₀ r → Set E)
    (γ : trajSet y₀ ha M₁) : Set (Lp E 1 (volume.restrict (Set.Icc 0 a))) :=
  {u | ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)), u s ∈ pullF ha hMa F γ s}

private lemma nonempty_nemytskiiSet {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {y₀ : E} {r a M : ℝ} (ha : 0 ≤ a) {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r)
    {F : Metric.closedBall y₀ r → Set E}
    (hne : ∀ y, (F y).Nonempty) (hcl : ∀ y, IsClosed (F y))
    (hbdd : ∀ y, ∀ v ∈ F y, ‖v‖ ≤ M) (hlhc : LowerHemicontinuous F)
    (γ : trajSet y₀ ha M₁) :
    (nemytskiiSet ha hMa F γ).Nonempty := by
  have hlhc_I : LowerHemicontinuous (fun t : Set.Icc 0 a ↦ pullF ha hMa F γ t.val) :=
    (lowerHemicontinuous_pullF ha hMa hlhc γ).comp continuous_subtypeVal
  obtain ⟨u₀, hu₀_sm, hu₀_mem⟩ :=
    SetValued.exists_stronglyMeasurable_mem_of_lowerHemicontinuousOn
      (Ψ := pullF ha hMa F γ) (fun _ _ ↦ ⟨hne _, hcl _⟩) hlhc_I
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 a)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hu₀_lp : MemLp u₀ 1 μ := by
    refine MemLp.of_bound hu₀_sm.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hbdd _ (u₀ s) (hu₀_mem s hs)
  refine ⟨hu₀_lp.toLp u₀, ?_⟩
  filter_upwards [hu₀_lp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with s hcoe hs
  rw [hcoe]
  exact hu₀_mem s hs

private lemma isClosed_nemytskiiSet {E : Type*} [NormedAddCommGroup E]
    {y₀ : E} {r a : ℝ} (ha : 0 ≤ a) {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r)
    {F : Metric.closedBall y₀ r → Set E} (hcl : ∀ y, IsClosed (F y))
    (γ : trajSet y₀ ha M₁) :
    IsClosed (nemytskiiSet ha hMa F γ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro uSeq u hu_mem hu_lim
  have hinm : TendstoInMeasure (volume.restrict (Set.Icc 0 a))
      (fun n ↦ (uSeq n : ℝ → E)) atTop u :=
    MeasureTheory.tendstoInMeasure_of_tendsto_Lp hu_lim
  obtain ⟨ns, _, hae_lim⟩ := hinm.exists_seq_tendsto_ae
  have hae_mem : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
      ∀ i, uSeq (ns i) s ∈ pullF ha hMa F γ s :=
    ae_all_iff.mpr fun i ↦ hu_mem (ns i)
  filter_upwards [hae_lim, hae_mem] with s hlim hmem
  exact (hcl _).mem_of_tendsto hlim (Eventually.of_forall hmem)

private lemma isDecomposable_nemytskiiSet {E : Type*} [NormedAddCommGroup E]
    {y₀ : E} {r a : ℝ} (ha : 0 ≤ a) {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r)
    (F : Metric.closedBall y₀ r → Set E) (γ : trajSet y₀ ha M₁) :
    SetValued.IsDecomposable (nemytskiiSet ha hMa F γ) := by
  rw [SetValued.isDecomposable_iff]
  intro u hu v hv S hS
  change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
    SetValued.lpPiecewise S hS u v s ∈ pullF ha hMa F γ s
  filter_upwards [SetValued.lpPiecewise_coeFn S hS u v, hu, hv] with s hpw hus hvs
  by_cases hsS : s ∈ S <;> simp [hpw, hsS, hus, hvs]

private lemma seqLowerHemicontinuous_nemytskiiSet_borel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {y₀ : E} {r a M : ℝ} (ha : 0 ≤ a) {M₁ : ℝ≥0} (hMa : (M₁ : ℝ) * a ≤ r)
    {F : Metric.closedBall y₀ r → Set E}
    (hne : ∀ y, (F y).Nonempty) (hcl : ∀ y, IsClosed (F y))
    (hbdd : ∀ y, ∀ v ∈ F y, ‖v‖ ≤ M) (hlhc : LowerHemicontinuous F) :
    SetValued.SeqLowerHemicontinuous (nemytskiiSet ha hMa F) := by
  classical
  rw [SetValued.seqLowerHemicontinuous_iff]
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 a)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  intro γ₀ u₀ hu₀ γSeq hγSeq
  let v₀ : ℝ → E := (Lp.aestronglyMeasurable u₀).mk u₀
  have hv₀_ae : (u₀ : ℝ → E) =ᵐ[μ] v₀ := (Lp.aestronglyMeasurable u₀).ae_eq_mk
  have hv₀_meas : Measurable v₀ :=
    (Lp.aestronglyMeasurable u₀).stronglyMeasurable_mk.measurable
  have hΦ_effros : ∀ n, IsEffrosMeasurable (pullF ha hMa F (γSeq n)) := fun n U hU ↦
    ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
      (lowerHemicontinuous_pullF ha hMa hlhc (γSeq n))) U hU).measurableSet
  have hcast : ∀ n, ∃ σ : ℕ → ℝ → E, (∀ k, Measurable (σ k)) ∧
      (∀ k s, σ k s ∈ pullF ha hMa F (γSeq n) s) ∧
      ∀ s, pullF ha hMa F (γSeq n) s = closure (Set.range fun k ↦ σ k s) :=
    fun n ↦ MeasureTheory.exists_castaing_seq (fun _ ↦ hne _) (fun _ ↦ hcl _) (hΦ_effros n)
  choose σ hσ_meas hσ_mem hσ_cl using hcast
  let d : ℕ → ℝ → ℝ := fun n s ↦ ⨅ k : ℕ, dist (v₀ s) (σ n k s)
  have hd_meas : ∀ n, Measurable (d n) := fun n ↦
    Measurable.isGLB (fun k ↦ hv₀_meas.dist (hσ_meas n k))
      (fun s ↦ isGLB_ciInf ⟨0, forall_mem_range.mpr fun _ ↦ dist_nonneg⟩)
  have hex : ∀ n s, ∃ k : ℕ, dist (v₀ s) (σ n k s) < d n s + 1 / ((n : ℝ) + 1) := fun n s ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (d n s) (by positivity))
  let w : ℕ → ℝ → E := fun n s ↦ σ n (Nat.find (hex n s)) s
  have hw_meas : ∀ n, Measurable (w n) := fun n ↦
    Measurable.find (hσ_meas n)
      (fun k ↦ measurableSet_lt (hv₀_meas.dist (hσ_meas n k)) ((hd_meas n).add measurable_const))
      (hex n)
  have hw_mem : ∀ n s, w n s ∈ pullF ha hMa F (γSeq n) s := fun n s ↦
    hσ_mem n (Nat.find (hex n s)) s
  have hw_dist : ∀ n s, dist (v₀ s) (w n s) < d n s + 1 / ((n : ℝ) + 1) := fun n s ↦
    Nat.find_spec (hex n s)
  have hw_lp : ∀ n, MemLp (w n) 1 μ := fun n ↦
    MemLp.of_bound (stronglyMeasurable_iff_measurable.mpr (hw_meas n)).aestronglyMeasurable M
      (Eventually.of_forall fun s ↦ hbdd _ (w n s) (hw_mem n s))
  let uSeq : ℕ → Lp E 1 μ := fun n ↦ (hw_lp n).toLp (w n)
  refine ⟨uSeq, ?_, Eventually.of_forall fun n ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n, ‖uSeq n - u₀‖ = ∫ s, ‖w n s - v₀ s‖ ∂μ := by
      intro n
      have hae_sub : (fun s ↦ ‖(uSeq n - u₀ : Lp E 1 μ) s‖) =ᵐ[μ] fun s ↦ ‖w n s - v₀ s‖ := by
        filter_upwards [Lp.coeFn_sub (uSeq n) u₀, (hw_lp n).coeFn_toLp, hv₀_ae]
          with s hsub hwn hv0
        have hsub' : (uSeq n - u₀ : Lp E 1 μ) s = uSeq n s - u₀ s := hsub
        rw [hsub', hwn, hv0]
      rw [L1.norm_def, ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        integral_congr_ae hae_sub]
    simp_rw [hnorm_eq]
    have hlim_ae : ∀ᵐ s ∂μ, Tendsto (fun n ↦ ‖w n s - v₀ s‖) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hu₀, hv₀_ae] with s hu₀_s hv₀_s
      have hv₀_mem : v₀ s ∈ pullF ha hMa F γ₀ s := hv₀_s ▸ hu₀_s
      have hpt_lim : Tendsto (fun n ↦ (⟨(γSeq n).val (clampIcc ha s),
          trajSet_mem_closedBall hMa (γSeq n).property (clampIcc ha s)⟩ : Metric.closedBall y₀ r))
          atTop (𝓝 ⟨γ₀.val (clampIcc ha s),
            trajSet_mem_closedBall hMa γ₀.property (clampIcc ha s)⟩) := by
        have hγ_val : Tendsto (fun n ↦ (γSeq n).val) atTop (𝓝 γ₀.val) :=
          continuous_subtypeVal.continuousAt.tendsto.comp hγSeq
        exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ by
            rw [Subtype.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist _)
          (tendsto_iff_dist_tendsto_zero.mp hγ_val)
      obtain ⟨y, hy_lim, hy_mem⟩ :=
        (SetValued.seqLowerHemicontinuous_iff.mp hlhc.seqLowerHemicontinuous)
          _ (v₀ s) hv₀_mem _ hpt_lim
      have hd_le_of_mem : ∀ n, y n ∈ pullF ha hMa F (γSeq n) s → d n s ≤ dist (v₀ s) (y n) := by
        intro n hyn
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        rw [hσ_cl n s, Metric.mem_closure_iff] at hyn
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hyn ε hε
        have hci : d n s ≤ dist (v₀ s) (σ n k s) :=
          ciInf_le ⟨0, forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ k
        have htri := dist_triangle (v₀ s) (y n) (σ n k s)
        dsimp only at hk
        linarith
      have hmaj : ∀ᶠ n in atTop,
          ‖w n s - v₀ s‖ ≤ dist (v₀ s) (y n) + 1 / ((n : ℝ) + 1) := by
        filter_upwards [hy_mem] with n hyn
        rw [← dist_eq_norm, dist_comm]
        linarith [hw_dist n s, hd_le_of_mem n hyn]
      have hzero : Tendsto (fun n : ℕ ↦ dist (v₀ s) (y n) + 1 / ((n : ℝ) + 1))
          atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n ↦ dist (v₀ s) (y n)) atTop (𝓝 0) := by
          simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hy_lim
        simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hmaj hzero
    have hdom : ∀ n, ∀ᵐ s ∂μ, ‖‖w n s - v₀ s‖‖ ≤ 2 * M := by
      intro n
      filter_upwards [hu₀, hv₀_ae] with s hu₀_s hv₀_s
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 : ‖w n s‖ ≤ M := hbdd _ (w n s) (hw_mem n s)
      have h2 : ‖v₀ s‖ ≤ M := hbdd _ (v₀ s) (hv₀_s ▸ hu₀_s)
      calc
        ‖w n s - v₀ s‖ ≤ ‖w n s‖ + ‖v₀ s‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := (two_mul M).symm
    have hmeas_norm : ∀ n, AEStronglyMeasurable (fun s ↦ ‖w n s - v₀ s‖) μ := fun n ↦
      (((stronglyMeasurable_iff_measurable.mpr (hw_meas n)).sub
        (stronglyMeasurable_iff_measurable.mpr hv₀_meas)).norm).aestronglyMeasurable
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
      hmeas_norm (integrable_const (2 * M)) hdom hlim_ae
    simpa [MeasureTheory.integral_zero] using h
  · change ∀ᵐ s ∂μ, uSeq n s ∈ pullF ha hMa F (γSeq n) s
    filter_upwards [(hw_lp n).coeFn_toLp] with s hs
    rw [hs]
    exact hw_mem n s

end BressanInternal

/-! ## Bressan's Local Existence Theorem -/

section LocalExistence

/-- **Bressan's non-convex differential inclusion existence theorem** on a closed ball: let `E` be
a finite-dimensional real normed space, `y₀ : E`, `0 < r`, `0 ≤ M`, and
`F : Metric.closedBall y₀ r → Set E` be a lower hemicontinuous correspondence whose values are
nonempty, closed, and uniformly bounded in norm by `M`. Then there exist a horizon `a > 0`, a
Lipschitz constant `L : ℝ≥0`, and a curve `φ : ℝ → E` with `φ 0 = y₀`,
`φ '' Set.Icc 0 a ⊆ Metric.closedBall y₀ r`, `LipschitzWith L φ`, `ODE.IsAbsolutelyContinuousOn`
on `[0, a]`, and `deriv φ s ∈ F ⟨φ s, hs⟩` almost everywhere on `Set.Icc 0 a`. -/
theorem exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (y₀ : E) {r : ℝ} (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (F : Metric.closedBall y₀ r → Set E)
    (hne : ∀ y : Metric.closedBall y₀ r, (F y).Nonempty)
    (hcl : ∀ y : Metric.closedBall y₀ r, IsClosed (F y))
    (hbdd : ∀ y : Metric.closedBall y₀ r, ∀ v ∈ F y, ‖v‖ ≤ M)
    (hlhc : LowerHemicontinuous F) :
    ∃ (a : ℝ) (L : ℝ≥0) (φ : ℝ → E),
      0 < a ∧
      φ 0 = y₀ ∧
      (∀ s ∈ Set.Icc 0 a, φ s ∈ Metric.closedBall y₀ r) ∧
      LipschitzWith L φ ∧
      IsAbsolutelyContinuousOn φ 0 a ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
        ∃ hs : φ s ∈ Metric.closedBall y₀ r,
          HasDerivAt φ (deriv φ s) s ∧ deriv φ s ∈ F ⟨φ s, hs⟩ := by
  let M₁ : ℝ≥0 := ⟨M + 1, add_nonneg hM zero_le_one⟩
  have hM₁_pos : 0 < (M₁ : ℝ) := add_pos_of_nonneg_of_pos hM zero_lt_one
  have hM_le : M ≤ (M₁ : ℝ) := le_add_of_nonneg_right zero_le_one
  let a : ℝ := r / (M₁ : ℝ)
  have ha : 0 < a := div_pos hr hM₁_pos
  have hMa : (M₁ : ℝ) * a ≤ r := (mul_div_cancel₀ r hM₁_pos.ne').le
  let I := Set.Icc (0 : ℝ) a
  let μ : Measure ℝ := volume.restrict I
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hK_compact : IsCompact (trajSet y₀ ha.le M₁) := isCompact_trajSet y₀ ha.le M₁
  have : CompactSpace (trajSet y₀ ha.le M₁) := isCompact_iff_compactSpace.mp hK_compact
  have hℱ_lhc : LowerHemicontinuous (nemytskiiSet ha.le hMa F) := by
    let mE : MeasurableSpace E := borel E
    have hmE : @BorelSpace E _ mE := ⟨rfl⟩
    exact (@seqLowerHemicontinuous_nemytskiiSet_borel E _ _ _ mE hmE
      y₀ r a M ha.le M₁ hMa F hne hcl hbdd hlhc).lowerHemicontinuous
  obtain ⟨g, hg_cont, hg_mem⟩ :=
    SetValued.exists_continuous_selection_lp_of_lowerHemicontinuous ha.le M
      (fun γ ↦ ⟨nonempty_nemytskiiSet ha.le hMa hne hcl hbdd hlhc γ,
        isClosed_nemytskiiSet ha.le hMa hcl γ⟩)
      (fun γ u hu ↦ by
        filter_upwards [hu] with s hs
        exact hbdd _ (u s) hs)
      (fun γ ↦ isDecomposable_nemytskiiSet ha.le hMa F γ)
      hℱ_lhc
  have hg_int : ∀ γ : trajSet y₀ ha.le M₁, IntervalIntegrable (g γ : ℝ → E) volume 0 a := fun γ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr (L1.integrable_coeFn (g γ))
  let TFun : trajSet y₀ ha.le M₁ → I → E := fun γ t ↦ y₀ + ∫ s in (0 : ℝ)..t.val, g γ s
  have hTFun_lip : ∀ γ, LipschitzWith M₁ (TFun γ) := by
    intro γ
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    have ht₁_u : t₁.val ∈ Set.uIcc 0 a := (Set.uIcc_of_le ha.le).symm ▸ t₁.property
    have ht₂_u : t₂.val ∈ Set.uIcc 0 a := (Set.uIcc_of_le ha.le).symm ▸ t₂.property
    have h0_t₁ : IntervalIntegrable (g γ : ℝ → E) volume 0 t₁.val :=
      (hg_int γ).mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht₁_u)
    have ht₁_t₂ : IntervalIntegrable (g γ : ℝ → E) volume t₁.val t₂.val :=
      (hg_int γ).mono_set (Set.uIcc_subset_uIcc ht₁_u ht₂_u)
    have hsub : TFun γ t₂ - TFun γ t₁ = ∫ s in t₁.val..t₂.val, g γ s := by
      dsimp only [TFun]
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals h0_t₁ ht₁_t₂, add_sub_cancel_left]
    rw [dist_comm, dist_eq_norm, hsub, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    have hae_uIoc : ∀ᵐ s ∂volume, s ∈ Set.uIoc t₁.val t₂.val → ‖g γ s‖ ≤ (M₁ : ℝ) := by
      have hae_I := (ae_restrict_iff' measurableSet_Icc).mp (hg_mem γ)
      filter_upwards [hae_I] with s hs hmem
      have hsub_s : Set.uIoc t₁.val t₂.val ⊆ Set.Icc 0 a :=
        Set.uIoc_subset_uIcc.trans (by
          rw [← Set.uIcc_of_le ha.le]
          exact Set.uIcc_subset_uIcc ht₁_u ht₂_u)
      exact (hbdd _ (g γ s) (hs (hsub_s hmem))).trans hM_le
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_uIoc
  let Tbcf : trajSet y₀ ha.le M₁ → (I →ᵇ E) := fun γ ↦
    BoundedContinuousFunction.mkOfCompact ⟨TFun γ, (hTFun_lip γ).continuous⟩
  have hTbcf_mem : ∀ γ, Tbcf γ ∈ trajSet y₀ ha.le M₁ := by
    intro γ
    refine ⟨?_, hTFun_lip γ⟩
    change y₀ + ∫ s in (0 : ℝ)..(0 : ℝ), g γ s = y₀
    simp
  have hTbcf_cont : Continuous Tbcf := by
    rw [Metric.continuous_iff]
    intro γ₀ ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun γ hγ ↦ lt_of_le_of_lt ?_ (hball hγ)⟩
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t ↦ ?_
    have ht_u : t.val ∈ Set.uIcc 0 a := (Set.uIcc_of_le ha.le).symm ▸ t.property
    have hsub_u : Set.uIcc 0 t.val ⊆ Set.uIcc 0 a := Set.uIcc_subset_uIcc left_mem_uIcc ht_u
    have hint1 : IntervalIntegrable (g γ : ℝ → E) volume 0 t.val := (hg_int γ).mono_set hsub_u
    have hint2 : IntervalIntegrable (g γ₀ : ℝ → E) volume 0 t.val := (hg_int γ₀).mono_set hsub_u
    change dist (y₀ + ∫ s in (0 : ℝ)..t.val, g γ s) (y₀ + ∫ s in (0 : ℝ)..t.val, g γ₀ s) ≤
      dist (g γ) (g γ₀)
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_of_le t.property.1]
    have hint_diff : IntegrableOn (fun s ↦ ‖g γ s - g γ₀ s‖) I volume :=
      ((L1.integrable_coeFn (g γ)).sub (L1.integrable_coeFn (g γ₀))).norm
    have hae_sub : (fun s ↦ ‖g γ s - g γ₀ s‖) =ᵐ[μ]
        fun s ↦ ‖(g γ - g γ₀ : Lp E 1 μ) s‖ := by
      filter_upwards [Lp.coeFn_sub (g γ) (g γ₀)] with s hs
      have hs' : (g γ - g γ₀ : Lp E 1 μ) s = g γ s - g γ₀ s := hs
      rw [hs']
    calc
      ‖∫ s in Set.Ioc 0 t.val, (g γ s - g γ₀ s)‖
          ≤ ∫ s in Set.Ioc 0 t.val, ‖g γ s - g γ₀ s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in I, ‖g γ s - g γ₀ s‖ :=
          setIntegral_mono_set hint_diff (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans t.property.2⟩)
      _ = ∫ s, ‖(g γ - g γ₀ : Lp E 1 μ) s‖ ∂μ := integral_congr_ae hae_sub
      _ = ‖g γ - g γ₀‖ := by
          rw [L1.norm_def, ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      _ = dist (g γ) (g γ₀) := (dist_eq_norm _ _).symm
  let Top : C(trajSet y₀ ha.le M₁, trajSet y₀ ha.le M₁) :=
    ⟨fun γ ↦ ⟨Tbcf γ, hTbcf_mem γ⟩, hTbcf_cont.subtype_mk hTbcf_mem⟩
  obtain ⟨γStar, hfp⟩ := TauCeti.schauderFixedPoint_compactConvex hK_compact
    (convex_trajSet y₀ ha.le M₁) (nonempty_trajSet y₀ ha.le M₁) Top
  have hfp_eq : ∀ t : I, γStar.val t = y₀ + ∫ s in (0 : ℝ)..t.val, g γStar s := fun t ↦ by
    have h1 : (Top γStar).val t = γStar.val t :=
        congrArg (fun x : trajSet y₀ ha.le M₁ ↦ x.val t) hfp
    exact h1.symm
  let φ : ℝ → E := fun s ↦ γStar.val (clampIcc ha.le s)
  have hφ0 : φ 0 = y₀ := by
    dsimp only [φ]
    rw [clampIcc_zero ha.le]
    exact γStar.property.1
  have hφ_ball : ∀ s ∈ I, φ s ∈ Metric.closedBall y₀ r :=
    fun s _ ↦ trajSet_mem_closedBall hMa γStar.property (clampIcc ha.le s)
  have hφ_lip : LipschitzWith M₁ φ :=
    (mul_one M₁) ▸ γStar.property.2.comp (lipschitzWith_clampIcc ha.le)
  have hφ_rep : ∀ t ∈ I, φ t = φ 0 + ∫ s in (0 : ℝ)..t, g γStar s := by
    intro t ht
    rw [hφ0]
    dsimp only [φ]
    rw [clampIcc_eq_of_mem ha.le ht]
    exact hfp_eq ⟨t, ht⟩
  refine ⟨a, M₁, φ, ha, hφ0, hφ_ball, hφ_lip, ⟨g γStar, hg_int γStar, hφ_rep⟩, ?_⟩
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ha.le (hg_int γStar) hφ_rep,
    hg_mem γStar, ae_restrict_mem measurableSet_Icc] with s hderiv hmem hsI
  have hs_ball : φ s ∈ Metric.closedBall y₀ r := hφ_ball s hsI
  refine ⟨hs_ball, ?_, ?_⟩
  · rwa [hderiv.deriv]
  · rw [hderiv.deriv]
    have hsub_eq : (⟨φ s, hs_ball⟩ : Metric.closedBall y₀ r) =
        ⟨γStar.val (clampIcc ha.le s), trajSet_mem_closedBall hMa γStar.property
            (clampIcc ha.le s)⟩ :=
      Subtype.ext rfl
    rwa [hsub_eq]

/-- **Bressan's non-convex differential inclusion existence theorem** (ambient-space formulation):
if `F : E → Set E` on a finite-dimensional real normed space `E` is lower hemicontinuous on
`Metric.closedBall y₀ r` (`0 < r`) with nonempty, closed, uniformly `M`-bounded values on the
ball, then there exist `a > 0`, `L : ℝ≥0`, and a globally `L`-Lipschitz curve `φ : ℝ → E`,
absolutely continuous on `[0, a]`, with `φ 0 = y₀`, `φ '' Set.Icc 0 a ⊆ Metric.closedBall y₀ r`,
and `deriv φ s ∈ F (φ s)` almost everywhere on `Set.Icc 0 a`. -/
theorem exists_lipschitzWith_deriv_mem_of_lowerHemicontinuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (y₀ : E) {r : ℝ} (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (F : E → Set E)
    (hne : ∀ y ∈ Metric.closedBall y₀ r, (F y).Nonempty)
    (hcl : ∀ y ∈ Metric.closedBall y₀ r, IsClosed (F y))
    (hbdd : ∀ y ∈ Metric.closedBall y₀ r, ∀ v ∈ F y, ‖v‖ ≤ M)
    (hlhc : LowerHemicontinuousOn F (Metric.closedBall y₀ r)) :
    ∃ (a : ℝ) (L : ℝ≥0) (φ : ℝ → E),
      0 < a ∧
      φ 0 = y₀ ∧
      (∀ s ∈ Set.Icc 0 a, φ s ∈ Metric.closedBall y₀ r) ∧
      LipschitzWith L φ ∧
      IsAbsolutelyContinuousOn φ 0 a ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
        HasDerivAt φ (deriv φ s) s ∧ deriv φ s ∈ F (φ s) := by
  obtain ⟨a, L, φ, ha, hφ0, hball, hlip, hac, hae⟩ :=
    exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous y₀ hr hM
      ((Metric.closedBall y₀ r).domRestrict F)
      (fun y ↦ hne y.val y.property) (fun y ↦ hcl y.val y.property) (fun y ↦ hbdd y.val y.property)
      (lowerHemicontinuous_restrict_iff.mpr hlhc)
  refine ⟨a, L, φ, ha, hφ0, hball, hlip, hac, ?_⟩
  filter_upwards [hae] with s ⟨_, hderiv, hmem⟩
  exact ⟨hderiv, hmem⟩

end LocalExistence

/-! ## Concrete Benchmarks and Sharpness Examples -/

section Benchmarks

/-- **Non-convex two-point velocity benchmark**: on `ℝ` with `y₀ = 0` and `r = 1`, the constant
bang-bang correspondence `F(y) = {-1, 1}` has genuinely non-convex values yet satisfies all
hypotheses of `ODE.exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous`, yielding a Lipschitz
absolutely continuous solution `φ` with `|deriv φ s| = 1` almost everywhere on `[0, a]`. -/
theorem witness_bressan_nonconvex_twoPoint_real :
    let F : Metric.closedBall (0 : ℝ) 1 → Set ℝ := fun _ ↦ {-1, 1}
    ¬ Convex ℝ (F ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ∧
      ∃ (a : ℝ) (L : ℝ≥0) (φ : ℝ → ℝ),
        0 < a ∧
        φ 0 = 0 ∧
        (∀ s ∈ Set.Icc 0 a, φ s ∈ Metric.closedBall (0 : ℝ) 1) ∧
        LipschitzWith L φ ∧
        IsAbsolutelyContinuousOn φ 0 a ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
          HasDerivAt φ (deriv φ s) s ∧ |deriv φ s| = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hconv
    have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ ({-1, 1} : Set ℝ) :=
      hconv (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hmid
  · obtain ⟨a, L, φ, ha, hφ0, hball, hlip, hac, hae⟩ :=
      exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous (0 : ℝ) zero_lt_one zero_le_one
        (fun _ ↦ ({-1, 1} : Set ℝ))
        (fun _ ↦ ⟨-1, by simp⟩)
        (fun _ ↦ (Set.toFinite _).isClosed)
        (fun _ v hv ↦ by
          rcases hv with rfl | h1
          · norm_num
          · rw [Set.mem_singleton_iff.mp h1]; norm_num)
        LowerHemicontinuous.const
    refine ⟨a, L, φ, ha, hφ0, hball, hlip, hac, ?_⟩
    filter_upwards [hae] with s ⟨_, hderiv, hmem⟩
    refine ⟨hderiv, ?_⟩
    rcases hmem with h | h
    · simp [h]
    · simp [Set.mem_singleton_iff.mp h]

/-- **Sharpness of lower hemicontinuity**: for the discontinuous-sign correspondence
`F y := if y ≤ 0 then {1} else {-1}` on `ℝ`, every value `F y` is nonempty, compact, and bounded
in norm by `1`, but `F` is not lower hemicontinuous on `Metric.closedBall 0 1`, and there exist no
`a > 0` and `φ : ℝ → ℝ` with `ODE.IsAbsolutelyContinuousOn φ 0 a`, `φ 0 = 0`, and
`deriv φ s ∈ F (φ s)` almost everywhere on `Set.Icc 0 a`. -/
theorem not_exists_caratheodory_sol_discontinuous_sign_real :
    let F : ℝ → Set ℝ := fun y ↦ if y ≤ 0 then {1} else {-1}
    (∀ y : ℝ, (F y).Nonempty ∧ IsCompact (F y) ∧ ∀ v ∈ F y, ‖v‖ ≤ 1) ∧
      ¬ LowerHemicontinuousOn F (Metric.closedBall (0 : ℝ) 1) ∧
      ¬ ∃ (a : ℝ) (φ : ℝ → ℝ),
          0 < a ∧
          IsAbsolutelyContinuousOn φ 0 a ∧
          φ 0 = 0 ∧
          ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)), deriv φ s ∈ F (φ s) := by
  dsimp only
  set F : ℝ → Set ℝ := fun y ↦ if y ≤ 0 then {1} else {-1}
  refine ⟨?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ≤ 0
    · simp [hy]
    · simp [hy]
  · intro hlhc
    have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := Metric.mem_closedBall_self zero_le_one
    have h1F0 : (1 : ℝ) ∈ F 0 := by
      change (1 : ℝ) ∈ if (0 : ℝ) ≤ 0 then {1} else {-1}
      split_ifs with h0le
      · exact Set.mem_singleton 1
      · exact absurd le_rfl h0le
    have hnhds : ∀ᶠ y in 𝓝[Metric.closedBall (0 : ℝ) 1] 0, (F y ∩ Set.Ioi 0).Nonempty :=
      (lowerHemicontinuousWithinAt_iff.mp (hlhc 0 h0)) (Set.Ioi 0) isOpen_Ioi
        ⟨1, h1F0, zero_lt_one⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hnhds
    let y : ℝ := min (δ / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by norm_num)
    have hy_ball : y ∈ Metric.ball (0 : ℝ) δ ∩ Metric.closedBall (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
        exact (min_le_right _ _).trans (by norm_num)
    obtain ⟨z, hzF, hz_pos⟩ := hsub hy_ball
    have hynot : ¬ y ≤ 0 := not_le_of_gt hy_pos
    simp only [F, hynot, ↓reduceIte, Set.mem_singleton_iff] at hzF
    linarith [Set.mem_Ioi.mp hz_pos]
  · rintro ⟨a, φ, ha, hac, hφ0, hmem⟩
    have hcont : ContinuousOn φ (Set.Icc 0 a) := hac.continuousOn ha.le
    obtain ⟨v, hv_int, hrep⟩ := hac
    have hae_v : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)), v s ∈ F (φ s) := by
      filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ha.le hv_int hrep, hmem]
        with s hderiv hsF
      rwa [hderiv.deriv] at hsF
    have hnonpos : ∀ t ∈ Set.Icc 0 a, φ t ≤ 0 := by
      intro t₀ ht₀
      by_contra hpos_neg
      have ht₀_pos : 0 < φ t₀ := lt_of_not_ge hpos_neg
      let S : Set ℝ := {t ∈ Set.Icc 0 t₀ | φ t ≤ 0}
      have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₀.1⟩, hφ0.le⟩
      have hS_ne : S.Nonempty := ⟨0, h0S⟩
      have hS_bdd : BddAbove S := ⟨t₀, fun _ ht ↦ ht.1.2⟩
      let t₁ : ℝ := sSup S
      have ht₁_ge : 0 ≤ t₁ := le_csSup hS_bdd h0S
      have ht₁_le : t₁ ≤ t₀ := csSup_le hS_ne fun _ ht ↦ ht.1.2
      have ht₁_Icc : t₁ ∈ Set.Icc 0 a := ⟨ht₁_ge, ht₁_le.trans ht₀.2⟩
      have hφt₁ : φ t₁ ≤ 0 := by
        by_contra hφt₁_neg
        have hφt₁_pos : 0 < φ t₁ := lt_of_not_ge hφt₁_neg
        have hcont_t₁ : ContinuousWithinAt φ (Set.Icc 0 t₀) t₁ :=
          (hcont.mono (Set.Icc_subset_Icc_right ht₀.2)) t₁ ⟨ht₁_ge, ht₁_le⟩
        obtain ⟨δ, hδ, hδ_pos⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
          (hcont_t₁.eventually (Ioi_mem_nhds hφt₁_pos))
        have hS_le : ∀ t ∈ S, t ≤ t₁ - δ / 2 := by
          intro t htS
          by_contra hlt_neg
          have hball_t : t ∈ Metric.ball t₁ δ ∩ Set.Icc 0 t₀ := by
            refine ⟨?_, htS.1⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have hle_t₁ : t ≤ t₁ := le_csSup hS_bdd htS
            exact ⟨by linarith, by linarith⟩
          have hpos_t : 0 < φ t := Set.mem_Ioi.mp (hδ_pos hball_t)
          linarith [htS.2]
        linarith [csSup_le hS_ne hS_le]
      have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_le fun heq ↦ by linarith [heq ▸ hφt₁]
      have hpos_Ioc : ∀ s ∈ Set.Ioc t₁ t₀, 0 < φ s := by
        intro s hs
        by_contra hs_le_neg
        have hsS : s ∈ S := ⟨⟨ht₁_ge.trans hs.1.le, hs.2⟩, le_of_not_gt hs_le_neg⟩
        linarith [le_csSup hS_bdd hsS, hs.1]
      have hae_neg1 : ∀ᵐ s ∂(volume.restrict (Set.Ioc t₁ t₀)), v s = -1 := by
        have hsub_Ioc : Set.Ioc t₁ t₀ ⊆ Set.Icc 0 a :=
          fun s hs ↦ ⟨ht₁_ge.trans hs.1.le, hs.2.trans ht₀.2⟩
        have hae_Ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc t₁ t₀)), v s ∈ F (φ s) :=
          ae_restrict_of_ae_restrict_of_subset hsub_Ioc hae_v
        filter_upwards [hae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hsF hs_mem
        have hnot_le : ¬ φ s ≤ 0 := not_le_of_gt (hpos_Ioc s hs_mem)
        simpa [F, hnot_le] using hsF
      have ht₁_u : t₁ ∈ Set.uIcc 0 a := by rwa [Set.uIcc_of_le ha.le]
      have ht₀_u : t₀ ∈ Set.uIcc 0 a := by rwa [Set.uIcc_of_le ha.le]
      have h0_t₁ : IntervalIntegrable v volume 0 t₁ :=
        hv_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht₁_u)
      have ht₁_t₀ : IntervalIntegrable v volume t₁ t₀ :=
        hv_int.mono_set (Set.uIcc_subset_uIcc ht₁_u ht₀_u)
      have hdiff : φ t₀ - φ t₁ = -(t₀ - t₁) := by
        rw [hrep t₀ ht₀, hrep t₁ ht₁_Icc, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals h0_t₁ ht₁_t₀, add_sub_cancel_left,
          intervalIntegral.integral_of_le ht₁_le, integral_congr_ae hae_neg1]
        simp [Real.volume_real_Ioc_of_le ht₁_le]
      linarith
    have hae_one : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)), v s = 1 := by
      filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc] with s hsF hsI
      have hle : φ s ≤ 0 := hnonpos s hsI
      simpa [F, hle] using hsF
    have hφa_eq : φ a = a := by
      have ha_Icc : a ∈ Set.Icc 0 a := right_mem_Icc.mpr ha.le
      have hae_Ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 a)), v s = 1 :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_one
      rw [hrep a ha_Icc, hφ0, zero_add, intervalIntegral.integral_of_le ha.le,
        integral_congr_ae hae_Ioc]
      simp [Real.volume_real_Ioc_of_le ha.le]
    linarith [hnonpos a (right_mem_Icc.mpr ha.le)]

end Benchmarks

end ODE
