module

public import PaperLib.Probability.Martingale.OptionalStopping.Basic
public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Doob's Optional Stopping Theorem under Boundedness and Bounded Increments

This module proves Doob's optional stopping theorem for discrete-time real-valued martingales
under the three classical sufficient conditions (Williams, *Probability with Martingales*,
Theorem 10.10):
1. Bounded stopping time `τ ≤ N`.
2. Uniformly bounded martingale `|X m ω| ≤ C` and almost surely finite stopping time `τ < ⊤`.
3. Uniformly bounded increments `|X (m + 1) ω - X m ω| ≤ K` and integrable stopping time
   `𝔼[τ] < ∞`.

All three cases follow from bounded-horizon optional stopping at `min τ N` together with
Lebesgue's dominated convergence theorem.

## References

* Simon Blatt, Uta Freiberg, Vladimir Shikhman, *Mathematics of Family Planning in Talmud*,
  arXiv:2408.09387 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section OptionalStoppingClassical

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞}

private lemma abs_apply_le_of_bdd_increments {K : ℝ}
    (hinc : ∀ m ω, |X (m + 1) ω - X m ω| ≤ K) (m : ℕ) (ω : Ω) :
    |X m ω| ≤ |X 0 ω| + max K 0 * (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htri : |X (m + 1) ω| ≤ |X m ω| + |X (m + 1) ω - X m ω| := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        abs_add_le (X m ω) (X (m + 1) ω - X m ω)
    have hk : |X (m + 1) ω - X m ω| ≤ max K 0 := (hinc m ω).trans (le_max_left K 0)
    push_cast
    linarith

private lemma tendsto_stoppedValue_minStoppingTime_of_ne_top
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ stoppedValue X
      (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) ω) atTop
      (𝓝 (stoppedValueAtTop X ℱ μ τ ω)) := by
  filter_upwards [hfin] with ω hω
  lift τ ω to ℕ using hω with k hk
  have hval : stoppedValueAtTop X ℱ μ τ ω = X k ω :=
    stoppedValueAtTop_of_eq_coe hk.symm
  rw [hval]
  refine tendsto_atTop_of_eventually_const (i₀ := k) fun N hN ↦ ?_
  have hmin : minStoppingTime τ N ω = k := by
    rw [minStoppingTime_of_le (hk ▸ ENat.natCast_le_natCast.mpr hN), ← hk, ENat.toNat_natCast]
  rw [stoppedValue_minStoppingTime, hmin]

private lemma aestronglyMeasurable_stoppedValue_minStoppingTime
    (hX : StronglyAdapted ℱ X) (hτ : IsStoppingTime ℱ τ) (N : ℕ) :
    AEStronglyMeasurable (stoppedValue X
      (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞))) μ := by
  have hadp : StronglyAdapted ℱ
      (stoppedProcess X (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞))) :=
    hX.stoppedProcess_of_discrete (isStoppingTime_minStoppingTime hτ N)
  have hsm : StronglyMeasurable[ℱ N]
      (stoppedProcess X (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) N) := hadp N
  have heq : stoppedProcess X (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) N =
      stoppedValue X (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) := by
    ext ω
    have hle : min (N : WithTop ℕ) (minStoppingTime τ N ω : WithTop ℕ) =
        (minStoppingTime τ N ω : WithTop ℕ) :=
      min_eq_right (WithTop.coe_le_coe.mpr (minStoppingTime_le τ N ω))
    exact congrArg (fun idx ↦ X idx ω) (congrArg WithTop.untopA hle)
  rw [← heq]
  exact (hsm.mono (ℱ.le N)).aestronglyMeasurable

/-- **Doob's optional stopping theorem, Case (i) (integrability)**: if `X` is a discrete-time
real martingale and `τ ≤ N` is a bounded stopping time, then `stoppedValueAtTop X ℱ μ τ` is
integrable. -/
theorem Martingale.integrable_stoppedValueAtTop_of_bdd_stoppingTime
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {N : ℕ}
    (hbdd : ∀ ω, τ ω ≤ (N : ℕ∞)) :
    Integrable (stoppedValueAtTop X ℱ μ τ) μ := by
  rw [stoppedValueAtTop_eq_stoppedValue_of_le_const hbdd]
  exact integrable_stoppedValue ℕ hτ hX.integrable hbdd

/-- **Doob's optional stopping theorem, Case (i) (`stoppedValueAtTop`)**: if `X` is a discrete-time
real martingale and `τ ≤ N` is a bounded stopping time, then
`∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValueAtTop_eq_of_bdd_stoppingTime
    [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {N : ℕ}
    (hbdd : ∀ ω, τ ω ≤ (N : ℕ∞)) :
    ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  rw [stoppedValueAtTop_eq_stoppedValue_of_le_const hbdd]
  have heq : stoppedValue X τ =
      stoppedValue X (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) := by
    ext ω
    have hmin : (minStoppingTime τ N ω : ℕ∞) = τ ω := by
      rw [coe_minStoppingTime, min_eq_left (hbdd ω)]
    simp [stoppedValue, hmin]
  rw [heq]
  exact hX.integral_stoppedValue_min_eq hτ N

/-- **Doob's optional stopping theorem, Case (i) (`stoppedValue`)**: for a bounded stopping time
`τ ≤ N`, `∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValue_eq_of_bdd_stoppingTime
    [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {N : ℕ}
    (hbdd : ∀ ω, τ ω ≤ (N : ℕ∞)) :
    ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  rw [← stoppedValueAtTop_eq_stoppedValue_of_le_const hbdd]
  exact hX.integral_stoppedValueAtTop_eq_of_bdd_stoppingTime hτ hbdd

/-- **Doob's optional stopping theorem, Case (ii) (integrability)**: on a finite measure space, if
`X` is a uniformly bounded real martingale (`|X m ω| ≤ C`) and `τ` is an almost surely finite
stopping time, then `stoppedValueAtTop X ℱ μ τ` is integrable. -/
theorem Martingale.integrable_stoppedValueAtTop_of_bdd_process
    [IsFiniteMeasure μ] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {C : ℝ}
    (hbdd : ∀ m ω, |X m ω| ≤ C) (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Integrable (stoppedValueAtTop X ℱ μ τ) μ := by
  have hae := tendsto_stoppedValue_minStoppingTime_of_ne_top (X := X) (ℱ := ℱ) hfin
  have haes : AEStronglyMeasurable (stoppedValueAtTop X ℱ μ τ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (aestronglyMeasurable_stoppedValue_minStoppingTime hX.stronglyAdapted hτ) hae
  refine Integrable.of_bound haes (max C 0) ?_
  filter_upwards [hae] with ω hω
  have hle : ∀ N : ℕ, ‖stoppedValue X
      (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) ω‖ ≤ max C 0 := fun N ↦ by
    rw [stoppedValue_minStoppingTime, Real.norm_eq_abs]
    exact (hbdd _ _).trans (le_max_left C 0)
  exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hω) hle

/-- **Doob's optional stopping theorem, Case (ii) (`stoppedValueAtTop`)**: on a finite measure
space, if `X` is a uniformly bounded real martingale and `τ` is an almost surely finite stopping
time, then `∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValueAtTop_eq_of_bdd_process
    [IsFiniteMeasure μ] [SigmaFiniteFiltration μ ℱ]
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {C : ℝ}
    (hbdd : ∀ m ω, |X m ω| ≤ C) (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have hae := tendsto_stoppedValue_minStoppingTime_of_ne_top (X := X) (ℱ := ℱ) hfin
  have ht := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ max C 0)
    (aestronglyMeasurable_stoppedValue_minStoppingTime hX.stronglyAdapted hτ)
    (integrable_const (max C 0))
    (fun N ↦ Eventually.of_forall fun ω ↦ by
      rw [stoppedValue_minStoppingTime, Real.norm_eq_abs]
      exact (hbdd _ _).trans (le_max_left C 0))
    hae
  have hconst : (fun N : ℕ ↦ ∫ ω, stoppedValue X
      (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) ω ∂μ) = fun _ ↦ ∫ ω, X 0 ω ∂μ := by
    ext N
    exact hX.integral_stoppedValue_min_eq hτ N
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **Doob's optional stopping theorem, Case (ii) (`stoppedValue`)**: for a uniformly bounded
martingale and an almost surely finite stopping time on a finite measure space,
`∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValue_eq_of_bdd_process
    [IsFiniteMeasure μ] [SigmaFiniteFiltration μ ℱ]
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {C : ℝ}
    (hbdd : ∀ m ω, |X m ω| ≤ C) (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have heq : stoppedValueAtTop X ℱ μ τ =ᵐ[μ] stoppedValue X τ := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with k hk
    rw [stoppedValueAtTop_of_eq_coe hk.symm]
    simp [stoppedValue, ← hk]
  rw [← integral_congr_ae heq]
  exact hX.integral_stoppedValueAtTop_eq_of_bdd_process hτ hbdd hfin

/-- **Doob's optional stopping theorem, Case (iii) (integrability)**: if `X` is a discrete-time
real martingale with uniformly bounded increments `|X (m + 1) ω - X m ω| ≤ K` and `τ` is an
almost surely finite stopping time with `ω ↦ (τ ω).toNat` integrable, then
`stoppedValueAtTop X ℱ μ τ` is integrable. -/
theorem Martingale.integrable_stoppedValueAtTop_of_bdd_increments
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {K : ℝ}
    (hinc : ∀ m ω, |X (m + 1) ω - X m ω| ≤ K)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ ((τ ω).toNat : ℝ)) μ) :
    Integrable (stoppedValueAtTop X ℱ μ τ) μ := by
  have hae := tendsto_stoppedValue_minStoppingTime_of_ne_top (X := X) (ℱ := ℱ) hfin
  have haes : AEStronglyMeasurable (stoppedValueAtTop X ℱ μ τ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (aestronglyMeasurable_stoppedValue_minStoppingTime hX.stronglyAdapted hτ) hae
  let dom : Ω → ℝ := fun ω ↦ |X 0 ω| + max K 0 * ((τ ω).toNat : ℝ)
  have hdom_int : Integrable dom μ := (hX.integrable 0).norm.add (hint.const_mul (max K 0))
  refine hdom_int.mono' haes ?_
  filter_upwards [hfin, hae] with ω hω hlim
  have hbound : ∀ N : ℕ, ‖stoppedValue X
      (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) ω‖ ≤ dom ω := fun N ↦ by
    rw [stoppedValue_minStoppingTime, Real.norm_eq_abs]
    have hle_nat : minStoppingTime τ N ω ≤ (τ ω).toNat := by
      have hmin_le : (minStoppingTime τ N ω : ℕ∞) ≤ τ ω := by
        rw [coe_minStoppingTime]; exact min_le_left _ _
      lift τ ω to ℕ using hω with k hk
      rw [ENat.toNat_natCast]
      exact ENat.natCast_le_natCast.mp hmin_le
    have hle_real : (minStoppingTime τ N ω : ℝ) ≤ ((τ ω).toNat : ℝ) :=
      Nat.cast_le.mpr hle_nat
    exact (abs_apply_le_of_bdd_increments hinc _ ω).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hle_real (le_max_right K 0)) _)
  exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hlim) hbound

/-- **Doob's optional stopping theorem, Case (iii) (`stoppedValueAtTop`)**: if `X` is a
discrete-time real martingale with uniformly bounded increments `|X (m + 1) ω - X m ω| ≤ K` and
`τ` is an almost surely finite stopping time with `ω ↦ (τ ω).toNat` integrable, then
`∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValueAtTop_eq_of_bdd_increments
    [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {K : ℝ}
    (hinc : ∀ m ω, |X (m + 1) ω - X m ω| ≤ K)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ ((τ ω).toNat : ℝ)) μ) :
    ∫ ω, stoppedValueAtTop X ℱ μ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have hae := tendsto_stoppedValue_minStoppingTime_of_ne_top (X := X) (ℱ := ℱ) hfin
  let dom : Ω → ℝ := fun ω ↦ |X 0 ω| + max K 0 * ((τ ω).toNat : ℝ)
  have hdom_int : Integrable dom μ := (hX.integrable 0).norm.add (hint.const_mul (max K 0))
  have ht := tendsto_integral_of_dominated_convergence dom
    (aestronglyMeasurable_stoppedValue_minStoppingTime hX.stronglyAdapted hτ)
    hdom_int
    (fun N ↦ by
      filter_upwards [hfin] with ω hω
      rw [stoppedValue_minStoppingTime, Real.norm_eq_abs]
      have hle_nat : minStoppingTime τ N ω ≤ (τ ω).toNat := by
        have hmin_le : (minStoppingTime τ N ω : ℕ∞) ≤ τ ω := by
          rw [coe_minStoppingTime]; exact min_le_left _ _
        lift τ ω to ℕ using hω with k hk
        rw [ENat.toNat_natCast]
        exact ENat.natCast_le_natCast.mp hmin_le
      have hle_real : (minStoppingTime τ N ω : ℝ) ≤ ((τ ω).toNat : ℝ) :=
        Nat.cast_le.mpr hle_nat
      exact (abs_apply_le_of_bdd_increments hinc _ ω).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hle_real (le_max_right K 0)) _))
    hae
  have hconst : (fun N : ℕ ↦ ∫ ω, stoppedValue X
      (fun ω' ↦ (minStoppingTime τ N ω' : ℕ∞)) ω ∂μ) = fun _ ↦ ∫ ω, X 0 ω ∂μ := by
    ext N
    exact hX.integral_stoppedValue_min_eq hτ N
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **Doob's optional stopping theorem, Case (iii) (`stoppedValue`)**: for a real martingale
with uniformly bounded increments and an almost surely finite stopping time with integrable
`toNat`, `∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValue_eq_of_bdd_increments
    [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {K : ℝ}
    (hinc : ∀ m ω, |X (m + 1) ω - X m ω| ≤ K)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ ((τ ω).toNat : ℝ)) μ) :
    ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have heq : stoppedValueAtTop X ℱ μ τ =ᵐ[μ] stoppedValue X τ := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with k hk
    rw [stoppedValueAtTop_of_eq_coe hk.symm]
    simp [stoppedValue, ← hk]
  rw [← integral_congr_ae heq]
  exact hX.integral_stoppedValueAtTop_eq_of_bdd_increments hτ hinc hfin hint

/-- **Doob's optional stopping theorem, Case (iii) (`lintegral` formulation)**: if `X` is a
real martingale with uniformly bounded increments `|X (m + 1) ω - X m ω| ≤ K` and
`∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ < ⊤`, then `∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ`. -/
theorem Martingale.integral_stoppedValue_eq_of_bdd_increments_lintegral
    [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ τ) {K : ℝ}
    (hinc : ∀ m ω, |X (m + 1) ω - X m ω| ≤ K)
    (hlt : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ < ⊤) :
    ∫ ω, stoppedValue X τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  have hmeas : Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := measurable_toENNReal_stoppingTime hτ
  have hae_lt : ∀ᵐ ω ∂μ, (τ ω : ℝ≥0∞) < ⊤ := ae_lt_top hmeas hlt.ne
  have hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
    filter_upwards [hae_lt] with ω hω htop
    rw [htop, ENat.toENNReal_top] at hω
    exact lt_irrefl ⊤ hω
  have hint : Integrable (fun ω ↦ ((τ ω).toNat : ℝ)) μ := by
    have hmeas_nat : Measurable (fun ω ↦ (τ ω).toNat) := by
      refine measurable_to_countable' fun k ↦ ?_
      have hpre : (fun ω : Ω ↦ (τ ω).toNat) ⁻¹' {k} =
          if k = 0 then {ω | τ ω = 0} ∪ {ω | τ ω = ⊤} else {ω | τ ω = (k : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        cases hτw : τ ω with
        | top =>
          by_cases hk : k = 0 <;> simp [hτw, hk, eq_comm]
        | coe m =>
          by_cases hk : k = 0
          · subst hk; simp [hτw]
          · simp [hτw, hk, eq_comm]
      rw [hpre]
      split_ifs
      · exact (ℱ.le 0 _ (hτ.measurableSet_eq_of_countable 0)).union
          (by
            have : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : ℕ∞)})ᶜ := by
              ext ω; simp [ENat.eq_top_iff_forall_gt]
            rw [this]
            exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ n)).compl)
      · exact ℱ.le k _ (hτ.measurableSet_eq_of_countable k)
    refine ⟨(measurable_from_top.comp hmeas_nat).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hlt
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    cases τ ω with
    | top => simp
    | coe m => simp
  exact hX.integral_stoppedValue_eq_of_bdd_increments hτ hinc hfin hint

end OptionalStoppingClassical

end MeasureTheory
