module

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Time-Changed Poisson-Driven Markovian Service Network Sample Paths

This module defines the fluid drift vector field and time-changed Poisson integral equation for
Markovian service networks in a real normed space $E$, and proves deterministic jump-by-jump
pathwise existence without explosion under nonnegative globally Lipschitz intensities and
$\mathbb{N}$-valued linearly bounded counting paths, together with almost sure scaled path
existence under unit-rate Poisson drivers (Ethier--Kurtz, 1986; Mandelbaum--Massey--Reiman, 1998;
Pang--Talreja--Whitt, 2007).

## Main declarations

- `ProbabilityTheory.poissonNetworkDrift`, `ProbabilityTheory.poissonNetworkDrift_def`,
  `ProbabilityTheory.poissonNetworkDrift_apply`,
  `ProbabilityTheory.lipschitzWith_poissonNetworkDrift`:
  fluid drift vector field $F(x) = \sum_i r_i(x) v_i$ and its global Lipschitz bound.
- `ProbabilityTheory.IsPoissonNetworkPath`, `ProbabilityTheory.isPoissonNetworkPath_iff`,
  `ProbabilityTheory.IsPoissonNetworkPath.isCadlag`,
  `ProbabilityTheory.IsPoissonNetworkPath.apply_zero`: time-changed Poisson integral equation on
  $[0, \infty)$ and basic path properties.
- `ProbabilityTheory.exists_isPoissonNetworkPath`: deterministic non-explosive piecewise-constant
  càdlàg solution existence.
- `ProbabilityTheory.ae_exists_isPoissonNetworkPath_scaled`: almost sure existence of scaled
  Poisson-network sample paths at every integer scale $n \ge 1$.
- `ProbabilityTheory.not_isPoissonNetworkPath_const_one_zero`: counterexample showing that an
  initial-state mismatch precludes solving the time-changed network equation.

## References

* Andrew Daw, Chloe Pache, Angela Zhou, *Due Process on Hold: A Queueing Framework for Improving
  Access in SNAP*, arXiv:2605.15165 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι E : Type*}

private lemma stronglyMeasurable_cadlag_max [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) :
    StronglyMeasurable (fun t : ℝ ↦ f (max t 0)) := by
  let approx : ℕ → ℝ → E := fun k t ↦
    f ((((⌊(2 : ℝ) ^ k * max t 0⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k)
  have hmeas_approx : ∀ k : ℕ, StronglyMeasurable (approx k) := fun k ↦
    (StronglyMeasurable.of_discrete
      (f := fun m : ℕ ↦ f (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))).comp_measurable
      ((measurable_const.mul (measurable_id.max measurable_const)).nat_floor)
  refine stronglyMeasurable_of_tendsto atTop hmeas_approx (tendsto_pi_nhds.mpr fun t ↦ ?_)
  set s : ℝ := max t 0; have hs : 0 ≤ s := le_max_right t 0
  have hgt : ∀ k : ℕ, s < (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k := fun k ↦ by
    rw [lt_div_iff₀ (by positivity)]; push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * s)]
  have hle : ∀ k : ℕ, (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k ≤
      s + (1 / 2 : ℝ) ^ k := fun k ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow, div_le_iff₀ h2]; push_cast
    nlinarith [Nat.floor_le (mul_nonneg h2.le hs), mul_inv_cancel₀ h2.ne']
  have htend_real : Tendsto
      (fun k : ℕ ↦ (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ (hgt k).le) hle
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact (hf.isRightContinuous ⟨s, hs⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp htend_real,
      Filter.Eventually.of_forall fun k ↦
        show (⟨s, hs⟩ : ℝ≥0) < ⟨_, le_of_lt (hs.trans_lt (hgt k))⟩ from
          Nonneg.mk_lt_mk.mpr (hgt k)⟩)

private lemma exists_norm_le_on_Icc_of_isCadlag [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨T, hT⟩))).subset_closedBall (0 : E)
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  exact (mem_closedBall_zero_iff.mp
    (hC ⟨⟨t, ht.1⟩, ⟨NNReal.coe_le_coe.mp ht.1, NNReal.coe_le_coe.mp ht.2⟩, rfl⟩)).trans
    (le_max_left _ _)

private lemma intervalIntegrable_of_isCadlag [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable f volume 0 t := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_on_Icc_of_isCadlag hf ht
  have hint : IntegrableOn f (Icc 0 t) volume :=
    (Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
      (stronglyMeasurable_cadlag_max hf).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        rw [max_eq_left hs.1]; exact hM s hs)).congr_fun
      (fun s hs ↦ by simp [max_eq_left hs.1]) measurableSet_Icc
  rw [← uIcc_of_le ht] at hint; exact hint.intervalIntegrable

/-- Fluid drift vector field `F(x) = ∑ i, r_i(x) • v_i` of a Markovian service network with jump
directions `v : ι → E` and transition intensity functions `r : ι → E → ℝ`. -/
def poissonNetworkDrift [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (r : ι → E → ℝ) (x : E) : E := ∑ i, r i x • v i

/-- Definitional equation for `ProbabilityTheory.poissonNetworkDrift`. -/
theorem poissonNetworkDrift_def [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (r : ι → E → ℝ) : poissonNetworkDrift v r = fun x ↦ ∑ i, r i x • v i := by
  funext x; unfold poissonNetworkDrift; rfl

/-- Evaluation lemma for `ProbabilityTheory.poissonNetworkDrift`. -/
@[simp, grind =] theorem poissonNetworkDrift_apply [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (r : ι → E → ℝ) (x : E) : poissonNetworkDrift v r x = ∑ i, r i x • v i := by
  unfold poissonNetworkDrift; rfl

/-- If each rate function `r i` is globally `K i`-Lipschitz, then `poissonNetworkDrift v r` is
globally Lipschitz with constant `∑ i, K i * ‖v i‖₊`. -/
theorem lipschitzWith_poissonNetworkDrift [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) {r : ι → E → ℝ} {K : ι → ℝ≥0} (hr : ∀ i, LipschitzWith (K i) (r i)) :
    LipschitzWith (∑ i, K i * ‖v i‖₊) (poissonNetworkDrift v r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, poissonNetworkDrift_apply, poissonNetworkDrift_apply,
    ← Finset.sum_sub_distrib]
  calc ‖∑ i, (r i x • v i - r i y • v i)‖
      ≤ ∑ i, ‖r i x • v i - r i y • v i‖ := norm_sum_le _ _
    _ = ∑ i, dist (r i x) (r i y) * ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    _ ≤ ∑ i, ((K i : ℝ) * dist x y) * ‖v i‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((hr i).dist_le_mul x y) (norm_nonneg _)
    _ = ((∑ i, K i * ‖v i‖₊ : ℝ≥0) : ℝ) * dist x y := by
        push_cast [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Time-changed Poisson integral equation for a sample path `X : ℝ → E` of a Markovian service
network with jump directions `v : ι → E`, rate functions `r : ι → E → ℝ`, driving counting paths
`N : ι → ℝ → ℝ`, and initial state `x₀ : E`: `X` is càdlàg on `ℝ≥0` and satisfies
`X(t) = x₀ + ∑ i, N_i(∫_0^t r_i(X(s)) ds) • v_i` for every `t ≥ 0`. -/
def IsPoissonNetworkPath [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) (r : ι → E → ℝ) (N : ι → ℝ → ℝ) (x₀ : E) (X : ℝ → E) : Prop :=
  IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ)) ∧
    ∀ t : ℝ, 0 ≤ t → X t = x₀ + ∑ i, N i (∫ s in (0 : ℝ)..t, r i (X s)) • v i

/-- Definitional characterization of `ProbabilityTheory.IsPoissonNetworkPath`. -/
theorem isPoissonNetworkPath_iff [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ι → E} {r : ι → E → ℝ} {N : ι → ℝ → ℝ} {x₀ : E} {X : ℝ → E} :
    IsPoissonNetworkPath v r N x₀ X ↔ IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → X t = x₀ + ∑ i, N i (∫ s in (0 : ℝ)..t, r i (X s)) • v i := Iff.rfl

/-- Every solution of `IsPoissonNetworkPath` is càdlàg on `ℝ≥0`. -/
theorem IsPoissonNetworkPath.isCadlag [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} {r : ι → E → ℝ} {N : ι → ℝ → ℝ} {x₀ : E} {X : ℝ → E}
    (h : IsPoissonNetworkPath v r N x₀ X) : IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ)) := h.1

/-- When every driving counting path vanishes at `0`, any solution `X` of `IsPoissonNetworkPath`
satisfies `X 0 = x₀`. -/
theorem IsPoissonNetworkPath.apply_zero [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} {r : ι → E → ℝ} {N : ι → ℝ → ℝ} {x₀ : E} {X : ℝ → E}
    (h : IsPoissonNetworkPath v r N x₀ X) (hN0 : ∀ i, N i 0 = 0) : X 0 = x₀ := by
  simpa [intervalIntegral.integral_same, hN0] using h.2 0 le_rfl

/-- The constant path `t ↦ 1` is càdlàg on `ℝ≥0` yet does not solve `IsPoissonNetworkPath`
from initial state `x₀ = 0` when the counting driver vanishes at `0`. -/
theorem not_isPoissonNetworkPath_const_one_zero :
    ¬ IsPoissonNetworkPath (fun _ : Unit ↦ (-1 : ℝ)) (fun _ x ↦ max x 0)
        (fun _ u ↦ max u 0) (0 : ℝ) (fun _ ↦ (1 : ℝ)) := by
  intro h; have h0 := h.apply_zero (fun _ ↦ max_self (0 : ℝ)); norm_num at h0

private structure JumpState (ι E : Type*) where
  time : ℝ
  state : E
  clock : ι → ℝ

private noncomputable def nextJumpDuration (r : ι → E → ℝ) (N : ι → ℝ → ℝ)
    (x : E) (u : ι → ℝ) : Option ℝ := by
  classical
  exact if _ : ∃ Δ : ℝ, 0 ≤ Δ ∧ ∃ i : ι, N i (u i) < N i (u i + r i x * Δ) then
    some (sInf {Δ : ℝ | 0 ≤ Δ ∧ ∃ i : ι, N i (u i) < N i (u i + r i x * Δ)})
  else none

private noncomputable def jumpStep [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (r : ι → E → ℝ) (N : ι → ℝ → ℝ) (x₀ : E) (st : JumpState ι E) : JumpState ι E :=
  match nextJumpDuration r N st.state st.clock with
  | none => st
  | some Δ =>
      let u' : ι → ℝ := fun i ↦ st.clock i + r i st.state * Δ
      { time := st.time + Δ, state := x₀ + ∑ i, N i (u' i) • v i, clock := u' }

private noncomputable def jumpSeq [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (r : ι → E → ℝ) (N : ι → ℝ → ℝ) (x₀ : E) : ℕ → JumpState ι E :=
  Nat.rec { time := 0, state := x₀, clock := fun _ ↦ 0 } (fun _ cur ↦ jumpStep v r N x₀ cur)

private lemma nextJumpDuration_spec [Finite ι] {r : ι → E → ℝ} {N : ι → ℝ → ℝ}
    (hr_nn : ∀ i x, 0 ≤ r i x) (hN_cadlag : ∀ i, IsCadlag (fun u : ℝ≥0 ↦ N i (u : ℝ)))
    (hN_mono : ∀ i, MonotoneOn (N i) (Ici 0)) (hN_nat : ∀ i u, ∃ k : ℕ, N i u = (k : ℝ))
    {x : E} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {Δ : ℝ} (hΔ : nextJumpDuration r N x u = some Δ) :
    0 < Δ ∧ (∀ i, ∀ δ ∈ Ico (0 : ℝ) Δ, N i (u i + r i x * δ) = N i (u i)) ∧
      (∃ i : ι, N i (u i) + 1 ≤ N i (u i + r i x * Δ)) := by
  classical
  cases nonempty_fintype ι
  have hN_step : ∀ i u₁ u₂, N i u₁ < N i u₂ → N i u₁ + 1 ≤ N i u₂ := fun i u₁ u₂ hlt ↦ by
    obtain ⟨k₁, hk₁⟩ := hN_nat i u₁; obtain ⟨k₂, hk₂⟩ := hN_nat i u₂; rw [hk₁, hk₂] at hlt ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
  have hN_const_right :
      ∀ i (u₀ : ℝ), 0 ≤ u₀ → ∃ δ > 0, ∀ w ∈ Icc u₀ (u₀ + δ), N i w = N i u₀ := fun i u₀ hu₀ ↦ by
    let u₀_nn : ℝ≥0 := ⟨u₀, hu₀⟩
    have hev := eventually_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp ((hN_cadlag i).isRightContinuous u₀_nn).tendsto) (1 / 2)
        (by norm_num))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, by positivity, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hw1 with rfl | hlt
    · rfl
    · let w_nn : ℝ≥0 := ⟨w, hu₀.trans hw1⟩
      have hdist : dist w_nn u₀_nn < δ := by
        rw [NNReal.dist_eq, show (w_nn : ℝ) = w from rfl, show (u₀_nn : ℝ) = u₀ from rfl,
          abs_of_nonneg (sub_nonneg.mpr hw1)]; linarith
      have hsmall0 : dist (N i (w_nn : ℝ)) (N i (u₀_nn : ℝ)) < 1 / 2 :=
        hδ hdist (show u₀_nn < w_nn from NNReal.coe_lt_coe.mp hlt)
      have hsmall : |N i w - N i u₀| < 1 / 2 := by rwa [Real.dist_eq] at hsmall0
      have hge : N i u₀ ≤ N i w := hN_mono i hu₀ (hu₀.trans hw1) hw1
      by_contra hne
      have h1 := hN_step i u₀ w (lt_of_le_of_ne hge (Ne.symm hne))
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hsmall
      linarith
  let S : Set ℝ := {d : ℝ | 0 ≤ d ∧ ∃ i : ι, N i (u i) < N i (u i + r i x * d)}
  have hS_ne : S.Nonempty := by
    by_contra hempty
    have hnot : ¬ ∃ d : ℝ, 0 ≤ d ∧ ∃ i : ι, N i (u i) < N i (u i + r i x * d) := hempty
    unfold nextJumpDuration at hΔ
    split_ifs at hΔ
  have hΔ_eq : Δ = sInf S := by
    have hex : ∃ d : ℝ, 0 ≤ d ∧ ∃ i : ι, N i (u i) < N i (u i + r i x * d) := hS_ne
    unfold nextJumpDuration at hΔ
    split_ifs at hΔ
    exact (Option.some.inj hΔ).symm
  have hS_bdd : BddBelow S := ⟨0, fun _ hd ↦ hd.1⟩
  have hδ_i : ∀ i : ι, ∃ δ > 0, ∀ d ∈ Ico (0 : ℝ) δ, N i (u i + r i x * d) = N i (u i) := by
    intro i
    obtain ⟨δu, hδu_pos, hδu⟩ := hN_const_right i (u i) (hu i)
    by_cases hrx : r i x = 0
    · exact ⟨1, zero_lt_one, fun d _ ↦ by simp [hrx]⟩
    · have hrx_pos : 0 < r i x := lt_of_le_of_ne (hr_nn i x) (Ne.symm hrx)
      refine ⟨δu / r i x, div_pos hδu_pos hrx_pos, fun d ⟨hd1, hd2⟩ ↦ hδu _ ⟨?_, ?_⟩⟩
      · linarith [mul_nonneg hrx_pos.le hd1]
      · have hlt : r i x * d < δu := by rwa [lt_div_iff₀' hrx_pos] at hd2
        linarith
  choose δi hδi_pos hδi using hδ_i
  rcases hS_ne.some_mem with ⟨_, i0, _⟩
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  have hΔ_pos : 0 < Δ := by
    let δ₀ : ℝ := Finset.univ.inf' hne δi
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i
    have hlb : ∀ d ∈ S, δ₀ ≤ d := fun d hdS ↦ by
      rcases hdS with ⟨hd_nn, i, hi⟩
      by_contra hlt; push Not at hlt
      have hdi : d < δi i := hlt.trans_le (Finset.inf'_le δi (Finset.mem_univ i))
      rw [hδi i d ⟨hd_nn, hdi⟩] at hi; exact lt_irrefl _ hi
    exact hδ₀_pos.trans_le (hΔ_eq ▸ le_csInf hS_ne hlb)
  have hconst : ∀ i, ∀ δ ∈ Ico (0 : ℝ) Δ, N i (u i + r i x * δ) = N i (u i) := fun i δ hδ ↦ by
    have hmul_nn : 0 ≤ r i x * δ := mul_nonneg (hr_nn i x) hδ.1
    have hge : N i (u i) ≤ N i (u i + r i x * δ) :=
      hN_mono i (hu i) (add_nonneg (hu i) hmul_nn) (le_add_of_nonneg_right hmul_nn)
    by_contra hne'
    have hmem : δ ∈ S := ⟨hδ.1, i, lt_of_le_of_ne hge (Ne.symm hne')⟩
    exact not_lt_of_ge (hΔ_eq ▸ csInf_le hS_bdd hmem) hδ.2
  have hjump : ∃ i : ι, N i (u i) + 1 ≤ N i (u i + r i x * Δ) := by
    by_contra hall; push Not at hall
    have heq_at : ∀ i : ι, N i (u i + r i x * Δ) = N i (u i) := fun i ↦ by
      have hmul_nn : 0 ≤ r i x * Δ := mul_nonneg (hr_nn i x) hΔ_pos.le
      have hge : N i (u i) ≤ N i (u i + r i x * Δ) :=
        hN_mono i (hu i) (add_nonneg (hu i) hmul_nn) (le_add_of_nonneg_right hmul_nn)
      by_contra hne'
      exact not_le_of_gt (hall i) (hN_step i _ _ (lt_of_le_of_ne hge (Ne.symm hne')))
    have hδ'_i :
        ∀ i : ι, ∃ η > 0, ∀ d ∈ Icc Δ (Δ + η), N i (u i + r i x * d) = N i (u i) := by
      intro i
      have huΔ_nn : 0 ≤ u i + r i x * Δ := add_nonneg (hu i) (mul_nonneg (hr_nn i x) hΔ_pos.le)
      obtain ⟨ηu, hηu_pos, hηu⟩ := hN_const_right i (u i + r i x * Δ) huΔ_nn
      by_cases hrx : r i x = 0
      · exact ⟨1, zero_lt_one, fun d _ ↦ by simp [hrx]⟩
      · have hrx_pos : 0 < r i x := lt_of_le_of_ne (hr_nn i x) (Ne.symm hrx)
        refine ⟨ηu / r i x, div_pos hηu_pos hrx_pos, fun d hd ↦ ?_⟩
        have h1 : u i + r i x * Δ ≤ u i + r i x * d := by nlinarith [hd.1, hrx_pos]
        have h2 : u i + r i x * d ≤ u i + r i x * Δ + ηu := by
          have hd' : r i x * (d - Δ) ≤ ηu :=
            (le_div_iff₀' hrx_pos).mp (show d - Δ ≤ ηu / r i x by linarith [hd.2])
          linarith
        exact (hηu _ ⟨h1, h2⟩).trans (heq_at i)
    choose ηi hηi_pos hηi using hδ'_i
    let η₀ : ℝ := Finset.univ.inf' hne ηi
    have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hηi_pos i
    obtain ⟨d, hdS, hd_lt⟩ :=
      exists_lt_of_csInf_lt hS_ne (show sInf S < Δ + η₀ by linarith [hΔ_eq])
    have hΔ_le_d : Δ ≤ d := hΔ_eq ▸ csInf_le hS_bdd hdS
    rcases hdS with ⟨_, i, hi⟩
    have hle_i : d ≤ Δ + ηi i := by linarith [Finset.inf'_le ηi (Finset.mem_univ i)]
    rw [hηi i d ⟨hΔ_le_d, hle_i⟩] at hi
    exact lt_irrefl _ hi
  exact ⟨hΔ_pos, hconst, hjump⟩

private lemma jumpSeq_props [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) {r : ι → E → ℝ} (hr_nn : ∀ i x, 0 ≤ r i x) {N : ι → ℝ → ℝ}
    (hN_cadlag : ∀ i, IsCadlag (fun u : ℝ≥0 ↦ N i (u : ℝ)))
    (hN_mono : ∀ i, MonotoneOn (N i) (Ici 0)) (hN_zero : ∀ i, ∀ u ≤ 0, N i u = 0)
    (hN_nat : ∀ i u, ∃ k : ℕ, N i u = (k : ℝ)) (x₀ : E) :
    let st := jumpSeq v r N x₀
    (∀ k : ℕ, 0 ≤ (st k).time ∧ (∀ i, 0 ≤ (st k).clock i) ∧
      (st k).state = x₀ + ∑ i, N i ((st k).clock i) • v i) ∧
    Monotone (fun k : ℕ ↦ (st k).time) ∧
    (∀ k, nextJumpDuration r N (st k).state (st k).clock = none → ∀ m ≥ k, st m = st k) ∧
    (∀ k, (∀ j < k, (nextJumpDuration r N (st j).state (st j).clock).isSome) →
      (k : ℝ) ≤ ∑ i, N i ((st k).clock i)) := by
  intro st; classical
  have hst0_clock : (st 0).clock = fun _ ↦ 0 := rfl
  have hst_succ : ∀ k, st (k + 1) = jumpStep v r N x₀ (st k) := fun _ ↦ rfl
  have hinv : ∀ k : ℕ, 0 ≤ (st k).time ∧ (∀ i, 0 ≤ (st k).clock i) ∧
      (st k).state = x₀ + ∑ i, N i ((st k).clock i) • v i := by
    intro k; induction k with
    | zero => exact ⟨le_rfl, fun _ ↦ le_rfl, by simp [st, jumpSeq, hN_zero _ 0 le_rfl]⟩
    | succ k ih =>
      rw [hst_succ, jumpStep]
      cases hΔ : nextJumpDuration r N (st k).state (st k).clock with
      | none => exact ih
      | some Δ =>
        have hpos := (nextJumpDuration_spec hr_nn hN_cadlag hN_mono hN_nat ih.2.1 hΔ).1
        exact ⟨by linarith [ih.1, hpos],
          fun i ↦ add_nonneg (ih.2.1 i) (mul_nonneg (hr_nn i (st k).state) hpos.le), rfl⟩
  have htime_mono : Monotone (fun k : ℕ ↦ (st k).time) := monotone_nat_of_le_succ fun k ↦ by
    rw [hst_succ, jumpStep]
    cases hΔ : nextJumpDuration r N (st k).state (st k).clock with
    | none => exact le_rfl
    | some Δ =>
      linarith [(nextJumpDuration_spec hr_nn hN_cadlag hN_mono hN_nat (hinv k).2.1 hΔ).1]
  have hnone_absorb : ∀ k, nextJumpDuration r N (st k).state (st k).clock = none →
      ∀ m ≥ k, st m = st k := by
    intro k hk m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      change jumpStep v r N x₀ (st (k + d)) = st k
      rw [ih (Nat.le_add_right k d), jumpStep, hk]
  have hcount_ge : ∀ k, (∀ j < k, (nextJumpDuration r N (st j).state (st j).clock).isSome) →
      (k : ℝ) ≤ ∑ i, N i ((st k).clock i) := by
    intro k; induction k with
    | zero => intro _; simp [hst0_clock, hN_zero _ 0 le_rfl]
    | succ k ih =>
      intro hsome; have hk := hsome k (Nat.lt_succ_self k)
      cases hΔ : nextJumpDuration r N (st k).state (st k).clock with
      | none => simp [hΔ] at hk
      | some Δ =>
        have hih := ih fun j hj ↦ hsome j (Nat.lt_trans hj (Nat.lt_succ_self k))
        obtain ⟨hpos, _, i₀, hi₀⟩ :=
          nextJumpDuration_spec hr_nn hN_cadlag hN_mono hN_nat (hinv k).2.1 hΔ
        have hck : ∀ i, (st (k + 1)).clock i = (st k).clock i + r i (st k).state * Δ :=
          fun i ↦ by rw [hst_succ, jumpStep, hΔ]
        have hsum_step :
            (∑ i, N i ((st k).clock i)) + 1 ≤ ∑ i, N i ((st (k + 1)).clock i) := by
          have hle_all : ∀ i ∈ (Finset.univ : Finset ι),
              (N i ((st k).clock i) + if i = i₀ then (1 : ℝ) else 0) ≤
                N i ((st (k + 1)).clock i) := fun i _ ↦ by
            rw [hck i]; split_ifs with hEq
            · subst hEq; exact hi₀
            · rw [add_zero]
              have hmul_nn := mul_nonneg (hr_nn i (st k).state) hpos.le
              exact hN_mono i ((hinv k).2.1 i) (add_nonneg ((hinv k).2.1 i) hmul_nn)
                (le_add_of_nonneg_right hmul_nn)
          calc (∑ i, N i ((st k).clock i)) + 1
              = ∑ i, (N i ((st k).clock i) + if i = i₀ then (1 : ℝ) else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]; simp
            _ ≤ ∑ i, N i ((st (k + 1)).clock i) := Finset.sum_le_sum hle_all
        push_cast; linarith
  exact ⟨hinv, htime_mono, hnone_absorb, hcount_ge⟩

private lemma jumpSeq_non_explosion [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) {r : ι → E → ℝ} {K : ι → ℝ≥0} (hr_nn : ∀ i x, 0 ≤ r i x)
    (hr_lip : ∀ i, LipschitzWith (K i) (r i)) {N : ι → ℝ → ℝ}
    (hN_cadlag : ∀ i, IsCadlag (fun u : ℝ≥0 ↦ N i (u : ℝ)))
    (hN_mono : ∀ i, MonotoneOn (N i) (Ici 0)) (hN_zero : ∀ i, ∀ u ≤ 0, N i u = 0)
    (hN_nat : ∀ i u, ∃ k : ℕ, N i u = (k : ℝ))
    (hN_lin : ∀ i, ∃ C₁ C₀ : ℝ, ∀ u ≥ 0, N i u ≤ C₁ * u + C₀) (x₀ : E) :
    let st := jumpSeq v r N x₀
    (∃ k, nextJumpDuration r N (st k).state (st k).clock = none) ∨
      ∀ T : ℝ, ∃ k, T < (st k).time := by
  intro st
  obtain ⟨hinv, htime_mono, _, hcount_ge⟩ :=
    jumpSeq_props v hr_nn hN_cadlag hN_mono hN_zero hN_nat x₀
  have hst0_time : (st 0).time = 0 := rfl
  have hst0_clock : (st 0).clock = fun _ ↦ 0 := rfl
  have hN_nn : ∀ i u, 0 ≤ N i u := fun i u ↦ by
    obtain ⟨k, hk⟩ := hN_nat i u; rw [hk]; exact Nat.cast_nonneg k
  by_cases habs : ∃ k, nextJumpDuration r N (st k).state (st k).clock = none
  · exact Or.inl habs
  · right; push Not at habs
    have hall_some : ∀ k, (nextJumpDuration r N (st k).state (st k).clock).isSome := fun k ↦
      Option.isSome_iff_ne_none.mpr (habs k)
    intro T; by_contra hbdd; push Not at hbdd
    have hT_nn : 0 ≤ T := (hinv 0).1.trans (hbdd 0)
    choose C₁ C₀ hC using hN_lin
    set A₀ : ℝ := ‖x₀‖ + ∑ i, (max (C₀ i) 0) * ‖v i‖
    set B₁ : ℝ := ∑ i, (max (C₁ i) 0) * ‖v i‖ * (K i : ℝ)
    set B₀ : ℝ := ∑ i, (max (C₁ i) 0) * ‖v i‖ * r i 0
    have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun i _ ↦ by positivity
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _)) (hr_nn i 0)
    have hA₀_nn : 0 ≤ A₀ := add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (norm_nonneg _))
    have hclock_sum : ∀ j i, (st j).clock i =
        ∑ l ∈ Finset.range j, r i (st l).state * ((st (l + 1)).time - (st l).time) := by
      intro j i; induction j with
      | zero => simp [hst0_clock]
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]
        cases hΔ : nextJumpDuration r N (st j).state (st j).clock with
        | none => exact absurd hΔ (habs j)
        | some Δ =>
          change (jumpStep v r N x₀ (st j)).clock i =
            (st j).clock i + r i (st j).state * ((jumpStep v r N x₀ (st j)).time - (st j).time)
          rw [jumpStep, hΔ]; dsimp; ring
    have hdt_nn : ∀ l, 0 ≤ (st (l + 1)).time - (st l).time := fun l ↦
      sub_nonneg.mpr (htime_mono (Nat.le_succ l))
    have hteles : ∀ j, ∑ l ∈ Finset.range j, ((st (l + 1)).time - (st l).time) = (st j).time :=
      fun j ↦ by simpa [hst0_time] using Finset.sum_range_sub (fun l ↦ (st l).time) j
    have hr_bound : ∀ i x, r i x ≤ r i 0 + (K i : ℝ) * ‖x‖ := fun i x ↦ by
      have := (hr_lip i).dist_le_mul x 0; rw [Real.dist_eq, dist_zero_right] at this
      linarith [(le_abs_self (r i x - r i 0)).trans this]
    have hnorm_sum_le : ∀ j, ‖(st j).state‖ ≤
        (A₀ + B₀ * T) + B₁ * ∑ l ∈ Finset.range j,
          ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) := by
      intro j
      have hclock_bound : ∀ i, (st j).clock i ≤ r i 0 * (st j).time + (K i : ℝ) *
          ∑ l ∈ Finset.range j, ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) := by
        intro i; rw [hclock_sum j i]
        calc ∑ l ∈ Finset.range j, r i (st l).state * ((st (l + 1)).time - (st l).time)
            ≤ ∑ l ∈ Finset.range j, (r i 0 + (K i : ℝ) * ‖(st l).state‖) *
                ((st (l + 1)).time - (st l).time) :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hr_bound i _) (hdt_nn l)
          _ = r i 0 * (st j).time + (K i : ℝ) *
              ∑ l ∈ Finset.range j, ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) := by
              simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hteles]
      rw [(hinv j).2.2]
      have htri : ‖x₀ + ∑ i, N i ((st j).clock i) • v i‖ ≤
          ‖x₀‖ + ∑ i, N i ((st j).clock i) * ‖v i‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans_eq ?_) _)
        exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hN_nn i _)]
      have hlin_sum : ∑ i, N i ((st j).clock i) * ‖v i‖ ≤
          ∑ i, ((max (C₁ i) 0) * (st j).clock i + max (C₀ i) 0) * ‖v i‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
          have h1 := mul_le_mul_of_nonneg_right (le_max_left (C₁ i) 0) ((hinv j).2.1 i)
          linarith [hC i ((st j).clock i) ((hinv j).2.1 i), le_max_left (C₀ i) 0])
          (norm_nonneg _)
      have hclk_sum : ∑ i, (max (C₁ i) 0) * ‖v i‖ * (st j).clock i ≤
          B₀ * (st j).time + B₁ * ∑ l ∈ Finset.range j,
            ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) := by
        calc ∑ i, (max (C₁ i) 0) * ‖v i‖ * (st j).clock i
            ≤ ∑ i, (max (C₁ i) 0) * ‖v i‖ * (r i 0 * (st j).time + (K i : ℝ) *
                ∑ l ∈ Finset.range j, ‖(st l).state‖ * ((st (l + 1)).time - (st l).time)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hclock_bound i)
                (mul_nonneg (le_max_right _ _) (norm_nonneg _))
          _ = B₀ * (st j).time + B₁ * ∑ l ∈ Finset.range j,
                ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) := by
              simp only [mul_add, Finset.sum_add_distrib, B₀, B₁, Finset.sum_mul]
              congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hsplit : ‖x₀‖ + ∑ i, ((max (C₁ i) 0) * (st j).clock i + max (C₀ i) 0) * ‖v i‖ =
          A₀ + ∑ i, (max (C₁ i) 0) * ‖v i‖ * (st j).clock i := by
        simp only [add_mul, Finset.sum_add_distrib, A₀]
        have : ∑ i, max (C₁ i) 0 * (st j).clock i * ‖v i‖ =
            ∑ i, max (C₁ i) 0 * ‖v i‖ * (st j).clock i :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this]; ring
      linarith [htri, hlin_sum, hsplit, hclk_sum, mul_le_mul_of_nonneg_left (hbdd j) hB₀_nn]
    have hgron_sum : ∀ j, (A₀ + B₀ * T) + B₁ * ∑ l ∈ Finset.range j,
        ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) ≤
        (A₀ + B₀ * T) * Real.exp (B₁ * (st j).time) := by
      intro j; induction j with
      | zero => simp [hst0_time]
      | succ j ih =>
        set S_j : ℝ := (A₀ + B₀ * T) + B₁ * ∑ l ∈ Finset.range j,
          ‖(st l).state‖ * ((st (l + 1)).time - (st l).time)
        have h1 : ‖(st j).state‖ ≤ S_j := hnorm_sum_le j
        have hS_nn : 0 ≤ S_j := (norm_nonneg _).trans h1
        have hrew : (A₀ + B₀ * T) + B₁ * ∑ l ∈ Finset.range (j + 1),
            ‖(st l).state‖ * ((st (l + 1)).time - (st l).time) =
            S_j + B₁ * (‖(st j).state‖ * ((st (j + 1)).time - (st j).time)) := by
          rw [Finset.sum_range_succ, mul_add]; dsimp [S_j]; ring
        rw [hrew]
        calc S_j + B₁ * (‖(st j).state‖ * ((st (j + 1)).time - (st j).time))
            ≤ S_j + B₁ * (S_j * ((st (j + 1)).time - (st j).time)) := by gcongr; exact hdt_nn j
          _ = S_j * (1 + B₁ * ((st (j + 1)).time - (st j).time)) := by ring
          _ ≤ S_j * Real.exp (B₁ * ((st (j + 1)).time - (st j).time)) :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp (B₁ * ((st (j + 1)).time - (st j).time))])
                hS_nn
          _ ≤ ((A₀ + B₀ * T) * Real.exp (B₁ * (st j).time)) *
              Real.exp (B₁ * ((st (j + 1)).time - (st j).time)) :=
              mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
          _ = (A₀ + B₀ * T) * Real.exp (B₁ * (st (j + 1)).time) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    set M_norm : ℝ := (A₀ + B₀ * T) * Real.exp (B₁ * T)
    have hM_nn : 0 ≤ M_norm :=
      mul_nonneg (add_nonneg hA₀_nn (mul_nonneg hB₀_nn hT_nn)) (Real.exp_pos _).le
    have hbound_norm : ∀ m, ‖(st m).state‖ ≤ M_norm := fun m ↦
      ((hnorm_sum_le m).trans (hgron_sum m)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbdd m) hB₁_nn))
        (add_nonneg hA₀_nn (mul_nonneg hB₀_nn hT_nn)))
    have hclock_ub : ∀ k i, (st k).clock i ≤ (r i 0 + (K i : ℝ) * M_norm) * T := fun k i ↦ by
      rw [hclock_sum k i]
      calc ∑ l ∈ Finset.range k, r i (st l).state * ((st (l + 1)).time - (st l).time)
          ≤ ∑ l ∈ Finset.range k,
              (r i 0 + (K i : ℝ) * M_norm) * ((st (l + 1)).time - (st l).time) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
              ((hr_bound i _).trans (add_le_add_right
                (mul_le_mul_of_nonneg_left (hbound_norm l) (K i).coe_nonneg) _)) (hdt_nn l)
        _ = (r i 0 + (K i : ℝ) * M_norm) * (st k).time := by rw [← Finset.mul_sum, hteles]
        _ ≤ (r i 0 + (K i : ℝ) * M_norm) * T := mul_le_mul_of_nonneg_left (hbdd k)
            (add_nonneg (hr_nn i 0) (mul_nonneg (K i).coe_nonneg hM_nn))
    set U_max : ι → ℝ := fun i ↦ max ((r i 0 + (K i : ℝ) * M_norm) * T) 0
    obtain ⟨k, hk⟩ := exists_nat_gt (∑ i, N i (U_max i))
    have hge := hcount_ge k (fun j _ ↦ hall_some j)
    have hle : ∑ i, N i ((st k).clock i) ≤ ∑ i, N i (U_max i) :=
      Finset.sum_le_sum fun i _ ↦ hN_mono i ((hinv k).2.1 i) (le_max_right _ _)
        ((hclock_ub k i).trans (le_max_left _ _))
    linarith

/-- Deterministic pathwise existence of a càdlàg solution to the time-changed Poisson network
integral equation for globally Lipschitz nonnegative rates `r` and `ℕ`-valued, right-continuous,
monotone counting paths `N` with at most linear growth. -/
theorem exists_isPoissonNetworkPath [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) {r : ι → E → ℝ} {K : ι → ℝ≥0} (hr_nn : ∀ i x, 0 ≤ r i x)
    (hr_lip : ∀ i, LipschitzWith (K i) (r i)) {N : ι → ℝ → ℝ}
    (hN_cadlag : ∀ i, IsCadlag (fun u : ℝ≥0 ↦ N i (u : ℝ)))
    (hN_mono : ∀ i, MonotoneOn (N i) (Ici 0)) (hN_zero : ∀ i, ∀ u ≤ 0, N i u = 0)
    (hN_nat : ∀ i u, ∃ k : ℕ, N i u = (k : ℝ))
    (hN_lin : ∀ i, ∃ C₁ C₀ : ℝ, ∀ u ≥ 0, N i u ≤ C₁ * u + C₀) (x₀ : E) :
    ∃ X : ℝ → E, IsPoissonNetworkPath v r N x₀ X := by
  classical
  let st := jumpSeq v r N x₀
  have hst0_time : (st 0).time = 0 := rfl; have hst0_clock : (st 0).clock = fun _ ↦ 0 := rfl
  have hst_succ : ∀ k, st (k + 1) = jumpStep v r N x₀ (st k) := fun _ ↦ rfl
  obtain ⟨hinv, htime_mono, hnone_absorb, _⟩ :=
    jumpSeq_props v hr_nn hN_cadlag hN_mono hN_zero hN_nat x₀
  have hnon_expl :=
    jumpSeq_non_explosion v hr_nn hr_lip hN_cadlag hN_mono hN_zero hN_nat hN_lin x₀
  have hcover : ∀ t ≥ (0 : ℝ), ∃ k : ℕ, (st k).time ≤ t ∧
      (t < (st (k + 1)).time ∨ nextJumpDuration r N (st k).state (st k).clock = none) := by
    intro t ht
    have hfrom_gt : ∀ {k₀ : ℕ}, t < (st k₀).time →
        ∃ k : ℕ, (st k).time ≤ t ∧ t < (st (k + 1)).time := by
      intro k₀ hk₀; have hex : ∃ j : ℕ, t < (st j).time := ⟨k₀, hk₀⟩
      have hj_pos : 0 < Nat.find hex := by
        by_contra h0; have hj0 : Nat.find hex = 0 := Nat.eq_zero_of_not_pos h0
        have hspec := Nat.find_spec hex; rw [hj0, hst0_time] at hspec; linarith
      refine ⟨Nat.find hex - 1,
        le_of_not_gt (Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one)), ?_⟩
      have hk_eq : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [hk_eq]; exact Nat.find_spec hex
    rcases hnon_expl with ⟨k₀, hk₀⟩ | hdiv
    · by_cases hlt : t < (st k₀).time
      · obtain ⟨k, h1, h2⟩ := hfrom_gt hlt; exact ⟨k, h1, Or.inl h2⟩
      · exact ⟨k₀, le_of_not_gt hlt, Or.inr hk₀⟩
    · obtain ⟨k₀, hk₀⟩ := hdiv t; obtain ⟨k, h1, h2⟩ := hfrom_gt hk₀; exact ⟨k, h1, Or.inl h2⟩
  let idxOf : ℝ → ℕ := fun t ↦ if ht : 0 ≤ t then Nat.find (hcover t ht) else 0
  let X : ℝ → E := fun t ↦ (st (idxOf t)).state
  have hidx_eq : ∀ t (ht : 0 ≤ t), idxOf t = Nat.find (hcover t ht) := fun t ht ↦ by
    dsimp only [idxOf]; split_ifs; rfl
  have hidx_spec : ∀ t (ht : 0 ≤ t), (st (idxOf t)).time ≤ t ∧
      (t < (st (idxOf t + 1)).time ∨
        nextJumpDuration r N (st (idxOf t)).state (st (idxOf t)).clock = none) := fun t ht ↦ by
    simpa only [hidx_eq t ht] using Nat.find_spec (hcover t ht)
  have hidx_before : ∀ k, (∀ j < k, (nextJumpDuration r N (st j).state (st j).clock).isSome) →
      ∀ s ∈ Ico (st k).time (st (k + 1)).time, idxOf s = k := by
    intro k hprior s hs; have hs_nn : 0 ≤ s := (hinv k).1.trans hs.1; rw [hidx_eq s hs_nn]
    refine le_antisymm (Nat.find_min' (hcover s hs_nn) ⟨hs.1, Or.inl hs.2⟩)
      (le_of_not_gt fun hlt ↦ ?_)
    rcases (Nat.find_spec (hcover s hs_nn)).2 with hlt' | hnone
    · linarith [htime_mono hlt, hs.1]
    · exact absurd (Option.isSome_iff_ne_none.mp (hprior _ hlt)) (not_not.mpr hnone)
  have hidx_absorb : ∀ k, nextJumpDuration r N (st k).state (st k).clock = none →
      (∀ j < k, (nextJumpDuration r N (st j).state (st j).clock).isSome) →
      ∀ s ≥ (st k).time, idxOf s = k := by
    intro k hk hprior s hs; have hs_nn : 0 ≤ s := (hinv k).1.trans hs; rw [hidx_eq s hs_nn]
    refine le_antisymm (Nat.find_min' (hcover s hs_nn) ⟨hs, Or.inr hk⟩)
      (le_of_not_gt fun hlt ↦ ?_)
    rcases (Nat.find_spec (hcover s hs_nn)).2 with hlt' | hnone
    · linarith [htime_mono hlt]
    · exact absurd (Option.isSome_iff_ne_none.mp (hprior _ hlt)) (not_not.mpr hnone)
  have hprior_idxOf : ∀ t (ht : 0 ≤ t), ∀ j < idxOf t,
      (nextJumpDuration r N (st j).state (st j).clock).isSome := by
    intro t ht j hj
    have hnot := Nat.find_min (hcover t ht) (hidx_eq t ht ▸ hj); by_contra hns
    have hnone := Option.not_isSome_iff_eq_none.mp hns
    have htime_eq := congrArg JumpState.time (hnone_absorb j hnone (idxOf t) (le_of_lt hj))
    exact hnot ⟨htime_eq ▸ (hidx_spec t ht).1, Or.inr hnone⟩
  have hX_cadlag : IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ)) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · set k := idxOf (t : ℝ)
      have hspec' := hidx_spec (t : ℝ) t.val_nonneg
      have hprior := hprior_idxOf (t : ℝ) t.val_nonneg
      refine tendsto_nhds_of_eventually_eq ?_
      rcases hspec'.2 with hlt | hnone
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (show t < ⟨(st (k + 1)).time, (hinv (k + 1)).1⟩ from
            NNReal.coe_lt_coe.mp hlt)] with s hs hgt
        dsimp only [X]
        rw [hidx_before k hprior (s : ℝ)
          ⟨hspec'.1.trans (NNReal.coe_lt_coe.mpr hgt).le, NNReal.coe_lt_coe.mpr hs⟩]
      · rw [eventually_nhdsWithin_iff]
        filter_upwards with s hgt
        dsimp only [X]
        rw [hidx_absorb k hnone hprior (s : ℝ) (hspec'.1.trans (NNReal.coe_lt_coe.mpr hgt).le)]
    · by_cases ht0 : (t : ℝ) = 0
      · have ht0' : t = 0 := by ext; exact ht0
        subst ht0'
        have hIio : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          not_lt_of_ge (show (0 : ℝ≥0) ≤ x from x.val_nonneg) hx
        refine ⟨X 0, ?_⟩
        rw [nhdsWithin, hIio, Filter.principal_empty, inf_bot_eq]; exact tendsto_bot
      · set k := idxOf (t : ℝ)
        have hspec' := hidx_spec (t : ℝ) t.val_nonneg
        have hprior := hprior_idxOf (t : ℝ) t.val_nonneg
        rcases eq_or_lt_of_le hspec'.1 with heq | hlt_left
        · have hk_pos : 0 < k := by
            by_contra h0; have hk0 : idxOf (t : ℝ) = 0 := Nat.eq_zero_of_not_pos h0
            rw [hk0, hst0_time] at heq; exact ht0 heq.symm
          have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
          have hprev_lt : (st (k - 1)).time < (t : ℝ) := by
            cases hΔ : nextJumpDuration r N (st (k - 1)).state (st (k - 1)).clock with
            | none =>
              have hs1 := hprior (k - 1) (Nat.sub_lt hk_pos zero_lt_one); simp [hΔ] at hs1
            | some Δ =>
              have hpos := (nextJumpDuration_spec hr_nn hN_cadlag hN_mono hN_nat
                (hinv (k - 1)).2.1 hΔ).1
              have htk : (st k).time = (st (k - 1)).time + Δ := by
                have h1 : st k = jumpStep v r N x₀ (st (k - 1)) := by
                  rw [← hk1]; exact hst_succ (k - 1)
                rw [h1, jumpStep, hΔ]
              linarith
          refine ⟨(st (k - 1)).state, tendsto_nhds_of_eventually_eq ?_⟩
          rw [eventually_nhdsWithin_iff]
          have hprev_nn : (⟨(st (k - 1)).time, (hinv (k - 1)).1⟩ : ℝ≥0) < t :=
            NNReal.coe_lt_coe.mp hprev_lt
          filter_upwards [Ioi_mem_nhds hprev_nn] with s hs hlt_s
          have hs_mem : (s : ℝ) ∈ Ico (st (k - 1)).time (st (k - 1 + 1)).time :=
            ⟨(NNReal.coe_lt_coe.mpr hs).le, by rw [hk1, heq]; exact NNReal.coe_lt_coe.mpr hlt_s⟩
          have hp1 : ∀ j < k - 1, (nextJumpDuration r N (st j).state (st j).clock).isSome :=
            fun j hj ↦ hprior j (Nat.lt_trans hj (Nat.sub_lt hk_pos zero_lt_one))
          dsimp only [X]; rw [hidx_before (k - 1) hp1 (s : ℝ) hs_mem]
        · refine ⟨(st k).state, tendsto_nhds_of_eventually_eq ?_⟩
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Ioi_mem_nhds (show (⟨(st k).time, (hinv k).1⟩ : ℝ≥0) < t from
              NNReal.coe_lt_coe.mp hlt_left)] with s hs hlt_s
          rcases hspec'.2 with hlt_r | hnone
          · dsimp only [X]
            rw [hidx_before k hprior (s : ℝ)
              ⟨(NNReal.coe_lt_coe.mpr hs).le, (NNReal.coe_lt_coe.mpr hlt_s).trans hlt_r⟩]
          · dsimp only [X]; rw [hidx_absorb k hnone hprior (s : ℝ) (NNReal.coe_lt_coe.mpr hs).le]
  have hint_step : ∀ k, (∀ j < k, (nextJumpDuration r N (st j).state (st j).clock).isSome) →
      ∀ i, ∫ s in (0 : ℝ)..(st k).time, r i (X s) = (st k).clock i := by
    intro k; induction k with
    | zero => intro _ i; simp [hst0_time, hst0_clock]
    | succ k ih =>
      intro hprior i
      have hprior_k : ∀ j < k, (nextJumpDuration r N (st j).state (st j).clock).isSome :=
        fun j hj ↦ hprior j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hk_some := hprior k (Nat.lt_succ_self k)
      cases hΔ : nextJumpDuration r N (st k).state (st k).clock with
      | none => simp [hΔ] at hk_some
      | some Δ =>
        have htk1 : (st (k + 1)).time = (st k).time + Δ := by rw [hst_succ, jumpStep, hΔ]
        have hck1 : (st (k + 1)).clock i = (st k).clock i + r i (st k).state * Δ := by
          rw [hst_succ, jumpStep, hΔ]
        have hrX_cadlag : IsCadlag (fun s : ℝ≥0 ↦ (r i ∘ X) (s : ℝ)) :=
          hX_cadlag.continuous_comp (hr_lip i).continuous
        have hint1 : IntervalIntegrable (fun s ↦ r i (X s)) volume 0 (st k).time :=
          intervalIntegrable_of_isCadlag (f := r i ∘ X) hrX_cadlag (hinv k).1
        have hint2 :
            IntervalIntegrable (fun s ↦ r i (X s)) volume (st k).time (st (k + 1)).time :=
          (intervalIntegrable_of_isCadlag (f := r i ∘ X) hrX_cadlag (hinv (k + 1)).1).mono_set
            (uIcc_subset_uIcc (by
              rw [uIcc_of_le (hinv (k + 1)).1]
              exact ⟨(hinv k).1, htime_mono (Nat.le_succ k)⟩) right_mem_uIcc)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih hprior_k i, hck1]
        congr 1
        have hpiece : ∫ s in (st k).time..(st (k + 1)).time, r i (X s) =
            ∫ _ in (st k).time..(st (k + 1)).time, r i (st k).state := by
          refine intervalIntegral.integral_congr_ae_restrict ?_
          rw [Filter.EventuallyEq, uIoc_of_le (htime_mono (Nat.le_succ k)),
            ae_restrict_iff' measurableSet_Ioc]
          have hne : ∀ᵐ s ∂volume, s ≠ (st (k + 1)).time := by rw [ae_iff]; simp
          filter_upwards [hne] with s hs hmem
          dsimp only [X]; rw [hidx_before k hprior_k s ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩]
        rw [hpiece, intervalIntegral.integral_const, smul_eq_mul, htk1]; ring
  refine ⟨X, hX_cadlag, fun t ht ↦ ?_⟩
  set k := idxOf t; have hspec' := hidx_spec t ht; have hprior := hprior_idxOf t ht
  have hint_t : ∀ i, ∫ s in (0 : ℝ)..t, r i (X s) =
      (st k).clock i + r i (st k).state * (t - (st k).time) := fun i ↦ by
    have hrX_cadlag : IsCadlag (fun s : ℝ≥0 ↦ (r i ∘ X) (s : ℝ)) :=
      hX_cadlag.continuous_comp (hr_lip i).continuous
    have hint1 : IntervalIntegrable (fun s ↦ r i (X s)) volume 0 (st k).time :=
      intervalIntegrable_of_isCadlag (f := r i ∘ X) hrX_cadlag (hinv k).1
    have hint2 : IntervalIntegrable (fun s ↦ r i (X s)) volume (st k).time t :=
      (intervalIntegrable_of_isCadlag (f := r i ∘ X) hrX_cadlag ht).mono_set
        (uIcc_subset_uIcc (by rw [uIcc_of_le ht]; exact ⟨(hinv k).1, hspec'.1⟩) right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hint_step k hprior i]
    congr 1
    have hpiece : ∫ s in (st k).time..t, r i (X s) = ∫ _ in (st k).time..t, r i (st k).state := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [Filter.EventuallyEq, uIoc_of_le hspec'.1, ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
      filter_upwards [hne] with s hs hmem
      rcases hspec'.2 with hlt | hnone
      · dsimp only [X]
        rw [hidx_before k hprior s ⟨hmem.1.le, (lt_of_le_of_ne hmem.2 hs).trans hlt⟩]
      · dsimp only [X]; rw [hidx_absorb k hnone hprior s hmem.1.le]
    rw [hpiece, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hN_eq : ∀ i, N i ((st k).clock i + r i (st k).state * (t - (st k).time)) =
      N i ((st k).clock i) := fun i ↦ by
    rcases hspec'.2 with hlt | hnone
    · cases hΔ : nextJumpDuration r N (st k).state (st k).clock with
      | none =>
        have htk1 : (st (k + 1)).time = (st k).time := by rw [hst_succ, jumpStep, hΔ]
        linarith [hspec'.1]
      | some Δ =>
        have htk1 : (st (k + 1)).time = (st k).time + Δ := by rw [hst_succ, jumpStep, hΔ]
        exact (nextJumpDuration_spec hr_nn hN_cadlag hN_mono hN_nat (hinv k).2.1 hΔ).2.1 i
          (t - (st k).time) ⟨sub_nonneg.mpr hspec'.1, by linarith⟩
    · have hno : ¬ ∃ Δ : ℝ, 0 ≤ Δ ∧ ∃ j : ι,
          N j ((st k).clock j) < N j ((st k).clock j + r j (st k).state * Δ) := fun hex ↦ by
        unfold nextJumpDuration at hnone; split_ifs at hnone
      have hmul_nn := mul_nonneg (hr_nn i (st k).state) (sub_nonneg.mpr hspec'.1)
      have hge := hN_mono i ((hinv k).2.1 i) (add_nonneg ((hinv k).2.1 i) hmul_nn)
        (le_add_of_nonneg_right hmul_nn)
      by_contra hne
      exact hno ⟨t - (st k).time, sub_nonneg.mpr hspec'.1, i, lt_of_le_of_ne hge (Ne.symm hne)⟩
  change (st k).state = x₀ + ∑ i, N i (∫ s in (0 : ℝ)..t, r i (X s)) • v i
  rw [(hinv k).2.2]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hint_t i, hN_eq i]

/-- Almost sure existence of scaled Poisson-network sample paths for every scale `n ≥ 1` and every
initial state `x₀ : E` driven by unit-rate Poisson processes `N i`. -/
theorem ae_exists_isPoissonNetworkPath_scaled {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {N : ι → ℝ → Ω → ℝ} (hN : ∀ i, IsUnitPoissonProcess P (N i))
    (v : ι → E) {r : ι → E → ℝ} {K : ι → ℝ≥0} (hr_nn : ∀ i x, 0 ≤ r i x)
    (hr_lip : ∀ i, LipschitzWith (K i) (r i)) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 1 ≤ n → ∀ x₀ : E,
      ∃ X : ℝ → E, IsPoissonNetworkPath v (fun i y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y))
        (fun i u ↦ N i u ω) x₀ X := by
  have hae_nat : ∀ᵐ ω ∂P, ∀ i : ι, ∀ u : ℝ, ∃ k : ℕ, N i u ω = (k : ℝ) :=
    ae_all_iff.mpr fun i ↦ (hN i).ae_natCast_range
  have hae_div : ∀ᵐ ω ∂P, ∀ i : ι, Tendsto (fun u : ℝ ↦ N i u ω / u) atTop (𝓝 1) :=
    ae_all_iff.mpr fun i ↦ (hN i).ae_tendsto_div_atTop
  filter_upwards [hae_nat, hae_div] with ω hnat hdiv n hn x₀
  have hlin : ∀ i : ι, ∃ C₁ C₀ : ℝ, ∀ u ≥ 0, N i u ω ≤ C₁ * u + C₀ := fun i ↦ by
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (hdiv i) 1 zero_lt_one
    set R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    refine ⟨2, N i R₀ ω, fun u hu ↦ ?_⟩
    by_cases hle : R₀ ≤ u
    · have hu_pos : 0 < u := lt_of_lt_of_le hR₀_pos hle
      have hd : |N i u ω / u - 1| < 1 := by
        simpa [Real.dist_eq] using hR u ((le_max_left R 1).trans hle)
      have hmul : N i u ω ≤ 2 * u :=
        (div_le_iff₀ hu_pos).mp (by linarith [(le_abs_self _).trans hd.le])
      linarith [(hN i).nonneg ω hR₀_pos.le]
    · linarith [(hN i).monotoneOn ω hu hR₀_pos.le (le_of_not_ge hle)]
  have hr_n_nn : ∀ i y, 0 ≤ (n : ℝ) * r i ((n : ℝ)⁻¹ • y) := fun i y ↦
    mul_nonneg (Nat.cast_nonneg n) (hr_nn i _)
  have hr_n_lip : ∀ i, LipschitzWith (K i) (fun y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y)) := fun i ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hn_pos, ← Real.dist_eq]
      calc (n : ℝ) * dist (r i ((n : ℝ)⁻¹ • x)) (r i ((n : ℝ)⁻¹ • y))
          ≤ (n : ℝ) * ((K i : ℝ) * dist ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y)) :=
            mul_le_mul_of_nonneg_left ((hr_lip i).dist_le_mul _ _) hn_pos.le
        _ = (n : ℝ) * ((K i : ℝ) * ((n : ℝ)⁻¹ * dist x y)) := by
            rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        _ = (K i : ℝ) * dist x y := by field_simp [hn_pos.ne']
  exact exists_isPoissonNetworkPath v hr_n_nn hr_n_lip
    (fun i ↦ (hN i).isCadlag ω) (fun i ↦ (hN i).monotoneOn ω)
    (fun i u hu ↦ (hN i).zero_of_nonpos ω hu) (fun i u ↦ hnat i u) hlin x₀

end ProbabilityTheory
