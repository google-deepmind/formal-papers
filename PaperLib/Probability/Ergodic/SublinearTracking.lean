module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Probability.Ergodic.SubadditiveCocycle
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Probability.Ergodic.KingmanSubadditive
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Sublinear Tracking, Monotone Ergodic Divergence, Filtered Singularity, and Group Random Walks

Four reusable ergodic-theoretic tools built directly on `Mathlib`, `TauCeti`, and `PaperLib`:

- **Tiozzo's sublinear tracking lemma**: on any finite measure-preserving system $(\Omega, \mu, T)$,
  if $f : \Omega \to \mathbb{R}$ is $\mu$-a.e. measurable and $f \circ T - f \in L^1(\mu)$, then
  $\mu[f \circ T - f \mid \mathcal{I}_T] = 0$ $\mu$-a.e., $\int (f \circ T - f)\,d\mu = 0$ (even
  when $f \notin L^1(\mu)$), and $f(T^n \omega)/n \to 0$ $\mu$-a.e. (no sign assumption on $f$),
  with $L^1$-dominated, bounded-step, and ergodic corollaries plus an infinite-measure sharpness
  counterexample on $(\mathbb{Z}, \mathrm{count})$.
- **Monotone truncation ergodic divergence**: discrete-time (`Ergodic`) and continuous-time semiflow
  (`IsErgodicSemiflow`) divergence of Birkhoff time averages to $+\infty$ when an observable
  dominates integrable observables whose integrals diverge to $+\infty$, with infinite-Lebesgue-
  integral corollaries and a St. Petersburg witness on the fair coin-flip Bernoulli shift.
- **Mutual singularity via filtered asymptotic limits**: `MeasureTheory.atTopOn` restricting
  `Filter.atTop` to visits of $r : \mathbb{R} \to X$ to $S \subseteq X$, and measurability-free
  mutual singularity criteria via `Measure.mutuallySingular_iff_disjoint_ae` with positive and
  `NeBot`-sharpness witnesses.
- **Multiplicative group random walks, Kingman drift, and stationary pushforwards**:
  `Group.mulRandomWalk`, unconditional Kingman drift convergence (a.e. and $L^1$) for subadditive
  nonnegative lengths, `GroupSeminorm`, `GroupNorm`, and `Group.Generators.wordLength` over the
  ergodic Bernoulli shift, plus the stationary pushforward integral identity for shift-equivariant
  measurable maps and positive/negative witnesses.

## Main declarations

- `MeasureTheory.MeasurePreserving.condExp_sub_comp_ae_eq_zero`,
  `MeasureTheory.MeasurePreserving.integral_sub_eq_zero_of_integrable_sub`,
  `MeasureTheory.MeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable_sub`,
  `Ergodic.ae_tendsto_iterate_div_zero_of_integrable_sub`,
  `MeasureTheory.MeasurePreserving.ae_tendsto_iterate_div_zero_of_abs_sub_le`,
  `MeasureTheory.MeasurePreserving.ae_tendsto_iterate_div_zero_of_abs_sub_le_const`.
- `Ergodic.ae_tendsto_birkhoffAverage_atTop_of_tendsto_integral`,
  `Ergodic.ae_tendsto_birkhoffAverage_atTop_of_lintegral_eq_top`,
  `MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_atTop_of_tendsto_integral`,
  `MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_atTop_of_lintegral_eq_top`.
- `MeasureTheory.atTopOn`, `MeasureTheory.Measure.mutuallySingular_of_ae_tendsto_disjoint`,
  `MeasureTheory.Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds`,
  `MeasureTheory.Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds_mono`,
  `MeasureTheory.Measure.mutuallySingular_of_ae_tendsto_atTop_and_nhds`,
  `MeasureTheory.Measure.mutuallySingular_of_ae_tendsto_atTop_and_atTopOn`,
  `MeasureTheory.Measure.mutuallySingular_of_ae_tendsto_nhds_ne`.
- `Group.mulRandomWalk`, `MeasureTheory.isSubadditiveCocycle_mulRandomWalk`,
  `MeasureTheory.ae_tendsto_len_mulRandomWalk_div`,
  `MeasureTheory.tendsto_integral_abs_len_mulRandomWalk_div`,
  `MeasureTheory.ae_tendsto_groupSeminorm_mulRandomWalk_div`,
  `MeasureTheory.ae_tendsto_groupNorm_mulRandomWalk_div`,
  `MeasureTheory.ae_tendsto_wordLength_mulRandomWalk_div`,
  `MeasureTheory.map_infinitePi_head_shift_eq_prod`,
  `MeasureTheory.lintegral_map_preimage_smul_eq_of_equivariant_ae`,
  `MeasureTheory.lintegral_map_preimage_smul_eq_of_equivariant`.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ## Section 1: Tiozzo's Sublinear Tracking Lemma -/

section SublinearTracking

variable {Ω : Type*}

private lemma birkhoffSum_sub_comp_apply (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    birkhoffSum T (fun x ↦ f (T x) - f x) n ω = f (T^[n] ω) - f ω := by
  induction n with
  | zero => simp
  | succ k ih => rw [birkhoffSum_succ_apply, ih, Function.iterate_succ_apply']; ring

private lemma birkhoffAverage_sub_comp_apply (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    birkhoffAverage ℝ T (fun x ↦ f (T x) - f x) n ω = (f (T^[n] ω) - f ω) / (n : ℝ) := by
  rw [birkhoffAverage, birkhoffSum_sub_comp_apply, smul_eq_mul, div_eq_inv_mul]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}

private lemma condExp_sub_comp_ae_nonpos (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hg_int : Integrable (fun ω ↦ f (T ω) - f ω) μ) :
    μ[fun ω ↦ f (T ω) - f ω | MeasurableSpace.invariants T] ≤ᵐ[μ] 0 := by
  set g : Ω → ℝ := fun ω ↦ f (T ω) - f ω
  set gStar : Ω → ℝ := μ[g | MeasurableSpace.invariants T]
  have hgStar_sm : StronglyMeasurable[MeasurableSpace.invariants T] gStar :=
    stronglyMeasurable_condExp
  have hgStar_meas : Measurable gStar :=
    (hgStar_sm.mono (MeasurableSpace.invariants_le T)).measurable
  have hgStar_inv : ∀ ω : Ω, gStar (T ω) = gStar ω :=
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants hgStar_sm.measurable)
  set f₀ : Ω → ℝ := hf_meas.mk f
  have hcomp_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, f (T^[n] ω) = f₀ (T^[n] ω) :=
    ae_all_iff.mpr fun n ↦ (hT.iterate n).quasiMeasurePreserving.ae_eq_comp hf_meas.ae_eq_mk
  have htend_f₀ :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f₀ (T^[n] ω) / (n : ℝ)) atTop (𝓝 (gStar ω)) := by
    filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hg_int, hcomp_ae] with ω hbw hfeq
    have hsum := hbw.add (tendsto_const_nhds (x := f ω).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hsum
    refine hsum.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    dsimp only; rw [birkhoffAverage_sub_comp_apply, ← hfeq n]; ring
  have hpos_zero : ∀ ε : ℝ, 0 < ε → μ {ω : Ω | ε < gStar ω} = 0 := fun ε hε ↦ by
    set A : Set Ω := {ω : Ω | ε < gStar ω}
    have hA_meas : MeasurableSet A := hgStar_meas measurableSet_Ioi
    have hA_inv : ∀ n : ℕ, (T^[n]) ⁻¹' A = A := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        ext ω; simp only [mem_preimage, Function.iterate_succ_apply', A, Set.mem_ofPred_eq]
        rw [hgStar_inv]; exact Set.ext_iff.mp ih ω
    have hK_zero : ∀ K : ℕ, μ (A ∩ {ω : Ω | f₀ ω ≤ (K : ℝ)}) = 0 := fun K ↦ by
      set B : Set Ω := A ∩ {ω : Ω | f₀ ω ≤ (K : ℝ)}
      have hB_meas : MeasurableSet B := hA_meas.inter (hf_meas.measurable_mk measurableSet_Iic)
      let S : ℕ → Set Ω := fun n ↦ (T^[n]) ⁻¹' B
      have hS_meas : ∀ n : ℕ, MeasurableSet (S n) :=
        fun n ↦ hB_meas.preimage (hT.measurable.iterate n)
      have hconst : Tendsto (fun n : ℕ ↦ ∫⁻ ω, (S n).indicator (1 : Ω → ℝ≥0∞) ω ∂μ)
          atTop (𝓝 (μ B)) :=
        tendsto_const_nhds.congr fun n ↦ by
          rw [lintegral_indicator_one (hS_meas n),
            (hT.iterate n).measure_preimage hB_meas.nullMeasurableSet]
      have hto0 : Tendsto (fun n : ℕ ↦ ∫⁻ ω, (S n).indicator (1 : Ω → ℝ≥0∞) ω ∂μ)
          atTop (𝓝 0) := by
        rw [show (0 : ℝ≥0∞) = ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂μ by simp]
        refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
          (fun n ↦ measurable_const.indicator (hS_meas n))
          (fun n ↦ Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ S n <;> simp [hω])
          (by simp [measure_ne_top]) ?_
        filter_upwards [htend_f₀] with ω hω
        by_cases hAω : ω ∈ A
        · have hev : ∀ᶠ n : ℕ in atTop, ε < f₀ (T^[n] ω) / (n : ℝ) :=
            hω.eventually (Ioi_mem_nhds hAω)
          have hnat : ∀ᶠ n : ℕ in atTop, (K : ℝ) / ε < (n : ℝ) :=
            tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((K : ℝ) / ε))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev, hnat, eventually_ge_atTop 1] with n hn hnk hn1
          have hnot : ω ∉ S n := fun hmem ↦ by
            have h1 : (K : ℝ) < ε * (n : ℝ) := by rw [div_lt_iff₀ hε] at hnk; linarith
            have h2 : ε * (n : ℝ) < f₀ (T^[n] ω) := (lt_div_iff₀ (Nat.cast_pos.mpr hn1)).mp hn
            have h3 : f₀ (T^[n] ω) ≤ (K : ℝ) := hmem.2
            linarith
          simp [hnot]
        · refine tendsto_const_nhds.congr fun n ↦ ?_
          have hnot : ω ∉ S n := fun hmem ↦ hAω (hA_inv n ▸ hmem.1)
          simp [hnot]
      exact tendsto_nhds_unique hconst hto0
    have hcov : A = ⋃ K : ℕ, A ∩ {ω : Ω | f₀ ω ≤ (K : ℝ)} := by
      ext ω; simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq, iff_def]
      exact ⟨fun hω ↦ let ⟨K, hK⟩ := exists_nat_ge (f₀ ω); ⟨K, hω, hK⟩, fun ⟨_, hω, _⟩ ↦ hω⟩
    rw [hcov]; exact measure_iUnion_null hK_zero
  rw [EventuallyLE, ae_iff]
  have hsub : {ω : Ω | ¬ gStar ω ≤ 0} = ⋃ k : ℕ, {ω : Ω | 1 / ((k : ℝ) + 1) < gStar ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, not_le, mem_iUnion]
    exact ⟨fun h ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt h; ⟨k, hk⟩,
      fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk⟩
  rw [show {ω : Ω | ¬ gStar ω ≤ (0 : Ω → ℝ) ω} = {ω : Ω | ¬ gStar ω ≤ 0} from rfl, hsub]
  exact measure_iUnion_null fun k ↦ hpos_zero (1 / ((k : ℝ) + 1)) (by positivity)

/-- **Vanishing of the invariant conditional expectation of an integrable coboundary**: on any
finite measure-preserving system `(Ω, μ, T)`, if `f : Ω → ℝ` is `μ`-almost everywhere measurable
and `ω ↦ f (T ω) - f ω` is `μ`-integrable, then `μ[f ∘ T - f | invariants T] =ᵐ[μ] 0`. -/
theorem MeasurePreserving.condExp_sub_comp_ae_eq_zero (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hg_int : Integrable (fun ω ↦ f (T ω) - f ω) μ) :
    μ[fun ω ↦ f (T ω) - f ω | MeasurableSpace.invariants T] =ᵐ[μ] 0 := by
  have hle := condExp_sub_comp_ae_nonpos hT hf_meas hg_int
  have hneg_eq : (fun ω ↦ (-f) (T ω) - (-f) ω) = -(fun ω ↦ f (T ω) - f ω) := by
    ext ω; simp [sub_eq_add_neg]; ring
  have hneg_le : μ[-(fun ω ↦ f (T ω) - f ω) | MeasurableSpace.invariants T] ≤ᵐ[μ] 0 := by
    rw [← hneg_eq]; exact condExp_sub_comp_ae_nonpos hT hf_meas.neg (hneg_eq ▸ hg_int.neg)
  have hge : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω ↦ f (T ω) - f ω | MeasurableSpace.invariants T] := by
    filter_upwards [hneg_le, condExp_neg (fun ω ↦ f (T ω) - f ω) (MeasurableSpace.invariants T)]
      with ω hω hce
    rw [hce, Pi.neg_apply] at hω
    change (0 : ℝ) ≤ μ[fun ω ↦ f (T ω) - f ω | MeasurableSpace.invariants T] ω
    have hω' : -μ[fun ω ↦ f (T ω) - f ω | MeasurableSpace.invariants T] ω ≤ 0 := hω
    linarith
  exact EventuallyLE.antisymm hle hge

/-- **Coboundary integral vanishing without `f ∈ L¹(μ)`**: on any finite measure-preserving system
`(Ω, μ, T)`, if `f : Ω → ℝ` is `μ`-almost everywhere measurable and `ω ↦ f (T ω) - f ω` is
`μ`-integrable, then `∫ ω, (f (T ω) - f ω) ∂μ = 0`. -/
theorem MeasurePreserving.integral_sub_eq_zero_of_integrable_sub (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    (hg_int : Integrable (fun ω ↦ f (T ω) - f ω) μ) :
    ∫ ω, (f (T ω) - f ω) ∂μ = 0 := by
  rw [← integral_condExp (MeasurableSpace.invariants_le T),
    integral_congr_ae (hT.condExp_sub_comp_ae_eq_zero hf_meas hg_int)]
  simp

/-- **Tiozzo's Sublinear Tracking Lemma (general finite-measure form)**: on any finite
measure-preserving system `(Ω, μ, T)` (with no ergodicity or sign assumption on `f`), if
`f : Ω → ℝ` is `μ`-almost everywhere measurable and `ω ↦ f (T ω) - f ω` is `μ`-integrable, then
`f (T^[n] ω) / n → 0` as `n → ∞` for `μ`-almost every `ω`. -/
theorem MeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable_sub
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    (hg_int : Integrable (fun ω ↦ f (T ω) - f ω) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hg_int,
    hT.condExp_sub_comp_ae_eq_zero hf_meas hg_int] with ω hbw hce
  rw [hce, Pi.zero_apply] at hbw
  have hsum := hbw.add (tendsto_const_nhds (x := f ω).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  rw [birkhoffAverage_sub_comp_apply]; ring

/-- **Tiozzo's Sublinear Tracking Lemma (ergodic corollary)**. -/
theorem _root_.Ergodic.ae_tendsto_iterate_div_zero_of_integrable_sub
    (hT : Ergodic T μ) {f : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    (hg_int : Integrable (fun ω ↦ f (T ω) - f ω) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) :=
  hT.toMeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable_sub hf_meas hg_int

/-- **Tiozzo's Sublinear Tracking Lemma (`L¹`-dominated increment form)**: if
`|f (T ω) - f ω| ≤ b ω` `μ`-almost everywhere for a `μ`-integrable function `b : Ω → ℝ`, then
`f (T^[n] ω) / n → 0` `μ`-almost everywhere. -/
theorem MeasurePreserving.ae_tendsto_iterate_div_zero_of_abs_sub_le
    (hT : MeasurePreserving T μ μ) {f b : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    (hb : Integrable b μ) (hbound : ∀ᵐ ω ∂μ, |f (T ω) - f ω| ≤ b ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) :=
  hT.ae_tendsto_iterate_div_zero_of_integrable_sub hf_meas
    (hb.mono'
      ((hf_meas.comp_quasiMeasurePreserving hT.quasiMeasurePreserving).sub
        hf_meas).aestronglyMeasurable
      (hbound.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω))

/-- **Tiozzo's Sublinear Tracking Lemma (uniformly bounded increment form)**: on a finite
measure-preserving system, if `|f (T ω) - f ω| ≤ C` `μ`-almost everywhere for some constant
`C : ℝ`, then `f (T^[n] ω) / n → 0` `μ`-almost everywhere. -/
theorem MeasurePreserving.ae_tendsto_iterate_div_zero_of_abs_sub_le_const
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    {C : ℝ} (hbound : ∀ᵐ ω ∂μ, |f (T ω) - f ω| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) :=
  hT.ae_tendsto_iterate_div_zero_of_abs_sub_le hf_meas (integrable_const C) hbound

end SublinearTracking

section SublinearTrackingWitnesses

/-- Indicator observable on `Bool` sending `true ↦ 1` and `false ↦ 0`. -/
def boolIndicatorObs (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional expansion of `MeasureTheory.boolIndicatorObs`. -/
lemma boolIndicatorObs_def (b : Bool) : boolIndicatorObs b = if b then 1 else 0 := rfl

/-- Value of `boolIndicatorObs` at `true`. -/
@[simp, grind =] lemma boolIndicatorObs_true : boolIndicatorObs true = 1 := rfl

/-- Value of `boolIndicatorObs` at `false`. -/
@[simp, grind =] lemma boolIndicatorObs_false : boolIndicatorObs false = 0 := rfl

/-- Positive active witness for `MeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable_sub`
on the nontrivial ergodic probability space `(Bool, uniformBoolMeasure)` under `not`. -/
theorem ae_tendsto_bool_iterate_div_zero :
    ∀ᵐ b ∂uniformBoolMeasure,
      Tendsto (fun n : ℕ ↦ boolIndicatorObs (not^[n] b) / (n : ℝ)) atTop (𝓝 0) :=
  measurePreserving_not_uniformBoolMeasure.ae_tendsto_iterate_div_zero_of_abs_sub_le_const
    (f := boolIndicatorObs) (measurable_of_countable boolIndicatorObs).aemeasurable
    (C := 1) (Eventually.of_forall fun b ↦ by cases b <;> norm_num)

/-- The forward shift `Nat.succ` on `ℕ` is *not* measure-preserving for `Measure.count`, since
`0` has empty preimage; consequently `ℤ` with `n ↦ n + 1` is the canonical bijective
infinite-measure counterexample. -/
theorem not_measurePreserving_nat_succ_count :
    ¬ MeasurePreserving Nat.succ (Measure.count : Measure ℕ) Measure.count := by
  intro hmp
  have h0 := hmp.measure_preimage (s := ({0} : Set ℕ)) (MeasurableSet.singleton 0).nullMeasurableSet
  have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
  rw [hpre, measure_empty, Measure.count_singleton] at h0
  exact zero_ne_one h0

/-- Translation `n ↦ n + 1` on `ℤ` preserves the infinite counting measure `Measure.count`. -/
theorem measurePreserving_int_add_one_count :
    MeasurePreserving (fun n : ℤ ↦ n + 1) (Measure.count : Measure ℤ) Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count_apply hs,
    Measure.count_apply (measurable_of_countable _ hs)]
  have himg : (fun n : ℤ ↦ n + 1) '' ((fun n : ℤ ↦ n + 1) ⁻¹' s) = s :=
    Set.image_preimage_eq s fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩
  have hinj : Function.Injective (fun n : ℤ ↦ n + 1) := fun _ _ h ↦ add_right_cancel h
  conv_rhs => rw [← himg]
  rw [hinj.encard_image]

/-- Counting measure on `ℤ` is infinite (`¬ IsFiniteMeasure`). -/
theorem not_isFiniteMeasure_int_count : ¬ IsFiniteMeasure (Measure.count : Measure ℤ) := by
  intro hfin
  have htop : (Measure.count : Measure ℤ) Set.univ = ⊤ := by
    rw [Measure.count_univ, ENat.card_eq_top_of_infinite]; rfl
  exact hfin.measure_univ_lt_top.ne htop

/-- The nonnegative observable `n ↦ (n.natAbs : ℝ)` on `ℤ` has unit step increment everywhere
under `n ↦ n + 1`. -/
theorem abs_natAbs_add_one_sub_eq_one (n : ℤ) :
    |((n + 1).natAbs : ℝ) - (n.natAbs : ℝ)| = 1 := by
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · have h1 : ((n + 1).natAbs : ℝ) = (n : ℝ) + 1 := by
      have h : ((n + 1).natAbs : ℤ) = n + 1 := Int.natAbs_of_nonneg (by omega)
      rw [← Int.cast_natCast, h]; push_cast; rfl
    have h2 : (n.natAbs : ℝ) = (n : ℝ) := by
      have h : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
      rw [← Int.cast_natCast, h]
    rw [h1, h2]; norm_num
  · have h1 : ((n + 1).natAbs : ℝ) = -(n : ℝ) - 1 := by
      have h : ((n + 1).natAbs : ℤ) = -(n + 1) := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [← Int.cast_natCast, h]; push_cast; ring
    have h2 : (n.natAbs : ℝ) = -(n : ℝ) := by
      have h : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [← Int.cast_natCast, h]; push_cast; rfl
    rw [h1, h2, show -(n : ℝ) - 1 - -(n : ℝ) = -1 by ring]; norm_num

private lemma iterate_int_add_one (k : ℕ) (n : ℤ) :
    ((fun m : ℤ ↦ m + 1)^[k]) n = n + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

/-- Along the measure-preserving shift `n ↦ n + 1` on `(ℤ, Measure.count)`, the nonnegative
bounded-increment observable `f n = (n.natAbs : ℝ)` satisfies `f (T^[k] n) / k → 1 ≠ 0` for
*every* `n : ℤ`. -/
theorem tendsto_int_add_one_iterate_natAbs_div_one (n : ℤ) :
    Tendsto (fun k : ℕ ↦ ((((fun m : ℤ ↦ m + 1)^[k]) n).natAbs : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun k : ℕ ↦ (n : ℝ) / (k : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ((eventually_ge_atTop (max n.natAbs 1)).mono fun k hk ↦ ?_)
  have hk1 : (1 : ℕ) ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnn : 0 ≤ n + (k : ℤ) := by
    have : (n.natAbs : ℤ) ≤ (k : ℤ) := by exact_mod_cast le_trans (le_max_left _ _) hk
    omega
  dsimp only; rw [iterate_int_add_one]
  have habs : ((n + (k : ℤ)).natAbs : ℝ) = (n : ℝ) + (k : ℝ) := by
    have h : ((n + (k : ℤ)).natAbs : ℤ) = n + (k : ℤ) := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast, h, Int.cast_add, Int.cast_natCast]
  rw [habs, add_div, div_self hk_pos]

/-- **Sharpness counterexample dropping `[IsFiniteMeasure μ]`**: on `(ℤ, Measure.count)`,
`n ↦ n + 1` is measure-preserving and `f n = (n.natAbs : ℝ)` is nonnegative, measurable, and has
uniformly bounded increments `|f (n + 1) - f n| = 1`, yet `f (T^[k] n) / k → 0` fails on a set of
positive (in fact full) measure. -/
theorem not_ae_tendsto_int_add_one_iterate_natAbs_div_zero :
    ¬ ∀ᵐ n ∂(Measure.count : Measure ℤ),
      Tendsto (fun k : ℕ ↦ ((((fun m : ℤ ↦ m + 1)^[k]) n).natAbs : ℝ) / (k : ℝ))
        atTop (𝓝 0) := by
  intro hae
  have hzero : (Measure.count : Measure ℤ) ({0} : Set ℤ) = 0 := by
    refine measure_mono_null (fun n hn ↦ ?_) (ae_iff.mp hae)
    simp only [mem_singleton_iff] at hn; subst hn
    intro h0
    have h10 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_int_add_one_iterate_natAbs_div_one 0) h0
    norm_num at h10
  rw [Measure.count_singleton] at hzero; exact one_ne_zero hzero

end SublinearTrackingWitnesses

/-! ## Section 2: Monotone Truncation Ergodic Divergence -/

section MonotoneErgodicDivergence

private lemma birkhoffAverage_mono_of_forall_le {Ω : Type*} {T : Ω → Ω} {g f : Ω → ℝ} {ω : Ω}
    (hle : ∀ k : ℕ, g (T^[k] ω) ≤ f (T^[k] ω)) (n : ℕ) :
    birkhoffAverage ℝ T g n ω ≤ birkhoffAverage ℝ T f n ω := by
  simp only [birkhoffAverage, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hle k)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma exists_trunc_tendsto_integral_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hinf : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ⊤) :
    ∃ f_seq : ℕ → Ω → ℝ, (∀ N : ℕ, Integrable (f_seq N) μ) ∧ (∀ N : ℕ, f_seq N ≤ᵐ[μ] f) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, f_seq N ω ∂μ) atTop atTop := by
  set f₀ : Ω → ℝ := hf_meas.mk f
  let g : ℕ → Ω → ℝ := fun N ω ↦ min (max (f₀ ω) 0) (N : ℝ)
  have hg_meas : ∀ N : ℕ, Measurable (g N) := fun N ↦
    (hf_meas.measurable_mk.max measurable_const).min measurable_const
  have hg_nn : ∀ N ω, 0 ≤ g N ω := fun N ω ↦ le_min (le_max_right _ _) (Nat.cast_nonneg N)
  have hg_int : ∀ N : ℕ, Integrable (g N) μ := fun N ↦
    (integrable_const (N : ℝ)).mono' (hg_meas N).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn N ω)]; exact min_le_right _ _)
  have hg_le : ∀ N : ℕ, g N ≤ᵐ[μ] f := fun N ↦ by
    filter_upwards [hf_nn, hf_meas.ae_eq_mk] with ω hnn heq
    have hnn0 : 0 ≤ f₀ ω := by change 0 ≤ hf_meas.mk f ω; rw [← heq]; exact hnn
    calc g N ω ≤ max (f₀ ω) 0 := min_le_left _ _
      _ = f₀ ω := max_eq_left hnn0
      _ = f ω := heq.symm
  have hg_mono : Monotone fun N : ℕ ↦ fun ω : Ω ↦ ENNReal.ofReal (g N ω) := fun _ _ hmn _ ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hiSup_pt : ∀ ω : Ω, (⨆ N : ℕ, ENNReal.ofReal (g N ω)) = ENNReal.ofReal (f₀ ω) := fun ω ↦ by
    refine le_antisymm (iSup_le fun N ↦ ?_) ?_
    · rcases le_or_gt (f₀ ω) 0 with hle0 | hgt0
      · have hg0 : g N ω = 0 := by
          dsimp only [g]; rw [max_eq_right hle0, min_eq_left (Nat.cast_nonneg N)]
        rw [hg0, ENNReal.ofReal_zero]; exact bot_le
      · exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans_eq (max_eq_left hgt0.le))
    · obtain ⟨N, hN⟩ := exists_nat_ge (f₀ ω)
      refine le_iSup_of_le N ?_
      rcases le_or_gt (f₀ ω) 0 with hle0 | hgt0
      · rw [ENNReal.ofReal_of_nonpos hle0]; exact bot_le
      · have : g N ω = f₀ ω := by dsimp only [g]; rw [max_eq_left hgt0.le, min_eq_left hN]
        rw [this]
  have hlint_iSup : (⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (g N ω) ∂μ) = ⊤ := by
    rw [← lintegral_iSup (fun N ↦ (hg_meas N).ennreal_ofReal) hg_mono, lintegral_congr hiSup_pt,
      lintegral_congr_ae (hf_meas.ae_eq_mk.symm.mono fun _ hω ↦ congrArg ENNReal.ofReal hω), hinf]
  have hint_mono : Monotone fun N : ℕ ↦ ∫ ω, g N ω ∂μ := fun m n hmn ↦
    integral_mono (hg_int m) (hg_int n) fun ω ↦ min_le_min_left _ (Nat.cast_le.mpr hmn)
  have htend : Tendsto (fun N : ℕ ↦ ∫ ω, g N ω ∂μ) atTop atTop := by
    rw [tendsto_atTop]; intro M; rw [eventually_atTop]; by_contra hnot; push Not at hnot
    have hbdd' : (⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (g N ω) ∂μ) ≤ ENNReal.ofReal M := by
      refine iSup_le fun N ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int N) (Eventually.of_forall (hg_nn N))]
      obtain ⟨k, hkN, hkl⟩ := hnot N
      exact ENNReal.ofReal_le_ofReal ((hint_mono hkN).trans hkl.le)
    rw [hlint_iSup] at hbdd'
    exact ENNReal.ofReal_ne_top (top_unique hbdd')
  exact ⟨g, hg_int, hg_le, htend⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Discrete-time monotone truncation ergodic divergence**: if `T` is ergodic on a probability
space `(Ω, μ)` and `f : Ω → ℝ` dominates a sequence of integrable observables `f_seq N` whose
integrals diverge to `+∞`, then `birkhoffAverage ℝ T f n ω → +∞` for `μ`-almost every `ω`. -/
theorem _root_.Ergodic.ae_tendsto_birkhoffAverage_atTop_of_tendsto_integral
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ} {f_seq : ℕ → Ω → ℝ}
    (hint : ∀ N : ℕ, Integrable (f_seq N) μ) (hle : ∀ N : ℕ, f_seq N ≤ᵐ[μ] f)
    (htend : Tendsto (fun N : ℕ ↦ ∫ ω, f_seq N ω ∂μ) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n ω) atTop atTop := by
  have hconv : ∀ᵐ ω ∂μ, ∀ N : ℕ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (f_seq N) n ω) atTop (𝓝 (∫ y, f_seq N y ∂μ)) :=
    ae_all_iff.mpr fun N ↦ hT.ae_tendsto_birkhoffAverage_integral (hint N)
  have hdom : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∀ k : ℕ, f_seq N (T^[k] ω) ≤ f (T^[k] ω) :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      (hT.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae (hle N)
  filter_upwards [hconv, hdom] with ω hω_conv hω_dom
  rw [tendsto_atTop]; intro M; rw [eventually_atTop]
  obtain ⟨N, hN⟩ := (htend.eventually (eventually_ge_atTop (M + 1))).exists
  have hlt : M < ∫ y, f_seq N y ∂μ := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hω_conv N).eventually (Ioi_mem_nhds hlt))
  exact ⟨N₀, fun n hn ↦ (hN₀ n hn).le.trans (birkhoffAverage_mono_of_forall_le (hω_dom N) n)⟩

/-- **Discrete-time ergodic divergence for nonnegative observables with infinite integral**:
if `T` is ergodic on a probability space `(Ω, μ)`, `f ≥ 0` `μ`-a.e., `f` is `AEMeasurable`, and
`∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ⊤`, then `birkhoffAverage ℝ T f n ω → +∞` `μ`-almost everywhere. -/
theorem _root_.Ergodic.ae_tendsto_birkhoffAverage_atTop_of_lintegral_eq_top
    {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ} (hf_meas : AEMeasurable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hinf : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n ω) atTop atTop := by
  obtain ⟨f_seq, hint, hle, htend⟩ := exists_trunc_tendsto_integral_atTop hf_meas hf_nn hinf
  exact hT.ae_tendsto_birkhoffAverage_atTop_of_tendsto_integral hint hle htend

/-- **Continuous-time monotone truncation ergodic divergence**: for an ergodic jointly measurable
probability-preserving semiflow `φ`, if `f : Ω → ℝ` is interval-integrable along `μ`-almost every
forward trajectory and dominates a sequence of integrable observables `f_seq N` (`f_seq N ≤ᵐ[μ] f`)
whose expectations diverge to `+∞`, then `flowBirkhoffAverage φ f T ω → +∞` for `μ`-a.e. `ω`. -/
theorem IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_atTop_of_tendsto_integral
    {φ : ℝ → Ω → Ω} (herg : IsErgodicSemiflow φ μ) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → ℝ} {f_seq : ℕ → Ω → ℝ}
    (hint : ∀ N : ℕ, Integrable (f_seq N) μ) (hle : ∀ N : ℕ, f_seq N ≤ᵐ[μ] f)
    (hii : ∀ᵐ ω ∂μ, ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ f (φ t ω)) volume 0 T)
    (htend : Tendsto (fun N : ℕ ↦ ∫ ω, f_seq N ω ∂μ) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T ω) atTop atTop := by
  have hconv : ∀ᵐ ω ∂μ, ∀ N : ℕ,
      Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ (f_seq N) T ω) atTop
        (𝓝 (∫ y, f_seq N y ∂μ)) :=
    ae_all_iff.mpr fun N ↦
      herg.ae_tendsto_flowBirkhoffAverage_integral h0 hadd hφ_meas hφ_mp (hint N)
  have hii_seq : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ f_seq N (φ t ω)) volume 0 T :=
    ae_all_iff.mpr fun N ↦ ae_intervalIntegrable_semiflow hφ_meas hφ_mp (hint N)
  have hdom : ∀ᵐ ω ∂μ, ∀ N : ℕ,
      ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), f_seq N (φ t ω) ≤ f (φ t ω) := by
    refine ae_all_iff.mpr fun N ↦ ?_
    set E : Set Ω := toMeasurable μ {x : Ω | ¬ f_seq N x ≤ f x}
    have hE_meas : MeasurableSet E := measurableSet_toMeasurable _ _
    have hE_zero : μ E = 0 := (measure_toMeasurable _).trans (ae_iff.mp (hle N))
    set S : Set (Ω × ℝ) := {p : Ω × ℝ | φ p.2 p.1 ∈ E}
    have hS_meas : MeasurableSet S := hE_meas.preimage (hφ_meas.comp measurable_swap)
    have hprod_zero : (μ.prod (volume.restrict (Ici (0 : ℝ)))) S = 0 := by
      rw [Measure.prod_apply_symm hS_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_)
      change μ ((fun x : Ω ↦ (x, t)) ⁻¹' S) = 0
      rw [show (fun x : Ω ↦ (x, t)) ⁻¹' S = (φ t) ⁻¹' E from rfl,
        (hφ_mp ht).measure_preimage hE_meas.nullMeasurableSet, hE_zero]
    have hae_prod : ∀ᵐ p ∂(μ.prod (volume.restrict (Ici (0 : ℝ)))), φ p.2 p.1 ∉ E :=
      ae_iff.mpr (by simpa only [not_not] using hprod_zero)
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with ω hω
    filter_upwards [hω] with t ht
    by_contra hnot; exact ht (subset_toMeasurable μ _ hnot)
  filter_upwards [hconv, hii_seq, hdom, hii] with ω hω_conv hω_ii_seq hω_dom hω_ii
  rw [tendsto_atTop]; intro M; rw [eventually_atTop]
  obtain ⟨N, hN⟩ := (htend.eventually (eventually_ge_atTop (M + 1))).exists
  have hlt : M < ∫ y, f_seq N y ∂μ := by linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hω_conv N).eventually (Ioi_mem_nhds hlt))
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
  have hsub_Ioc : Set.Ioc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1.le
  have hle_avg : flowBirkhoffAverage φ (f_seq N) T ω ≤ flowBirkhoffAverage φ f T ω := by
    rw [flowBirkhoffAverage_def, flowBirkhoffAverage_def, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT_pos.le)
    rw [flowOrbitalIntegral_def, flowOrbitalIntegral_def,
      intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
    exact integral_mono_ae (hω_ii_seq N T hT_pos.le).1 (hω_ii T hT_pos.le).1
      (ae_mono (Measure.restrict_mono hsub_Ioc le_rfl) (hω_dom N))
  exact (hT₀ T ((le_max_left _ _).trans hT)).le.trans hle_avg

/-- **Continuous-time ergodic divergence for nonnegative observables with infinite Lebesgue
integral**. -/
theorem IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_atTop_of_lintegral_eq_top
    {φ : ℝ → Ω → Ω} (herg : IsErgodicSemiflow φ μ) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hinf : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ⊤)
    (hii : ∀ᵐ ω ∂μ, ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ f (φ t ω)) volume 0 T) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T ω) atTop atTop := by
  obtain ⟨f_seq, hint, hle, htend⟩ := exists_trunc_tendsto_integral_atTop hf_meas hf_nn hinf
  exact herg.ae_tendsto_flowBirkhoffAverage_atTop_of_tendsto_integral h0 hadd hφ_meas hφ_mp hint
    hle hii htend

end MonotoneErgodicDivergence

section MonotoneDivergenceWitness

/-- The fair coin-flip Bernoulli product probability measure on `ℕ → Bool`. -/
noncomputable def coinFlipMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformBoolMeasure)

/-- Definitional expansion of `MeasureTheory.coinFlipMeasure`. -/
lemma coinFlipMeasure_def :
    coinFlipMeasure = Measure.infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) := rfl

/-- `coinFlipMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureCoinFlipMeasure : IsProbabilityMeasure coinFlipMeasure := by
  rw [coinFlipMeasure_def]; infer_instance

/-- The `k`-th first-success cylinder event `{ω | (∀ j < k, ω j = false) ∧ ω k = true}` on
`ℕ → Bool`. -/
def stPetersburgEvent (k : ℕ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | (∀ j < k, ω j = false) ∧ ω k = true}

/-- Definitional expansion of `MeasureTheory.stPetersburgEvent`. -/
lemma stPetersburgEvent_def (k : ℕ) :
    stPetersburgEvent k = {ω : ℕ → Bool | (∀ j < k, ω j = false) ∧ ω k = true} := rfl

/-- Membership characterization for `MeasureTheory.stPetersburgEvent`. -/
@[simp, grind =]
lemma mem_stPetersburgEvent_iff (k : ℕ) (ω : ℕ → Bool) :
    ω ∈ stPetersburgEvent k ↔ (∀ j < k, ω j = false) ∧ ω k = true := Iff.rfl

private lemma stPetersburgEvent_eq_pi (k : ℕ) :
    stPetersburgEvent k =
      (Finset.range (k + 1) : Set ℕ).pi
        (fun j ↦ if j = k then ({true} : Set Bool) else {false}) := by
  ext ω
  simp only [stPetersburgEvent_def, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
    Finset.mem_range]
  constructor
  · rintro ⟨hfalse, htrue⟩ j hj
    split_ifs with hjk
    · subst hjk; exact htrue
    · exact hfalse j (by omega)
  · intro h; refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h1 := h j (by omega)
      simp only [Nat.ne_of_lt hj, ↓reduceIte, mem_singleton_iff] at h1; exact h1
    · have h2 := h k (Nat.lt_succ_self k)
      simp only [↓reduceIte, mem_singleton_iff] at h2; exact h2

private lemma measurableSet_stPetersburgEvent (k : ℕ) : MeasurableSet (stPetersburgEvent k) := by
  rw [stPetersburgEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun j _ ↦ by
    split_ifs <;> exact MeasurableSet.singleton _

private lemma measure_stPetersburgEvent (k : ℕ) :
    coinFlipMeasure (stPetersburgEvent k) = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  rw [coinFlipMeasure_def, stPetersburgEvent_eq_pi, Measure.infinitePi_pi]
  · calc ∏ j ∈ Finset.range (k + 1),
            uniformBoolMeasure (if j = k then ({true} : Set Bool) else {false})
        = ∏ _j ∈ Finset.range (k + 1), (2 : ℝ≥0∞)⁻¹ :=
          Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> exact uniformBoolMeasure_singleton _
      _ = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by simp
  · intro j _; split_ifs <;> exact MeasurableSet.singleton _

private lemma pairwise_disjoint_stPetersburgEvent : Pairwise (Disjoint on stPetersburgEvent) := by
  intro i j hij; change Disjoint (stPetersburgEvent i) (stPetersburgEvent j); rw [Set.disjoint_left]
  intro ω hωi hωj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := hωj.1 i hlt; rw [hωi.2] at this; exact Bool.noConfusion this
  · have := hωi.1 j hgt; rw [hωj.2] at this; exact Bool.noConfusion this

/-- The `N`-th truncated St. Petersburg payoff `∑_{k < N} 2^{k+1} 1_{A_k}` on `ℕ → Bool`. -/
noncomputable def stPetersburgTrunc (N : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * (stPetersburgEvent k).indicator (1 : (ℕ → Bool) → ℝ) ω

/-- Definitional expansion of `MeasureTheory.stPetersburgTrunc`. -/
lemma stPetersburgTrunc_def (N : ℕ) (ω : ℕ → Bool) :
    stPetersburgTrunc N ω =
      ∑ k ∈ Finset.range N,
        (2 : ℝ) ^ (k + 1) * (stPetersburgEvent k).indicator (1 : (ℕ → Bool) → ℝ) ω := rfl

/-- At horizon `0`, `stPetersburgTrunc 0 ω = 0`. -/
@[simp, grind =]
lemma stPetersburgTrunc_zero (ω : ℕ → Bool) : stPetersburgTrunc 0 ω = 0 := by
  simp [stPetersburgTrunc_def]

/-- Recursive step equation for `stPetersburgTrunc`. -/
@[simp, grind =]
lemma stPetersburgTrunc_succ (N : ℕ) (ω : ℕ → Bool) :
    stPetersburgTrunc (N + 1) ω = stPetersburgTrunc N ω +
      (2 : ℝ) ^ (N + 1) * (stPetersburgEvent N).indicator (1 : (ℕ → Bool) → ℝ) ω := by
  simp [stPetersburgTrunc_def, Finset.sum_range_succ]

/-- The unbounded St. Petersburg observable `∑' k, 2^{k+1} 1_{A_k}` on `ℕ → Bool`. -/
noncomputable def stPetersburgObs (ω : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (k + 1) * (stPetersburgEvent k).indicator (1 : (ℕ → Bool) → ℝ) ω

/-- Definitional expansion of `MeasureTheory.stPetersburgObs`. -/
lemma stPetersburgObs_def (ω : ℕ → Bool) :
    stPetersburgObs ω =
      ∑' k : ℕ, (2 : ℝ) ^ (k + 1) * (stPetersburgEvent k).indicator (1 : (ℕ → Bool) → ℝ) ω := rfl

/-- `stPetersburgObs` is everywhere nonnegative. -/
lemma stPetersburgObs_nonneg (ω : ℕ → Bool) : 0 ≤ stPetersburgObs ω :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma summable_stPetersburg (ω : ℕ → Bool) :
    Summable fun k : ℕ ↦
      (2 : ℝ) ^ (k + 1) * (stPetersburgEvent k).indicator (1 : (ℕ → Bool) → ℝ) ω := by
  by_cases hex : ∃ k : ℕ, ω ∈ stPetersburgEvent k
  · obtain ⟨k₀, hk₀⟩ := hex
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
    have hnot : ω ∉ stPetersburgEvent k :=
      Set.disjoint_left.mp (pairwise_disjoint_stPetersburgEvent (by simpa using hk : k ≠ k₀).symm)
        hk₀
    simp [hnot]
  · push Not at hex
    exact summable_of_ne_finset_zero (s := ∅) fun k _ ↦ by simp [hex k]

private lemma integrable_stPetersburgTerm (k : ℕ) :
    Integrable (fun ω : ℕ → Bool ↦
      (2 : ℝ) ^ (k + 1) * (stPetersburgEvent k).indicator (1 : (ℕ → Bool) → ℝ) ω)
      coinFlipMeasure :=
  ((integrable_const (1 : ℝ)).indicator (measurableSet_stPetersburgEvent k)).const_mul _

private lemma integrable_stPetersburgTrunc (N : ℕ) :
    Integrable (stPetersburgTrunc N) coinFlipMeasure := by
  induction N with
  | zero =>
    rw [show stPetersburgTrunc 0 = 0 by ext ω; simp]
    exact integrable_zero _ _ _
  | succ n ih =>
    have hsucc : stPetersburgTrunc (n + 1) = fun ω ↦ stPetersburgTrunc n ω +
        (2 : ℝ) ^ (n + 1) * (stPetersburgEvent n).indicator (1 : (ℕ → Bool) → ℝ) ω := by
      ext ω; exact stPetersburgTrunc_succ n ω
    rw [hsucc]; exact ih.add (integrable_stPetersburgTerm n)

/-- The `N`-th truncated St. Petersburg observable has exact expectation `N`. -/
theorem integral_stPetersburgTrunc (N : ℕ) :
    ∫ ω, stPetersburgTrunc N ω ∂coinFlipMeasure = (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsucc : stPetersburgTrunc (n + 1) = fun ω ↦ stPetersburgTrunc n ω +
        (2 : ℝ) ^ (n + 1) * (stPetersburgEvent n).indicator (1 : (ℕ → Bool) → ℝ) ω := by
      ext ω; exact stPetersburgTrunc_succ n ω
    rw [hsucc, integral_add (integrable_stPetersburgTrunc n) (integrable_stPetersburgTerm n), ih,
      integral_const_mul, integral_indicator_one (measurableSet_stPetersburgEvent n),
      measureReal_def, measure_stPetersburgEvent, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    push_cast; rfl

/-- Positive active witness for `Ergodic.ae_tendsto_birkhoffAverage_atTop_of_tendsto_integral`:
along the ergodic fair coin-flip Bernoulli shift on `ℕ → Bool`, the Birkhoff time averages of the
St. Petersburg observable diverge to `+∞` almost surely. -/
theorem ae_tendsto_birkhoffAverage_stPetersburgObs_atTop :
    ∀ᵐ ω ∂coinFlipMeasure,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ (TauCeti.Probability.shift Bool) stPetersburgObs n ω)
        atTop atTop := by
  have herg : Ergodic (TauCeti.Probability.shift Bool) coinFlipMeasure :=
    Measure.ergodic_shift_infinitePi_const uniformBoolMeasure
  refine herg.ae_tendsto_birkhoffAverage_atTop_of_tendsto_integral (f_seq := stPetersburgTrunc)
    integrable_stPetersburgTrunc
    (fun N ↦ Eventually.of_forall fun ω ↦ by
      rw [stPetersburgTrunc_def, stPetersburgObs_def]
      exact (summable_stPetersburg ω).sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (by simpa only [integral_stPetersburgTrunc] using (tendsto_natCast_atTop_atTop (R := ℝ)))

end MonotoneDivergenceWitness

/-! ## Section 3: Mutual Singularity via Asymptotic Limits along Filtered Subsequences -/

section FilteredSingularity

variable {X : Type*}

/-- The filter on `ℝ` obtained by restricting `Filter.atTop` to the set of times
`{t : ℝ | r t ∈ S}` where a trajectory `r : ℝ → X` visits `S : Set X`. -/
def atTopOn (r : ℝ → X) (S : Set X) : Filter ℝ :=
  atTop ⊓ Filter.principal {t : ℝ | r t ∈ S}

/-- Definitional expansion of `MeasureTheory.atTopOn`. -/
lemma atTopOn_def (r : ℝ → X) (S : Set X) :
    atTopOn r S = atTop ⊓ Filter.principal {t : ℝ | r t ∈ S} := rfl

/-- `atTopOn r S` is finer than `Filter.atTop`. -/
lemma atTopOn_le_atTop (r : ℝ → X) (S : Set X) : atTopOn r S ≤ atTop := inf_le_left

/-- `atTopOn r S` is finer than the principal filter on `{t : ℝ | r t ∈ S}`. -/
lemma atTopOn_le_principal (r : ℝ → X) (S : Set X) :
    atTopOn r S ≤ Filter.principal {t : ℝ | r t ∈ S} := inf_le_right

/-- Restricting `Filter.atTop` to visits to `Set.univ` recovers `Filter.atTop`. -/
@[simp, grind =] lemma atTopOn_univ (r : ℝ → X) : atTopOn r Set.univ = atTop := by
  simp [atTopOn_def]

/-- Restricting `Filter.atTop` to visits to `∅` collapses to `⊥`. -/
@[simp, grind =] lemma atTopOn_empty (r : ℝ → X) : atTopOn r ∅ = ⊥ := by
  simp [atTopOn_def]

/-- Monotonicity of `atTopOn r` in the target set `S`. -/
lemma atTopOn_mono (r : ℝ → X) {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) : atTopOn r S₁ ≤ atTopOn r S₂ :=
  inf_le_inf_left atTop (Filter.principal_mono.mpr fun _ ht ↦ h ht)

/-- `atTopOn r S` is non-degenerate (`NeBot`) iff `r t ∈ S` holds frequently as `t → +∞`. -/
@[simp, grind =]
lemma neBot_atTopOn_iff (r : ℝ → X) (S : Set X) :
    (atTopOn r S).NeBot ↔ ∃ᶠ t : ℝ in atTop, r t ∈ S := by
  rw [atTopOn_def, Filter.inf_principal_neBot_iff]
  exact ⟨fun h ↦ Filter.frequently_iff.mpr fun hU ↦ h _ hU,
    fun h U hU ↦ Filter.frequently_iff.mp h hU⟩

/-- Explicit recurrence characterization of `(atTopOn r S).NeBot`. -/
lemma neBot_atTopOn_iff_forall (r : ℝ → X) (S : Set X) :
    (atTopOn r S).NeBot ↔ ∀ M : ℝ, ∃ t : ℝ, M ≤ t ∧ r t ∈ S := by
  rw [neBot_atTopOn_iff, Filter.frequently_atTop]

/-- Characterization of `∀ᶠ t in atTopOn r S, p t`. -/
lemma eventually_atTopOn_iff (r : ℝ → X) (S : Set X) (p : ℝ → Prop) :
    (∀ᶠ t in atTopOn r S, p t) ↔ ∃ M : ℝ, ∀ t : ℝ, M ≤ t → r t ∈ S → p t := by
  rw [atTopOn_def, Filter.eventually_inf_principal, Filter.eventually_atTop]; rfl

section MutualSingularityCriteria

variable {α ι Y : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- **General measurability-free mutual singularity via disjoint limit filters**: if `F x` tends
to `k₁ x` along `l₀ x` for `μ`-a.e. `x`, and for `ν`-a.e. `x` there is a non-degenerate subfilter
`l x ≤ l₀ x` along which `F x` tends to a filter `k₂` disjoint from `k₁ x`, then `μ ⟂ₘ ν`. -/
theorem Measure.mutuallySingular_of_ae_tendsto_disjoint {F : α → ι → Y}
    {l₀ l : α → Filter ι} {k₁ : α → Filter Y}
    (hμ : ∀ᵐ x ∂μ, Tendsto (F x) (l₀ x) (k₁ x))
    (hν_le : ∀ᵐ x ∂ν, l x ≤ l₀ x) (hν_ne : ∀ᵐ x ∂ν, (l x).NeBot)
    (hν_lim : ∀ᵐ x ∂ν, ∃ k₂ : Filter Y, Disjoint (k₁ x) k₂ ∧ Tendsto (F x) (l x) k₂) :
    μ ⟂ₘ ν := by
  rw [Measure.mutuallySingular_iff_disjoint_ae, Filter.disjoint_iff]
  refine ⟨{x : α | Tendsto (F x) (l₀ x) (k₁ x)}, hμ,
    {x : α | l x ≤ l₀ x ∧ (l x).NeBot ∧
      ∃ k₂ : Filter Y, Disjoint (k₁ x) k₂ ∧ Tendsto (F x) (l x) k₂},
    ?_, Set.disjoint_left.mpr fun x hxμ ⟨hle, hne, _, hdisj, hxk₂⟩ ↦
      (hne.map (F x)).ne (le_bot_iff.mp (hdisj (hxμ.mono_left hle) hxk₂))⟩
  filter_upwards [hν_le, hν_ne, hν_lim] with x h1 h2 h3; exact ⟨h1, h2, h3⟩

private lemma disjoint_atTop_nhds_real (c : ℝ) : Disjoint (atTop : Filter ℝ) (𝓝 c) := by
  rw [Filter.disjoint_iff]
  refine ⟨Set.Ici (c + 1), eventually_ge_atTop (c + 1), Set.Iio (c + 1),
    Iio_mem_nhds (by linarith), Set.disjoint_left.mpr fun _ hy1 hy2 ↦ ?_⟩
  simp only [mem_Ici, mem_Iio] at hy1 hy2; linarith

/-- **Subfilter version of mutual singularity from divergence vs. convergence**. -/
theorem Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds_mono {F : α → ι → ℝ}
    {l₀ l : α → Filter ι} (hμ : ∀ᵐ x ∂μ, Tendsto (F x) (l₀ x) atTop)
    (hν_le : ∀ᵐ x ∂ν, l x ≤ l₀ x) (hν_ne : ∀ᵐ x ∂ν, (l x).NeBot)
    (hν : ∀ᵐ x ∂ν, ∃ c : ℝ, Tendsto (F x) (l x) (𝓝 c)) : μ ⟂ₘ ν :=
  Measure.mutuallySingular_of_ae_tendsto_disjoint (l₀ := l₀) (l := l)
    (k₁ := fun _ ↦ (atTop : Filter ℝ)) hμ hν_le hν_ne
    (hν.mono fun _ ⟨c, hc⟩ ↦ ⟨𝓝 c, disjoint_atTop_nhds_real c, hc⟩)

/-- **Mutual singularity from divergence to `+∞` vs. convergence along a per-point filter**
(measurability-free). -/
theorem Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds {F : α → ι → ℝ}
    {l : α → Filter ι} (hμ : ∀ᵐ x ∂μ, Tendsto (F x) (l x) atTop)
    (hν_ne : ∀ᵐ x ∂ν, (l x).NeBot) (hν : ∀ᵐ x ∂ν, ∃ c : ℝ, Tendsto (F x) (l x) (𝓝 c)) :
    μ ⟂ₘ ν :=
  Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds_mono hμ
    (Eventually.of_forall fun _ ↦ le_rfl) hν_ne hν

/-- Symmetric variant of `Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds` where
`(l x).NeBot` is assumed `μ`-almost everywhere instead of `ν`-almost everywhere. -/
theorem Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds_left {F : α → ι → ℝ}
    {l : α → Filter ι} (hμ_ne : ∀ᵐ x ∂μ, (l x).NeBot)
    (hμ : ∀ᵐ x ∂μ, Tendsto (F x) (l x) atTop)
    (hν : ∀ᵐ x ∂ν, ∃ c : ℝ, Tendsto (F x) (l x) (𝓝 c)) : μ ⟂ₘ ν := by
  rw [Measure.mutuallySingular_iff_disjoint_ae, Filter.disjoint_iff]
  refine ⟨{x : α | (l x).NeBot ∧ Tendsto (F x) (l x) atTop}, hμ_ne.and hμ,
    {x : α | ∃ c : ℝ, Tendsto (F x) (l x) (𝓝 c)}, hν,
    Set.disjoint_left.mpr fun x ⟨hne, htop⟩ ⟨c, hc⟩ ↦
      (hne.map (F x)).ne (le_bot_iff.mp (disjoint_atTop_nhds_real c htop hc))⟩

/-- **Mutual singularity along `Filter.atTop`** on any nonempty directed preorder `ι`. -/
theorem Measure.mutuallySingular_of_ae_tendsto_atTop_and_nhds [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {F : α → ι → ℝ}
    (hμ : ∀ᵐ x ∂μ, Tendsto (F x) atTop atTop)
    (hν : ∀ᵐ x ∂ν, ∃ c : ℝ, Tendsto (F x) atTop (𝓝 c)) : μ ⟂ₘ ν :=
  Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds hμ
    (Eventually.of_forall fun _ ↦ atTop_neBot) hν

/-- **Mutual singularity along `atTopOn` filtered visits**: if `F x t → +∞` as `t → +∞` for
`μ`-a.e. `x`, while for `ν`-a.e. `x` the trajectory `r x` visits `S` frequently as `t → +∞` and
`F x` converges to a finite limit along `atTopOn (r x) S`, then `μ ⟂ₘ ν`. -/
theorem Measure.mutuallySingular_of_ae_tendsto_atTop_and_atTopOn {F : α → ℝ → ℝ}
    {r : α → ℝ → X} {S : Set X} (hμ : ∀ᵐ x ∂μ, Tendsto (F x) atTop atTop)
    (hν_rec : ∀ᵐ x ∂ν, ∃ᶠ t : ℝ in atTop, r x t ∈ S)
    (hν_lim : ∀ᵐ x ∂ν, ∃ c : ℝ, Tendsto (F x) (atTopOn (r x) S) (𝓝 c)) : μ ⟂ₘ ν :=
  Measure.mutuallySingular_of_ae_tendsto_atTop_and_exists_nhds_mono hμ
    (Eventually.of_forall fun x ↦ atTopOn_le_atTop (r x) S)
    (hν_rec.mono fun x hx ↦ (neBot_atTopOn_iff (r x) S).mpr hx) hν_lim

/-- **Mutual singularity from distinct Hausdorff limits along a filtered subsequence**. -/
theorem Measure.mutuallySingular_of_ae_tendsto_nhds_ne [TopologicalSpace Y] [T2Space Y]
    {F : α → ι → Y} {l₀ l : α → Filter ι} {c₁ c₂ : α → Y}
    (hμ : ∀ᵐ x ∂μ, Tendsto (F x) (l₀ x) (𝓝 (c₁ x)))
    (hν_le : ∀ᵐ x ∂ν, l x ≤ l₀ x) (hν_ne : ∀ᵐ x ∂ν, (l x).NeBot)
    (hν : ∀ᵐ x ∂ν, Tendsto (F x) (l x) (𝓝 (c₂ x))) (hne : ∀ᵐ x ∂ν, c₁ x ≠ c₂ x) :
    μ ⟂ₘ ν :=
  Measure.mutuallySingular_of_ae_tendsto_disjoint hμ hν_le hν_ne
    (by filter_upwards [hν, hne] with x hx hc; exact ⟨𝓝 (c₂ x), disjoint_nhds_nhds.mpr hc, hx⟩)

end MutualSingularityCriteria

section FilteredSingularityWitnesses

/-- Positive nontrivial witness: `Measure.dirac (0 : ℝ) ⟂ₘ Measure.dirac (1 : ℝ)` via
`Measure.mutuallySingular_of_ae_tendsto_atTop_and_atTopOn`. -/
theorem mutuallySingular_dirac_zero_dirac_one_via_atTopOn :
    (Measure.dirac (0 : ℝ)) ⟂ₘ (Measure.dirac (1 : ℝ)) := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ if x = 0 then t else 0
  let r : ℝ → ℝ → ℝ := fun _ t ↦ t
  have h0 : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x = 0 := by
    rw [ae_iff, show {a : ℝ | ¬ a = 0} = ({0} : Set ℝ)ᶜ from rfl,
      Measure.dirac_apply' _ (MeasurableSet.singleton 0).compl]
    simp
  have h1 : ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), x = 1 := by
    rw [ae_iff, show {a : ℝ | ¬ a = 1} = ({1} : Set ℝ)ᶜ from rfl,
      Measure.dirac_apply' _ (MeasurableSet.singleton 1).compl]
    simp
  refine Measure.mutuallySingular_of_ae_tendsto_atTop_and_atTopOn (F := F) (r := r)
    (S := Set.Ici (0 : ℝ)) ?_ ?_ ?_
  · filter_upwards [h0] with x hx; subst hx
    change Tendsto (fun t : ℝ ↦ if (0 : ℝ) = 0 then t else 0) atTop atTop
    simp only [↓reduceIte]; exact tendsto_id
  · filter_upwards [h1] with _ _
    exact Filter.frequently_atTop.mpr fun M ↦ ⟨max M 0, le_max_left _ _, le_max_right _ _⟩
  · filter_upwards [h1] with x hx; subst hx
    refine ⟨0, ?_⟩
    have hF1 : F 1 = fun _ : ℝ ↦ (0 : ℝ) := by ext t; simp [F]
    rw [hF1]; exact tendsto_const_nhds

/-- Negative/sharpness witness for `atTopOn`: `atTopOn id (Iic 0) = ⊥` fails `NeBot`. -/
theorem not_neBot_atTopOn_Iic_zero :
    ¬ (atTopOn (fun t : ℝ ↦ t) (Set.Iic (0 : ℝ))).NeBot := by
  rw [neBot_atTopOn_iff_forall]; push Not
  refine ⟨1, fun _ ht hle ↦ ?_⟩; simp only [mem_Iic] at hle; linarith

/-- Negative witness showing necessity of `(l x).NeBot`: for `μ = ν = Measure.dirac (0 : ℝ)`,
both `Tendsto` hypotheses hold (the second vacuously since `atTopOn = ⊥`), yet `¬ (μ ⟂ₘ μ)`. -/
theorem not_mutuallySingular_dirac_zero_self :
    ¬ ((Measure.dirac (0 : ℝ)) ⟂ₘ (Measure.dirac (0 : ℝ))) ∧
      (∀ᵐ _x ∂(Measure.dirac (0 : ℝ)), Tendsto (fun t : ℝ ↦ t) atTop atTop) ∧
      (∀ᵐ _x ∂(Measure.dirac (0 : ℝ)),
        Tendsto (fun t : ℝ ↦ t) (atTopOn (fun t : ℝ ↦ t) (Set.Iic (0 : ℝ))) (𝓝 0)) := by
  refine ⟨by rw [Measure.MutuallySingular.self_iff]; exact Measure.dirac_ne_zero,
    Eventually.of_forall fun _ ↦ tendsto_id, Eventually.of_forall fun _ ↦ ?_⟩
  rw [Filter.not_neBot.mp not_neBot_atTopOn_Iic_zero]; exact tendsto_bot

end FilteredSingularityWitnesses

end FilteredSingularity

end MeasureTheory

/-! ## Section 4: Multiplicative Group Random Walks, Kingman Drift & Stationary Pushforward -/

namespace Group

/-- The multiplicative partial-product random walk
`mulRandomWalk ω n = ω 0 * ω 1 * ⋯ * ω (n - 1)` associated with a step sequence `ω : ℕ → G`. -/
def mulRandomWalk {G : Type*} [MulOneClass G] (ω : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => mulRandomWalk ω n * ω n

/-- At time `0`, `mulRandomWalk ω 0 = 1`. -/
@[simp, grind =] lemma mulRandomWalk_zero {G : Type*} [MulOneClass G] (ω : ℕ → G) :
    mulRandomWalk ω 0 = 1 := rfl

/-- Recursive step equation `mulRandomWalk ω (n + 1) = mulRandomWalk ω n * ω n`. -/
@[simp, grind =] lemma mulRandomWalk_succ {G : Type*} [MulOneClass G] (ω : ℕ → G) (n : ℕ) :
    mulRandomWalk ω (n + 1) = mulRandomWalk ω n * ω n := rfl

/-- At time `1`, `mulRandomWalk ω 1 = ω 0`. -/
@[grind =] lemma mulRandomWalk_one {G : Type*} [MulOneClass G] (ω : ℕ → G) :
    mulRandomWalk ω 1 = ω 0 := one_mul (ω 0)

/-- Non-recursive list-product expansion of `Group.mulRandomWalk`. -/
lemma mulRandomWalk_def {G : Type*} [Monoid G] (ω : ℕ → G) (n : ℕ) :
    mulRandomWalk ω n = (List.ofFn fun i : Fin n ↦ ω i.val).prod := by
  induction n with
  | zero => simp
  | succ k ih => rw [mulRandomWalk_succ, ih, List.ofFn_succ', List.prod_concat]; rfl

/-- Cocycle additivity `mulRandomWalk ω (m + n) = mulRandomWalk ω m * mulRandomWalk (shift^[m] ω) n`
for a monoid `G`. -/
lemma mulRandomWalk_add {G : Type*} [Monoid G] (ω : ℕ → G) (m n : ℕ) :
    mulRandomWalk ω (m + n) =
      mulRandomWalk ω m * mulRandomWalk ((TauCeti.Probability.shift G)^[m] ω) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, mulRandomWalk_succ, ih, mulRandomWalk_succ, mul_assoc,
      TauCeti.Probability.shift_iterate_apply, Nat.add_comm k m]

/-- Left-peeling step identity `mulRandomWalk ω (n + 1) = ω 0 * mulRandomWalk (shift ω) n`. -/
lemma mulRandomWalk_succ' {G : Type*} [Monoid G] (ω : ℕ → G) (n : ℕ) :
    mulRandomWalk ω (n + 1) = ω 0 * mulRandomWalk (TauCeti.Probability.shift G ω) n := by
  simpa only [Nat.one_add, Function.iterate_one, mulRandomWalk_one] using mulRandomWalk_add ω 1 n

/-- Measurability of `ω ↦ mulRandomWalk ω n` for a measurable monoid multiplication. -/
lemma measurable_mulRandomWalk {G : Type*} [MulOneClass G] [MeasurableSpace G] [MeasurableMul₂ G]
    (n : ℕ) : Measurable (fun ω : ℕ → G ↦ mulRandomWalk ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih => exact ih.mul (measurable_pi_apply k)

end Group

namespace MeasureTheory

section GroupRandomWalkBounds

variable {G : Type*} [MulOneClass G] [MeasurableSpace G] {μ : Measure G}

/-- The normalized expected walk lengths `(∫ ω, len (mulRandomWalk ω n) ∂P) / n` (`n ≥ 1`) are
bounded below by `0`. -/
theorem bddBelow_mulRandomWalk_div {len : G → ℝ} (hnn : ∀ g : G, 0 ≤ len g) :
    BddBelow ((fun n : ℕ ↦
      (∫ ω, len (Group.mulRandomWalk ω n) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) / (n : ℝ)) ''
        Set.Ici 1) :=
  ⟨0, by rintro _ ⟨n, _, rfl⟩; exact div_nonneg (integral_nonneg fun _ ↦ hnn _) (Nat.cast_nonneg n)⟩

/-- The asymptotic Kingman drift of a nonnegative length function is nonnegative. -/
theorem subadditiveConstant_mulRandomWalk_nonneg {len : G → ℝ} (hnn : ∀ g : G, 0 ≤ len g) :
    0 ≤ subadditiveConstant (fun n ω ↦ len (Group.mulRandomWalk ω n))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  rw [subadditiveConstant_def]
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, _, rfl⟩; exact div_nonneg (integral_nonneg fun _ ↦ hnn _) (Nat.cast_nonneg n)

/-- The asymptotic Kingman drift is bounded above by the one-step expectation `∫ g, len g ∂μ`. -/
theorem subadditiveConstant_mulRandomWalk_le_integral [IsProbabilityMeasure μ] {len : G → ℝ}
    (hnn : ∀ g : G, 0 ≤ len g) (hmeas : Measurable len) :
    subadditiveConstant (fun n ω ↦ len (Group.mulRandomWalk ω n))
      (Measure.infinitePi fun _ : ℕ ↦ μ) ≤ ∫ g, len g ∂μ := by
  have hle := subadditiveConstant_le_integral_div (bddBelow_mulRandomWalk_div (μ := μ) hnn)
    (n := 1) le_rfl
  simp only [Group.mulRandomWalk_one, Nat.cast_one, div_one] at hle
  have heq : (∫ ω, len (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) = ∫ g, len g ∂μ :=
    (integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable).symm.trans
      (by rw [Measure.infinitePi_map_eval])
  rwa [heq] at hle

end GroupRandomWalkBounds

section GroupRandomWalkKingman

variable {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [IsProbabilityMeasure μ]

private lemma integrable_len_mulRandomWalk {len : G → ℝ} (hnn : ∀ g : G, 0 ≤ len g)
    (hsub : ∀ g h : G, len (g * h) ≤ len g + len h) (hmeas : Measurable len)
    (hint : Integrable len μ) :
    ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω : ℕ → G ↦ len (Group.mulRandomWalk ω n))
        (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hstep : ∀ k : ℕ,
      Integrable (fun ω : ℕ → G ↦ len (ω k)) (Measure.infinitePi fun _ : ℕ ↦ μ) := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).integrable_comp_of_integrable hint
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · change Integrable (fun ω : ℕ → G ↦ len (Group.mulRandomWalk ω 1)) _
      simpa only [Group.mulRandomWalk_one] using hstep 0
    · refine ((ih (Nat.one_le_iff_ne_zero.mpr hk)).add (hstep k)).mono'
        (hmeas.comp (Group.measurable_mulRandomWalk (k + 1))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnn _), Group.mulRandomWalk_succ]; exact hsub _ _

/-- For any measurable nonnegative subadditive length `len : G → ℝ` with finite first moment under
`μ`, the walk lengths `F n ω := len (Group.mulRandomWalk ω n)` form a subadditive cocycle over the
Bernoulli shift `(ℕ → G, Measure.infinitePi (fun _ ↦ μ))`. -/
theorem isSubadditiveCocycle_mulRandomWalk {len : G → ℝ} (hnn : ∀ g : G, 0 ≤ len g)
    (hsub : ∀ g h : G, len (g * h) ≤ len g + len h) (hmeas : Measurable len)
    (hint : Integrable len μ) :
    IsSubadditiveCocycle (TauCeti.Probability.shift G)
      (fun n ω ↦ len (Group.mulRandomWalk ω n)) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  IsSubadditiveCocycle.of_forall_le
    (fun _ hn ↦ integrable_len_mulRandomWalk hnn hsub hmeas hint _ hn)
    (fun _ _ _ _ _ ↦ by rw [Group.mulRandomWalk_add]; exact hsub _ _)

/-- **Kingman drift theorem for multiplicative group random walks (a.e. form)**. -/
theorem ae_tendsto_len_mulRandomWalk_div {len : G → ℝ} (hnn : ∀ g : G, 0 ≤ len g)
    (hsub : ∀ g h : G, len (g * h) ≤ len g + len h) (hmeas : Measurable len)
    (hint : Integrable len μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ len (Group.mulRandomWalk ω n) / (n : ℝ)) atTop
        (𝓝 (subadditiveConstant (fun n ω ↦ len (Group.mulRandomWalk ω n))
          (Measure.infinitePi fun _ : ℕ ↦ μ))) :=
  (Measure.ergodic_shift_infinitePi_const μ).ae_tendsto_div_subadditiveConstant
    (isSubadditiveCocycle_mulRandomWalk hnn hsub hmeas hint) (bddBelow_mulRandomWalk_div hnn)

/-- **Kingman drift theorem for multiplicative group random walks (`L¹` form)**. -/
theorem tendsto_integral_abs_len_mulRandomWalk_div {len : G → ℝ} (hnn : ∀ g : G, 0 ≤ len g)
    (hsub : ∀ g h : G, len (g * h) ≤ len g + len h) (hmeas : Measurable len)
    (hint : Integrable len μ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |len (Group.mulRandomWalk ω n) / (n : ℝ) -
        subadditiveConstant (fun n ω ↦ len (Group.mulRandomWalk ω n))
          (Measure.infinitePi fun _ : ℕ ↦ μ)| ∂(Measure.infinitePi fun _ : ℕ ↦ μ))
      atTop (𝓝 0) :=
  (Measure.ergodic_shift_infinitePi_const μ).tendsto_integral_abs_div_sub_subadditiveConstant
    (isSubadditiveCocycle_mulRandomWalk hnn hsub hmeas hint) (bddBelow_mulRandomWalk_div hnn)

end GroupRandomWalkKingman

section GroupNormAndWordLength

private lemma groupSeminorm_nonneg {G : Type*} [Group G] (p : GroupSeminorm G) (g : G) :
    0 ≤ p g := by
  have h := map_mul_le_add p g g⁻¹
  rw [mul_inv_cancel, map_one_eq_zero, map_inv_eq_map] at h; linarith

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [IsProbabilityMeasure μ]

/-- **Kingman drift theorem for a `GroupSeminorm`**. -/
theorem ae_tendsto_groupSeminorm_mulRandomWalk_div (p : GroupSeminorm G)
    (hmeas : Measurable (fun g : G ↦ p g)) (hint : Integrable (fun g : G ↦ p g) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ p (Group.mulRandomWalk ω n) / (n : ℝ)) atTop
        (𝓝 (subadditiveConstant (fun n ω ↦ p (Group.mulRandomWalk ω n))
          (Measure.infinitePi fun _ : ℕ ↦ μ))) :=
  ae_tendsto_len_mulRandomWalk_div (groupSeminorm_nonneg p) (fun g h ↦ map_mul_le_add p g h)
    hmeas hint

/-- **Kingman drift theorem for a `GroupNorm`**. -/
theorem ae_tendsto_groupNorm_mulRandomWalk_div (p : GroupNorm G)
    (hmeas : Measurable (fun g : G ↦ p g)) (hint : Integrable (fun g : G ↦ p g) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ p (Group.mulRandomWalk ω n) / (n : ℝ)) atTop
        (𝓝 (subadditiveConstant (fun n ω ↦ p (Group.mulRandomWalk ω n))
          (Measure.infinitePi fun _ : ℕ ↦ μ))) :=
  ae_tendsto_groupSeminorm_mulRandomWalk_div p.toGroupSeminorm hmeas hint

/-- **Kingman drift theorem for `Group.Generators.wordLength`** via `Group.Generators.groupNorm`. -/
theorem ae_tendsto_wordLength_mulRandomWalk_div {ι : Type*} (S : Group.Generators G ι)
    (hmeas : Measurable (fun g : G ↦ (S.wordLength g : ℝ)))
    (hint : Integrable (fun g : G ↦ (S.wordLength g : ℝ)) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ (S.wordLength (Group.mulRandomWalk ω n) : ℝ) / (n : ℝ)) atTop
        (𝓝 (subadditiveConstant (fun n ω ↦ (S.wordLength (Group.mulRandomWalk ω n) : ℝ))
          (Measure.infinitePi fun _ : ℕ ↦ μ))) :=
  ae_tendsto_groupNorm_mulRandomWalk_div S.groupNorm hmeas hint

end GroupNormAndWordLength

section StationaryPushforward

private def consSeq {G : Type*} (p : G × (ℕ → G)) : ℕ → G
  | 0 => p.1
  | n + 1 => p.2 n

private lemma measurable_consSeq {G : Type*} [MeasurableSpace G] :
    Measurable (consSeq (G := G)) :=
  Measurable.of_eval fun n ↦ match n with
    | 0 => measurable_fst
    | k + 1 => (measurable_pi_apply k).comp measurable_snd

private lemma map_prod_consSeq_eq_infinitePi {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map consSeq =
      Measure.infinitePi fun _ : ℕ ↦ μ := by
  let P : Measure (ℕ → G) := Measure.infinitePi fun _ : ℕ ↦ μ
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_consSeq
    (MeasurableSet.pi (Finset.countable_toSet s) fun i hi ↦ ht i hi)]
  let A : Set G := if 0 ∈ s then t 0 else Set.univ
  let s' : Finset ℕ := s.preimage (fun k : ℕ ↦ k + 1) (fun _ _ _ _ h ↦ Nat.succ.inj h)
  let B : Set (ℕ → G) := (s' : Set ℕ).pi (fun k ↦ t (k + 1))
  have hmem_s' : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k ↦ Finset.mem_preimage
  have hpre : consSeq ⁻¹' ((s : Set ℕ).pi t) = A ×ˢ B := by
    ext ⟨g, ω⟩; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, A, B]
    constructor
    · intro h
      refine ⟨?_, fun k hk ↦ h (k + 1) ((hmem_s' k).mp hk)⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨hg, hω⟩ n hn
      cases n with
      | zero => change g ∈ t 0; rwa [ite_eq_left (c := 0 ∈ s) hn] at hg
      | succ k => exact hω k ((hmem_s' k).mpr hn)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun k hk ↦ ht (k + 1) ((hmem_s' k).mp hk)]
  have hprod_s' : ∏ k ∈ s', μ (t (k + 1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    classical
    refine Finset.prod_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, (hmem_s' k).mp hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
    cases i with
    | zero => exact (hne rfl).elim
    | succ k => exact ⟨k, (hmem_s' k).mpr his, rfl⟩
  rw [hprod_s']
  by_cases h0 : 0 ∈ s
  · simp only [A, ite_eq_left h0]; exact Finset.mul_prod_erase s (fun i ↦ μ (t i)) h0
  · simp only [A, ite_eq_right h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- **Head-tail splitting of the i.i.d. product law**: under `P = μ^{⊗ℕ}`, the pair
`ω ↦ (ω 0, shift G ω)` has law `μ.prod P`. -/
theorem map_infinitePi_head_shift_eq_prod {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω : ℕ → G ↦ (ω 0, TauCeti.Probability.shift G ω)) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hsplit : Measurable (fun ω : ℕ → G ↦ (ω 0, TauCeti.Probability.shift G ω)) :=
    (measurable_pi_apply 0).prodMk TauCeti.Probability.measurable_shift
  conv_lhs => rw [← map_prod_consSeq_eq_infinitePi μ]
  rw [Measure.map_map hsplit measurable_consSeq,
    show (fun ω : ℕ → G ↦ (ω 0, TauCeti.Probability.shift G ω)) ∘ consSeq = id by
      ext ⟨g, ω⟩ <;> rfl, Measure.map_id]

/-- **Stationary pushforward integral identity (a.e.-equivariant form)**: if `F : (ℕ → G) → B` is
measurable and `μ^{⊗ℕ}`-almost everywhere equivariant (`F ω = ω 0 • F (shift G ω)`), then the
pushforward law `ν := (μ^{⊗ℕ}).map F` satisfies `∫⁻ g, ν ((g • ·) ⁻¹' E) ∂μ = ν E` for every
measurable set `E ⊆ B`. -/
theorem lintegral_map_preimage_smul_eq_of_equivariant_ae
    {G B : Type*} [MeasurableSpace G] [MeasurableSpace B] [SMul G B] [MeasurableSMul₂ G B]
    {μ : Measure G} [IsProbabilityMeasure μ] {F : (ℕ → G) → B} (hF : Measurable F)
    (heq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      F ω = ω 0 • F (TauCeti.Probability.shift G ω))
    {E : Set B} (hE : MeasurableSet E) :
    ∫⁻ g : G, (Measure.map F (Measure.infinitePi fun _ : ℕ ↦ μ)) ((fun y : B ↦ g • y) ⁻¹' E) ∂μ =
      (Measure.map F (Measure.infinitePi fun _ : ℕ ↦ μ)) E := by
  let P : Measure (ℕ → G) := Measure.infinitePi fun _ : ℕ ↦ μ
  let act : G × (ℕ → G) → B := fun p ↦ p.1 • F p.2
  have hactE : MeasurableSet (act ⁻¹' E) := (measurable_fst.smul (hF.comp measurable_snd)) hE
  have hstep_meas :
      MeasurableSet ((fun ω : ℕ → G ↦ ω 0 • F (TauCeti.Probability.shift G ω)) ⁻¹' E) :=
    ((measurable_pi_apply 0).smul (hF.comp TauCeti.Probability.measurable_shift)) hE
  have hae_set : (F ⁻¹' E : Set (ℕ → G)) =ᵐ[P]
      ((fun ω : ℕ → G ↦ ω 0 • F (TauCeti.Probability.shift G ω)) ⁻¹' E) :=
    heq.mono fun _ hω ↦ by simp only [mem_preimage, hω]
  have hpull : (μ.prod P) (act ⁻¹' E) =
      P ((fun ω : ℕ → G ↦ ω 0 • F (TauCeti.Probability.shift G ω)) ⁻¹' E) := by
    have hcons : ((μ.prod P).map consSeq)
        ((fun ω : ℕ → G ↦ ω 0 • F (TauCeti.Probability.shift G ω)) ⁻¹' E) =
        (μ.prod P) (act ⁻¹' E) := by
      rw [Measure.map_apply measurable_consSeq hstep_meas]; rfl
    rw [← hcons, map_prod_consSeq_eq_infinitePi μ]
  calc ∫⁻ g : G, (P.map F) ((fun y : B ↦ g • y) ⁻¹' E) ∂μ
      = ∫⁻ g : G, P (Prod.mk g ⁻¹' (act ⁻¹' E)) ∂μ := by
        refine lintegral_congr fun g ↦ ?_
        rw [Measure.map_apply hF (measurable_const_smul g hE)]; rfl
    _ = (μ.prod P) (act ⁻¹' E) := (Measure.prod_apply hactE).symm
    _ = P ((fun ω : ℕ → G ↦ ω 0 • F (TauCeti.Probability.shift G ω)) ⁻¹' E) := hpull
    _ = P (F ⁻¹' E) := (measure_congr hae_set).symm
    _ = (P.map F) E := (Measure.map_apply hF hE).symm

/-- **Stationary pushforward integral identity (pointwise-equivariant form)**. -/
theorem lintegral_map_preimage_smul_eq_of_equivariant
    {G B : Type*} [MeasurableSpace G] [MeasurableSpace B] [SMul G B] [MeasurableSMul₂ G B]
    {μ : Measure G} [IsProbabilityMeasure μ] {F : (ℕ → G) → B} (hF : Measurable F)
    (heq : ∀ ω : ℕ → G, F ω = ω 0 • F (TauCeti.Probability.shift G ω))
    {E : Set B} (hE : MeasurableSet E) :
    ∫⁻ g : G, (Measure.map F (Measure.infinitePi fun _ : ℕ ↦ μ)) ((fun y : B ↦ g • y) ⁻¹' E) ∂μ =
      (Measure.map F (Measure.infinitePi fun _ : ℕ ↦ μ)) E :=
  lintegral_map_preimage_smul_eq_of_equivariant_ae hF (Eventually.of_forall heq) hE

end StationaryPushforward

section RandomWalkWitnesses

/-- The symmetric two-point probability measure `1/2 (δ_1 + δ_{-1})` on `ℝ`. -/
noncomputable def pmOneMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ))

/-- Definitional expansion of `MeasureTheory.pmOneMeasure`. -/
lemma pmOneMeasure_def :
    pmOneMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)) := rfl

instance instIsProbabilityMeasurePmOneMeasure : IsProbabilityMeasure pmOneMeasure where
  measure_univ := by
    rw [pmOneMeasure_def, smul_apply, add_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem, mem_univ, Pi.one_apply,
      smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Subadditive nonnegative logarithmic length `x ↦ Real.log (max |x| 1)` on `(ℝ, *, 1)`. -/
noncomputable def realLogLen (x : ℝ) : ℝ := Real.log (max |x| 1)

/-- Definitional expansion of `MeasureTheory.realLogLen`. -/
lemma realLogLen_def (x : ℝ) : realLogLen x = Real.log (max |x| 1) := rfl

/-- `realLogLen 1 = 0`. -/
@[simp, grind =]
lemma realLogLen_one : realLogLen 1 = 0 := by simp [realLogLen_def]

/-- `realLogLen` is everywhere nonnegative. -/
lemma realLogLen_nonneg (x : ℝ) : 0 ≤ realLogLen x :=
  Real.log_nonneg (le_max_right |x| 1)

/-- `realLogLen` is subadditive under multiplication on `ℝ`. -/
lemma realLogLen_mul_le (x y : ℝ) : realLogLen (x * y) ≤ realLogLen x + realLogLen y := by
  rw [realLogLen_def, realLogLen_def, realLogLen_def]
  have hx : 0 < max |x| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hy : 0 < max |y| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hxy : 0 < max |x * y| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [← Real.log_mul hx.ne' hy.ne']
  refine Real.log_le_log hxy (max_le ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg y) hx.le
  · simpa only [mul_one] using mul_le_mul (le_max_right |x| 1) (le_max_right |y| 1)
      zero_le_one hx.le

/-- Positive nontrivial witness for `ae_tendsto_len_mulRandomWalk_div`: on `(ℝ, *, 1)` with step
law `Measure.dirac 2` and subadditive length `realLogLen`, normalized walk lengths converge almost
surely to their Kingman drift constant. -/
theorem ae_tendsto_realLogLen_mulRandomWalk_div :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (2 : ℝ)),
      Tendsto (fun n : ℕ ↦ realLogLen (Group.mulRandomWalk ω n) / (n : ℝ)) atTop
        (𝓝 (subadditiveConstant (fun n ω ↦ realLogLen (Group.mulRandomWalk ω n))
          (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (2 : ℝ)))) :=
  ae_tendsto_len_mulRandomWalk_div realLogLen_nonneg realLogLen_mul_le
    (Real.measurable_log.comp (continuous_abs.max continuous_const).measurable)
    (integrable_dirac (by norm_num [realLogLen_def]))

/-- Positive nontrivial witness for `lintegral_map_preimage_smul_eq_of_equivariant`: under the
non-Dirac symmetric law `pmOneMeasure` on `ℝ`, the equivariant map `F _ := 0` yields a
`pmOneMeasure`-stationary pushforward `Measure.dirac 0`. -/
theorem lintegral_stationary_witness_zero {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ g : ℝ,
      (Measure.map (fun _ : ℕ → ℝ ↦ (0 : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ pmOneMeasure))
        ((fun y : ℝ ↦ g • y) ⁻¹' E) ∂pmOneMeasure =
      (Measure.map (fun _ : ℕ → ℝ ↦ (0 : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ pmOneMeasure)) E :=
  lintegral_map_preimage_smul_eq_of_equivariant measurable_const (fun _ ↦ by simp) hE

/-- Negative sharpness witness dropping equivariance: under `pmOneMeasure` on `ℝ`, the
non-equivariant constant map `F _ := 1` pushes `pmOneMeasure^{⊗ℕ}` forward to `Measure.dirac 1`,
whose stationarity integral on `{1}` is `1/2 ≠ 1 = (Measure.dirac 1) {1}`. -/
theorem lintegral_nonstationary_witness_one :
    ∫⁻ g : ℝ,
      (Measure.map (fun _ : ℕ → ℝ ↦ (1 : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ pmOneMeasure))
        ((fun y : ℝ ↦ g • y) ⁻¹' ({1} : Set ℝ)) ∂pmOneMeasure ≠
      (Measure.map (fun _ : ℕ → ℝ ↦ (1 : ℝ)) (Measure.infinitePi fun _ : ℕ ↦ pmOneMeasure))
        ({1} : Set ℝ) := by
  have hmap : Measure.map (fun _ : ℕ → ℝ ↦ (1 : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ pmOneMeasure) = Measure.dirac (1 : ℝ) := by
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hmap, pmOneMeasure_def]
  simp only [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, smul_eq_mul]
  have h1 : (Measure.dirac (1 : ℝ)) ((fun y : ℝ ↦ (1 : ℝ) * y) ⁻¹' ({1} : Set ℝ)) = 1 := by
    rw [Measure.dirac_apply' _ ((measurable_const_mul (1 : ℝ)) (MeasurableSet.singleton 1))]; simp
  have hm1 : (Measure.dirac (1 : ℝ)) ((fun y : ℝ ↦ (-1 : ℝ) * y) ⁻¹' ({1} : Set ℝ)) = 0 := by
    rw [Measure.dirac_apply' _ ((measurable_const_mul (-1 : ℝ)) (MeasurableSet.singleton 1))]
    simp [show (-1 : ℝ) ≠ 1 by norm_num]
  rw [h1, hm1, add_zero, mul_one,
    Measure.dirac_apply_of_mem (mem_singleton (1 : ℝ))]
  intro heq
  have hmul := congrArg (fun x : ℝ≥0∞ ↦ (2 : ℝ≥0∞) * x) heq
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one] at hmul
  norm_num at hmul

end RandomWalkWitnesses

end MeasureTheory
