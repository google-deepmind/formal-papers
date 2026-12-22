module

public import PaperLib.Probability.Distributions.CountConvergence
public import Mathlib.Data.PNat.Equiv
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Weak Convergence of Discrete-Time Processes on Countable State Spaces

Arbitrary-filter weak convergence (`MeasureTheory.ProbabilityMeasure` and
`MeasureTheory.TendstoInDistribution`) on countable discrete spaces, `ℕ → α`,
`(ℕ → α) × (ℕ → β)`, `ℕ+ → β`, and `(ℕ → α) × (ℕ+ → β)` (without `[l.IsCountablyGenerated]`):

1. **Countable discrete spaces**: `Tendsto μ l (𝓝 ν)` in `ProbabilityMeasure Ω` iff every
   singleton mass `(μ i : Measure Ω).real {x}` converges to `(ν : Measure Ω).real {x}`, with the
   corresponding `TendstoInDistribution` equivalence.
2. **Sequence spaces `ℕ → α`**: via Tychonoff compactness of `Set.univ.pi F` and finite-prefix
   cylinder approximation, weak convergence in `ProbabilityMeasure (ℕ → α)` is equivalent to
   convergence of all finite-prefix pushforwards along `TauCeti.Probability.prefixProj α N` and to
   convergence of all cylinder probabilities `{x | ∀ j : Fin N, x j = w j}`.
3. **Product and `ℕ+` path spaces**: homeomorphisms `piNatProdHomeomorph`, `piPNatHomeomorph`, and
   `piNatProdPiPNatHomeomorph` transport finite-prefix and cylinder characterizations to
   `(ℕ → α) × (ℕ → β)`, `ℕ+ → β`, and `(ℕ → α) × (ℕ+ → β)`.
4. **Witnesses**: truncated-zero Dirac laws on `ℕ → ℕ` converge to `Measure.dirac 0`, whereas
   alternating `Ber(1/2)` laws on `ℕ → Bool` have constant 1D marginals yet do not converge weakly.

## Main declarations

- `MeasureTheory.tendsto_probabilityMeasure_iff_forall_tendsto_singleton_of_countable`,
  `MeasureTheory.tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_countable`
- `MeasureTheory.continuous_prefixProj`,
  `MeasureTheory.tendsto_probabilityMeasure_pi_nat_iff_prefix`,
  `MeasureTheory.tendsto_probabilityMeasure_pi_nat_iff_forall_prefix_singleton`,
  `MeasureTheory.tendstoInDistribution_pi_nat_iff_prefix`,
  `MeasureTheory.tendstoInDistribution_pi_nat_iff_forall_prefix_singleton`
- `MeasureTheory.piNatProdHomeomorph`, `MeasureTheory.piPNatHomeomorph`,
  `MeasureTheory.piNatProdPiPNatHomeomorph`, and the `pi_pnat`, `prod_pi_nat`, and
  `prod_pi_nat_pnat` weak-convergence and `TendstoInDistribution` equivalences
- `MeasureTheory.tendsto_probabilityMeasure_dirac_truncZero`,
  `MeasureTheory.exists_forall_tendsto_eval_not_tendsto_probabilityMeasure_pi_nat`

## References

* Wlodzimierz Bryc, Yizao Wang, *Limit theorems for random Motzkin paths near boundary*,
  arXiv:2304.00924 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open BoundedContinuousFunction Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Countable discrete spaces along arbitrary filters -/

section CountableDiscrete

private noncomputable def bcfIndicatorSet {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    (s : Set Ω) : Ω →ᵇ ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfDiscrete (s.indicator (fun _ ↦ (1 : ℝ))) 1 fun a b ↦ by
    rw [Real.dist_eq]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]

private lemma integral_bcfIndicatorSet {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] (ρ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ y, bcfIndicatorSet s y ∂ρ = ρ.real s := by
  classical
  simpa only [bcfIndicatorSet, BoundedContinuousFunction.mkOfDiscrete_apply, Pi.one_def] using
    integral_indicator_one hs

private lemma measureReal_map_singleton_of_mem {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ρ : ProbabilityMeasure Ω) {e : Ω → ℕ}
    (he : Function.Injective e) {x : Ω} {k : ℕ} (hx : e x = k) :
    ((ρ.map e : ProbabilityMeasure ℕ) : Measure ℕ).real {k} = (ρ : Measure Ω).real {x} := by
  have hpre : e ⁻¹' {k} = {x} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ he (hy.trans hx.symm), fun hy ↦ hy ▸ hx⟩
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (measurable_of_countable e) (measurableSet_singleton k), hpre]

private lemma measureReal_map_singleton_of_notMem {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ρ : ProbabilityMeasure Ω) {e : Ω → ℕ} {k : ℕ}
    (hk : ∀ x : Ω, e x ≠ k) :
    ((ρ.map e : ProbabilityMeasure ℕ) : Measure ℕ).real {k} = 0 := by
  have hpre : e ⁻¹' {k} = ∅ := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact hk y
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (measurable_of_countable e) (measurableSet_singleton k), hpre,
    measureReal_empty]

/-- Weak convergence of probability measures on a countable discrete space along **any** filter `l`
is equivalent to pointwise convergence of all singleton real masses. -/
theorem tendsto_probabilityMeasure_iff_forall_tendsto_singleton_of_countable
    {ι Ω : Type*} [Countable Ω] [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ x : Ω, Tendsto (fun i ↦ (μ i : Measure Ω).real {x}) l (𝓝 ((ν : Measure Ω).real {x})) := by
  constructor
  · intro h x
    simpa only [integral_bcfIndicatorSet _ (measurableSet_singleton x)] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (bcfIndicatorSet ({x} : Set Ω))
  · intro h
    classical
    obtain ⟨e, he⟩ := Countable.exists_injective_nat Ω
    have _ : Nonempty Ω := ν.nonempty
    let g : ℕ → Ω := Function.invFun e
    have hge : g ∘ e = id := funext fun x ↦ Function.leftInverse_invFun he x
    have hnat : Tendsto (fun i ↦ (μ i).map e) l (𝓝 (ν.map e)) := by
      refine ProbabilityTheory.tendsto_iff_forall_tendsto_singleton_anyFilter.mpr fun k ↦ ?_
      by_cases hk : ∃ x : Ω, e x = k
      · obtain ⟨x, hx⟩ := hk
        simp_rw [measureReal_map_singleton_of_mem _ he hx]; exact h x
      · push Not at hk
        simp_rw [measureReal_map_singleton_of_notMem _ hk]; exact tendsto_const_nhds
    have hcomp (ρ : ProbabilityMeasure Ω) : (ρ.map e).map g = ρ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (measurable_of_countable g) (measurable_of_countable e), hge,
        Measure.map_id]
    have hpush : Tendsto (fun i ↦ ((μ i).map e).map g) l (𝓝 ((ν.map e).map g)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hnat
        continuous_of_discreteTopology
    simpa only [hcomp] using hpush

/-- Convergence in distribution (`TendstoInDistribution`) into a countable discrete space along
**any** filter `l` is equivalent to pointwise convergence of singleton event probabilities. -/
theorem tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_countable
    {ι E Ω' : Type*} {Ω : ι → Type*}
    [Countable E] [TopologicalSpace E] [DiscreteTopology E] [MeasurableSpace E] [BorelSpace E]
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ x : E, Tendsto (fun i ↦ (μ i).real (X i ⁻¹' {x})) l (𝓝 (μ'.real (Z ⁻¹' {x}))) := by
  have htfae := tendsto_probabilityMeasure_iff_forall_tendsto_singleton_of_countable
    (μ := fun i ↦ ((μ i).map (X i)).toProbabilityMeasure)
    (ν := (μ'.map Z).toProbabilityMeasure) (l := l)
  simp only [Measure.coe_toProbabilityMeasure, map_measureReal_apply_of_aemeasurable (hX _)
    (measurableSet_singleton _), map_measureReal_apply_of_aemeasurable hZ
    (measurableSet_singleton _)] at htfae
  exact ⟨fun h ↦ htfae.mp h.tendsto, fun h ↦ ⟨hX, hZ, htfae.mpr h⟩⟩

end CountableDiscrete

/-! ### Section 2: Finite-prefix weak convergence on `ℕ → α` -/

section PiNatPrefix

/-- The finite-prefix projection `TauCeti.Probability.prefixProj α N : (ℕ → α) → (Fin N → α)` is
continuous for any topological space `α`. -/
@[fun_prop]
theorem continuous_prefixProj (α : Type*) [TopologicalSpace α] (N : ℕ) :
    Continuous (TauCeti.Probability.prefixProj α N) :=
  continuous_pi fun i ↦ by
    simpa only [TauCeti.Probability.prefixProj_apply] using continuous_apply i.val

private lemma exists_finset_nonempty_measureReal_compl_lt {α : Type*} [Countable α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset α, F.Nonempty ∧ ρ.real (F : Set α)ᶜ < δ := by
  classical
  have htsum_enn : ∑' a : α, ρ {a} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton ρ Set.univ MeasurableSet.univ
  have hsum : HasSum (fun a : α ↦ ρ.real {a}) 1 := by
    have hs := ENNReal.hasSum_toReal (htsum_enn ▸ ENNReal.one_ne_top)
    rwa [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), htsum_enn,
      ENNReal.toReal_one] at hs
  obtain ⟨F₀, hF₀⟩ := (hsum.eventually (Ioi_mem_nhds (sub_lt_self 1 hδ))).exists
  let F : Finset α := insert (Classical.arbitrary α) F₀
  have hsum_le : ∑ a ∈ F₀, ρ.real {a} ≤ ρ.real (F : Set α) := by
    rw [← sum_measureReal_singleton]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      fun _ _ _ ↦ measureReal_nonneg
  refine ⟨F, Finset.insert_nonempty _ _, ?_⟩
  rw [probReal_compl_eq_one_sub (Finset.measurableSet F)]
  linarith [hF₀]

private lemma sum_range_half_pow_lt_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) < 1 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ', show ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1 + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']]
    linarith

private lemma abs_integral_sub_map_prefixProj_le {α : Type*} [Countable α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    (ρ : ProbabilityMeasure (ℕ → α)) (N : ℕ) (f : (ℕ → α) →ᵇ ℝ)
    (g : (Fin N → α) →ᵇ ℝ) (S : Set (Fin N → α)) {ε M : ℝ} (hε : 0 < ε)
    (hS : MeasurableSet S)
    (hbound : ∀ y ∈ TauCeti.Probability.prefixProj α N ⁻¹' S,
      |f y - g (TauCeti.Probability.prefixProj α N y)| ≤ ε / 4)
    (hM : ‖f‖ ≤ M) (hg_norm : ‖g‖ ≤ ‖f‖) :
    |∫ y, f y ∂(ρ : Measure (ℕ → α)) -
        ∫ w, g w ∂((ρ.map (TauCeti.Probability.prefixProj α N) : ProbabilityMeasure (Fin N → α)) :
          Measure (Fin N → α))| ≤
      ε / 4 + 2 * M * (ρ : Measure (ℕ → α)).real (TauCeti.Probability.prefixProj α N ⁻¹' S)ᶜ := by
  let π := TauCeti.Probability.prefixProj α N
  let C : Set (ℕ → α) := π ⁻¹' S
  have hπ : Measurable π := TauCeti.Probability.measurable_prefixProj N
  have hC : MeasurableSet C := hπ hS
  have hmap : ∫ w, g w ∂((ρ.map π : ProbabilityMeasure (Fin N → α)) : Measure (Fin N → α)) =
      ∫ y, g (π y) ∂(ρ : Measure (ℕ → α)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hπ.aemeasurable g.continuous.aestronglyMeasurable
  have hf_int : Integrable (fun y ↦ f y) (ρ : Measure (ℕ → α)) :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun y ↦ f.norm_coe_le_norm y)
  have hg_int : Integrable (fun y ↦ g (π y)) (ρ : Measure (ℕ → α)) :=
    (integrable_const ‖g‖).mono' (g.continuous.measurable.comp hπ).aestronglyMeasurable
      (ae_of_all _ fun y ↦ g.norm_coe_le_norm (π y))
  have hd_int : Integrable (fun y ↦ f y - g (π y)) (ρ : Measure (ℕ → α)) := hf_int.sub hg_int
  have hpiece (E : Set (ℕ → α)) (hE : MeasurableSet E) (c : ℝ)
      (hc : ∀ y ∈ E, ‖f y - g (π y)‖ ≤ c) :
      |∫ y in E, (f y - g (π y)) ∂(ρ : Measure (ℕ → α))| ≤ c * (ρ : Measure (ℕ → α)).real E := by
    have hnorm := norm_integral_le_integral_norm
      (fun y ↦ f y - g (π y)) (μ := (ρ : Measure (ℕ → α)).restrict E)
    have hmono := setIntegral_mono_on hd_int.norm.integrableOn integrableOn_const hE hc
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (hmono.trans_eq ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h1 := (hpiece C hC (ε / 4) fun y hy ↦ by
    simpa only [Real.norm_eq_abs] using hbound y hy).trans
      (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have h2 := hpiece Cᶜ hC.compl (2 * M) fun y _ ↦ by
    linarith [norm_sub_le (f y) (g (π y)), (f.norm_coe_le_norm y).trans hM,
      (g.norm_coe_le_norm (π y)).trans (hg_norm.trans hM)]
  rw [hmap, ← integral_sub hf_int hg_int, ← integral_add_compl hC hd_int]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma tendsto_pi_nat_of_prefix {ι α : Type*}
    [Countable α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : ι → ProbabilityMeasure (ℕ → α)} {ν : ProbabilityMeasure (ℕ → α)} {l : Filter ι}
    (hprefix : ∀ N : ℕ,
      Tendsto (fun i ↦ (μ i).map (TauCeti.Probability.prefixProj α N)) l
        (𝓝 (ν.map (TauCeti.Probability.prefixProj α N)))) :
    Tendsto μ l (𝓝 ν) := by
  classical
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  have _ : Nonempty α := ⟨ν.nonempty.some 0⟩
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  have hf_le_M : ‖f‖ ≤ M := by linarith [norm_nonneg f]
  let η : ℝ := ε / (16 * M)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hF_ex (j : ℕ) : ∃ F : Finset α, F.Nonempty ∧
      (ν : Measure (ℕ → α)).real {x : ℕ → α | x j ∉ F} < η / (2 : ℝ) ^ (j + 1) := by
    obtain ⟨F, hFne, hFlt⟩ := exists_finset_nonempty_measureReal_compl_lt
      ((ν : Measure (ℕ → α)).map fun x : ℕ → α ↦ x j) (δ := η / (2 : ℝ) ^ (j + 1))
      (div_pos hη_pos (by positivity))
    rw [map_measureReal_apply (measurable_pi_apply j) (Finset.measurableSet F).compl] at hFlt
    exact ⟨F, hFne, hFlt⟩
  let F : ℕ → Finset α := fun j ↦ (hF_ex j).choose
  let K : Set (ℕ → α) := Set.univ.pi fun j ↦ (F j : Set α)
  have hN_ex (x : K) : ∃ n : ℕ,
      {y : ℕ → α | ∀ j < n, y j = x.val j} ⊆ f ⁻¹' Metric.ball (f x.val) (ε / 8) := by
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp
      ((Metric.isOpen_ball (x := f x.val) (ε := ε / 8)).preimage f.continuous) x.val
      (Metric.mem_ball_self (by positivity))
    refine ⟨I.sup Nat.succ, fun y hy ↦ hIu fun j hj ↦ ?_⟩
    rw [hy j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Finset.le_sup hj))]; exact (hu j hj).2
  let N_fn : K → ℕ := fun x ↦ (hN_ex x).choose
  let U : K → Set (ℕ → α) := fun x ↦ {y : ℕ → α | ∀ j < N_fn x, y j = x.val j}
  have hU_open (x : K) : IsOpen (U x) := by
    have hset : U x = ⋂ j : Fin (N_fn x), (fun y : ℕ → α ↦ y j.val) ⁻¹' {x.val j.val} := by
      ext y; simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h j ↦ h j.val j.isLt, fun h j hj ↦ h ⟨j, hj⟩⟩
    rw [hset]
    exact isOpen_iInter_of_finite fun j ↦ (isOpen_discrete _).preimage (continuous_apply j.val)
  obtain ⟨t, ht⟩ := (isCompact_univ_pi fun j ↦ (F j).finite_toSet.isCompact).elim_finite_subcover
    U hU_open fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun j _ ↦ rfl⟩
  let N : ℕ := t.sup N_fn
  let extN : (Fin N → α) → (ℕ → α) :=
    fun w j ↦ if h : j < N then w ⟨j, h⟩ else (hF_ex j).choose_spec.1.choose
  let g : (Fin N → α) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfDiscrete (fun w ↦ f (extN w)) (2 * ‖f‖) fun w₁ w₂ ↦ by
      linarith [dist_triangle (f (extN w₁)) 0 (f (extN w₂)),
        (dist_zero_right (f (extN w₁))).trans_le (f.norm_coe_le_norm (extN w₁)),
        (dist_zero_left (f (extN w₂))).trans_le (f.norm_coe_le_norm (extN w₂))]
  have hg_norm : ‖g‖ ≤ ‖f‖ := (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun w ↦
    f.norm_coe_le_norm (extN w)
  let S : Set (Fin N → α) := {w : Fin N → α | ∀ j : Fin N, w j ∈ F j}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hbound : ∀ y ∈ TauCeti.Probability.prefixProj α N ⁻¹' S,
      |f y - g (TauCeti.Probability.prefixProj α N y)| ≤ ε / 4 := by
    intro y hy
    let x_y : ℕ → α := extN (TauCeti.Probability.prefixProj α N y)
    have hx_y_mem : x_y ∈ K := fun j _ ↦ by
      dsimp only [x_y, extN]; split_ifs with hj
      · simpa only [Finset.mem_coe, TauCeti.Probability.prefixProj_apply] using hy ⟨j, hj⟩
      · exact (hF_ex j).choose_spec.1.choose_spec
    obtain ⟨xr, hxr_mem, hy_xr⟩ := Set.mem_iUnion₂.mp (ht hx_y_mem)
    have hy_in_U : y ∈ U xr := fun j hj ↦ by
      have hxy_j : x_y j = y j := by
        dsimp only [x_y, extN]
        rw [dite_eq_left (lt_of_lt_of_le hj (Finset.le_sup hxr_mem)),
          TauCeti.Probability.prefixProj_apply]
      rw [← hxy_j]; exact hy_xr j hj
    have hd1 : dist (f y) (f xr.val) < ε / 8 := (hN_ex xr).choose_spec hy_in_U
    have hd2 : dist (f x_y) (f xr.val) < ε / 8 := (hN_ex xr).choose_spec hy_xr
    change |f y - f x_y| ≤ ε / 4; rw [← Real.dist_eq]
    linarith [dist_triangle_right (f y) (f x_y) (f xr.val)]
  have hν_tail : (ν : Measure (ℕ → α)).real (TauCeti.Probability.prefixProj α N ⁻¹' S)ᶜ < η := by
    have hcompl : (TauCeti.Probability.prefixProj α N ⁻¹' S)ᶜ =
        ⋃ j ∈ (Finset.univ : Finset (Fin N)), {y : ℕ → α | y j.val ∉ F j.val} := by
      ext y; simp [S, TauCeti.Probability.prefixProj_apply]
    have hle_sum := hcompl ▸ measureReal_biUnion_finset_le (μ := (ν : Measure (ℕ → α))) Finset.univ
      fun j : Fin N ↦ {y : ℕ → α | y j.val ∉ F j.val}
    have hsum_bound : ∑ j : Fin N, (ν : Measure (ℕ → α)).real {y : ℕ → α | y j.val ∉ F j.val} ≤
        η * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
      refine (Finset.sum_le_sum fun j _ ↦ ((hF_ex j.val).choose_spec.2).le).trans_eq ?_
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) N, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div, div_eq_mul_inv, inv_pow]
    linarith [mul_lt_mul_of_pos_left (sum_range_half_pow_lt_one N) hη_pos]
  have hg_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hprefix N)) g
  have hS_tend :
      Tendsto (fun i ↦ ((μ i).map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)).real
          Sᶜ) l
        (𝓝 ((ν.map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)).real Sᶜ)) := by
    simpa only [integral_bcfIndicatorSet _ hS.compl] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hprefix N)) (bcfIndicatorSet Sᶜ)
  have hS_ev : ∀ᶠ i in l,
      (μ i : Measure (ℕ → α)).real (TauCeti.Probability.prefixProj α N ⁻¹' S)ᶜ < η := by
    have hmap (ρ : ProbabilityMeasure (ℕ → α)) :
        (ρ.map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)).real Sᶜ =
          (ρ : Measure (ℕ → α)).real (TauCeti.Probability.prefixProj α N ⁻¹' S)ᶜ := by
      rw [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply (TauCeti.Probability.measurable_prefixProj N) hS.compl,
        Set.preimage_compl]
    simpa only [hmap] using hS_tend.eventually (Iio_mem_nhds (hmap ν ▸ hν_tail))
  filter_upwards [(Metric.tendsto_nhds.mp hg_tend) (ε / 8) (by positivity), hS_ev] with i hig hiS
  have h2Mη : 2 * M * η = ε / 8 := by dsimp only [η]; field_simp [hM_pos.ne']; norm_num
  have herr (ρ : ProbabilityMeasure (ℕ → α))
      (hρ : (ρ : Measure (ℕ → α)).real (TauCeti.Probability.prefixProj α N ⁻¹' S)ᶜ < η) :
      |∫ y, f y ∂(ρ : Measure (ℕ → α)) -
        ∫ w, g w ∂(ρ.map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α))| ≤
      3 * ε / 8 := by
    have := abs_integral_sub_map_prefixProj_le ρ N f g S hε hS hbound hf_le_M hg_norm
    nlinarith [mul_le_mul_of_nonneg_left hρ.le (by positivity : 0 ≤ 2 * M)]
  rw [Real.dist_eq] at hig ⊢
  linarith [herr (μ i) hiS, herr ν hν_tail,
    abs_sub_le (∫ y, f y ∂(μ i : Measure (ℕ → α)))
      (∫ w, g w ∂((μ i).map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)))
      (∫ y, f y ∂(ν : Measure (ℕ → α))),
    abs_sub_le (∫ w, g w ∂((μ i).map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)))
      (∫ w, g w ∂(ν.map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)))
      (∫ y, f y ∂(ν : Measure (ℕ → α))),
    abs_sub_comm (∫ w, g w ∂(ν.map (TauCeti.Probability.prefixProj α N) : Measure (Fin N → α)))
      (∫ y, f y ∂(ν : Measure (ℕ → α)))]

private lemma preimage_prefixProj_singleton {α : Type*} (N : ℕ) (w : Fin N → α) :
    TauCeti.Probability.prefixProj α N ⁻¹' {w} = {x : ℕ → α | ∀ j : Fin N, x j = w j} := by
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
    TauCeti.Probability.prefixProj_apply]

section PiNatMeasures

variable {ι α : Type*}
  [Countable α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
  {μ : ι → ProbabilityMeasure (ℕ → α)} {ν : ProbabilityMeasure (ℕ → α)} {l : Filter ι}

/-- Weak convergence in `ProbabilityMeasure (ℕ → α)` along **any** filter `l` (without
`[l.IsCountablyGenerated]`) holds if and only if all finite-prefix pushforwards along
`TauCeti.Probability.prefixProj α N` converge weakly. -/
theorem tendsto_probabilityMeasure_pi_nat_iff_prefix :
    Tendsto μ l (𝓝 ν) ↔
      ∀ N : ℕ, Tendsto (fun i ↦ (μ i).map (TauCeti.Probability.prefixProj α N)) l
        (𝓝 (ν.map (TauCeti.Probability.prefixProj α N))) :=
  ⟨fun h N ↦ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      (continuous_prefixProj α N), tendsto_pi_nat_of_prefix⟩

/-- Weak convergence in `ProbabilityMeasure (ℕ → α)` along **any** filter `l` holds if and only if
all finite-prefix cylinder probabilities `{x | ∀ j : Fin N, x j = w j}` converge. -/
theorem tendsto_probabilityMeasure_pi_nat_iff_forall_prefix_singleton :
    Tendsto μ l (𝓝 ν) ↔
      ∀ (N : ℕ) (w : Fin N → α),
        Tendsto (fun i ↦ (μ i : Measure (ℕ → α)).real {x | ∀ j : Fin N, x j = w j}) l
          (𝓝 ((ν : Measure (ℕ → α)).real {x | ∀ j : Fin N, x j = w j})) := by
  rw [tendsto_probabilityMeasure_pi_nat_iff_prefix]
  refine forall_congr' fun N ↦ ?_
  rw [tendsto_probabilityMeasure_iff_forall_tendsto_singleton_of_countable]
  refine forall_congr' fun w ↦ ?_
  simp only [ProbabilityMeasure.toMeasure_map, map_measureReal_apply
    (TauCeti.Probability.measurable_prefixProj N) (measurableSet_singleton w),
    preimage_prefixProj_singleton]

end PiNatMeasures

private lemma tendstoInDistribution_iff_toProbabilityMeasure {ι E Ω' : Type*} {Ω : ι → Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      Tendsto (fun i ↦ ((μ i).map (X i)).toProbabilityMeasure) l
        (𝓝 (μ'.map Z).toProbabilityMeasure) :=
  ⟨fun h ↦ h.tendsto, fun h ↦ ⟨hX, hZ, h⟩⟩

private lemma probabilityMeasure_map_toProbabilityMeasure {Ω₀ X Y : Type*}
    [MeasurableSpace Ω₀] {ρ : Measure Ω₀} [IsProbabilityMeasure ρ]
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω₀ → X} (hf : AEMeasurable f ρ) {g : X → Y} (hg : Measurable g) :
    ProbabilityMeasure.map (ρ.map f).toProbabilityMeasure g =
      (ρ.map (g ∘ f)).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf]

private lemma tendstoInDistribution_map_prefix {ι X Y Ω' : Type*} {Ω : ι → Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_rv : (i : ι) → Ω i → X} {Z : Ω' → X} {l : Filter ι}
    (hX : ∀ i, AEMeasurable (X_rv i) (μ i)) (hZ : AEMeasurable Z μ')
    (π : X → Y) (hπ : Measurable π) :
    Tendsto (fun i ↦ ProbabilityMeasure.map ((μ i).map (X_rv i)).toProbabilityMeasure π) l
        (𝓝 (ProbabilityMeasure.map (μ'.map Z).toProbabilityMeasure π)) ↔
      TendstoInDistribution (fun i ↦ π ∘ X_rv i) l (π ∘ Z) μ μ' := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure (fun i ↦ hπ.comp_aemeasurable (hX i))
    (hπ.comp_aemeasurable hZ)]
  simp_rw [probabilityMeasure_map_toProbabilityMeasure (hX _) hπ,
    probabilityMeasure_map_toProbabilityMeasure hZ hπ]

private lemma tendsto_map_cyl_congr {ι E Ω' : Type*} {Ω : ι → Type*}
    [MeasurableSpace E] [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ')
    {C : Set E} (hC : MeasurableSet C) :
    Tendsto (fun i ↦ (((μ i).map (X i)).toProbabilityMeasure : Measure E).real C) l
        (𝓝 (((μ'.map Z).toProbabilityMeasure : Measure E).real C)) ↔
      Tendsto (fun i ↦ (μ i).real (X i ⁻¹' C)) l (𝓝 (μ'.real (Z ⁻¹' C))) := by
  simp only [Measure.coe_toProbabilityMeasure, map_measureReal_apply_of_aemeasurable (hX _) hC,
    map_measureReal_apply_of_aemeasurable hZ hC]

section PiNatInDist

variable {ι α Ω' : Type*} {Ω : ι → Type*}
  [Countable α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
  [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {X : (i : ι) → Ω i → ℕ → α} {Z : Ω' → ℕ → α} {l : Filter ι}

/-- Convergence in distribution on `ℕ → α` along **any** filter `l` holds if and only if the
finite prefixes `TauCeti.Probability.prefixProj α N ∘ X i` converge in distribution to
`TauCeti.Probability.prefixProj α N ∘ Z` for every `N : ℕ`. -/
theorem tendstoInDistribution_pi_nat_iff_prefix
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ N : ℕ, TendstoInDistribution
        (fun i ↦ TauCeti.Probability.prefixProj α N ∘ X i) l
        (TauCeti.Probability.prefixProj α N ∘ Z) μ μ' := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_pi_nat_iff_prefix]
  exact forall_congr' fun N ↦ tendstoInDistribution_map_prefix hX hZ _
    (TauCeti.Probability.measurable_prefixProj N)

/-- Convergence in distribution on `ℕ → α` along **any** filter `l` holds if and only if all
finite-prefix cylinder probabilities `{ω | ∀ j : Fin N, X i ω j = w j}` converge. -/
theorem tendstoInDistribution_pi_nat_iff_forall_prefix_singleton
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ (N : ℕ) (w : Fin N → α),
        Tendsto (fun i ↦ (μ i).real {ω | ∀ j : Fin N, X i ω j = w j}) l
          (𝓝 (μ'.real {ω | ∀ j : Fin N, Z ω j = w j})) := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_pi_nat_iff_forall_prefix_singleton]
  refine forall₂_congr fun N w ↦ tendsto_map_cyl_congr hX hZ ?_
  rw [← preimage_prefixProj_singleton]
  exact (TauCeti.Probability.measurable_prefixProj N) (measurableSet_singleton w)

end PiNatInDist

end PiNatPrefix

/-! ### Section 3: Pair spaces `(ℕ → α) × (ℕ → β)`, `ℕ+ → β`, and `(ℕ → α) × (ℕ+ → β)` -/

section PairAndPNat

/-- Canonical homeomorphism `(ℕ → α) × (ℕ → β) ≃ₜ (ℕ → α × β)` pairing trajectories pointwise
in time. -/
def piNatProdHomeomorph (α β : Type*) [TopologicalSpace α] [TopologicalSpace β] :
    (ℕ → α) × (ℕ → β) ≃ₜ (ℕ → α × β) where
  toFun p n := (p.1 n, p.2 n)
  invFun f := (fun n ↦ (f n).1, fun n ↦ (f n).2)
  left_inv p := by ext <;> rfl
  right_inv f := by ext <;> rfl
  continuous_toFun := continuous_pi fun n ↦
    ((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd)
  continuous_invFun :=
    (continuous_pi fun n ↦ continuous_fst.comp (continuous_apply n)).prodMk
      (continuous_pi fun n ↦ continuous_snd.comp (continuous_apply n))

/-- Pointwise evaluation of `piNatProdHomeomorph`. -/
@[simp]
theorem piNatProdHomeomorph_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : (ℕ → α) × (ℕ → β)) (n : ℕ) :
    piNatProdHomeomorph α β p n = (p.1 n, p.2 n) :=
  rfl

/-- Inverse evaluation of `piNatProdHomeomorph`. -/
@[simp]
theorem piNatProdHomeomorph_symm_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : ℕ → α × β) :
    (piNatProdHomeomorph α β).symm f = (fun n ↦ (f n).1, fun n ↦ (f n).2) :=
  rfl

/-- Canonical homeomorphism `(ℕ+ → β) ≃ₜ (ℕ → β)` reindexing positive time via
`Equiv.pnatEquivNat`. -/
def piPNatHomeomorph (β : Type*) [TopologicalSpace β] : (ℕ+ → β) ≃ₜ (ℕ → β) :=
  Homeomorph.piCongrLeft (Y := fun _ ↦ β) Equiv.pnatEquivNat

/-- Pointwise evaluation of `piPNatHomeomorph`. -/
@[simp]
theorem piPNatHomeomorph_apply {β : Type*} [TopologicalSpace β] (y : ℕ+ → β) (n : ℕ) :
    piPNatHomeomorph β y n = y ⟨n + 1, Nat.succ_pos n⟩ :=
  Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ β) Equiv.pnatEquivNat y ⟨n + 1, Nat.succ_pos n⟩

/-- Inverse evaluation of `piPNatHomeomorph`. -/
@[simp]
theorem piPNatHomeomorph_symm_apply {β : Type*} [TopologicalSpace β] (z : ℕ → β) (i : ℕ+) :
    (piPNatHomeomorph β).symm z i = z i.natPred :=
  rfl

/-- Canonical homeomorphism `(ℕ → α) × (ℕ+ → β) ≃ₜ (ℕ → α × β)` shifting the `ℕ+`-indexed factor
by one step and pairing coordinates pointwise. -/
def piNatProdPiPNatHomeomorph (α β : Type*) [TopologicalSpace α] [TopologicalSpace β] :
    (ℕ → α) × (ℕ+ → β) ≃ₜ (ℕ → α × β) :=
  (Homeomorph.prodCongr (Homeomorph.refl (ℕ → α)) (piPNatHomeomorph β)).trans
    (piNatProdHomeomorph α β)

/-- Pointwise evaluation of `piNatProdPiPNatHomeomorph`. -/
@[simp]
theorem piNatProdPiPNatHomeomorph_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : (ℕ → α) × (ℕ+ → β)) (n : ℕ) :
    piNatProdPiPNatHomeomorph α β p n = (p.1 n, p.2 ⟨n + 1, Nat.succ_pos n⟩) := by
  simp [piNatProdPiPNatHomeomorph]

/-- Inverse evaluation of `piNatProdPiPNatHomeomorph`. -/
@[simp]
theorem piNatProdPiPNatHomeomorph_symm_apply {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (f : ℕ → α × β) :
    (piNatProdPiPNatHomeomorph α β).symm f = (fun n ↦ (f n).1, fun i ↦ (f i.natPred).2) := by
  ext <;> simp [piNatProdPiPNatHomeomorph]

private lemma probabilityMeasure_map_map {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ρ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    (ρ.map f).map g = ρ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private lemma tendsto_probabilityMeasure_map_homeomorph_iff {ι X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔ Tendsto (fun i ↦ (μ i).map e) l (𝓝 (ν.map e)) := by
  refine ⟨fun h ↦ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.continuous,
    fun h ↦ ?_⟩
  have hcomp (ρ : ProbabilityMeasure X) : (ρ.map e).map e.symm = ρ := by
    rw [probabilityMeasure_map_map ρ e.continuous.measurable e.symm.continuous.measurable]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Homeomorph.symm_comp_self, Measure.map_id]
  simpa only [hcomp] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.symm.continuous

private lemma tendsto_prod_pi_nat_of_prefix {ι α β X : Type*}
    [Countable α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    [Countable β] [TopologicalSpace β] [DiscreteTopology β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ (ℕ → α × β)) {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    {l : Filter ι} (π : ∀ N : ℕ, X → (Fin N → α) × (Fin N → β)) (hπ : ∀ N, Measurable (π N))
    (hfactor : ∀ N p (j : Fin N),
      TauCeti.Probability.prefixProj (α × β) N (e p) j = ((π N p).1 j, (π N p).2 j))
    (h : ∀ N, Tendsto (fun i ↦ (μ i).map (π N)) l (𝓝 (ν.map (π N)))) :
    Tendsto μ l (𝓝 ν) := by
  rw [tendsto_probabilityMeasure_map_homeomorph_iff e, tendsto_probabilityMeasure_pi_nat_iff_prefix]
  intro N
  let φ : (Fin N → α) × (Fin N → β) → (Fin N → α × β) := fun q j ↦ (q.1 j, q.2 j)
  have hcomp : TauCeti.Probability.prefixProj (α × β) N ∘ e = φ ∘ π N := by
    funext p; ext j <;> [exact congrArg Prod.fst (hfactor N p j);
      exact congrArg Prod.snd (hfactor N p j)]
  have hrew₁ (ρ : ProbabilityMeasure X) :
      (ρ.map e).map (TauCeti.Probability.prefixProj (α × β) N) =
        (ρ.map (π N)).map φ := by
    rw [probabilityMeasure_map_map ρ e.continuous.measurable
        (TauCeti.Probability.measurable_prefixProj N),
      probabilityMeasure_map_map ρ (hπ N) continuous_of_discreteTopology.measurable, hcomp]
  simpa only [hrew₁] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h N)
    continuous_of_discreteTopology

private lemma tendsto_prodPrefix_forall_singleton_iff {ι X A B : Type*}
    [MeasurableSpace X]
    [Countable A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Countable B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {l : Filter ι}
    (π : X → A × B) (hπ : Measurable π) :
    Tendsto (fun i ↦ (μ i).map π) l (𝓝 (ν.map π)) ↔
      ∀ (u : A) (v : B),
        Tendsto (fun i ↦ (μ i : Measure X).real (π ⁻¹' {(u, v)})) l
          (𝓝 ((ν : Measure X).real (π ⁻¹' {(u, v)}))) := by
  rw [tendsto_probabilityMeasure_iff_forall_tendsto_singleton_of_countable]
  have hmap (ρ : ProbabilityMeasure X) (u : A) (v : B) :
      ((ρ.map π : ProbabilityMeasure (A × B)) : Measure (A × B)).real {(u, v)} =
        (ρ : Measure X).real (π ⁻¹' {(u, v)}) := by
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hπ (measurableSet_singleton (u, v))]
  exact ⟨fun h u v ↦ by simpa only [hmap] using h (u, v),
    fun h ⟨u, v⟩ ↦ by simpa only [hmap] using h u v⟩

private lemma measurable_pnatPrefixProj {β : Type*} [MeasurableSpace β] (N : ℕ) :
    Measurable (fun (y : ℕ+ → β) (j : Fin N) ↦ y (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+)) :=
  Measurable.of_eval fun j : Fin N ↦ measurable_pi_apply (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+)

private lemma continuous_pnatPrefixProj {β : Type*} [TopologicalSpace β] (N : ℕ) :
    Continuous (fun (y : ℕ+ → β) (j : Fin N) ↦ y (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+)) :=
  continuous_pi fun j : Fin N ↦ continuous_apply (⟨j.val + 1, Nat.succ_pos _⟩ : ℕ+)

private lemma preimage_prodPrefixProj_singleton {α β : Type*} (N : ℕ)
    (u : Fin N → α) (v : Fin N → β) :
    Prod.map (TauCeti.Probability.prefixProj α N) (TauCeti.Probability.prefixProj β N) ⁻¹'
        {(u, v)} =
      {p : (ℕ → α) × (ℕ → β) | (∀ j : Fin N, p.1 j = u j) ∧ (∀ j : Fin N, p.2 j = v j)} := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.map_apply, Prod.mk.injEq,
    funext_iff, TauCeti.Probability.prefixProj_apply, Set.mem_ofPred_eq]

private lemma preimage_pnatPrefixProj_singleton {β : Type*} (N : ℕ) (v : Fin N → β) :
    (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩) ⁻¹' {v} =
      {y : ℕ+ → β | ∀ j : Fin N, y ⟨j.val + 1, Nat.succ_pos _⟩ = v j} := by
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]

private lemma preimage_prodNatPNatPrefixProj_singleton {α β : Type*} (N : ℕ)
    (u : Fin N → α) (v : Fin N → β) :
    Prod.map (TauCeti.Probability.prefixProj α N)
        (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩) ⁻¹' {(u, v)} =
      {p : (ℕ → α) × (ℕ+ → β) | (∀ j : Fin N, p.1 j = u j) ∧
        (∀ j : Fin N, p.2 ⟨j.val + 1, Nat.succ_pos _⟩ = v j)} := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.map_apply, Prod.mk.injEq,
    funext_iff, TauCeti.Probability.prefixProj_apply, Set.mem_ofPred_eq]

section PiPNat

variable {ι β : Type*}
  [Countable β] [TopologicalSpace β] [DiscreteTopology β] [MeasurableSpace β] [BorelSpace β]

/-- Weak convergence in `ProbabilityMeasure (ℕ+ → β)` along any filter `l` via positive-time
prefixes `j : Fin N ↦ ⟨j.1 + 1, Nat.succ_pos _⟩`. -/
theorem tendsto_probabilityMeasure_pi_pnat_iff_prefix
    {μ : ι → ProbabilityMeasure (ℕ+ → β)} {ν : ProbabilityMeasure (ℕ+ → β)} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ N : ℕ,
        Tendsto (fun i ↦ (μ i).map (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩))
          l (𝓝 (ν.map (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩))) := by
  rw [tendsto_probabilityMeasure_map_homeomorph_iff (piPNatHomeomorph β),
    tendsto_probabilityMeasure_pi_nat_iff_prefix]
  refine forall_congr' fun N ↦ ?_
  have hcomp : TauCeti.Probability.prefixProj β N ∘ piPNatHomeomorph β =
      fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩ := by
    funext y j; simp only [Function.comp_apply, TauCeti.Probability.prefixProj_apply,
      piPNatHomeomorph_apply]
  simp only [probabilityMeasure_map_map _ (piPNatHomeomorph β).continuous.measurable
    (TauCeti.Probability.measurable_prefixProj N), hcomp]

/-- Weak convergence in `ProbabilityMeasure (ℕ+ → β)` along any filter `l` via positive-time
finite-prefix cylinder probabilities. -/
theorem tendsto_probabilityMeasure_pi_pnat_iff_forall_prefix_singleton
    {μ : ι → ProbabilityMeasure (ℕ+ → β)} {ν : ProbabilityMeasure (ℕ+ → β)} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ (N : ℕ) (v : Fin N → β),
        Tendsto (fun i ↦ (μ i : Measure (ℕ+ → β)).real
            {y | ∀ j : Fin N, y ⟨j.val + 1, Nat.succ_pos _⟩ = v j}) l
          (𝓝 ((ν : Measure (ℕ+ → β)).real
            {y | ∀ j : Fin N, y ⟨j.val + 1, Nat.succ_pos _⟩ = v j})) := by
  rw [tendsto_probabilityMeasure_pi_pnat_iff_prefix]
  refine forall_congr' fun N ↦ ?_
  rw [tendsto_probabilityMeasure_iff_forall_tendsto_singleton_of_countable]
  refine forall_congr' fun v ↦ ?_
  simp only [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (measurable_pnatPrefixProj N) (measurableSet_singleton v),
    preimage_pnatPrefixProj_singleton]

variable {Ω' : Type*} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {X : (i : ι) → Ω i → ℕ+ → β} {Z : Ω' → ℕ+ → β} {l : Filter ι}

/-- Convergence in distribution on `ℕ+ → β` along any filter `l` via positive-time prefixes. -/
theorem tendstoInDistribution_pi_pnat_iff_prefix
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ N : ℕ, TendstoInDistribution
        (fun i ω (j : Fin N) ↦ X i ω ⟨j.val + 1, Nat.succ_pos _⟩) l
        (fun ω (j : Fin N) ↦ Z ω ⟨j.val + 1, Nat.succ_pos _⟩) μ μ' := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_pi_pnat_iff_prefix]
  exact forall_congr' fun N ↦ tendstoInDistribution_map_prefix hX hZ _ (measurable_pnatPrefixProj N)

/-- Convergence in distribution on `ℕ+ → β` along any filter `l` via positive-time cylinder
probabilities. -/
theorem tendstoInDistribution_pi_pnat_iff_forall_prefix_singleton
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ (N : ℕ) (v : Fin N → β),
        Tendsto (fun i ↦ (μ i).real {ω | ∀ j : Fin N, X i ω ⟨j.val + 1, Nat.succ_pos _⟩ = v j}) l
          (𝓝 (μ'.real {ω | ∀ j : Fin N, Z ω ⟨j.val + 1, Nat.succ_pos _⟩ = v j})) := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_pi_pnat_iff_forall_prefix_singleton]
  refine forall₂_congr fun N v ↦ tendsto_map_cyl_congr hX hZ ?_
  rw [← preimage_pnatPrefixProj_singleton]
  exact (measurable_pnatPrefixProj N) (measurableSet_singleton v)

end PiPNat

section ProdSpaces

variable {ι α β : Type*}
  [Countable α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
  [Countable β] [TopologicalSpace β] [DiscreteTopology β] [MeasurableSpace β] [BorelSpace β]

/-- Weak convergence in `ProbabilityMeasure ((ℕ → α) × (ℕ → β))` along any filter `l` via paired
finite-prefix pushforwards. -/
theorem tendsto_probabilityMeasure_prod_pi_nat_iff_prefix
    {μ : ι → ProbabilityMeasure ((ℕ → α) × (ℕ → β))}
    {ν : ProbabilityMeasure ((ℕ → α) × (ℕ → β))} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ N : ℕ, Tendsto (fun i ↦ (μ i).map (Prod.map (TauCeti.Probability.prefixProj α N)
            (TauCeti.Probability.prefixProj β N))) l
          (𝓝 (ν.map (Prod.map (TauCeti.Probability.prefixProj α N)
            (TauCeti.Probability.prefixProj β N)))) :=
  ⟨fun h N ↦ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      ((continuous_prefixProj α N).prodMap (continuous_prefixProj β N)),
    tendsto_prod_pi_nat_of_prefix (piNatProdHomeomorph α β)
      (fun N ↦ Prod.map (TauCeti.Probability.prefixProj α N) (TauCeti.Probability.prefixProj β N))
      (fun N ↦ (TauCeti.Probability.measurable_prefixProj N).prodMap
        (TauCeti.Probability.measurable_prefixProj N)) (fun _ _ _ ↦ rfl)⟩

/-- Weak convergence in `ProbabilityMeasure ((ℕ → α) × (ℕ → β))` along any filter `l` via paired
finite-prefix cylinder probabilities. -/
theorem tendsto_probabilityMeasure_prod_pi_nat_iff_forall_prefix_singleton
    {μ : ι → ProbabilityMeasure ((ℕ → α) × (ℕ → β))}
    {ν : ProbabilityMeasure ((ℕ → α) × (ℕ → β))} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ (N : ℕ) (u : Fin N → α) (v : Fin N → β),
        Tendsto (fun i ↦ (μ i : Measure ((ℕ → α) × (ℕ → β))).real
            {p | (∀ j : Fin N, p.1 j = u j) ∧ (∀ j : Fin N, p.2 j = v j)}) l
          (𝓝 ((ν : Measure ((ℕ → α) × (ℕ → β))).real
            {p | (∀ j : Fin N, p.1 j = u j) ∧ (∀ j : Fin N, p.2 j = v j)})) := by
  rw [tendsto_probabilityMeasure_prod_pi_nat_iff_prefix]
  refine forall_congr' fun N ↦ ?_
  rw [tendsto_prodPrefix_forall_singleton_iff _
    ((TauCeti.Probability.measurable_prefixProj N).prodMap
      (TauCeti.Probability.measurable_prefixProj N))]
  simp only [preimage_prodPrefixProj_singleton]

/-- Weak convergence in `ProbabilityMeasure ((ℕ → α) × (ℕ+ → β))` along any filter `l` via mixed
`ℕ`- and `ℕ+`-prefix pushforwards. -/
theorem tendsto_probabilityMeasure_prod_pi_nat_pnat_iff_prefix
    {μ : ι → ProbabilityMeasure ((ℕ → α) × (ℕ+ → β))}
    {ν : ProbabilityMeasure ((ℕ → α) × (ℕ+ → β))} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ N : ℕ, Tendsto (fun i ↦ (μ i).map (Prod.map (TauCeti.Probability.prefixProj α N)
            (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩))) l
          (𝓝 (ν.map (Prod.map (TauCeti.Probability.prefixProj α N)
            (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩)))) :=
  ⟨fun h N ↦ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      ((continuous_prefixProj α N).prodMap (continuous_pnatPrefixProj N)),
    tendsto_prod_pi_nat_of_prefix (piNatProdPiPNatHomeomorph α β)
      (fun N ↦ Prod.map (TauCeti.Probability.prefixProj α N)
        (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩))
      (fun N ↦ (TauCeti.Probability.measurable_prefixProj N).prodMap (measurable_pnatPrefixProj N))
      (fun _ ⟨_, _⟩ _ ↦ by simp only [TauCeti.Probability.prefixProj_apply,
        piNatProdPiPNatHomeomorph_apply, Prod.map_apply])⟩

/-- Weak convergence in `ProbabilityMeasure ((ℕ → α) × (ℕ+ → β))` along any filter `l` via mixed
finite-prefix cylinder probabilities. -/
theorem tendsto_probabilityMeasure_prod_pi_nat_pnat_iff_forall_prefix_singleton
    {μ : ι → ProbabilityMeasure ((ℕ → α) × (ℕ+ → β))}
    {ν : ProbabilityMeasure ((ℕ → α) × (ℕ+ → β))} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ (N : ℕ) (u : Fin N → α) (v : Fin N → β),
        Tendsto (fun i ↦ (μ i : Measure ((ℕ → α) × (ℕ+ → β))).real
            {p | (∀ j : Fin N, p.1 j = u j) ∧
              (∀ j : Fin N, p.2 ⟨j.val + 1, Nat.succ_pos _⟩ = v j)}) l
          (𝓝 ((ν : Measure ((ℕ → α) × (ℕ+ → β))).real
            {p | (∀ j : Fin N, p.1 j = u j) ∧
              (∀ j : Fin N, p.2 ⟨j.val + 1, Nat.succ_pos _⟩ = v j)})) := by
  rw [tendsto_probabilityMeasure_prod_pi_nat_pnat_iff_prefix]
  refine forall_congr' fun N ↦ ?_
  rw [tendsto_prodPrefix_forall_singleton_iff _
    ((TauCeti.Probability.measurable_prefixProj N).prodMap (measurable_pnatPrefixProj N))]
  simp only [preimage_prodNatPNatPrefixProj_singleton]

variable {Ω' : Type*} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}

/-- Convergence in distribution on `(ℕ → α) × (ℕ → β)` along any filter `l` via paired prefixes. -/
theorem tendstoInDistribution_prod_pi_nat_iff_prefix
    {X : (i : ι) → Ω i → (ℕ → α) × (ℕ → β)} {Z : Ω' → (ℕ → α) × (ℕ → β)}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ N : ℕ, TendstoInDistribution
        (fun i ↦ Prod.map (TauCeti.Probability.prefixProj α N)
          (TauCeti.Probability.prefixProj β N) ∘ X i) l
        (Prod.map (TauCeti.Probability.prefixProj α N)
          (TauCeti.Probability.prefixProj β N) ∘ Z) μ μ' := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_prod_pi_nat_iff_prefix]
  exact forall_congr' fun N ↦ tendstoInDistribution_map_prefix hX hZ _
    ((TauCeti.Probability.measurable_prefixProj N).prodMap
      (TauCeti.Probability.measurable_prefixProj N))

/-- Convergence in distribution on `(ℕ → α) × (ℕ → β)` along any filter `l` via paired cylinder
probabilities. -/
theorem tendstoInDistribution_prod_pi_nat_iff_forall_prefix_singleton
    {X : (i : ι) → Ω i → (ℕ → α) × (ℕ → β)} {Z : Ω' → (ℕ → α) × (ℕ → β)}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ (N : ℕ) (u : Fin N → α) (v : Fin N → β),
        Tendsto (fun i ↦ (μ i).real {ω | (∀ j : Fin N, (X i ω).1 j = u j) ∧
            (∀ j : Fin N, (X i ω).2 j = v j)}) l
          (𝓝 (μ'.real {ω | (∀ j : Fin N, (Z ω).1 j = u j) ∧
            (∀ j : Fin N, (Z ω).2 j = v j)})) := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_prod_pi_nat_iff_forall_prefix_singleton]
  refine forall₃_congr fun N u v ↦ tendsto_map_cyl_congr hX hZ ?_
  rw [← preimage_prodPrefixProj_singleton]
  exact ((TauCeti.Probability.measurable_prefixProj N).prodMap
    (TauCeti.Probability.measurable_prefixProj N)) (measurableSet_singleton (u, v))

/-- Convergence in distribution on `(ℕ → α) × (ℕ+ → β)` along any filter `l` via mixed prefixes. -/
theorem tendstoInDistribution_prod_pi_nat_pnat_iff_prefix
    {X : (i : ι) → Ω i → (ℕ → α) × (ℕ+ → β)} {Z : Ω' → (ℕ → α) × (ℕ+ → β)}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ N : ℕ, TendstoInDistribution
        (fun i ↦ Prod.map (TauCeti.Probability.prefixProj α N)
          (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩) ∘ X i) l
        (Prod.map (TauCeti.Probability.prefixProj α N)
          (fun (y : ℕ+ → β) (j : Fin N) ↦ y ⟨j.val + 1, Nat.succ_pos _⟩) ∘ Z) μ μ' := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_prod_pi_nat_pnat_iff_prefix]
  exact forall_congr' fun N ↦ tendstoInDistribution_map_prefix hX hZ _
    ((TauCeti.Probability.measurable_prefixProj N).prodMap (measurable_pnatPrefixProj N))

/-- Convergence in distribution on `(ℕ → α) × (ℕ+ → β)` along any filter `l` via mixed cylinder
probabilities. -/
theorem tendstoInDistribution_prod_pi_nat_pnat_iff_forall_prefix_singleton
    {X : (i : ι) → Ω i → (ℕ → α) × (ℕ+ → β)} {Z : Ω' → (ℕ → α) × (ℕ+ → β)}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ (N : ℕ) (u : Fin N → α) (v : Fin N → β),
        Tendsto (fun i ↦ (μ i).real {ω | (∀ j : Fin N, (X i ω).1 j = u j) ∧
            (∀ j : Fin N, (X i ω).2 ⟨j.val + 1, Nat.succ_pos _⟩ = v j)}) l
          (𝓝 (μ'.real {ω | (∀ j : Fin N, (Z ω).1 j = u j) ∧
            (∀ j : Fin N, (Z ω).2 ⟨j.val + 1, Nat.succ_pos _⟩ = v j)})) := by
  rw [tendstoInDistribution_iff_toProbabilityMeasure hX hZ,
    tendsto_probabilityMeasure_prod_pi_nat_pnat_iff_forall_prefix_singleton]
  refine forall₃_congr fun N u v ↦ tendsto_map_cyl_congr hX hZ ?_
  rw [← preimage_prodNatPNatPrefixProj_singleton]
  exact ((TauCeti.Probability.measurable_prefixProj N).prodMap (measurable_pnatPrefixProj N))
    (measurableSet_singleton (u, v))

end ProdSpaces

end PairAndPNat

/-! ### Section 4: Positive non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `ℕ → ℕ`: the deterministic truncated-zero sequences
`x n k = if k < n then 0 else 1` yield distinct Dirac laws from `Measure.dirac 0` converging
weakly in `ProbabilityMeasure (ℕ → ℕ)` to `(Measure.dirac 0).toProbabilityMeasure`. -/
theorem tendsto_probabilityMeasure_dirac_truncZero :
    (∀ n : ℕ, (Measure.dirac (fun k : ℕ ↦ if k < n then (0 : ℕ) else 1)).toProbabilityMeasure ≠
      (Measure.dirac (0 : ℕ → ℕ)).toProbabilityMeasure) ∧
      Tendsto (fun n : ℕ ↦
        (Measure.dirac (fun k : ℕ ↦ if k < n then (0 : ℕ) else 1)).toProbabilityMeasure)
        atTop (𝓝 (Measure.dirac (0 : ℕ → ℕ)).toProbabilityMeasure) := by
  constructor
  · intro n heq
    have hval := congrArg
      (fun ρ : ProbabilityMeasure (ℕ → ℕ) ↦ (ρ : Measure (ℕ → ℕ)) {y | y n = 0}) heq
    have hs : MeasurableSet {y : ℕ → ℕ | y n = 0} :=
      measurable_pi_apply n (measurableSet_singleton 0)
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem (by simp), Set.indicator_of_mem (by simp)] at hval
    exact zero_ne_one hval
  · refine tendsto_probabilityMeasure_pi_nat_iff_forall_prefix_singleton.mpr fun N w ↦ ?_
    have hcyl : MeasurableSet {y : ℕ → ℕ | ∀ j : Fin N, y j = w j} := by
      rw [← preimage_prefixProj_singleton]
      exact (TauCeti.Probability.measurable_prefixProj N) (measurableSet_singleton w)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    simp only [Measure.coe_toProbabilityMeasure, Measure.real, Measure.dirac_apply' _ hcyl]
    have hmem : (0 : ℕ → ℕ) ∈ {y : ℕ → ℕ | ∀ j : Fin N, y j = w j} ↔
        (fun k : ℕ ↦ if k < n then (0 : ℕ) else 1) ∈
          {y : ℕ → ℕ | ∀ j : Fin N, y j = w j} := by
      simp only [Set.mem_ofPred_eq, Pi.zero_apply]
      exact forall_congr' fun j ↦ by rw [ite_eq_left (lt_of_lt_of_le j.isLt hn)]
    by_cases h0 : (0 : ℕ → ℕ) ∈ {y : ℕ → ℕ | ∀ j : Fin N, y j = w j}
    · rw [Set.indicator_of_mem h0, Set.indicator_of_mem (hmem.mp h0)]; simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem (mt hmem.mpr h0)]

/-- Negative sharpness witness on `ℕ → Bool`: alternating fair-coin path laws have constant
`Ber(1/2)` one-dimensional marginals at every `t : ℕ`, yet fail to converge weakly in
`ProbabilityMeasure (ℕ → Bool)` to any probability measure `ν`. -/
theorem exists_forall_tendsto_eval_not_tendsto_probabilityMeasure_pi_nat :
    ∃ (μ : ℕ → ProbabilityMeasure (ℕ → Bool)) (ν₀ : ProbabilityMeasure Bool),
      (ν₀ : Measure Bool) {true} = (1 / 2 : ℝ≥0∞) ∧
      (ν₀ : Measure Bool) {false} = (1 / 2 : ℝ≥0∞) ∧
      (∀ t : ℕ, Tendsto (fun n ↦ (μ n).map (fun x : ℕ → Bool ↦ x t)) atTop (𝓝 ν₀)) ∧
      ∀ ν : ProbabilityMeasure (ℕ → Bool), ¬ Tendsto μ atTop (𝓝 ν) := by
  let coin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hcT : coin {true} = (1 / 2 : ℝ≥0∞) := by simp [coin]
  have hcF : coin {false} = (1 / 2 : ℝ≥0∞) := by simp [coin]
  have hcP : IsProbabilityMeasure coin := ⟨by
    rw [show (Set.univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton true), hcF, hcT]
    exact ENNReal.add_halves 1⟩
  let ν₀ : ProbabilityMeasure Bool := ⟨coin, hcP⟩
  let alt : ℕ → Bool → ℕ → Bool := fun n b k ↦ if Even n then b else if k = 0 then b else !b
  have halt (n : ℕ) : Measurable (alt n) := measurable_of_countable _
  let μ : ℕ → ProbabilityMeasure (ℕ → Bool) := fun n ↦ ν₀.map (alt n)
  refine ⟨μ, ν₀, hcT, hcF, fun t ↦ ?_, fun ν hν ↦ ?_⟩
  · have hconst (n : ℕ) : (μ n).map (fun x : ℕ → Bool ↦ x t) = ν₀ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (measurable_pi_apply t) (halt n)]
      refine Measure.ext_of_singleton fun b ↦ ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
        Set.preimage_comp]
      change (ν₀ : Measure Bool) ((fun b' ↦ alt n b' t) ⁻¹' {b}) = (ν₀ : Measure Bool) {b}
      by_cases hnt : Even n ∨ t = 0
      · rw [show (fun b' ↦ alt n b' t) ⁻¹' {b} = {b} by
          ext b'; rcases hnt with h | h <;> simp [alt, h]]
      · push Not at hnt
        rw [show (fun b' ↦ alt n b' t) ⁻¹' {b} = {!b} by
          ext b'; cases b <;> cases b' <;> simp [alt, hnt.1, hnt.2]]
        cases b <;> simp [ν₀, hcT, hcF]
    simp_rw [hconst]; exact tendsto_const_nhds
  · let w : Fin 2 → Bool := fun _ ↦ true
    have hcyl_tend :=
      (tendsto_probabilityMeasure_pi_nat_iff_forall_prefix_singleton.mp hν) 2 w
    have hcyl : MeasurableSet {x : ℕ → Bool | ∀ j : Fin 2, x j = w j} := by
      rw [← preimage_prefixProj_singleton]
      exact (TauCeti.Probability.measurable_prefixProj 2) (measurableSet_singleton w)
    have heven (m : ℕ) :
        (μ (2 * m) : Measure (ℕ → Bool)).real {x | ∀ j : Fin 2, x j = w j} = 1 / 2 := by
      have hpre : alt (2 * m) ⁻¹' {x : ℕ → Bool | ∀ j : Fin 2, x j = w j} = {true} := by
        ext b; simp [alt, w]
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (halt (2 * m)) hcyl, hpre]
      simp [ν₀, Measure.real, hcT]
    have hodd (m : ℕ) :
        (μ (2 * m + 1) : Measure (ℕ → Bool)).real {x | ∀ j : Fin 2, x j = w j} = 0 := by
      have hpre : alt (2 * m + 1) ⁻¹' {x : ℕ → Bool | ∀ j : Fin 2, x j = w j} = ∅ := by
        ext b; simp [alt, Nat.not_even_two_mul_add_one m, w]
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (halt (2 * m + 1)) hcyl, hpre,
        measureReal_empty]
    have hmono (k : ℕ) : Tendsto (fun m : ℕ ↦ 2 * m + k) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hlim_e : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop
        (𝓝 ((ν : Measure (ℕ → Bool)).real {x | ∀ j : Fin 2, x j = w j})) := by
      simpa only [Function.comp_def, add_zero, heven] using hcyl_tend.comp (hmono 0)
    have hlim_o : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 ((ν : Measure (ℕ → Bool)).real {x | ∀ j : Fin 2, x j = w j})) := by
      simpa only [Function.comp_def, hodd] using hcyl_tend.comp (hmono 1)
    linarith [tendsto_nhds_unique tendsto_const_nhds hlim_e,
      tendsto_nhds_unique tendsto_const_nhds hlim_o]

end Witnesses

end MeasureTheory
