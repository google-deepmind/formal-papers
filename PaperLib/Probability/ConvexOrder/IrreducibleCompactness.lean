module

public import PaperLib.Probability.ConvexOrder.Irreducible
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ConvexOrder.MartingaleStrassen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Irreducible Component Normalization, Local Compactness, and Witnesses on `ℝ`

Irreducibility of normalized Beiglböck–Nutz–Touzi open-interval components, local uniform
boundedness of sequences of convex functions under `ProbabilityTheory.IsIrreducibleConvexOrder`, and
explicit positive, degenerate, and reducible-but-not-irreducible witnesses on `ℝ`:

1. **Irreducibility of normalized active components**
   (`ProbabilityTheory.IsMartingaleCouplingMeasure.isIrreducibleConvexOrder_normalized_component`):
   for each active open-interval component `I_k := openIntervalComponent (potentialStrictSet μ ν) k`
   with `μ I_k ≠ 0`, normalizing `μ.restrict I_k` and `(π.restrict (I_k ×ˢ Set.univ)).snd` by
   `(μ I_k)⁻¹` yields a pair in `ProbabilityTheory.IsIrreducibleConvexOrder`.
2. **Local uniform boundedness on compact subintervals**
   (`ProbabilityTheory.exists_bound_on_compact_of_isIrreducibleConvexOrder`,
   `ProbabilityTheory.exists_bound_on_compact_of_isIrreducibleConvexOrder_univ`): if
   `IsIrreducibleConvexOrder μ ν` and `χ : ℕ → ℝ → ℝ` is a sequence of nonnegative convex functions
   with uniformly bounded `μ`-expectations and uniformly bounded integral gaps
   `∫ y, χ n y ∂ν - ∫ x, χ n x ∂μ ≤ C`, then `χ` is uniformly bounded on compact subintervals
   covering `potentialStrictSet μ ν`.
3. **Non-trivial witnesses and sharpness**:
   * `ProbabilityTheory.isIrreducibleConvexOrder_barycentricBalayage_uniformMeasure` and
     `ProbabilityTheory.exists_isIrreducibleConvexOrder`: explicit symmetric two-point balayage vs.
     uniform law witness of `ProbabilityTheory.IsIrreducibleConvexOrder`.
   * `ProbabilityTheory.not_isIrreducibleConvexOrder_self`,
     `ProbabilityTheory.not_isIrreducibleConvexOrder_dirac_zero`, and
     `ProbabilityTheory.exists_convexOrder_not_isIrreducibleConvexOrder`: failure of reflexivity
     and reducible-but-not-irreducible counterexamples.

## Main declarations

* `ProbabilityTheory.IsMartingaleCouplingMeasure.isIrreducibleConvexOrder_normalized_component`:
  irreducibility of normalized active open-interval components.
* `ProbabilityTheory.IsIrreducibleConvexOrder.measure_closure_compl_eq_zero`,
  `ProbabilityTheory.IsIrreducibleConvexOrder.measure_Iio_pos_of_mem`,
  `ProbabilityTheory.IsIrreducibleConvexOrder.measure_Ioi_pos_of_mem`,
  `ProbabilityTheory.exists_bound_on_compact_of_isIrreducibleConvexOrder`,
  `ProbabilityTheory.exists_bound_on_compact_of_isIrreducibleConvexOrder_univ`:
  boundary support and local uniform boundedness of convex sequences.
* `ProbabilityTheory.isIrreducibleConvexOrder_barycentricBalayage_uniformMeasure`,
  `ProbabilityTheory.exists_isIrreducibleConvexOrder`,
  `ProbabilityTheory.not_isIrreducibleConvexOrder_self`,
  `ProbabilityTheory.not_isIrreducibleConvexOrder_dirac_zero`,
  `ProbabilityTheory.exists_convexOrder_not_isIrreducibleConvexOrder`:
  positive and negative witnesses.

## Axioms

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* Tongseok Lim, *Optimal exercise decision of American options under model uncertainty*,
  arXiv:2310.14473 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Irreducibility of normalized active components -/

section NormalizedComponentIrreducible

private lemma IsMartingaleCouplingMeasure.measurePotential_restrict_component_eq_of_notMem
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    (k : ℕ) {x : ℝ} (hx : x ∉ openIntervalComponent (potentialStrictSet μ ν) k) :
    measurePotential (μ.restrict (openIntervalComponent (potentialStrictSet μ ν) k)) x =
      measurePotential
        (π.restrict (openIntervalComponent (potentialStrictSet μ ν) k ×ˢ Set.univ)).snd x := by
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  let U := potentialStrictSet μ ν
  let I := openIntervalComponent U k
  have hU_open : IsOpen U := isOpen_potentialStrictSet hπ.integrable_id_left hπ.integrable_id_right
  have hI_open : IsOpen I := isOpen_openIntervalComponent hU_open k
  have hI_ord : Set.OrdConnected I := ordConnected_openIntervalComponent hU_open k
  let π_I := π.restrict (I ×ˢ Set.univ)
  let μ_I := μ.restrict I
  let ν_I := π_I.snd
  have hπ_I : IsMartingaleCouplingMeasure π_I μ_I ν_I :=
    hπ.isMartingaleCouplingMeasure_restrict_component k
  have : IsFiniteMeasure μ_I := hπ_I.isFiniteMeasure_left
  have : IsFiniteMeasure ν_I := hπ_I.isFiniteMeasure_right
  have hμ_I_int : Integrable (fun y : ℝ ↦ y) μ_I := hπ_I.integrable_id_left
  have hν_I_int : Integrable (fun y : ℝ ↦ y) ν_I := hπ_I.integrable_id_right
  have hmean : ∫ y, y ∂μ_I = ∫ y, y ∂ν_I := hπ_I.integral_id_eq
  have huniv : μ_I.real Set.univ = ν_I.real Set.univ := by
    rw [Measure.real_def, Measure.real_def, hπ_I.isCoupling.measure_univ_eq]
  by_cases hne : I.Nonempty
  · have hν_clos : ∀ᵐ y ∂ν_I, y ∈ closure I :=
      ae_map_iff measurable_snd.aemeasurable isClosed_closure.measurableSet |>.mpr
        ((hπ.ae_mem_closure_of_mem_component k).mono fun _ hp ↦ hp.2)
    have hμ_clos : ∀ᵐ y ∂μ_I, y ∈ closure I := by
      rw [ae_restrict_iff' hI_open.measurableSet]
      exact ae_of_all μ fun _ hy ↦ subset_closure hy
    have hx_not := mt (mem_iff_sInf_lt_lt_sSup hI_open hI_ord x).mpr hx
    rw [not_and_or, not_lt, not_lt] at hx_not
    rcases hx_not with hle_left | hge_right
    · have h_le : ∀ y ∈ closure I, x ≤ y := fun y hy ↦
        EReal.coe_le_coe_iff.mp (hle_left.trans (sInf_le_and_le_sSup_of_mem_closure hne hy).1)
      have hpot : ∀ (η : Measure ℝ) [IsFiniteMeasure η], Integrable (fun y : ℝ ↦ y) η →
          (∀ᵐ y ∂η, y ∈ closure I) →
          measurePotential η x = (∫ y, y ∂η) - x * η.real Set.univ := by
        intro η _ hη hclos
        rw [measurePotential_apply,
          integral_congr_ae (hclos.mono fun y hy ↦ abs_of_nonneg (sub_nonneg.mpr (h_le y hy))),
          integral_sub hη (integrable_const x), integral_const, smul_eq_mul,
          mul_comm (η.real Set.univ) x]
      rw [hpot μ_I hμ_I_int hμ_clos, hpot ν_I hν_I_int hν_clos, hmean, huniv]
    · have h_ge : ∀ y ∈ closure I, y ≤ x := fun y hy ↦
        EReal.coe_le_coe_iff.mp ((sInf_le_and_le_sSup_of_mem_closure hne hy).2.trans hge_right)
      have hpot : ∀ (η : Measure ℝ) [IsFiniteMeasure η], Integrable (fun y : ℝ ↦ y) η →
          (∀ᵐ y ∂η, y ∈ closure I) →
          measurePotential η x = x * η.real Set.univ - (∫ y, y ∂η) := by
        intro η _ hη hclos
        rw [measurePotential_apply,
          integral_congr_ae (hclos.mono fun y hy ↦
            (abs_of_nonpos (sub_nonpos.mpr (h_ge y hy))).trans (neg_sub y x)),
          integral_sub (integrable_const x) hη, integral_const, smul_eq_mul,
          mul_comm (η.real Set.univ) x]
      rw [hpot μ_I hμ_I_int hμ_clos, hpot ν_I hν_I_int hν_clos, hmean, huniv]
  · have hempty : openIntervalComponent (potentialStrictSet μ ν) k = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Measure.restrict_empty, Set.empty_prod, Measure.restrict_empty,
      Measure.snd, Measure.map_zero]

/-- **Irreducibility of normalized active components** (Beiglböck–Nutz–Touzi 2017, Prop. 2.3):
for every active open-interval component `I_k := openIntervalComponent (potentialStrictSet μ ν) k`
with `μ I_k ≠ 0`, normalizing `μ.restrict I_k` and `(π.restrict (I_k ×ˢ Set.univ)).snd` by
`(μ I_k)⁻¹` yields a pair in `ProbabilityTheory.IsIrreducibleConvexOrder`. -/
theorem IsMartingaleCouplingMeasure.isIrreducibleConvexOrder_normalized_component
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {k : ℕ} (hμk : μ (openIntervalComponent (potentialStrictSet μ ν) k) ≠ 0) :
    IsIrreducibleConvexOrder
      ((μ (openIntervalComponent (potentialStrictSet μ ν) k))⁻¹ •
        μ.restrict (openIntervalComponent (potentialStrictSet μ ν) k))
      ((μ (openIntervalComponent (potentialStrictSet μ ν) k))⁻¹ •
        (π.restrict (openIntervalComponent (potentialStrictSet μ ν) k ×ˢ Set.univ)).snd) := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  let U := potentialStrictSet μ ν
  let I := openIntervalComponent U k
  have hU_open : IsOpen U := isOpen_potentialStrictSet hπ.integrable_id_left hπ.integrable_id_right
  have hI_open : IsOpen I := isOpen_openIntervalComponent hU_open k
  let π_I := π.restrict (I ×ˢ Set.univ)
  let μ_I := μ.restrict I
  let ν_I := π_I.snd
  have hπ_I : IsMartingaleCouplingMeasure π_I μ_I ν_I :=
    hπ.isMartingaleCouplingMeasure_restrict_component k
  let c : ℝ≥0∞ := (μ I)⁻¹
  have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμk
  have hc_pos : 0 < c := ENNReal.inv_pos.mpr (measure_ne_top μ I)
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  let μ' := c • μ_I
  let ν' := c • ν_I
  let π' := c • π_I
  have hμ'_prob : IsProbabilityMeasure μ' := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμk (measure_ne_top μ I)
  have hν'_prob : IsProbabilityMeasure ν' := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, ← hπ_I.isCoupling.measure_univ_eq,
      Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hμk (measure_ne_top μ I)
  have hcoupl' : TauCeti.IsCoupling π' μ' ν' := hπ_I.isCoupling.smul c
  have hμ'_int : Integrable (id : ℝ → ℝ) μ' := hπ_I.integrable_id_left.smul_measure hc_ne_top
  have hν'_int : Integrable (id : ℝ → ℝ) ν' := hπ_I.integrable_id_right.smul_measure hc_ne_top
  have hπ'_mart : IsMartingaleCouplingMeasure π' μ' ν' := by
    refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
      ⟨hcoupl', inferInstance, hμ'_int, hν'_int, fun s hs ↦ ?_⟩
    dsimp only [π', μ']
    rw [Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure,
      integral_smul_measure,
      (isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp hπ_I).2.2.2.2 s hs]
  have hcx' : ConvexOrder μ' ν' := hπ'_mart.convexOrder
  have hpot_smul : ∀ (η : Measure ℝ) (x : ℝ),
      measurePotential (c • η) x = c.toReal * measurePotential η x := fun η x ↦ by
    rw [measurePotential_apply, measurePotential_apply, integral_smul_measure, smul_eq_mul]
  have hstrict_eq : potentialStrictSet μ' ν' = I := by
    ext x
    rw [mem_potentialStrictSet_iff, hpot_smul μ_I x, hpot_smul ν_I x]
    constructor
    · intro hlt
      by_contra hxI
      exact absurd (congrArg (c.toReal * ·)
        (hπ.measurePotential_restrict_component_eq_of_notMem k hxI)) hlt.ne
    · intro hxI
      have hxU : x ∈ U := by
        rw [← iUnion_openIntervalComponent_eq hU_open]
        exact Set.mem_iUnion.mpr ⟨k, hxI⟩
      have hx_strict : measurePotential μ x < measurePotential ν x := by
        rwa [← mem_potentialStrictSet_iff]
      let μ_comp : ℕ → Measure ℝ := fun n ↦
        (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).fst
      let ν_comp : ℕ → Measure ℝ := fun n ↦
        (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).snd
      have hμ_sum : Measure.sum μ_comp = μ := by
        rw [show μ_comp = fun n ↦
            (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).map Prod.fst from rfl,
          ← Measure.map_sum measurable_fst.aemeasurable, hπ.sum_restrict_potentialComponent_eq]
        exact hπ.fst_eq
      have hν_sum : Measure.sum ν_comp = ν := hπ.sum_snd_restrict_potentialComponent_eq
      have hpot_sum : ∀ (ξ : ℕ → Measure ℝ) (M : Measure ℝ) [IsFiniteMeasure M],
          Measure.sum ξ = M → Integrable (fun y : ℝ ↦ |y - x|) M →
          measurePotential M x = ∑' n : ℕ, measurePotential (ξ n) x := by
        intro ξ M _ hsum hint
        simp_rw [measurePotential_apply]
        rw [← hsum, integral_sum_measure (by rwa [hsum])]
      have hμ_pot_sum := hpot_sum μ_comp μ hμ_sum
        (integrable_abs_sub_of_integrable_id hπ.integrable_id_left x)
      have hν_pot_sum := hpot_sum ν_comp ν hν_sum
        (integrable_abs_sub_of_integrable_id hπ.integrable_id_right x)
      have hsumm_μ : Summable (fun n : ℕ ↦ measurePotential (μ_comp n) x) := by
        have hint := integrable_abs_sub_of_integrable_id hπ.integrable_id_left x
        simp_rw [measurePotential_apply]
        exact (hasSum_integral_measure (by rwa [hμ_sum])).summable
      have hsumm_ν : Summable (fun n : ℕ ↦ measurePotential (ν_comp n) x) := by
        have hint := integrable_abs_sub_of_integrable_id hπ.integrable_id_right x
        simp_rw [measurePotential_apply]
        exact (hasSum_integral_measure (by rwa [hν_sum])).summable
      have hother_eq : ∀ n : ℕ, n ≠ k + 1 →
          measurePotential (μ_comp n) x = measurePotential (ν_comp n) x := by
        intro n hn
        cases n with
        | zero =>
          have h0_eq : μ_comp 0 = ν_comp 0 := by
            simp only [μ_comp, ν_comp, potentialComponent_zero]
            rw [hπ.snd_restrict_potentialZeroSet,
              hπ.restrict_potentialZeroSet_eq_diagonalCoupling]
            exact (μ.restrict (potentialZeroSet μ ν)).isCoupling_diagonalCoupling.fst_eq
          rw [h0_eq]
        | succ m =>
          have hmk : m ≠ k := fun h ↦ hn (congrArg Nat.succ h)
          have hdisj := pairwise_disjoint_openIntervalComponent U hmk
          have hx_not_m : x ∉ openIntervalComponent U m := Set.disjoint_right.mp hdisj hxI
          have hfst_m : μ_comp (m + 1) = μ.restrict (openIntervalComponent U m) := by
            simp only [μ_comp, potentialComponent_succ]
            exact (hπ.isMartingaleCouplingMeasure_restrict_component m).fst_eq
          have hsnd_m : ν_comp (m + 1) =
              (π.restrict (openIntervalComponent (potentialStrictSet μ ν) m ×ˢ Set.univ)).snd := by
            simp only [ν_comp, potentialComponent_succ]
          rw [hfst_m, hsnd_m]
          exact hπ.measurePotential_restrict_component_eq_of_notMem m hx_not_m
      have hμ_split : measurePotential μ x =
          measurePotential (μ_comp (k + 1)) x +
            ∑' n : ℕ, if n = k + 1 then 0 else measurePotential (μ_comp n) x := by
        rw [hμ_pot_sum]
        exact hsumm_μ.tsum_eq_add_tsum_ite (k + 1)
      have hν_split : measurePotential ν x =
          measurePotential (ν_comp (k + 1)) x +
            ∑' n : ℕ, if n = k + 1 then 0 else measurePotential (ν_comp n) x := by
        rw [hν_pot_sum]
        exact hsumm_ν.tsum_eq_add_tsum_ite (k + 1)
      have htail_eq :
          (∑' n : ℕ, if n = k + 1 then 0 else measurePotential (μ_comp n) x) =
            ∑' n : ℕ, if n = k + 1 then 0 else measurePotential (ν_comp n) x :=
        tsum_congr fun n ↦ by
          split_ifs with hnk
          · rfl
          · exact hother_eq n hnk
      have hk_lt : measurePotential (μ_comp (k + 1)) x < measurePotential (ν_comp (k + 1)) x := by
        linarith
      have hfst_k : μ_comp (k + 1) = μ_I := by
        simp only [μ_comp, potentialComponent_succ]
        exact (hπ.isMartingaleCouplingMeasure_restrict_component k).fst_eq
      have hsnd_k : ν_comp (k + 1) = ν_I := by
        simp only [ν_comp, potentialComponent_succ]
        rfl
      rw [hfst_k, hsnd_k] at hk_lt
      exact mul_lt_mul_of_pos_left hk_lt hc_real_pos
  refine IsIrreducibleConvexOrder.of_convexOrder hcx' ?_ ?_
  · rw [hstrict_eq]
    exact ordConnected_openIntervalComponent hU_open k
  · rw [hstrict_eq]
    rw [smul_apply, Measure.restrict_apply hI_open.measurableSet.compl, Set.compl_inter_self,
      measure_empty, smul_zero]

end NormalizedComponentIrreducible

/-! ### 2. Local uniform boundedness of convex sequences under irreducible convex order -/

section LocalUniformBoundIrreducible

private noncomputable def ratEnumCompact : ℕ → ℚ :=
  fun n ↦ ((Encodable.ofCountable ℚ).decode n).getD 0

private lemma exists_ratEnumCompact_eq (q : ℚ) : ∃ n : ℕ, ratEnumCompact n = q :=
  ⟨(Encodable.ofCountable ℚ).encode q, by simp [ratEnumCompact, Encodable.encodek]⟩

/-- Under `ProbabilityTheory.IsIrreducibleConvexOrder μ ν`, the right measure `ν` assigns
measure zero to `(closure (potentialStrictSet μ ν))ᶜ`. -/
theorem IsIrreducibleConvexOrder.measure_closure_compl_eq_zero {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) :
    ν (closure (potentialStrictSet μ ν))ᶜ = 0 := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  classical
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  let I := potentialStrictSet μ ν
  have hI_open : IsOpen I := h.isOpen
  have hI_ord : Set.OrdConnected I := h.ordConnected
  obtain ⟨x₀, hx₀⟩ := h.nonempty_potentialStrictSet
  have hne : I.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real h.convexOrder
  have hae_x : ∀ᵐ p ∂π, p.1 ∈ I := by
    rw [ae_iff, show {p : ℝ × ℝ | p.1 ∉ I} = Prod.fst ⁻¹' Iᶜ by rfl,
      ← Measure.fst_apply hI_open.measurableSet.compl, hπ.fst_eq, h.measure_compl_eq_zero]
  have hae_left : ∀ᵐ p ∂π, sInf ((fun z : ℝ ↦ (z : EReal)) '' I) ≤ (p.2 : EReal) := by
    cases ha : sInf ((fun z : ℝ ↦ (z : EReal)) '' I) using EReal.rec with
    | bot => exact ae_of_all π fun _ ↦ bot_le
    | top =>
      have hle := sInf_le (s := (fun z : ℝ ↦ (z : EReal)) '' I) ⟨x₀, hx₀, rfl⟩
      rw [ha] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top x₀))
    | coe a =>
      have ha_zero : a ∈ potentialZeroSet μ ν := by
        rw [← h.convexOrder.compl_potentialStrictSet_eq, Set.mem_compl_iff]
        intro haI
        have hlt := ((mem_iff_sInf_lt_lt_sSup hI_open hI_ord a).mp haI).1
        rw [ha] at hlt
        exact lt_irrefl _ hlt
      rw [mem_potentialZeroSet_iff] at ha_zero
      refine (hae_x.and (hπ.ae_mul_sub_nonneg_of_measurePotential_eq ha_zero)).mono
        fun p ⟨hp1, hmul⟩ ↦ ?_
      have ha1 : a < p.1 := by
        have hlt := ((mem_iff_sInf_lt_lt_sSup hI_open hI_ord p.1).mp hp1).1
        rw [ha] at hlt
        exact EReal.coe_lt_coe_iff.mp hlt
      have ha2 : a ≤ p.2 := by
        by_contra hlt2
        push Not at hlt2
        have hneg : (p.1 - a) * (p.2 - a) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr ha1) (sub_neg.mpr hlt2)
        linarith
      exact EReal.coe_le_coe_iff.mpr ha2
  have hae_right : ∀ᵐ p ∂π, (p.2 : EReal) ≤ sSup ((fun z : ℝ ↦ (z : EReal)) '' I) := by
    cases hb : sSup ((fun z : ℝ ↦ (z : EReal)) '' I) using EReal.rec with
    | top => exact ae_of_all π fun _ ↦ le_top
    | bot =>
      have hge := le_sSup (s := (fun z : ℝ ↦ (z : EReal)) '' I) ⟨x₀, hx₀, rfl⟩
      rw [hb] at hge
      exact absurd hge (not_le_of_gt (EReal.bot_lt_coe x₀))
    | coe b =>
      have hb_zero : b ∈ potentialZeroSet μ ν := by
        rw [← h.convexOrder.compl_potentialStrictSet_eq, Set.mem_compl_iff]
        intro hbI
        have hlt := ((mem_iff_sInf_lt_lt_sSup hI_open hI_ord b).mp hbI).2
        rw [hb] at hlt
        exact lt_irrefl _ hlt
      rw [mem_potentialZeroSet_iff] at hb_zero
      refine (hae_x.and (hπ.ae_mul_sub_nonneg_of_measurePotential_eq hb_zero)).mono
        fun p ⟨hp1, hmul⟩ ↦ ?_
      have h1b : p.1 < b := by
        have hlt := ((mem_iff_sInf_lt_lt_sSup hI_open hI_ord p.1).mp hp1).2
        rw [hb] at hlt
        exact EReal.coe_lt_coe_iff.mp hlt
      have h2b : p.2 ≤ b := by
        by_contra hgt2
        push Not at hgt2
        have hneg : (p.1 - b) * (p.2 - b) < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr h1b) (sub_pos.mpr hgt2)
        linarith
      exact EReal.coe_le_coe_iff.mpr h2b
  have hae_snd : ∀ᵐ p ∂π, p.2 ∈ closure I :=
    (hae_left.and hae_right).mono fun _ ⟨hleft, hright⟩ ↦
      mem_closure_of_sInf_le_and_le_sSup hI_open hI_ord hne hleft hright
  have hν_eq : ν (closure I)ᶜ = π (Prod.snd ⁻¹' (closure I)ᶜ) := by
    rw [← hπ.snd_eq, Measure.snd_apply isClosed_closure.measurableSet.compl]
  rw [hν_eq]
  exact ae_iff.mp hae_snd

/-- Under `ProbabilityTheory.IsIrreducibleConvexOrder μ ν`, for every `x ∈ potentialStrictSet μ ν`,
the right measure `ν` assigns strictly positive measure to `Set.Iio x`. -/
theorem IsIrreducibleConvexOrder.measure_Iio_pos_of_mem {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) {x : ℝ} (hx : x ∈ potentialStrictSet μ ν) :
    0 < ν (Set.Iio x) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have hμ := h.convexOrder.hasFiniteFirstMoment_left.integrable_id
  have hν := h.convexOrder.hasFiniteFirstMoment_right.integrable_id
  rw [pos_iff_ne_zero]
  intro hν0
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real h.convexOrder
  have hae_y : ∀ᵐ y ∂ν, x ≤ y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ x ≤ y} = Set.Iio x := by ext y; simp
    rw [hset, hν0]
  have hae_p2 : ∀ᵐ p ∂π, x ≤ p.2 := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬ x ≤ p.2} = Prod.snd ⁻¹' Set.Iio x by ext p; simp,
      ← Measure.snd_apply measurableSet_Iio, hπ.snd_eq, hν0]
  have hset_zero : ∫ p in Set.Iio x ×ˢ Set.univ, (p.2 - p.1) ∂π = 0 := by
    have hset := hπ.isMartingaleCoupling.setIntegral_eq (s := Set.Iio x) measurableSet_Iio
    rw [Set.prod_univ,
      integral_sub hπ.integrable_snd.integrableOn hπ.integrable_fst.integrableOn, ← hset, sub_self]
  have hnonneg_on : ∀ᵐ p ∂(π.restrict (Set.Iio x ×ˢ Set.univ)), 0 ≤ p.2 - p.1 := by
    rw [ae_restrict_iff' (measurableSet_Iio.prod MeasurableSet.univ)]
    exact hae_p2.mono fun p hp2 hp1 ↦ sub_nonneg.mpr (hp1.1.le.trans hp2)
  have hae_eq : (fun p : ℝ × ℝ ↦ p.2 - p.1) =ᵐ[π.restrict (Set.Iio x ×ˢ Set.univ)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg_on
      (hπ.integrable_snd.sub hπ.integrable_fst).integrableOn).mp hset_zero
  have hμ0 : μ (Set.Iio x) = 0 := by
    rw [← hπ.fst_eq, Measure.fst_apply measurableSet_Iio, ← Set.prod_univ]
    have hnull_eq : π ((Set.Iio x ×ˢ Set.univ) ∩ {p : ℝ × ℝ | p.2 - p.1 ≠ 0}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply' (measurableSet_Iio.prod MeasurableSet.univ)]
      exact ae_iff.mp hae_eq
    have hsub : Set.Iio x ×ˢ (Set.univ : Set ℝ) ⊆
        {p : ℝ × ℝ | ¬ x ≤ p.2} ∪ ((Set.Iio x ×ˢ Set.univ) ∩ {p : ℝ × ℝ | p.2 - p.1 ≠ 0}) := by
      intro p hp
      by_cases hp2 : x ≤ p.2
      · right
        refine ⟨hp, fun heq ↦ ?_⟩
        have hp1 : p.1 < x := hp.1
        linarith
      · exact Or.inl hp2
    exact measure_mono_null hsub (measure_union_null (ae_iff.mp hae_p2) hnull_eq)
  have hae_x : ∀ᵐ y ∂μ, x ≤ y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ x ≤ y} = Set.Iio x := by ext y; simp
    rw [hset, hμ0]
  have hpot : ∀ (η : Measure ℝ) [IsProbabilityMeasure η], Integrable id η →
      (∀ᵐ y ∂η, x ≤ y) → measurePotential η x = (∫ y, y ∂η) - x := by
    intro η _ hη hae
    have hη' : Integrable (fun y : ℝ ↦ y) η := hη
    rw [measurePotential_apply,
      integral_congr_ae (hae.mono fun y hy ↦ abs_of_nonneg (sub_nonneg.mpr hy)),
      integral_sub hη' (integrable_const x), integral_const, probReal_univ, one_smul]
  rw [mem_potentialStrictSet_iff, hpot μ hμ hae_x, hpot ν hν hae_y,
    h.convexOrder.integral_id_eq] at hx
  exact lt_irrefl _ hx

/-- Under `ProbabilityTheory.IsIrreducibleConvexOrder μ ν`, for every `x ∈ potentialStrictSet μ ν`,
the right measure `ν` assigns strictly positive measure to `Set.Ioi x`. -/
theorem IsIrreducibleConvexOrder.measure_Ioi_pos_of_mem {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) {x : ℝ} (hx : x ∈ potentialStrictSet μ ν) :
    0 < ν (Set.Ioi x) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  have hμ := h.convexOrder.hasFiniteFirstMoment_left.integrable_id
  have hν := h.convexOrder.hasFiniteFirstMoment_right.integrable_id
  rw [pos_iff_ne_zero]
  intro hν0
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real h.convexOrder
  have hae_y : ∀ᵐ y ∂ν, y ≤ x := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ≤ x} = Set.Ioi x := by ext y; simp
    rw [hset, hν0]
  have hae_p2 : ∀ᵐ p ∂π, p.2 ≤ x := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬ p.2 ≤ x} = Prod.snd ⁻¹' Set.Ioi x by ext p; simp,
      ← Measure.snd_apply measurableSet_Ioi, hπ.snd_eq, hν0]
  have hset_zero : ∫ p in Set.Ioi x ×ˢ Set.univ, (p.1 - p.2) ∂π = 0 := by
    have hset := hπ.isMartingaleCoupling.setIntegral_eq (s := Set.Ioi x) measurableSet_Ioi
    rw [Set.prod_univ,
      integral_sub hπ.integrable_fst.integrableOn hπ.integrable_snd.integrableOn, hset, sub_self]
  have hnonneg_on : ∀ᵐ p ∂(π.restrict (Set.Ioi x ×ˢ Set.univ)), 0 ≤ p.1 - p.2 := by
    rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    exact hae_p2.mono fun p hp2 hp1 ↦ sub_nonneg.mpr (hp2.trans hp1.1.le)
  have hae_eq : (fun p : ℝ × ℝ ↦ p.1 - p.2) =ᵐ[π.restrict (Set.Ioi x ×ˢ Set.univ)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg_on
      (hπ.integrable_fst.sub hπ.integrable_snd).integrableOn).mp hset_zero
  have hμ0 : μ (Set.Ioi x) = 0 := by
    rw [← hπ.fst_eq, Measure.fst_apply measurableSet_Ioi, ← Set.prod_univ]
    have hnull_eq : π ((Set.Ioi x ×ˢ Set.univ) ∩ {p : ℝ × ℝ | p.1 - p.2 ≠ 0}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ)]
      exact ae_iff.mp hae_eq
    have hsub : Set.Ioi x ×ˢ (Set.univ : Set ℝ) ⊆
        {p : ℝ × ℝ | ¬ p.2 ≤ x} ∪ ((Set.Ioi x ×ˢ Set.univ) ∩ {p : ℝ × ℝ | p.1 - p.2 ≠ 0}) := by
      intro p hp
      by_cases hp2 : p.2 ≤ x
      · right
        refine ⟨hp, fun heq ↦ ?_⟩
        have hp1 : x < p.1 := hp.1
        linarith
      · exact Or.inl hp2
    exact measure_mono_null hsub (measure_union_null (ae_iff.mp hae_p2) hnull_eq)
  have hae_x : ∀ᵐ y ∂μ, y ≤ x := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ≤ x} = Set.Ioi x := by ext y; simp
    rw [hset, hμ0]
  have hpot : ∀ (η : Measure ℝ) [IsProbabilityMeasure η], Integrable id η →
      (∀ᵐ y ∂η, y ≤ x) → measurePotential η x = x - ∫ y, y ∂η := by
    intro η _ hη hae
    have hη' : Integrable (fun y : ℝ ↦ y) η := hη
    rw [measurePotential_apply,
      integral_congr_ae (hae.mono fun y hy ↦
        (abs_of_nonpos (sub_nonpos.mpr hy)).trans (neg_sub y x)),
      integral_sub (integrable_const x) hη', integral_const, probReal_univ, one_smul]
  rw [mem_potentialStrictSet_iff, hpot μ hμ hae_x, hpot ν hν hae_y,
    h.convexOrder.integral_id_eq] at hx
  exact lt_irrefl _ hx

private lemma exists_le_on_measurable_of_integral_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : Set ℝ} (hS : MeasurableSet S) (hS_pos : 0 < ν.real S) {f : ℝ → ℝ}
    (hf_int : Integrable f ν) (hf_nonneg : ∀ᵐ z ∂ν, 0 ≤ f z) {K B : ℝ}
    (hK : ∫ z, f z ∂ν ≤ K) (hKB : K < B) :
    ∃ y ∈ S, f y ≤ B / ν.real S := by
  by_contra hno
  push Not at hno
  have hge_int : (B / ν.real S) * ν.real S ≤ ∫ z in S, f z ∂ν := by
    have hconst : ∫ _ in S, (B / ν.real S) ∂ν = (B / ν.real S) * ν.real S := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν S))
      hf_int.integrableOn hS fun z hz ↦ (hno z hz).le
  have hset_le : ∫ z in S, f z ∂ν ≤ ∫ z, f z ∂ν := setIntegral_le_integral hf_int hf_nonneg
  rw [div_mul_cancel₀ B hS_pos.ne'] at hge_int
  linarith

/-- **Local uniform boundedness under irreducible convex order**: if
`IsIrreducibleConvexOrder μ ν`, `I := potentialStrictSet μ ν`, `J := closure I`, and
`χ : ℕ → ℝ → ℝ` is a sequence of nonnegative convex functions on `J` with uniformly bounded
`μ`-expectations and uniformly bounded integral gaps `∫ y, χ n y ∂ν - ∫ x, χ n x ∂μ ≤ C`, then
there exist compact subintervals `Set.Icc (c k) (d k) ⊆ I` covering `I` and constants `M k ≥ 0`
such that `|χ n y| ≤ M k` for all `k, n : ℕ` and all `y ∈ Set.Icc (c k) (d k)`. -/
theorem exists_bound_on_compact_of_isIrreducibleConvexOrder {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) {χ : ℕ → ℝ → ℝ}
    (hconv : ∀ n, ConvexOn ℝ (closure (potentialStrictSet μ ν)) (χ n))
    (hnonneg : ∀ n, ∀ y ∈ closure (potentialStrictSet μ ν), 0 ≤ χ n y)
    (_hintμ : ∀ n, Integrable (χ n) μ) (hintν : ∀ n, Integrable (χ n) ν)
    (hboundμ : ∃ C₀ : ℝ, ∀ n, ∫ x, χ n x ∂μ ≤ C₀)
    (hbound : ∃ C : ℝ, ∀ n, ∫ y, χ n y ∂ν - ∫ x, χ n x ∂μ ≤ C) :
    ∃ (c d : ℕ → ℝ) (M : ℕ → ℝ),
      (∀ k, c k ≤ d k) ∧
      (∀ k, Set.Icc (c k) (d k) ⊆ potentialStrictSet μ ν) ∧
      (⋃ k, Set.Icc (c k) (d k)) = potentialStrictSet μ ν ∧
      (∀ k, 0 ≤ M k) ∧
      ∀ k n, ∀ y ∈ Set.Icc (c k) (d k), |χ n y| ≤ M k := by
  classical
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  let I := potentialStrictSet μ ν
  let J := closure I
  obtain ⟨x₀, hx₀⟩ := h.nonempty_potentialStrictSet
  obtain ⟨C₀, hC₀⟩ := hboundμ
  obtain ⟨C, hC⟩ := hbound
  let c : ℕ → ℝ := fun k ↦ if (ratEnumCompact k : ℝ) ∈ I then min x₀ (ratEnumCompact k : ℝ) else x₀
  let d : ℕ → ℝ := fun k ↦ if (ratEnumCompact k : ℝ) ∈ I then max x₀ (ratEnumCompact k : ℝ) else x₀
  have hcd : ∀ k, c k ≤ d k := fun k ↦ by
    dsimp only [c, d]; split_ifs
    · exact min_le_max
    · exact le_rfl
  have hsub : ∀ k, Set.Icc (c k) (d k) ⊆ I := fun k ↦ by
    dsimp only [c, d]
    split_ifs with hqk
    · by_cases hle : x₀ ≤ (ratEnumCompact k : ℝ)
      · rw [min_eq_left hle, max_eq_right hle]; exact h.ordConnected.out hx₀ hqk
      · push Not at hle
        rw [min_eq_right hle.le, max_eq_left hle.le]; exact h.ordConnected.out hqk hx₀
    · rw [Set.Icc_self]; exact Set.singleton_subset_iff.mpr hx₀
  have hunion : (⋃ k, Set.Icc (c k) (d k)) = I := by
    refine Set.Subset.antisymm (Set.iUnion_subset hsub) fun y hy ↦ ?_
    rcases lt_trichotomy y x₀ with hyx | rfl | hxy
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h.isOpen y hy
      obtain ⟨r, _, hr_hi⟩ := exists_rat_btwn (show y - ε / 2 < y by linarith)
      have hrI : (r : ℝ) ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      obtain ⟨k, hqk⟩ := exists_ratEnumCompact_eq r
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [c, d]
      rw [hqk]
      simp only [hrI, ↓reduceIte, min_eq_right (hr_hi.trans hyx).le,
        max_eq_left (hr_hi.trans hyx).le]
      exact ⟨hr_hi.le, hyx.le⟩
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      dsimp only [c, d]
      split_ifs
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h.isOpen y hy
      obtain ⟨r, hr_lo, _⟩ := exists_rat_btwn (show y < y + ε / 2 by linarith)
      have hrI : (r : ℝ) ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      obtain ⟨k, hqk⟩ := exists_ratEnumCompact_eq r
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [c, d]
      rw [hqk]
      simp only [hrI, ↓reduceIte, min_eq_left (hxy.trans hr_lo).le,
        max_eq_right (hxy.trans hr_lo).le]
      exact ⟨hxy.le, hr_lo.le⟩
  have hex_M : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ n, ∀ y ∈ Set.Icc (c k) (d k), |χ n y| ≤ M_k := by
    intro k
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp h.isOpen (c k) (hsub k ⟨le_rfl, hcd k⟩)
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp h.isOpen (d k) (hsub k ⟨hcd k, le_rfl⟩)
    let c' := c k - ε₁ / 2
    let d' := d k + ε₂ / 2
    have hc'I : c' ∈ I := hball₁ (by
      rw [Metric.mem_ball, Real.dist_eq, show c' - c k = -(ε₁ / 2) by dsimp [c']; ring, abs_neg,
        abs_of_pos (half_pos hε₁)]; linarith)
    have hd'I : d' ∈ I := hball₂ (by
      rw [Metric.mem_ball, Real.dist_eq, show d' - d k = ε₂ / 2 by dsimp [d']; ring,
        abs_of_pos (half_pos hε₂)]; linarith)
    let S_L := J ∩ Set.Iio c'
    let S_R := J ∩ Set.Ioi d'
    have hSL_meas : MeasurableSet S_L := isClosed_closure.measurableSet.inter measurableSet_Iio
    have hSR_meas : MeasurableSet S_R := isClosed_closure.measurableSet.inter measurableSet_Ioi
    have hSL_eq : ν S_L = ν (Set.Iio c') := by
      have hdiff0 : ν (Set.Iio c' \ S_L) = 0 := by
        rw [show Set.Iio c' \ S_L = Set.Iio c' \ J by ext y; simp [S_L]]
        exact measure_mono_null (fun _ hy ↦ hy.2) h.measure_closure_compl_eq_zero
      rw [← measure_sdiff_add_inter (Set.Iio c') hSL_meas,
        Set.inter_eq_right.mpr Set.inter_subset_right, hdiff0, zero_add]
    have hSR_eq : ν S_R = ν (Set.Ioi d') := by
      have hdiff0 : ν (Set.Ioi d' \ S_R) = 0 := by
        rw [show Set.Ioi d' \ S_R = Set.Ioi d' \ J by ext y; simp [S_R]]
        exact measure_mono_null (fun _ hy ↦ hy.2) h.measure_closure_compl_eq_zero
      rw [← measure_sdiff_add_inter (Set.Ioi d') hSR_meas,
        Set.inter_eq_right.mpr Set.inter_subset_right, hdiff0, zero_add]
    have hSL_pos : 0 < ν.real S_L := by
      rw [Measure.real_def, hSL_eq]
      exact ENNReal.toReal_pos (h.measure_Iio_pos_of_mem hc'I).ne' (measure_ne_top ν _)
    have hSR_pos : 0 < ν.real S_R := by
      rw [Measure.real_def, hSR_eq]
      exact ENNReal.toReal_pos (h.measure_Ioi_pos_of_mem hd'I).ne' (measure_ne_top ν _)
    let B : ℝ := max (C₀ + C) 0 + 1
    have hB_pos : 0 < B := by positivity
    let M_k : ℝ := max (B / ν.real S_L) (B / ν.real S_R)
    refine ⟨M_k, le_trans (div_nonneg hB_pos.le hSL_pos.le) (le_max_left _ _), fun n y hy ↦ ?_⟩
    have hν_le : ∫ z, χ n z ∂ν ≤ C₀ + C := by linarith [hC₀ n, hC n]
    have hB_gt : C₀ + C < B := by dsimp [B]; linarith [le_max_left (C₀ + C) 0]
    have hχ_nonneg : ∀ᵐ z ∂ν, 0 ≤ χ n z := by
      rw [ae_iff]
      have hsub_compl : {z : ℝ | ¬ 0 ≤ χ n z} ⊆ Jᶜ :=
        fun z hz hzJ ↦ hz (hnonneg n z hzJ)
      exact measure_mono_null hsub_compl h.measure_closure_compl_eq_zero
    obtain ⟨x_n, ⟨hxJ, hxc'⟩, hx_le⟩ := exists_le_on_measurable_of_integral_le hSL_meas hSL_pos
      (hintν n) hχ_nonneg hν_le hB_gt
    obtain ⟨y_n, ⟨hy_nJ, hyd'⟩, hy_le⟩ := exists_le_on_measurable_of_integral_le hSR_meas hSR_pos
      (hintν n) hχ_nonneg hν_le hB_gt
    have hx_lt_y : x_n < y_n :=
      hxc'.trans ((show c' < d' by dsimp [c', d']; linarith [hcd k]).trans hyd')
    have hx_le_y : x_n ≤ y := (hxc'.trans (by dsimp [c']; linarith [hy.1])).le
    have hy_le_yn : y ≤ y_n := (hy.2.trans (by dsimp [d']; linarith)).trans hyd'.le
    have hyJ : y ∈ J := subset_closure (hsub k hy)
    have hconv_bound : χ n y ≤ max (χ n x_n) (χ n y_n) := by
      let t : ℝ := (y_n - y) / (y_n - x_n)
      have hden : 0 < y_n - x_n := sub_pos.mpr hx_lt_y
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy_le_yn) hden.le
      have h1t0 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left hx_le_y y_n); linarith
      have hy_comb : t * x_n + (1 - t) * y_n = y := by
        dsimp only [t]; field_simp [hden.ne']; ring
      have hcv := (hconv n).2 hxJ hy_nJ ht0 h1t0 (by ring)
      simp only [smul_eq_mul] at hcv
      rw [hy_comb] at hcv
      calc χ n y ≤ t * χ n x_n + (1 - t) * χ n y_n := hcv
        _ ≤ t * max (χ n x_n) (χ n y_n) + (1 - t) * max (χ n x_n) (χ n y_n) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) h1t0)
        _ = max (χ n x_n) (χ n y_n) := by ring
    rw [abs_of_nonneg (hnonneg n y hyJ)]
    exact hconv_bound.trans (max_le (hx_le.trans (le_max_left _ _))
      (hy_le.trans (le_max_right _ _)))
  choose M hM0 hM using hex_M
  exact ⟨c, d, M, hcd, hsub, hunion, hM0, hM⟩

/-- Specialization of `ProbabilityTheory.exists_bound_on_compact_of_isIrreducibleConvexOrder` to
sequences of globally nonnegative convex functions `χ : ℕ → ℝ → ℝ` on `Set.univ`. -/
theorem exists_bound_on_compact_of_isIrreducibleConvexOrder_univ {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) {χ : ℕ → ℝ → ℝ}
    (hconv : ∀ n, ConvexOn ℝ Set.univ (χ n))
    (hnonneg : ∀ n y, 0 ≤ χ n y)
    (hintμ : ∀ n, Integrable (χ n) μ) (hintν : ∀ n, Integrable (χ n) ν)
    (hboundμ : ∃ C₀ : ℝ, ∀ n, ∫ x, χ n x ∂μ ≤ C₀)
    (hbound : ∃ C : ℝ, ∀ n, ∫ y, χ n y ∂ν - ∫ x, χ n x ∂μ ≤ C) :
    ∃ (c d : ℕ → ℝ) (M : ℕ → ℝ),
      (∀ k, c k ≤ d k) ∧
      (∀ k, Set.Icc (c k) (d k) ⊆ potentialStrictSet μ ν) ∧
      (⋃ k, Set.Icc (c k) (d k)) = potentialStrictSet μ ν ∧
      (∀ k, 0 ≤ M k) ∧
      ∀ k n, ∀ y ∈ Set.Icc (c k) (d k), |χ n y| ≤ M k := by
  have hJ_conv : Convex ℝ (closure (potentialStrictSet μ ν)) := by
    refine convex_iff_ordConnected.mpr ⟨fun a ha b hb z hz ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := h.nonempty_potentialStrictSet
    have hne : (potentialStrictSet μ ν).Nonempty := ⟨x₀, hx₀⟩
    have ha_b := sInf_le_and_le_sSup_of_mem_closure hne ha
    have hb_b := sInf_le_and_le_sSup_of_mem_closure hne hb
    exact mem_closure_of_sInf_le_and_le_sSup h.isOpen h.ordConnected hne
      (ha_b.1.trans (EReal.coe_le_coe_iff.mpr hz.1))
      ((EReal.coe_le_coe_iff.mpr hz.2).trans hb_b.2)
  exact exists_bound_on_compact_of_isIrreducibleConvexOrder h
    (fun n ↦ (hconv n).subset (Set.subset_univ _) hJ_conv)
    (fun n y _ ↦ hnonneg n y) hintμ hintν hboundμ hbound

end LocalUniformBoundIrreducible

/-! ### 3. Non-trivial witnesses and sharpness -/

section IrreducibleConvexOrderWitnesses

private lemma measurePotential_barycentricBalayage_unit (x : ℝ) :
    measurePotential (barycentricBalayageMeasure (-1) 0 1) x =
      (|(-1 : ℝ) - x| + |(1 : ℝ) - x|) / 2 := by
  have hw1 := baryWeightLeft_add_baryWeightRight (by norm_num : (-1 : ℝ) < 1) (x := 0)
  have hw2 := baryWeightLeft_mul_add_baryWeightRight_mul (by norm_num : (-1 : ℝ) < 1) (x := 0)
  have hwl : baryWeightLeft (-1) 0 1 = 1 / 2 := by linarith
  have hwr : baryWeightRight (-1) 0 1 = 1 / 2 := by linarith
  rw [measurePotential_apply,
    integral_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num), hwl, hwr]
  ring

private lemma measurePotential_uniformMeasure_symm {R : ℝ} (hR : 0 < R) (x : ℝ) :
    measurePotential (TauCeti.Probability.uniformMeasure (-R) R) x =
      if x ≤ -R then -x else if R ≤ x then x else (x ^ 2 + R ^ 2) / (2 * R) := by
  have hlt : -R < R := by linarith
  rw [measurePotential_apply, TauCeti.Probability.integral_uniformMeasure hlt.le]
  have hden : R - -R = 2 * R := by ring
  rw [hden, smul_eq_mul]
  split_ifs with hx_lo hx_hi
  · have hcongr : Set.EqOn (fun y : ℝ ↦ |y - x|) (fun y : ℝ ↦ y - x) (Set.uIcc (-R) R) := by
      intro y hy; rw [Set.uIcc_of_le hlt.le] at hy; exact abs_of_nonneg (by linarith [hy.1])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hR.ne']; ring
  · have hcongr : Set.EqOn (fun y : ℝ ↦ |y - x|) (fun y : ℝ ↦ x - y) (Set.uIcc (-R) R) := by
      intro y hy; rw [Set.uIcc_of_le hlt.le] at hy
      exact (abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hx_hi))).trans (neg_sub y x)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    field_simp [hR.ne']; ring
  · push Not at hx_lo hx_hi
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ |y - x|) volume (-R) x :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ |y - x|) volume x R :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hcongr1 : Set.EqOn (fun y : ℝ ↦ |y - x|) (fun y : ℝ ↦ x - y) (Set.uIcc (-R) x) := by
      intro y hy; rw [Set.uIcc_of_le hx_lo.le] at hy
      exact (abs_of_nonpos (sub_nonpos.mpr hy.2)).trans (neg_sub y x)
    have hcongr2 : Set.EqOn (fun y : ℝ ↦ |y - x|) (fun y : ℝ ↦ y - x) (Set.uIcc x R) := by
      intro y hy; rw [Set.uIcc_of_le hx_hi.le] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.1)
    rw [intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_congr hcongr2,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const]
    simp_rw [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    field_simp [hR.ne']; ring

private lemma potential_diff_barycentricBalayage_uniformMeasure {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    measurePotential (TauCeti.Probability.uniformMeasure (-R) R) x -
        measurePotential (barycentricBalayageMeasure (-1) 0 1) x =
      if x ≤ -R then 0
      else if x ≤ -1 then (x + R) ^ 2 / (2 * R)
      else if x ≤ 1 then (x ^ 2 + R ^ 2 - 2 * R) / (2 * R)
      else if x < R then (R - x) ^ 2 / (2 * R)
      else 0 := by
  have hR0 : 0 < R := by linarith
  rw [measurePotential_barycentricBalayage_unit x, measurePotential_uniformMeasure_symm hR0 x]
  by_cases h1 : x ≤ -R
  · simp only [h1, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    field_simp [hR0.ne']; ring
  · by_cases h2 : x ≤ -1
    · have hRle : ¬ R ≤ x := by linarith
      simp only [h1, hRle, h2, ↓reduceIte]
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
      field_simp [hR0.ne']; ring
    · by_cases h3 : x ≤ 1
      · by_cases hRle : R ≤ x
        · simp only [h1, hRle, h2, h3, ↓reduceIte]
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
          field_simp [hR0.ne']; nlinarith
        · simp only [h1, hRle, h2, h3, ↓reduceIte]
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
          field_simp [hR0.ne']; ring
      · by_cases h4 : x < R
        · have hRle : ¬ R ≤ x := by linarith
          simp only [h1, hRle, h2, h3, h4, ↓reduceIte]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          field_simp [hR0.ne']; ring
        · have hRle : R ≤ x := not_lt.mp h4
          simp only [h1, hRle, h2, h3, h4, ↓reduceIte]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          field_simp [hR0.ne']; ring

private lemma convexOrder_and_ne_barycentricBalayage_uniformMeasure {R : ℝ} (hR : 2 ≤ R) :
    barycentricBalayageMeasure (-1) 0 1 ≠ TauCeti.Probability.uniformMeasure (-R) R ∧
      ConvexOrder (barycentricBalayageMeasure (-1) 0 1)
        (TauCeti.Probability.uniformMeasure (-R) R) := by
  have hR0 : 0 < R := by linarith
  have hlt : -R < R := by linarith
  have hμ_prob : IsProbabilityMeasure (barycentricBalayageMeasure (-1) 0 1) :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  have hν_prob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-R) R) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt
  have hμ_int : Integrable id (barycentricBalayageMeasure (-1) 0 1) :=
    integrable_barycentricBalayageMeasure (-1) 0 1 id
  have hν_int : Integrable id (TauCeti.Probability.uniformMeasure (-R) R) :=
    TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  have hmean : ∫ y, y ∂(barycentricBalayageMeasure (-1) 0 1) =
      ∫ y, y ∂(TauCeti.Probability.uniformMeasure (-R) R) := by
    rw [integral_id_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num),
      TauCeti.Probability.integral_id_uniformMeasure hlt]
    ring
  have hpot_le : ∀ x : ℝ,
      measurePotential (barycentricBalayageMeasure (-1) 0 1) x ≤
        measurePotential (TauCeti.Probability.uniformMeasure (-R) R) x := by
    intro x
    have hd := potential_diff_barycentricBalayage_uniformMeasure (by linarith : 1 ≤ R) x
    split_ifs at hd with h1 h2 h3 h4
    · linarith
    · have : 0 ≤ (x + R) ^ 2 / (2 * R) := by positivity
      linarith
    · have hnum : 0 ≤ x ^ 2 + R ^ 2 - 2 * R := by nlinarith
      have : 0 ≤ (x ^ 2 + R ^ 2 - 2 * R) / (2 * R) := div_nonneg hnum (by positivity)
      linarith
    · have : 0 ≤ (R - x) ^ 2 / (2 * R) := by positivity
      linarith
    · linarith
  refine ⟨fun heq ↦ ?_,
    (isCallConvexOrder_of_measurePotential_le hμ_int hν_int hmean hpot_le).convexOrder⟩
  have hval := congrArg (fun m : Measure ℝ ↦ m ({1} : Set ℝ)) heq
  rw [barycentricBalayageMeasure_apply (-1) 0 1 (measurableSet_singleton 1),
    TauCeti.Probability.uniformMeasure_apply,
    Set.singleton_inter_of_mem (show (1 : ℝ) ∈ Set.Ioc (-R) R by constructor <;> linarith),
    Real.volume_singleton] at hval
  norm_num at hval

/-- **Positive irreducible witness**: the symmetric two-point balayage
`barycentricBalayageMeasure (-1) 0 1 = 2⁻¹ • (dirac (-1) + dirac 1)` and the uniform law
`TauCeti.Probability.uniformMeasure (-3) 3` satisfy `ProbabilityTheory.IsIrreducibleConvexOrder`
with strict potential locus `Set.Ioo (-3) 3`. -/
theorem isIrreducibleConvexOrder_barycentricBalayage_uniformMeasure :
    IsIrreducibleConvexOrder (barycentricBalayageMeasure (-1) 0 1)
      (TauCeti.Probability.uniformMeasure (-3) 3) := by
  have hcx := (convexOrder_and_ne_barycentricBalayage_uniformMeasure (by norm_num : (2 : ℝ) ≤ 3)).2
  have hstrict : potentialStrictSet (barycentricBalayageMeasure (-1) 0 1)
      (TauCeti.Probability.uniformMeasure (-3) 3) = Set.Ioo (-3) 3 := by
    ext x
    rw [mem_potentialStrictSet_iff, Set.mem_Ioo]
    have hd := potential_diff_barycentricBalayage_uniformMeasure (by norm_num : (1 : ℝ) ≤ 3) x
    split_ifs at hd with h1 h2 h3 h4
    · constructor <;> intro h <;> linarith
    · push Not at h1
      refine ⟨fun _ ↦ ⟨h1, by linarith⟩, fun _ ↦ ?_⟩
      have hne0 : x + 3 ≠ 0 := by linarith
      have : 0 < (x + 3) ^ 2 / (2 * 3) := by positivity
      linarith
    · push Not at h1 h2
      refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ?_⟩
      have : 0 < (x ^ 2 + 3 ^ 2 - 2 * 3) / (2 * 3) := by nlinarith
      linarith
    · push Not at h1 h2 h3
      refine ⟨fun _ ↦ ⟨by linarith, h4⟩, fun _ ↦ ?_⟩
      have hne0 : 3 - x ≠ 0 := by linarith
      have : 0 < (3 - x) ^ 2 / (2 * 3) := by positivity
      linarith
    · push Not at h4
      constructor <;> intro h <;> linarith
  refine IsIrreducibleConvexOrder.of_convexOrder hcx ?_ ?_
  · rw [hstrict]; exact Set.ordConnected_Ioo
  · have hw1 := baryWeightLeft_add_baryWeightRight (by norm_num : (-1 : ℝ) < 1) (x := 0)
    have hw2 := baryWeightLeft_mul_add_baryWeightRight_mul (by norm_num : (-1 : ℝ) < 1) (x := 0)
    have hwl : baryWeightLeft (-1) 0 1 = 1 / 2 := by linarith
    have hwr : baryWeightRight (-1) 0 1 = 1 / 2 := by linarith
    rw [hstrict, barycentricBalayageMeasure_apply (-1) 0 1 isOpen_Ioo.measurableSet.compl]
    simp only [hwl, hwr]
    norm_num

/-- Strict existence witness: there exist distinct Borel probability measures `μ ≠ ν` on `ℝ`
satisfying `ProbabilityTheory.IsIrreducibleConvexOrder`. -/
theorem exists_isIrreducibleConvexOrder :
    ∃ μ ν : Measure ℝ, μ ≠ ν ∧ IsIrreducibleConvexOrder μ ν :=
  ⟨barycentricBalayageMeasure (-1) 0 1, TauCeti.Probability.uniformMeasure (-3) 3,
    (convexOrder_and_ne_barycentricBalayage_uniformMeasure (by norm_num : (2 : ℝ) ≤ 3)).1,
    isIrreducibleConvexOrder_barycentricBalayage_uniformMeasure⟩

/-- Reflexivity fails for `ProbabilityTheory.IsIrreducibleConvexOrder`: no measure `μ` on `ℝ`
satisfies `IsIrreducibleConvexOrder μ μ`. -/
theorem not_isIrreducibleConvexOrder_self (μ : Measure ℝ) :
    ¬ IsIrreducibleConvexOrder μ μ := by
  intro h
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have hempty : potentialStrictSet μ μ = ∅ := by ext x; simp
  have huniv := h.measure_compl_eq_zero
  rw [hempty, Set.compl_empty, measure_univ] at huniv
  exact one_ne_zero huniv

/-- Degenerate counterexample: `(Measure.dirac 0, Measure.dirac 0)` satisfies `ConvexOrder` but
fails `ProbabilityTheory.IsIrreducibleConvexOrder`. -/
theorem not_isIrreducibleConvexOrder_dirac_zero :
    ¬ IsIrreducibleConvexOrder (Measure.dirac (0 : ℝ)) (Measure.dirac 0) :=
  not_isIrreducibleConvexOrder_self (Measure.dirac (0 : ℝ))

/-- Reducible-but-not-irreducible witness: `barycentricBalayageMeasure (-1) 0 1` and
`TauCeti.Probability.uniformMeasure (-2) 2` are distinct probability measures in
`ProbabilityTheory.ConvexOrder` whose strict potential locus `(-2, 0) ∪ (0, 2)` is disconnected at
`0`, so `ProbabilityTheory.IsIrreducibleConvexOrder` fails. -/
theorem exists_convexOrder_not_isIrreducibleConvexOrder :
    ∃ μ ν : Measure ℝ, μ ≠ ν ∧ ConvexOrder μ ν ∧ ¬ IsIrreducibleConvexOrder μ ν := by
  obtain ⟨hne, hcx⟩ :=
    convexOrder_and_ne_barycentricBalayage_uniformMeasure (by norm_num : (2 : ℝ) ≤ 2)
  refine ⟨_, _, hne, hcx, fun hirr ↦ ?_⟩
  have hpot := potential_diff_barycentricBalayage_uniformMeasure (by norm_num : (1 : ℝ) ≤ 2)
  have hm1 : (-1 : ℝ) ∈ potentialStrictSet (barycentricBalayageMeasure (-1) 0 1)
      (TauCeti.Probability.uniformMeasure (-2) 2) := by
    rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply]
    have hd := hpot (-1); norm_num [measurePotential_apply] at hd ⊢; linarith
  have hp1 : (1 : ℝ) ∈ potentialStrictSet (barycentricBalayageMeasure (-1) 0 1)
      (TauCeti.Probability.uniformMeasure (-2) 2) := by
    rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply]
    have hd := hpot 1; norm_num [measurePotential_apply] at hd ⊢; linarith
  have h0_mem : (0 : ℝ) ∈ potentialStrictSet (barycentricBalayageMeasure (-1) 0 1)
      (TauCeti.Probability.uniformMeasure (-2) 2) :=
    hirr.ordConnected.out hm1 hp1 ⟨by norm_num, by norm_num⟩
  rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply] at h0_mem
  simp only [sub_zero] at h0_mem
  have hd0 := hpot 0; norm_num [measurePotential_apply] at hd0 ⊢; linarith

end IrreducibleConvexOrderWitnesses

end ProbabilityTheory
