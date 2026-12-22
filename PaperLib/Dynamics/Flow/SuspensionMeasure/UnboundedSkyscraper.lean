module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.AbramovEntropy

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Unbounded-Height Kakutani Skyscraper Abramov Entropy Formula

Extends `PaperLib.Dynamics.HyperbolicMarkovCoding.SkyscraperEntropy` from bounded integer roof
heights `m ≤ M` to arbitrary measurable positive integer heights `m : A → ℕ` with integrable real
cast `fun a ↦ (m a : ℝ)`:

- `Dynamics.isProbabilityMeasure_skyscraperMeasure_of_integrable`
- `Dynamics.measurePreserving_skyscraperMap_of_integrable`
- `Dynamics.kolmogorovSinaiEntropy_skyscraperMap_of_integrable`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

private lemma measure_inter_of_compl_null_sky {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {S E : Set Ω} (hS : ν Sᶜ = 0) : ν (S ∩ E) = ν E :=
  le_antisymm (measure_mono inter_subset_right) <|
    ((measure_mono (show E ⊆ S ∩ E ∪ Sᶜ from fun x hx ↦
      (em (x ∈ S)).imp (fun h ↦ ⟨h, hx⟩) id)).trans
      (measure_union_le _ _)).trans_eq (by rw [hS, add_zero])

/-! ### Unbounded-Height Kakutani Skyscraper Abramov Formula -/
section UnboundedSkyscraper

private lemma one_le_integral_nat_of_pos {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν) :
    (1 : ℝ) ≤ ∫ a, (m a : ℝ) ∂ν :=
  (by simp : (1 : ℝ) = ∫ _ : A, (1 : ℝ) ∂ν).trans_le <|
    integral_mono (integrable_const (1 : ℝ)) hm_int fun a ↦ by exact_mod_cast hm_pos a

private lemma prod_count_skyscraperSpace_of_int {A : Type*} [MeasurableSpace A]
    {ν : Measure A} {m : A → ℕ} (hm_meas : Measurable m)
    (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν) :
    (ν.prod Measure.count) (skyscraperSpace m) = ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν) := by
  rw [Measure.prod_apply (show MeasurableSet (skyscraperSpace m) from
    measurableSet_lt measurable_snd (hm_meas.comp measurable_fst))]
  have hsec (a : A) :
      Measure.count (Prod.mk a ⁻¹' skyscraperSpace m) = ENNReal.ofReal (m a : ℝ) := by
    rw [show Prod.mk a ⁻¹' skyscraperSpace m = (Finset.range (m a) : Set ℕ) by
      ext j; simp only [mem_preimage, mem_skyscraperSpace_iff, Finset.mem_coe, Finset.mem_range],
      Measure.count_apply_finset, Finset.card_range, ENNReal.ofReal_natCast]
  simp_rw [hsec]
  exact (ofReal_integral_eq_lintegral_ofReal hm_int
    (Eventually.of_forall fun a ↦ Nat.cast_nonneg (m a))).symm

/-- For any measurable positive height `m : A → ℕ` with `Integrable (fun a ↦ (m a : ℝ)) ν` on a
probability space `(A, ν)`, `skyscraperMeasure ν m` is a probability measure. -/
theorem isProbabilityMeasure_skyscraperMeasure_of_integrable {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    (hm_pos : ∀ a, 1 ≤ m a) (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν) :
    IsProbabilityMeasure (skyscraperMeasure ν m) := by
  constructor
  have hpos : 0 < ∫ a, (m a : ℝ) ∂ν :=
    zero_lt_one.trans_le (one_le_integral_nat_of_pos hm_pos hm_int)
  rw [skyscraperMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    prod_count_skyscraperSpace_of_int hm_meas hm_int,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- For any probability-preserving map `R : A → A` and integrable measurable positive height
`m : A → ℕ`, the Kakutani skyscraper map preserves `skyscraperMeasure ν m`. -/
theorem measurePreserving_skyscraperMap_of_integrable {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {R : A → A} (hR : MeasurePreserving R ν ν)
    {m : A → ℕ} (hm_meas : Measurable m) (hm_pos : ∀ a, 1 ≤ m a) :
    MeasurePreserving (skyscraperMap R m) (skyscraperMeasure ν m) (skyscraperMeasure ν m) := by
  have hsucc : Measurable (fun p : A × ℕ ↦ p.2 + 1) := measurable_snd.add_const (1 : ℕ)
  have hF_meas : Measurable (skyscraperMap R m) :=
    Measurable.ite (measurableSet_lt hsucc (hm_meas.comp measurable_fst))
      (measurable_fst.prodMk hsucc) ((hR.measurable.comp measurable_fst).prodMk measurable_const)
  have hS_meas : MeasurableSet (skyscraperSpace m) :=
    measurableSet_lt measurable_snd (hm_meas.comp measurable_fst)
  refine ⟨hF_meas, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hF_meas hS, skyscraperMeasure_def, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.restrict_apply (hF_meas hS), Measure.restrict_apply hS]; congr 1
  let S1 : Set (A × ℕ) := {p : A × ℕ | p.2 + 1 < m p.1 ∧ (p.1, p.2 + 1) ∈ S}
  let S2 : Set (A × ℕ) := {p : A × ℕ | p.2 + 1 = m p.1 ∧ (R p.1, 0) ∈ S}
  have hpre_eq : skyscraperMap R m ⁻¹' S ∩ skyscraperSpace m = S1 ∪ S2 := by
    ext ⟨a, j⟩; simp only [mem_inter_iff, mem_preimage, skyscraperMap_apply,
      mem_skyscraperSpace_iff, mem_union, S1, S2, mem_ofPred_eq]
    by_cases hlt : j + 1 < m a
    · simp only [hlt, ite_true, true_and]
      exact ⟨fun h ↦ Or.inl h.1, fun h ↦ h.elim (fun h1 ↦ ⟨h1, Nat.lt_of_succ_lt hlt⟩)
        (fun h2 ↦ absurd h2.1 hlt.ne)⟩
    · simp only [hlt, ite_false, false_and, false_or]
      exact ⟨fun ⟨hS', hjm⟩ ↦ ⟨by omega, hS'⟩, fun ⟨heq, hS'⟩ ↦ ⟨hS', by omega⟩⟩
  have hS1_meas : MeasurableSet S1 :=
    (measurableSet_lt hsucc (hm_meas.comp measurable_fst)).inter ((measurable_fst.prodMk hsucc) hS)
  have hS2_meas : MeasurableSet S2 :=
    (measurableSet_eq_fun hsucc (hm_meas.comp measurable_fst)).inter
      (((hR.measurable.comp measurable_fst).prodMk measurable_const) hS)
  have hsum_prod (U : Set (A × ℕ)) (hU : MeasurableSet U) :
      (ν.prod Measure.count) U = ∑' j : ℕ, ν {a : A | (a, j) ∈ U} := by
    rw [Measure.prod_apply_symm hU, lintegral_count]; rfl
  rw [hpre_eq, measure_union (Set.disjoint_left.mpr fun p (h1 : p ∈ S1) (h2 : p ∈ S2) ↦
      h1.1.ne h2.1) hS2_meas,
    hsum_prod S1 hS1_meas, hsum_prod S2 hS2_meas, hsum_prod _ (hS.inter hS_meas)]
  have hterm2 : ∑' j : ℕ, ν {a : A | (a, j) ∈ S2} = ν {a : A | (a, 0) ∈ S ∧ 0 < m a} := by
    have hS2_j (j : ℕ) : MeasurableSet {a : A | (a, j) ∈ S2} :=
      (measurableSet_eq_fun (measurable_const (a := j + 1)) hm_meas).inter
        ((hR.measurable.prodMk (measurable_const (a := (0 : ℕ)))) hS)
    have hS0 : MeasurableSet {a : A | (a, 0) ∈ S} :=
      (measurable_id.prodMk (measurable_const (a := (0 : ℕ)))) hS
    rw [← measure_iUnion (fun i j hne ↦ Set.disjoint_left.mpr fun a (h1 : (a, i) ∈ S2)
        (h2 : (a, j) ∈ S2) ↦ hne (Nat.succ.inj (h1.1.trans h2.1.symm))) hS2_j,
      show (⋃ j : ℕ, {a : A | (a, j) ∈ S2}) = R ⁻¹' {a : A | (a, 0) ∈ S} by
        ext a; simp only [mem_iUnion, S2, mem_ofPred_eq, mem_preimage]
        exact ⟨fun ⟨_, _, hSa⟩ ↦ hSa, fun hSa ↦ ⟨m a - 1, Nat.sub_add_cancel (hm_pos a), hSa⟩⟩,
      hR.measure_preimage hS0.nullMeasurableSet]
    congr 1; ext a; exact ⟨fun h ↦ ⟨h, hm_pos a⟩, And.left⟩
  have htsum_rhs : ∑' j : ℕ, ν {a : A | (a, j) ∈ S ∩ skyscraperSpace m} =
      ν {a : A | (a, 0) ∈ S ∧ 0 < m a} + ∑' j : ℕ, ν {a : A | (a, j) ∈ S1} := by
    let g : ℕ → ℝ≥0∞ := fun j ↦ ν {a : A | (a, j) ∈ S ∩ skyscraperSpace m}
    have hsplit : ∑' j : ℕ, g j = g 0 + ∑' j : ℕ, g (j + 1) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
      refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ by
        rw [add_comm, ← Finset.sum_range_succ']
        exact le_iSup (fun k ↦ ∑ j ∈ Finset.range k, g j) _)
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ', add_comm]
        exact le_iSup (fun k ↦ g 0 + ∑ j ∈ Finset.range k, g (j + 1)) n
    change ∑' j : ℕ, g j = _; rw [hsplit]
    exact congrArg₂ (· + ·) rfl (tsum_congr fun j ↦ congrArg ν <| by
      ext a; simp only [S1, mem_inter_iff, mem_ofPred_eq, mem_skyscraperSpace_iff, and_comm])
  rw [hterm2, add_comm, ← htsum_rhs]

private lemma skyscraperMeasure_liftTop_real_int {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    (hm_pos : ∀ a, 1 ≤ m a) (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν)
    {E : Set A} (hE : MeasurableSet E) :
    (skyscraperMeasure ν m).real {p : A × ℕ | p.1 ∈ E ∧ p.2 + 1 = m p.1} =
      (∫ a, (m a : ℝ) ∂ν)⁻¹ * ν.real E := by
  let U : Set (A × ℕ) := {p : A × ℕ | p.1 ∈ E ∧ p.2 + 1 = m p.1}
  have hU_meas : MeasurableSet U := (measurable_fst hE).inter
    (measurableSet_eq_fun (measurable_snd.add_const (1 : ℕ)) (hm_meas.comp measurable_fst))
  have hU_sub : U ⊆ skyscraperSpace m := fun p hp ↦ by
    have : p.2 + 1 = m p.1 := hp.2; rw [mem_skyscraperSpace_iff]; omega
  have hprod : (ν.prod Measure.count) U = ν E := by
    rw [Measure.prod_apply hU_meas, ← lintegral_indicator_one hE]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ E
    · rw [show Prod.mk a ⁻¹' U = {m a - 1} by
        ext j; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, U, ha, true_and]
        have := hm_pos a; omega, Set.indicator_of_mem ha, Pi.one_apply, Measure.count_singleton]
    · rw [show Prod.mk a ⁻¹' U = ∅ by ext j; simp [U, ha], Set.indicator_of_notMem ha,
        measure_empty]
  have hIpos : 0 < ∫ a, (m a : ℝ) ∂ν :=
    zero_lt_one.trans_le (one_le_integral_nat_of_pos hm_pos hm_int)
  rw [Measure.real, skyscraperMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hU_meas,
    Set.inter_eq_left.mpr hU_sub, hprod, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hIpos.le]; rfl

private lemma negMulLog_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.negMulLog_zero]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
  have hlog : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)).trans (by linarith)
  calc Real.negMulLog x
      = 2 * (Real.sqrt x * Real.sqrt x) * Real.log (1 / Real.sqrt x) := by
        rw [Real.mul_self_sqrt hpos.le, Real.negMulLog, one_div, Real.log_inv,
          Real.log_sqrt hpos.le]; ring
    _ ≤ 2 * (Real.sqrt x * Real.sqrt x) * (1 / Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * Real.sqrt x := by field_simp [hs.ne']

private lemma summable_negMulLog_level {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν) :
    Summable fun k : ℕ ↦ Real.negMulLog (ν.real {a : A | m a = k}) := by
  have hsum_k : Summable fun k : ℕ ↦ (k : ℝ) * ν.real {a : A | m a = k} := by
    refine summable_of_sum_range_le (c := ∫ a, (m a : ℝ) ∂ν)
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) fun N ↦ ?_
    have hm_k (k : ℕ) : MeasurableSet {a : A | m a = k} := hm_meas (measurableSet_singleton k)
    have hpair (s : Finset ℕ) :
        Integrable (fun a ↦ ∑ k ∈ s, {a : A | m a = k}.indicator (fun _ ↦ (k : ℝ)) a) ν ∧
        ∑ k ∈ s, (k : ℝ) * ν.real {a : A | m a = k} =
          ∫ a, (∑ k ∈ s, {a : A | m a = k}.indicator (fun _ ↦ (k : ℝ)) a) ∂ν := by
      induction s using Finset.induction with
      | empty => simp
      | insert k s hks ih =>
        have hk_int : Integrable ({a : A | m a = k}.indicator (fun _ ↦ (k : ℝ))) ν :=
          (integrable_const (k : ℝ)).indicator (hm_k k)
        have hfun : (fun a ↦ ∑ j ∈ insert k s, {a : A | m a = j}.indicator (fun _ ↦ (j : ℝ)) a) =
            fun a ↦ {a : A | m a = k}.indicator (fun _ ↦ (k : ℝ)) a +
              ∑ j ∈ s, {a : A | m a = j}.indicator (fun _ ↦ (j : ℝ)) a :=
          funext fun a ↦ Finset.sum_insert hks
        refine ⟨hfun ▸ hk_int.add ih.1, ?_⟩
        rw [Finset.sum_insert hks, hfun, integral_add hk_int ih.1, ← ih.2,
          integral_indicator_const _ (hm_k k), smul_eq_mul, mul_comm]
    rw [(hpair (Finset.range N)).2]
    refine integral_mono (hpair (Finset.range N)).1 hm_int fun a ↦ ?_
    by_cases hlt : m a < N
    · rw [Finset.sum_eq_single (m a) (fun k _ hne ↦ by simp [Set.indicator, Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_range.mpr hlt) h)]; simp
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [Set.indicator, show m a ≠ k by have := Finset.mem_range.mp hk; omega]]
      exact Nat.cast_nonneg _
  have hgeom : Summable fun k : ℕ ↦ 2 * (Real.exp (-1 / 2)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 2
  refine Summable.of_nonneg_of_le (fun k ↦ Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
    (fun k ↦ ?_) (hsum_k.add hgeom)
  set p := ν.real {a : A | m a = k}
  by_cases hge : Real.exp (-(k : ℝ)) ≤ p
  · have hlog : -(k : ℝ) ≤ Real.log p := by
      rw [← Real.log_exp (-(k : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hge
    have h1 : Real.negMulLog p ≤ (k : ℝ) * p := by
      rw [Real.negMulLog]; nlinarith [(Real.exp_pos _).trans_le hge]
    linarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (pow_nonneg (Real.exp_nonneg (-1 / 2)) k)]
  · have h1 := negMulLog_le_two_sqrt (x := p) measureReal_nonneg
    have hsq : Real.sqrt p ≤ (Real.exp (-1 / 2)) ^ k :=
      (Real.sqrt_le_sqrt (not_le.mp hge).le).trans_eq <| by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_natCast_mul]; congr 1; ring
    linarith [mul_nonneg (Nat.cast_nonneg k) (measureReal_nonneg (μ := ν) (s := {a : A | m a = k}))]

private lemma dynamicalPartitionEntropy_le_cond_dynRef {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (r : ℕ) :
    dynamicalPartitionEntropy T μ P ≤
      condPartitionEntropy μ P ((P.dynamicalRefinement T r).preimage T) := by
  have hanti : Antitone fun n ↦
      condPartitionEntropy μ P ((P.dynamicalRefinement T n).preimage T) := fun n₁ n₂ hn ↦
    condPartitionEntropy_mono_right hP
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n₂) hT.measurable)
      (Finpartition.preimage_mono (antitone_nat_of_succ_le (fun k ↦ by
        rw [P.dynamicalRefinement_add T k 1, Finpartition.dynamicalRefinement_one]
        exact inf_le_left) hn) T)
  exact le_of_tendsto (tendsto_condPartitionEntropy_dynamicalRefinement hT hP)
    ((eventually_ge_atTop r).mono fun n hn ↦ hanti hn)

private lemma dynamicalPartitionEntropy_mono_le_abr {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hPQ : P ≤ Q) :
    dynamicalPartitionEntropy T μ Q ≤ dynamicalPartitionEntropy T μ P :=
  le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hQ) (hT.tendsto_partitionEntropy_div hP)
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (partitionEntropy_anti
      (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n) (by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
          exact inf_le_inf hPQ (Finpartition.preimage_mono ih T))) (Nat.cast_nonneg n))

private lemma finpartition_le_of_same_part_u {X : Type*} {P Q : Finpartition (Set.univ : Set X)}
    (h : ∀ A ∈ P.parts, ∀ x ∈ A, ∀ y ∈ A, ∀ B ∈ Q.parts, x ∈ B → y ∈ B) : P ≤ Q := fun A hA ↦ by
  obtain ⟨x, hxA⟩ := Set.ne_empty_iff_nonempty.mp (P.ne_bot hA)
  obtain ⟨B, hB, hxB⟩ := finpartition_exists_mem Q x
  exact ⟨B, hB, fun y hyA ↦ h A hA x hxA y hyA B hB hxB⟩

private lemma same_part_of_mem_dynRef_u {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {T : X → X} {n : ℕ} {C : Set X} (hC : C ∈ (P.dynamicalRefinement T n).parts)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {j : ℕ} (hj : j < n)
    {A : Set X} (hA : A ∈ P.parts) (hxA : T^[j] x ∈ A) : T^[j] y ∈ A := by
  have hle : ∀ k, j < k → P.dynamicalRefinement T k ≤ P.preimage (T^[j]) := fun k ↦ by
    induction k with
    | zero => exact fun h ↦ absurd h (Nat.not_lt_zero j)
    | succ k ih =>
      intro h; rw [P.dynamicalRefinement_add T k 1, Finpartition.dynamicalRefinement_one]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact inf_le_left.trans (ih hlt)
      · exact inf_le_right
  obtain ⟨W, hW, hCW⟩ := hle n hj hC
  obtain ⟨_, A', hA', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hW
  have hEq : A' = A := by
    by_contra hne; exact Set.disjoint_left.mp (P.disjoint hA' hA hne) (hCW hx) hxA
  exact hEq ▸ hCW hy

private lemma same_dynRef_of_forall_u {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) (n : ℕ) (x y : X)
    (h : ∀ j < n, ∀ A ∈ P.parts, T^[j] x ∈ A → T^[j] y ∈ A)
    {U : Set X} (hU : U ∈ (P.dynamicalRefinement T n).parts) (hxU : x ∈ U) : y ∈ U := by
  classical
  induction n generalizing U with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero] at hU
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)]; exact Set.mem_univ y
  | succ n ih =>
    rw [P.dynamicalRefinement_add T n 1, Finpartition.dynamicalRefinement_one,
      Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hU
    obtain ⟨_, ⟨U₁, U₂⟩, hmem, rfl⟩ := hU
    obtain ⟨hU₁, hU₂⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hU₂
    exact ⟨ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) hU₁ hxU.1,
      h n (Nat.lt_succ_self n) A hA hxU.2⟩

private noncomputable def partIdx {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    P.parts :=
  ⟨(finpartition_exists_mem P x).choose, (finpartition_exists_mem P x).choose_spec.1⟩

private lemma mem_partIdx {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    x ∈ (partIdx P x).val := (finpartition_exists_mem P x).choose_spec.2

private lemma partIdx_eq_iff {X : Type*} (P : Finpartition (Set.univ : Set X))
    (x : X) (E : P.parts) : partIdx P x = E ↔ x ∈ E.val :=
  ⟨fun h ↦ h ▸ mem_partIdx P x, fun hx ↦ Subtype.ext <| by
    by_contra hne
    exact Set.disjoint_left.mp (P.disjoint (partIdx P x).property E.property hne)
        (mem_partIdx P x) hx⟩

private lemma one_le_card_parts_u {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (P : Finpartition (Set.univ : Set X)) : 1 ≤ P.parts.card := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  exact Finset.card_pos.mpr ⟨(partIdx P x).val, (partIdx P x).property⟩

private noncomputable def coarsenLabel {X : Type*} (Q : Finpartition (Set.univ : Set X))
    (E : Set X) (x : X) : Option Q.parts := by
  classical exact if x ∈ E then none else some (partIdx Q x)

private noncomputable def coarsenPart {X : Type*} (Q : Finpartition (Set.univ : Set X))
    (E : Set X) : Finpartition (Set.univ : Set X) := Finpartition.ofFibers (coarsenLabel Q E)

private lemma measurableSet_of_mem_coarsenPart {X : Type*} [MeasurableSpace X]
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {E : Set X} (hE : MeasurableSet E) {C : Set X} (hC : C ∈ (coarsenPart Q E).parts) :
    MeasurableSet C := by
  classical
  obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  by_cases hx : x ∈ E
  · rw [show coarsenLabel Q E ⁻¹' {coarsenLabel Q E x} = E by ext y; simp [coarsenLabel, hx]]
    exact hE
  · rw [show coarsenLabel Q E ⁻¹' {coarsenLabel Q E x} = (partIdx Q x).val \ E by
      ext y; simp only [mem_preimage, mem_singleton_iff, coarsenLabel, hx, ite_false, Set.mem_sdiff]
      by_cases hy : y ∈ E <;> simp [hy, partIdx_eq_iff]]
    exact (hQ _ (partIdx Q x).property).diff hE

private lemma fiber_entropy_le_log_card_u {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) ≤
      μ.real B * Real.log (P.parts.card : ℝ) := by
  by_cases hB0 : μ.real B = 0
  · simp [hB0]
  have hBpos : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
  refine mul_le_mul_of_nonneg_left ?_ hBpos.le
  have hsum1 : ∑ A ∈ P.parts, μ.real (A ∩ B) / μ.real B = 1 := by
    rw [← Finset.sum_div, sum_measureReal_inter_parts_abr hP hB, div_self hB0]
  simpa [hsum1, Real.negMulLog_one] using sum_negMulLog_le_card P.parts
    (f := fun A ↦ μ.real (A ∩ B) / μ.real B) fun A _ ↦ div_nonneg measureReal_nonneg hBpos.le

private lemma condPartitionEntropy_coarsenPart_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Q : Finpartition (Set.univ : Set X)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) {E : Set X} (hE : MeasurableSet E) :
    condPartitionEntropy μ Q (coarsenPart Q E) ≤ μ.real E * Real.log (Q.parts.card : ℝ) := by
  classical
  rw [condPartitionEntropy_eq_sum_fiber_abr hQ fun _ ↦ measurableSet_of_mem_coarsenPart hQ hE]
  have hzero (C : Set X) (hC : C ∈ (coarsenPart Q E).parts) (hCE : C ≠ E) :
      μ.real C * ∑ B ∈ Q.parts, Real.negMulLog (μ.real (B ∩ C) / μ.real C) = 0 := by
    obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
    have hx : x ∉ E := fun hxE ↦ hCE (by ext y; simp [coarsenLabel, hxE])
    have hsub : coarsenLabel Q E ⁻¹' {coarsenLabel Q E x} ⊆ (partIdx Q x).val := fun y hy ↦ by
      by_cases hyE : y ∈ E
      · simp [coarsenLabel, hx, hyE] at hy
      · simpa [coarsenLabel, hx, hyE, partIdx_eq_iff] using hy
    by_cases hC0 : μ.real (coarsenLabel Q E ⁻¹' {coarsenLabel Q E x}) = 0
    · simp [hC0]
    · rw [Finset.sum_eq_zero fun B hB ↦ ?_, mul_zero]
      by_cases hEq : B = (partIdx Q x).val
      · rw [hEq, Set.inter_eq_right.mpr hsub, div_self hC0, Real.negMulLog_one]
      · have hemp : B ∩ coarsenLabel Q E ⁻¹' {coarsenLabel Q E x} = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp
            ((Q.disjoint hB (partIdx Q x).property hEq).mono Subset.rfl hsub)
        rw [hemp, measureReal_empty, zero_div, Real.negMulLog_zero]
  by_cases hEmem : E ∈ (coarsenPart Q E).parts
  · rw [Finset.sum_eq_single E hzero (fun h ↦ absurd hEmem h)]
    exact fiber_entropy_le_log_card_u hQ hE
  · rw [Finset.sum_eq_zero fun C hC ↦ hzero C hC fun h ↦ hEmem (h ▸ hC)]
    exact mul_nonneg measureReal_nonneg
      (Real.log_nonneg (by exact_mod_cast one_le_card_parts_u (μ := μ) Q))

private lemma condPartitionEntropy_le_coarsenPart_right {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {E : Set X} (hE : MeasurableSet E) :
    condPartitionEntropy μ P (coarsenPart Q E) ≤
      condPartitionEntropy μ P Q + μ.real E * Real.log (P.parts.card : ℝ) := by
  classical
  let S := Q ⊓ Finpartition.splitPartition Set.univ E
  have hS_meas : ∀ C ∈ S.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hQ fun _ ↦
      Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hE
  have hS_le : condPartitionEntropy μ P S ≤ condPartitionEntropy μ P Q :=
    condPartitionEntropy_mono_right hP hS_meas inf_le_left
  rw [condPartitionEntropy_eq_sum_fiber_abr hP fun _ ↦ measurableSet_of_mem_coarsenPart hQ hE]
  rw [condPartitionEntropy_eq_sum_fiber_abr hP hS_meas] at hS_le
  have hnonE_sub : (coarsenPart Q E).parts.filter (· ≠ E) ⊆ S.parts := by
    intro C hC
    obtain ⟨hC_mem, hC_ne⟩ := Finset.mem_filter.mp hC
    obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC_mem
    have hx : x ∉ E := fun hxE ↦ hC_ne (by ext y; simp [coarsenLabel, hxE])
    rw [show coarsenLabel Q E ⁻¹' {coarsenLabel Q E x} = (partIdx Q x).val ∩ Eᶜ by
        ext y; simp only [mem_preimage, mem_singleton_iff, coarsenLabel, hx, ite_false,
          mem_inter_iff, mem_compl_iff]
        by_cases hy : y ∈ E <;> simp [hy, partIdx_eq_iff],
      Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image]
    have hEc : Eᶜ ∈ (Finpartition.splitPartition Set.univ E).parts := by
      rw [Finpartition.parts_splitPartition, Set.bot_eq_empty, ← Set.compl_eq_univ_sdiff]
      exact Finset.mem_erase.mpr ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hx⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, mem_partIdx Q x, hx⟩,
      ⟨(partIdx Q x).val, Eᶜ⟩, Finset.mem_product.mpr ⟨(partIdx Q x).property, hEc⟩, rfl⟩
  have hsum_nonE := (Finset.sum_le_sum_of_subset_of_nonneg hnonE_sub fun C _ _ ↦
    mul_nonneg measureReal_nonneg <| Finset.sum_nonneg fun A _ ↦
      Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
        (div_le_one_of_le₀ (measureReal_mono inter_subset_right) measureReal_nonneg)).trans hS_le
  rw [← Finset.sum_filter_add_sum_filter_not (coarsenPart Q E).parts (fun C ↦ C ≠ E)]
  have hrest : ∑ C ∈ (coarsenPart Q E).parts.filter (fun C ↦ ¬C ≠ E),
      μ.real C * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C) / μ.real C) ≤
        μ.real E * Real.log (P.parts.card : ℝ) := by
    by_cases hEmem : E ∈ (coarsenPart Q E).parts
    · have hf : (coarsenPart Q E).parts.filter (fun C ↦ ¬C ≠ E) = {E} := by
        ext C; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ by subst h; exact ⟨hEmem, rfl⟩⟩
      rw [hf, Finset.sum_singleton]; exact fiber_entropy_le_log_card_u hP hE
    · have h0 : (coarsenPart Q E).parts.filter (fun C ↦ ¬C ≠ E) = ∅ := by
        ext C; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
        exact fun hC hEq ↦ hEmem (hEq ▸ hC)
      rw [h0, Finset.sum_empty]
      exact mul_nonneg measureReal_nonneg
        (Real.log_nonneg (by exact_mod_cast one_le_card_parts_u (μ := μ) P))
  linarith

private def skyMapSubU {A : Type*} (R : A → A) (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a) :
    skyscraperSpace m → skyscraperSpace m :=
  fun p ↦ ⟨skyscraperMap R m p.val, by
    rw [skyscraperMap_apply, mem_skyscraperSpace_iff]; split_ifs with h; exacts [h, hm_pos _]⟩

private lemma skyMapSubU_iterate {A : Type*} (R : A → A) (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a)
    (t : ℕ) (p : skyscraperSpace m) :
    ((skyMapSubU R m hm_pos)^[t] p).val = (skyscraperMap R m)^[t] p.val := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', skyMapSubU, ih]

private def topInclU {A : Type*} (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a) : A → skyscraperSpace m :=
  fun a ↦ ⟨(a, m a - 1), Nat.sub_lt (hm_pos a) Nat.one_pos⟩

private noncomputable def topLbl {A : Type*} (m : A → ℕ) (P : Finpartition (Set.univ : Set A))
    (p : skyscraperSpace m) : Option P.parts := by
  classical exact if p.val.2 + 1 = m p.val.1 then some (partIdx P p.val.1) else none

private lemma topLbl_eq_iff_isTop {A : Type*} {m : A → ℕ} {P : Finpartition (Set.univ : Set A)}
    {p₁ p₂ : skyscraperSpace m} (hg : topLbl m P p₁ = topLbl m P p₂) :
    (p₁.val.2 + 1 = m p₁.val.1 ↔ p₂.val.2 + 1 = m p₂.val.1) := by
  classical
  by_cases h1 : p₁.val.2 + 1 = m p₁.val.1 <;> by_cases h2 : p₂.val.2 + 1 = m p₂.val.1 <;>
    simp [topLbl, h1, h2] at hg ⊢

private lemma measurableSet_of_mem_topLbl {A : Type*} [MeasurableSpace A] {m : A → ℕ}
    (hm_meas : Measurable m) {P : Finpartition (Set.univ : Set A)}
    (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {C : Set (skyscraperSpace m)} (hC : C ∈ (Finpartition.ofFibers (topLbl m P)).parts) :
    MeasurableSet C := by
  classical
  obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  have htop : MeasurableSet {q : skyscraperSpace m | q.val.2 + 1 = m q.val.1} :=
    measurableSet_eq_fun ((measurable_snd.add_const (1 : ℕ)).comp measurable_subtypeVal)
      (hm_meas.comp (measurable_fst.comp measurable_subtypeVal))
  by_cases hp : p.val.2 + 1 = m p.val.1
  · rw [show topLbl m P ⁻¹' {topLbl m P p} =
        {q : skyscraperSpace m | q.val.1 ∈ (partIdx P p.val.1).val ∧ q.val.2 + 1 = m q.val.1} by
      ext q; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, topLbl, hp, ite_true]
      by_cases hq : q.val.2 + 1 = m q.val.1 <;> simp [hq, partIdx_eq_iff]]
    exact ((measurable_fst.comp measurable_subtypeVal) (hP _
        (partIdx P p.val.1).property)).inter htop
  · rw [show topLbl m P ⁻¹' {topLbl m P p} = {q : skyscraperSpace m | ¬(q.val.2 + 1 = m q.val.1)} by
      ext q; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, topLbl, hp, ite_false]
      by_cases hq : q.val.2 + 1 = m q.val.1 <;> simp [hq]]
    exact htop.compl

private lemma skyscraperMap_climb_u {A : Type*} (R : A → A) (m : A → ℕ)
    {a : A} {j t : ℕ} (hjt : j + t < m a) :
    (skyscraperMap R m)^[t] (a, j) = (a, j + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hjt), skyscraperMap_apply,
      show j + t + 1 = j + (t + 1) by omega]; simp [hjt]

private lemma skyscraperMap_top_le_u {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ m (R a)) :
    (skyscraperMap R m)^[t] (a, m a - 1) = (R a, t - 1) := by
  have h1 : (skyscraperMap R m)^[1] (a, m a - 1) = (R a, 0) := by
    rw [Function.iterate_one, skyscraperMap_apply, Nat.sub_add_cancel (hm_pos a)]; simp
  conv_lhs => rw [← Nat.sub_add_cancel ht1]
  rw [Function.iterate_add_apply, h1]
  simpa using skyscraperMap_climb_u R m (a := R a) (j := 0) (t := t - 1) (by omega)

private def retSum {A : Type*} (R : A → A) (m : A → ℕ) (a : A) : ℕ → ℕ
  | 0 => 0
  | k + 1 => retSum R m a k + m (R^[k + 1] a)

private lemma retSum_ge {A : Type*} {R : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) (k : ℕ) : k ≤ retSum R m a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => simp only [retSum]; have := hm_pos (R^[k + 1] a); omega

private lemma skyscraperMap_retSum {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) (k : ℕ) :
    (skyscraperMap R m)^[retSum R m a k] (a, m a - 1) = (R^[k] a, m (R^[k] a) - 1) := by
  induction k with
  | zero => simp [retSum]
  | succ k ih =>
    rw [retSum, add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply']
    exact skyscraperMap_top_le_u R m hm_pos (R^[k] a) (hm_pos _) le_rfl

private lemma skyscraperMap_between_retSum {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) (k : ℕ) {t : ℕ}
    (h1 : retSum R m a k < t) (h2 : t < retSum R m a (k + 1)) :
    ((skyscraperMap R m)^[t] (a, m a - 1)).2 + 1 <
      m ((skyscraperMap R m)^[t] (a, m a - 1)).1 := by
  set d := t - retSum R m a k
  have ht : t = d + retSum R m a k := by omega
  have hd2 : d < m (R (R^[k] a)) := by
    simp only [retSum, Function.iterate_succ_apply'] at h2; omega
  rw [ht, Function.iterate_add_apply, skyscraperMap_retSum R m hm_pos a k,
    skyscraperMap_top_le_u R m hm_pos (R^[k] a) (by omega) hd2.le]
  dsimp only; omega

private lemma topLbl_same_of_mem_Gr {A : Type*} {R : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) {P : Finpartition (Set.univ : Set A)} {r : ℕ}
    {B : Set (skyscraperSpace m)}
    (hB : B ∈ (((Finpartition.ofFibers (topLbl m P)).dynamicalRefinement
      (skyMapSubU R m hm_pos) r).preimage (skyMapSubU R m hm_pos)).parts)
    {p₁ p₂ : skyscraperSpace m} (h1 : p₁ ∈ B) (h2 : p₂ ∈ B)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ r) :
    topLbl m P ((skyMapSubU R m hm_pos)^[t] p₁) =
      topLbl m P ((skyMapSubU R m hm_pos)^[t] p₂) := by
  let FS := skyMapSubU R m hm_pos
  obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  have hmem2 := same_part_of_mem_dynRef_u hD h1 h2 (j := t - 1) (by omega)
    (Finpartition.mem_ofFibers_parts.mpr ⟨FS^[t - 1] (FS p₁), rfl⟩) (Set.mem_singleton _)
  have hiter (q : skyscraperSpace m) : FS^[t - 1] (FS q) = FS^[t] q := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
  have heq : topLbl m P (FS^[t - 1] (FS p₂)) = topLbl m P (FS^[t - 1] (FS p₁)) :=
    Set.mem_singleton_iff.mp hmem2
  rw [hiter p₁, hiter p₂] at heq; exact heq.symm

private lemma topPart_condEntropy_inter_top_eq {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    (hm_pos : ∀ a, 1 ≤ m a) (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν)
    {P : Finpartition (Set.univ : Set A)} (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {G : Finpartition (Set.univ : Set (skyscraperSpace m))}
    (hG : ∀ B ∈ G.parts, MeasurableSet B) :
    let μS : Measure (skyscraperSpace m) := (skyscraperMeasure ν m).comap Subtype.val
    let TopS : Set (skyscraperSpace m) := {p | p.val.2 + 1 = m p.val.1}
    condPartitionEntropy μS (Finpartition.ofFibers (topLbl m P))
        (G ⊓ Finpartition.splitPartition Set.univ TopS) =
      (∫ a, (m a : ℝ) ∂ν)⁻¹ * condPartitionEntropy ν P (G.preimage (topInclU m hm_pos)) := by
  classical
  intro μS TopS
  let ι := topInclU m hm_pos; let Ptop := Finpartition.ofFibers (topLbl m P)
  let G' := G ⊓ Finpartition.splitPartition Set.univ TopS; let c : ℝ := (∫ a, (m a : ℝ) ∂ν)⁻¹
  have hval_emb : MeasurableEmbedding (Subtype.val : skyscraperSpace m → A × ℕ) :=
    MeasurableEmbedding.subtypeVal (measurableSet_lt measurable_snd (hm_meas.comp measurable_fst))
  have hTop_meas : MeasurableSet TopS :=
    measurableSet_eq_fun ((measurable_snd.add_const (1 : ℕ)).comp measurable_subtypeVal)
      (hm_meas.comp (measurable_fst.comp measurable_subtypeVal))
  have hι_meas : Measurable ι :=
    (measurable_id.prodMk (hm_meas.sub measurable_const)).subtype_mk
  have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_topLbl hm_meas hP
  have hG'_meas : ∀ B ∈ G'.parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hG fun _ ↦
      Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hTop_meas
  have hGι_meas : ∀ D ∈ (G.preimage ι).parts, MeasurableSet D :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hG hι_meas
  have _ : IsProbabilityMeasure (skyscraperMeasure ν m) :=
    isProbabilityMeasure_skyscraperMeasure_of_integrable hm_meas hm_pos hm_int
  have hμS_fin : IsFiniteMeasure μS := ⟨by
    rw [hval_emb.comap_apply, Set.image_univ, Subtype.range_coe]; exact measure_lt_top _ _⟩
  have heq_ι {p : skyscraperSpace m} (hp : p.val.2 + 1 = m p.val.1) : p = ι p.val.1 :=
    Subtype.ext (Prod.ext rfl (by dsimp [ι, topInclU]; omega))
  have hinj_top {U₁ U₂ : Set (skyscraperSpace m)} (h1 : U₁ ⊆ TopS) (h2 : U₂ ⊆ TopS)
      (hEq : ι ⁻¹' U₁ = ι ⁻¹' U₂) : U₁ = U₂ := by
    ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have hι := heq_ι (h1 hp); exact hι.symm ▸ (show p.val.1 ∈ ι ⁻¹' U₂ from hEq ▸ (hι ▸ hp))
    · have hι := heq_ι (h2 hp); exact hι.symm ▸ (show p.val.1 ∈ ι ⁻¹' U₁ from hEq.symm ▸ (hι ▸ hp))
  have hμS_top {U : Set (skyscraperSpace m)} (hU : MeasurableSet U) (hU_top : U ⊆ TopS) :
      μS.real U = c * ν.real (ι ⁻¹' U) := by
    rw [Measure.real, hval_emb.comap_apply,
      show Subtype.val '' U = {p : A × ℕ | p.1 ∈ ι ⁻¹' U ∧ p.2 + 1 = m p.1} by
        ext ⟨a, j⟩; simp only [mem_image, mem_ofPred_eq, mem_preimage]; constructor
        · rintro ⟨⟨⟨a', j'⟩, hq'⟩, hqU, hqeq⟩; cases hqeq
          have hj : j + 1 = m a := hU_top hqU
          exact ⟨(show (⟨(a, j), hq'⟩ : skyscraperSpace m) = ι a from
            Subtype.ext (Prod.ext rfl (by dsimp [ι, topInclU]; omega))) ▸ hqU, hj⟩
        · rintro ⟨haU, hj⟩; exact ⟨ι a, haU, Prod.ext rfl (by dsimp [ι, topInclU]; omega)⟩]
    exact skyscraperMeasure_liftTop_real_int hm_meas hm_pos hm_int (hι_meas hU)
  rw [condPartitionEntropy_eq_sum_fiber_abr hPtop_meas hG'_meas,
    condPartitionEntropy_eq_sum_fiber_abr hP hGι_meas, Finset.mul_sum]
  let G'Top := G'.parts.filter fun B ↦ B ⊆ TopS
  rw [show ∑ B ∈ G'.parts, μS.real B * ∑ C ∈ Ptop.parts,
      Real.negMulLog (μS.real (C ∩ B) / μS.real B) =
      ∑ B ∈ G'Top, μS.real B * ∑ C ∈ Ptop.parts,
        Real.negMulLog (μS.real (C ∩ B) / μS.real B) by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hBnot ↦ ?_
    have hdisjB : Disjoint B TopS :=
      (Finpartition.le_splitPartition_iff.mp
        (inf_le_right : G' ≤ Finpartition.splitPartition Set.univ TopS) B hB).resolve_left
        fun hsub ↦ hBnot (Finset.mem_filter.mpr ⟨hB, hsub⟩)
    by_cases hB0 : μS.real B = 0
    · simp [hB0]
    · rw [Finset.sum_eq_zero fun C hC ↦ ?_, mul_zero]
      obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
      by_cases hp : p.val.2 + 1 = m p.val.1
      · rw [show topLbl m P ⁻¹' {topLbl m P p} ∩ B = ∅ by
          ext q; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          exact fun hq hqB ↦ Set.disjoint_left.mp hdisjB hqB ((topLbl_eq_iff_isTop hq).mpr hp),
          measureReal_empty, zero_div, Real.negMulLog_zero]
      · rw [Set.inter_eq_right.mpr (fun q hqB ↦ by
            have hqnot : ¬(q.val.2 + 1 = m q.val.1) := Set.disjoint_left.mp hdisjB hqB
            simp [topLbl, hp, hqnot]), div_self hB0, Real.negMulLog_one]]
  have hc_pos : 0 < c :=
    inv_pos.mpr (zero_lt_one.trans_le (one_le_integral_nat_of_pos hm_pos hm_int))
  refine Finset.sum_bij (fun B _ ↦ ι ⁻¹' B) ?_
    (fun B₁ hB₁ B₂ hB₂ hEq ↦ hinj_top (Finset.mem_filter.mp hB₁).2 (Finset.mem_filter.mp hB₂).2 hEq)
    ?_ ?_
  · intro B hB; have hB' := Finset.mem_filter.mp hB
    obtain ⟨p, hpB⟩ := Set.ne_empty_iff_nonempty.mp (G'.ne_bot hB'.1)
    obtain ⟨B₀, hB₀, hBB₀⟩ := (inf_le_left : G' ≤ G) hB'.1
    rw [show ι ⁻¹' B = ι ⁻¹' B₀ by
      ext a; refine ⟨fun ha ↦ hBB₀ ha, fun ha ↦ ?_⟩
      obtain ⟨⟨B₁, T₁⟩, hmem, hBT⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase
        (Finpartition.parts_inf G (Finpartition.splitPartition Set.univ TopS) ▸ hB'.1))
      have hB₁_eq : B₁ = B₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (G.disjoint (Finset.mem_product.mp hmem).1 hB₀ hne)
          (hBT ▸ hpB).1 (hBB₀ hpB)
      have hT₁_eq : T₁ = TopS := by
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase
          (Finpartition.parts_splitPartition Set.univ TopS ▸
            (Finset.mem_product.mp hmem).2)) with rfl | hT'
        · exact Set.univ_inter TopS
        · exfalso; rw [Finset.mem_singleton.mp hT'] at hBT; exact (hBT ▸ hpB).2.2 (hB'.2 hpB)
      rw [← hBT, hB₁_eq, hT₁_eq]; exact ⟨ha, Nat.sub_add_cancel (hm_pos a)⟩]
    have hpι : ι p.val.1 = p := (heq_ι (hB'.2 hpB)).symm
    exact Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.ne_empty_iff_nonempty.mpr ⟨p.val.1, by change ι p.val.1 ∈ B₀; rw [hpι]; exact hBB₀ hpB⟩,
        B₀, hB₀, rfl⟩
  · intro D hD
    obtain ⟨hDne, B₀, hB₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    obtain ⟨a, haB₀⟩ := Set.ne_empty_iff_nonempty.mp hDne
    have hTop_mem : TopS ∈ (Finpartition.splitPartition Set.univ TopS).parts :=
      Finpartition.mem_parts_splitPartition_of_ne_bot (Set.subset_univ TopS)
        (Set.ne_empty_iff_nonempty.mpr ⟨ι a, Nat.sub_add_cancel (hm_pos a)⟩)
    have hmem : B₀ ∩ TopS ∈ G'.parts := by
      rw [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image]
      exact ⟨Set.ne_empty_iff_nonempty.mpr ⟨ι a, haB₀, Nat.sub_add_cancel (hm_pos a)⟩,
        ⟨B₀, TopS⟩, Finset.mem_product.mpr ⟨hB₀, hTop_mem⟩, rfl⟩
    refine ⟨B₀ ∩ TopS, Finset.mem_filter.mpr ⟨hmem, Set.inter_subset_right⟩, ?_⟩
    ext b; exact ⟨And.left, fun h ↦ ⟨h, Nat.sub_add_cancel (hm_pos b)⟩⟩
  · intro B hB; have hB' := Finset.mem_filter.mp hB
    rw [hμS_top (hG'_meas B hB'.1) hB'.2, mul_assoc]; congr 1
    by_cases hν0 : ν.real (ι ⁻¹' B) = 0
    · simp [hν0]
    · congr 1; let PtopTop := Ptop.parts.filter fun C ↦ C ⊆ TopS
      rw [show ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / (c * ν.real (ι ⁻¹' B))) =
          ∑ C ∈ PtopTop, Real.negMulLog (μS.real (C ∩ B) / (c * ν.real (ι ⁻¹' B))) by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hCnot ↦ ?_
        obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
        have hpnot : ¬(p.val.2 + 1 = m p.val.1) := fun hp ↦
          hCnot (Finset.mem_filter.mpr ⟨hC, fun _ hq ↦ (topLbl_eq_iff_isTop hq).mpr hp⟩)
        rw [show topLbl m P ⁻¹' {topLbl m P p} ∩ B = ∅ by
          ext q; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          exact fun hq hqB ↦ hpnot ((topLbl_eq_iff_isTop hq).mp (hB'.2 hqB)),
          measureReal_empty, zero_div, Real.negMulLog_zero]]
      refine Finset.sum_bij (fun C _ ↦ ι ⁻¹' C) ?_
        (fun C₁ hC₁ C₂ hC₂ hEq ↦
          hinj_top (Finset.mem_filter.mp hC₁).2 (Finset.mem_filter.mp hC₂).2 hEq) ?_ ?_
      · intro C hC; have hC' := Finset.mem_filter.mp hC
        obtain ⟨q, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC'.1
        have hqtop : q.val.2 + 1 = m q.val.1 := hC'.2 (Set.mem_singleton _)
        rw [show ι ⁻¹' (topLbl m P ⁻¹' {topLbl m P q}) = (partIdx P q.val.1).val by
          ext a; simp only [mem_preimage, mem_singleton_iff, topLbl, hqtop, ite_true, ι, topInclU,
            Nat.sub_add_cancel (hm_pos a), Option.some.injEq, partIdx_eq_iff]]
        exact (partIdx P q.val.1).property
      · intro E hE; obtain ⟨a, haE⟩ := Set.ne_empty_iff_nonempty.mp (P.ne_bot hE)
        refine ⟨topLbl m P ⁻¹' {topLbl m P (ι a)},
          Finset.mem_filter.mpr ⟨Finpartition.mem_ofFibers_parts.mpr ⟨ι a, rfl⟩,
            fun _ hq ↦ (topLbl_eq_iff_isTop hq).mpr (Nat.sub_add_cancel (hm_pos a))⟩, ?_⟩
        ext b; simp only [mem_preimage, mem_singleton_iff, topLbl, ι, topInclU,
          Nat.sub_add_cancel (hm_pos a), Nat.sub_add_cancel (hm_pos b), ite_true,
          Option.some.injEq, partIdx_eq_iff, (partIdx_eq_iff P a ⟨E, hE⟩).mpr haE]
      · intro C hC; have hC' := Finset.mem_filter.mp hC
        rw [hμS_top ((hPtop_meas C hC'.1).inter (hG'_meas B hB'.1))
          (Set.inter_subset_right.trans hB'.2), mul_div_mul_left _ _ hc_pos.ne',
          Set.preimage_inter]

private lemma tendsto_measureReal_iInter_empty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hM : ∀ n, MeasurableSet (E n)) (hA : Antitone E)
    (hEmpty : (⋂ n, E n) = ∅) : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (fun n ↦ (hM n).nullMeasurableSet) hA
    ⟨0, measure_ne_top μ _⟩
  rw [hEmpty, measure_empty] at h
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private lemma partitionEntropy_ofFibers_eq {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    (μ : Measure Ω) (g : Ω → β) :
    partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ b : β, Real.negMulLog (μ.real (g ⁻¹' {b})) := by
  classical
  rw [partitionEntropy_def]
  let nonemp := Finset.univ.filter fun b : β ↦ (g ⁻¹' {b}).Nonempty
  rw [show ∑ b : β, Real.negMulLog (μ.real (g ⁻¹' {b})) =
      ∑ b ∈ nonemp, Real.negMulLog (μ.real (g ⁻¹' {b})) by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
    rw [Set.not_nonempty_iff_eq_empty.mp fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩),
      measureReal_empty, Real.negMulLog_zero]]; symm
  refine Finset.sum_bij (fun b _ ↦ g ⁻¹' {b})
    (fun b hb ↦ by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hb).2
      exact Finpartition.mem_ofFibers_parts.mpr ⟨x, by rw [Set.mem_singleton_iff.mp hx]⟩)
    (fun b₁ hb₁ b₂ _ hEq ↦ by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hb₁).2
      have hx2 : x ∈ g ⁻¹' {b₂} := hEq ▸ hx
      exact (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx2))
    (fun C hC ↦ by
      obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
      exact ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma skyMapSubU_climb_of_not_top {A : Type*} {R : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (p : skyscraperSpace m) (s : ℕ)
    (h : ∀ k < s, ((skyMapSubU R m hm_pos)^[k] p).val.2 +
        1 ≠ m ((skyMapSubU R m hm_pos)^[k] p).val.1) :
    ((skyMapSubU R m hm_pos)^[s] p).val = (p.val.1, p.val.2 + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hprev := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hlt : p.val.2 + s + 1 < m p.val.1 := by
      have hne := h s (Nat.lt_succ_self s)
      have hlt' : ((skyMapSubU R m hm_pos)^[s] p).val.2 < m ((skyMapSubU R m hm_pos)^[s] p).val.1 :=
        ((skyMapSubU R m hm_pos)^[s] p).property
      rw [hprev] at hne hlt'; dsimp only at hne hlt'; omega
    rw [Function.iterate_succ_apply',
      show (skyMapSubU R m hm_pos ((skyMapSubU R m hm_pos)^[s] p)).val =
        skyscraperMap R m ((skyMapSubU R m hm_pos)^[s] p).val from rfl,
      hprev, skyscraperMap_apply]; simp only [hlt, ite_true]; exact Prod.ext rfl (by omega)

/-- **Unbounded-Height Kakutani Skyscraper Abramov Formula**: for any probability-preserving map
`R : A → A` on `(A, ν)` and any measurable positive height `m : A → ℕ` with integrable real cast
`fun a ↦ (m a : ℝ)`, the Kolmogorov–Sinai entropy of the Kakutani skyscraper equals
`kolmogorovSinaiEntropy R ν / ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν)`. -/
theorem kolmogorovSinaiEntropy_skyscraperMap_of_integrable {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {R : A → A} (hR : MeasurePreserving R ν ν)
    {m : A → ℕ} (hm_meas : Measurable m) (hm_pos : ∀ a, 1 ≤ m a)
    (hm_int : Integrable (fun a ↦ (m a : ℝ)) ν) :
    kolmogorovSinaiEntropy (skyscraperMap R m) (skyscraperMeasure ν m) =
      kolmogorovSinaiEntropy R ν / ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν) := by
  classical
  let S := skyscraperSpace m; let μS : Measure S := (skyscraperMeasure ν m).comap Subtype.val
  let FS := skyMapSubU R m hm_pos; let ι := topInclU m hm_pos
  let TopS : Set S := {p | p.val.2 + 1 = m p.val.1}; let c : ℝ := (∫ a, (m a : ℝ) ∂ν)⁻¹
  have hI_pos : 0 < ∫ a, (m a : ℝ) ∂ν :=
    zero_lt_one.trans_le (one_le_integral_nat_of_pos hm_pos hm_int)
  have hc_pos : 0 < c := inv_pos.mpr hI_pos
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd (hm_meas.comp measurable_fst)
  have hval_emb : MeasurableEmbedding (Subtype.val : S → A × ℕ) :=
    MeasurableEmbedding.subtypeVal hS_meas
  have hTop_meas : MeasurableSet TopS :=
    measurableSet_eq_fun ((measurable_snd.add_const (1 : ℕ)).comp measurable_subtypeVal)
      (hm_meas.comp (measurable_fst.comp measurable_subtypeVal))
  have hι_meas : Measurable ι :=
    (measurable_id.prodMk (hm_meas.sub measurable_const)).subtype_mk
  have _ : IsProbabilityMeasure (skyscraperMeasure ν m) :=
    isProbabilityMeasure_skyscraperMeasure_of_integrable hm_meas hm_pos hm_int
  have hF_mp := measurePreserving_skyscraperMap_of_integrable hR hm_meas hm_pos
  have hS_full : skyscraperMeasure ν m Sᶜ = 0 := by
    rw [skyscraperMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hS_meas.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  have _ : IsProbabilityMeasure μS := ⟨by
    rw [hval_emb.comap_apply, image_univ, Subtype.range_coe]
    have h := measure_add_measure_compl (μ := skyscraperMeasure ν m) hS_meas
    rwa [hS_full, add_zero, measure_univ] at h⟩
  have hFS_meas : Measurable FS := (hF_mp.measurable.comp measurable_subtypeVal).subtype_mk
  have hFS_mp : MeasurePreserving FS μS μS := ⟨hFS_meas, Measure.ext fun E hE ↦ by
    rw [Measure.map_apply hFS_meas hE, hval_emb.comap_apply, hval_emb.comap_apply,
      ← hF_mp.measure_preimage (hval_emb.measurableSet_image.mpr hE).nullMeasurableSet,
      show Subtype.val '' (FS ⁻¹' E) = S ∩ skyscraperMap R m ⁻¹' (Subtype.val '' E) by
        ext p; simp only [mem_image, mem_preimage, mem_inter_iff]; constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨q.property, FS q, hq, rfl⟩
        · rintro ⟨hp, q, hq, hEq⟩
          exact ⟨⟨p, hp⟩, by rwa [show FS ⟨p, hp⟩ = q from Subtype.ext hEq.symm], rfl⟩,
      measure_inter_of_compl_null_sky hS_full]⟩
  have hKS_eq : kolmogorovSinaiEntropy (skyscraperMap R m) (skyscraperMeasure ν m) =
      kolmogorovSinaiEntropy FS μS :=
    (kolmogorovSinaiEntropy_restrict_subtype hS_meas hS_full hF_mp fun p _ ↦ by
      rw [skyscraperMap_apply, mem_skyscraperSpace_iff]
      split_ifs with h; exacts [h, hm_pos _]).symm
  rw [hKS_eq, show kolmogorovSinaiEntropy R ν / ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν) =
      ENNReal.ofReal c * kolmogorovSinaiEntropy R ν by
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_inv_of_pos hI_pos]]
  refine le_antisymm ?_ ?_
  · -- Upper bound: h_{μS}(FS) ≤ c * h_ν(R)
    by_cases htop : kolmogorovSinaiEntropy R ν = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']; exact le_top
    have hR_le (P : Finpartition (Set.univ : Set A)) (hP : ∀ E ∈ P.parts, MeasurableSet E) :
        dynamicalPartitionEntropy R ν P ≤ (kolmogorovSinaiEntropy R ν).toReal := by
      have h2 := ENNReal.toReal_mono htop (show ENNReal.ofReal (dynamicalPartitionEntropy R ν P) ≤
          kolmogorovSinaiEntropy R ν by
        rw [kolmogorovSinaiEntropy_def]; exact le_iSup₂_of_le P hP le_rfl)
      rwa [ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg R P)] at h2
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hc_pos.le, kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun Q hQ ↦ ENNReal.ofReal_le_ofReal ?_
    let E : ℕ → Set S := fun M ↦ {p : S | M < m p.val.1}
    have hE_meas (M : ℕ) : MeasurableSet (E M) :=
      measurableSet_lt measurable_const (hm_meas.comp (measurable_fst.comp measurable_subtypeVal))
    have hE_tend : Tendsto (fun M ↦ μS.real (E M)) atTop (𝓝 0) :=
      tendsto_measureReal_iInter_empty hE_meas (fun _ _ h _ hp ↦ lt_of_le_of_lt h hp)
        (by ext p; simp only [mem_iInter, E, mem_ofPred_eq, mem_empty_iff_false, iff_false,
              not_forall]; exact ⟨m p.val.1, lt_irrefl _⟩)
    have hlim : Tendsto (fun M ↦ μS.real (E M) * (Real.log (Q.parts.card : ℝ) + 2 * Real.log 2) +
        c * (kolmogorovSinaiEntropy R ν).toReal) atTop
        (𝓝 (c * (kolmogorovSinaiEntropy R ν).toReal)) := by
      simpa using (hE_tend.mul_const (Real.log (Q.parts.card : ℝ) + 2 * Real.log 2)).add_const _
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun M hM1 ↦ ?_)
    let Q_M := coarsenPart Q (E M)
    have hQM_meas : ∀ C ∈ Q_M.parts, MeasurableSet C :=
      fun _ ↦ measurableSet_of_mem_coarsenPart hQ (hE_meas M)
    have hQ_le_QM : dynamicalPartitionEntropy FS μS Q ≤
        dynamicalPartitionEntropy FS μS Q_M + μS.real (E M) * Real.log (Q.parts.card : ℝ) :=
      (hFS_mp.dynamicalPartitionEntropy_le_add hQM_meas hQ).trans
        (add_le_add le_rfl (condPartitionEntropy_coarsenPart_le hQ (hE_meas M)))
    let sliceMap : A → Fin (M + 2) × (Fin M → Option Q.parts) := fun a ↦
      (⟨min (m a) (M + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩,
        fun j ↦ if h : j.val < m a then some (partIdx Q ⟨(a, j.val), h⟩) else none)
    let P := Finpartition.ofFibers sliceMap
    have hP_meas : ∀ D ∈ P.parts, MeasurableSet D := by
      intro D hD; obtain ⟨a, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hD
      rw [show sliceMap ⁻¹' {sliceMap a} =
          {b : A | min (m b) (M + 1) = min (m a) (M + 1)} ∩
          ⋂ j : Fin M, if hj : j.val < m a then
            {b : A | j.val < m b ∧ (b, j.val) ∈ Subtype.val '' (partIdx Q ⟨(a, j.val), hj⟩).val}
          else {b : A | ¬(j.val < m b)} by
        ext b; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
          sliceMap, Prod.mk.injEq, Fin.ext_iff, funext_iff]
        refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
        by_cases hj : j.val < m a
        · simp only [hj, dite_true, mem_ofPred_eq]
          by_cases hjb : j.val < m b
          · simp only [hjb, dite_true, true_and, Option.some.injEq, partIdx_eq_iff, mem_image]
            exact ⟨fun h ↦ ⟨⟨(b, j.val), hjb⟩, h, rfl⟩,
              fun ⟨q, hq, hEq⟩ ↦ (show q = ⟨(b, j.val), hjb⟩ from Subtype.ext hEq) ▸ hq⟩
          · simp [hjb]
        · simp only [hj, dite_false, mem_ofPred_eq]; by_cases hjb : j.val < m b <;> simp [hjb]]
      refine (measurableSet_eq_fun (hm_meas.min measurable_const) measurable_const).inter
        (.iInter fun j ↦ ?_)
      split_ifs with hj
      · exact (measurableSet_lt measurable_const hm_meas).inter
          ((measurable_id.prodMk measurable_const)
            (hval_emb.measurableSet_image.mpr (hQ _ (partIdx Q ⟨(a, j.val), hj⟩).property)))
      · exact (measurableSet_lt measurable_const hm_meas).compl
    let Ptop := Finpartition.ofFibers (topLbl m P)
    have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
      fun _ ↦ measurableSet_of_mem_topLbl hm_meas hP_meas
    have hPtopM_le_QM : Ptop.dynamicalRefinement FS M ≤ Q_M := by
      refine finpartition_le_of_same_part_u fun C hC p₁ hp₁ p₂ hp₂ B hB hp₁B ↦ ?_
      have hsame_lbl (s : ℕ) (hs : s < M) : topLbl m P (FS^[s] p₁) = topLbl m P (FS^[s] p₂) := by
        have hmem := same_part_of_mem_dynRef_u hC hp₁ hp₂ hs
          (Finpartition.mem_ofFibers_parts.mpr ⟨FS^[s] p₁, rfl⟩) (Set.mem_singleton _)
        exact (Set.mem_singleton_iff.mp hmem).symm
      have hcoarsen_eq : coarsenLabel Q (E M) p₁ = coarsenLabel Q (E M) p₂ := by
        have hcase (q₁ q₂ : S) (hle : m q₁.val.1 ≤ M)
            (hlbl : ∀ s < M, topLbl m P (FS^[s] q₁) = topLbl m P (FS^[s] q₂)) :
            coarsenLabel Q (E M) q₁ = coarsenLabel Q (E M) q₂ := by
          rcases q₁ with ⟨⟨a₁, j₁⟩, hq1_lt⟩; dsimp only at hle
          have hq1_lt' : j₁ < m a₁ := hq1_lt
          set t₀ := m a₁ - 1 - j₁
          have ht₀ : t₀ < M := by omega
          have hnot1 (k : ℕ) (hk : k < t₀) :
              (FS^[k] ⟨(a₁, j₁), hq1_lt⟩).val.2 + 1 ≠ m (FS^[k] ⟨(a₁, j₁), hq1_lt⟩).val.1 := by
            rw [skyMapSubU_iterate, skyscraperMap_climb_u R m (by omega)]; dsimp only; omega
          have htop1 : (FS^[t₀] ⟨(a₁, j₁), hq1_lt⟩).val = (a₁, m a₁ - 1) := by
            rw [skyMapSubU_iterate, skyscraperMap_climb_u R m (by omega)]
            exact Prod.ext rfl (by omega)
          have hnot2 (k : ℕ) (hk : k < t₀) : (FS^[k] q₂).val.2 + 1 ≠ m (FS^[k] q₂).val.1 :=
            fun h ↦ hnot1 k hk ((topLbl_eq_iff_isTop (hlbl k (hk.trans ht₀))).mpr h)
          have htop2_is : (FS^[t₀] q₂).val.2 + 1 = m (FS^[t₀] q₂).val.1 :=
            (topLbl_eq_iff_isTop (hlbl t₀ ht₀)).mp
              (by rw [htop1]; exact Nat.sub_add_cancel (hm_pos _))
          have hclimb2 := skyMapSubU_climb_of_not_top hm_pos q₂ t₀ hnot2
          have hEq_P : partIdx P a₁ = partIdx P q₂.val.1 := by
            have h1 := hlbl t₀ ht₀
            have htop1_is : (FS^[t₀] ⟨(a₁, j₁), hq1_lt⟩).val.2 + 1 =
                m (FS^[t₀] ⟨(a₁, j₁), hq1_lt⟩).val.1 := by
              rw [htop1]; exact Nat.sub_add_cancel (hm_pos _)
            simp only [topLbl, htop1_is, htop2_is, ite_true, Option.some.injEq] at h1
            rwa [htop1, hclimb2] at h1
          have hslice : sliceMap a₁ = sliceMap q₂.val.1 := by
            obtain ⟨a, ha⟩ := Finpartition.mem_ofFibers_parts.mp (partIdx P a₁).property
            have h1 : a₁ ∈ (partIdx P a₁).val := mem_partIdx P a₁
            have h2 : q₂.val.1 ∈ (partIdx P a₁).val := hEq_P ▸ mem_partIdx P q₂.val.1
            rw [← ha] at h1 h2
            exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
          have hm_eq : m a₁ = m q₂.val.1 := by
            have := congrArg (fun x ↦ x.1.val) hslice; dsimp [sliceMap] at this; omega
          have hj_eq : j₁ = q₂.val.2 := by rw [hclimb2] at htop2_is; dsimp only at htop2_is; omega
          have hq_eq : partIdx Q ⟨(a₁, j₁), hq1_lt⟩ = partIdx Q q₂ := by
            have hfn := congrFun (congrArg Prod.snd hslice) ⟨j₁, lt_of_lt_of_le hq1_lt' hle⟩
            dsimp [sliceMap] at hfn
            have hq2_lt : j₁ < m q₂.val.1 := hm_eq ▸ hq1_lt'
            simp only [hq1_lt', hq2_lt, dite_true, Option.some.injEq] at hfn
            rwa [show (⟨(q₂.val.1, j₁), hq2_lt⟩ : S) = q₂ from Subtype.ext (Prod.ext rfl hj_eq)]
              at hfn
          have hn1 : (⟨(a₁, j₁), hq1_lt⟩ : S) ∉ E M := not_lt.mpr hle
          have hn2 : q₂ ∉ E M := not_lt.mpr (hm_eq ▸ hle)
          simp [coarsenLabel, hn1, hn2, hq_eq]
        by_cases h1 : m p₁.val.1 ≤ M
        · exact hcase p₁ p₂ h1 hsame_lbl
        · by_cases h2 : m p₂.val.1 ≤ M
          · exact (hcase p₂ p₁ h2 fun s hs ↦ (hsame_lbl s hs).symm).symm
          · have hp1E : p₁ ∈ E M := not_le.mp h1; have hp2E : p₂ ∈ E M := not_le.mp h2
            simp [coarsenLabel, hp1E, hp2E]
      obtain ⟨q, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
      exact hcoarsen_eq.symm.trans hp₁B
    have hQM_le_Ptop :
        dynamicalPartitionEntropy FS μS Q_M ≤ dynamicalPartitionEntropy FS μS Ptop :=
      (dynamicalPartitionEntropy_mono_le_abr hFS_mp
        (fun _ ↦ Ptop.measurableSet_of_mem_dynamicalRefinement hPtop_meas hFS_meas M)
        hQM_meas hPtopM_le_QM).trans_eq
        (hFS_mp.dynamicalPartitionEntropy_dynamicalRefinement hPtop_meas hM1)
    suffices hPtop_le : dynamicalPartitionEntropy FS μS Ptop ≤
        2 * μS.real (E M) * Real.log 2 + c * (kolmogorovSinaiEntropy R ν).toReal by linarith
    have hq_bound (q : ℕ) : dynamicalPartitionEntropy FS μS Ptop ≤
        2 * μS.real (E M) * Real.log 2 +
          c * condPartitionEntropy ν P ((P.dynamicalRefinement R q).preimage R) := by
      let U : ℕ → Set A := fun r ↦ {a : A | r < retSum R m a q}
      have hret_meas : Measurable fun a ↦ retSum R m a q := by
        induction q with
        | zero => exact measurable_const
        | succ k ih => exact ih.add (hm_meas.comp (hR.measurable.iterate (k + 1)))
      have hU_meas (r : ℕ) : MeasurableSet (U r) := measurableSet_lt measurable_const hret_meas
      have hU_tend : Tendsto (fun r ↦ ν.real (U r)) atTop (𝓝 0) :=
        tendsto_measureReal_iInter_empty hU_meas (fun _ _ h _ ha ↦ lt_of_le_of_lt h ha)
          (by ext a; simp only [mem_iInter, U, mem_ofPred_eq, mem_empty_iff_false, iff_false,
                not_forall]; exact ⟨retSum R m a q, lt_irrefl _⟩)
      have hlim_r : Tendsto (fun r ↦ 2 * μS.real (E M) * Real.log 2 +
          c * (condPartitionEntropy ν P ((P.dynamicalRefinement R q).preimage R) +
            ν.real (U r) * Real.log (P.parts.card : ℝ))) atTop
          (𝓝 (2 * μS.real (E M) * Real.log 2 +
            c * condPartitionEntropy ν P ((P.dynamicalRefinement R q).preimage R))) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_const_nhds.add (hU_tend.mul_const _)))
      refine ge_of_tendsto hlim_r ((eventually_ge_atTop M).mono fun r hrM ↦ ?_)
      let Gr := (Ptop.dynamicalRefinement FS r).preimage FS
      let TopPart := Finpartition.splitPartition Set.univ TopS
      have hGr_meas : ∀ B ∈ Gr.parts, MeasurableSet B := fun _ ↦
        Finpartition.measurableSet_of_mem_preimage
          (fun _ ↦ Ptop.measurableSet_of_mem_dynamicalRefinement hPtop_meas hFS_meas r) hFS_meas
      have hGr_split : condPartitionEntropy μS Ptop Gr ≤
          condPartitionEntropy μS TopPart Gr + condPartitionEntropy μS Ptop (Gr ⊓ TopPart) := by
        have hanti : partitionEntropy μS (Ptop ⊓ Gr) ≤
            partitionEntropy μS (Ptop ⊓ (Gr ⊓ TopPart)) :=
          partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hPtop_meas
            (fun _ ↦ Finpartition.measurableSet_of_mem_inf hGr_meas
              fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition
                MeasurableSet.univ hTop_meas))
            (inf_le_inf_left Ptop inf_le_left)
        simp only [condPartitionEntropy_def]
        rw [show TopPart ⊓ Gr = Gr ⊓ TopPart by ac_rfl]
        linarith
      have hTop_err : condPartitionEntropy μS TopPart Gr ≤ 2 * μS.real (E M) * Real.log 2 := by
        have hBip_meas : ∀ W ∈ TopPart.parts, MeasurableSet W := fun _ ↦
          Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hTop_meas
        rw [condPartitionEntropy_eq_sum_fiber_abr hBip_meas hGr_meas]
        let bad := Gr.parts.filter fun B ↦ ¬(B ⊆ TopS ∨ Disjoint B TopS)
        have hsum_bad : ∑ B ∈ Gr.parts, μS.real B *
            ∑ W ∈ TopPart.parts, Real.negMulLog (μS.real (W ∩ B) / μS.real B) ≤
            ∑ B ∈ bad, μS.real B * Real.log 2 := by
          rw [show ∑ B ∈ Gr.parts, μS.real B * ∑ W ∈ TopPart.parts,
              Real.negMulLog (μS.real (W ∩ B) / μS.real B) =
              ∑ B ∈ bad, μS.real B * ∑ W ∈ TopPart.parts,
                Real.negMulLog (μS.real (W ∩ B) / μS.real B) by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hBnot ↦ ?_
            have hdich : B ⊆ TopS ∨ Disjoint B TopS := by
              by_contra h; exact hBnot (Finset.mem_filter.mpr ⟨hB, h⟩)
            by_cases hB0 : μS.real B = 0
            · simp [hB0]
            · rw [Finset.sum_eq_zero fun W hW ↦ ?_, mul_zero]
              rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase
                (Finpartition.parts_splitPartition Set.univ TopS ▸ hW)) with rfl | hW'
              · rw [Set.univ_inter]
                rcases hdich with hsub | hdisj
                · rw [Set.inter_eq_right.mpr hsub, div_self hB0, Real.negMulLog_one]
                · rw [Set.disjoint_iff_inter_eq_empty.mp hdisj.symm, measureReal_empty, zero_div,
                    Real.negMulLog_zero]
              · rw [Finset.mem_singleton.mp hW', ← Set.compl_eq_univ_sdiff]
                rcases hdich with hsub | hdisj
                · rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right hsub),
                    measureReal_empty, zero_div, Real.negMulLog_zero]
                · rw [Set.inter_eq_right.mpr (Set.subset_compl_iff_disjoint_left.mpr hdisj.symm),
                    div_self hB0, Real.negMulLog_one]]
          refine Finset.sum_le_sum fun B hB ↦ ?_
          have hle := fiber_entropy_le_log_card_u (μ := μS) hBip_meas
            (hGr_meas B (Finset.mem_filter.mp hB).1)
          have hcard2 : TopPart.parts.card ≤ 2 :=
            Finpartition.card_parts_splitPartition_le Set.univ TopS
          have hcard1 : 1 ≤ TopPart.parts.card := one_le_card_parts_u (μ := μS) _
          exact hle.trans (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast hcard1) (by exact_mod_cast hcard2))
            measureReal_nonneg)
        have hbad_sub : ∀ B ∈ bad, B ⊆ E M ∪ FS ⁻¹' (E M) := by
          intro B hB
          obtain ⟨hB_mem, hB_not⟩ := Finset.mem_filter.mp hB
          push Not at hB_not
          obtain ⟨p₁, hp₁B, hp₁_top⟩ := Set.not_disjoint_iff.mp hB_not.2
          obtain ⟨p₂, hp₂B, hp₂_not⟩ := Set.not_subset.mp hB_not.1
          have hcontra (q₁ q₂ : S) (hq₁ : q₁ ∈ B) (hq₂ : q₂ ∈ B) (h1top : q₁ ∈ TopS)
              (h2not : q₂ ∉ TopS) (hmin : min (m (R q₁.val.1)) (m q₂.val.1) ≤ M) : False := by
            rcases q₁ with ⟨⟨a₁, j₁⟩, hq1_lt⟩; rcases q₂ with ⟨⟨a₂, j₂⟩, hq2_lt⟩
            dsimp only at hmin hq1_lt hq2_lt
            have hsame (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ r) :
                topLbl m P (FS^[t] ⟨(a₁, j₁), hq1_lt⟩) =
                  topLbl m P (FS^[t] ⟨(a₂, j₂), hq2_lt⟩) :=
              topLbl_same_of_mem_Gr hm_pos hB_mem hq₁ hq₂ ht1 ht2
            have hq1_is : j₁ + 1 = m a₁ := h1top
            have hq2_lt' : j₂ + 1 < m a₂ := lt_of_le_of_ne (Nat.succ_le_of_lt hq2_lt) h2not
            set t₁ := m (R a₁)
            set t₂ := m a₂ - 1 - j₂
            have ht1_pos : 1 ≤ t₁ := hm_pos _
            have ht2_pos : 1 ≤ t₂ := by omega
            have hq1_hit (t : ℕ) (h1 : 1 ≤ t) (h2 : t < t₁) :
                (FS^[t] ⟨(a₁, j₁), hq1_lt⟩).val.2 + 1 ≠ m (FS^[t] ⟨(a₁, j₁), hq1_lt⟩).val.1 := by
              rw [skyMapSubU_iterate]; dsimp only
              rw [show (a₁, j₁) = (a₁, m a₁ - 1) from Prod.ext rfl (by omega),
                skyscraperMap_top_le_u R m hm_pos a₁ h1 h2.le]; dsimp only; omega
            have hq1_top : (FS^[t₁] ⟨(a₁, j₁), hq1_lt⟩).val = (R a₁, m (R a₁) - 1) := by
              rw [skyMapSubU_iterate]; dsimp only
              rw [show (a₁, j₁) = (a₁, m a₁ - 1) from Prod.ext rfl (by omega),
                skyscraperMap_top_le_u R m hm_pos a₁ ht1_pos le_rfl]
            have hq2_hit (t : ℕ) (h1 : 1 ≤ t) (h2 : t < t₂) :
                (FS^[t] ⟨(a₂, j₂), hq2_lt⟩).val.2 + 1 ≠ m (FS^[t] ⟨(a₂, j₂), hq2_lt⟩).val.1 := by
              rw [skyMapSubU_iterate, skyscraperMap_climb_u R m (by omega)]; dsimp only; omega
            have hq2_top : (FS^[t₂] ⟨(a₂, j₂), hq2_lt⟩).val = (a₂, m a₂ - 1) := by
              rw [skyMapSubU_iterate, skyscraperMap_climb_u R m (by omega)]
              exact Prod.ext rfl (by omega)
            have ht_eq : t₁ = t₂ := by
              rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
              · exfalso
                exact hq2_hit t₁ ht1_pos hlt
                  ((topLbl_eq_iff_isTop (hsame t₁ ht1_pos (by omega))).mp
                    (by rw [hq1_top]; exact Nat.sub_add_cancel (hm_pos _)))
              · exact heq
              · exfalso
                exact hq1_hit t₂ ht2_pos hgt
                  ((topLbl_eq_iff_isTop (hsame t₂ ht2_pos (by omega))).mpr
                    (by rw [hq2_top]; exact Nat.sub_add_cancel (hm_pos _)))
            have hEq_P : partIdx P (R a₁) = partIdx P a₂ := by
              have h1 := hsame t₁ ht1_pos (by omega)
              have ht1_is : (FS^[t₁] ⟨(a₁, j₁), hq1_lt⟩).val.2 + 1 =
                  m (FS^[t₁] ⟨(a₁, j₁), hq1_lt⟩).val.1 := by
                rw [hq1_top]; exact Nat.sub_add_cancel (hm_pos _)
              have ht2_is : (FS^[t₁] ⟨(a₂, j₂), hq2_lt⟩).val.2 + 1 =
                  m (FS^[t₁] ⟨(a₂, j₂), hq2_lt⟩).val.1 := by
                rw [ht_eq, hq2_top]; exact Nat.sub_add_cancel (hm_pos _)
              simp only [topLbl, ht1_is, ht2_is, ite_true, Option.some.injEq] at h1
              rwa [hq1_top, ht_eq, hq2_top] at h1
            have hslice : sliceMap (R a₁) = sliceMap a₂ := by
              obtain ⟨a, ha⟩ := Finpartition.mem_ofFibers_parts.mp (partIdx P (R a₁)).property
              have h1 : R a₁ ∈ (partIdx P (R a₁)).val := mem_partIdx P (R a₁)
              have h2 : a₂ ∈ (partIdx P (R a₁)).val := hEq_P ▸ mem_partIdx P a₂
              rw [← ha] at h1 h2
              exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
            have hmin_eq : min (m (R a₁)) (M + 1) = min (m a₂) (M + 1) :=
              congrArg (fun x ↦ x.1.val) hslice
            omega
          intro q hqB
          by_cases hq_top : q ∈ TopS
          · right; change M < m (FS q).val.1
            rw [show (FS q).val.1 = R q.val.1 by
              have hq_is : q.val.2 + 1 = m q.val.1 := hq_top
              simp [FS, skyMapSubU, skyscraperMap_apply, hq_is]]
            by_contra hle
            exact hcontra q p₂ hqB hp₂B hq_top hp₂_not (le_trans (min_le_left _ _) (not_lt.mp hle))
          · left; change M < m q.val.1; by_contra hle
            exact hcontra p₁ q hp₁B hqB hp₁_top hq_top (le_trans (min_le_right _ _) (not_lt.mp hle))
        have hsum_bad_meas : ∑ B ∈ bad, μS.real B ≤ 2 * μS.real (E M) := by
          have hdisj : (bad : Set (Set S)).PairwiseDisjoint id := fun B₁ hB₁ B₂ hB₂ hne ↦
            Gr.disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne
          have hsum_eq : μS.real (⋃ B ∈ bad, B) = ∑ B ∈ bad, μS.real B :=
            measureReal_biUnion_finset hdisj fun B hB ↦ hGr_meas B (Finset.mem_filter.mp hB).1
          rw [← hsum_eq]
          exact ((measureReal_mono (Set.iUnion₂_subset hbad_sub)).trans
            (measureReal_union_le _ _)).trans_eq <| by
              simp only [Measure.real, hFS_mp.measure_preimage (hE_meas M).nullMeasurableSet]; ring
        exact hsum_bad.trans <| by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsum_bad_meas (Real.log_nonneg (by norm_num))
      have hGrι_le :
          Gr.preimage ι ≤ coarsenPart ((P.dynamicalRefinement R q).preimage R) (U r) := by
        refine finpartition_le_of_same_part_u fun D hD a₁ ha₁ a₂ ha₂ W hW ha₁W ↦ ?_
        obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
        have hret_same (b₁ b₂ : A) (hb₁ : ι b₁ ∈ B) (hb₂ : ι b₂ ∈ B) :
            ∀ k, retSum R m b₁ k ≤ r → retSum R m b₁ k = retSum R m b₂ k ∧
              ∀ j, 1 ≤ j → j ≤ k → partIdx P (R^[j] b₁) = partIdx P (R^[j] b₂) := fun k ↦ by
          induction k with
          | zero => intro _; exact ⟨rfl, fun _ h1 h2 ↦ by omega⟩
          | succ k ih =>
            intro hk_le
            have hprev_lt : retSum R m b₁ k < retSum R m b₁ (k + 1) := by
              simp only [retSum]; have := hm_pos (R^[k + 1] b₁); omega
            obtain ⟨hEq_k, hP_k⟩ := ih (hprev_lt.le.trans hk_le)
            have hlbl (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ r) :
                topLbl m P (FS^[t] (ι b₁)) = topLbl m P (FS^[t] (ι b₂)) :=
              topLbl_same_of_mem_Gr hm_pos hB hb₁ hb₂ h1 h2
            have htop_at (a : A) (j : ℕ) : (FS^[retSum R m a j] (ι a)).val =
                (R^[j] a, m (R^[j] a) - 1) := by
              rw [skyMapSubU_iterate]; exact skyscraperMap_retSum R m hm_pos a j
            have hbet (a : A) (t : ℕ) (h1 : retSum R m a k < t) (h2 : t < retSum R m a (k + 1)) :
                (FS^[t] (ι a)).val.2 + 1 ≠ m (FS^[t] (ι a)).val.1 := by
              rw [skyMapSubU_iterate]
              exact (skyscraperMap_between_retSum R m hm_pos a k h1 h2).ne
            have hEq_succ : retSum R m b₁ (k + 1) = retSum R m b₂ (k + 1) := by
              rcases lt_trichotomy (retSum R m b₁ (k + 1)) (retSum R m b₂ (k + 1)) with
                  hlt | heq | hgt
              · exfalso; set t := retSum R m b₁ (k + 1)
                exact hbet b₂ t (hEq_k ▸ hprev_lt) hlt
                  ((topLbl_eq_iff_isTop (hlbl t (by omega) hk_le)).mp
                    (by rw [htop_at b₁ (k + 1)]; exact Nat.sub_add_cancel (hm_pos _)))
              · exact heq
              · exfalso; set t := retSum R m b₂ (k + 1)
                have ht_gt : retSum R m b₁ k < t := by
                  rw [hEq_k]; dsimp only [t, retSum]; have := hm_pos (R^[k + 1] b₂); omega
                exact hbet b₁ t ht_gt hgt
                  ((topLbl_eq_iff_isTop (hlbl t (by omega) (hgt.le.trans hk_le))).mpr
                    (by rw [htop_at b₂ (k + 1)]; exact Nat.sub_add_cancel (hm_pos _)))
            have hP_succ : partIdx P (R^[k + 1] b₁) = partIdx P (R^[k + 1] b₂) := by
              set t := retSum R m b₁ (k + 1); have h1 := hlbl t (by omega) hk_le
              have ht1 : (FS^[t] (ι b₁)).val.2 + 1 = m (FS^[t] (ι b₁)).val.1 := by
                rw [htop_at b₁ (k + 1)]; exact Nat.sub_add_cancel (hm_pos _)
              have ht2 : (FS^[t] (ι b₂)).val.2 + 1 = m (FS^[t] (ι b₂)).val.1 := by
                rw [hEq_succ, htop_at b₂ (k + 1)]; exact Nat.sub_add_cancel (hm_pos _)
              simp only [topLbl, ht1, ht2, ite_true, Option.some.injEq] at h1
              rwa [htop_at b₁ (k + 1), hEq_succ, htop_at b₂ (k + 1)] at h1
            refine ⟨hEq_succ, fun j hj1 hjk ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjk) with hlt | rfl
            · exact hP_k j hj1 (Nat.lt_succ_iff.mp hlt)
            · exact hP_succ
        have hcoarsen : coarsenLabel ((P.dynamicalRefinement R q).preimage R) (U r) a₁ =
            coarsenLabel ((P.dynamicalRefinement R q).preimage R) (U r) a₂ := by
          by_cases h1 : a₁ ∈ U r
          · have h2 : a₂ ∈ U r := by
              by_contra h2n; have h2le : retSum R m a₂ q ≤ r := not_lt.mp h2n
              exact not_le.mpr h1 ((hret_same a₂ a₁ ha₂ ha₁ q h2le).1 ▸ h2le)
            simp [coarsenLabel, h1, h2]
          · have h1le : retSum R m a₁ q ≤ r := not_lt.mp h1
            obtain ⟨hEq_q, hP_q⟩ := hret_same a₁ a₂ ha₁ ha₂ q h1le
            have h2 : a₂ ∉ U r := not_lt.mpr (hEq_q ▸ h1le)
            simp only [coarsenLabel, h1, h2, ite_false, Option.some.injEq]
            rw [eq_comm, partIdx_eq_iff]
            obtain ⟨_, V, hV, hEqV⟩ := Finpartition.mem_parts_preimage_iff.mp
              (partIdx ((P.dynamicalRefinement R q).preimage R) a₁).property
            rw [← hEqV]; change R a₂ ∈ V
            have ha₁V : a₁ ∈ R ⁻¹' V :=
              hEqV.symm ▸ mem_partIdx ((P.dynamicalRefinement R q).preimage R) a₁
            refine same_dynRef_of_forall_u P R q (R a₁) (R a₂) (fun j hj E hE hja₁ ↦ ?_) hV ha₁V
            rw [← Function.iterate_succ_apply] at hja₁ ⊢
            exact (partIdx_eq_iff P _ ⟨E, hE⟩).mp
              ((hP_q (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)).symm.trans
                ((partIdx_eq_iff P _ _).mpr hja₁))
        obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hW
        exact hcoarsen.symm.trans ha₁W
      have hcond_P : condPartitionEntropy ν P (Gr.preimage ι) ≤
          condPartitionEntropy ν P ((P.dynamicalRefinement R q).preimage R) +
            ν.real (U r) * Real.log (P.parts.card : ℝ) :=
        (condPartitionEntropy_mono_right hP_meas
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hGr_meas hι_meas) hGrι_le).trans
          (condPartitionEntropy_le_coarsenPart_right hP_meas
            (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
              (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP_meas hR.measurable q)
              hR.measurable) (hU_meas r))
      calc dynamicalPartitionEntropy FS μS Ptop
          ≤ condPartitionEntropy μS Ptop Gr :=
            dynamicalPartitionEntropy_le_cond_dynRef hFS_mp hPtop_meas r
        _ ≤ condPartitionEntropy μS TopPart Gr +
              condPartitionEntropy μS Ptop (Gr ⊓ TopPart) := hGr_split
        _ ≤ 2 * μS.real (E M) * Real.log 2 + c * condPartitionEntropy ν P (Gr.preimage ι) := by
            rw [topPart_condEntropy_inter_top_eq hm_meas hm_pos hm_int hP_meas hGr_meas]
            exact add_le_add hTop_err le_rfl
        _ ≤ 2 * μS.real (E M) * Real.log 2 +
              c * (condPartitionEntropy ν P ((P.dynamicalRefinement R q).preimage R) +
                ν.real (U r) * Real.log (P.parts.card : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hcond_P hc_pos.le)
    exact (ge_of_tendsto (tendsto_const_nhds.add
        ((tendsto_condPartitionEntropy_dynamicalRefinement hR hP_meas).const_mul c))
        (Eventually.of_forall hq_bound)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR_le P hP_meas) hc_pos.le))
  · -- Lower bound: c * h_ν(R) ≤ h_{μS}(FS)
    rw [kolmogorovSinaiEntropy_def, ENNReal.mul_iSup]; refine iSup_le fun P₀ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun hP₀ ↦ ?_; rw [← ENNReal.ofReal_mul hc_pos.le]
    let fLvl : ℕ → ℝ := fun k ↦ Real.negMulLog (ν.real {a : A | m a = k})
    have hsumm : Summable fLvl := summable_negMulLog_level hm_meas hm_int
    let err : ℕ → ℝ := fun M ↦ Real.negMulLog (ν.real {a : A | m a < M}) +
      (∑' k : ℕ, fLvl (M + k)) + 2 * Real.sqrt (ν.real {a : A | M ≤ m a})
    have htail_ge_tend : Tendsto (fun M ↦ ν.real {a : A | M ≤ m a}) atTop (𝓝 0) :=
      tendsto_measureReal_iInter_empty (fun M ↦ measurableSet_le measurable_const hm_meas)
        (fun _ _ h _ ha ↦ h.trans ha)
        (by ext a; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false,
              not_forall]; exact ⟨m a + 1, by omega⟩)
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun M ↦ Real.negMulLog (ν.real {a : A | m a < M})) atTop (𝓝 0) := by
        simp_rw [show ∀ M, ν.real {a : A | m a < M} = 1 - ν.real {a : A | M ≤ m a} from fun M ↦ by
          rw [show {a : A | m a < M} = {a : A | M ≤ m a}ᶜ by ext a; simp [not_le],
            probReal_compl_eq_one_sub (measurableSet_le measurable_const hm_meas)]]
        rw [← Real.negMulLog_one]
        exact Real.continuous_negMulLog.continuousAt.tendsto.comp
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htail_ge_tend)
      have h2 : Tendsto (fun M ↦ ∑' k : ℕ, fLvl (M + k)) atTop (𝓝 0) := by
        simp_rw [show ∀ M, (∑' k : ℕ, fLvl (M + k)) =
            (∑' k : ℕ, fLvl k) - ∑ k ∈ Finset.range M, fLvl k from fun M ↦ by
          have := hsumm.sum_add_tsum_nat_add M; simp_rw [add_comm _ M] at this; linarith]
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, fLvl k)).sub
          hsumm.hasSum.tendsto_sum_nat
      simpa using (h1.add h2).add
        (by simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp htail_ge_tend).const_mul 2)
    have hlim : Tendsto (fun M ↦ ENNReal.ofReal (c * (dynamicalPartitionEntropy R ν P₀ - err M)))
        atTop (𝓝 (ENNReal.ofReal (c * dynamicalPartitionEntropy R ν P₀))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
        simpa using (tendsto_const_nhds.sub herr_tend).const_mul c
    refine le_of_tendsto hlim ((eventually_ge_atTop 1).mono fun M hM1 ↦ ?_)
    let hMapM : A → Fin (M + 1) := fun a ↦ ⟨min (m a) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
    let P := P₀ ⊓ Finpartition.ofFibers hMapM
    have hMapM_meas : ∀ D ∈ (Finpartition.ofFibers hMapM).parts, MeasurableSet D := by
      intro D hD; obtain ⟨a, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hD
      rw [show hMapM ⁻¹' {hMapM a} = {b : A | min (m b) M = min (m a) M} by
        ext b; simp [hMapM, Fin.ext_iff]]
      exact measurableSet_eq_fun (hm_meas.min measurable_const) measurable_const
    have hP_meas : ∀ E ∈ P.parts, MeasurableSet E := fun _ ↦
      Finpartition.measurableSet_of_mem_inf hP₀ hMapM_meas
    let Ptop := Finpartition.ofFibers (topLbl m P)
    have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C := fun _ ↦
      measurableSet_of_mem_topLbl hm_meas hP_meas
    suffices hreal : c * (dynamicalPartitionEntropy R ν P₀ - err M) ≤
        dynamicalPartitionEntropy FS μS Ptop by
      refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
      rw [kolmogorovSinaiEntropy_def]; exact le_iSup₂_of_le Ptop hPtop_meas le_rfl
    refine ge_of_tendsto (tendsto_condPartitionEntropy_dynamicalRefinement hFS_mp hPtop_meas)
      ((eventually_ge_atTop M).mono fun r hrM ↦ ?_)
    let Gr := (Ptop.dynamicalRefinement FS r).preimage FS
    have hGr_meas : ∀ B ∈ Gr.parts, MeasurableSet B := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ Ptop.measurableSet_of_mem_dynamicalRefinement hPtop_meas hFS_meas r) hFS_meas
    let tailMap : A → Fin (r + 2) := fun a ↦
      if M ≤ m a then ⟨min (m a) (r + 1), by omega⟩ else 0
    let B := Finpartition.ofFibers tailMap
    have hB_meas : ∀ C ∈ B.parts, MeasurableSet C := by
      intro C hC; obtain ⟨a, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
      by_cases ha : M ≤ m a
      · rw [show tailMap ⁻¹' {tailMap a} =
            {b : A | M ≤ m b ∧ min (m b) (r + 1) = min (m a) (r + 1)} by
          ext b; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, tailMap, ha, ite_true]
          by_cases hb : M ≤ m b
          · simp [hb, Fin.ext_iff]
          · simp only [hb, ite_false, Fin.ext_iff, Fin.val_zero]; omega]
        exact (measurableSet_le measurable_const hm_meas).inter
          (measurableSet_eq_fun (hm_meas.min measurable_const) measurable_const)
      · rw [show tailMap ⁻¹' {tailMap a} = {b : A | m b < M} by
          ext b; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, tailMap, ha, ite_false]
          by_cases hb : M ≤ m b
          · simp only [hb, ite_true, Fin.ext_iff, Fin.val_zero]; omega
          · simp [hb, not_le.mp hb]]
        exact measurableSet_lt hm_meas measurable_const
    have hB_ent : partitionEntropy ν B ≤ err M := by
      rw [partitionEntropy_ofFibers_eq]
      have hsplit : ∑ j : Fin (r + 2), Real.negMulLog (ν.real (tailMap ⁻¹' {j})) =
          Real.negMulLog (ν.real (tailMap ⁻¹' {0})) +
          Real.negMulLog (ν.real (tailMap ⁻¹' {Fin.last (r + 1)})) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) ↦ 0 < j.val ∧ j.val < r + 1),
            Real.negMulLog (ν.real (tailMap ⁻¹' {j})) := by
        have hdisj : Finset.univ = insert (0 : Fin (r + 2))
            (insert (Fin.last (r + 1)) (Finset.univ.filter fun j : Fin (r + 2) ↦
              0 < j.val ∧ j.val < r + 1)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
        conv_lhs => rw [hdisj]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp), add_assoc,
          add_comm (Real.negMulLog (ν.real (tailMap ⁻¹' {Fin.last (r + 1)}))), ← add_assoc]
      have h0_eq : tailMap ⁻¹' {(0 : Fin (r + 2))} = {a : A | m a < M} := by
        ext a; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, tailMap]
        by_cases ha : M ≤ m a
        · simp only [ha, ite_true, Fin.ext_iff, Fin.val_zero]; omega
        · simp [ha, not_le.mp ha]
      have hlast_le : Real.negMulLog (ν.real (tailMap ⁻¹' {Fin.last (r + 1)})) ≤
          2 * Real.sqrt (ν.real {a : A | M ≤ m a}) := by
        refine (negMulLog_le_two_sqrt measureReal_nonneg).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (measureReal_mono fun a ha ↦ ?_))
            (by norm_num))
        simp only [mem_preimage, mem_singleton_iff, tailMap] at ha
        by_contra hnot; have hnot' : ¬(M ≤ m a) := hnot; simp [hnot', Fin.ext_iff] at ha
      have hmid_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) ↦ 0 < j.val ∧ j.val < r + 1),
          Real.negMulLog (ν.real (tailMap ⁻¹' {j})) ≤ ∑' k : ℕ, fLvl (M + k) := by
        have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) ↦ 0 < j.val ∧ j.val < r + 1),
            Real.negMulLog (ν.real (tailMap ⁻¹' {j})) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) ↦ M ≤ j.val ∧ j.val < r + 1),
              Real.negMulLog (ν.real (tailMap ⁻¹' {j})) := by
          symm; refine Finset.sum_subset (fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, this.2⟩) fun j hj hjnot ↦ ?_
          have h1 := (Finset.mem_filter.mp hj).2
          have hltM : j.val < M := by
            by_contra hge
            exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge, h1.2⟩)
          rw [show tailMap ⁻¹' {j} = ∅ by
            ext a; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
              tailMap]
            by_cases ha : M ≤ m a
            · simp only [ha, ite_true, Fin.ext_iff]; omega
            · simp only [ha, ite_false, Fin.ext_iff, Fin.val_zero]; omega,
            measureReal_empty, Real.negMulLog_zero]
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) ↦ M ≤ j.val ∧ j.val < r + 1),
            Real.negMulLog (ν.real (tailMap ⁻¹' {j})) =
            ∑ k ∈ Finset.range (r + 1 - M), fLvl (M + k) := by
          refine Finset.sum_bij (fun j _ ↦ j.val - M)
            (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
            (fun j₁ hj₁ j₂ hj₂ hEq ↦ Fin.ext (by
              have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
            (fun k hk ↦ ⟨⟨M + k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp hk; dsimp only; omega⟩, by dsimp only; omega⟩)
            fun j hj ↦ congrArg (fun S ↦ Real.negMulLog (ν.real S)) <| by
              have h1 := (Finset.mem_filter.mp hj).2
              ext a; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, tailMap]
              by_cases ha : M ≤ m a
              · simp only [ha, ite_true, Fin.ext_iff]; omega
              · simp only [ha, ite_false, Fin.ext_iff, Fin.val_zero]; omega
        rw [hsub, hbij]
        exact Summable.sum_le_tsum (Finset.range (r + 1 - M)) (fun k _ ↦
            Real.negMulLog_nonneg measureReal_nonneg
              ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
          (((summable_nat_add_iff M).mpr hsumm).congr fun k ↦ by rw [add_comm])
      rw [hsplit, h0_eq]; dsimp only [err]; linarith
    have hPB_le_Grι : ((P ⊓ B).dynamicalRefinement R r).preimage R ≤ Gr.preimage ι := by
      refine finpartition_le_of_same_part_u fun C hC a₁ ha₁ a₂ ha₂ D hD ha₁D ↦ ?_
      obtain ⟨_, C₀, hC₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
      obtain ⟨_, G₀, hG₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
      have hsame_PB (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ r) :
          partIdx P (R^[k] a₁) = partIdx P (R^[k] a₂) ∧
          min (m (R^[k] a₁)) (r + 1) = min (m (R^[k] a₂)) (r + 1) := by
        have hmem_PB := same_part_of_mem_dynRef_u hC₀ ha₁ ha₂ (j := k - 1) (by omega)
          (partIdx (P ⊓ B) (R^[k - 1] (R a₁))).property (mem_partIdx (P ⊓ B) _)
        have hiter (a : A) : R^[k - 1] (R a) = R^[k] a := by
          rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
        rw [hiter a₁, hiter a₂] at hmem_PB
        obtain ⟨W₁, hW₁, hsub₁⟩ := (inf_le_left : P ⊓ B ≤ P) (partIdx (P ⊓ B) (R^[k] a₁)).property
        have hP_eq : partIdx P (R^[k] a₁) = partIdx P (R^[k] a₂) :=
          ((partIdx_eq_iff P _ ⟨W₁, hW₁⟩).mpr (hsub₁ (mem_partIdx (P ⊓ B) _))).trans
            ((partIdx_eq_iff P _ ⟨W₁, hW₁⟩).mpr (hsub₁ hmem_PB)).symm
        obtain ⟨W₂, hW₂, hsub₂⟩ := (inf_le_right : P ⊓ B ≤ B) (partIdx (P ⊓ B) (R^[k] a₁)).property
        obtain ⟨aB, haB⟩ := Finpartition.mem_ofFibers_parts.mp hW₂
        have htail_eq : tailMap (R^[k] a₁) = tailMap (R^[k] a₂) := by
          have h1 : R^[k] a₁ ∈ W₂ := hsub₂ (mem_partIdx (P ⊓ B) _)
          have h2 : R^[k] a₂ ∈ W₂ := hsub₂ hmem_PB
          rw [← haB] at h1 h2
          exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
        obtain ⟨W₃, hW₃, hsub₃⟩ := (inf_le_right : P ≤ Finpartition.ofFibers hMapM)
          (partIdx P (R^[k] a₁)).property
        obtain ⟨aM, haM⟩ := Finpartition.mem_ofFibers_parts.mp hW₃
        have hM_eq : hMapM (R^[k] a₁) = hMapM (R^[k] a₂) := by
          have h1 : R^[k] a₁ ∈ W₃ := hsub₃ (mem_partIdx P _)
          have h2 : R^[k] a₂ ∈ W₃ := hsub₃ (hP_eq ▸ mem_partIdx P _)
          rw [← haM] at h1 h2
          exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
        refine ⟨hP_eq, ?_⟩
        have hM' : min (m (R^[k] a₁)) M = min (m (R^[k] a₂)) M := congrArg Fin.val hM_eq
        by_cases hlt : m (R^[k] a₁) < M
        · omega
        · have hge1 : M ≤ m (R^[k] a₁) := not_lt.mp hlt
          have hge2 : M ≤ m (R^[k] a₂) := by omega
          have htail' := congrArg Fin.val htail_eq
          simp only [tailMap, hge1, hge2, ite_true] at htail'; exact htail'
      have hret_eq_gen (b₁ b₂ : A)
          (hmin_all : ∀ k, 1 ≤ k → k ≤ r →
            min (m (R^[k] b₁)) (r + 1) = min (m (R^[k] b₂)) (r + 1)) :
          ∀ k, retSum R m b₁ k ≤ r → retSum R m b₁ k = retSum R m b₂ k := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hle
          have hprev : retSum R m b₁ k ≤ r := by simp only [retSum] at hle; omega
          have hk_le : k + 1 ≤ r := (retSum_ge hm_pos b₁ (k + 1)).trans hle
          have hm_le : m (R^[k + 1] b₁) ≤ r := by simp only [retSum] at hle; omega
          have hmin := hmin_all (k + 1) (Nat.succ_pos k) hk_le
          simp only [retSum]; rw [ih hprev]; omega
      have htop_find (a : A) {t : ℕ} (ht1 : 1 ≤ t)
          (htop : (FS^[t] (ι a)).val.2 + 1 = m (FS^[t] (ι a)).val.1) :
          ∃ k, 1 ≤ k ∧ k ≤ t ∧ retSum R m a k = t := by
        have haux : ∀ n, t < retSum R m a n → ∃ k, k < n ∧ retSum R m a k = t := by
          intro n; induction n with
          | zero => intro h; simp [retSum] at h
          | succ n ih =>
            intro hlt
            rcases lt_trichotomy t (retSum R m a n) with h1 | h2 | h3
            · obtain ⟨k, hk, hEq⟩ := ih h1; exact ⟨k, Nat.lt_succ_of_lt hk, hEq⟩
            · exact ⟨n, Nat.lt_succ_self n, h2.symm⟩
            · exfalso
              have := skyscraperMap_between_retSum R m hm_pos a n h3 hlt
              rw [skyMapSubU_iterate] at htop; exact this.ne htop
        obtain ⟨k, _, hEq⟩ := haux (t + 1)
          (lt_of_lt_of_le (Nat.lt_succ_self t) (retSum_ge hm_pos a _))
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp [retSum] at hEq; omega
          · exact hpos
        exact ⟨k, hk1, (retSum_ge hm_pos a k).trans_eq hEq, hEq⟩
      obtain ⟨_, V, hV, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hG₀
      change FS (ι a₂) ∈ V
      refine same_dynRef_of_forall_u Ptop FS r (FS (ι a₁)) (FS (ι a₂)) (fun j hj E hE hj1 ↦ ?_)
        hV ha₁D
      have hiter (q : S) : FS^[j] (FS q) = FS^[j + 1] q := by rw [← Function.iterate_succ_apply]
      rw [hiter] at hj1 ⊢
      have hlbl_eq : topLbl m P (FS^[j + 1] (ι a₁)) = topLbl m P (FS^[j + 1] (ι a₂)) := by
        by_cases h1 : (FS^[j + 1] (ι a₁)).val.2 + 1 = m (FS^[j + 1] (ι a₁)).val.1
        · obtain ⟨k, hk1, hkt, hEq⟩ := htop_find a₁ (show 1 ≤ j + 1 by omega) h1
          have hEq2 := hret_eq_gen a₁ a₂ (fun k' h1' h2' ↦ (hsame_PB k' h1' h2').2) k
            (hEq.le.trans (Nat.succ_le_of_lt hj))
          have hf1 : (FS^[j + 1] (ι a₁)).val = (R^[k] a₁, m (R^[k] a₁) - 1) := by
            rw [← hEq, skyMapSubU_iterate]; exact skyscraperMap_retSum R m hm_pos a₁ k
          have hf2 : (FS^[j + 1] (ι a₂)).val = (R^[k] a₂, m (R^[k] a₂) - 1) := by
            rw [← hEq, hEq2, skyMapSubU_iterate]; exact skyscraperMap_retSum R m hm_pos a₂ k
          have h2 : (FS^[j + 1] (ι a₂)).val.2 + 1 = m (FS^[j + 1] (ι a₂)).val.1 := by
            rw [hf2]; exact Nat.sub_add_cancel (hm_pos _)
          simp only [topLbl, h1, h2, ite_true, Option.some.injEq]
          rw [hf1, hf2]; exact (hsame_PB k hk1 (hkt.trans (Nat.succ_le_of_lt hj))).1
        · have h2 : ¬((FS^[j + 1] (ι a₂)).val.2 + 1 = m (FS^[j + 1] (ι a₂)).val.1) := by
            intro h2'; obtain ⟨k, _, _, hEq⟩ := htop_find a₂ (show 1 ≤ j + 1 by omega) h2'
            have hEq1 := hret_eq_gen a₂ a₁ (fun k' h1' h2' ↦ (hsame_PB k' h1' h2').2.symm) k
              (hEq.le.trans (Nat.succ_le_of_lt hj))
            apply h1; rw [← hEq, hEq1, skyMapSubU_iterate]
            dsimp only [ι, topInclU]; rw [skyscraperMap_retSum R m hm_pos a₁ k]
            exact Nat.sub_add_cancel (hm_pos _)
          simp only [topLbl, h1, h2, ite_false]
      obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
      exact hlbl_eq.symm.trans hj1
    let RPB := ((P ⊓ B).dynamicalRefinement R r).preimage R
    have hPB_meas : ∀ E ∈ (P ⊓ B).parts, MeasurableSet E :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf hP_meas hB_meas
    have hRPB_meas : ∀ E ∈ RPB.parts, MeasurableSet E := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ (P ⊓ B).measurableSet_of_mem_dynamicalRefinement hPB_meas hR.measurable r)
        hR.measurable
    have hchain : condPartitionEntropy ν (P ⊓ B) RPB =
        condPartitionEntropy ν P RPB + condPartitionEntropy ν B (P ⊓ RPB) := by
      simp only [condPartitionEntropy_def]
      rw [show (P ⊓ B) ⊓ RPB = B ⊓ (P ⊓ RPB) by ac_rfl]; ring
    have hcond_B : condPartitionEntropy ν B (P ⊓ RPB) ≤ err M :=
      (condPartitionEntropy_le_partitionEntropy hB_meas
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP_meas hRPB_meas)).trans hB_ent
    have hdyn_PB : dynamicalPartitionEntropy R ν P₀ ≤ condPartitionEntropy ν (P ⊓ B) RPB :=
      (dynamicalPartitionEntropy_mono_le_abr hR hPB_meas hP₀ (inf_le_left.trans inf_le_left)).trans
        (dynamicalPartitionEntropy_le_cond_dynRef hR hPB_meas r)
    have hcond_P : dynamicalPartitionEntropy R ν P₀ - err M ≤
        condPartitionEntropy ν P (Gr.preimage ι) :=
      (by linarith : dynamicalPartitionEntropy R ν P₀ - err M ≤
        condPartitionEntropy ν P RPB).trans
        (condPartitionEntropy_mono_right hP_meas hRPB_meas hPB_le_Grι)
    exact ((mul_le_mul_of_nonneg_left hcond_P hc_pos.le).trans_eq
      (topPart_condEntropy_inter_top_eq hm_meas hm_pos hm_int hP_meas hGr_meas).symm).trans
      (condPartitionEntropy_mono_right hPtop_meas
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hGr_meas
          fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hTop_meas)
        inf_le_left)

end UnboundedSkyscraper

end Dynamics
