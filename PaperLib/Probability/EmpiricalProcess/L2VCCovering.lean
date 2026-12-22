module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.Shattering

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort

/-!
# Empirical $L^2$ VC Covering Numbers, Log-Free Discrepancy Bounds, and Interval-Union VC Dimension

Sample-size-free Dudley–Pollard $L^2(\hat{P}_x)$ covering number bounds for indicator classes of
Vapnik–Chervonenkis set families, log-free $\sqrt{d / |\kappa|}$ empirical Rademacher and expected
uniform discrepancy inequalities via continuous Dudley chaining, countable-discrete-space
arbitrary-class symmetrization without countability assumptions on the set family, and exact VC
dimension bounds and shattering sharpness for finite unions of order-connected sets and closed
intervals.

## Main declarations

- `ProbabilityTheory.HasVCDimLe.insert`, `ProbabilityTheory.HasVCDimLe.insert_empty`: stability of
  bounded Vapnik–Chervonenkis dimension under adjoining a single set ($d \mapsto d + 1$).
- `ProbabilityTheory.coveringNumber_toEmpiricalL2_indicatorClass_le_card_tupleTrace`,
  `ProbabilityTheory.HasVCDimLe.coveringNumber_toNat_toEmpiricalL2_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.coveringNumber_toEmpiricalL2_indicatorClass_le`: sample-size-free
  polynomial $L^2(\hat{P}_x)$ covering number bound $(16 e / \varepsilon^3)^d$ for VC indicator
  classes.
- `ProbabilityTheory.vcRademacherConst`, `ProbabilityTheory.vcDiscrepancyConst`,
  `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt_div`,
  `ProbabilityTheory.HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le_sqrt_div`,
  `ProbabilityTheory.HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_sqrt_div`:
  log-free $\sqrt{d / |\kappa|}$ VC Rademacher and expected uniform discrepancy inequalities.
- `ProbabilityTheory.discreteEmpiricalSupDiscrepancy`,
  `ProbabilityTheory.integral_discreteEmpiricalSupDiscrepancy_le_two_mul`,
  `ProbabilityTheory.HasVCDimLe.integral_discreteEmpiricalSupDiscrepancy_le_sqrt_div`:
  countable-discrete-space supremum discrepancy and arbitrary-class log-free VC expectation bound
  without countability hypotheses on $\mathcal{A}$.
- `ProbabilityTheory.ordConnectedUnionClass`, `ProbabilityTheory.closedIntervalUnionClass`,
  `ProbabilityTheory.hasVCDimLe_ordConnectedUnionClass`,
  `ProbabilityTheory.hasVCDimLe_closedIntervalUnionClass`,
  `ProbabilityTheory.shattersSet_closedIntervalUnionClass_fin`,
  `ProbabilityTheory.not_hasVCDimLe_closedIntervalUnionClass_fin`,
  `ProbabilityTheory.integral_discreteEmpiricalSupDiscrepancy_singleton_false_bool`,
  `ProbabilityTheory.exists_vcDim_zero_pos_discreteEmpiricalSupDiscrepancy`: VC dimension $2 \ell$
  and exact shattering sharpness for $\ell$-interval unions, together with $d = 0$ sharpness of the
  $1 \le d$ hypothesis in the log-free $\sqrt{d / |\kappa|}$ discrepancy bound.

## References

* Luc Devroye, Tommy Reddad, *Discrete minimax estimation with trees*, arXiv:1812.06063 (2018)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. VC Dimension Stability Under Set Insertion -/

section InsertStability

/-- Adjoining a single set $A_0 \subseteq \alpha$ increases bounded Vapnik–Chervonenkis dimension
by at most $1$: if `HasVCDimLe 𝒞 d`, then `HasVCDimLe (insert A₀ 𝒞) (d + 1)`. -/
theorem HasVCDimLe.insert {α : Type*} {𝒞 : Set (Set α)} (A₀ : Set α) {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) : HasVCDimLe (Set.insert A₀ 𝒞) (d + 1) := by
  classical
  rw [hasVCDimLe_iff]; intro S hS hshat
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S' : Finset α := S.erase a
  have hS'_card : S'.card = d + 1 := by rw [Finset.card_erase_of_mem ha, hS]; omega
  refine hasVCDimLe_iff.mp hvc S' hS'_card (shattersSet_iff.mpr fun T hT ↦ ?_)
  have ha_not_S' : a ∉ (S' : Set α) := by simp [S']
  have hS'_sub : (S' : Set α) ⊆ (S : Set α) := Finset.coe_subset.mpr (Finset.erase_subset a S)
  by_cases haA₀ : a ∈ A₀
  · obtain ⟨C, hC_mem, hSC⟩ := shattersSet_iff.mp hshat (hT.trans hS'_sub)
    have hC_ne : C ≠ A₀ := fun hEq ↦ ha_not_S' (hT (hSC ▸ ⟨Finset.mem_coe.mpr ha, hEq ▸ haA₀⟩))
    refine ⟨C, (Set.mem_insert_iff.mp hC_mem).resolve_left hC_ne, ?_⟩
    rw [show (S' : Set α) ∩ C = (S' : Set α) ∩ ((S : Set α) ∩ C) by
      rw [← Set.inter_assoc, Set.inter_eq_self_of_subset_left hS'_sub], hSC,
      Set.inter_eq_self_of_subset_right hT]
  · obtain ⟨C, hC_mem, hSC⟩ := shattersSet_iff.mp hshat
      (Set.insert_subset (Finset.mem_coe.mpr ha) (hT.trans hS'_sub))
    have hC_ne : C ≠ A₀ := fun hEq ↦ haA₀ (hEq ▸ (hSC.symm ▸ Set.mem_insert a T).2)
    refine ⟨C, (Set.mem_insert_iff.mp hC_mem).resolve_left hC_ne, ?_⟩
    ext y; simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hyS', hyC⟩
      have hy_in : y ∈ (S : Set α) ∩ C := ⟨hS'_sub hyS', hyC⟩
      rw [hSC] at hy_in
      exact (Set.mem_insert_iff.mp hy_in).resolve_left fun hya ↦ ha_not_S' (by rwa [← hya])
    · intro hyT
      have hy_in : y ∈ (S : Set α) ∩ C := hSC.symm ▸ Set.mem_insert_of_mem a hyT
      exact ⟨hT hyT, hy_in.2⟩

/-- Adjoining the empty set preserves bounded Vapnik–Chervonenkis dimension up to $d + 1$: if
`HasVCDimLe 𝒞 d`, then `HasVCDimLe (insert ∅ 𝒞) (d + 1)`. -/
theorem HasVCDimLe.insert_empty {α : Type*} {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) : HasVCDimLe (Set.insert ∅ 𝒞) (d + 1) :=
  hvc.insert ∅

end InsertStability

/-! ### 2. Dudley–Pollard Empirical $L^2(\hat{P}_x)$ VC Covering Number Bounds -/

section L2VCCovering
variable {α κ : Type*}

private lemma empiricalL2Dist_sq_indicator [Fintype κ] [DecidableEq κ] (x : κ → α)
    {C₁ C₂ : Set α} {s₁ s₂ : Finset κ} (hs₁ : ∀ i, i ∈ s₁ ↔ x i ∈ C₁)
    (hs₂ : ∀ i, i ∈ s₂ ↔ x i ∈ C₂) :
    empiricalL2Dist x (C₁.indicator (1 : α → ℝ)) (C₂.indicator (1 : α → ℝ)) ^ 2 =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((symmDiff s₁ s₂).card : ℝ) := by
  rw [empiricalL2Dist_sq, empiricalExpectation_def]; congr 1
  have hterm : ∀ i : κ,
      (C₁.indicator (1 : α → ℝ) (x i) - C₂.indicator (1 : α → ℝ) (x i)) ^ 2 =
        if i ∈ symmDiff s₁ s₂ then 1 else 0 := fun i ↦ by
    simp only [Finset.mem_symmDiff]
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂
    · simp [h1, h2, (hs₁ i).mp h1, (hs₂ i).mp h2]
    · simp [h1, h2, (hs₁ i).mp h1, (hs₂ i).not.mp h2]
    · simp [h1, h2, (hs₁ i).not.mp h1, (hs₂ i).mp h2]
    · simp [h1, h2, (hs₁ i).not.mp h1, (hs₂ i).not.mp h2]
  simp_rw [hterm, Finset.sum_boole]; simp

private lemma coveringNumber_toEmpiricalL2_indicatorClass_le_of_trace_cover [Fintype κ]
    [DecidableEq κ] {𝒞 : Set (Set α)} (x : κ → α) (ε : ℝ≥0) {S : Finset (Finset κ)}
    (hST : S ⊆ tupleTrace 𝒞 x)
    (hcov : ∀ t ∈ tupleTrace 𝒞 x, ∃ s ∈ S,
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((symmDiff t s).card : ℝ) ≤ (ε : ℝ) ^ 2) :
    Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞) ≤ (S.card : ℕ∞) := by
  classical
  let rep : {s // s ∈ tupleTrace 𝒞 x} → Set α := fun s ↦ (mem_tupleTrace_iff.mp s.property).choose
  have hrep_mem : ∀ s, rep s ∈ 𝒞 := fun s ↦ (mem_tupleTrace_iff.mp s.property).choose_spec.1
  have hrep_iff : ∀ s i, i ∈ s.val ↔ x i ∈ rep s :=
    fun s ↦ (mem_tupleTrace_iff.mp s.property).choose_spec.2
  let N_fin : Finset (EmpiricalL2 x) :=
    S.attach.image fun s ↦ toEmpiricalL2 x ((rep ⟨s.val, hST s.property⟩).indicator (1 : α → ℝ))
  have hN_sub : (N_fin : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' indicatorClass 𝒞 := fun w hw ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact Set.mem_image_of_mem _ (indicator_mem_indicatorClass (hrep_mem _))
  have hN_cov : Metric.IsCover ε (toEmpiricalL2 x '' indicatorClass 𝒞)
      (N_fin : Set (EmpiricalL2 x)) := by
    refine Metric.IsCover.of_subset_iUnion_closedBall fun u hu ↦ ?_
    obtain ⟨_, hf, rfl⟩ := hu; obtain ⟨C, hC, rfl⟩ := mem_indicatorClass_iff.mp hf
    let t : Finset κ := Finset.univ.filter fun i : κ ↦ x i ∈ C
    obtain ⟨s, hsS, hsq⟩ := hcov t (filter_mem_tupleTrace hC x)
    let w : EmpiricalL2 x := toEmpiricalL2 x ((rep ⟨s, hST hsS⟩).indicator (1 : α → ℝ))
    have hw_mem : w ∈ (N_fin : Set (EmpiricalL2 x)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hsS⟩, Finset.mem_attach _ _, rfl⟩)
    have ht_iff : ∀ i : κ, i ∈ t ↔ x i ∈ C := fun i ↦
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
    have hdist_sq : dist (toEmpiricalL2 x (C.indicator (1 : α → ℝ))) w ^ 2 ≤ (ε : ℝ) ^ 2 := by
      rw [dist_toEmpiricalL2, empiricalL2Dist_sq_indicator x ht_iff (hrep_iff ⟨s, hST hsS⟩)]
      exact hsq
    have hdist : dist (toEmpiricalL2 x (C.indicator (1 : α → ℝ))) w ≤ (ε : ℝ) := by
      nlinarith [dist_nonneg (x := toEmpiricalL2 x (C.indicator (1 : α → ℝ))) (y := w),
        NNReal.coe_nonneg ε]
    exact Set.mem_iUnion₂.mpr ⟨w, hw_mem, Metric.mem_closedBall.mpr hdist⟩
  calc Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞)
    _ ≤ (N_fin : Set (EmpiricalL2 x)).encard := hN_cov.coveringNumber_le_encard hN_sub
    _ = (N_fin.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard N_fin
    _ ≤ (S.card : ℕ∞) := by exact_mod_cast Finset.card_image_le.trans_eq Finset.card_attach

/-- Empirical $L^2(\hat{P}_x)$ covering numbers of `indicatorClass 𝒞` never exceed the finite
sample trace cardinality `(tupleTrace 𝒞 x).card`. -/
theorem coveringNumber_toEmpiricalL2_indicatorClass_le_card_tupleTrace [Fintype κ]
    (𝒞 : Set (Set α)) (x : κ → α) (ε : ℝ≥0) :
    Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞) ≤
      ((tupleTrace 𝒞 x).card : ℕ∞) := by
  classical
  exact coveringNumber_toEmpiricalL2_indicatorClass_le_of_trace_cover x ε Subset.rfl fun t ht ↦
    ⟨t, ht, by simp [sq_nonneg (ε : ℝ)]⟩

/-- Empirical $L^2(\hat{P}_x)$ covering numbers of `indicatorClass 𝒞` are always finite. -/
theorem coveringNumber_toEmpiricalL2_indicatorClass_ne_top [Fintype κ]
    (𝒞 : Set (Set α)) (x : κ → α) (ε : ℝ≥0) :
    Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞) ≠ ⊤ :=
  ((coveringNumber_toEmpiricalL2_indicatorClass_le_card_tupleTrace 𝒞 x ε).trans_lt
    (ENat.natCast_lt_top _)).ne

private lemma exists_separated_trace_cover [Fintype κ] [DecidableEq κ] (𝒞 : Set (Set α))
    (x : κ → α) (ε : ℝ≥0) :
    ∃ S : Finset (Finset κ), S ⊆ tupleTrace 𝒞 x ∧
      (S : Set (Finset κ)).Pairwise
        (fun s₁ s₂ ↦ (ε : ℝ) ^ 2 < ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((symmDiff s₁ s₂).card : ℝ)) ∧
      Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞) ≤ (S.card : ℕ∞) := by
  classical
  let sepRel : Finset κ → Finset κ → Prop :=
    fun s₁ s₂ ↦ (ε : ℝ) ^ 2 < ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((symmDiff s₁ s₂).card : ℝ)
  let Sep : Finset (Finset (Finset κ)) :=
    (tupleTrace 𝒞 x).powerset.filter fun S ↦ (S : Set (Finset κ)).Pairwise sepRel
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Sep Finset.card ⟨∅, by simp [Sep]⟩
  have hST : S ⊆ tupleTrace 𝒞 x := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hSpair : (S : Set (Finset κ)).Pairwise sepRel := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hST, hSpair,
    coveringNumber_toEmpiricalL2_indicatorClass_le_of_trace_cover x ε hST fun t ht ↦ ?_⟩
  by_contra! hall
  have ht_not : t ∉ S := fun htS ↦ by
    have h0 := hall t htS; simp at h0; linarith [sq_nonneg (ε : ℝ)]
  have hins_mem : Insert.insert t S ∈ Sep := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset ht hST), by
      rw [Finset.coe_insert]
      exact Set.pairwise_insert.mpr
        ⟨hSpair, fun s hs _ ↦ ⟨hall s hs, by simpa [sepRel, symmDiff_comm] using hall s hs⟩⟩⟩
  have hcard_le := hS_max (Insert.insert t S) hins_mem
  rw [Finset.card_insert_of_notMem ht_not] at hcard_le; omega

private lemma card_bad_tuples_eq [Fintype κ] [DecidableEq κ] (D : Finset κ) (m : ℕ) :
    (Finset.univ.filter fun u : Fin m → κ ↦ ∀ j : Fin m, u j ∉ D).card =
      (Fintype.card κ - D.card) ^ m := by
  let A : Finset κ := Finset.univ \ D
  let emb : (Fin m → {i : κ // i ∈ A}) ↪ (Fin m → κ) :=
    ⟨fun v j ↦ (v j).val, fun v₁ v₂ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)⟩
  have heq : (Finset.univ.filter fun u : Fin m → κ ↦ ∀ j : Fin m, u j ∉ D) =
      (Finset.univ : Finset (Fin m → {i : κ // i ∈ A})).map emb := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hu ↦ ⟨fun j ↦ ⟨u j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu j⟩⟩, rfl⟩,
      fun ⟨v, hv⟩ j ↦ hv ▸ (Finset.mem_sdiff.mp (v j).property).2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  congr 1; simp [A, Finset.card_sdiff]

private lemma exists_separating_tuple_of_separated [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {S : Finset (Finset κ)} (hM₂ : 2 ≤ S.card) {δ : ℝ}
    (hsep : (S : Set (Finset κ)).Pairwise
      (fun s₁ s₂ ↦ δ ^ 2 < ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((symmDiff s₁ s₂).card : ℝ)))
    {m : ℕ} (hm_gt : 2 * Real.log (S.card : ℝ) < (m : ℝ) * δ ^ 2) :
    ∃ u : Fin m → κ, ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ∃ j : Fin m, u j ∈ symmDiff s₁ s₂ := by
  let Nκ : ℕ := Fintype.card κ
  have hNκ_pos : (0 : ℝ) < Nκ := mod_cast Fintype.card_pos (α := κ)
  let M : ℕ := S.card
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let Bad : Finset κ × Finset κ → Finset (Fin m → κ) :=
    fun p ↦ Finset.univ.filter fun u : Fin m → κ ↦ ∀ j : Fin m, u j ∉ symmDiff p.1 p.2
  have hoff_ne : S.offDiag.Nonempty := by
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    exact ⟨(s₁, s₂), Finset.mem_offDiag.mpr ⟨hs₁, hs₂, hne⟩⟩
  have hbad_lt : ∀ p ∈ S.offDiag, ((Bad p).card : ℝ) < (Nκ : ℝ) ^ m / (M : ℝ) ^ 2 := by
    intro p hp; obtain ⟨hs₁, hs₂, hne⟩ := Finset.mem_offDiag.mp hp
    let kp : ℕ := (symmDiff p.1 p.2).card
    have hkp_le : kp ≤ Nκ := (Finset.card_le_univ _).trans_eq Finset.card_univ
    have hkp_gt : δ ^ 2 < (kp : ℝ) / (Nκ : ℝ) := by rw [div_eq_inv_mul]; exact hsep hs₁ hs₂ hne
    rw [card_bad_tuples_eq, Nat.cast_pow, Nat.cast_sub hkp_le,
      show ((Nκ : ℝ) - (kp : ℝ)) ^ m = (Nκ : ℝ) ^ m * (1 - (kp : ℝ) / (Nκ : ℝ)) ^ m by
        rw [← mul_pow]; congr 1; field_simp [hNκ_pos.ne']]
    have hbase_nn : 0 ≤ 1 - (kp : ℝ) / (Nκ : ℝ) := by
      have : (kp : ℝ) / (Nκ : ℝ) ≤ 1 := (div_le_one hNκ_pos).mpr (by exact_mod_cast hkp_le)
      linarith
    have hbase_le : 1 - (kp : ℝ) / (Nκ : ℝ) ≤ 1 - δ ^ 2 := by linarith
    have hexp_one : 1 - δ ^ 2 ≤ Real.exp (-δ ^ 2) := by
      linarith [Real.add_one_le_exp (-δ ^ 2)]
    have hpow_le : (1 - (kp : ℝ) / (Nκ : ℝ)) ^ m ≤ (Real.exp (-δ ^ 2)) ^ m :=
      (pow_le_pow_left₀ hbase_nn hbase_le m).trans
        (pow_le_pow_left₀ (hbase_nn.trans hbase_le) hexp_one m)
    have hexp_lt : (Real.exp (-δ ^ 2)) ^ m < ((M : ℝ) ^ 2)⁻¹ := by
      rw [← exp_natCast_mul, show (m : ℝ) * -δ ^ 2 = -(m : ℝ) * δ ^ 2 by ring]
      have hlog_inv : -2 * Real.log (M : ℝ) = Real.log (((M : ℝ) ^ 2)⁻¹) := by
        rw [Real.log_inv, Real.log_pow]; ring
      have hlt := Real.exp_lt_exp.mpr
        (show -(m : ℝ) * δ ^ 2 < Real.log (((M : ℝ) ^ 2)⁻¹) by linarith)
      rwa [Real.exp_log (by positivity)] at hlt
    calc (Nκ : ℝ) ^ m * (1 - (kp : ℝ) / (Nκ : ℝ)) ^ m
      _ ≤ (Nκ : ℝ) ^ m * (Real.exp (-δ ^ 2)) ^ m :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ < (Nκ : ℝ) ^ m * ((M : ℝ) ^ 2)⁻¹ := mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = (Nκ : ℝ) ^ m / (M : ℝ) ^ 2 := (div_eq_mul_inv _ _).symm
  have hoff_card : (S.offDiag.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hsub : S.offDiag ⊆ S ×ˢ S := fun p hp ↦
      Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_product, sq])
  have hsum_lt : ((S.offDiag.biUnion Bad).card : ℝ) < (Nκ : ℝ) ^ m := calc
    ((S.offDiag.biUnion Bad).card : ℝ)
      ≤ ∑ p ∈ S.offDiag, ((Bad p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ < ∑ _p ∈ S.offDiag, (Nκ : ℝ) ^ m / (M : ℝ) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hoff_ne hbad_lt
    _ = (S.offDiag.card : ℝ) * ((Nκ : ℝ) ^ m / (M : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ 2 * ((Nκ : ℝ) ^ m / (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hoff_card (by positivity)
    _ = (Nκ : ℝ) ^ m := mul_div_cancel₀ _ (by positivity)
  have hcard_lt : (S.offDiag.biUnion Bad).card < (Finset.univ : Finset (Fin m → κ)).card := by
    have hlt_nat : (S.offDiag.biUnion Bad).card < Nκ ^ m := by exact_mod_cast hsum_lt
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nκ] using hlt_nat
  have hex : ∃ u : Fin m → κ, u ∉ S.offDiag.biUnion Bad := by
    by_contra! hall; exact hcard_lt.not_ge (Finset.card_le_card fun u _ ↦ hall u)
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_⟩
  have hnot : u ∉ Bad (s₁, s₂) := fun hmem ↦
    hu (Finset.mem_biUnion.mpr ⟨(s₁, s₂), Finset.mem_offDiag.mpr ⟨hs₁, hs₂, hne⟩, hmem⟩)
  simpa [Bad] using hnot

private lemma rpow_inv_le_sixteen_mul_exp_div_cube {u₀ δ : ℝ} (hu₀ : 0 < u₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hbound : u₀ ≤ 2 * Real.exp 1 * Real.log u₀ / δ ^ 2 + Real.exp 1) :
    u₀ ≤ 16 * Real.exp 1 / δ ^ 3 := by
  let w : ℝ := δ ^ 2 * u₀ / (4 * Real.exp 1)
  let d2 : ℝ := 2 / δ
  have hw_pos : 0 < w := by positivity
  have hd2_pos : 0 < d2 := by positivity
  have hu₀_eq : u₀ = w * Real.exp 1 * d2 ^ 2 := by
    dsimp [w, d2]; field_simp [hδ₀.ne', (Real.exp_pos 1).ne']; ring
  have hlog_u₀ : Real.log u₀ = Real.log w + 1 + 2 * Real.log d2 := by
    conv_lhs => rw [hu₀_eq]
    rw [Real.log_mul (mul_pos hw_pos (Real.exp_pos 1)).ne' (pow_ne_zero 2 hd2_pos.ne'),
      Real.log_mul hw_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow, Nat.cast_ofNat]
  have hlw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
  have hl2 : Real.log d2 ≤ d2 - 1 := Real.log_le_sub_one_of_pos hd2_pos
  have hlog_le : Real.log u₀ ≤ w + 2 * d2 - 2 := by linarith
  have hδ2_le : Real.exp 1 ≤ 4 * Real.exp 1 / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ₀)]
    have hsq : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.exp_pos 1]
  let B : ℝ := 8 * Real.exp 1 / δ ^ 3
  have hstep : u₀ ≤ u₀ / 2 + B := calc
    u₀ ≤ 2 * Real.exp 1 * Real.log u₀ / δ ^ 2 + Real.exp 1 := hbound
    _ = (2 * Real.exp 1 / δ ^ 2) * Real.log u₀ + Real.exp 1 := by ring
    _ ≤ (2 * Real.exp 1 / δ ^ 2) * (w + 2 * d2 - 2) + Real.exp 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hlog_le (by positivity)) _
    _ = u₀ / 2 + B - 4 * Real.exp 1 / δ ^ 2 + Real.exp 1 := by
        dsimp [w, d2, B]; field_simp [hδ₀.ne', (Real.exp_pos 1).ne']; ring
    _ ≤ u₀ / 2 + B := by
        have : -4 * Real.exp 1 / δ ^ 2 + Real.exp 1 ≤ 0 := by
          rw [show -4 * Real.exp 1 / δ ^ 2 = -(4 * Real.exp 1 / δ ^ 2) by ring]
          linarith [hδ2_le]
        linarith
  have h2B : 2 * B = 16 * Real.exp 1 / δ ^ 3 := by dsimp [B]; ring
  linarith

/-- **Dudley–Pollard empirical $L^2(\hat{P}_x)$ VC covering number bound** (`.toNat` real form):
for $d \ge 1$, `HasVCDimLe 𝒞 d`, any sample $x : \kappa \to \alpha$ over a nonempty finite index
type $\kappa$, and $\varepsilon \in (0, 1]$,
$N(\varepsilon, \mathcal{I}_{\mathcal{C}}, L^2(\hat{P}_x)) \le (16 e / \varepsilon^3)^d$. -/
theorem HasVCDimLe.coveringNumber_toNat_toEmpiricalL2_indicatorClass_le [Fintype κ] [Nonempty κ]
    {𝒞 : Set (Set α)} {d : ℕ} (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d) (x : κ → α)
    {ε : ℝ≥0} (hε₀ : 0 < ε) (hε₁ : (ε : ℝ) ≤ 1) :
    ((Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞)).toNat : ℝ) ≤
      (16 * Real.exp 1 / (ε : ℝ) ^ 3) ^ d := by
  classical
  let δ : ℝ := (ε : ℝ)
  have hδ₀ : 0 < δ := NNReal.coe_pos.mpr hε₀
  obtain ⟨S, hST, hsep, hcov_le⟩ := exists_separated_trace_cover 𝒞 x ε
  let M : ℕ := S.card
  suffices hM_le : (M : ℝ) ≤ (16 * Real.exp 1 / δ ^ 3) ^ d from
    (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hcov_le)).trans hM_le
  have hbase_ge_one : 1 ≤ 16 * Real.exp 1 / δ ^ 3 := by
    rw [one_le_div (pow_pos hδ₀ 3)]
    have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ₀.le hε₁
    linarith [Real.one_le_exp zero_le_one]
  by_cases hM₂ : M ≤ 1
  · exact (show (M : ℝ) ≤ 1 by exact_mod_cast hM₂).trans (one_le_pow₀ hbase_ge_one)
  · push Not at hM₂
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    let k₀ : ℕ := ⌊2 * Real.log (M : ℝ) / δ ^ 2⌋₊
    let m : ℕ := max d (k₀ + 1)
    have hdm : d ≤ m := le_max_left _ _
    have hm_gt : 2 * Real.log (M : ℝ) < (m : ℝ) * δ ^ 2 := by
      have hk : 2 * Real.log (M : ℝ) / δ ^ 2 < ((k₀ + 1 : ℕ) : ℝ) := by
        simpa [k₀] using Nat.lt_floor_add_one (2 * Real.log (M : ℝ) / δ ^ 2)
      exact (div_lt_iff₀ (sq_pos_of_pos hδ₀)).mp
        (hk.trans_le (by exact_mod_cast le_max_right d (k₀ + 1)))
    obtain ⟨u, hu_sep⟩ := exists_separating_tuple_of_separated hM₂ hsep hm_gt
    let pull : Finset κ → Finset (Fin m) := fun s ↦ Finset.univ.filter fun j : Fin m ↦ u j ∈ s
    have hpull_mem : ∀ s ∈ S, pull s ∈ tupleTrace 𝒞 (x ∘ u) := fun s hs ↦ by
      obtain ⟨C, hC, hiff⟩ := mem_tupleTrace_iff.mp (hST hs)
      exact mem_tupleTrace_iff.mpr ⟨C, hC, fun j ↦ by simp [pull, hiff (u j)]⟩
    have hpull_inj : Set.InjOn pull (S : Set (Finset κ)) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      by_contra hne
      obtain ⟨j, hj⟩ := hu_sep s₁ hs₁ s₂ hs₂ hne
      have hj_eq := Finset.ext_iff.mp heq j
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and] at hj_eq
      rcases Finset.mem_symmDiff.mp hj with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact h2 (hj_eq.mp h1)
      · exact h1 (hj_eq.mpr h2)
    have hM_sauer : (M : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
      have h1 : (M : ℝ) ≤ ∑ k ∈ Finset.range (d + 1), ((m.choose k : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card_of_injOn pull hpull_mem hpull_inj).trans
          (hvc.card_tupleTrace_fin_le_sum_choose m (x ∘ u))
      exact h1.trans (sum_choose_le_exp_mul_div_pow hd hdm)
    let u₀ : ℝ := (M : ℝ) ^ ((d : ℝ)⁻¹)
    have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hM_pos _
    have hu₀_pow : u₀ ^ d = (M : ℝ) := by
      rw [← Real.rpow_natCast u₀ d, ← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one]
    have hu₀_le_m : u₀ ≤ Real.exp 1 * (m : ℝ) / (d : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) (hu₀_pow ▸ hM_sauer)
    have hm_cases : m = d ∨ m = k₀ + 1 := max_choice d (k₀ + 1)
    have hu₀_final : u₀ ≤ 16 * Real.exp 1 / δ ^ 3 := by
      rcases hm_cases with hm_eq | hm_eq
      · rw [hm_eq, mul_div_cancel_right₀ _ hd_pos.ne'] at hu₀_le_m
        refine hu₀_le_m.trans ?_
        rw [le_div_iff₀ (pow_pos hδ₀ 3)]
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ₀.le hε₁
        nlinarith [Real.exp_pos 1]
      · have hlog_M : Real.log (M : ℝ) = (d : ℝ) * Real.log u₀ := by rw [← hu₀_pow, Real.log_pow]
        have hk₀_le : (k₀ : ℝ) ≤ 2 * (d : ℝ) * Real.log u₀ / δ ^ 2 := by
          have hnn : 0 ≤ 2 * Real.log (M : ℝ) / δ ^ 2 :=
            div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast (by omega))))
              (sq_nonneg δ)
          simpa [k₀, hlog_M, mul_assoc] using Nat.floor_le hnn
        have hmd_le : (m : ℝ) / (d : ℝ) ≤ 2 * Real.log u₀ / δ ^ 2 + 1 := by
          rw [hm_eq, Nat.cast_add, Nat.cast_one, add_div]
          have h1 : (k₀ : ℝ) / (d : ℝ) ≤ 2 * Real.log u₀ / δ ^ 2 := by
            rw [div_le_iff₀ hd_pos]
            exact hk₀_le.trans_eq (by ring)
          have h2 : (1 : ℝ) / (d : ℝ) ≤ 1 :=
            (div_le_one hd_pos).mpr (by exact_mod_cast hd)
          exact add_le_add h1 h2
        have hu₀_log : u₀ ≤ 2 * Real.exp 1 * Real.log u₀ / δ ^ 2 + Real.exp 1 := calc
          u₀ ≤ Real.exp 1 * (m : ℝ) / (d : ℝ) := hu₀_le_m
          _ = Real.exp 1 * ((m : ℝ) / (d : ℝ)) := mul_div_assoc _ _ _
          _ ≤ Real.exp 1 * (2 * Real.log u₀ / δ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left hmd_le (Real.exp_pos 1).le
          _ = 2 * Real.exp 1 * Real.log u₀ / δ ^ 2 + Real.exp 1 := by ring
        exact rpow_inv_le_sixteen_mul_exp_div_cube hu₀_pos hδ₀ hε₁ hu₀_log
    rw [← hu₀_pow]
    exact pow_le_pow_left₀ hu₀_pos.le hu₀_final d

/-- **Dudley–Pollard empirical $L^2(\hat{P}_x)$ VC covering number bound** (`ℕ∞` ceiling form):
for $d \ge 1$, `HasVCDimLe 𝒞 d`, any sample $x : \kappa \to \alpha$ over a nonempty finite index
type $\kappa$, and $\varepsilon \in (0, 1]$,
`Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞) ≤ ⌈(16 e / ε^3)^d⌉₊`. -/
theorem HasVCDimLe.coveringNumber_toEmpiricalL2_indicatorClass_le [Fintype κ] [Nonempty κ]
    {𝒞 : Set (Set α)} {d : ℕ} (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d) (x : κ → α)
    {ε : ℝ≥0} (hε₀ : 0 < ε) (hε₁ : (ε : ℝ) ≤ 1) :
    Metric.coveringNumber ε (toEmpiricalL2 x '' indicatorClass 𝒞) ≤
      (Nat.ceil ((16 * Real.exp 1 / (ε : ℝ) ^ 3) ^ d) : ℕ∞) := by
  have hne := coveringNumber_toEmpiricalL2_indicatorClass_ne_top 𝒞 x ε
  rw [← ENat.natCast_toNat hne, Nat.cast_le]
  simpa only [Nat.ceil_natCast] using
    Nat.ceil_mono (hvc.coveringNumber_toNat_toEmpiricalL2_indicatorClass_le hd x hε₀ hε₁)

end L2VCCovering

/-! ### 3. Log-Free VC Empirical Rademacher and Uniform Discrepancy Inequalities -/

section LogFreeVCBounds

/-- Universal constant $C_{\mathrm{rad}} = 144 \sqrt{e}$ in the log-free VC empirical Rademacher
complexity bound. -/
def vcRademacherConst : ℝ := 144 * √(Real.exp 1)

/-- Definitional expansion of `vcRademacherConst`. -/
lemma vcRademacherConst_def : vcRademacherConst = 144 * √(Real.exp 1) := rfl

/-- Strict positivity of `vcRademacherConst`. -/
theorem vcRademacherConst_pos : 0 < vcRademacherConst :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.exp_pos 1))

/-- Universal constant $C_{\mathrm{VC}} = 2 C_{\mathrm{rad}} = 288 \sqrt{e}$ in the log-free VC
expected uniform discrepancy bound. -/
def vcDiscrepancyConst : ℝ := 2 * vcRademacherConst

/-- Definitional expansion of `vcDiscrepancyConst`. -/
lemma vcDiscrepancyConst_def : vcDiscrepancyConst = 2 * vcRademacherConst := rfl

/-- Strict positivity of `vcDiscrepancyConst`. -/
theorem vcDiscrepancyConst_pos : 0 < vcDiscrepancyConst :=
  mul_pos zero_lt_two vcRademacherConst_pos

private lemma sqrt_log_two_mul_vc_cover_le {N d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hN : (N : ℝ) ≤ (16 * Real.exp 1 / ε ^ 3) ^ (d + 1)) :
    √(Real.log (2 * (N : ℝ))) ≤ 6 * √(Real.exp 1) * √(d : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero]; positivity
  have hbase_ge_two : 2 ≤ 16 * Real.exp 1 / ε ^ 3 := by
    rw [le_div_iff₀ (pow_pos hε₀ 3)]
    have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε₀.le hε₁
    linarith [Real.one_le_exp zero_le_one]
  have h2N_le : 2 * (N : ℝ) ≤ (16 * Real.exp 1 / ε ^ 3) ^ (3 * d) := calc
    2 * (N : ℝ) ≤ (16 * Real.exp 1 / ε ^ 3) * (16 * Real.exp 1 / ε ^ 3) ^ (d + 1) :=
      mul_le_mul hbase_ge_two hN (Nat.cast_nonneg N) (by positivity)
    _ = (16 * Real.exp 1 / ε ^ 3) ^ (d + 2) := by rw [← pow_succ']
    _ ≤ (16 * Real.exp 1 / ε ^ 3) ^ (3 * d) := pow_le_pow_right₀ (by linarith) (by omega)
  have h16_le_cube : 16 * Real.exp 1 / ε ^ 3 ≤ (4 * Real.exp 1 / ε) ^ 3 := by
    rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have he3 : Real.exp 1 ≤ (Real.exp 1) ^ 3 := by
      have := pow_le_pow_right₀ he1 (by decide : 1 ≤ 3); simpa only [pow_one] using this
    nlinarith [Real.exp_pos 1]
  have hlog_base : Real.log (16 * Real.exp 1 / ε ^ 3) ≤ 12 * Real.exp 1 / ε := by
    let q : ℝ := 4 * Real.exp 1 / ε
    have h1 : Real.log (16 * Real.exp 1 / ε ^ 3) ≤ 3 * Real.log q := by
      have h := Real.log_le_log (by positivity) h16_le_cube
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have h2 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : 3 * q = 12 * Real.exp 1 / ε := by dsimp [q]; ring
    linarith
  have hlog_2N : Real.log (2 * (N : ℝ)) ≤ (36 * Real.exp 1 * (d : ℝ)) * ε ^ (-1 : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h2N_le
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hlog_base (by positivity))).trans_eq
      (by rw [Real.rpow_neg_one, div_eq_mul_inv]; ring)
  have hsq1 : √(36 * Real.exp 1 * (d : ℝ)) = 6 * √(Real.exp 1) * √(d : ℝ) := by
    rw [show (36 : ℝ) * Real.exp 1 * (d : ℝ) = (6 : ℝ) ^ 2 * Real.exp 1 * (d : ℝ) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg 6), Real.sqrt_sq (by norm_num)]
  have hsq2 : √(ε ^ (-1 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε₀.le]; norm_num
  calc √(Real.log (2 * (N : ℝ)))
    _ ≤ √((36 * Real.exp 1 * (d : ℝ)) * ε ^ (-1 : ℝ)) := Real.sqrt_le_sqrt hlog_2N
    _ = √(36 * Real.exp 1 * (d : ℝ)) * √(ε ^ (-1 : ℝ)) := Real.sqrt_mul (by positivity) _
    _ = 6 * √(Real.exp 1) * √(d : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by rw [hsq1, hsq2]

/-- **Log-free VC empirical Rademacher complexity bound**: for $d \ge 1$, `HasVCDimLe 𝒞 d`, and
any sample $x : \kappa \to \alpha$ over a nonempty finite index type $\kappa$,
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
C_{\mathrm{rad}} \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt_div
    {α κ : Type*} [Fintype κ] [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ}
    (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d) (x : κ → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      vcRademacherConst * √((d : ℝ) / Fintype.card κ) := by
  classical
  let 𝒞₀ : Set (Set α) := Set.insert ∅ 𝒞
  let T₀ : Finset (Finset κ) := tupleTrace 𝒞₀ x
  have h_empty_mem : (∅ : Finset κ) ∈ T₀ :=
    mem_tupleTrace_iff.mpr ⟨∅, Set.mem_insert ∅ 𝒞, fun _ ↦ by simp⟩
  let rep₀ : {s // s ∈ T₀} → Set α :=
    fun s ↦ if s.val = ∅ then ∅ else (mem_tupleTrace_iff.mp s.property).choose
  have hrep₀_mem : ∀ s, rep₀ s ∈ 𝒞₀ := fun s ↦ by
    by_cases hs : s.val = ∅
    · simp only [rep₀, hs, ↓reduceIte]; exact Set.mem_insert ∅ 𝒞
    · simp only [rep₀, hs, ↓reduceIte]; exact (mem_tupleTrace_iff.mp s.property).choose_spec.1
  have hrep₀_iff : ∀ s i, i ∈ s.val ↔ x i ∈ rep₀ s := fun s i ↦ by
    by_cases hs : s.val = ∅
    · simp [rep₀, hs]
    · simp only [rep₀, hs, ↓reduceIte]; exact (mem_tupleTrace_iff.mp s.property).choose_spec.2 i
  let 𝒟₀ : Finset (Set α) := T₀.attach.image rep₀
  have h𝒟₀_sub : (𝒟₀ : Set (Set α)) ⊆ 𝒞₀ := fun D hD ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD); exact hrep₀_mem s
  have hvc_𝒟₀ : HasVCDimLe (𝒟₀ : Set (Set α)) (d + 1) := hvc.insert_empty.mono_left h𝒟₀_sub
  let ℱ₀ : Finset (α → ℝ) := 𝒟₀.image fun D : Set α ↦ D.indicator (1 : α → ℝ)
  have hℱ₀_coe : (ℱ₀ : Set (α → ℝ)) = indicatorClass (𝒟₀ : Set (Set α)) := by
    rw [Finset.coe_image, indicatorClass_def]
  have h0_mem : (0 : α → ℝ) ∈ ℱ₀ := Finset.mem_image.mpr
    ⟨∅, Finset.mem_image.mpr ⟨⟨∅, h_empty_mem⟩, Finset.mem_attach _ _, by simp [rep₀]⟩,
      Set.indicator_empty (1 : α → ℝ)⟩
  have hdiam : ∀ f ∈ ℱ₀, ∀ g ∈ ℱ₀, empiricalL2Dist x f g ≤ 1 := fun f hf g hg ↦ by
    have hpt : ∀ i : κ, (f (x i) - g (x i)) ^ 2 ≤ (1 : ℝ) := fun i ↦ by
      obtain ⟨hf0, hf1⟩ := mem_Icc_of_mem_indicatorClass (hℱ₀_coe ▸ Finset.mem_coe.mpr hf) (x i)
      obtain ⟨hg0, hg1⟩ := mem_Icc_of_mem_indicatorClass (hℱ₀_coe ▸ Finset.mem_coe.mpr hg) (x i)
      nlinarith
    calc empiricalL2Dist x f g
      _ = √(empiricalExpectation x (fun a ↦ (f a - g a) ^ 2)) := empiricalL2Dist_def x f g
      _ ≤ √(empiricalExpectation x (fun _ ↦ (1 : ℝ))) :=
          Real.sqrt_le_sqrt (empiricalExpectation_mono hpt)
      _ = 1 := by rw [empiricalExpectation_const, Real.sqrt_one]
  have hrad_le_ℱ₀ :
      absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
        absEmpiricalRademacherComplexity (ℱ₀ : Set (α → ℝ)) x := by
    have heval_sub :
        (fun f : α → ℝ ↦ fun i : κ ↦ f (x i)) '' indicatorClass 𝒞 ⊆
          (fun f : α → ℝ ↦ fun i : κ ↦ f (x i)) '' (ℱ₀ : Set (α → ℝ)) := by
      rintro _ ⟨f, hf, rfl⟩; obtain ⟨C, hC, rfl⟩ := mem_indicatorClass_iff.mp hf
      let s : Finset κ := Finset.univ.filter fun i : κ ↦ x i ∈ C
      have hs_mem : s ∈ T₀ := filter_mem_tupleTrace (Set.mem_insert_of_mem ∅ hC) x
      have hD_mem : rep₀ ⟨s, hs_mem⟩ ∈ 𝒟₀ :=
        Finset.mem_image.mpr ⟨⟨s, hs_mem⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨(rep₀ ⟨s, hs_mem⟩).indicator (1 : α → ℝ),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hD_mem, rfl⟩), funext fun i ↦ ?_⟩
      have hiff : x i ∈ rep₀ ⟨s, hs_mem⟩ ↔ x i ∈ C :=
        (hrep₀_iff ⟨s, hs_mem⟩ i).symm.trans
          ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
      by_cases hi : x i ∈ C <;> simp [hi, hiff]
    have habs_id : ∀ T : Set (κ → ℝ),
        absRademacherComplexity T = absEmpiricalRademacherComplexity T id := fun T ↦ by
      rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity]; simp
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity,
      absEmpiricalRademacherComplexity_eq_absRademacherComplexity (ℱ₀ : Set (α → ℝ)) x,
      habs_id, habs_id]
    exact absEmpiricalRademacherComplexity_mono heval_sub
      ⟨1, by rintro _ ⟨g, hg, rfl⟩ i; exact abs_le_one_of_mem_indicatorClass (hℱ₀_coe ▸ hg) (x i)⟩
  let K : ℝ := 6 * √(Real.exp 1) * √(d : ℝ)
  have hint_rhs_iv : IntervalIntegrable (fun ε : ℝ ↦ K * ε ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul K
  have hdud_le : absDudleyEntropyIntegral 1 (toEmpiricalL2 x '' (ℱ₀ : Set (α → ℝ))) ≤ 2 * K := by
    rw [absDudleyEntropyIntegral_def]
    refine (setIntegral_mono_on
      (integrableOn_absDudleyEntropyIntegrand_of_finite (ℱ₀.finite_toSet.image _) 1)
      hint_rhs_iv.1 measurableSet_Ioc fun ε hε ↦ ?_).trans_eq ?_
    · rw [hℱ₀_coe]
      have hcov := hvc_𝒟₀.coveringNumber_toNat_toEmpiricalL2_indicatorClass_le
        (by omega : 1 ≤ d + 1) x (Real.toNNReal_pos.mpr hε.1)
        ((Real.coe_toNNReal ε hε.1.le).trans_le hε.2)
      rw [Real.coe_toNNReal ε hε.1.le] at hcov
      exact sqrt_log_two_mul_vc_cover_le hd hε.1 hε.2 hcov
    · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0)]
      norm_num; ring
  calc absEmpiricalRademacherComplexity (indicatorClass 𝒞) x
    _ ≤ absEmpiricalRademacherComplexity (ℱ₀ : Set (α → ℝ)) x := hrad_le_ℱ₀
    _ ≤ 12 / √(Fintype.card κ : ℝ) *
          absDudleyEntropyIntegral 1 (toEmpiricalL2 x '' (ℱ₀ : Set (α → ℝ))) :=
        absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x h0_mem zero_le_one
          hdiam
    _ ≤ 12 / √(Fintype.card κ : ℝ) * (2 * K) :=
        mul_le_mul_of_nonneg_left hdud_le (by positivity)
    _ = vcRademacherConst * √((d : ℝ) / Fintype.card κ) := by
        rw [vcRademacherConst_def, Real.sqrt_div (Nat.cast_nonneg d)]; dsimp [K]; ring

/-- `Fin n` ($n \ge 1$) specialization of
`HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt_div`. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_fin_le_sqrt_div
    {α : Type*} {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {𝒞 : Set (Set α)}
    (hvc : HasVCDimLe 𝒞 d) (x : Fin n → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      vcRademacherConst * √((d : ℝ) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using hvc.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt_div hd x

/-- **Log-free VC population Rademacher complexity bound** for countable measurable set families:
$\mathfrak{R}_{\kappa, P}^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
C_{\mathrm{rad}} \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le_sqrt_div
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    absPopulationRademacherComplexity κ P (indicatorClass 𝒞) ≤
      vcRademacherConst * √((d : ℝ) / Fintype.card κ) := by
  rw [absPopulationRademacherComplexity_def]
  refine (integral_mono
    (integrable_absEmpiricalRademacherComplexity_of_bdd P hcount.indicatorClass
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
      (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
    (integrable_const _) fun x ↦
      hvc.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt_div hd x).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Log-free VC expected uniform discrepancy bound** for countable measurable set families:
$\mathbb{E}_{P^{\otimes \kappa}}\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \le
C_{\mathrm{VC}} \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le_sqrt_div
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (indicatorClass 𝒞) x ∂Measure.pi (fun _ : κ ↦ P) ≤
      vcDiscrepancyConst * √((d : ℝ) / Fintype.card κ) := by
  rw [vcDiscrepancyConst_def, mul_assoc]
  exact (integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
    (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).trans
    (mul_le_mul_of_nonneg_left
      (hvc.absPopulationRademacherComplexity_indicatorClass_le_sqrt_div P hd hcount hmeas)
      zero_le_two)

section DiscreteSupDiscrepancy
variable {α κ κ' : Type*} [MeasurableSpace α] [Fintype κ] [Fintype κ']

/-- Set-indexed empirical supremum discrepancy
$\sup_{A \in \mathcal{A}} |\hat{P}_{x, \mathbb{R}}(A) - P_{\mathbb{R}}(A)|$ of a sample
$x : \kappa \to \alpha$ relative to $P$ over an arbitrary set family $\mathcal{A} \subseteq
\mathcal{P}(\alpha)$ ($0$ when $\mathcal{A}$ is empty). -/
def discreteEmpiricalSupDiscrepancy (P : Measure α) (𝒜 : Set (Set α)) (x : κ → α) : ℝ :=
  sSup ((fun A : Set α ↦
    |(TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A - P.real A|) '' 𝒜)

/-- Definitional expansion of `discreteEmpiricalSupDiscrepancy`. -/
lemma discreteEmpiricalSupDiscrepancy_def (P : Measure α) (𝒜 : Set (Set α)) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P 𝒜 x =
      sSup ((fun A : Set α ↦
        |(TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A - P.real A|) '' 𝒜) :=
  rfl

/-- `discreteEmpiricalSupDiscrepancy` on the empty set family vanishes. -/
@[simp, grind =] theorem discreteEmpiricalSupDiscrepancy_empty (P : Measure α) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P (∅ : Set (Set α)) x = 0 := by
  simp [discreteEmpiricalSupDiscrepancy_def]

/-- `discreteEmpiricalSupDiscrepancy` on a singleton family `{A}` equals
`|(empiricalFiniteMeasure x).real A - P.real A|`. -/
@[simp] theorem discreteEmpiricalSupDiscrepancy_singleton (P : Measure α) (A : Set α)
    (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P ({A} : Set (Set α)) x =
      |(TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A - P.real A| := by
  simp [discreteEmpiricalSupDiscrepancy_def]

/-- Reindexing invariance of `discreteEmpiricalSupDiscrepancy` along `e : κ' ≃ κ`. -/
@[simp, grind =] theorem discreteEmpiricalSupDiscrepancy_comp_equiv (P : Measure α)
    (𝒜 : Set (Set α)) (e : κ' ≃ κ) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P 𝒜 (x ∘ e) = discreteEmpiricalSupDiscrepancy P 𝒜 x := by
  simp [discreteEmpiricalSupDiscrepancy_def]

/-- `discreteEmpiricalSupDiscrepancy` is unconditionally nonnegative. -/
theorem discreteEmpiricalSupDiscrepancy_nonneg (P : Measure α) (𝒜 : Set (Set α)) (x : κ → α) :
    0 ≤ discreteEmpiricalSupDiscrepancy P 𝒜 x := by
  rw [discreteEmpiricalSupDiscrepancy_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _

private lemma abs_empiricalFiniteMeasure_real_sub_le_one (P : Measure α) [IsProbabilityMeasure P]
    (A : Set α) (x : κ → α) :
    |(TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A - P.real A| ≤ 1 := by
  have hP0 : 0 ≤ P.real A := measureReal_nonneg
  have hP1 : P.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty,
      FiniteMeasure.toMeasure_zero, Measure.real_def, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.toReal_zero, zero_sub, abs_neg]
    exact (abs_of_nonneg hP0).trans_le hP1
  · have hemp0 : 0 ≤ (TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A :=
      measureReal_nonneg
    have hemp1 : (TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A ≤ 1 :=
      (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform ceiling `discreteEmpiricalSupDiscrepancy P 𝒜 x ≤ 1` for any probability measure $P$. -/
theorem discreteEmpiricalSupDiscrepancy_le_one (P : Measure α) [IsProbabilityMeasure P]
    (𝒜 : Set (Set α)) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P 𝒜 x ≤ 1 := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · simp
  · rw [discreteEmpiricalSupDiscrepancy_def]
    refine csSup_le (h𝒜.image _) ?_
    rintro _ ⟨A, _, rfl⟩
    exact abs_empiricalFiniteMeasure_real_sub_le_one P A x

/-- Monotonicity of `discreteEmpiricalSupDiscrepancy` under $\mathcal{A} \subseteq \mathcal{B}$
for a probability measure $P$. -/
theorem discreteEmpiricalSupDiscrepancy_mono (P : Measure α) [IsProbabilityMeasure P]
    {𝒜 ℬ : Set (Set α)} (hsub : 𝒜 ⊆ ℬ) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P 𝒜 x ≤ discreteEmpiricalSupDiscrepancy P ℬ x := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · simpa using discreteEmpiricalSupDiscrepancy_nonneg P ℬ x
  · rw [discreteEmpiricalSupDiscrepancy_def, discreteEmpiricalSupDiscrepancy_def]
    refine csSup_le_csSup ⟨1, ?_⟩ (h𝒜.image _) (Set.image_mono hsub)
    rintro _ ⟨B, _, rfl⟩
    exact abs_empiricalFiniteMeasure_real_sub_le_one P B x

/-- Whenever every set in $\mathcal{A}$ is measurable, `discreteEmpiricalSupDiscrepancy P 𝒜 x`
coincides with `empiricalSupDiscrepancy P (indicatorClass 𝒜) x`. -/
theorem discreteEmpiricalSupDiscrepancy_eq_empiricalSupDiscrepancy (P : Measure α)
    {𝒜 : Set (Set α)} (hmeas : ∀ A ∈ 𝒜, MeasurableSet A) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P 𝒜 x = empiricalSupDiscrepancy P (indicatorClass 𝒜) x := by
  rw [discreteEmpiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def, indicatorClass_def,
    Set.image_image]
  congr 1; ext y; simp only [Set.mem_image]
  refine exists_congr fun A ↦ and_congr_right fun hA ↦ ?_
  have hmA : MeasurableSet A := hmeas A hA
  have hemp : (TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A =
      empiricalExpectation x (A.indicator (1 : α → ℝ)) := by
    rw [← integral_indicator_one hmA,
      integral_empiricalFiniteMeasure_eq_empiricalExpectation
        (measurable_one.indicator hmA).stronglyMeasurable]
  rw [hemp, integral_indicator_one hmA]

end DiscreteSupDiscrepancy

section CountableDiscreteSymmetrization

private def discreteCoordSwap {α κ : Type*} (ε : κ → ℤˣ)
    (p : (κ → α) × (κ → α)) : (κ → α) × (κ → α) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_discreteCoordSwap {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (ε : κ → ℤˣ) :
    MeasurePreserving (discreteCoordSwap (α := α) ε)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = discreteCoordSwap ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, discreteCoordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma integrable_of_discrete_bdd {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ} {C : ℝ}
    (hC : ∀ ω, |g ω| ≤ C) : Integrable g ν :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))

private lemma abs_empiricalExpectation_indicator_sub_le_one {α κ : Type*} [Fintype κ] [Nonempty κ]
    (p : (κ → α) × (κ → α)) (A : Set α) :
    |empiricalExpectation p.1 (A.indicator (1 : α → ℝ)) -
      empiricalExpectation p.2 (A.indicator (1 : α → ℝ))| ≤ 1 := by
  have h01 : ∀ z : κ → α, 0 ≤ empiricalExpectation z (A.indicator (1 : α → ℝ)) ∧
      empiricalExpectation z (A.indicator (1 : α → ℝ)) ≤ 1 := fun z ↦
    ⟨by simpa using empiricalExpectation_mono (x := z) (f := 0) fun i ↦
        (mem_Icc_of_mem_indicatorClass (indicator_mem_indicatorClass (Set.mem_univ A)) (z i)).1,
     (empiricalExpectation_mono fun i ↦
        (mem_Icc_of_mem_indicatorClass (indicator_mem_indicatorClass (Set.mem_univ A)) (z i)).2
          ).trans_eq (empiricalExpectation_const z 1)⟩
  exact abs_le.mpr ⟨by linarith [(h01 p.1).1, (h01 p.2).2],
    by linarith [(h01 p.1).2, (h01 p.2).1]⟩

private lemma discreteEmpiricalSupDiscrepancy_le_integral_diffSup
    {α κ : Type*} [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {𝒜 : Set (Set α)}
    (h𝒜 : 𝒜.Nonempty) (x : κ → α) :
    discreteEmpiricalSupDiscrepancy P 𝒜 x ≤
      ∫ y : κ → α,
        sSup ((fun A : Set α ↦
          |empiricalExpectation x (A.indicator (1 : α → ℝ)) -
            empiricalExpectation y (A.indicator (1 : α → ℝ))|) '' 𝒜)
      ∂Measure.pi (fun _ : κ ↦ P) := by
  let μ : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let diffY (y : κ → α) : ℝ :=
    sSup ((fun A : Set α ↦
      |empiricalExpectation x (A.indicator (1 : α → ℝ)) -
        empiricalExpectation y (A.indicator (1 : α → ℝ))|) '' 𝒜)
  have hslice_int : Integrable diffY μ := integrable_of_discrete_bdd (C := 1) fun y ↦ by
    have hnn : 0 ≤ diffY y := by
      refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
    rw [abs_of_nonneg hnn]
    refine csSup_le (h𝒜.image _) ?_
    rintro _ ⟨A, _, rfl⟩
    exact abs_empiricalExpectation_indicator_sub_le_one (x, y) A
  rw [discreteEmpiricalSupDiscrepancy_def]
  refine csSup_le (h𝒜.image _) ?_
  rintro _ ⟨A, hA, rfl⟩
  let f : α → ℝ := A.indicator (1 : α → ℝ)
  have hf_int : Integrable f P := integrable_of_discrete_bdd fun a ↦
    abs_le_one_of_mem_indicatorClass (indicator_mem_indicatorClass hA) a
  have hemp_eq : (TauCeti.Probability.empiricalFiniteMeasure x : Measure α).real A =
      empiricalExpectation x f := by
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      integral_empiricalFiniteMeasure_eq_empiricalExpectation
        Measurable.of_discrete.stronglyMeasurable]
  have hpop_eq : P.real A = ∫ y, empiricalExpectation y f ∂μ := by
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      ← integral_empiricalExpectation_pi (κ := κ) hf_int]
  have hy_int : Integrable (fun y : κ → α ↦ empiricalExpectation y f) μ :=
    integrable_of_discrete_bdd fun y ↦ by
      rw [← integral_empiricalFiniteMeasure_eq_empiricalExpectation
        Measurable.of_discrete.stronglyMeasurable,
        integral_indicator_one MeasurableSet.of_discrete]
      exact (abs_of_nonneg measureReal_nonneg).trans_le
        ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
  dsimp only
  rw [hemp_eq, hpop_eq, ← one_smul ℝ (empiricalExpectation x f), ← probReal_univ (μ := μ),
    ← integral_const, ← integral_sub (integrable_const _) hy_int]
  have hnorm : |∫ y, (empiricalExpectation x f - empiricalExpectation y f) ∂μ| ≤
      ∫ y, |empiricalExpectation x f - empiricalExpectation y f| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y ↦ empiricalExpectation x f - empiricalExpectation y f)
  refine hnorm.trans (integral_mono (((integrable_const _).sub hy_int).norm) hslice_int fun y ↦ ?_)
  refine le_csSup ⟨1, ?_⟩ ⟨A, hA, rfl⟩
  rintro _ ⟨B, _, rfl⟩
  exact abs_empiricalExpectation_indicator_sub_le_one (x, y) B

/-- **Ghost-sample symmetrization on countable discrete spaces** for arbitrary (possibly
uncountable) set families $\mathcal{A} \subseteq \mathcal{P}(\alpha)$: the expected discrete
supremum discrepancy is at most twice the expected absolute empirical Rademacher complexity of
$\mathcal{I}_{\mathcal{A}}$. -/
theorem integral_discreteEmpiricalSupDiscrepancy_le_two_mul
    {α κ : Type*} [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] (𝒜 : Set (Set α)) :
    ∫ x : κ → α, discreteEmpiricalSupDiscrepancy P 𝒜 x ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * ∫ x : κ → α,
        absEmpiricalRademacherComplexity (indicatorClass 𝒜) x ∂Measure.pi (fun _ : κ ↦ P) := by
  let _ := Classical.decEq κ
  let μ : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · simp
  have hdisc_int : Integrable (discreteEmpiricalSupDiscrepancy P 𝒜) μ :=
    integrable_of_discrete_bdd fun x ↦
      (abs_of_nonneg (discreteEmpiricalSupDiscrepancy_nonneg P 𝒜 x)).trans_le
        (discreteEmpiricalSupDiscrepancy_le_one P 𝒜 x)
  let diffSup : (κ → α) × (κ → α) → ℝ := fun p ↦
    sSup ((fun A : Set α ↦
      |empiricalExpectation p.1 (A.indicator (1 : α → ℝ)) -
        empiricalExpectation p.2 (A.indicator (1 : α → ℝ))|) '' 𝒜)
  have hdiff_bdd : ∀ p, |diffSup p| ≤ 1 := fun p ↦ by
    have hnn : 0 ≤ diffSup p := by
      refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
    refine (abs_of_nonneg hnn).trans_le (csSup_le (h𝒜.image _) ?_)
    rintro _ ⟨A, _, rfl⟩
    exact abs_empiricalExpectation_indicator_sub_le_one p A
  have hdiff_int : Integrable diffSup (μ.prod μ) := integrable_of_discrete_bdd hdiff_bdd
  have hdesym : ∫ x, discreteEmpiricalSupDiscrepancy P 𝒜 x ∂μ ≤ ∫ p, diffSup p ∂(μ.prod μ) :=
    (integral_mono hdisc_int hdiff_int.integral_prod_left
      (discreteEmpiricalSupDiscrepancy_le_integral_diffSup P h𝒜)).trans_eq
      (integral_prod diffSup hdiff_int).symm
  let radAbs (ε : κ → ℤˣ) (z : κ → α) : ℝ :=
    sSup ((fun f : α → ℝ ↦
      |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (z i)|) '' indicatorClass 𝒜)
  have hrad_pt_le : ∀ (ε : κ → ℤˣ) (z : κ → α) (f : α → ℝ), f ∈ indicatorClass 𝒜 →
      |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (z i)| ≤ 1 := fun ε z f hf ↦ by
    have hcard_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos (α := κ)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have hsum : |∑ i, ((ε i : ℤ) : ℝ) * f (z i)| ≤ Fintype.card κ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;>
          simpa [h] using abs_le_one_of_mem_indicatorClass hf (z i)).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)).trans_eq
      (inv_mul_cancel₀ hcard_pos.ne')
  have hrad_ub : ∀ (ε : κ → ℤˣ) (z : κ → α), BddAbove ((fun f : α → ℝ ↦
      |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (z i)|) '' indicatorClass 𝒜) :=
    fun ε z ↦ ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact hrad_pt_le ε z g hg⟩
  have hrad_int : ∀ ε, Integrable (radAbs ε) μ :=
    fun ε ↦ integrable_of_discrete_bdd (C := 1) fun z ↦ by
      have hnn : 0 ≤ radAbs ε z := by
        refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
      rw [abs_of_nonneg hnn]
      refine csSup_le ((indicatorClass_nonempty_iff.mpr h𝒜).image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hrad_pt_le ε z f hf
  have hswap_le : ∀ ε : κ → ℤˣ,
      ∫ p, diffSup p ∂(μ.prod μ) ≤ 2 * ∫ x, radAbs ε x ∂μ := fun ε ↦ by
    have hmp := measurePreserving_discreteCoordSwap P ε
    have hi1 : Integrable (fun p : (κ → α) × (κ → α) ↦ radAbs ε p.1) (μ.prod μ) :=
      (hrad_int ε).comp_fst μ
    have hi2 : Integrable (fun p : (κ → α) × (κ → α) ↦ radAbs ε p.2) (μ.prod μ) :=
      (hrad_int ε).comp_snd μ
    rw [show ∫ p, diffSup p ∂(μ.prod μ) = ∫ p, diffSup (discreteCoordSwap ε p) ∂(μ.prod μ) by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    refine (integral_mono
      (integrable_of_discrete_bdd fun p ↦ hdiff_bdd (discreteCoordSwap ε p))
      (hi1.add hi2) fun p ↦ csSup_le (h𝒜.image _) ?_).trans_eq
      (by rw [integral_add' hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]; simp [two_mul])
    rintro _ ⟨A, hA, rfl⟩
    let f : α → ℝ := A.indicator (1 : α → ℝ)
    have hf : f ∈ indicatorClass 𝒜 := indicator_mem_indicatorClass hA
    have hdiff_eq :
        empiricalExpectation (discreteCoordSwap ε p).1 f -
          empiricalExpectation (discreteCoordSwap ε p).2 f =
        (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (p.1 i)) -
          (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (p.2 i)) := by
      rw [empiricalExpectation_def, empiricalExpectation_def, ← mul_sub, ← mul_sub,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h
      · simp [discreteCoordSwap, h]
      · simp [discreteCoordSwap, h]; ring
    change |empiricalExpectation (discreteCoordSwap ε p).1 f -
      empiricalExpectation (discreteCoordSwap ε p).2 f| ≤ radAbs ε p.1 + radAbs ε p.2
    rw [hdiff_eq]
    exact (abs_sub _ _).trans (add_le_add
      (le_csSup (hrad_ub ε p.1) ⟨f, hf, rfl⟩)
      (le_csSup (hrad_ub ε p.2) ⟨f, hf, rfl⟩))
  have havg := Finset.le_expect Finset.univ_nonempty fun ε (_ : ε ∈ Finset.univ) ↦ hswap_le ε
  have hexp_eq : (𝔼 ε : κ → ℤˣ, 2 * ∫ x, radAbs ε x ∂μ) =
      2 * ∫ x, absEmpiricalRademacherComplexity (indicatorClass 𝒜) x ∂μ := by
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card,
      ← integral_finsetSum _ fun ε _ ↦ hrad_int ε, ← integral_div]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [absEmpiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
  exact hdesym.trans (havg.trans_eq hexp_eq)

/-- **Log-free VC expected uniform discrepancy bound on countable discrete spaces** for arbitrary
(not necessarily countable) set families $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ with
`HasVCDimLe 𝒜 d` and $d \ge 1$:
$\mathbb{E}_{P^{\otimes \kappa}}[\mathrm{discreteEmpiricalSupDiscrepancy}\,P\,\mathcal{A}\,X] \le
C_{\mathrm{VC}} \sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.integral_discreteEmpiricalSupDiscrepancy_le_sqrt_div
    {α κ : Type*} [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {𝒜 : Set (Set α)} (hvc : HasVCDimLe 𝒜 d) :
    ∫ x : κ → α, discreteEmpiricalSupDiscrepancy P 𝒜 x ∂Measure.pi (fun _ : κ ↦ P) ≤
      vcDiscrepancyConst * √((d : ℝ) / Fintype.card κ) := by
  have hrad_int : Integrable (absEmpiricalRademacherComplexity (indicatorClass 𝒜))
      (Measure.pi fun _ : κ ↦ P) :=
    integrable_of_discrete_bdd fun x ↦
      (abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ x)).trans_le
        (absEmpiricalRademacherComplexity_le_of_bdd zero_le_one
          fun _ hf i ↦ abs_le_one_of_mem_indicatorClass hf (x i))
  have hrad_le :
      ∫ x : κ → α, absEmpiricalRademacherComplexity (indicatorClass 𝒜) x
        ∂Measure.pi (fun _ : κ ↦ P) ≤ vcRademacherConst * √((d : ℝ) / Fintype.card κ) :=
    (integral_mono hrad_int (integrable_const _) fun x ↦
      hvc.absEmpiricalRademacherComplexity_indicatorClass_le_sqrt_div hd x).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  rw [vcDiscrepancyConst_def, mul_assoc]
  exact (integral_discreteEmpiricalSupDiscrepancy_le_two_mul P 𝒜).trans
    (mul_le_mul_of_nonneg_left hrad_le zero_le_two)

/-- Exact benchmark evaluation at $d = 0$ on `Bool` under the uniform probability law
`uniformOn Set.univ`: the singleton family `{{false}}` satisfies `HasVCDimLe {{false}} 0`, yet its
expected $1$-sample discrete supremum discrepancy equals $1 / 2 > 0$. -/
theorem integral_discreteEmpiricalSupDiscrepancy_singleton_false_bool :
    HasVCDimLe ({{false}} : Set (Set Bool)) 0 ∧
      IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) ∧
      ∫ x : Fin 1 → Bool,
          discreteEmpiricalSupDiscrepancy (uniformOn (Set.univ : Set Bool)) {{false}} x
        ∂Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.univ : Set Bool)) = 1 / 2 := by
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn' finite_univ univ_nonempty MeasurableSet.univ
  refine ⟨hasVCDimLe_singleton ({false} : Set Bool) 0, hP, ?_⟩
  have hP_false : P.real {false} = 1 / 2 := by
    rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, Fintype.card_bool]; norm_num
  have hconst : ∀ x : Fin 1 → Bool,
      discreteEmpiricalSupDiscrepancy P ({{false}} : Set (Set Bool)) x = 1 / 2 := fun x ↦ by
    rw [discreteEmpiricalSupDiscrepancy_singleton, hP_false, Measure.real_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply MeasurableSet.of_discrete,
      Fintype.card_fin, Fin.sum_univ_one]
    cases x 0 <;> norm_num
  rw [integral_congr_ae (ae_of_all _ hconst), integral_const, probReal_univ, one_smul]

/-- Sharpness of the hypothesis $1 \le d$ in
`HasVCDimLe.integral_discreteEmpiricalSupDiscrepancy_le_sqrt_div`: on the nontrivial discrete space
`Bool`, there exist a probability measure $P$ and a VC-$0$ family $\mathcal{A}$ whose expected
$1$-sample supremum discrepancy is strictly positive, refuting any $C \sqrt{0 / |\kappa|} = 0$
upper bound. -/
theorem exists_vcDim_zero_pos_discreteEmpiricalSupDiscrepancy :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (𝒜 : Set (Set Bool)),
        HasVCDimLe 𝒜 0 ∧
        ∀ C : ℝ, C * √((0 : ℝ) / Fintype.card (Fin 1)) <
          ∫ x : Fin 1 → Bool, discreteEmpiricalSupDiscrepancy P 𝒜 x
            ∂Measure.pi (fun _ : Fin 1 ↦ P) := by
  obtain ⟨hvc, hP, hint⟩ := integral_discreteEmpiricalSupDiscrepancy_singleton_false_bool
  refine ⟨inferInstance, uniformOn (Set.univ : Set Bool), hP, {{false}}, hvc, fun C ↦ ?_⟩
  rw [hint]; norm_num

end CountableDiscreteSymmetrization
end LogFreeVCBounds

/-! ### 4. VC Dimension and Exact Shattering Sharpness of $\ell$-Interval Unions -/

section OrdConnectedUnionDefs

/-- Class of subsets of $\alpha$ expressible as a union of at most $\ell$ order-connected sets. -/
def ordConnectedUnionClass (α : Type*) [Preorder α] (ℓ : ℕ) : Set (Set α) :=
  { A | ∃ S : Finset (Set α), S.card ≤ ℓ ∧ (∀ I ∈ S, I.OrdConnected) ∧ A = ⋃ I ∈ S, I }

/-- Definitional expansion of `ordConnectedUnionClass`. -/
lemma ordConnectedUnionClass_def (α : Type*) [Preorder α] (ℓ : ℕ) :
    ordConnectedUnionClass α ℓ =
      { A | ∃ S : Finset (Set α), S.card ≤ ℓ ∧ (∀ I ∈ S, I.OrdConnected) ∧ A = ⋃ I ∈ S, I } :=
  rfl

/-- Class of subsets of $\alpha$ expressible as a union of at most $\ell$ closed intervals
$\{x \in \alpha \mid a \le x \land x \le b\}$. -/
def closedIntervalUnionClass (α : Type*) [Preorder α] (ℓ : ℕ) : Set (Set α) :=
  { A | ∃ P : Finset (α × α), P.card ≤ ℓ ∧ A = ⋃ p ∈ P, Set.Icc p.1 p.2 }

/-- Definitional expansion of `closedIntervalUnionClass`. -/
lemma closedIntervalUnionClass_def (α : Type*) [Preorder α] (ℓ : ℕ) :
    closedIntervalUnionClass α ℓ =
      { A | ∃ P : Finset (α × α), P.card ≤ ℓ ∧ A = ⋃ p ∈ P, Set.Icc p.1 p.2 } := rfl

variable {α : Type*} [Preorder α]

/-- Membership characterization for `ordConnectedUnionClass`. -/
@[simp, grind =] theorem mem_ordConnectedUnionClass_iff {ℓ : ℕ} {A : Set α} :
    A ∈ ordConnectedUnionClass α ℓ ↔
      ∃ S : Finset (Set α), S.card ≤ ℓ ∧ (∀ I ∈ S, I.OrdConnected) ∧ A = ⋃ I ∈ S, I := Iff.rfl

/-- The empty set belongs to `ordConnectedUnionClass α ℓ` for every $\ell \in \mathbb{N}$. -/
theorem empty_mem_ordConnectedUnionClass (ℓ : ℕ) :
    (∅ : Set α) ∈ ordConnectedUnionClass α ℓ :=
  ⟨∅, Nat.zero_le ℓ, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩

/-- At $\ell = 0$, `ordConnectedUnionClass α 0` consists solely of the empty set. -/
@[simp] theorem ordConnectedUnionClass_zero :
    ordConnectedUnionClass α 0 = {(∅ : Set α)} := by
  ext A
  refine ⟨fun h ↦ ?_, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ empty_mem_ordConnectedUnionClass 0⟩
  obtain ⟨S, hcard, _, rfl⟩ := mem_ordConnectedUnionClass_iff.mp h
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]; simp

/-- Every order-connected set belongs to `ordConnectedUnionClass α ℓ` when $\ell \ge 1$. -/
theorem ordConnected_mem_ordConnectedUnionClass {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {I : Set α}
    (hI : I.OrdConnected) : I ∈ ordConnectedUnionClass α ℓ :=
  ⟨{I}, by simpa using hℓ, fun _ hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hI, by simp⟩

/-- Monotonicity of `ordConnectedUnionClass` in the component budget $\ell_1 \le \ell_2$. -/
theorem ordConnectedUnionClass_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    ordConnectedUnionClass α ℓ₁ ⊆ ordConnectedUnionClass α ℓ₂ :=
  fun _ ⟨S, hcard, hord, hEq⟩ ↦ ⟨S, hcard.trans hℓ, hord, hEq⟩

/-- Binary union subadditivity for `ordConnectedUnionClass`. -/
theorem union_mem_ordConnectedUnionClass {ℓ₁ ℓ₂ : ℕ} {A B : Set α}
    (hA : A ∈ ordConnectedUnionClass α ℓ₁) (hB : B ∈ ordConnectedUnionClass α ℓ₂) :
    A ∪ B ∈ ordConnectedUnionClass α (ℓ₁ + ℓ₂) := by
  classical
  obtain ⟨S₁, hcard₁, hord₁, rfl⟩ := hA; obtain ⟨S₂, hcard₂, hord₂, rfl⟩ := hB
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hcard₁ hcard₂),
    fun I hI ↦ (Finset.mem_union.mp hI).elim (hord₁ I) (hord₂ I), ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun ⟨I, hI, hx⟩ ↦ ⟨I, Or.inl hI, hx⟩)
    fun ⟨I, hI, hx⟩ ↦ ⟨I, Or.inr hI, hx⟩,
    fun ⟨I, hI, hx⟩ ↦ hI.elim (fun h1 ↦ Or.inl ⟨I, h1, hx⟩) fun h2 ↦ Or.inr ⟨I, h2, hx⟩⟩

/-- Every union of at most $\ell$ closed intervals `Set.Icc p.1 p.2` belongs to
`ordConnectedUnionClass α ℓ`. -/
theorem biUnion_Icc_mem_ordConnectedUnionClass {ℓ : ℕ} {P : Finset (α × α)} (hP : P.card ≤ ℓ) :
    (⋃ p ∈ P, Set.Icc p.1 p.2) ∈ ordConnectedUnionClass α ℓ := by
  classical
  refine ⟨P.image (fun p ↦ Set.Icc p.1 p.2), Finset.card_image_le.trans hP, ?_, ?_⟩
  · intro I hI; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hI; exact Set.ordConnected_Icc
  · ext x; simp only [Set.mem_iUnion, Finset.mem_image]
    exact ⟨fun ⟨p, hp, hx⟩ ↦ ⟨Set.Icc p.1 p.2, ⟨p, hp, rfl⟩, hx⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hx⟩ ↦ ⟨p, hp, hx⟩⟩

/-- Membership characterization for `closedIntervalUnionClass`. -/
@[simp, grind =] theorem mem_closedIntervalUnionClass_iff {ℓ : ℕ} {A : Set α} :
    A ∈ closedIntervalUnionClass α ℓ ↔
      ∃ P : Finset (α × α), P.card ≤ ℓ ∧ A = ⋃ p ∈ P, Set.Icc p.1 p.2 := Iff.rfl

/-- The empty set belongs to `closedIntervalUnionClass α ℓ` for every $\ell \in \mathbb{N}$. -/
theorem empty_mem_closedIntervalUnionClass (ℓ : ℕ) :
    (∅ : Set α) ∈ closedIntervalUnionClass α ℓ := ⟨∅, Nat.zero_le ℓ, by simp⟩

/-- Every union of at most $\ell$ closed intervals belongs to `closedIntervalUnionClass α ℓ`. -/
theorem biUnion_Icc_mem_closedIntervalUnionClass {ℓ : ℕ} {P : Finset (α × α)} (hP : P.card ≤ ℓ) :
    (⋃ p ∈ P, Set.Icc p.1 p.2) ∈ closedIntervalUnionClass α ℓ := ⟨P, hP, rfl⟩

/-- Monotonicity of `closedIntervalUnionClass` in $\ell_1 \le \ell_2$. -/
theorem closedIntervalUnionClass_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    closedIntervalUnionClass α ℓ₁ ⊆ closedIntervalUnionClass α ℓ₂ :=
  fun _ ⟨P, hP, hEq⟩ ↦ ⟨P, hP.trans hℓ, hEq⟩

/-- Inclusion `closedIntervalUnionClass α ℓ ⊆ ordConnectedUnionClass α ℓ`. -/
theorem closedIntervalUnionClass_subset_ordConnectedUnionClass (ℓ : ℕ) :
    closedIntervalUnionClass α ℓ ⊆ ordConnectedUnionClass α ℓ :=
  fun _ ⟨_, hP, hEq⟩ ↦ hEq ▸ biUnion_Icc_mem_ordConnectedUnionClass hP

end OrdConnectedUnionDefs

section OrdConnectedUnionVCDim

/-- **VC dimension bound for $\ell$-component order-connected unions**: on any linearly ordered
type $\alpha$, `ordConnectedUnionClass α ℓ` has Vapnik–Chervonenkis dimension at most $2 \ell$. -/
theorem hasVCDimLe_ordConnectedUnionClass (α : Type*) [LinearOrder α] (ℓ : ℕ) :
    HasVCDimLe (ordConnectedUnionClass α ℓ) (2 * ℓ) := by
  rw [hasVCDimLe_iff]; intro U hU hshat
  let e : Fin (2 * ℓ + 1) ↪o α := U.orderEmbOfFin hU
  let evenIdx : Fin (ℓ + 1) → Fin (2 * ℓ + 1) := fun j ↦ ⟨2 * j.val, by omega⟩
  let T : Set α := Set.range (fun j : Fin (ℓ + 1) ↦ e (evenIdx j))
  have hT_sub : T ⊆ (U : Set α) := by
    rintro _ ⟨j, rfl⟩; exact Finset.mem_coe.mpr (U.orderEmbOfFin_mem hU (evenIdx j))
  obtain ⟨A, hA_mem, hUA⟩ := shattersSet_iff.mp hshat hT_sub
  obtain ⟨S, hScard, hOrd, rfl⟩ := mem_ordConnectedUnionClass_iff.mp hA_mem
  have hex_comp : ∀ j : Fin (ℓ + 1), ∃ I : {I // I ∈ S}, e (evenIdx j) ∈ I.val := fun j ↦ by
    have hmem : e (evenIdx j) ∈ (U : Set α) ∩ ⋃ I ∈ S, I := hUA.symm ▸ ⟨j, rfl⟩
    obtain ⟨I, hIS, hxI⟩ := Set.mem_iUnion₂.mp hmem.2
    exact ⟨⟨I, hIS⟩, hxI⟩
  choose comp hcomp using hex_comp
  have hcard_lt : Fintype.card {I // I ∈ S} < Fintype.card (Fin (ℓ + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; omega
  obtain ⟨j₁, j₂, hj_ne, hcomp_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt comp hcard_lt
  have hwlog : ∀ a b : Fin (ℓ + 1), a < b → comp a = comp b → False := fun a b hab heq ↦ by
    have hab_val : a.val < b.val := hab
    let mid : Fin (2 * ℓ + 1) := ⟨2 * a.val + 1, by have := b.isLt; omega⟩
    have hle1 : e (evenIdx a) ≤ e mid := e.monotone (Fin.mk_le_mk.mpr (by omega))
    have hle2 : e mid ≤ e (evenIdx b) := e.monotone (Fin.mk_le_mk.mpr (by omega))
    have hmid_I : e mid ∈ (comp a).val :=
      (hOrd (comp a).val (comp a).property).out (hcomp a) (heq ▸ hcomp b) ⟨hle1, hle2⟩
    have hmid_U : e mid ∈ (U : Set α) := Finset.mem_coe.mpr (U.orderEmbOfFin_mem hU mid)
    have hmid_T : e mid ∈ T :=
        hUA ▸ ⟨hmid_U, Set.mem_iUnion₂.mpr ⟨(comp a).val, (comp a).property, hmid_I⟩⟩
    obtain ⟨k, hk⟩ := hmid_T
    have hval_eq : 2 * k.val = 2 * a.val + 1 := congrArg Fin.val (e.injective hk)
    omega
  exact (lt_or_gt_of_ne hj_ne).elim (fun hlt ↦ hwlog j₁ j₂ hlt hcomp_eq)
    fun hgt ↦ hwlog j₂ j₁ hgt hcomp_eq.symm

/-- **VC dimension bound for $\ell$-closed-interval unions**: on any linearly ordered type
$\alpha$, `closedIntervalUnionClass α ℓ` has Vapnik–Chervonenkis dimension at most $2 \ell$. -/
theorem hasVCDimLe_closedIntervalUnionClass (α : Type*) [LinearOrder α] (ℓ : ℕ) :
    HasVCDimLe (closedIntervalUnionClass α ℓ) (2 * ℓ) :=
  (hasVCDimLe_ordConnectedUnionClass α ℓ).mono_left
    (closedIntervalUnionClass_subset_ordConnectedUnionClass ℓ)

/-- Every $2 \ell$-element `Finset` in a linear order $\alpha$ is shattered by
`closedIntervalUnionClass α ℓ`. -/
theorem shattersSet_closedIntervalUnionClass_of_card_eq_two_mul {α : Type*} [LinearOrder α]
    {ℓ : ℕ} {U : Finset α} (hU : U.card = 2 * ℓ) :
    ShattersSet (closedIntervalUnionClass α ℓ) (U : Set α) := by
  classical
  rw [shattersSet_iff]; intro T hT
  let e : Fin (2 * ℓ) ↪o α := U.orderEmbOfFin hU
  let iL : Fin ℓ → Fin (2 * ℓ) := fun j ↦ ⟨2 * j.val, by omega⟩
  let iR : Fin ℓ → Fin (2 * ℓ) := fun j ↦ ⟨2 * j.val + 1, by omega⟩
  let J : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ e (iL j) ∈ T ∨ e (iR j) ∈ T
  let pairOf : Fin ℓ → α × α := fun j ↦
    if e (iL j) ∈ T then
      if e (iR j) ∈ T then (e (iL j), e (iR j)) else (e (iL j), e (iL j))
    else (e (iR j), e (iR j))
  let P : Finset (α × α) := J.image pairOf
  have hP_card : P.card ≤ ℓ :=
    Finset.card_image_le.trans ((Finset.card_le_univ J).trans_eq (by simp))
  refine ⟨⋃ p ∈ P, Set.Icc p.1 p.2, biUnion_Icc_mem_closedIntervalUnionClass hP_card, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_iUnion, Finset.mem_image, exists_prop, P]
  constructor
  · rintro ⟨hxU, _, ⟨j, hjJ, rfl⟩, hxIcc⟩
    have hx_range : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin U hU]; exact hxU
    obtain ⟨m, rfl⟩ := hx_range
    have hj_or : e (iL j) ∈ T ∨ e (iR j) ∈ T := (Finset.mem_filter.mp hjJ).2
    by_cases hL : e (iL j) ∈ T <;> by_cases hR : e (iR j) ∈ T
    · simp only [pairOf, hL, hR, ↓reduceIte, Set.mem_Icc, e.le_iff_le] at hxIcc
      have hval : m.val = 2 * j.val ∨ m.val = 2 * j.val + 1 := by
        change 2 * j.val ≤ m.val ∧ m.val ≤ 2 * j.val + 1 at hxIcc; omega
      exact hval.elim (fun hmL ↦ (show m = iL j from Fin.ext hmL) ▸ hL)
        fun hmR ↦ (show m = iR j from Fin.ext hmR) ▸ hR
    · simp only [pairOf, hL, hR, ↓reduceIte, Set.Icc_self, Set.mem_singleton_iff] at hxIcc
      exact hxIcc ▸ hL
    · simp only [pairOf, hL, ↓reduceIte, Set.Icc_self, Set.mem_singleton_iff] at hxIcc
      exact hxIcc ▸ hR
    · exact False.elim (hj_or.elim hL hR)
  · intro hxT
    have hxU : x ∈ U := Finset.mem_coe.mp (hT hxT)
    have hx_range : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin U hU]; exact hxU
    obtain ⟨m, rfl⟩ := hx_range
    let j : Fin ℓ := ⟨m.val / 2, by omega⟩
    have hm_split : m = iL j ∨ m = iR j :=
      (Nat.mod_two_eq_zero_or_one m.val).imp (fun _ ↦ Fin.ext (by dsimp [iL, j]; omega))
        fun _ ↦ Fin.ext (by dsimp [iR, j]; omega)
    have hjJ : j ∈ J := Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hm_split.elim (fun h ↦ Or.inl (h ▸ hxT)) fun h ↦ Or.inr (h ▸ hxT)⟩
    refine ⟨hxU, pairOf j, ⟨j, hjJ, rfl⟩, ?_⟩
    rcases hm_split with hm | hm
    · rw [hm] at hxT ⊢
      by_cases hR : e (iR j) ∈ T
      · simp only [pairOf, hxT, hR, ↓reduceIte, Set.mem_Icc, le_rfl, true_and, e.le_iff_le]
        exact Fin.mk_le_mk.mpr (by omega)
      · simp [pairOf, hxT, hR]
    · rw [hm] at hxT ⊢
      by_cases hL : e (iL j) ∈ T
      · simp only [pairOf, hL, hxT, ↓reduceIte, Set.mem_Icc, le_rfl, and_true, e.le_iff_le]
        exact Fin.mk_le_mk.mpr (by omega)
      · simp [pairOf, hL]

/-- Every $2 \ell$-element `Finset` in a linear order $\alpha$ is shattered by
`ordConnectedUnionClass α ℓ`. -/
theorem shattersSet_ordConnectedUnionClass_of_card_eq_two_mul {α : Type*} [LinearOrder α]
    {ℓ : ℕ} {U : Finset α} (hU : U.card = 2 * ℓ) :
    ShattersSet (ordConnectedUnionClass α ℓ) (U : Set α) :=
  (shattersSet_closedIntervalUnionClass_of_card_eq_two_mul hU).mono_left
    (closedIntervalUnionClass_subset_ordConnectedUnionClass ℓ)

private lemma card_filter_lt_fin {k m : ℕ} (hmk : m ≤ k) :
    (Finset.univ.filter fun x : Fin k ↦ x.val < m).card = m := by
  have heq : (Finset.univ.filter fun x : Fin k ↦ x.val < m) =
      (Finset.range m).attach.map
        ⟨fun i ↦ ⟨i.val, (Finset.mem_range.mp i.property).trans_le hmk⟩,
         fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach]
    exact ⟨fun hx ↦ ⟨⟨x.val, Finset.mem_range.mpr hx⟩, rfl⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_range.mp i.property⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- **Exact shattering sharpness on `Fin k`**: whenever $2 \ell \le k$, the initial $2 \ell$-point
set `{x : Fin k | x.val < 2 * ℓ}` is shattered by unions of at most $\ell$ closed intervals
`Set.Icc a b`. -/
theorem shattersSet_closedIntervalUnionClass_fin {ℓ k : ℕ} (hℓk : 2 * ℓ ≤ k) :
    ShattersSet (closedIntervalUnionClass (Fin k) ℓ) {x : Fin k | x.val < 2 * ℓ} := by
  let U : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ x.val < 2 * ℓ
  have hcoe : (U : Set (Fin k)) = {x : Fin k | x.val < 2 * ℓ} := by ext x; simp [U]
  rw [← hcoe]
  exact shattersSet_closedIntervalUnionClass_of_card_eq_two_mul (card_filter_lt_fin hℓk)

/-- Whenever $2 \ell \le k$, `{x : Fin k | x.val < 2 * ℓ}` is shattered by
`ordConnectedUnionClass (Fin k) ℓ`. -/
theorem shattersSet_ordConnectedUnionClass_fin {ℓ k : ℕ} (hℓk : 2 * ℓ ≤ k) :
    ShattersSet (ordConnectedUnionClass (Fin k) ℓ) {x : Fin k | x.val < 2 * ℓ} :=
  (shattersSet_closedIntervalUnionClass_fin hℓk).mono_left
    (closedIntervalUnionClass_subset_ordConnectedUnionClass ℓ)

/-- Whenever $1 \le \ell$ and $2 \ell \le k$, `closedIntervalUnionClass (Fin k) ℓ` does not have
Vapnik–Chervonenkis dimension at most $2 \ell - 1$. -/
theorem not_hasVCDimLe_closedIntervalUnionClass_fin {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : 2 * ℓ ≤ k) :
    ¬ HasVCDimLe (closedIntervalUnionClass (Fin k) ℓ) (2 * ℓ - 1) := fun hvc ↦ by
  let U : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ x.val < 2 * ℓ
  exact hasVCDimLe_iff.mp hvc U (by rw [card_filter_lt_fin hℓk]; omega)
    (shattersSet_closedIntervalUnionClass_of_card_eq_two_mul (card_filter_lt_fin hℓk))

/-- Whenever $1 \le \ell$ and $2 \ell \le k$, `ordConnectedUnionClass (Fin k) ℓ` does not have
Vapnik–Chervonenkis dimension at most $2 \ell - 1$. -/
theorem not_hasVCDimLe_ordConnectedUnionClass_fin {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : 2 * ℓ ≤ k) :
    ¬ HasVCDimLe (ordConnectedUnionClass (Fin k) ℓ) (2 * ℓ - 1) :=
  fun hvc ↦ not_hasVCDimLe_closedIntervalUnionClass_fin hℓ hℓk
    (hvc.mono_left (closedIntervalUnionClass_subset_ordConnectedUnionClass ℓ))

end OrdConnectedUnionVCDim

end ProbabilityTheory
