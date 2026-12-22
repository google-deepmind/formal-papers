module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.Multivariate.Basic

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Multivariate Copula Measures, Marginals, and Sklar's Theorem

This module constructs the canonical Borel probability measure `MultivariateCopula.measure` on
`Fin d → ℝ` associated with any multivariate `d`-copula `C : MultivariateCopula d` for `d ≥ 1`
(`[NeZero d]`), establishes its uniform atomless marginals, strict and weak sublevel identities,
uniqueness, canonical evaluations (`indep` and `frechetUpper`), and proves the multivariate Sklar
representation and uniqueness theorem for Borel probability measures on `Fin d → ℝ` with atomless
one-dimensional marginals.

## Main declarations

* `ProbabilityTheory.hyperrectVol_zero_left`: grounded hyperrectangle `C`-volume from the origin.
* `ProbabilityTheory.MultivariateCopula.unitProbMeasure`,
  `ProbabilityTheory.MultivariateCopula.unitProbMeasure_measureReal_forall_le`,
  `ProbabilityTheory.MultivariateCopula.unitProbMeasure_measureReal_forall_lt`: weak cluster limit
  probability measure on `Fin d → unitInterval` obtained by Prokhorov compactness of discrete grid
  measures, together with its weak and strict sublevel CDF evaluations.
* `ProbabilityTheory.MultivariateCopula.measure`,
  `ProbabilityTheory.MultivariateCopula.measure_def`,
  `ProbabilityTheory.MultivariateCopula.instIsProbabilityMeasureMeasure`,
  `ProbabilityTheory.MultivariateCopula.measureReal_Iic`,
  `ProbabilityTheory.MultivariateCopula.measureReal_forall_le`,
  `ProbabilityTheory.MultivariateCopula.measureReal_forall_lt`: canonical Borel probability measure
  on `Fin d → ℝ` and its sublevel identities.
* `ProbabilityTheory.isPiSystem_Iic_pi`, `ProbabilityTheory.generateFrom_Iic_pi`,
  `ProbabilityTheory.eq_of_forall_measureReal_Iic_eq`,
  `ProbabilityTheory.MultivariateCopula.eq_measure_iff_forall_Iic`,
  `ProbabilityTheory.MultivariateCopula.measure_injective`: `π`-system generation and uniqueness on
  `Fin d → ℝ`.
* `ProbabilityTheory.MultivariateCopula.ae_mem_Icc_measure`,
  `ProbabilityTheory.MultivariateCopula.map_eval_measure`,
  `ProbabilityTheory.MultivariateCopula.instNullSingletonClassMapEval`,
  `ProbabilityTheory.MultivariateCopula.measure_eval_eq_zero`,
  `ProbabilityTheory.MultivariateCopula.ae_mem_Ioo_measure`,
  `ProbabilityTheory.MultivariateCopula.measureReal_sublevel_le`,
  `ProbabilityTheory.MultivariateCopula.measureReal_sublevel_lt`: uniform atomless one-dimensional
  marginals and subset sublevel strict/weak identities.
* `ProbabilityTheory.MultivariateCopula.measure_indep`,
  `ProbabilityTheory.MultivariateCopula.measure_frechetUpper`: canonical measure identifications
  for `indep` and `frechetUpper`.
* `ProbabilityTheory.multivariateSklarCopula`,
  `ProbabilityTheory.multivariateSklarCopula_apply`,
  `ProbabilityTheory.measureReal_Iic_eq_multivariateSklarCopula`,
  `ProbabilityTheory.eq_multivariateSklarCopula_of_measureReal_Iic_eq`,
  `ProbabilityTheory.existsUnique_multivariateCopula_Iic`,
  `ProbabilityTheory.multivariateSklarCopula_measure`,
  `ProbabilityTheory.instNullSingletonClassMapEvalPi`,
  `ProbabilityTheory.multivariateSklarCopula_pi`,
  `ProbabilityTheory.isProbabilityMeasure_map_pi_map`,
  `ProbabilityTheory.nullSingletonClass_map_eval_pi_map`,
  `ProbabilityTheory.multivariateSklarCopula_map_pi_map`,
  `ProbabilityTheory.measureReal_Iic_dirac_eq_copula_cdfUnit`: multivariate Sklar representation,
  uniqueness, strict monotone invariance, and atomic non-uniqueness witness.

## References

* Enrique de Amo, David García-Fernández, José Juan Quesada-Molina, Manuel Úbeda-Flores,
  *Modeling directional monotonicity with copulas*, arXiv:2501.03350 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Grid Telescoping and Discrete Grid Probability Measures -/

private lemma sum_finset_split {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (k : ι) (f : Finset ι → G) :
    ∑ S : Finset ι, f S = ∑ T ∈ (Finset.univ.erase k).powerset, (f T + f (insert k T)) := by
  conv_lhs =>
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]

private lemma hyperrectVol_update_telescope {d : ℕ} (F : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) (j : Fin d) (t : ℕ → unitInterval) (N : ℕ) :
    ∑ r ∈ Finset.range N,
        hyperrectVol F (Function.update a j (t r)) (Function.update b j (t (r + 1))) =
      hyperrectVol F (Function.update a j (t 0)) (Function.update b j (t N)) := by
  have hterm (r : ℕ) :
      hyperrectVol F (Function.update a j (t r)) (Function.update b j (t (r + 1))) =
        ∑ T ∈ (Finset.univ.erase j).powerset, (-1 : ℝ) ^ T.card *
          (F (Function.update (boxVertex a b T) j (t (r + 1))) -
            F (Function.update (boxVertex a b T) j (t r))) := by
    rw [hyperrectVol_def, sum_finset_split j]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hjT := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase j _)
    have hv0 : boxVertex (Function.update a j (t r)) (Function.update b j (t (r + 1))) T =
        Function.update (boxVertex a b T) j (t (r + 1)) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> simp [boxVertex_apply, *]
    have hv1 :
        boxVertex (Function.update a j (t r)) (Function.update b j (t (r + 1))) (insert j T) =
          Function.update (boxVertex a b T) j (t r) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> simp [boxVertex_apply, *]
    rw [Finset.card_insert_of_notMem hjT, pow_succ, hv0, hv1]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have htel :
      ∑ T ∈ (Finset.univ.erase j).powerset, ∑ r ∈ Finset.range N,
          (-1 : ℝ) ^ T.card *
            (F (Function.update (boxVertex a b T) j (t (r + 1))) -
              F (Function.update (boxVertex a b T) j (t r))) =
        ∑ T ∈ (Finset.univ.erase j).powerset,
          ((-1 : ℝ) ^ T.card * F (Function.update (boxVertex a b T) j (t N)) +
            (-1 : ℝ) ^ (insert j T).card * F (Function.update (boxVertex a b T) j (t 0))) := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hjT := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase j _)
    rw [← Finset.mul_sum,
      Finset.sum_range_sub (fun r ↦ F (Function.update (boxVertex a b T) j (t r))) N,
      Finset.card_insert_of_notMem hjT, pow_succ]
    ring
  rw [htel, hyperrectVol_def, sum_finset_split j]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hjT := Finset.notMem_of_mem_powerset_of_notMem hT (Finset.notMem_erase j _)
  have hv0 : boxVertex (Function.update a j (t 0)) (Function.update b j (t N)) T =
      Function.update (boxVertex a b T) j (t N) := by
    ext i; rcases eq_or_ne i j with rfl | hij <;> simp [boxVertex_apply, *]
  have hv1 : boxVertex (Function.update a j (t 0)) (Function.update b j (t N)) (insert j T) =
      Function.update (boxVertex a b T) j (t 0) := by
    ext i; rcases eq_or_ne i j with rfl | hij <;> simp [boxVertex_apply, *]
  rw [hv0, hv1]

/-- For every `d`-copula `C` and `u : Fin d → unitInterval`, the hyperrectangle volume of `[0, u]`
equals `C u`. -/
theorem hyperrectVol_zero_left {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    hyperrectVol C 0 u = C u := by
  rw [hyperrectVol_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  have hzero : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
      (-1 : ℝ) ^ S.card * C (boxVertex 0 u S) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨i, hiS⟩ := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hS)
    rw [C.map_eq_zero_of_apply_eq_zero (i := i) (by simp [boxVertex_apply, hiS]), mul_zero]
  rw [hzero, add_zero, Finset.card_empty, pow_zero, one_mul, boxVertex_empty]

private def gridPoint (m n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((n : ℝ) / ((m : ℝ) + 1))

private lemma gridPoint_zero (m : ℕ) : gridPoint m 0 = 0 := by
  simp [gridPoint]

private lemma coe_gridPoint_of_le {m n : ℕ} (hn : n ≤ m + 1) :
    (gridPoint m n : ℝ) = (n : ℝ) / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmem : (n : ℝ) / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg n) hm.le, div_le_one_of_le₀ (by exact_mod_cast hn) hm.le⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma gridPoint_eq_one (m : ℕ) : gridPoint m (m + 1) = 1 := by
  ext; rw [coe_gridPoint_of_le le_rfl]; push_cast; exact div_self (by positivity)

private lemma gridPoint_mono (m : ℕ) : Monotone (gridPoint m) := fun _ _ h ↦
  Set.monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

private def gridLower {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : Fin d → unitInterval :=
  fun i ↦ gridPoint m (k i)

private def gridUpper {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) : Fin d → unitInterval :=
  fun i ↦ gridPoint m ((k i : ℕ) + 1)

private lemma gridLower_le_gridUpper {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1)) :
    gridLower m k ≤ gridUpper m k := fun _ ↦ gridPoint_mono m (Nat.le_succ _)

private def gridCellWeight {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (k : Fin d → Fin (m + 1)) : ℝ :=
  hyperrectVol C (gridLower m k) (gridUpper m k)

private lemma gridCellWeight_nonneg {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (k : Fin d → Fin (m + 1)) : 0 ≤ gridCellWeight C m k :=
  C.hyperrectVol_nonneg (gridLower_le_gridUpper m k)

private lemma sum_gridCellWeight_filter_subset {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (N : Fin d → ℕ) (hN : ∀ i, N i ≤ m + 1) :
    ∀ (S : Finset (Fin d)) (k₀ : Fin d → Fin (m + 1)),
      ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
          (∀ i ∈ S, (k i : ℕ) < N i) ∧ (∀ i ∉ S, k i = k₀ i)), gridCellWeight C m k =
        hyperrectVol C
          (fun i ↦ if i ∈ S then 0 else gridPoint m (k₀ i))
          (fun i ↦ if i ∈ S then gridPoint m (N i) else gridPoint m ((k₀ i : ℕ) + 1)) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k₀
    have hfilt : Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
        (∀ i ∈ (∅ : Finset (Fin d)), (k i : ℕ) < N i) ∧
          (∀ i ∉ (∅ : Finset (Fin d)), k i = k₀ i)) = {k₀} := by
      ext k; simp [funext_iff]
    rw [hfilt, Finset.sum_singleton]
    rfl
  | @insert j T hjT ih =>
    intro k₀
    let U (r : Fin (m + 1)) : Finset (Fin d → Fin (m + 1)) :=
      Finset.univ.filter (fun k ↦
        (∀ i ∈ T, (k i : ℕ) < N i) ∧ (∀ i ∉ T, k i = Function.update k₀ j r i))
    let R : Finset (Fin (m + 1)) := Finset.univ.filter (fun r ↦ (r : ℕ) < N j)
    have hdisj : (R : Set (Fin (m + 1))).PairwiseDisjoint U := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk1 hk2
      have hk1' := (Finset.mem_filter.mp hk1).2.2 j hjT
      have hk2' := (Finset.mem_filter.mp hk2).2.2 j hjT
      simp only [Function.update_self] at hk1' hk2'
      exact hne (hk1'.symm.trans hk2')
    have hbiUnion : R.biUnion U = Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
        (∀ i ∈ insert j T, (k i : ℕ) < N i) ∧ (∀ i ∉ insert j T, k i = k₀ i)) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or, U, R]
      refine ⟨fun ⟨r, hr, hkT, hk_not⟩ ↦ ⟨fun i hi ↦ ?_, fun i ⟨hij, hiT⟩ ↦ ?_⟩,
        fun ⟨hk_ins, hk_not⟩ ↦ ⟨k j, hk_ins j (Or.inl rfl), fun i hiT ↦ hk_ins i (Or.inr hiT),
          fun i hiT ↦ ?_⟩⟩
      · rcases hi with rfl | hiT
        · rwa [hk_not i hjT, Function.update_self]
        · exact hkT i hiT
      · rw [hk_not i hiT, Function.update_of_ne hij]
      · rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, hk_not i ⟨hij, hiT⟩]
    rw [← hbiUnion, Finset.sum_biUnion hdisj]
    have hsum_range :
        ∑ r ∈ R, (∑ k ∈ U r, gridCellWeight C m k) =
          ∑ r ∈ Finset.range (N j),
            if hr : r < m + 1 then ∑ k ∈ U ⟨r, hr⟩, gridCellWeight C m k else 0 := by
      refine Finset.sum_bij (fun r _ ↦ (r : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro r hr
        have hr_lt := Finset.mem_range.mp hr
        exact ⟨⟨r, hr_lt.trans_le (hN j)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, rfl⟩
      · intro r _; simp [r.isLt]
    rw [hsum_range]
    let a : Fin d → unitInterval := fun i ↦ if i ∈ T then 0 else gridPoint m (k₀ i)
    let b : Fin d → unitInterval := fun i ↦ if i ∈ T then gridPoint m (N i) else
      gridPoint m ((k₀ i : ℕ) + 1)
    have hinner :
        ∑ r ∈ Finset.range (N j),
            (if hr : r < m + 1 then ∑ k ∈ U ⟨r, hr⟩, gridCellWeight C m k else 0) =
          ∑ r ∈ Finset.range (N j),
            hyperrectVol C (Function.update a j (gridPoint m r))
              (Function.update b j (gridPoint m (r + 1))) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m + 1 := (Finset.mem_range.mp hr).trans_le (hN j)
      simp only [hrm, ↓reduceDIte]
      have hih := ih (Function.update k₀ j ⟨r, hrm⟩)
      change ∑ k ∈ U ⟨r, hrm⟩, gridCellWeight C m k = _ at hih
      rw [hih]
      have ha : (fun i ↦ if i ∈ T then 0 else gridPoint m (Function.update k₀ j ⟨r, hrm⟩ i)) =
          Function.update a j (gridPoint m r) := by
        ext i; rcases eq_or_ne i j with rfl | hij <;> simp [a, *]
      have hb :
          (fun i ↦ if i ∈ T then gridPoint m (N i) else
              gridPoint m ((Function.update k₀ j ⟨r, hrm⟩ i : ℕ) + 1)) =
            Function.update b j (gridPoint m (r + 1)) := by
        ext i; rcases eq_or_ne i j with rfl | hij <;> simp [b, *]
      rw [ha, hb]
    rw [hinner, hyperrectVol_update_telescope]
    have ha' : Function.update a j (gridPoint m 0) =
        fun i ↦ if i ∈ insert j T then 0 else gridPoint m (k₀ i) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> simp [a, gridPoint_zero, *]
    have hb' : Function.update b j (gridPoint m (N j)) =
        fun i ↦ if i ∈ insert j T then gridPoint m (N i) else gridPoint m ((k₀ i : ℕ) + 1) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> simp [b, *]
    rw [ha', hb']

private lemma sum_gridCellWeight_lt {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (N : Fin d → ℕ) (hN : ∀ i, N i ≤ m + 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦ ∀ i, (k i : ℕ) < N i),
        gridCellWeight C m k =
      C (fun i ↦ gridPoint m (N i)) := by
  have hfilt :
      Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
          (∀ i ∈ (Finset.univ : Finset (Fin d)), (k i : ℕ) < N i) ∧
            (∀ i ∉ (Finset.univ : Finset (Fin d)), k i = 0)) =
        Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦ ∀ i, (k i : ℕ) < N i) := by
    ext k; simp
  rw [← hfilt, sum_gridCellWeight_filter_subset C m N hN Finset.univ (fun _ ↦ 0)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact hyperrectVol_zero_left C (fun i ↦ gridPoint m (N i))

private lemma sum_gridCellWeight_univ {d : ℕ} [NeZero d] (C : MultivariateCopula d) (m : ℕ) :
    ∑ k : Fin d → Fin (m + 1), gridCellWeight C m k = 1 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin d → Fin (m + 1) ↦ ∀ i, (k i : ℕ) < m + 1) = Finset.univ := by
    ext k; simp [Nat.le_of_lt_succ (Fin.isLt _)]
  have h := sum_gridCellWeight_lt C m (fun _ ↦ m + 1) (fun _ ↦ le_rfl)
  rw [hfilt] at h
  rw [h, show (fun _ : Fin d ↦ gridPoint m (m + 1)) = 1 from funext fun _ ↦ gridPoint_eq_one m,
    C.map_one]

private def gridMeasure {d : ℕ} (C : MultivariateCopula d) (m : ℕ) :
    Measure (Fin d → unitInterval) :=
  ∑ k : Fin d → Fin (m + 1),
    ENNReal.ofReal (gridCellWeight C m k) • Measure.dirac (gridUpper m k)

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma isProbabilityMeasure_gridMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (m : ℕ) : IsProbabilityMeasure (gridMeasure C m) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [gridMeasure, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ gridCellWeight_nonneg C m k),
    sum_gridCellWeight_univ, ENNReal.ofReal_one]

private def gridProbMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d) (m : ℕ) :
    ProbabilityMeasure (Fin d → unitInterval) :=
  ⟨gridMeasure C m, isProbabilityMeasure_gridMeasure C m⟩

private lemma measurableSet_forall_le {d : ℕ} (v : Fin d → unitInterval) :
    MeasurableSet {x : Fin d → unitInterval | ∀ i, x i ≤ v i} := by
  have heq : {x : Fin d → unitInterval | ∀ i, x i ≤ v i} =
      ⋂ i : Fin d, (fun x : Fin d → unitInterval ↦ x i) ⁻¹' Set.Iic (v i) := by ext; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (measurable_pi_apply i)

private lemma measurableSet_forall_lt {d : ℕ} (v : Fin d → unitInterval) :
    MeasurableSet {x : Fin d → unitInterval | ∀ i, x i < v i} := by
  have heq : {x : Fin d → unitInterval | ∀ i, x i < v i} =
      ⋂ i : Fin d, (fun x : Fin d → unitInterval ↦ x i) ⁻¹' Set.Iio (v i) := by ext; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Iio.preimage (measurable_pi_apply i)

private lemma floor_mul_unitInterval_le (m : ℕ) (u : unitInterval) :
    Nat.floor (((m : ℝ) + 1) * (u : ℝ)) ≤ m + 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : ((m : ℝ) + 1) * (u : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith [unitInterval.le_one u]
  exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast (m + 1))

private lemma gridUpper_le_iff {d : ℕ} (m : ℕ) (k : Fin d → Fin (m + 1))
    (v : Fin d → unitInterval) :
    (∀ i, gridUpper m k i ≤ v i) ↔
      ∀ i, (k i : ℕ) < Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) := by
  refine forall_congr' fun i ↦ ?_
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hprod_nn : 0 ≤ ((m : ℝ) + 1) * (v i : ℝ) := mul_nonneg hm.le (unitInterval.nonneg (v i))
  rw [← Subtype.coe_le_coe, gridUpper, coe_gridPoint_of_le (Nat.add_one_le_iff.mpr (k i).isLt),
    div_le_iff₀ hm, mul_comm (v i : ℝ), ← Nat.le_floor_iff hprod_nn, Nat.add_one_le_iff]

private lemma gridMeasure_real_forall_le {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (v : Fin d → unitInterval) :
    (gridMeasure C m).real {x : Fin d → unitInterval | ∀ i, x i ≤ v i} =
      C (fun i ↦ gridPoint m (Nat.floor (((m : ℝ) + 1) * (v i : ℝ)))) := by
  let A : Set (Fin d → unitInterval) := {x | ∀ i, x i ≤ v i}
  have hA : MeasurableSet A := measurableSet_forall_le v
  have hN : ∀ i, Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) ≤ m + 1 :=
    fun i ↦ floor_mul_unitInterval_le m (v i)
  rw [measureReal_def, gridMeasure, measure_finset_sum_apply]
  have hsum : ∑ k : Fin d → Fin (m + 1),
        (ENNReal.ofReal (gridCellWeight C m k) • Measure.dirac (gridUpper m k)) A =
      ENNReal.ofReal (∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (m + 1) ↦
          ∀ i, (k i : ℕ) < Nat.floor (((m : ℝ) + 1) * (v i : ℝ))),
        gridCellWeight C m k) := by
    have h1 : ∀ k : Fin d → Fin (m + 1),
        (ENNReal.ofReal (gridCellWeight C m k) • Measure.dirac (gridUpper m k)) A =
          if ∀ i, (k i : ℕ) < Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) then
            ENNReal.ofReal (gridCellWeight C m k)
          else 0 := fun k ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases hmem : gridUpper m k ∈ A
      · have hk : ∀ i, (k i : ℕ) < Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) :=
          (gridUpper_le_iff m k v).mp hmem
        simp [hmem, hk]
      · have hnk : ¬ ∀ i, (k i : ℕ) < Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) := by
          rwa [← gridUpper_le_iff m k v]
        simp [hmem, hnk]
    simp_rw [h1, ← Finset.sum_filter]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ gridCellWeight_nonneg C m k)).symm
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ gridCellWeight_nonneg C m k)]
  exact sum_gridCellWeight_lt C m _ hN

private lemma gridMeasure_real_forall_le_le {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (v : Fin d → unitInterval) :
    (gridMeasure C m).real {x : Fin d → unitInterval | ∀ i, x i ≤ v i} ≤ C v := by
  rw [gridMeasure_real_forall_le]
  refine C.mono fun i ↦ ?_
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) : ℝ) ≤ ((m : ℝ) + 1) * (v i : ℝ) :=
    Nat.floor_le (mul_nonneg hm.le (unitInterval.nonneg (v i)))
  rw [← Subtype.coe_le_coe, coe_gridPoint_of_le (floor_mul_unitInterval_le m (v i)),
    div_le_iff₀ hm]
  linarith

private lemma le_gridMeasure_real_forall_le {d : ℕ} (C : MultivariateCopula d) (m : ℕ)
    (v : Fin d → unitInterval) :
    C v - (d : ℝ) / ((m : ℝ) + 1) ≤
      (gridMeasure C m).real {x : Fin d → unitInterval | ∀ i, x i ≤ v i} := by
  rw [gridMeasure_real_forall_le]
  let w : Fin d → unitInterval := fun i ↦ gridPoint m (Nat.floor (((m : ℝ) + 1) * (v i : ℝ)))
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcoord (i : Fin d) : |(v i : ℝ) - (w i : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
    have h1 : (Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) : ℝ) ≤ ((m : ℝ) + 1) * (v i : ℝ) :=
      Nat.floor_le (mul_nonneg hm.le (unitInterval.nonneg (v i)))
    have h2 : ((m : ℝ) + 1) * (v i : ℝ) < (Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hw_coe : (w i : ℝ) = (Nat.floor (((m : ℝ) + 1) * (v i : ℝ)) : ℝ) / ((m : ℝ) + 1) :=
      coe_gridPoint_of_le (floor_mul_unitInterval_le m (v i))
    have hw_le : (w i : ℝ) ≤ (v i : ℝ) := by rw [hw_coe, div_le_iff₀ hm]; linarith
    have hv_le : (v i : ℝ) - (w i : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      rw [hw_coe, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hw_le)]
    exact hv_le
  have hlip : C v - C w ≤ (d : ℝ) / ((m : ℝ) + 1) := by
    calc C v - C w ≤ |C v - C w| := le_abs_self _
      _ ≤ ∑ i : Fin d, |(v i : ℝ) - (w i : ℝ)| := C.abs_sub_le w v
      _ ≤ ∑ _i : Fin d, (1 / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) / ((m : ℝ) + 1) := by simp [div_eq_mul_inv]
  linarith

namespace MultivariateCopula

/-! ### 2. Weak Compactness Limit Measure on `Fin d → unitInterval` -/

private lemma exists_unitProbMeasure_tendsto {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    ∃ (μ : ProbabilityMeasure (Fin d → unitInterval)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ gridProbMeasure C (φ n)) atTop (𝓝 μ) := by
  obtain ⟨μ, _, φ, hφ, hlim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (gridProbMeasure C n))
  exact ⟨μ, φ, hφ, hlim⟩

/-- Canonical Borel probability measure on `Fin d → unitInterval` (`d ≥ 1`) extracted as a weak
subsequential cluster limit of the discrete grid measures of `C`. -/
def unitProbMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    ProbabilityMeasure (Fin d → unitInterval) :=
  (exists_unitProbMeasure_tendsto C).choose

private lemma unitProbMeasure_spec {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ gridProbMeasure C (φ n)) atTop (𝓝 C.unitProbMeasure) :=
  (exists_unitProbMeasure_tendsto C).choose_spec

private def upperTent {d : ℕ} (u : Fin d → unitInterval) (r : ℕ) :
    C(Fin d → unitInterval, ℝ) where
  toFun x := ∏ i : Fin d,
    (Set.projIcc 0 1 zero_le_one (1 - ((x i : ℝ) - (u i : ℝ)) * ((r : ℝ) + 1)) : ℝ)
  continuous_toFun := continuous_finsetProd _ fun i _ ↦
    continuous_subtypeVal.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        (continuous_const.sub (((continuous_subtypeVal.comp
          (continuous_apply i)).sub continuous_const).mul continuous_const)))

private lemma upperTent_nonneg {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    (x : Fin d → unitInterval) : 0 ≤ upperTent u r x := by
  dsimp only [upperTent, ContinuousMap.coe_mk]
  exact Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _

private lemma upperTent_le_one {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    (x : Fin d → unitInterval) : upperTent u r x ≤ 1 := by
  dsimp only [upperTent, ContinuousMap.coe_mk]
  exact Finset.prod_le_one₀ (fun _ _ ↦ unitInterval.nonneg _) fun _ _ ↦ unitInterval.le_one _

private lemma upperTent_eq_one {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    {x : Fin d → unitInterval} (hx : ∀ i, x i ≤ u i) : upperTent u r x = 1 := by
  dsimp only [upperTent, ContinuousMap.coe_mk]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hge : 1 ≤ 1 - ((x i : ℝ) - (u i : ℝ)) * ((r : ℝ) + 1) := by
    have hsub : (x i : ℝ) - (u i : ℝ) ≤ 0 := sub_nonpos.mpr (hx i)
    nlinarith [show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity]
  simp [Set.projIcc_of_right_le zero_le_one hge]

private lemma upperTent_le_indicator {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    (x : Fin d → unitInterval) :
    upperTent u r x ≤ Set.indicator
      {y : Fin d → unitInterval |
        ∀ i, y i ≤ Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1))}
      (1 : (Fin d → unitInterval) → ℝ) x := by
  by_cases hx : ∀ i, x i ≤ Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1))
  · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact upperTent_le_one u r x
  · rw [Set.indicator_of_notMem hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    dsimp only [upperTent, ContinuousMap.coe_mk]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_ |>.le
    have hcoe : (Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1)) : ℝ) < (x i : ℝ) := hi
    have hlt1 : (Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1)) : ℝ) < 1 :=
      hcoe.trans_le (unitInterval.le_one (x i))
    rw [Set.coe_projIcc] at hcoe hlt1
    have hpos : 0 ≤ min 1 ((u i : ℝ) + 1 / ((r : ℝ) + 1)) :=
      le_min zero_le_one (add_nonneg (unitInterval.nonneg (u i)) (by positivity))
    rw [max_eq_right hpos] at hcoe hlt1
    have hlt_x : (u i : ℝ) + 1 / ((r : ℝ) + 1) < (x i : ℝ) := by
      by_cases h1 : 1 ≤ (u i : ℝ) + 1 / ((r : ℝ) + 1)
      · rw [min_eq_left h1] at hlt1; exact (lt_irrefl (1 : ℝ) hlt1).elim
      · rw [min_eq_right (le_of_not_ge h1)] at hcoe; exact hcoe
    have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hnonpos : 1 - ((x i : ℝ) - (u i : ℝ)) * ((r : ℝ) + 1) ≤ 0 := by
      have h1 : 1 / ((r : ℝ) + 1) < (x i : ℝ) - (u i : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hr).mp h1
      linarith
    simp [Set.projIcc_of_le_left zero_le_one hnonpos]

private lemma tendsto_upperTent {d : ℕ} (u : Fin d → unitInterval) (x : Fin d → unitInterval) :
    Tendsto (fun r ↦ upperTent u r x) atTop
      (𝓝 (Set.indicator {y : Fin d → unitInterval | ∀ i, y i ≤ u i}
        (1 : (Fin d → unitInterval) → ℝ) x)) := by
  by_cases hx : ∀ i, x i ≤ u i
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact tendsto_const_nhds.congr fun r ↦ (upperTent_eq_one u r hx).symm
  · rw [Set.indicator_of_notMem hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨R, hR⟩ := exists_nat_one_div_lt (sub_pos.mpr (Subtype.coe_lt_coe.mpr hi))
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩)
    symm
    dsimp only [upperTent, ContinuousMap.coe_mk]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h1 : 1 / ((r : ℝ) + 1) ≤ 1 / ((R : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 1)
    have h2 : 1 / ((r : ℝ) + 1) < (x i : ℝ) - (u i : ℝ) := h1.trans_lt hR
    have hnonpos : 1 - ((x i : ℝ) - (u i : ℝ)) * ((r : ℝ) + 1) ≤ 0 := by
      have h3 := (div_lt_iff₀ (show (0 : ℝ) < (r : ℝ) + 1 by positivity)).mp h2
      linarith
    simp [Set.projIcc_of_le_left zero_le_one hnonpos]

private def lowerTent {d : ℕ} (u : Fin d → unitInterval) (r : ℕ) :
    C(Fin d → unitInterval, ℝ) where
  toFun x := ∏ i : Fin d,
    (Set.projIcc 0 1 zero_le_one (((u i : ℝ) - (x i : ℝ)) * ((r : ℝ) + 1)) : ℝ)
  continuous_toFun := continuous_finsetProd _ fun i _ ↦
    continuous_subtypeVal.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        (((continuous_const.sub (continuous_subtypeVal.comp (continuous_apply i))).mul
          continuous_const)))

private lemma lowerTent_nonneg {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    (x : Fin d → unitInterval) : 0 ≤ lowerTent u r x := by
  dsimp only [lowerTent, ContinuousMap.coe_mk]
  exact Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _

private lemma lowerTent_le_one {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    (x : Fin d → unitInterval) : lowerTent u r x ≤ 1 := by
  dsimp only [lowerTent, ContinuousMap.coe_mk]
  exact Finset.prod_le_one₀ (fun _ _ ↦ unitInterval.nonneg _) fun _ _ ↦ unitInterval.le_one _

private lemma lowerTent_le_indicator {d : ℕ} (u : Fin d → unitInterval) (r : ℕ)
    (x : Fin d → unitInterval) :
    lowerTent u r x ≤
      Set.indicator {y : Fin d → unitInterval | ∀ i, y i < u i}
        (1 : (Fin d → unitInterval) → ℝ) x := by
  by_cases hx : ∀ i, x i < u i
  · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact lowerTent_le_one u r x
  · rw [Set.indicator_of_notMem hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    dsimp only [lowerTent, ContinuousMap.coe_mk]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_ |>.le
    have hnonpos : ((u i : ℝ) - (x i : ℝ)) * ((r : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (by positivity)
    simp [Set.projIcc_of_le_left zero_le_one hnonpos]

private lemma indicator_le_lowerTent {d : ℕ} (u : Fin d → unitInterval) {r : ℕ}
    (hr : ∀ i, 1 / ((r : ℝ) + 1) ≤ (u i : ℝ)) (x : Fin d → unitInterval) :
    Set.indicator
      {y : Fin d → unitInterval |
        ∀ i, y i ≤ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1))}
      (1 : (Fin d → unitInterval) → ℝ) x ≤ lowerTent u r x := by
  by_cases hx : ∀ i, x i ≤ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1))
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    dsimp only [lowerTent, ContinuousMap.coe_mk]
    refine (Finset.prod_eq_one fun i _ ↦ ?_).ge
    have hmem : (u i : ℝ) - 1 / ((r : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (hr i), (sub_le_self _ (by positivity)).trans (unitInterval.le_one (u i))⟩
    have hxi : (x i : ℝ) ≤ (u i : ℝ) - 1 / ((r : ℝ) + 1) := by
      have h1 := Subtype.coe_le_coe.mpr (hx i)
      rwa [Set.projIcc_of_mem zero_le_one hmem] at h1
    have hge : 1 ≤ ((u i : ℝ) - (x i : ℝ)) * ((r : ℝ) + 1) := by
      have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hsub : 1 / ((r : ℝ) + 1) ≤ (u i : ℝ) - (x i : ℝ) := by linarith
      have h2 := (div_le_iff₀ hrp).mp hsub
      linarith
    simp [Set.projIcc_of_right_le zero_le_one hge]
  · rw [Set.indicator_of_notMem hx]
    exact lowerTent_nonneg u r x

private lemma exists_nat_one_div_le_forall {d : ℕ} {u : Fin d → unitInterval}
    (hpos : ∀ i, 0 < (u i : ℝ)) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ i, 1 / ((r : ℝ) + 1) ≤ (u i : ℝ) := by
  have hi_ex : ∀ i : Fin d, ∃ R_i : ℕ, 1 / ((R_i : ℝ) + 1) < (u i : ℝ) :=
    fun i ↦ exists_nat_one_div_lt (hpos i)
  choose R_i hR_i using hi_ex
  refine ⟨Finset.univ.sup R_i, fun r hr i ↦ ?_⟩
  have hri : R_i i ≤ r := (Finset.le_sup (Finset.mem_univ i)).trans hr
  exact (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hri 1)).trans (hR_i i).le

private lemma tendsto_projIcc_add_one_div {d : ℕ} (u : Fin d → unitInterval) :
    Tendsto
      (fun r : ℕ ↦ fun i : Fin d ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1)))
      atTop (𝓝 u) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hi : Tendsto (fun r : ℕ ↦ (u i : ℝ) + 1 / ((r : ℝ) + 1)) atTop (𝓝 (u i : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont :=
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).continuousAt
      (x := (u i : ℝ))).tendsto
  simpa only [Function.comp_def, Set.projIcc_val] using hcont.comp hi

private lemma tendsto_projIcc_sub_one_div {d : ℕ} (u : Fin d → unitInterval) :
    Tendsto
      (fun r : ℕ ↦ fun i : Fin d ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1)))
      atTop (𝓝 u) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hi : Tendsto (fun r : ℕ ↦ (u i : ℝ) - 1 / ((r : ℝ) + 1)) atTop (𝓝 (u i : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont :=
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).continuousAt
      (x := (u i : ℝ))).tendsto
  simpa only [Function.comp_def, Set.projIcc_val] using hcont.comp hi

private lemma integrable_continuous_of_isProbability {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : C(E, ℝ)) {B : ℝ} (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) : Integrable f μ :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB x).1]; exact (hB x).2)

/-- Exact weak sublevel evaluation of `unitProbMeasure C`:
`(C.unitProbMeasure : Measure _).real {x | ∀ i, x i ≤ u i} = C u`. -/
theorem unitProbMeasure_measureReal_forall_le {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    (C.unitProbMeasure : Measure (Fin d → unitInterval)).real {x | ∀ i, x i ≤ u i} = C u := by
  let μ : Measure (Fin d → unitInterval) := C.unitProbMeasure
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := unitProbMeasure_spec C
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim
  have hupper : μ.real {x | ∀ i, x i ≤ u i} ≤ C u := by
    have hstep (r : ℕ) :
        ∫ x, upperTent u r x ∂μ ≤
          C (fun i ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1))) := by
      let uPlus : Fin d → unitInterval :=
        fun i ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) + 1 / ((r : ℝ) + 1))
      have hlim_int := hweak (BoundedContinuousFunction.mkOfCompact (upperTent u r))
      refine le_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
      have hprob_n : IsProbabilityMeasure (gridMeasure C (φ n)) :=
        isProbabilityMeasure_gridMeasure C (φ n)
      change ∫ x, upperTent u r x ∂(gridMeasure C (φ n)) ≤ C uPlus
      have hint1 : Integrable (upperTent u r) (gridMeasure C (φ n)) :=
        integrable_continuous_of_isProbability (gridMeasure C (φ n)) (upperTent u r)
          fun x ↦ ⟨upperTent_nonneg u r x, upperTent_le_one u r x⟩
      have hint2 : Integrable
          (Set.indicator {y : Fin d → unitInterval | ∀ i, y i ≤ uPlus i}
            (1 : (Fin d → unitInterval) → ℝ))
          (gridMeasure C (φ n)) :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_forall_le uPlus)
      calc ∫ x, upperTent u r x ∂(gridMeasure C (φ n))
          ≤ ∫ x, Set.indicator {y : Fin d → unitInterval | ∀ i, y i ≤ uPlus i}
              (1 : (Fin d → unitInterval) → ℝ) x ∂(gridMeasure C (φ n)) :=
            integral_mono hint1 hint2 (upperTent_le_indicator u r)
        _ = (gridMeasure C (φ n)).real {y : Fin d → unitInterval | ∀ i, y i ≤ uPlus i} :=
            integral_indicator_one (measurableSet_forall_le uPlus)
        _ ≤ C uPlus := gridMeasure_real_forall_le_le C (φ n) uPlus
    have hdom : Tendsto (fun r ↦ ∫ x, upperTent u r x ∂μ) atTop
        (𝓝 (∫ x, Set.indicator {y : Fin d → unitInterval | ∀ i, y i ≤ u i}
          (1 : (Fin d → unitInterval) → ℝ) x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun r ↦ (upperTent u r).continuous.measurable.aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun r ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (upperTent_nonneg u r x)]
          exact upperTent_le_one u r x)
        (Eventually.of_forall fun x ↦ tendsto_upperTent u x)
    rw [integral_indicator_one (measurableSet_forall_le u)] at hdom
    exact le_of_tendsto_of_tendsto' hdom
      (C.continuous.continuousAt.tendsto.comp (tendsto_projIcc_add_one_div u)) hstep
  by_cases hzero : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hzero
    have hCu : C u = 0 := C.map_eq_zero_of_apply_eq_zero hi
    exact le_antisymm hupper (hCu.le.trans measureReal_nonneg)
  · push Not at hzero
    obtain ⟨R, hR⟩ :=
      exists_nat_one_div_le_forall fun i ↦ unitInterval.pos_iff_ne_zero.mpr (hzero i)
    have hlower : C u ≤ μ.real {x | ∀ i, x i < u i} := by
      have hstep (r : ℕ) (hr : R ≤ r) :
          C (fun i ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1))) ≤
            μ.real {x | ∀ i, x i < u i} := by
        let uMinus : Fin d → unitInterval :=
          fun i ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1))
        have hlim_int := hweak (BoundedContinuousFunction.mkOfCompact (lowerTent u r))
        have hlim_sub : Tendsto (fun n ↦ C uMinus - (d : ℝ) / ((φ n : ℝ) + 1)) atTop
            (𝓝 (C uMinus)) := by
          have hdiv : Tendsto (fun n ↦ (d : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
            have hnat : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (d : ℝ))).mul hnat
          simpa using tendsto_const_nhds.sub hdiv
        have h1 : C uMinus ≤ ∫ x, lowerTent u r x ∂μ := by
          refine le_of_tendsto_of_tendsto' hlim_sub hlim_int fun n ↦ ?_
          have hprob_n : IsProbabilityMeasure (gridMeasure C (φ n)) :=
            isProbabilityMeasure_gridMeasure C (φ n)
          change C uMinus - (d : ℝ) / ((φ n : ℝ) + 1) ≤ ∫ x, lowerTent u r x ∂(gridMeasure C (φ n))
          have hint1 : Integrable
              (Set.indicator {y : Fin d → unitInterval | ∀ i, y i ≤ uMinus i}
                (1 : (Fin d → unitInterval) → ℝ))
              (gridMeasure C (φ n)) :=
            (integrable_const (1 : ℝ)).indicator (measurableSet_forall_le uMinus)
          have hint2 : Integrable (lowerTent u r) (gridMeasure C (φ n)) :=
            integrable_continuous_of_isProbability (gridMeasure C (φ n)) (lowerTent u r)
              fun x ↦ ⟨lowerTent_nonneg u r x, lowerTent_le_one u r x⟩
          calc C uMinus - (d : ℝ) / ((φ n : ℝ) + 1)
              ≤ (gridMeasure C (φ n)).real {y : Fin d → unitInterval | ∀ i, y i ≤ uMinus i} :=
                le_gridMeasure_real_forall_le C (φ n) uMinus
            _ = ∫ x, Set.indicator {y : Fin d → unitInterval | ∀ i, y i ≤ uMinus i}
                  (1 : (Fin d → unitInterval) → ℝ) x ∂(gridMeasure C (φ n)) :=
                (integral_indicator_one (measurableSet_forall_le uMinus)).symm
            _ ≤ ∫ x, lowerTent u r x ∂(gridMeasure C (φ n)) :=
                integral_mono hint1 hint2 (indicator_le_lowerTent u (hR r hr))
        have h2 : ∫ x, lowerTent u r x ∂μ ≤ μ.real {x | ∀ i, x i < u i} := by
          have hint1 : Integrable (lowerTent u r) μ :=
            integrable_continuous_of_isProbability μ (lowerTent u r)
              fun x ↦ ⟨lowerTent_nonneg u r x, lowerTent_le_one u r x⟩
          have hint2 : Integrable
              (Set.indicator {y : Fin d → unitInterval | ∀ i, y i < u i}
                (1 : (Fin d → unitInterval) → ℝ)) μ :=
            (integrable_const (1 : ℝ)).indicator (measurableSet_forall_lt u)
          calc ∫ x, lowerTent u r x ∂μ
              ≤ ∫ x, Set.indicator {y : Fin d → unitInterval | ∀ i, y i < u i}
                  (1 : (Fin d → unitInterval) → ℝ) x ∂μ :=
                integral_mono hint1 hint2 (lowerTent_le_indicator u r)
            _ = μ.real {x | ∀ i, x i < u i} :=
                integral_indicator_one (measurableSet_forall_lt u)
        exact h1.trans h2
      exact le_of_tendsto_of_tendsto
        (C.continuous.continuousAt.tendsto.comp (tendsto_projIcc_sub_one_div u))
        tendsto_const_nhds
        (eventually_atTop.mpr ⟨R, hstep⟩)
    have hmono : μ.real {x | ∀ i, x i < u i} ≤ μ.real {x | ∀ i, x i ≤ u i} :=
      measureReal_mono fun _ hx i ↦ (hx i).le
    exact le_antisymm hupper (hlower.trans hmono)

/-- Exact strict sublevel evaluation of `unitProbMeasure C`:
`(C.unitProbMeasure : Measure _).real {x | ∀ i, x i < u i} = C u`. -/
theorem unitProbMeasure_measureReal_forall_lt {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    (C.unitProbMeasure : Measure (Fin d → unitInterval)).real {x | ∀ i, x i < u i} = C u := by
  by_cases hzero : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hzero
    have hemp : {x : Fin d → unitInterval | ∀ j, x j < u j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦
        not_lt_of_ge (unitInterval.nonneg' (t := x i)) (Subtype.coe_lt_coe.mpr (hi ▸ hx i))
    rw [hemp, measureReal_empty, C.map_eq_zero_of_apply_eq_zero hi]
  · push Not at hzero
    let μ : Measure (Fin d → unitInterval) := C.unitProbMeasure
    have hupper : μ.real {x | ∀ i, x i < u i} ≤ C u :=
      calc μ.real {x | ∀ i, x i < u i}
          ≤ μ.real {x | ∀ i, x i ≤ u i} := measureReal_mono fun _ hx i ↦ (hx i).le
        _ = C u := C.unitProbMeasure_measureReal_forall_le u
    obtain ⟨R, hR⟩ :=
      exists_nat_one_div_le_forall fun i ↦ unitInterval.pos_iff_ne_zero.mpr (hzero i)
    have hlower : C u ≤ μ.real {x | ∀ i, x i < u i} := by
      have hstep (r : ℕ) (hr : R ≤ r) :
          C (fun i ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1))) ≤
            μ.real {x | ∀ i, x i < u i} := by
        let uMinus : Fin d → unitInterval :=
          fun i ↦ Set.projIcc 0 1 zero_le_one ((u i : ℝ) - 1 / ((r : ℝ) + 1))
        rw [← C.unitProbMeasure_measureReal_forall_le uMinus]
        refine measureReal_mono fun x hx i ↦ ?_
        have hmem : (u i : ℝ) - 1 / ((r : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (hR r hr i),
            (sub_le_self _ (by positivity)).trans (unitInterval.le_one (u i))⟩
        have h1 : (x i : ℝ) ≤ (u i : ℝ) - 1 / ((r : ℝ) + 1) := by
          simpa only [uMinus, Set.projIcc_of_mem zero_le_one hmem] using
            Subtype.coe_le_coe.mpr (hx i)
        exact Subtype.coe_lt_coe.mp (by linarith [show (0 : ℝ) < 1 / ((r : ℝ) + 1) by positivity])
      exact le_of_tendsto_of_tendsto
        (C.continuous.continuousAt.tendsto.comp (tendsto_projIcc_sub_one_div u))
        tendsto_const_nhds
        (eventually_atTop.mpr ⟨R, hstep⟩)
    exact le_antisymm hupper hlower

/-! ### 3. Canonical Borel Copula Measure on `Fin d → ℝ`, Marginals, and Uniqueness -/

/-- The canonical **multivariate copula probability measure** `C.measure` on `Fin d → ℝ` (`d ≥ 1`),
defined by pushing `C.unitProbMeasure` forward along coordinatewise inclusion
`Fin d → unitInterval ↪ Fin d → ℝ`. -/
def measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) : Measure (Fin d → ℝ) :=
  (C.unitProbMeasure : Measure (Fin d → unitInterval)).map (fun x i ↦ (x i : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.MultivariateCopula.measure`. -/
theorem measure_def {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    C.measure = (C.unitProbMeasure : Measure (Fin d → unitInterval)).map (fun x i ↦ (x i : ℝ)) :=
  (rfl)

private lemma measurable_coe_pi (d : ℕ) :
    Measurable (fun (x : Fin d → unitInterval) (i : Fin d) ↦ (x i : ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i)

/-- Every canonical multivariate copula measure `C.measure` is a probability measure on
`Fin d → ℝ`. -/
instance instIsProbabilityMeasureMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    IsProbabilityMeasure C.measure := by
  rw [measure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_coe_pi d).aemeasurable).mpr inferInstance

/-- Lower-orthant CDF evaluation of `C.measure`:
`C.measure.real (Set.Iic x) = C (fun i ↦ Set.projIcc 0 1 zero_le_one (x i))`. -/
@[simp]
theorem measureReal_Iic {d : ℕ} [NeZero d] (C : MultivariateCopula d) (x : Fin d → ℝ) :
    C.measure.real (Set.Iic x) = C (fun i ↦ Set.projIcc 0 1 zero_le_one (x i)) := by
  rw [measure_def, map_measureReal_apply (measurable_coe_pi d) measurableSet_Iic]
  by_cases hneg : ∃ i, x i < 0
  · obtain ⟨i, hi⟩ := hneg
    have hemp : (fun (y : Fin d → unitInterval) (j : Fin d) ↦ (y j : ℝ)) ⁻¹' Set.Iic x = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦
        (hi.trans_le (unitInterval.nonneg (y i))).not_ge (hy i)
    rw [hemp, measureReal_empty,
      C.map_eq_zero_of_apply_eq_zero (i := i) (Set.projIcc_of_le_left zero_le_one hi.le)]
  · push Not at hneg
    have hpre : (fun (y : Fin d → unitInterval) (j : Fin d) ↦ (y j : ℝ)) ⁻¹' Set.Iic x =
        {y : Fin d → unitInterval | ∀ i, y i ≤ Set.projIcc 0 1 zero_le_one (x i)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      rw [← Subtype.coe_le_coe, Set.coe_projIcc,
        max_eq_right (le_min zero_le_one (hneg i)), le_min_iff,
        and_iff_right (unitInterval.le_one (y i))]
    rw [hpre, C.unitProbMeasure_measureReal_forall_le]

/-- Weak sublevel evaluation of `C.measure` at any `u : Fin d → unitInterval`:
`C.measure.real {x | ∀ i, x i ≤ (u i : ℝ)} = C u`. -/
@[simp]
theorem measureReal_forall_le {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    C.measure.real {x : Fin d → ℝ | ∀ i, x i ≤ (u i : ℝ)} = C u := by
  have heq : {x : Fin d → ℝ | ∀ i, x i ≤ (u i : ℝ)} = Set.Iic (fun i ↦ (u i : ℝ)) := rfl
  rw [heq, C.measureReal_Iic]
  simp only [Set.projIcc_val]

/-- Strict sublevel evaluation of `C.measure` at any `u : Fin d → unitInterval`:
`C.measure.real {x | ∀ i, x i < (u i : ℝ)} = C u`. -/
@[simp]
theorem measureReal_forall_lt {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    C.measure.real {x : Fin d → ℝ | ∀ i, x i < (u i : ℝ)} = C u := by
  have hmeas : MeasurableSet {x : Fin d → ℝ | ∀ i, x i < (u i : ℝ)} := by
    have heq : {x : Fin d → ℝ | ∀ i, x i < (u i : ℝ)} =
        ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iio (u i : ℝ) := by ext; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Iio.preimage (measurable_pi_apply i)
  rw [measure_def, map_measureReal_apply (measurable_coe_pi d) hmeas]
  have hpre : (fun (y : Fin d → unitInterval) (j : Fin d) ↦ (y j : ℝ)) ⁻¹'
      {x : Fin d → ℝ | ∀ i, x i < (u i : ℝ)} = {y : Fin d → unitInterval | ∀ i, y i < u i} := by
    ext y; rfl
  rw [hpre, C.unitProbMeasure_measureReal_forall_lt]

/-- Almost every point under `C.measure` lies in `[0, 1]ᵈ`. -/
theorem ae_mem_Icc_measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    ∀ᵐ x ∂C.measure, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hmeas : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    have heq : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by ext; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
  rw [measure_def]
  exact (ae_map_iff (measurable_coe_pi d).aemeasurable hmeas).mpr
    (Eventually.of_forall fun y i ↦ (y i).property)

/-- Every one-dimensional marginal of `C.measure` equals `unitUniformMeasure`. -/
@[simp]
theorem map_eval_measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) (i : Fin d) :
    C.measure.map (fun x ↦ x i) = unitUniformMeasure := by
  have hpi : IsProbabilityMeasure (C.measure.map (fun x ↦ x i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic]
  have hae : ((fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iic t : Set (Fin d → ℝ)) =ᵐ[C.measure]
      Set.Iic (Function.update (1 : Fin d → ℝ) i t) := by
    filter_upwards [C.ae_mem_Icc_measure] with x hx
    refine ⟨fun hxi j ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · simpa using hxi
      · simpa [hji] using (hx j).2
    · simpa using h i
  rw [measureReal_congr hae, C.measureReal_Iic]
  have hupd : (fun j ↦ Set.projIcc 0 1 zero_le_one (Function.update (1 : Fin d → ℝ) i t j)) =
      Function.update (1 : Fin d → unitInterval) i (Set.projIcc 0 1 zero_le_one t) := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
  rw [hupd, C.uniform_margin, Set.coe_projIcc, min_comm, measureReal_Iic_unitUniformMeasure]

/-- Every one-dimensional marginal of `C.measure` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassMapEval {d : ℕ} [NeZero d] (C : MultivariateCopula d) (i : Fin d) :
    NullSingletonClass (C.measure.map (fun x ↦ x i)) := by
  rw [C.map_eval_measure i]; infer_instance

/-- Every coordinate hyperplane `{x : Fin d → ℝ | x i = c}` has `C.measure`-measure zero. -/
theorem measure_eval_eq_zero {d : ℕ} [NeZero d] (C : MultivariateCopula d) (i : Fin d) (c : ℝ) :
    C.measure {x : Fin d → ℝ | x i = c} = 0 := by
  have heq : {x : Fin d → ℝ | x i = c} = (fun x : Fin d → ℝ ↦ x i) ⁻¹' {c} := rfl
  rw [heq, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton c),
    C.map_eval_measure i, measure_singleton]

/-- Almost every point under `C.measure` lies in `(0, 1)ᵈ`. -/
theorem ae_mem_Ioo_measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    ∀ᵐ x ∂C.measure, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : ∀ᵐ x ∂C.measure, ∀ i, x i ≠ 0 :=
    ae_all_iff.mpr fun i ↦ ae_iff.mpr (by simpa using C.measure_eval_eq_zero i 0)
  have h1 : ∀ᵐ x ∂C.measure, ∀ i, x i ≠ 1 :=
    ae_all_iff.mpr fun i ↦ ae_iff.mpr (by simpa using C.measure_eval_eq_zero i 1)
  filter_upwards [C.ae_mem_Icc_measure, h0, h1] with x hx hx0 hx1 i
  exact ⟨lt_of_le_of_ne (hx i).1 (hx0 i).symm, lt_of_le_of_ne (hx i).2 (hx1 i)⟩

/-- **Subset weak sublevel identity**: for any `K : Finset (Fin d)` and `u : Fin d → unitInterval`,
`C.measure.real {x | ∀ i ∈ K, x i ≤ (u i : ℝ)} = C (fun i ↦ if i ∈ K then u i else 1)`. -/
theorem measureReal_sublevel_le {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (K : Finset (Fin d)) (u : Fin d → unitInterval) :
    C.measure.real {x : Fin d → ℝ | ∀ i ∈ K, x i ≤ (u i : ℝ)} =
      C (fun i ↦ if i ∈ K then u i else 1) := by
  let v : Fin d → unitInterval := fun i ↦ if i ∈ K then u i else 1
  have hae : ({x : Fin d → ℝ | ∀ i ∈ K, x i ≤ (u i : ℝ)} : Set (Fin d → ℝ)) =ᵐ[C.measure]
      {x : Fin d → ℝ | ∀ i, x i ≤ (v i : ℝ)} := by
    filter_upwards [C.ae_mem_Icc_measure] with x hx
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases hi : i ∈ K
      · simp only [v, hi, ↓reduceIte]; exact h i hi
      · simp only [v, hi, ↓reduceIte, Set.Icc.coe_one]; exact (hx i).2
    · simpa only [v, hi, ↓reduceIte] using h i
  rw [measureReal_congr hae, C.measureReal_forall_le v]

/-- **Subset strict sublevel identity**: for `K : Finset (Fin d)` and `u : Fin d → unitInterval`,
`C.measure.real {x | ∀ i ∈ K, x i < (u i : ℝ)} = C (fun i ↦ if i ∈ K then u i else 1)`. -/
theorem measureReal_sublevel_lt {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (K : Finset (Fin d)) (u : Fin d → unitInterval) :
    C.measure.real {x : Fin d → ℝ | ∀ i ∈ K, x i < (u i : ℝ)} =
      C (fun i ↦ if i ∈ K then u i else 1) := by
  let v : Fin d → unitInterval := fun i ↦ if i ∈ K then u i else 1
  have hae : ({x : Fin d → ℝ | ∀ i ∈ K, x i < (u i : ℝ)} : Set (Fin d → ℝ)) =ᵐ[C.measure]
      {x : Fin d → ℝ | ∀ i, x i < (v i : ℝ)} := by
    filter_upwards [C.ae_mem_Ioo_measure] with x hx
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases hi : i ∈ K
      · simp only [v, hi, ↓reduceIte]; exact h i hi
      · simp only [v, hi, ↓reduceIte, Set.Icc.coe_one]; exact (hx i).2
    · simpa only [v, hi, ↓reduceIte] using h i
  rw [measureReal_congr hae, C.measureReal_forall_lt v]

end MultivariateCopula

/-- The family `{Set.Iic x | x : Fin d → ℝ}` of lower orthants in `Fin d → ℝ` is a
`π`-system. -/
theorem isPiSystem_Iic_pi (d : ℕ) :
    IsPiSystem (Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ))) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
  exact ⟨x ⊓ y, Set.Iic_inter_Iic.symm⟩

/-- The family `{Set.Iic x | x : Fin d → ℝ}` of lower orthants generates the product
`σ`-algebra `MeasurableSpace.pi` on `Fin d → ℝ`. -/
theorem generateFrom_Iic_pi (d : ℕ) :
    MeasurableSpace.generateFrom (Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ))) =
      MeasurableSpace.pi := by
  have hR : MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ))).symm
  have hspan : IsCountablySpanning (Set.range (Set.Iic : ℝ → Set ℝ)) :=
    ⟨fun n : ℕ ↦ Set.Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, by ext x; simp [exists_nat_ge x]⟩
  have hfam :
      Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin d ↦ Set.range (Set.Iic : ℝ → Set ℝ)) =
        Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ)) := by
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      have hch : ∀ i : Fin d, ∃ x_i : ℝ, Set.Iic x_i = t i := fun i ↦ ht i (Set.mem_univ i)
      choose x hx using hch
      refine ⟨x, ?_⟩
      ext y; simp only [Set.mem_Iic, Set.mem_univ_pi]
      exact forall_congr' fun i ↦ by rw [← hx i]; rfl
    · rintro ⟨x, rfl⟩
      refine ⟨fun i ↦ Set.Iic (x i), fun i _ ↦ ⟨x i, rfl⟩, ?_⟩
      ext y; simp
  rw [← hfam]
  exact generateFrom_eq_pi (fun _ ↦ hR) (fun _ ↦ hspan)

/-- **Uniqueness by lower orthants on `Fin d → ℝ`**: two probability measures on `Fin d → ℝ`
assigning equal real measure to every lower orthant `Set.Iic x` are equal. -/
theorem eq_of_forall_measureReal_Iic_eq {d : ℕ} {π₁ π₂ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : ∀ x : Fin d → ℝ, π₁.real (Set.Iic x) = π₂.real (Set.Iic x)) : π₁ = π₂ := by
  refine ext_of_generate_finite (Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ)))
    (generateFrom_Iic_pi d).symm (isPiSystem_Iic_pi d) (fun s hs ↦ ?_) (by simp)
  rcases hs with ⟨x, rfl⟩
  rw [← ofReal_measureReal, ← ofReal_measureReal, h x]

namespace MultivariateCopula

/-- A probability measure `π` on `Fin d → ℝ` (`d ≥ 1`) equals `C.measure` iff its lower-orthant
probabilities `π.real (Set.Iic x)` equal `C (fun i ↦ Set.projIcc 0 1 zero_le_one (x i))`. -/
theorem eq_measure_iff_forall_Iic {d : ℕ} [NeZero d] {π : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure π] {C : MultivariateCopula d} :
    π = C.measure ↔
      ∀ x : Fin d → ℝ, π.real (Set.Iic x) = C (fun i ↦ Set.projIcc 0 1 zero_le_one (x i)) :=
  ⟨fun h x ↦ h ▸ C.measureReal_Iic x,
    fun h ↦ eq_of_forall_measureReal_Iic_eq fun x ↦ (h x).trans (C.measureReal_Iic x).symm⟩

/-- The canonical map `MultivariateCopula.measure : MultivariateCopula d → Measure (Fin d → ℝ)`
(`d ≥ 1`) is injective. -/
theorem measure_injective {d : ℕ} [NeZero d] :
    Function.Injective (MultivariateCopula.measure (d := d)) := by
  intro C₁ C₂ h
  ext u
  rw [← C₁.measureReal_forall_le u, ← C₂.measureReal_forall_le u, h]

/-- The canonical measure of the `d`-dimensional independence copula `indep d` (`d ≥ 1`) is the
`d`-fold product `Measure.pi fun _ ↦ unitUniformMeasure`. -/
@[simp]
theorem measure_indep (d : ℕ) [NeZero d] :
    (indep d).measure = Measure.pi fun _ ↦ unitUniformMeasure := by
  symm
  rw [eq_measure_iff_forall_Iic]
  intro x
  have hset : Set.Iic x = Set.univ.pi (fun i ↦ Set.Iic (x i)) := by
    ext y; simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, indep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, measureReal_Iic_unitUniformMeasure, Set.coe_projIcc, min_comm]

/-- The canonical measure of the `d`-dimensional comonotonicity copula `frechetUpper d` (`d ≥ 1`)
is the diagonal pushforward `unitUniformMeasure.map (fun t _ ↦ t)`. -/
theorem measure_frechetUpper (d : ℕ) [NeZero d] :
    (frechetUpper d).measure = unitUniformMeasure.map (fun t _ ↦ t) := by
  have hmeas : Measurable (fun (t : ℝ) (_ : Fin d) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hprob : IsProbabilityMeasure (unitUniformMeasure.map (fun (t : ℝ) (_ : Fin d) ↦ t)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  symm
  rw [eq_measure_iff_forall_Iic]
  intro x
  rw [map_measureReal_apply hmeas measurableSet_Iic]
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  have hpre : (fun (t : ℝ) (_ : Fin d) ↦ t) ⁻¹' Set.Iic x = Set.Iic m := by
    ext t; simp [m, Pi.le_def, Finset.le_inf'_iff Finset.univ_nonempty]
  rw [hpre, measureReal_Iic_unitUniformMeasure, frechetUpper_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff Finset.univ_nonempty]
    intro i _
    rw [Set.coe_projIcc, min_comm]
    exact max_le_max le_rfl (min_le_min_left 1 (Finset.inf'_le x (Finset.mem_univ i)))
  · have hm_mem : m ∈ Set.range x := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
      exact ⟨i, hi.symm⟩
    obtain ⟨i, hi⟩ := hm_mem
    have h1 := Finset.inf'_le (fun j : Fin d ↦ (Set.projIcc 0 1 zero_le_one (x j) : ℝ))
      (Finset.mem_univ i)
    rw [Set.coe_projIcc, min_comm, hi] at h1
    exact h1

end MultivariateCopula

/-! ### 4. Multivariate Sklar's Representation and Uniqueness Theorem -/

private lemma measureReal_cdf_sublevel (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (u : unitInterval) :
    ν.real {x : ℝ | cdf ν x ≤ u} = u := by
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have huniv : {x : ℝ | cdf ν x ≤ u} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (cdf_le_one ν x).trans_eq hu1.symm
    rw [huniv, probReal_univ, hu1]
  · rw [measureReal_def, ν.cdf_sublevel_measure u hu1,
      ENNReal.toReal_ofReal (unitInterval.nonneg u)]

private lemma sklar_sublevel_coord {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (i : Fin d) [NullSingletonClass (π.map (fun x ↦ x i))] (u : unitInterval) :
    π.real {x : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (x i) ≤ u} = u := by
  have hpi : IsProbabilityMeasure (π.map (fun y : Fin d → ℝ ↦ y i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have heq : {x : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (x i) ≤ u} =
      (fun x : Fin d → ℝ ↦ x i) ⁻¹' {z : ℝ | cdf (π.map (fun y ↦ y i)) z ≤ u} := rfl
  rw [heq, ← map_measureReal_apply (measurable_pi_apply i)
      (measurableSet_le (monotone_cdf _).measurable measurable_const),
    measureReal_cdf_sublevel]

/-- **Multivariate Sklar copula** extracted from a Borel probability measure `π` on `Fin d → ℝ`
whose one-dimensional marginals `π.map (fun x ↦ x i)` are atomless (`NullSingletonClass`). -/
def multivariateSklarCopula {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] : MultivariateCopula d where
  toFun u := π.real {x : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (x i) ≤ u i}
  grounded' := fun u ⟨i, hi⟩ ↦ by
    refine le_antisymm ?_ measureReal_nonneg
    calc π.real {x : Fin d → ℝ | ∀ j, cdfUnit (π.map (fun y ↦ y j)) (x j) ≤ u j}
        ≤ π.real {x : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (x i) ≤ (0 : unitInterval)} :=
          measureReal_mono fun x hx ↦ by
            have hle := Subtype.coe_le_coe.mpr (hx i)
            rw [hi, Set.Icc.coe_zero, coe_cdfUnit] at hle
            exact hle
      _ = 0 := sklar_sublevel_coord π i 0
  uniform_margin' i t := by
    have heq : {x : Fin d → ℝ | ∀ j, cdfUnit (π.map (fun y ↦ y j)) (x j) ≤
          Function.update (1 : Fin d → unitInterval) i t j} =
        {x : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (x i) ≤ t} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun h ↦ by simpa [← coe_cdfUnit] using Subtype.coe_le_coe.mpr (h i), fun h j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa [← coe_cdfUnit] using h
      · simp only [Function.update_of_ne hji, Pi.one_apply]
        exact unitInterval.le_one'
    rw [heq, sklar_sublevel_coord π i t]
  hyperrectVol_nonneg' a b hab := by
    let Y : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ cdf (π.map (fun y ↦ y i)) (x i)
    have hY : ∀ i, Measurable (Y i) := fun i ↦
      (monotone_cdf _).measurable.comp (measurable_pi_apply i)
    have heq : (fun u : Fin d → unitInterval ↦
          π.real {x : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (x i) ≤ u i}) =
        fun u ↦ π.real {x : Fin d → ℝ | ∀ i, Y i x ≤ u i} := by
      ext u; congr 1; ext x; simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
    rw [heq, hyperrectVol_measureReal_sublevel π Y hY hab]
    exact measureReal_nonneg

/-- Pointwise evaluation of `ProbabilityTheory.multivariateSklarCopula` on
`Fin d → unitInterval`. -/
@[simp, grind =]
theorem multivariateSklarCopula_apply {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] (u : Fin d → unitInterval) :
    multivariateSklarCopula π u =
      π.real {x : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (x i) ≤ u i} := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- **Multivariate Sklar representation identity**: for any probability measure `π` on `Fin d → ℝ`
with atomless marginals,
`π.real (Set.Iic x) = multivariateSklarCopula π (fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i))`. -/
theorem measureReal_Iic_eq_multivariateSklarCopula {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (x : Fin d → ℝ) :
    π.real (Set.Iic x) =
      multivariateSklarCopula π (fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i)) := by
  rw [multivariateSklarCopula_apply]
  let S : Set (Fin d → ℝ) := Set.Iic x
  let T : Set (Fin d → ℝ) :=
    {z : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (z i) ≤ cdfUnit (π.map (fun y ↦ y i)) (x i)}
  refine measureReal_eq_measureReal_of_null_sdiff (s := S) (t := T) ?_ ?_
  · intro z hz i
    rw [← Subtype.coe_le_coe, coe_cdfUnit, coe_cdfUnit]
    exact monotone_cdf _ (hz i)
  · rw [measureReal_eq_zero_iff]
    let P (i : Fin d) : Set ℝ :=
      {a : ℝ | x i < a ∧ cdf (π.map (fun y ↦ y i)) (x i) = cdf (π.map (fun y ↦ y i)) a}
    have hsub : T \ S ⊆ ⋃ i : Fin d, (fun z : Fin d → ℝ ↦ z i) ⁻¹' P i := by
      intro z ⟨hzT, hzS⟩
      rw [Set.mem_Iic] at hzS
      have hex : ∃ i : Fin d, ¬ z i ≤ x i := by
        by_contra h; exact hzS fun i ↦ not_not.mp (not_exists.mp h i)
      obtain ⟨i, hi⟩ := hex
      have hlt : x i < z i := lt_of_not_ge hi
      have hle1 : cdf (π.map (fun y ↦ y i)) (x i) ≤ cdf (π.map (fun y ↦ y i)) (z i) :=
        monotone_cdf _ hlt.le
      have hle2 : cdf (π.map (fun y ↦ y i)) (z i) ≤ cdf (π.map (fun y ↦ y i)) (x i) := by
        simpa only [← coe_cdfUnit] using Subtype.coe_le_coe.mpr (hzT i)
      exact Set.mem_iUnion.mpr ⟨i, hlt, le_antisymm hle1 hle2⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hPi_meas : MeasurableSet (P i) :=
      measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf _).measurable)
    have hpi_prob : IsProbabilityMeasure (π.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [← Measure.map_apply (measurable_pi_apply i) hPi_meas]
    exact Measure.measure_plateau_eq_zero

/-- **Uniqueness of multivariate Sklar's copula**: any `d`-copula representing `π.real (Set.Iic x)`
at the marginal CDFs of a probability measure `π` on `Fin d → ℝ` with atomless marginals equals
`multivariateSklarCopula π`. -/
theorem eq_multivariateSklarCopula_of_measureReal_Iic_eq {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    {C : MultivariateCopula d}
    (hC : ∀ x : Fin d → ℝ,
      π.real (Set.Iic x) = C (fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i))) :
    C = multivariateSklarCopula π := by
  let Φ : (Fin d → ℝ) → (Fin d → unitInterval) := fun x i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i)
  have hd_range : Dense (Set.range Φ) := by
    have hpi : Set.range Φ =
        Set.pi Set.univ (fun i : Fin d ↦ Set.range (cdfUnit (π.map (fun y ↦ y i)))) := by
      ext u
      simp only [Set.mem_range, Set.mem_univ_pi]
      exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, congrFun hx i⟩,
        fun h ↦ by choose x hx using h; exact ⟨x, funext hx⟩⟩
    rw [hpi]
    refine dense_pi Set.univ fun i _ ↦ ?_
    have hpi_prob : IsProbabilityMeasure (π.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    exact dense_range_cdfUnit _
  have hfun : (C : (Fin d → unitInterval) → ℝ) = multivariateSklarCopula π := by
    refine Continuous.ext_on hd_range C.continuous (multivariateSklarCopula π).continuous ?_
    rintro _ ⟨x, rfl⟩
    rw [← hC x, measureReal_Iic_eq_multivariateSklarCopula π x]
  exact MultivariateCopula.ext fun u ↦ congrFun hfun u

/-- **Multivariate Sklar's representation and uniqueness theorem**: for every probability measure
`π` on `Fin d → ℝ` whose one-dimensional marginals are atomless, there exists a unique `d`-copula
`C` such that `π.real (Set.Iic x) = C (fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i))` for all
`x : Fin d → ℝ`. -/
theorem existsUnique_multivariateCopula_Iic {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] :
    ∃! C : MultivariateCopula d, ∀ x : Fin d → ℝ,
      π.real (Set.Iic x) = C (fun i ↦ cdfUnit (π.map (fun y ↦ y i)) (x i)) :=
  ⟨multivariateSklarCopula π, measureReal_Iic_eq_multivariateSklarCopula π,
    fun _ hC ↦ eq_multivariateSklarCopula_of_measureReal_Iic_eq π hC⟩

/-- Extracting Sklar's copula from the canonical measure `C.measure` (`d ≥ 1`) recovers `C`. -/
@[simp]
theorem multivariateSklarCopula_measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    multivariateSklarCopula C.measure = C :=
  (eq_multivariateSklarCopula_of_measureReal_Iic_eq C.measure fun x ↦ by
    simp only [C.measureReal_Iic, C.map_eval_measure, cdfUnit_unitUniformMeasure]).symm

private lemma map_eval_measure_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) :
    (Measure.pi μ).map (fun x ↦ x i) = μ i := by
  change (Measure.pi μ).map (Function.eval i) = μ i
  rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]

/-- Every one-dimensional marginal of a product probability measure `Measure.pi μ` with atomless
factors is atomless. -/
instance instNullSingletonClassMapEvalPi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] (i : Fin d) :
    NullSingletonClass ((Measure.pi μ).map (fun x ↦ x i)) := by
  rw [map_eval_measure_pi μ i]; infer_instance

/-- Sklar's copula of a product probability measure `Measure.pi μ` with atomless marginals is
`MultivariateCopula.indep d`. -/
@[simp]
theorem multivariateSklarCopula_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    multivariateSklarCopula (Measure.pi μ) = MultivariateCopula.indep d := by
  symm
  refine eq_multivariateSklarCopula_of_measureReal_Iic_eq (Measure.pi μ) fun x ↦ ?_
  have hset : Set.Iic x = Set.univ.pi (fun i ↦ Set.Iic (x i)) := by
    ext y; simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, MultivariateCopula.indep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ← cdf_eq_real, ← coe_cdfUnit, map_eval_measure_pi μ i]

private lemma cdf_map_strictMono_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (x : ℝ) : cdf (μ.map φ) (φ x) = cdf μ x := by
  rw [μ.cdf_map φ hφ.monotone.measurable.aemeasurable, cdf_eq_real]
  congr 1; ext z; simp [hφ.le_iff_le]

private lemma map_eval_map_pi_map {d : ℕ} (π : Measure (Fin d → ℝ)) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ i, Measurable (φ i)) (i : Fin d) :
    (π.map (fun x j ↦ φ j (x j))).map (fun y ↦ y i) = (π.map (fun x ↦ x i)).map (φ i) := by
  have hmeas : Measurable (fun (x : Fin d → ℝ) (j : Fin d) ↦ φ j (x j)) :=
    measurable_pi_iff.mpr fun j ↦ (hφ j).comp (measurable_pi_apply j)
  rw [Measure.map_map (measurable_pi_apply i) hmeas,
    Measure.map_map (hφ i) (measurable_pi_apply i)]
  rfl

/-- Pushing a probability measure `π` on `Fin d → ℝ` forward coordinatewise along measurable maps
`φ i` produces a probability measure. -/
theorem isProbabilityMeasure_map_pi_map {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, Measurable (φ i)) :
    IsProbabilityMeasure (π.map (fun x i ↦ φ i (x i))) := by
  have hmeas : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ φ i (x i)) :=
    measurable_pi_iff.mpr fun i ↦ (hφ i).comp (measurable_pi_apply i)
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Pushing a probability measure on `Fin d → ℝ` with atomless `i`-th marginal forward
coordinatewise along strictly monotone maps `φ` preserves atomlessness of the `i`-th marginal. -/
theorem nullSingletonClass_map_eval_pi_map {d : ℕ} (π : Measure (Fin d → ℝ))
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, StrictMono (φ i))
    (i : Fin d) [NullSingletonClass (π.map (fun x ↦ x i))] :
    NullSingletonClass ((π.map (fun x j ↦ φ j (x j))).map (fun y ↦ y i)) := by
  rw [map_eval_map_pi_map π (fun j ↦ (hφ j).monotone.measurable) i]
  exact Measure.nullSingletonClass_map_of_strictMono _ (hφ i)

/-- **Strict monotone coordinatewise invariance of multivariate Sklar's copula**: pushing a
probability measure `π` on `Fin d → ℝ` with atomless marginals forward along
`fun x i ↦ φ i (x i)` for strictly monotone maps `φ i : ℝ → ℝ` leaves `multivariateSklarCopula`
invariant. -/
theorem multivariateSklarCopula_map_pi_map {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, StrictMono (φ i)) :
    @multivariateSklarCopula d (π.map (fun x i ↦ φ i (x i)))
        (isProbabilityMeasure_map_pi_map π fun i ↦ (hφ i).monotone.measurable)
        (fun i ↦ nullSingletonClass_map_eval_pi_map π hφ i) =
      multivariateSklarCopula π := by
  have hφm : ∀ i, Measurable (φ i) := fun i ↦ (hφ i).monotone.measurable
  have hcomp_meas : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ φ i (x i)) :=
    measurable_pi_iff.mpr fun i ↦ (hφm i).comp (measurable_pi_apply i)
  let _ : IsProbabilityMeasure (π.map (fun x i ↦ φ i (x i))) :=
    isProbabilityMeasure_map_pi_map π hφm
  let _ : ∀ i : Fin d, NullSingletonClass ((π.map (fun x j ↦ φ j (x j))).map (fun y ↦ y i)) :=
    fun i ↦ nullSingletonClass_map_eval_pi_map π hφ i
  ext u
  have hset_meas : MeasurableSet
      {y : Fin d → ℝ |
        ∀ i, cdfUnit ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ u i} := by
    have heq :
        {y : Fin d → ℝ |
            ∀ i, cdfUnit ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ u i} =
          ⋂ i : Fin d, {y : Fin d → ℝ |
            cdf ((π.map (fun x j ↦ φ j (x j))).map (fun z ↦ z i)) (y i) ≤ (u i : ℝ)} := by
      ext y; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((monotone_cdf _).measurable.comp (measurable_pi_apply i)) measurable_const
  rw [multivariateSklarCopula_apply, multivariateSklarCopula_apply,
    map_measureReal_apply hcomp_meas hset_meas]
  congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hi_prob : IsProbabilityMeasure (π.map (fun z : Fin d → ℝ ↦ z i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, coe_cdfUnit, coe_cdfUnit,
    map_eval_map_pi_map π hφm i, cdf_map_strictMono_apply _ (hφ i) (x i)]

/-- Atomic non-uniqueness witness: for `Measure.dirac a` on `Fin d → ℝ` (`d ≥ 1`), *every*
`d`-copula `C` satisfies Sklar's equation simultaneously. -/
theorem measureReal_Iic_dirac_eq_copula_cdfUnit {d : ℕ} [NeZero d] (a : Fin d → ℝ)
    (C : MultivariateCopula d) (x : Fin d → ℝ) :
    (Measure.dirac a).real (Set.Iic x) =
      C (fun i ↦ cdfUnit ((Measure.dirac a).map (fun y ↦ y i)) (x i)) := by
  have hcdf (i : Fin d) :
      cdfUnit ((Measure.dirac a).map (fun y ↦ y i)) (x i) = if a i ≤ x i then 1 else 0 := by
    ext
    rw [coe_cdfUnit, cdf_eq_real, measureReal_def,
      Measure.map_dirac' (measurable_pi_apply i), Measure.dirac_apply' (a i) measurableSet_Iic]
    split_ifs with hax <;> simp [hax]
  simp_rw [hcdf]
  rw [measureReal_def, Measure.dirac_apply' a measurableSet_Iic]
  by_cases ha : a ≤ x
  · have h1 : (fun i : Fin d ↦ if a i ≤ x i then (1 : unitInterval) else 0) = 1 :=
      funext fun i ↦ by simp [ha i]
    rw [Set.indicator_of_mem ha, Pi.one_apply, ENNReal.toReal_one, h1, C.map_one]
  · have hnot : ∃ i, ¬ a i ≤ x i := by
      by_contra h; exact ha fun i ↦ not_not.mp (not_exists.mp h i)
    obtain ⟨i, hi⟩ := hnot
    rw [Set.indicator_of_notMem ha, ENNReal.toReal_zero,
      C.map_eq_zero_of_apply_eq_zero (i := i) (by simp [hi])]

end ProbabilityTheory
