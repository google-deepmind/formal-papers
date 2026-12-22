module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction

/-!
# Product-Measure Total-Variation Tensorization and Parallel Kernel Contraction

Markov data-processing contraction, signed event-supremum and Scheffé–Hahn attainment, binary and
finite heterogeneous product tensorization bounds, and coordinatewise parallel Markov kernel
contraction for normalized total-variation distance `ProbabilityTheory.probTvDist` on general
measurable spaces.

## Main declarations

* `ProbabilityTheory.probTvDist_comp_le_of_univ_eq`, `ProbabilityTheory.probTvDist_comp_le`:
  Markov kernel data-processing contraction `probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ probTvDist P Q` for
  equal-mass finite measures and for probability measures.
* `ProbabilityTheory.exists_measurableSet_probTvDist_eq`,
  `ProbabilityTheory.probTvDist_eq_iSup_measureReal_sub_univ`,
  `ProbabilityTheory.probTvDist_eq_measureReal_sub_singleton_lt`:
  Hahn–Jordan event attainment, signed event-supremum formula, and Scheffé's explicit finite Hahn
  set `{x | Q.real {x} < P.real {x}}`.
* `ProbabilityTheory.probTvDist_prod_le`, `ProbabilityTheory.probTvDist_pi_le_one_sub_prod`,
  `ProbabilityTheory.probTvDist_pi_le_sum_probTvDist`,
  `ProbabilityTheory.probTvDist_pi_le_min_one_sum`, `ProbabilityTheory.probTvDist_le_probTvDist_pi`:
  binary product overlap bound, exact Weierstrass product tensorization bound, subadditive sum and
  clamped-sum upper bounds, and coordinate marginal lower bound over arbitrary finite families of
  heterogeneous measurable spaces.
* `ProbabilityTheory.Kernel.parallelPi`, `ProbabilityTheory.Kernel.parallelPi_apply`,
  `ProbabilityTheory.Kernel.instIsMarkovKernelParallelPi`,
  `ProbabilityTheory.Kernel.parallelPi_comp_pi`, `ProbabilityTheory.probTvDist_pi_comp_le`:
  dependent finite parallel product of Markov kernels, product pushforward factorization, and
  coordinatewise channel contraction on product measures.
* `ProbabilityTheory.exists_nontrivial_probTvDist_prod_witness`,
  `ProbabilityTheory.exists_nontrivial_parallelPi_witness`:
  concrete heterogeneous product witnesses demonstrating strict marginal-vs-product-vs-sum
  separation and non-constant parallel kernel contraction.

## References

* Aryeh Kontorovich, *On the tensorization of the variational distance*, arXiv:2409.10368 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Markov data processing and Scheffé–Hahn event attainment -/

section DataProcessing

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Markov data-processing inequality** for normalized total-variation distance on finite measures
of equal total mass: pushing forward `P` and `Q` with `P Set.univ = Q Set.univ` through a Markov
kernel `κ : Kernel α β` does not increase `probTvDist`. -/
theorem probTvDist_comp_le_of_univ_eq (κ : Kernel α β) [IsMarkovKernel κ]
    {P Q : Measure α} [IsFiniteMeasure P] (h : P Set.univ = Q Set.univ) :
    probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ probTvDist P Q := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_comp_le κ h) (by norm_num)

/-- **Markov data-processing inequality** for normalized total-variation distance on probability
measures: `probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ probTvDist P Q` for every Markov kernel `κ`. -/
theorem probTvDist_comp_le (κ : Kernel α β) [IsMarkovKernel κ]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ probTvDist P Q :=
  probTvDist_comp_le_of_univ_eq κ (by simp)

end DataProcessing

section ScheffeHahn

variable {E : Type*} [MeasurableSpace E]

/-- **Hahn–Jordan event attainment** for normalized total-variation distance: for any probability
measures `P` and `Q` on `E`, there exists a measurable event `A : Set E` attaining
`probTvDist P Q = P.real A - Q.real A`. -/
theorem exists_measurableSet_probTvDist_eq (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ A : Set E, MeasurableSet A ∧ probTvDist P Q = P.real A - Q.real A := by
  set j := (P.toSignedMeasure - Q.toSignedMeasure).toJordanDecomposition with hj
  obtain ⟨S, hS, hpos, hneg⟩ := j.mutuallySingular
  have hpeq : j.posPart Set.univ = j.negPart Set.univ :=
    Measure.toJordanDecomposition_toSignedMeasure_sub_posPart_univ_eq_negPart_univ_iff.2
      (by simp)
  have htv : tvDist P Q = 2 * j.posPart.real Set.univ := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ, ← hj, ← hpeq,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def, two_mul]
  have hSc : j.posPart.real Set.univ = P.real Sᶜ - Q.real Sᶜ := by
    have h1 :=
      (P.toSignedMeasure - Q.toSignedMeasure).apply_eq_posPart_real_sub_negPart_real hS.compl
    rw [Measure.toSignedMeasure_sub_apply hS.compl, ← hj, measureReal_def j.negPart, hneg,
      ENNReal.toReal_zero, sub_zero] at h1
    have h2 : j.posPart Set.univ = j.posPart Sᶜ := by
      rw [← measure_add_measure_compl hS, hpos, zero_add]
    rw [measureReal_def, h2, ← measureReal_def, ← h1]
  refine ⟨Sᶜ, hS.compl, ?_⟩
  rw [probTvDist_def, htv, hSc]
  ring

/-- Signed measurable-event supremum representation of normalized total-variation distance for
probability measures: `probTvDist P Q = ⨆ (A : Set E) (_ : MeasurableSet A), (P.real A - Q.real A)`.
-/
theorem probTvDist_eq_iSup_measureReal_sub_univ (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q = ⨆ (A : Set E) (_ : MeasurableSet A), (P.real A - Q.real A) := by
  have hle : ∀ A : Set E, (⨆ (_ : MeasurableSet A), (P.real A - Q.real A)) ≤ probTvDist P Q := by
    intro A
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA]
      exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P Q hA)
    · simp [hA, probTvDist_nonneg P Q]
  have hbdd : BddAbove (range fun A : Set E ↦ ⨆ (_ : MeasurableSet A), (P.real A - Q.real A)) :=
    ⟨probTvDist P Q, by rintro _ ⟨A, rfl⟩; exact hle A⟩
  refine le_antisymm ?_ (ciSup_le hle)
  obtain ⟨A, hA, hAq⟩ := exists_measurableSet_probTvDist_eq P Q
  exact hAq.trans_le ((ciSup_pos hA).symm.le.trans (le_ciSup hbdd A))

private lemma measureReal_sub_eq_sum_ite_singleton [Fintype E] [MeasurableSingletonClass E]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] (A : Set E)
    [DecidablePred (· ∈ A)] :
    P.real A - Q.real A = ∑ x : E, if x ∈ A then P.real {x} - Q.real {x} else 0 := by
  classical
  have hPA : P.real A = ∑ x ∈ A.toFinset, P.real {x} := by
    rw [sum_measureReal_singleton, Set.coe_toFinset]
  have hQA : Q.real A = ∑ x ∈ A.toFinset, Q.real {x} := by
    rw [sum_measureReal_singleton, Set.coe_toFinset]
  rw [hPA, hQA, ← Finset.sum_sub_distrib, ← Finset.univ_inter A.toFinset, ← Finset.sum_ite_mem]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- **Scheffé's finite Hahn-set identity**: on a finite measurable space with measurable singletons,
the normalized total-variation distance between probability measures `P` and `Q` is attained on the
strict likelihood-excess event `{x : E | Q.real {x} < P.real {x}}`. -/
theorem probTvDist_eq_measureReal_sub_singleton_lt [Finite E] [MeasurableSingletonClass E]
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      P.real {x : E | Q.real {x} < P.real {x}} - Q.real {x : E | Q.real {x} < P.real {x}} := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let H : Set E := {x : E | Q.real {x} < P.real {x}}
  have hH_meas : MeasurableSet H := H.toFinite.measurableSet
  have hmax : ∀ A : Set E, P.real A - Q.real A ≤ P.real H - Q.real H := fun A ↦ by
    rw [measureReal_sub_eq_sum_ite_singleton P Q A, measureReal_sub_eq_sum_ite_singleton P Q H]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hxA : x ∈ A <;> by_cases hxH : x ∈ H
    · simp [hxA, hxH]
    · simp only [hxA, hxH, ↓reduceIte]
      have hnot : ¬ Q.real {x} < P.real {x} := hxH
      linarith
    · simp only [hxA, hxH, ↓reduceIte]
      have hlt : Q.real {x} < P.real {x} := hxH
      linarith
    · simp [hxA, hxH]
  refine le_antisymm ?_ ((le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P Q hH_meas))
  rw [probTvDist_eq_iSup_measureReal_sub_univ]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]; exact hmax A
  · simp only [hA, ciSup_neg, not_false_eq_true, Real.sSup_empty]
    simpa using hmax ∅

end ScheffeHahn

/-! ### Binary and heterogeneous finite product total-variation inequalities -/

section ProductTVBounds

private lemma probTvDist_eq_one_sub_inf_real_univ {E : Type*} [MeasurableSpace E]
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q = 1 - (P ⊓ Q).real Set.univ := by
  have h := tvDist_eq_two_mul_real_univ_sub_inf_real_univ (μ := P) (ν := Q) (by simp)
  rw [probTvDist_def, h, probReal_univ]
  ring

/-- **Binary product total-variation overlap bound**: for probability measures `μ, ν` on `α` and
`μ', ν'` on `β`, `probTvDist (μ.prod μ') (ν.prod ν')` is at most
`probTvDist μ ν + probTvDist μ' ν' - probTvDist μ ν * probTvDist μ' ν'`. -/
theorem probTvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (μ' ν' : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    probTvDist (μ.prod μ') (ν.prod ν') ≤
      probTvDist μ ν + probTvDist μ' ν' - probTvDist μ ν * probTvDist μ' ν' := by
  set σ : Measure α := μ ⊓ ν
  set σ' : Measure β := μ' ⊓ ν'
  have hfin_σ : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  have hfin_σ' : IsFiniteMeasure σ' := isFiniteMeasure_of_le μ' inf_le_left
  have hle_prod : σ.prod σ' ≤ (μ.prod μ') ⊓ (ν.prod ν') :=
    le_inf (Measure.prod_mono inf_le_left inf_le_left)
      (Measure.prod_mono inf_le_right inf_le_right)
  have hfin_inf : IsFiniteMeasure ((μ.prod μ') ⊓ (ν.prod ν')) :=
    isFiniteMeasure_of_le (μ.prod μ') inf_le_left
  have huniv_le : (σ.prod σ').real Set.univ ≤ ((μ.prod μ') ⊓ (ν.prod ν')).real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.measure_mono_left hle_prod Set.univ)
  have hprod_univ : (σ.prod σ').real Set.univ = σ.real Set.univ * σ'.real Set.univ := by
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [probTvDist_eq_one_sub_inf_real_univ (μ.prod μ') (ν.prod ν'),
    probTvDist_eq_one_sub_inf_real_univ μ ν, probTvDist_eq_one_sub_inf_real_univ μ' ν']
  linarith [huniv_le, hprod_univ]

private lemma probTvDist_pi_fin_le_one_sub_prod :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (P Q : ∀ i, Measure (α i))
      [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)],
      probTvDist (Measure.pi P) (Measure.pi Q) ≤
        1 - ∏ i : Fin n, (1 - probTvDist (P i) (Q i))
  | 0, α, _, P, Q, _, _ => by
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q, probTvDist_self]
    simp
  | n + 1, α, _, P, Q, _, _ => by
    let i₀ : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove α i₀
    let P' : ∀ j : Fin n, Measure (α (i₀.succAbove j)) := fun j ↦ P (i₀.succAbove j)
    let Q' : ∀ j : Fin n, Measure (α (i₀.succAbove j)) := fun j ↦ Q (i₀.succAbove j)
    have hP_map : (Measure.pi P).map e = (P i₀).prod (Measure.pi P') :=
      (measurePreserving_piFinSuccAbove P i₀).map_eq
    have hQ_map : (Measure.pi Q).map e = (Q i₀).prod (Measure.pi Q') :=
      (measurePreserving_piFinSuccAbove Q i₀).map_eq
    have heq : probTvDist (Measure.pi P) (Measure.pi Q) =
        probTvDist ((P i₀).prod (Measure.pi P')) ((Q i₀).prod (Measure.pi Q')) := by
      rw [← hP_map, ← hQ_map, probTvDist_map_eq_of_measurableEquiv e]
    have hbin := probTvDist_prod_le (P i₀) (Q i₀) (Measure.pi P') (Measure.pi Q')
    have hih := probTvDist_pi_fin_le_one_sub_prod n P' Q'
    have hd0 : 0 ≤ 1 - probTvDist (P i₀) (Q i₀) :=
      sub_nonneg.mpr (probTvDist_le_one (P i₀) (Q i₀))
    have hmul : (1 - probTvDist (P i₀) (Q i₀)) *
          (∏ j : Fin n, (1 - probTvDist (P' j) (Q' j))) ≤
        (1 - probTvDist (P i₀) (Q i₀)) * (1 - probTvDist (Measure.pi P') (Measure.pi Q')) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    rw [heq, Fin.prod_univ_succAbove _ i₀]
    linarith

/-- **Heterogeneous product total-variation tensorization**: for any finite index type `ι` and
probability measures `P i, Q i` on measurable spaces `α i`,
`probTvDist (Measure.pi P) (Measure.pi Q) ≤ 1 - ∏ i : ι, (1 - probTvDist (P i) (Q i))`. -/
theorem probTvDist_pi_le_one_sub_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    probTvDist (Measure.pi P) (Measure.pi Q) ≤
      1 - ∏ i : ι, (1 - probTvDist (P i) (Q i)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em := MeasurableEquiv.piCongrLeft α e
  have hP : (Measure.pi fun j ↦ P (e j)).map em = Measure.pi P := Measure.pi_map_piCongrLeft e P
  have hQ : (Measure.pi fun j ↦ Q (e j)).map em = Measure.pi Q := Measure.pi_map_piCongrLeft e Q
  rw [← hP, ← hQ, probTvDist_map_eq_of_measurableEquiv em,
    ← e.prod_comp (fun i ↦ 1 - probTvDist (P i) (Q i))]
  exact probTvDist_pi_fin_le_one_sub_prod (Fintype.card ι) (fun j ↦ P (e j)) (fun j ↦ Q (e j))

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_cons_self a s)
    have ha1 : 0 ≤ 1 - x a := sub_nonneg.mpr (hx1 a (Finset.mem_cons_self a s))
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi ↦ hx0 i (Finset.mem_cons_of_mem hi)
    have hstep := mul_le_mul_of_nonneg_left
      (ih (fun i hi ↦ hx0 i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hx1 i (Finset.mem_cons_of_mem hi))) ha1
    nlinarith

/-- **Subadditivity of normalized total-variation distance on heterogeneous finite products**:
`probTvDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i : ι, probTvDist (P i) (Q i)`. -/
theorem probTvDist_pi_le_sum_probTvDist {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    probTvDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i : ι, probTvDist (P i) (Q i) := by
  have hprod := probTvDist_pi_le_one_sub_prod P Q
  have hw := one_sub_sum_le_prod_one_sub (Finset.univ : Finset ι)
    (fun i _ ↦ probTvDist_nonneg (P i) (Q i)) (fun i _ ↦ probTvDist_le_one (P i) (Q i))
  linarith

/-- **Clamped subadditive product bound** for normalized total-variation distance:
`probTvDist (Measure.pi P) (Measure.pi Q) ≤ min 1 (∑ i : ι, probTvDist (P i) (Q i))`. -/
theorem probTvDist_pi_le_min_one_sum {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    probTvDist (Measure.pi P) (Measure.pi Q) ≤ min 1 (∑ i : ι, probTvDist (P i) (Q i)) :=
  le_min (probTvDist_le_one (Measure.pi P) (Measure.pi Q)) (probTvDist_pi_le_sum_probTvDist P Q)

/-- **Coordinate marginal lower bound** for product total-variation distance: for every coordinate
`i : ι`, `probTvDist (P i) (Q i) ≤ probTvDist (Measure.pi P) (Measure.pi Q)`. -/
theorem probTvDist_le_probTvDist_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] (i : ι) :
    probTvDist (P i) (Q i) ≤ probTvDist (Measure.pi P) (Measure.pi Q) := by
  rw [← (measurePreserving_eval P i).map_eq, ← (measurePreserving_eval Q i).map_eq]
  exact probTvDist_map_le (measurable_pi_apply i) (Measure.pi P) (Measure.pi Q)

end ProductTVBounds

/-! ### Heterogeneous parallel product kernel and coordinatewise channel contraction -/

namespace Kernel

private lemma measurable_pi_kernel_fin :
    ∀ (n : ℕ) {α β : Fin n → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
      (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)],
      Measurable fun x : (∀ i, α i) ↦ Measure.pi fun i ↦ κ i (x i)
  | 0, α, β, _, _, κ, _ => by
    have hconst : (fun x : (∀ i, α i) ↦ Measure.pi fun i ↦ κ i (x i)) =
        fun _ ↦ Measure.dirac isEmptyElim := by
      ext1 x; exact Measure.pi_of_empty fun i ↦ κ i (x i)
    rw [hconst]; exact measurable_const
  | n + 1, α, β, _, _, κ, _ => by
    let i₀ : Fin (n + 1) := 0
    let η : Kernel (∀ j : Fin n, α (i₀.succAbove j)) (∀ j : Fin n, β (i₀.succAbove j)) :=
      { toFun := fun y ↦ Measure.pi fun j ↦ κ (i₀.succAbove j) (y j)
        measurable' := measurable_pi_kernel_fin n (fun j ↦ κ (i₀.succAbove j)) }
    have hη_markov : IsMarkovKernel η :=
      ⟨fun y ↦ Measure.pi.instIsProbabilityMeasure fun j ↦ κ (i₀.succAbove j) (y j)⟩
    let eα := MeasurableEquiv.piFinSuccAbove α i₀
    let eβ := (MeasurableEquiv.piFinSuccAbove β i₀).symm
    let ζ : Kernel (∀ i, α i) (∀ i, β i) := ((κ i₀ ∥ₖ η).comap eα eα.measurable).map eβ
    have hζ_eq : (ζ : (∀ i, α i) → Measure (∀ i, β i)) =
        fun x ↦ Measure.pi fun i ↦ κ i (x i) := by
      ext1 x
      change (((κ i₀ ∥ₖ η).comap eα eα.measurable).map eβ) x = Measure.pi fun i ↦ κ i (x i)
      rw [Kernel.map_apply _ eβ.measurable, Kernel.comap_apply, Kernel.parallelComp_apply]
      have heα_fst : (eα x).1 = x i₀ := rfl
      have heα_snd : η (eα x).2 = Measure.pi fun j : Fin n ↦ κ (i₀.succAbove j)
          (x (i₀.succAbove j)) := rfl
      rw [heα_fst, heα_snd]
      exact (measurePreserving_piFinSuccAbove (fun i ↦ κ i (x i)) i₀).symm.map_eq
    exact hζ_eq ▸ ζ.measurable

/-- Measurability of the dependent product-measure map `x ↦ Measure.pi fun i ↦ κ i (x i)` for a
finite family of Markov kernels `κ`. -/
theorem measurable_pi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable fun x : (∀ i, α i) ↦ Measure.pi fun i ↦ κ i (x i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let η : Kernel (∀ j, α (e j)) (∀ j, β (e j)) :=
    { toFun := fun y ↦ Measure.pi fun j ↦ κ (e j) (y j)
      measurable' := measurable_pi_kernel_fin (Fintype.card ι) (fun j ↦ κ (e j)) }
  let eα := (MeasurableEquiv.piCongrLeft α e).symm
  let eβ := MeasurableEquiv.piCongrLeft β e
  let ζ : Kernel (∀ i, α i) (∀ i, β i) := (η.comap eα eα.measurable).map eβ
  have hζ_eq : (ζ : (∀ i, α i) → Measure (∀ i, β i)) =
      fun x ↦ Measure.pi fun i ↦ κ i (x i) := by
    ext1 x
    change ((η.comap eα eα.measurable).map eβ) x = Measure.pi fun i ↦ κ i (x i)
    rw [Kernel.map_apply _ eβ.measurable, Kernel.comap_apply]
    have harg : (fun j ↦ κ (e j) (eα x j)) = fun j ↦ κ (e j) (x (e j)) := by
      ext1 j
      have hx : eα x j = x (e j) := by simp [eα, MeasurableEquiv.piCongrLeft]
      rw [hx]
    change (Measure.pi fun j ↦ κ (e j) (eα x j)).map eβ = Measure.pi fun i ↦ κ i (x i)
    rw [harg]
    exact Measure.pi_map_piCongrLeft e fun i ↦ κ i (x i)
  exact hζ_eq ▸ ζ.measurable

/-- **Heterogeneous parallel product kernel** $\bigotimes_{i \in \iota} \kappa_i$ over a finite
index type `ι`: maps `x : ∀ i, α i` to `Measure.pi fun i ↦ κ i (x i)` when every coordinate kernel
`κ i` is a Markov kernel, and equals the zero kernel `0` otherwise. -/
def parallelPi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) : Kernel (∀ i, α i) (∀ i, β i) :=
  @dite _ (∀ i, IsMarkovKernel (κ i)) (Classical.propDecidable _)
    (fun h ↦
      { toFun := fun x ↦ Measure.pi fun i ↦ κ i (x i)
        measurable' := @measurable_pi ι _ α β _ _ κ h })
    (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.parallelPi`. -/
theorem parallelPi_def {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) :
    parallelPi κ =
      @dite _ (∀ i, IsMarkovKernel (κ i)) (Classical.propDecidable _)
        (fun h ↦
          { toFun := fun x ↦ Measure.pi fun i ↦ κ i (x i)
            measurable' := @measurable_pi ι _ α β _ _ κ h })
        (fun _ ↦ 0) := by
  rfl

/-- Pointwise evaluation of `Kernel.parallelPi κ` when every `κ i` is a Markov kernel:
`(Kernel.parallelPi κ) x = Measure.pi fun i ↦ κ i (x i)`. -/
@[simp, grind =] theorem parallelPi_apply {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [h : ∀ i, IsMarkovKernel (κ i)] (x : ∀ i, α i) :
    parallelPi κ x = Measure.pi fun i ↦ κ i (x i) := by
  rw [parallelPi, dite_eq_left h, coe_mk]

/-- When not every coordinate kernel `κ i` is a Markov kernel, `Kernel.parallelPi κ = 0`. -/
theorem parallelPi_of_not_forall_isMarkovKernel {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) (h : ¬ ∀ i, IsMarkovKernel (κ i)) :
    parallelPi κ = 0 := by
  rw [parallelPi, dite_eq_right h]

/-- The parallel product `Kernel.parallelPi κ` of a finite family of Markov kernels is a Markov
kernel. -/
instance instIsMarkovKernelParallelPi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (parallelPi κ) :=
  ⟨fun x ↦ by rw [parallelPi_apply]; infer_instance⟩

private lemma lintegral_fin_prod_eq_prod :
    ∀ (n : ℕ) {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
      (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
      {f : ∀ i, E i → ℝ≥0∞}, (∀ i, Measurable (f i)) →
      ∫⁻ x : (∀ i, E i), ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂(μ i)
  | 0, E, _, μ, _, f, _ => by simp
  | n + 1, E, _, μ, _, f, hf => by
    let i₀ : Fin (n + 1) := 0
    have hmp := (measurePreserving_piFinSuccAbove μ i₀).symm
    let e := (MeasurableEquiv.piFinSuccAbove E i₀).symm
    have hmeas_prod : Measurable fun x : (∀ i, E i) ↦ ∏ i, f i (x i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
    calc
      ∫⁻ x : (∀ i, E i), ∏ i, f i (x i) ∂(Measure.pi μ)
          = ∫⁻ p : E i₀ × (∀ j : Fin n, E (i₀.succAbove j)), (∏ i, f i (e p i))
              ∂((μ i₀).prod (Measure.pi fun j : Fin n ↦ μ (i₀.succAbove j))) := by
            rw [← hmp.map_eq, MeasureTheory.lintegral_map hmeas_prod e.measurable]
      _ = ∫⁻ p : E i₀ × (∀ j : Fin n, E (i₀.succAbove j)),
            f i₀ p.1 * (∏ j : Fin n, f (i₀.succAbove j) (p.2 j))
            ∂((μ i₀).prod (Measure.pi fun j : Fin n ↦ μ (i₀.succAbove j))) := by
            refine lintegral_congr fun p ↦ ?_
            rw [Fin.prod_univ_succAbove _ i₀]
            have h0 : e p i₀ = p.1 := by simp [e]
            have hs : ∀ j : Fin n, e p (i₀.succAbove j) = p.2 j := fun j ↦ by simp [e]
            simp only [h0, hs]
      _ = (∫⁻ a, f i₀ a ∂(μ i₀)) *
            ∫⁻ y : (∀ j : Fin n, E (i₀.succAbove j)),
              (∏ j : Fin n, f (i₀.succAbove j) (y j))
              ∂(Measure.pi fun j : Fin n ↦ μ (i₀.succAbove j)) :=
            lintegral_prod_mul (hf i₀).aemeasurable
              (Finset.measurable_prod Finset.univ fun j _ ↦
                (hf (i₀.succAbove j)).comp (measurable_pi_apply j)).aemeasurable
      _ = ∏ i : Fin (n + 1), ∫⁻ a, f i a ∂(μ i) := by
            rw [lintegral_fin_prod_eq_prod n
              (fun j : Fin n ↦ μ (i₀.succAbove j)) (fun j : Fin n ↦ hf (i₀.succAbove j)),
              Fin.prod_univ_succAbove _ i₀]

private lemma lintegral_prod_eval_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (∀ i, E i), ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂(μ i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em := MeasurableEquiv.piCongrLeft E e
  have hmeas_prod : Measurable fun x : (∀ i, E i) ↦ ∏ i, f i (x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  calc
    ∫⁻ x : (∀ i, E i), ∏ i, f i (x i) ∂(Measure.pi μ)
        = ∫⁻ y : (∀ j, E (e j)), (∏ i, f i (em y i)) ∂(Measure.pi fun j ↦ μ (e j)) := by
          rw [← Measure.pi_map_piCongrLeft e μ,
            MeasureTheory.lintegral_map hmeas_prod em.measurable]
    _ = ∫⁻ y : (∀ j, E (e j)), (∏ j, f (e j) (y j)) ∂(Measure.pi fun j ↦ μ (e j)) := by
          refine lintegral_congr fun y ↦ ?_
          rw [← e.prod_comp]
          exact Finset.prod_congr rfl fun j _ ↦ by
            simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    _ = ∏ j, ∫⁻ a, f (e j) a ∂(μ (e j)) :=
          lintegral_fin_prod_eq_prod (Fintype.card ι) (fun j ↦ μ (e j)) (fun j ↦ hf (e j))
    _ = ∏ i, ∫⁻ a, f i a ∂(μ i) := e.prod_comp fun i ↦ ∫⁻ a, f i a ∂(μ i)

/-- **Product pushforward factorization** for `Kernel.parallelPi`: pushing forward a product
probability measure `Measure.pi P` through `Kernel.parallelPi κ` yields the product of the
coordinate pushforwards `Measure.pi fun i ↦ κ i ∘ₘ P i`. -/
theorem parallelPi_comp_pi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] :
    parallelPi κ ∘ₘ Measure.pi P = Measure.pi fun i ↦ κ i ∘ₘ P i := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (parallelPi κ).aemeasurable]
  have hintegrand : (fun x ↦ parallelPi κ x (Set.univ.pi s)) =
      fun x : (∀ i, α i) ↦ ∏ i, κ i (x i) (s i) := by
    ext1 x
    rw [parallelPi_apply, Measure.pi_pi]
  rw [hintegrand, lintegral_prod_eval_pi P (fun i ↦ (κ i).measurable_coe (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.bind_apply (hs i) (κ i).aemeasurable).symm

end Kernel

/-- **Product channel data-processing inequality**: pushing forward coordinate probability measures
`P i` and `Q i` through Markov kernels `κ i` cannot increase the product normalized total-variation
distance. -/
theorem probTvDist_pi_comp_le {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)]
    (P Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    probTvDist (Measure.pi fun i ↦ κ i ∘ₘ P i) (Measure.pi fun i ↦ κ i ∘ₘ Q i) ≤
      probTvDist (Measure.pi P) (Measure.pi Q) := by
  rw [← Kernel.parallelPi_comp_pi κ P, ← Kernel.parallelPi_comp_pi κ Q]
  exact probTvDist_comp_le (Kernel.parallelPi κ) (Measure.pi P) (Measure.pi Q)

/-! ### Domain-authentic non-vacuity and strict separation witnesses -/

section Witnesses

private def witnessP0 : Measure (Fin 2) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 4 : ℝ≥0∞) • Measure.dirac 0

private def witnessQ0 : Measure (Fin 2) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (3 / 4 : ℝ≥0∞) • Measure.dirac 0

private def witnessP1 : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private def witnessQ1 : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private lemma isProbabilityMeasure_witnessP0 : IsProbabilityMeasure witnessP0 := ⟨by
  simp only [witnessP0, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]⟩

private lemma isProbabilityMeasure_witnessQ0 : IsProbabilityMeasure witnessQ0 := ⟨by
  simp only [witnessQ0, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]⟩

private lemma isProbabilityMeasure_witnessP1 : IsProbabilityMeasure witnessP1 := ⟨by
  simp only [witnessP1, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

private lemma isProbabilityMeasure_witnessQ1 : IsProbabilityMeasure witnessQ1 := ⟨by
  simp only [witnessQ1, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

attribute [local instance] isProbabilityMeasure_witnessP0 isProbabilityMeasure_witnessQ0
  isProbabilityMeasure_witnessP1 isProbabilityMeasure_witnessQ1

private lemma witnessP0_real_singleton (b : Fin 2) :
    witnessP0.real {b} = if b = 1 then 3 / 4 else 1 / 4 := by
  fin_cases b <;>
    simp [witnessP0, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      ENNReal.toReal_div]

private lemma witnessQ0_real_singleton (b : Fin 2) :
    witnessQ0.real {b} = if b = 1 then 1 / 4 else 3 / 4 := by
  fin_cases b <;>
    simp [witnessQ0, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      ENNReal.toReal_div]

private lemma witnessP1_real_singleton (y : Fin 3) :
    witnessP1.real {y} = if y = 0 ∨ y = 1 then 1 / 2 else 0 := by
  fin_cases y <;>
    simp [witnessP1, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma witnessQ1_real_singleton (y : Fin 3) :
    witnessQ1.real {y} = if y = 1 ∨ y = 2 then 1 / 2 else 0 := by
  fin_cases y <;>
    simp [witnessQ1, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma probTvDist_witness0 : probTvDist witnessP0 witnessQ0 = 1 / 2 := by
  classical
  rw [probTvDist_eq_measureReal_sub_singleton_lt,
    measureReal_sub_eq_sum_ite_singleton witnessP0 witnessQ0, Fin.sum_univ_two]
  simp only [Set.mem_ofPred, witnessP0_real_singleton, witnessQ0_real_singleton]
  norm_num

private lemma probTvDist_witness1 : probTvDist witnessP1 witnessQ1 = 1 / 2 := by
  classical
  rw [probTvDist_eq_measureReal_sub_singleton_lt,
    measureReal_sub_eq_sum_ite_singleton witnessP1 witnessQ1, Fin.sum_univ_three]
  simp only [Set.mem_ofPred, witnessP1_real_singleton, witnessQ1_real_singleton]
  norm_num

private lemma probTvDist_witness_prod :
    probTvDist (witnessP0.prod witnessP1) (witnessQ0.prod witnessQ1) = 3 / 4 := by
  classical
  have hatomP : ∀ b y, (witnessP0.prod witnessP1).real {(b, y)} =
      witnessP0.real {b} * witnessP1.real {y} := fun b y ↦ by
    rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have hatomQ : ∀ b y, (witnessQ0.prod witnessQ1).real {(b, y)} =
      witnessQ0.real {b} * witnessQ1.real {y} := fun b y ↦ by
    rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  rw [probTvDist_eq_measureReal_sub_singleton_lt,
    measureReal_sub_eq_sum_ite_singleton (witnessP0.prod witnessP1) (witnessQ0.prod witnessQ1),
    Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Fin.sum_univ_three, Set.mem_ofPred, hatomP, hatomQ,
    witnessP0_real_singleton, witnessQ0_real_singleton,
    witnessP1_real_singleton, witnessQ1_real_singleton]
  norm_num

/-- **Heterogeneous binary product witness** on `Fin 2 × Fin 3`: exhibits explicit probability
measures `P₀, Q₀` on `Fin 2` and `P₁, Q₁` on `Fin 3` with exact normalized total-variation distance
`3 / 4` on `P₀ × P₁` vs `Q₀ × Q₁`, strictly separating both the coordinate maximum `1 / 2 > 0` and
the linear sum `1`, while attaining the overlap bound `P₀ + P₁ - P₀ * P₁`. -/
theorem exists_nontrivial_probTvDist_prod_witness :
    Nontrivial (Fin 2 × Fin 3) ∧
      ∃ (P₀ Q₀ : Measure (Fin 2)) (P₁ Q₁ : Measure (Fin 3)),
        IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q₀ ∧
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure Q₁ ∧
        0 < max (probTvDist P₀ Q₀) (probTvDist P₁ Q₁) ∧
        max (probTvDist P₀ Q₀) (probTvDist P₁ Q₁) < probTvDist (P₀.prod P₁) (Q₀.prod Q₁) ∧
        probTvDist (P₀.prod P₁) (Q₀.prod Q₁) =
          probTvDist P₀ Q₀ + probTvDist P₁ Q₁ - probTvDist P₀ Q₀ * probTvDist P₁ Q₁ ∧
        probTvDist (P₀.prod P₁) (Q₀.prod Q₁) < probTvDist P₀ Q₀ + probTvDist P₁ Q₁ := by
  refine ⟨inferInstance, witnessP0, witnessQ0, witnessP1, witnessQ1,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [probTvDist_witness0, probTvDist_witness1, probTvDist_witness_prod]
  norm_num

/-- **Heterogeneous parallel-kernel contraction witness** on the dependent product space
`∀ i : Fin 2, Fin (i.val + 2)` (with coordinate `0` in `Fin 2` and coordinate `1` in `Fin 3`):
exhibits coordinate probability measures `P, Q` and non-constant Markov kernels
`κ i : Kernel (Fin (i.val + 2)) (Fin 2)` whose parallel product `Kernel.parallelPi κ` strictly
contracts product total variation from `3 / 4` to `1 / 2 > 0`. -/
theorem exists_nontrivial_parallelPi_witness :
    Nontrivial (∀ i : Fin 2, Fin (i.val + 2)) ∧
      ∃ (P Q : ∀ i : Fin 2, Measure (Fin (i.val + 2)))
        (κ : ∀ i : Fin 2, Kernel (Fin (i.val + 2)) (Fin 2)),
        (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
        (∀ i, IsMarkovKernel (κ i)) ∧ (∀ i, ∃ x y : Fin (i.val + 2), κ i x ≠ κ i y) ∧
        max (probTvDist (P 0) (Q 0)) (probTvDist (P 1) (Q 1)) <
          probTvDist (Measure.pi P) (Measure.pi Q) ∧
        probTvDist (Measure.pi P) (Measure.pi Q) <
          probTvDist (P 0) (Q 0) + probTvDist (P 1) (Q 1) ∧
        0 < probTvDist (Kernel.parallelPi κ ∘ₘ Measure.pi P)
          (Kernel.parallelPi κ ∘ₘ Measure.pi Q) ∧
        probTvDist (Kernel.parallelPi κ ∘ₘ Measure.pi P)
          (Kernel.parallelPi κ ∘ₘ Measure.pi Q) <
          probTvDist (Measure.pi P) (Measure.pi Q) := by
  let α : Fin 2 → Type := fun i ↦ Fin (i.val + 2)
  have hnt : Nontrivial (∀ i : Fin 2, α i) :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩
  let P : ∀ i : Fin 2, Measure (α i) := fun
    | 0 => witnessP0
    | 1 => witnessP1
  let Q : ∀ i : Fin 2, Measure (α i) := fun
    | 0 => witnessQ0
    | 1 => witnessQ1
  have hP : ∀ i : Fin 2, IsProbabilityMeasure (P i) := fun
    | 0 => isProbabilityMeasure_witnessP0
    | 1 => isProbabilityMeasure_witnessP1
  have hQ : ∀ i : Fin 2, IsProbabilityMeasure (Q i) := fun
    | 0 => isProbabilityMeasure_witnessQ0
    | 1 => isProbabilityMeasure_witnessQ1
  let f₁ : Fin 3 → Fin 2 := fun y ↦ if y = 1 then 1 else 0
  let κ : ∀ i : Fin 2, Kernel (α i) (Fin 2) := fun
    | 0 => Kernel.id
    | 1 => Kernel.deterministic f₁ Measurable.of_discrete
  have hκ : ∀ i : Fin 2, IsMarkovKernel (κ i) := fun
    | 0 => inferInstance
    | 1 => inferInstance
  have hnonconst : ∀ i : Fin 2, ∃ x y : α i, κ i x ≠ κ i y := fun
    | 0 => ⟨(0 : Fin 2), (1 : Fin 2), fun h ↦ by
        have h1 := congrArg (fun μ : Measure (Fin 2) ↦ μ {1}) h
        simp [κ, Kernel.id_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete] at h1⟩
    | 1 => ⟨(0 : Fin 3), (1 : Fin 3), fun h ↦ by
        have h1 := congrArg (fun μ : Measure (Fin 2) ↦ μ {1}) h
        simp [κ, f₁, Kernel.deterministic_apply,
          Measure.dirac_apply' _ MeasurableSet.of_discrete] at h1⟩
  have hpi_tv : probTvDist (Measure.pi P) (Measure.pi Q) = 3 / 4 := by
    rw [← probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.piFinTwo α),
      (measurePreserving_piFinTwo P).map_eq, (measurePreserving_piFinTwo Q).map_eq]
    exact probTvDist_witness_prod
  have hcomp0P : κ 0 ∘ₘ P 0 = witnessP0 := Measure.id_comp
  have hcomp0Q : κ 0 ∘ₘ Q 0 = witnessQ0 := Measure.id_comp
  have hcomp1 : κ 1 ∘ₘ P 1 = κ 1 ∘ₘ Q 1 := by
    classical
    change Kernel.deterministic f₁ Measurable.of_discrete ∘ₘ witnessP1 =
      Kernel.deterministic f₁ Measurable.of_discrete ∘ₘ witnessQ1
    rw [Measure.deterministic_comp_eq_map, Measure.deterministic_comp_eq_map]
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
      simp [f₁, h0, h1, witnessP1, witnessQ1, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hpar_tv : probTvDist (Kernel.parallelPi κ ∘ₘ Measure.pi P)
      (Kernel.parallelPi κ ∘ₘ Measure.pi Q) = 1 / 2 := by
    rw [Kernel.parallelPi_comp_pi, Kernel.parallelPi_comp_pi]
    refine le_antisymm ?_ ?_
    · refine (probTvDist_pi_le_sum_probTvDist _ _).trans_eq ?_
      rw [Fin.sum_univ_two, hcomp0P, hcomp0Q, hcomp1, probTvDist_self, add_zero,
        probTvDist_witness0]
    · have hlow := probTvDist_le_probTvDist_pi (fun i ↦ κ i ∘ₘ P i) (fun i ↦ κ i ∘ₘ Q i) 0
      rwa [hcomp0P, hcomp0Q, probTvDist_witness0] at hlow
  refine ⟨hnt, P, Q, κ, hP, hQ, hκ, hnonconst, ?_⟩
  have hP0_eq : P 0 = witnessP0 := rfl
  have hQ0_eq : Q 0 = witnessQ0 := rfl
  have hP1_eq : P 1 = witnessP1 := rfl
  have hQ1_eq : Q 1 = witnessQ1 := rfl
  rw [hP0_eq, hQ0_eq, hP1_eq, hQ1_eq, probTvDist_witness0, probTvDist_witness1, hpi_tv, hpar_tv]
  norm_num

end Witnesses

end ProbabilityTheory
