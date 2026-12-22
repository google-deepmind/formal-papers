module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.EuclideanBallVC
public import Mathlib.Combinatorics.SetFamily.Shatter

import PaperLib.Combinatorics.SetFamily.HausslerPacking

/-!
# Haussler's $L^1$ Packing and Covering Bounds for VC Classes

Empirical and population $L^1(Q)$ packing and covering bounds for set families of bounded
Vapnik–Chervonenkis dimension and closed Euclidean balls, proved unconditionally in Lean under
standard Lean axioms from Haussler's combinatorial packing lemma, empirical-process Rademacher
symmetrization, and the closed-ball VC-dimension bounds:

1. **Trace VC-dimension bridge**: if $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ satisfies
   `HasVCDimLe 𝒞 v`, then for every finite sample tuple $x : \kappa \to \alpha$, the sample
   trace `tupleTrace 𝒞 x` has `Finset.vcDim` at most $v$.
2. **Set $L^1(Q)$ distance**: defines `ProbabilityTheory.l1RealDist Q A B := Q.real (A ∆ B)`,
   establishes its pseudometric properties (nonnegativity, symmetry, triangle inequality, integral
   representation), and specializes it to `TauCeti.Probability.empiricalMeasureOfFintype` and
   `TauCeti.Probability.empiricalFiniteMeasure`.
3. **Empirical $L^1(\hat{P}_x)$ Haussler covering theorem**: applies maximal Hamming separation
   and Haussler's packing lemma to `tupleTrace 𝒞 x` to obtain an internal $\varepsilon$-net
   $\mathcal{N} \subseteq \mathcal{C}$ of size at most
   $e (v + 1) (4 e / \varepsilon)^v$ for $\varepsilon \in (0, 2e]$.
4. **General $L^1(Q)$ Haussler packing and covering theorems**: for any probability measure $Q$
   and measurable VC class $\mathcal{C}$, bounds the growth of the pairwise symmetric-difference
   class $\mathcal{D} = \{A \triangle B : A, B \in \mathcal{A}\}$ on an $N$-sample by
   $(N + 1)^{2v}$, applies VC Rademacher symmetrization to extract a sample $x$ with empirical
   discrepancy below $\varepsilon / 2$, and lifts Haussler's packing lemma to
   $|\mathcal{A}| \le e (v + 1) (8 e / \varepsilon)^v$, yielding internal $L^1(Q)$
   $\varepsilon$-nets by maximal packing.
5. **Algebraic polynomial-rate helper and non-vacuity witnesses**: compares the Haussler covering
   bound at VC-dimension $d + 1$ against $e (2d + 1) (4e)^{2d + 1} \varepsilon^{-2d}$ for
   $1 \le d$ and $\varepsilon \in (0, 1]$, with concrete non-vacuity witnesses on `Fin 2` and `ℝ`.
6. **Closed Euclidean ball $L^1$ covering bounds**: combines general empirical and population
   VC covering bounds with `hasVCDimLe_closedBallFamily*`, yielding polynomial
   $O(\varepsilon^{-2d})$ covers for $1 \le d$ and singleton covers for $d = 0$.

## Main declarations

- `ProbabilityTheory.shattersSet_image_of_shatters_tupleTrace`,
  `ProbabilityTheory.HasVCDimLe.vcDim_tupleTrace_le`,
  `ProbabilityTheory.HasVCDimLe.vcDim_tupleTrace_fin_le`: sample-trace VC-dimension bridge.
- `ProbabilityTheory.l1RealDist`, `ProbabilityTheory.l1RealDist_def`,
  `ProbabilityTheory.l1RealDist_self`, `ProbabilityTheory.l1RealDist_comm`,
  `ProbabilityTheory.l1RealDist_nonneg`, `ProbabilityTheory.l1RealDist_le_one`,
  `ProbabilityTheory.l1RealDist_triangle`, `ProbabilityTheory.l1RealDist_eq_integral_indicator`,
  `ProbabilityTheory.l1RealDist_empiricalFiniteMeasure`,
  `ProbabilityTheory.l1RealDist_empiricalMeasureOfFintype`,
  `ProbabilityTheory.l1RealDist_empiricalMeasureOfFintype_fin`: $L^1(Q)$ symmetric-difference
  pseudometric on sets and empirical measure specializations.
- `ProbabilityTheory.exists_empirical_l1_cover_of_hasVCDimLe`,
  `ProbabilityTheory.exists_l1RealDist_empiricalMeasure_cover_of_hasVCDimLe`: empirical
  $L^1(\hat{P}_x)$ Haussler covering theorem.
- `ProbabilityTheory.card_le_haussler_of_l1RealDist_separated`,
  `ProbabilityTheory.exists_l1RealDist_cover_of_hasVCDimLe`: general $L^1(Q)$ Haussler packing
  and internal $\varepsilon$-covering theorems.
- `ProbabilityTheory.haussler_vc_cover_le_two_mul_dim_bound`,
  `ProbabilityTheory.haussler_vc_cover_le_two_mul_dim_bound_inv_pow`,
  `ProbabilityTheory.exists_nontrivial_l1RealDist_vc_covering_fin_two`,
  `ProbabilityTheory.exists_nontrivial_l1RealDist_vc_covering_rademacher`: algebraic rate helper
  and non-vacuity witnesses.
- `ProbabilityTheory.exists_l1RealDist_cover_closedBallFamily`,
  `ProbabilityTheory.exists_l1RealDist_cover_closedBallFamily_euclideanSpace`,
  `ProbabilityTheory.exists_l1RealDist_cover_closedBallFamily_euclideanSpace_two_mul_rpow`,
  `ProbabilityTheory.exists_l1RealDist_cover_closedBallFamily_euclideanSpace_two_mul`,
  `ProbabilityTheory.exists_l1RealDist_cover_closedBallFamily_euclideanSpace_zero`,
  `ProbabilityTheory.exists_l1RealDist_empiricalMeasure_cover_closedBallFamily_euclideanSpace`:
  empirical and population $L^1$ covering bounds for positive-radius closed balls.

## References

* Petr Zamolodtchikov, *A Minimax Theory of Nonparametric Regression Under Covariate Shift*,
  arXiv:2603.05897 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Sample-Trace VC-Dimension Bridge -/

section TraceVCDimBridge

/-- If `tupleTrace 𝒞 x` shatters an index subset `I : Finset κ`, then `x` is injective on `I` and
`𝒞` shatters the image `x '' (I : Set κ)`. -/
theorem shattersSet_image_of_shatters_tupleTrace {α κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝒞 : Set (Set α)} {x : κ → α} {I : Finset κ} (hshat : (tupleTrace 𝒞 x).Shatters I) :
    Set.InjOn x (I : Set κ) ∧ ShattersSet 𝒞 (x '' (I : Set κ)) := by
  classical
  have hinj : Set.InjOn x (I : Set κ) := fun i hi j hj hxeq ↦ by
    by_contra hij
    obtain ⟨A, hA, hIA⟩ := hshat (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    obtain ⟨C, _, hC⟩ := mem_tupleTrace_iff.mp hA
    have hiA : i ∈ A := (Finset.mem_inter.mp (hIA.symm ▸ Finset.mem_singleton_self i)).2
    have hjI : j ∈ I ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_coe.mp hj, (hC j).mpr (hxeq ▸ (hC i).mp hiA)⟩
    rw [hIA, Finset.mem_singleton] at hjI
    exact hij hjI.symm
  refine ⟨hinj, fun T hT ↦ ?_⟩
  let J : Finset κ := I.filter fun k ↦ x k ∈ T
  obtain ⟨A, hA, hIA⟩ := hshat (Finset.filter_subset (fun k ↦ x k ∈ T) I : J ⊆ I)
  obtain ⟨C, hC, hCiff⟩ := mem_tupleTrace_iff.mp hA
  refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨⟨k, hkI, rfl⟩, hyC⟩
    have hkIA : k ∈ I ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hkI, (hCiff k).mpr hyC⟩
    rw [hIA] at hkIA
    exact (Finset.mem_filter.mp hkIA).2
  · intro y hyT
    obtain ⟨k, hkI, rfl⟩ := hT hyT
    have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hkI, hyT⟩
    dsimp only [J] at hkJ
    rw [← hIA] at hkJ
    exact ⟨hT hyT, (hCiff k).mp (Finset.mem_inter.mp hkJ).2⟩

/-- Bridging `HasVCDimLe 𝒞 v` to `Finset.vcDim` of sample traces: for every finite index type
`κ` and sample tuple `x : κ → α`, `(tupleTrace 𝒞 x).vcDim ≤ v`. -/
theorem HasVCDimLe.vcDim_tupleTrace_le {α κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝒞 : Set (Set α)} {v : ℕ} (hvc : HasVCDimLe 𝒞 v) (x : κ → α) :
    (tupleTrace 𝒞 x).vcDim ≤ v := by
  classical
  rw [Finset.vcDim]
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra! hgt
  obtain ⟨hinj, hshat⟩ := shattersSet_image_of_shatters_tupleTrace (Finset.mem_shatterer.mp hI)
  have hcard : (I.image x).card = I.card := Finset.card_image_of_injOn hinj
  rw [← Finset.coe_image] at hshat
  exact hasVCDimLe_iff_forall_card_gt.mp hvc (I.image x) (hcard.symm ▸ hgt) hshat

/-- `Fin n` specialization of `HasVCDimLe.vcDim_tupleTrace_le`. -/
theorem HasVCDimLe.vcDim_tupleTrace_fin_le {α : Type*} {𝒞 : Set (Set α)} {v n : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (x : Fin n → α) :
    (tupleTrace 𝒞 x).vcDim ≤ v :=
  hvc.vcDim_tupleTrace_le x

end TraceVCDimBridge

/-! ### 2. $L^1(Q)$ Symmetric-Difference Distance and Empirical Specializations -/

section L1RealDist

variable {α : Type*} [MeasurableSpace α]

/-- Real-valued $L^1(Q)$ distance `Q.real (symmDiff A B)` between subsets `A, B : Set α`. -/
def l1RealDist (Q : Measure α) (A B : Set α) : ℝ :=
  Q.real (symmDiff A B)

/-- Definitional expansion of `l1RealDist`. -/
lemma l1RealDist_def (Q : Measure α) (A B : Set α) :
    l1RealDist Q A B = Q.real (symmDiff A B) :=
  rfl

/-- Every set has zero `l1RealDist` from itself. -/
@[simp, grind =]
theorem l1RealDist_self (Q : Measure α) (A : Set α) : l1RealDist Q A A = 0 := by
  simp [l1RealDist_def]

/-- Symmetry of `l1RealDist`. -/
theorem l1RealDist_comm (Q : Measure α) (A B : Set α) :
    l1RealDist Q A B = l1RealDist Q B A := by
  rw [l1RealDist_def, l1RealDist_def, symmDiff_comm]

/-- Nonnegativity of `l1RealDist`. -/
theorem l1RealDist_nonneg (Q : Measure α) (A B : Set α) : 0 ≤ l1RealDist Q A B :=
  measureReal_nonneg

/-- Under any probability measure `Q`, `l1RealDist Q A B ≤ 1`. -/
theorem l1RealDist_le_one (Q : Measure α) [IsProbabilityMeasure Q] (A B : Set α) :
    l1RealDist Q A B ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Triangle inequality for `l1RealDist` under any finite measure `Q`. -/
theorem l1RealDist_triangle (Q : Measure α) [IsFiniteMeasure Q] (A B C : Set α) :
    l1RealDist Q A C ≤ l1RealDist Q A B + l1RealDist Q B C := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := fun x hx ↦ by
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    by_cases hxB : x ∈ B <;> tauto
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Integral representation of `l1RealDist` for a measurable symmetric difference. -/
theorem l1RealDist_eq_integral_indicator (Q : Measure α) {A B : Set α}
    (hAB : MeasurableSet (symmDiff A B)) :
    l1RealDist Q A B = ∫ a, (symmDiff A B).indicator (1 : α → ℝ) a ∂Q := by
  rw [l1RealDist_def, integral_indicator_one hAB]

/-- Empirical finite measure evaluation of `l1RealDist` as normalized Hamming count. -/
theorem l1RealDist_empiricalFiniteMeasure {κ : Type*} [Fintype κ] (x : κ → α) {A B : Set α}
    (hAB : MeasurableSet (symmDiff A B))
    [DecidablePred fun i : κ ↦ x i ∈ symmDiff A B] :
    l1RealDist (TauCeti.Probability.empiricalFiniteMeasure x : Measure α) A B =
      (Fintype.card κ : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : κ ↦ x i ∈ symmDiff A B).card : ℝ) := by
  rw [l1RealDist_def, Measure.real,
    TauCeti.Probability.empiricalFiniteMeasure_apply hAB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by
      by_cases hx : x i ∈ symmDiff A B <;> simp [hx])]
  congr 1
  have hsum : (∑ i : κ, ((symmDiff A B).indicator (1 : α → ℝ≥0∞) (x i)).toReal) =
      ∑ i : κ, if x i ∈ symmDiff A B then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ symmDiff A B <;> simp [hx]
  rw [hsum, Finset.sum_boole]

/-- Empirical probability measure evaluation of `l1RealDist` as normalized Hamming count. -/
theorem l1RealDist_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → α)
    {A B : Set α} (hAB : MeasurableSet (symmDiff A B))
    [DecidablePred fun i : κ ↦ x i ∈ symmDiff A B] :
    l1RealDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) A B =
      (Fintype.card κ : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : κ ↦ x i ∈ symmDiff A B).card : ℝ) := by
  rw [l1RealDist_def, Measure.real,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hAB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by
      by_cases hx : x i ∈ symmDiff A B <;> simp [hx])]
  congr 1
  have hsum : (∑ i : κ, ((symmDiff A B).indicator (1 : α → ℝ≥0∞) (x i)).toReal) =
      ∑ i : κ, if x i ∈ symmDiff A B then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ symmDiff A B <;> simp [hx]
  rw [hsum, Finset.sum_boole]

/-- `Fin n` (`NeZero n`) empirical probability measure evaluation of `l1RealDist`. -/
theorem l1RealDist_empiricalMeasureOfFintype_fin {n : ℕ} [NeZero n] (x : Fin n → α)
    {A B : Set α} (hAB : MeasurableSet (symmDiff A B))
    [DecidablePred fun i : Fin n ↦ x i ∈ symmDiff A B] :
    l1RealDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) A B =
      ((Finset.univ.filter fun i : Fin n ↦ x i ∈ symmDiff A B).card : ℝ) / n := by
  rw [l1RealDist_empiricalMeasureOfFintype x hAB, Fintype.card_fin, div_eq_inv_mul]

end L1RealDist

/-! ### 3. Empirical $L^1(\hat{P}_x)$ Haussler Covering Theorem -/

section EmpiricalCovering

/-- **Empirical $L^1(\hat{P}_x)$ Haussler covering theorem**: if `HasVCDimLe 𝒞 v`, `1 ≤ n`,
`x : Fin n → α`, `0 < ε`, and `ε ≤ 2 * Real.exp 1`, then there exists a finite internal
$\varepsilon$-cover `𝒩 : Finset (Set α)` with `(𝒩 : Set (Set α)) ⊆ 𝒞`,
`(𝒩.card : ℝ) ≤ Real.exp 1 * (v + 1) * (4 * Real.exp 1 / ε) ^ v`, and every `C ∈ 𝒞` within
empirical Hamming distance at most `ε` of some `B ∈ 𝒩`. -/
theorem exists_empirical_l1_cover_of_hasVCDimLe {α : Type*} {𝒞 : Set (Set α)} {v n : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (hn : 1 ≤ n) (x : Fin n → α) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 2 * Real.exp 1) :
    ∃ 𝒩 : Finset (Set α), (𝒩 : Set (Set α)) ⊆ 𝒞 ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * (v + 1) * (4 * Real.exp 1 / ε) ^ v ∧
      ∀ C ∈ 𝒞, ∃ B ∈ 𝒩,
        let _ := Classical.propDecidable
        ((Finset.univ.filter fun i : Fin n ↦ x i ∈ symmDiff C B).card : ℝ) / n ≤ ε := by
  classical
  let 𝒯 : Finset (Finset (Fin n)) := tupleTrace 𝒞 x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let s : ℝ := (n : ℝ) * ε
  have hs0 : 0 < s := mul_pos hn_pos hε0
  have hsX : s ≤ 2 * Real.exp 1 * ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hε1 hn_pos.le
    linarith
  obtain ⟨ℳ, hℳ𝒯, hℳsep, hℳcov⟩ :=
    Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒯 hs0
  have hℳsub : ℳ ⊆ (Finset.univ : Finset (Fin n)).powerset := fun M _ ↦
    Finset.mem_powerset.mpr (Finset.subset_univ M)
  have hℳvc : ℳ.vcDim ≤ v := (Finset.vcDim_mono hℳ𝒯).trans (hvc.vcDim_tupleTrace_fin_le x)
  have hℳcard : (ℳ.card : ℝ) ≤ Real.exp 1 * (v + 1) * (4 * Real.exp 1 / ε) ^ v := by
    have hhauss := hℳsep.card_le_haussler hℳsub hℳvc hs0 hsX
    have hbase : 2 * Real.exp 1 * ((Finset.univ : Finset (Fin n)).card : ℝ) / s =
        2 * Real.exp 1 / ε := by
      rw [Finset.card_univ, Fintype.card_fin]
      dsimp only [s]
      field_simp [hn_pos.ne', hε0.ne']
    rw [hbase] at hhauss
    refine hhauss.trans ?_
    have h2le4 : 2 * Real.exp 1 / ε ≤ 4 * Real.exp 1 / ε := by
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      gcongr
      norm_num
    gcongr
  have hM_rep : ∀ M : ℳ, ∃ B ∈ 𝒞, ∀ i : Fin n, i ∈ (M : Finset (Fin n)) ↔ x i ∈ B :=
    fun M ↦ mem_tupleTrace_iff.mp (hℳ𝒯 M.property)
  let rep : ℳ → Set α := fun M ↦ Classical.choose (hM_rep M)
  have hrep_mem : ∀ M : ℳ, rep M ∈ 𝒞 := fun M ↦ (Classical.choose_spec (hM_rep M)).1
  have hrep_iff : ∀ (M : ℳ) (i : Fin n), i ∈ (M : Finset (Fin n)) ↔ x i ∈ rep M :=
    fun M ↦ (Classical.choose_spec (hM_rep M)).2
  let 𝒩 : Finset (Set α) := ℳ.attach.image rep
  refine ⟨𝒩, ?_, ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨M, _, rfl⟩ := hB
    exact hrep_mem M
  · have h𝒩le : (𝒩.card : ℝ) ≤ (ℳ.card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_attach (s := ℳ))
    exact h𝒩le.trans hℳcard
  · intro C hC
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ∈ C
    have hA𝒯 : A ∈ 𝒯 := filter_mem_tupleTrace hC x
    obtain ⟨M, hMℳ, hAM⟩ := hℳcov A hA𝒯
    let B : Set α := rep ⟨M, hMℳ⟩
    have hB𝒩 : B ∈ 𝒩 := Finset.mem_image.mpr ⟨⟨M, hMℳ⟩, Finset.mem_attach ℳ ⟨M, hMℳ⟩, rfl⟩
    refine ⟨B, hB𝒩, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ∈ symmDiff C B) = symmDiff A M := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_symmDiff,
        Finset.mem_symmDiff, A]
      rw [hrep_iff ⟨M, hMℳ⟩ i]
    change ((Finset.univ.filter fun i : Fin n ↦ x i ∈ symmDiff C B).card : ℝ) / n ≤ ε
    rw [hfilt]
    exact (div_le_iff₀ hn_pos).mpr (by simpa [s, mul_comm] using hAM)

/-- Empirical probability measure specialization of `exists_empirical_l1_cover_of_hasVCDimLe`:
for measurable VC classes, the covering distance is `l1RealDist` with respect to
`TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem exists_l1RealDist_empiricalMeasure_cover_of_hasVCDimLe {α : Type*} [MeasurableSpace α]
    {𝒞 : Set (Set α)} {v n : ℕ} (hvc : HasVCDimLe 𝒞 v) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    [NeZero n] (x : Fin n → α) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 2 * Real.exp 1) :
    ∃ 𝒩 : Finset (Set α), (𝒩 : Set (Set α)) ⊆ 𝒞 ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * (v + 1) * (4 * Real.exp 1 / ε) ^ v ∧
      ∀ C ∈ 𝒞, ∃ B ∈ 𝒩,
        l1RealDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) C B ≤ ε := by
  classical
  obtain ⟨𝒩, h𝒩𝒞, h𝒩card, h𝒩cov⟩ :=
    exists_empirical_l1_cover_of_hasVCDimLe hvc (Nat.succ_le_of_lt (NeZero.pos n)) x hε0 hε1
  refine ⟨𝒩, h𝒩𝒞, h𝒩card, fun C hC ↦ ?_⟩
  obtain ⟨B, hB𝒩, hCB⟩ := h𝒩cov C hC
  have hmeasCB : MeasurableSet (symmDiff C B) :=
    ((hmeas C hC).diff (hmeas B (h𝒩𝒞 hB𝒩))).union ((hmeas B (h𝒩𝒞 hB𝒩)).diff (hmeas C hC))
  refine ⟨B, hB𝒩, ?_⟩
  rw [l1RealDist_empiricalMeasureOfFintype_fin x hmeasCB]
  exact hCB

end EmpiricalCovering

/-! ### 4. General $L^1(Q)$ Haussler Packing and Covering Theorems -/

section PopulationPackingAndCovering

private lemma card_tupleTrace_symmDiff_le {α κ : Type*} [Fintype κ] {𝒞 : Set (Set α)} {v : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (𝒜 : Finset (Set α)) (h𝒜𝒞 : (𝒜 : Set (Set α)) ⊆ 𝒞)
    (x : κ → α) :
    let _ := Classical.decEq (Set α)
    (tupleTrace (((𝒜 ×ˢ 𝒜).image fun p ↦ symmDiff p.1 p.2) : Set (Set α)) x).card ≤
      (Fintype.card κ + 1) ^ (2 * v) := by
  classical
  let 𝒟 : Finset (Set α) := (𝒜 ×ˢ 𝒜).image fun p ↦ symmDiff p.1 p.2
  let f : Finset κ × Finset κ → Finset κ := fun p ↦ symmDiff p.1 p.2
  have hsub : tupleTrace (𝒟 : Set (Set α)) x ⊆
      (tupleTrace 𝒞 x ×ˢ tupleTrace 𝒞 x).image f := by
    intro s hs
    obtain ⟨D, hD, hDs⟩ := mem_tupleTrace_iff.mp hs
    rw [Finset.mem_coe, Finset.mem_image] at hD
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := hD
    rw [Finset.mem_product] at hAB
    let sA : Finset κ := Finset.univ.filter fun i : κ ↦ x i ∈ A
    let sB : Finset κ := Finset.univ.filter fun i : κ ↦ x i ∈ B
    have hsA : sA ∈ tupleTrace 𝒞 x := filter_mem_tupleTrace (h𝒜𝒞 hAB.1) x
    have hsB : sB ∈ tupleTrace 𝒞 x := filter_mem_tupleTrace (h𝒜𝒞 hAB.2) x
    refine Finset.mem_image.mpr ⟨(sA, sB), Finset.mem_product.mpr ⟨hsA, hsB⟩, ?_⟩
    ext i
    simp only [f, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, sA, sB]
    rw [hDs i, Set.mem_symmDiff]
  calc
    (tupleTrace (𝒟 : Set (Set α)) x).card
        ≤ ((tupleTrace 𝒞 x ×ˢ tupleTrace 𝒞 x).image f).card := Finset.card_le_card hsub
    _ ≤ (tupleTrace 𝒞 x ×ˢ tupleTrace 𝒞 x).card := Finset.card_image_le
    _ = (tupleTrace 𝒞 x).card * (tupleTrace 𝒞 x).card := Finset.card_product _ _
    _ ≤ (Fintype.card κ + 1) ^ v * (Fintype.card κ + 1) ^ v :=
        Nat.mul_le_mul (hvc.card_tupleTrace_le_add_one_pow x) (hvc.card_tupleTrace_le_add_one_pow x)
    _ = (Fintype.card κ + 1) ^ (2 * v) := by rw [← pow_add, two_mul]

private lemma tendsto_two_mul_sqrt_vc_bound (d : ℕ) :
    Tendsto (fun n : ℕ ↦ 2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 2) + Real.log 2) /
      ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (((n : ℝ) + 2) - 1)) atTop (𝓝 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    simp only [pow_one, one_mul] at hlog
    exact hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h1.congr fun n ↦ by ring_nf
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hinside : Tendsto (fun n : ℕ ↦ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 2) + Real.log 2) /
      ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hcomb := (h2.const_mul (2 * (d : ℝ))).add (h3.const_mul (2 * Real.log 2))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    exact hcomb.congr fun n ↦ by ring
  simpa using (continuous_sqrt.continuousAt.tendsto.comp hinside).const_mul 2

private lemma sqrt_log_two_mul_card_le_two_vc {n d m : ℕ} (hm_pos : 0 < m)
    (hm_le : m ≤ (n + 1) ^ d) :
    √(2 * Real.log (2 * (m : ℝ)) / (n : ℝ)) ≤
      √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) := by
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Nat.cast_nonneg n))
  have hm_cast : (m : ℝ) ≤ ((n : ℝ) + 1) ^ d := by exact_mod_cast hm_le
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 * m)
    (mul_le_mul_of_nonneg_left hm_cast zero_le_two)
  refine hlog.trans_eq ?_
  rw [Real.log_mul two_ne_zero (pow_ne_zero d (by positivity)), Real.log_pow, add_comm]

/-- **General $L^1(Q)$ Haussler Packing Lemma**: for any measurable space `α`, probability
measure `Q`, measurable VC class `𝒞` with `HasVCDimLe 𝒞 v`, and `ε ∈ (0, 4e]`, any finite
strictly `ε`-separated subfamily `𝒜 ⊆ 𝒞` in `l1RealDist Q` satisfies
`(𝒜.card : ℝ) ≤ Real.exp 1 * (v + 1) * (8 * Real.exp 1 / ε) ^ v`. -/
theorem card_le_haussler_of_l1RealDist_separated {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {𝒞 : Set (Set α)} {v : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 4 * Real.exp 1)
    {𝒜 : Finset (Set α)} (h𝒜𝒞 : (𝒜 : Set (Set α)) ⊆ 𝒞)
    (hsep : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ε < l1RealDist Q A B) :
    (𝒜.card : ℝ) ≤ Real.exp 1 * (v + 1) * (8 * Real.exp 1 / ε) ^ v := by
  classical
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hv1_ge : (1 : ℝ) ≤ (v : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hbase_ge : (1 : ℝ) ≤ 4 * Real.exp 1 / ε := (one_le_div hε0).mpr hε1
  have h4le8 : (4 * Real.exp 1 / ε) ^ v ≤ (8 * Real.exp 1 / ε) ^ v := by
    gcongr
    norm_num
  by_cases hcard1 : 𝒜.card ≤ 1
  · have hA1 : (𝒜.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have h1_le : (1 : ℝ) ≤ Real.exp 1 * ((v : ℝ) + 1) * (4 * Real.exp 1 / ε) ^ v := by
      calc
        (1 : ℝ) = 1 * 1 * 1 ^ v := by ring
        _ ≤ Real.exp 1 * ((v : ℝ) + 1) * (4 * Real.exp 1 / ε) ^ v := by gcongr
    exact hA1.trans (h1_le.trans (by gcongr))
  · have h𝒜ne : 𝒜.Nonempty := Finset.card_pos.mp (by omega)
    let 𝒟 : Finset (Set α) := (𝒜 ×ˢ 𝒜).image fun p ↦ symmDiff p.1 p.2
    have h𝒟ne : (𝒟 : Set (Set α)).Nonempty := by
      obtain ⟨A, hA⟩ := h𝒜ne
      exact ⟨symmDiff A A, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(A, A), Finset.mem_product.mpr ⟨hA, hA⟩, rfl⟩)⟩
    have h𝒟meas : ∀ D ∈ (𝒟 : Set (Set α)), MeasurableSet D := by
      intro D hD
      rw [Finset.mem_coe, Finset.mem_image] at hD
      obtain ⟨⟨A, B⟩, hAB, rfl⟩ := hD
      rw [Finset.mem_product] at hAB
      exact ((hmeas A (h𝒜𝒞 hAB.1)).diff (hmeas B (h𝒜𝒞 hAB.2))).union
        ((hmeas B (h𝒜𝒞 hAB.2)).diff (hmeas A (h𝒜𝒞 hAB.1)))
    let ℱ : Set (α → ℝ) := indicatorClass (𝒟 : Set (Set α))
    have hℱcount : ℱ.Countable := 𝒟.finite_toSet.countable.indicatorClass
    have hℱmeas : ∀ f ∈ ℱ, Measurable f :=
      fun _ hf ↦ measurable_of_mem_indicatorClass h𝒟meas hf
    have hℱbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ 1 :=
      fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a
    obtain ⟨n₀, hn₀⟩ :=
      Metric.tendsto_atTop.mp (tendsto_two_mul_sqrt_vc_bound (2 * v)) (ε / 2) (half_pos hε0)
    let N : ℕ := n₀ + 1
    have hN1 : 1 ≤ N := Nat.le_add_left 1 n₀
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
    have hU_lt :
        2 * √(2 * (((2 * v : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) < ε / 2 := by
      have hd := hn₀ n₀ le_rfl
      have hnn : 0 ≤ 2 * √(2 * (((2 * v : ℕ) : ℝ) * Real.log ((n₀ : ℝ) + 2) + Real.log 2) /
          ((n₀ : ℝ) + 1)) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
      simpa [N, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hd
    let μ : Measure (Fin N → α) := Measure.pi fun _ ↦ Q
    have hint_disc : Integrable (empiricalSupDiscrepancy Q ℱ) μ :=
      integrable_empiricalSupDiscrepancy_of_bdd Q hℱcount hℱmeas zero_le_one hℱbdd
    have hint_rad : Integrable (absEmpiricalRademacherComplexity ℱ) μ :=
      integrable_absEmpiricalRademacherComplexity_of_bdd Q hℱcount hℱmeas zero_le_one hℱbdd
    have hrad_le :
        absPopulationRademacherComplexity (Fin N) Q ℱ ≤
          √(2 * (((2 * v : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) := by
      rw [absPopulationRademacherComplexity_def]
      refine (integral_mono hint_rad (integrable_const _) fun x ↦ ?_).trans_eq (by
        rw [integral_const, probReal_univ, one_smul])
      have htrace_rad := absEmpiricalRademacherComplexity_indicatorClass_le_of_trace h𝒟ne x
      have htrace_le := card_tupleTrace_symmDiff_le hvc 𝒜 h𝒜𝒞 x
      rw [Fintype.card_fin] at htrace_rad htrace_le
      exact htrace_rad.trans
        (sqrt_log_two_mul_card_le_two_vc (card_tupleTrace_pos h𝒟ne x) htrace_le)
    have hmean_lt : ∫ x : Fin N → α, empiricalSupDiscrepancy Q ℱ x ∂μ < ε / 2 := by
      have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin N) Q hℱcount
        hℱmeas zero_le_one hℱbdd
      exact (hsym.trans (mul_le_mul_of_nonneg_left hrad_le zero_le_two)).trans_lt hU_lt
    have hx_ex : ∃ x : Fin N → α, empiricalSupDiscrepancy Q ℱ x < ε / 2 := by
      by_contra! hge
      have hle : ε / 2 ≤ ∫ x : Fin N → α, empiricalSupDiscrepancy Q ℱ x ∂μ := by
        calc
          ε / 2 = ∫ _ : Fin N → α, ε / 2 ∂μ := by
            rw [integral_const, probReal_univ, one_smul]
          _ ≤ ∫ x : Fin N → α, empiricalSupDiscrepancy Q ℱ x ∂μ :=
            integral_mono (integrable_const _) hint_disc hge
      linarith
    obtain ⟨x, hx⟩ := hx_ex
    have hdisc_pair : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B →
        (N : ℝ) * (ε / 2) <
          ((Finset.univ.filter fun i : Fin N ↦ x i ∈ symmDiff A B).card : ℝ) := by
      intro A hA B hB hAB
      let D : Set α := symmDiff A B
      have hD𝒟 : D ∈ 𝒟 := Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩
      have hDmeas : MeasurableSet D := h𝒟meas D (Finset.mem_coe.mpr hD𝒟)
      have hfℱ : D.indicator (1 : α → ℝ) ∈ ℱ :=
        indicator_mem_indicatorClass (Finset.mem_coe.mpr hD𝒟)
      have hℱint : ∀ f ∈ ℱ, Integrable f Q := fun f hf ↦
        (integrable_const (1 : ℝ)).mono' (hℱmeas f hf).aestronglyMeasurable
          (ae_of_all Q fun a ↦ (Real.norm_eq_abs _).trans_le (hℱbdd f hf a))
      have hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ 1 :=
        fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b
      have hbdd_sup := bddAbove_empiricalSupDiscrepancy_of_osc Q hℱint hosc x
      have hdev : |empiricalExpectation x (D.indicator (1 : α → ℝ)) -
          ∫ a, D.indicator (1 : α → ℝ) a ∂Q| < ε / 2 :=
        (abs_sub_le_empiricalSupDiscrepancy hbdd_sup hfℱ).trans_lt hx
      have hint_eq : ∫ a, D.indicator (1 : α → ℝ) a ∂Q = l1RealDist Q A B :=
        (l1RealDist_eq_integral_indicator Q hDmeas).symm
      have hemp_eq : empiricalExpectation x (D.indicator (1 : α → ℝ)) =
          ((Finset.univ.filter fun i : Fin N ↦ x i ∈ D).card : ℝ) / N := by
        rw [empiricalExpectation_def, Fintype.card_fin, div_eq_inv_mul]
        congr 1
        have hsum : (∑ i : Fin N, D.indicator (1 : α → ℝ) (x i)) =
            ∑ i : Fin N, if x i ∈ D then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i ∈ D <;> simp [hi]
        rw [hsum, Finset.sum_boole]
      rw [hint_eq, hemp_eq] at hdev
      have hsepAB := hsep A hA B hB hAB
      have hhalf_lt : ε / 2 < ((Finset.univ.filter fun i : Fin N ↦ x i ∈ D).card : ℝ) / N := by
        linarith [(abs_lt.mp hdev).1]
      rw [mul_comm]
      exact (lt_div_iff₀ hN_pos).mp hhalf_lt
    let φ : Set α → Finset (Fin N) := fun A ↦ Finset.univ.filter fun i : Fin N ↦ x i ∈ A
    have hφ_symm : ∀ A B : Set α,
        symmDiff (φ A) (φ B) = Finset.univ.filter fun i : Fin N ↦ x i ∈ symmDiff A B := by
      intro A B
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_symmDiff, φ]
    have hφ_inj : Set.InjOn φ (𝒜 : Set (Set α)) := by
      intro A hA B hB heq
      by_contra hAB
      have hpos := hdisc_pair A hA B hB hAB
      rw [← hφ_symm A B, heq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty,
        Nat.cast_zero] at hpos
      have hnn : 0 < (N : ℝ) * (ε / 2) := mul_pos hN_pos (half_pos hε0)
      linarith
    let 𝒯 : Finset (Finset (Fin N)) := 𝒜.image φ
    have h𝒯eq : 𝒯 = tupleTrace (𝒜 : Set (Set α)) x := by
      ext s
      simp only [𝒯, Finset.mem_image, Finset.mem_coe, mem_tupleTrace_iff]
      constructor
      · rintro ⟨A, hA, rfl⟩
        exact ⟨A, hA, fun i ↦ by simp [φ]⟩
      · rintro ⟨A, hA, hAs⟩
        refine ⟨A, hA, ?_⟩
        ext i
        simp [φ, hAs i]
    have h𝒯sep : Finset.IsHammingSeparated ((N : ℝ) * (ε / 2)) 𝒯 := by
      rw [Finset.isHammingSeparated_iff]
      rintro s₁ hs₁ s₂ hs₂ hsne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hs₂
      have hAB : A ≠ B := fun h ↦ hsne (congrArg φ h)
      rw [hφ_symm A B]
      exact hdisc_pair A hA B hB hAB
    have h𝒯sub : 𝒯 ⊆ (Finset.univ : Finset (Fin N)).powerset := fun s _ ↦
      Finset.mem_powerset.mpr (Finset.subset_univ s)
    have h𝒯vc : 𝒯.vcDim ≤ v := h𝒯eq ▸ (hvc.mono_left h𝒜𝒞).vcDim_tupleTrace_fin_le x
    have hs0 : 0 < (N : ℝ) * (ε / 2) := mul_pos hN_pos (half_pos hε0)
    have hsX : (N : ℝ) * (ε / 2) ≤
        2 * Real.exp 1 * ((Finset.univ : Finset (Fin N)).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      linarith [mul_le_mul_of_nonneg_left hε1 hN_pos.le]
    have hhauss := h𝒯sep.card_le_haussler h𝒯sub h𝒯vc hs0 hsX
    have hcard_eq : 𝒜.card = 𝒯.card := (Finset.card_image_of_injOn hφ_inj).symm
    have hbase : 2 * Real.exp 1 * ((Finset.univ : Finset (Fin N)).card : ℝ) /
        ((N : ℝ) * (ε / 2)) = 4 * Real.exp 1 / ε := by
      rw [Finset.card_univ, Fintype.card_fin]
      field_simp [hN_pos.ne', hε0.ne']
      ring
    rw [hcard_eq]
    rw [hbase] at hhauss
    exact hhauss.trans (by gcongr)

/-- **General $L^1(Q)$ Haussler Covering Theorem**: for any measurable space `α`, probability
measure `Q`, measurable VC class `𝒞` with `HasVCDimLe 𝒞 v`, and `ε ∈ (0, 4e]`, there exists a
finite internal $\varepsilon$-net `𝒩 : Finset (Set α)` with `(𝒩 : Set (Set α)) ⊆ 𝒞`,
`(𝒩.card : ℝ) ≤ Real.exp 1 * (v + 1) * (8 * Real.exp 1 / ε) ^ v`, and
`∀ C ∈ 𝒞, ∃ B ∈ 𝒩, l1RealDist Q C B ≤ ε`. -/
theorem exists_l1RealDist_cover_of_hasVCDimLe {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {𝒞 : Set (Set α)} {v : ℕ}
    (hvc : HasVCDimLe 𝒞 v) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 4 * Real.exp 1) :
    ∃ 𝒩 : Finset (Set α), (𝒩 : Set (Set α)) ⊆ 𝒞 ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * (v + 1) * (8 * Real.exp 1 / ε) ^ v ∧
      ∀ C ∈ 𝒞, ∃ B ∈ 𝒩, l1RealDist Q C B ≤ ε := by
  classical
  let M : ℝ := Real.exp 1 * (v + 1) * (8 * Real.exp 1 / ε) ^ v
  let K : ℕ := Nat.floor M
  let IsValid : ℕ → Prop := fun k ↦
    ∃ 𝒜 : Finset (Set α), (𝒜 : Set (Set α)) ⊆ 𝒞 ∧
      (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ε < l1RealDist Q A B) ∧ 𝒜.card = k
  let 𝒦 : Finset ℕ := (Finset.Iic K).filter IsValid
  have h0𝒦 : 0 ∈ 𝒦 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le K), ∅, by simp, ?_, rfl⟩
    intro A hA
    exact absurd hA (Finset.notMem_empty A)
  have h𝒦ne : 𝒦.Nonempty := ⟨0, h0𝒦⟩
  let k₀ : ℕ := 𝒦.max' h𝒦ne
  have hk₀_mem : k₀ ∈ 𝒦 := Finset.max'_mem 𝒦 h𝒦ne
  obtain ⟨𝒩, h𝒩𝒞, h𝒩sep, h𝒩card⟩ := (Finset.mem_filter.mp hk₀_mem).2
  have h𝒩bound : (𝒩.card : ℝ) ≤ M :=
    card_le_haussler_of_l1RealDist_separated Q hvc hmeas hε0 hε1 h𝒩𝒞 h𝒩sep
  refine ⟨𝒩, h𝒩𝒞, h𝒩bound, fun C hC ↦ ?_⟩
  by_cases hC𝒩 : C ∈ 𝒩
  · exact ⟨C, hC𝒩, by simp [hε0.le]⟩
  · by_contra! hno
    let 𝒩' : Finset (Set α) := insert C 𝒩
    have h𝒩'𝒞 : (𝒩' : Set (Set α)) ⊆ 𝒞 := by
      intro A hA
      rw [Finset.coe_insert, Set.mem_insert_iff] at hA
      exact hA.elim (fun h ↦ h ▸ hC) fun h ↦ h𝒩𝒞 h
    have h𝒩'sep : ∀ A ∈ 𝒩', ∀ B ∈ 𝒩', A ≠ B → ε < l1RealDist Q A B := by
      intro A hA B hB hAB
      rw [Finset.mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact absurd rfl hAB
      · exact hno B hB
      · rw [l1RealDist_comm]
        exact hno A hA
      · exact h𝒩sep A hA B hB hAB
    have h𝒩'card_le : (𝒩'.card : ℝ) ≤ M :=
      card_le_haussler_of_l1RealDist_separated Q hvc hmeas hε0 hε1 h𝒩'𝒞 h𝒩'sep
    have h𝒩'card_eq : 𝒩'.card = k₀ + 1 := by
      rw [Finset.card_insert_of_notMem hC𝒩, h𝒩card]
    have hk₁_le_K : k₀ + 1 ≤ K := Nat.le_floor (h𝒩'card_eq ▸ h𝒩'card_le)
    have hk₁_mem : k₀ + 1 ∈ 𝒦 :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hk₁_le_K, 𝒩', h𝒩'𝒞, h𝒩'sep, h𝒩'card_eq⟩
    have hcontra := Finset.le_max' 𝒦 (k₀ + 1) hk₁_mem
    omega

end PopulationPackingAndCovering

/-! ### 5. Algebraic Polynomial-Rate Helper and Non-Vacuity Witnesses -/

section RateHelperAndWitnesses

/-- Algebraic polynomial-rate helper comparing Haussler's covering bound at VC-dimension `d + 1`
(`1 ≤ d`, `0 < ε ≤ 1`) against `Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) *
ε ^ (-((2 * d : ℕ) : ℝ))`. -/
theorem haussler_vc_cover_le_two_mul_dim_bound {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp 1 * ((d + 1 : ℕ) + 1) * (8 * Real.exp 1 / ε) ^ (d + 1) ≤
      Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) *
        ε ^ (-((2 * d : ℕ) : ℝ)) := by
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlin : ((d + 1 : ℕ) : ℝ) + 1 ≤ 2 * (d : ℝ) + 1 := by push_cast; linarith
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hpow_inv : (ε⁻¹) ^ (d + 1) ≤ (ε⁻¹) ^ (2 * d) :=
    pow_le_pow_right₀ hinv_ge (by omega)
  have hpow_rpow : (ε⁻¹) ^ (2 * d) = ε ^ (-((2 * d : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hε0.le, Real.rpow_natCast, inv_pow]
  have h8le4 : (8 : ℝ) ^ (d + 1) ≤ (4 : ℝ) ^ (2 * d + 1) := by
    have h8 : (8 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (3 * (d + 1)) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    have h4 : (4 : ℝ) ^ (2 * d + 1) = (2 : ℝ) ^ (2 * (2 * d + 1)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h8, h4]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hexp_pow : (Real.exp 1) ^ (d + 1) ≤ (Real.exp 1) ^ (2 * d + 1) :=
    pow_le_pow_right₀ hexp_ge (by omega)
  have h8exp : (8 * Real.exp 1) ^ (d + 1) ≤ (4 * Real.exp 1) ^ (2 * d + 1) := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul h8le4 hexp_pow (by positivity) (by positivity)
  have hpow_split : (8 * Real.exp 1 / ε) ^ (d + 1) =
      (8 * Real.exp 1) ^ (d + 1) * (ε⁻¹) ^ (d + 1) := by
    rw [div_eq_mul_inv, mul_pow]
  rw [hpow_split, ← hpow_rpow]
  calc
    Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1) * ((8 * Real.exp 1) ^ (d + 1) * (ε⁻¹) ^ (d + 1))
        ≤ Real.exp 1 * (2 * (d : ℝ) + 1) * ((4 * Real.exp 1) ^ (2 * d + 1) * (ε⁻¹) ^ (2 * d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlin hexp_pos.le)
            (mul_le_mul h8exp hpow_inv (by positivity) (by positivity))
            (by positivity) (by positivity)
    _ = Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) * (ε⁻¹) ^ (2 * d) := by ring

/-- Inverse-power corollary of `haussler_vc_cover_le_two_mul_dim_bound`. -/
theorem haussler_vc_cover_le_two_mul_dim_bound_inv_pow {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp 1 * ((d + 1 : ℕ) + 1) * (8 * Real.exp 1 / ε) ^ (d + 1) ≤
      Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) * (ε⁻¹) ^ (2 * d) := by
  have h := haussler_vc_cover_le_two_mul_dim_bound hd hε0 hε1
  rwa [Real.rpow_neg hε0.le, Real.rpow_natCast, ← inv_pow] at h

/-- Concrete non-vacuity witness on `Fin 2` equipped with its canonical discrete σ-algebra and
uniform empirical probability measure: the 3-set family `{{0}, {1}, {0, 1}}` has VC-dimension at
most `1` (while failing `HasVCDimLe _ 0`) and is strictly `(1 / 3)`-separated in `l1RealDist Q`,
satisfying the Haussler packing bound. -/
theorem exists_nontrivial_l1RealDist_vc_covering_fin_two :
    ∃ (Q : Measure (Fin 2)) (𝒞 : Set (Set (Fin 2))),
      IsProbabilityMeasure Q ∧
      HasVCDimLe 𝒞 1 ∧ ¬ HasVCDimLe 𝒞 0 ∧
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∃ 𝒜 : Finset (Set (Fin 2)), (𝒜 : Set (Set (Fin 2))) ⊆ 𝒞 ∧ 𝒜.card = 3 ∧
        (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (1 / 3 : ℝ) < l1RealDist Q A B) ∧
        (𝒜.card : ℝ) ≤ Real.exp 1 * ((1 : ℕ) + 1) * (8 * Real.exp 1 / (1 / 3 : ℝ)) ^ 1) := by
  classical
  let Q : Measure (Fin 2) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin 2 ↦ i) : Measure (Fin 2))
  have hQ : IsProbabilityMeasure Q := inferInstance
  let S₀ : Set (Fin 2) := {(0 : Fin 2)}
  let S₁ : Set (Fin 2) := {(1 : Fin 2)}
  let S₀₁ : Set (Fin 2) := {(0 : Fin 2), (1 : Fin 2)}
  let 𝒞 : Set (Set (Fin 2)) := {S₀, S₁, S₀₁}
  have hvc1 : HasVCDimLe 𝒞 1 := by
    intro S hS hshat
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    subst hS_univ
    obtain ⟨C, hC, hCE⟩ := hshat (empty_subset _)
    rw [Finset.coe_univ, Set.univ_inter] at hCE
    rcases hC with rfl | rfl | rfl
    · have h0 : (0 : Fin 2) ∈ S₀ := rfl
      rw [hCE] at h0; exact h0
    · have h1 : (1 : Fin 2) ∈ S₁ := rfl
      rw [hCE] at h1; exact h1
    · have h0 : (0 : Fin 2) ∈ S₀₁ := Set.mem_insert (0 : Fin 2) {(1 : Fin 2)}
      rw [hCE] at h0; exact h0
  have hnot0 : ¬ HasVCDimLe 𝒞 0 := by
    intro h0
    refine h0 {(0 : Fin 2)} (Finset.card_singleton 0) fun T hT ↦ ?_
    rw [Finset.coe_singleton] at hT ⊢
    rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
    · refine ⟨S₁, Or.inr (Or.inl rfl), Set.eq_empty_iff_forall_notMem.mpr fun i ⟨hi0, hi1⟩ ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hi0 hi1
      exact absurd (hi0.symm.trans hi1) (by decide)
    · refine ⟨S₀, Or.inl rfl, Set.inter_eq_self_of_subset_left Subset.rfl⟩
  have hmeas : ∀ C ∈ 𝒞, MeasurableSet C := fun C _ ↦ (Set.toFinite C).measurableSet
  let 𝒜 : Finset (Set (Fin 2)) := {S₀, S₁, S₀₁}
  have h𝒜𝒞 : (𝒜 : Set (Set (Fin 2))) ⊆ 𝒞 := by simp [𝒜, 𝒞]
  have h𝒜card : 𝒜.card = 3 := by
    have h01 : S₀ ≠ S₁ := by
      intro h; have : (0 : Fin 2) ∈ S₁ := h ▸ rfl; simp [S₁] at this
    have h02 : S₀ ≠ S₀₁ := by
      intro h; have : (1 : Fin 2) ∈ S₀ := h ▸ by simp [S₀₁]
      simp [S₀] at this
    have h12 : S₁ ≠ S₀₁ := by
      intro h; have : (0 : Fin 2) ∈ S₁ := h ▸ by simp [S₀₁]
      simp [S₁] at this
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hdist : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (1 / 3 : ℝ) < l1RealDist Q A B := by
    have hd01 : l1RealDist Q S₀ S₁ = 1 := by
      have h := l1RealDist_empiricalMeasureOfFintype (fun i : Fin 2 ↦ i)
        (Set.toFinite (symmDiff S₀ S₁)).measurableSet
      simp only [Fintype.card_fin, Nat.cast_ofNat] at h
      have hcard2 :
          ((Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₀ S₁).card : ℝ) = 2 := by
        have hnat : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₀ S₁).card = 2 := by
          have heq : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₀ S₁) = Finset.univ := by
            ext i; fin_cases i <;> simp [S₀, S₁, Set.mem_symmDiff]
          rw [heq, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hnat
      rw [h, hcard2]; norm_num
    have hd02 : l1RealDist Q S₀ S₀₁ = 1 / 2 := by
      have h := l1RealDist_empiricalMeasureOfFintype (fun i : Fin 2 ↦ i)
        (Set.toFinite (symmDiff S₀ S₀₁)).measurableSet
      simp only [Fintype.card_fin, Nat.cast_ofNat] at h
      have hcard1 :
          ((Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₀ S₀₁).card : ℝ) = 1 := by
        have hnat : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₀ S₀₁).card = 1 := by
          have heq : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₀ S₀₁) = {1} := by
            ext i; fin_cases i <;> simp [S₀, S₀₁, Set.mem_symmDiff]
          rw [heq, Finset.card_singleton]
        exact_mod_cast hnat
      rw [h, hcard1]; norm_num
    have hd12 : l1RealDist Q S₁ S₀₁ = 1 / 2 := by
      have h := l1RealDist_empiricalMeasureOfFintype (fun i : Fin 2 ↦ i)
        (Set.toFinite (symmDiff S₁ S₀₁)).measurableSet
      simp only [Fintype.card_fin, Nat.cast_ofNat] at h
      have hcard1 :
          ((Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₁ S₀₁).card : ℝ) = 1 := by
        have hnat : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₁ S₀₁).card = 1 := by
          have heq : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ symmDiff S₁ S₀₁) = {0} := by
            ext i; fin_cases i <;> simp [S₁, S₀₁, Set.mem_symmDiff]
          rw [heq, Finset.card_singleton]
        exact_mod_cast hnat
      rw [h, hcard1]; norm_num
    intro A hA B hB hAB
    simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · linarith
    · linarith
    · rw [l1RealDist_comm]; linarith
    · exact absurd rfl hAB
    · linarith
    · rw [l1RealDist_comm]; linarith
    · rw [l1RealDist_comm]; linarith
    · exact absurd rfl hAB
  refine ⟨Q, 𝒞, hQ, hvc1, hnot0, hmeas, 𝒜, h𝒜𝒞, h𝒜card, hdist, ?_⟩
  exact card_le_haussler_of_l1RealDist_separated Q hvc1 hmeas (ε := 1 / 3)
    (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) h𝒜𝒞 hdist

/-- Concrete non-vacuity witness on `ℝ` with `TauCeti.Probability.rademacherMeasure` and
`closedLeftHalfRays`: `closedLeftHalfRays` is measurable with `HasVCDimLe _ 1` and admits a
finite internal `(1 / 3)`-cover via `exists_l1RealDist_cover_of_hasVCDimLe`. -/
theorem exists_nontrivial_l1RealDist_vc_covering_rademacher :
    let Q := TauCeti.Probability.rademacherMeasure
    HasVCDimLe closedLeftHalfRays 1 ∧
      (∀ C ∈ closedLeftHalfRays, MeasurableSet C) ∧
      (∃ 𝒩 : Finset (Set ℝ), (𝒩 : Set (Set ℝ)) ⊆ closedLeftHalfRays ∧
        (𝒩.card : ℝ) ≤ Real.exp 1 * ((1 : ℕ) + 1) * (8 * Real.exp 1 / (1 / 3 : ℝ)) ^ 1 ∧
        ∀ C ∈ closedLeftHalfRays, ∃ B ∈ 𝒩, l1RealDist Q C B ≤ 1 / 3) := by
  have hmeas : ∀ C ∈ closedLeftHalfRays, MeasurableSet C := by
    rintro C ⟨t, rfl⟩
    exact measurableSet_Iic
  refine ⟨hasVCDimLe_closedLeftHalfRays_one, hmeas,
    exists_l1RealDist_cover_of_hasVCDimLe TauCeti.Probability.rademacherMeasure
      hasVCDimLe_closedLeftHalfRays_one hmeas (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])⟩

end RateHelperAndWitnesses

/-! ### 6. Closed Euclidean Ball $L^1$ Covering Bounds -/

section ClosedBallCovering

/-- Population $L^1(Q)$ Haussler covering theorem for positive-radius closed balls in any
finite-dimensional real inner product space $E$: for every Borel probability measure $Q$ on $E$ and
every $\varepsilon \in (0, 4 e]$, there exists a finite internal $\varepsilon$-cover
$\mathcal{N} \subseteq \mathcal{B}(E)$ with
$|\mathcal{N}| \le e (\dim(E) + 2) (8 e / \varepsilon)^{\dim(E) + 1}$. -/
theorem exists_l1RealDist_cover_closedBallFamily (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (Q : Measure E) [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 4 * Real.exp 1) :
    ∃ 𝒩 : Finset (Set E), (𝒩 : Set (Set E)) ⊆ closedBallFamily E ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * ((Module.finrank ℝ E + 1 : ℕ) + 1) *
        (8 * Real.exp 1 / ε) ^ (Module.finrank ℝ E + 1) ∧
      ∀ B ∈ closedBallFamily E, ∃ B' ∈ 𝒩, l1RealDist Q B B' ≤ ε :=
  exists_l1RealDist_cover_of_hasVCDimLe Q (hasVCDimLe_closedBallFamily E)
    (fun _ hB ↦ measurableSet_of_mem_closedBallFamily hB) hε0 hε1

/-- Population $L^1(Q)$ Haussler covering theorem for closed Euclidean balls in $\mathbb{R}^d$
with VC exponent $d + 1$: for every Borel probability measure $Q$ on
`EuclideanSpace ℝ (Fin d)` and $\varepsilon \in (0, 4 e]$, there exists an internal
$\varepsilon$-cover $\mathcal{N} \subseteq \mathcal{B}_d$ of cardinality at most
$e (d + 2) (8 e / \varepsilon)^{d + 1}$. -/
theorem exists_l1RealDist_cover_closedBallFamily_euclideanSpace (d : ℕ)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 4 * Real.exp 1) :
    ∃ 𝒩 : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (𝒩 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ closedBallFamily (EuclideanSpace ℝ (Fin d)) ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * ((d + 1 : ℕ) + 1) * (8 * Real.exp 1 / ε) ^ (d + 1) ∧
      ∀ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), ∃ B' ∈ 𝒩, l1RealDist Q B B' ≤ ε :=
  exists_l1RealDist_cover_of_hasVCDimLe Q (hasVCDimLe_closedBallFamily_euclideanSpace d)
    (fun _ hB ↦ measurableSet_of_mem_closedBallFamily hB) hε0 hε1

/-- Polynomial $O(\varepsilon^{-2d})$ $L^1(Q)$ covering bound (`rpow` form) for positive-radius
closed Euclidean balls when $1 \le d$ and $\varepsilon \in (0, 1]$: there exists an internal
$\varepsilon$-cover $\mathcal{N} \subseteq \mathcal{B}_d$ of size at most
$e (2 d + 1) (4 e)^{2 d + 1} \varepsilon^{-2 d}$. -/
theorem exists_l1RealDist_cover_closedBallFamily_euclideanSpace_two_mul_rpow {d : ℕ} (hd : 1 ≤ d)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ 𝒩 : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (𝒩 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ closedBallFamily (EuclideanSpace ℝ (Fin d)) ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) *
        ε ^ (-((2 * d : ℕ) : ℝ)) ∧
      ∀ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), ∃ B' ∈ 𝒩, l1RealDist Q B B' ≤ ε := by
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  obtain ⟨𝒩, h𝒩sub, h𝒩card, h𝒩cov⟩ :=
    exists_l1RealDist_cover_closedBallFamily_euclideanSpace d Q hε0 (hε1.trans (by linarith))
  exact ⟨𝒩, h𝒩sub, h𝒩card.trans (haussler_vc_cover_le_two_mul_dim_bound hd hε0 hε1), h𝒩cov⟩

/-- Polynomial $O((\varepsilon^{-1})^{2d})$ $L^1(Q)$ covering bound (`Nat.pow` form) for
positive-radius closed Euclidean balls when $1 \le d$ and $\varepsilon \in (0, 1]$. -/
theorem exists_l1RealDist_cover_closedBallFamily_euclideanSpace_two_mul {d : ℕ} (hd : 1 ≤ d)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ 𝒩 : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (𝒩 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ closedBallFamily (EuclideanSpace ℝ (Fin d)) ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) *
        (ε⁻¹) ^ (2 * d) ∧
      ∀ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), ∃ B' ∈ 𝒩, l1RealDist Q B B' ≤ ε := by
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  obtain ⟨𝒩, h𝒩sub, h𝒩card, h𝒩cov⟩ :=
    exists_l1RealDist_cover_closedBallFamily_euclideanSpace d Q hε0 (hε1.trans (by linarith))
  exact ⟨𝒩, h𝒩sub, h𝒩card.trans (haussler_vc_cover_le_two_mul_dim_bound_inv_pow hd hε0 hε1), h𝒩cov⟩

/-- Zero-dimensional Euclidean covering degeneracy: on `EuclideanSpace ℝ (Fin 0)`, every
positive-radius closed ball equals `Set.univ`, so the singleton cover `{Metric.closedBall 0 1}`
has exact cardinality $1$ and $L^1(Q)$ error $0 \le \varepsilon$ for every $\varepsilon > 0$. -/
theorem exists_l1RealDist_cover_closedBallFamily_euclideanSpace_zero
    (Q : Measure (EuclideanSpace ℝ (Fin 0))) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ 𝒩 : Finset (Set (EuclideanSpace ℝ (Fin 0))),
      (𝒩 : Set (Set (EuclideanSpace ℝ (Fin 0)))) ⊆ closedBallFamily (EuclideanSpace ℝ (Fin 0)) ∧
      𝒩.card = 1 ∧
      ∀ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin 0)), ∃ B' ∈ 𝒩, l1RealDist Q B B' ≤ ε := by
  let B₀ : Set (EuclideanSpace ℝ (Fin 0)) := Metric.closedBall 0 1
  refine ⟨{B₀}, ?_, Finset.card_singleton B₀, fun B hB ↦ ⟨B₀, Finset.mem_singleton_self B₀, ?_⟩⟩
  · intro B hB
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hB
    subst hB
    exact closedBall_mem_closedBallFamily 0 zero_lt_one
  · obtain ⟨c, r, hr, rfl⟩ := mem_closedBallFamily_iff.mp hB
    have hsub : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y := fun x y ↦ by ext i; exact Fin.elim0 i
    have hBall_eq : Metric.closedBall c r = B₀ := by
      ext x
      have hx_c : dist x c = 0 := by rw [hsub x c, dist_self]
      have hx_0 : dist x 0 = 0 := by rw [hsub x 0, dist_self]
      simp [B₀, Metric.mem_closedBall, hx_c, hx_0, hr.le]
    rw [hBall_eq, l1RealDist_self]
    exact hε0.le

/-- Empirical $L^1(\hat{P}_x)$ Haussler covering theorem for closed Euclidean balls in
$\mathbb{R}^d$: for any $n$-sample `x : Fin n → EuclideanSpace ℝ (Fin d)` ($n \ne 0$) and
$\varepsilon \in (0, 2 e]$, there exists an internal $\varepsilon$-cover
$\mathcal{N} \subseteq \mathcal{B}_d$ of size at most
$e (d + 2) (4 e / \varepsilon)^{d + 1}$. -/
theorem exists_l1RealDist_empiricalMeasure_cover_closedBallFamily_euclideanSpace {d n : ℕ}
    [NeZero n] (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 2 * Real.exp 1) :
    ∃ 𝒩 : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (𝒩 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ closedBallFamily (EuclideanSpace ℝ (Fin d)) ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * ((d + 1 : ℕ) + 1) * (4 * Real.exp 1 / ε) ^ (d + 1) ∧
      ∀ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), ∃ B' ∈ 𝒩,
        l1RealDist (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin d))) B B' ≤ ε :=
  exists_l1RealDist_empiricalMeasure_cover_of_hasVCDimLe
    (hasVCDimLe_closedBallFamily_euclideanSpace d)
    (fun _ hB ↦ measurableSet_of_mem_closedBallFamily hB) x hε0 hε1

end ClosedBallCovering

end ProbabilityTheory
