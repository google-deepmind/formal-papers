module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import PaperLib.Analysis.Approximation.SparseRecovery.Basic

/-!
# Sparse Row Aggregation, Weighted $\ell_0$/$\ell_1$ Formulations, and LP Attainment

Foundational theory for linear constraint aggregation (surrogate row generation), weighted
$\ell_0$ cosparsity and $\ell_1$ lasso formulations for sparse row aggregation, unconditional LP
attainment via epigraph reduction, and equality-row splitting:

1. **Surrogate row aggregation and sparsity bounds**: `surrogateRow A lam = Aᵀ *ᵥ lam` and
   `surrogateRhs b lam = lam ⬝ᵥ b`, validity of nonnegative linear combinations of inequality rows
   (`surrogateRow_valid`), exact slack identity (`surrogate_slack_eq`), support containment
   inside the union of active row supports (`support_surrogateRow_subset`), and the
   row-nonzero cardinality bound (`card_support_surrogateRow_le_sum_rowNnz`).
2. **Weighted $\ell_0$ cosparsity and $\ell_1$ lasso formulations**: aggregation-factor
   normalization `IsAggrFactor i₀ lam` (`lam ≥ 0` and `1 ≤ lam i₀`), weighted $\ell_0$ and
   $\ell_1$ objectives (`weightedL0`, `weightedL1`), cosparsity and lasso aggregation objectives
   (`cosparsityObj`, `regCosparsityObj`, `lassoAggrObj`), lifted-variable equivalences with
   `μ = Aᵀ *ᵥ lam` (`regCosparsity_lifted_equiv`, `lassoAggr_lifted_equiv`), LP attainment of a
   global minimizer for `lassoAggrObj` and its unregularized reweighted special case whenever
   `w ≥ 0` and `w' ≥ 0` (`exists_isLeast_lassoAggrObj`, `exists_isLeast_reweightedAggrObj`), and
   the equality-row splitting cancellation lemma (`eqRow_split_sub_min`,
   `lassoAggrObj_eqRow_split_lt`).
3. **Nontrivial `Fin 3 × Fin 2` witnesses**: a dense rank-2 `3 × 2` system where
   `exists_isLeast_lassoAggrObj` attains a sparse zero-objective solution, together with a negative
   witness showing unboundedness below when `w` has a negative entry.

## Main declarations

- `LinearProgramming.surrogateRow`, `LinearProgramming.surrogateRhs`,
  `LinearProgramming.surrogateRow_dotProduct`, `LinearProgramming.surrogateRow_valid`,
  `LinearProgramming.surrogate_slack_eq`, `LinearProgramming.support_surrogateRow_subset`,
  `LinearProgramming.l0Encard_surrogateRow_le`,
  `LinearProgramming.card_support_surrogateRow_le_sum_rowNnz_of_subset`,
  `LinearProgramming.card_support_surrogateRow_le_sum_rowNnz`.
- `LinearProgramming.IsAggrFactor`, `LinearProgramming.weightedL0`,
  `LinearProgramming.weightedL1`, `LinearProgramming.cosparsityObj`,
  `LinearProgramming.regCosparsityObj`, `LinearProgramming.lassoAggrObj`,
  `LinearProgramming.weightedL1_eq_sum_of_nonneg`,
  `LinearProgramming.regCosparsity_lifted_equiv`, `LinearProgramming.lassoAggr_lifted_equiv`,
  `LinearProgramming.sInf_regCosparsity_eq_lifted`, `LinearProgramming.sInf_lassoAggr_eq_lifted`,
  `LinearProgramming.exists_isLeast_lassoAggrObj`,
  `LinearProgramming.exists_isLeast_reweightedAggrObj`,
  `LinearProgramming.eqRow_split_sub_min`, `LinearProgramming.lassoAggrObj_eqRow_split_le`,
  `LinearProgramming.lassoAggrObj_eqRow_split_lt`.
- `LinearProgramming.exists_isLeast_lassoAggrObj_zero_witness_fin32`,
  `LinearProgramming.exists_lassoAggrObj_unbounded_neg_weight_fin32`.

## References

* Liding Xu, Gioni Mexi, Ksenia Bestuzheva, *Sparsity-driven Aggregation of Mixed Integer
  Programs*, arXiv:2502.01192 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### 1. Surrogate row aggregation and sparsity bounds -/

section SurrogateDefs

variable {m n R : Type*} [Fintype m] [CommSemiring R]

/-- The surrogate row vector `Aᵀ *ᵥ lam` obtained by combining the rows of `A` with multipliers
`lam`. -/
def surrogateRow (A : Matrix m n R) (lam : m → R) : n → R :=
  Aᵀ *ᵥ lam

/-- Definitional equation for `LinearProgramming.surrogateRow`. -/
lemma surrogateRow_def (A : Matrix m n R) (lam : m → R) :
    surrogateRow A lam = Aᵀ *ᵥ lam := rfl

@[simp, grind =] lemma surrogateRow_apply (A : Matrix m n R) (lam : m → R) (j : n) :
    surrogateRow A lam j = ∑ i, A i j * lam i := rfl

@[simp, grind =] lemma surrogateRow_zero (A : Matrix m n R) :
    surrogateRow A 0 = 0 := by simp [surrogateRow_def]

@[simp, grind =] lemma surrogateRow_zero_left (lam : m → R) :
    surrogateRow (0 : Matrix m n R) lam = 0 := by simp [surrogateRow_def]

/-- Additivity of `surrogateRow` in the multiplier vector `lam`. -/
theorem surrogateRow_add (A : Matrix m n R) (lam₁ lam₂ : m → R) :
    surrogateRow A (lam₁ + lam₂) = surrogateRow A lam₁ + surrogateRow A lam₂ := by
  simp [surrogateRow_def, Matrix.mulVec_add]

/-- Homogeneity of `surrogateRow` in the multiplier vector `lam`. -/
theorem surrogateRow_smul (A : Matrix m n R) (r : R) (lam : m → R) :
    surrogateRow A (r • lam) = r • surrogateRow A lam := by
  simp [surrogateRow_def, Matrix.mulVec_smul]

/-- Surrogate row of a single-coordinate multiplier `Pi.single i r`. -/
@[grind =] theorem surrogateRow_single [DecidableEq m] (A : Matrix m n R) (i : m) (r : R)
    (j : n) : surrogateRow A (Pi.single i r) j = A i j * r := by
  simp [surrogateRow_apply, Pi.single_apply]

/-- The surrogate right-hand side `lam ⬝ᵥ b` associated with multiplier vector `lam`. -/
def surrogateRhs (b lam : m → R) : R := lam ⬝ᵥ b

/-- Definitional equation for `LinearProgramming.surrogateRhs`. -/
lemma surrogateRhs_def (b lam : m → R) : surrogateRhs b lam = lam ⬝ᵥ b := rfl

@[simp, grind =] lemma surrogateRhs_apply (b lam : m → R) :
    surrogateRhs b lam = ∑ i, lam i * b i := rfl

@[grind =] lemma surrogateRhs_zero_left (lam : m → R) : surrogateRhs 0 lam = 0 := by simp

@[grind =] lemma surrogateRhs_zero_right (b : m → R) : surrogateRhs b 0 = 0 := by simp

/-- Additivity of `surrogateRhs` in the multiplier vector `lam`. -/
theorem surrogateRhs_add_right (b lam₁ lam₂ : m → R) :
    surrogateRhs b (lam₁ + lam₂) = surrogateRhs b lam₁ + surrogateRhs b lam₂ := by
  simp [surrogateRhs_apply, add_mul, Finset.sum_add_distrib]

/-- Homogeneity of `surrogateRhs` in the multiplier vector `lam`. -/
theorem surrogateRhs_smul_right (b : m → R) (r : R) (lam : m → R) :
    surrogateRhs b (r • lam) = r * surrogateRhs b lam := by
  simp [surrogateRhs_apply, mul_assoc, Finset.mul_sum]

/-- Adjointness of `surrogateRow`: `(surrogateRow A lam) ⬝ᵥ x = lam ⬝ᵥ (A *ᵥ x)`. -/
theorem surrogateRow_dotProduct [Fintype n] (A : Matrix m n R) (lam : m → R) (x : n → R) :
    surrogateRow A lam ⬝ᵥ x = lam ⬝ᵥ (A *ᵥ x) := by
  rw [surrogateRow_def, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

end SurrogateDefs

section SurrogateValid

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- Validity of surrogate row aggregation: if `0 ≤ lam` and `A *ᵥ x ≤ b`, then
`surrogateRow A lam ⬝ᵥ x ≤ surrogateRhs b lam`. -/
theorem surrogateRow_valid [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix m n R} {b lam : m → R} {x : n → R}
    (hlam : 0 ≤ lam) (hx : A *ᵥ x ≤ b) :
    surrogateRow A lam ⬝ᵥ x ≤ surrogateRhs b lam := by
  rw [surrogateRow_dotProduct, surrogateRhs_def]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hlam i)

/-- Exact surrogate slack identity:
`surrogateRhs b lam - surrogateRow A lam ⬝ᵥ x = ∑ i, lam i * (b i - (A *ᵥ x) i)`. -/
theorem surrogate_slack_eq [CommRing R] (A : Matrix m n R) (b lam : m → R) (x : n → R) :
    surrogateRhs b lam - surrogateRow A lam ⬝ᵥ x = ∑ i, lam i * (b i - (A *ᵥ x) i) := by
  rw [surrogateRhs_def, surrogateRow_dotProduct, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end SurrogateValid

section SurrogateSparsity

variable {m n R : Type*} [Fintype m] [CommSemiring R]

/-- The support of `surrogateRow A lam` is contained in the union of row supports `A.rowSupport i`
over active indices `i` with `lam i ≠ 0`. -/
theorem support_surrogateRow_subset (A : Matrix m n R) (lam : m → R) :
    Function.support (surrogateRow A lam) ⊆ ⋃ i ∈ {i | lam i ≠ 0}, A.rowSupport i := by
  intro j hj
  rw [Function.mem_support, surrogateRow_apply] at hj
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  refine Set.mem_iUnion₂.mpr ⟨i, fun h0 ↦ hi (by simp [h0]), ?_⟩
  rw [Matrix.mem_rowSupport_iff]
  exact fun h0 ↦ hi (by simp [h0])

private lemma encard_biUnion_le {m n : Type*} (S : Finset m) (f : m → Set n) :
    (⋃ i ∈ S, f i).encard ≤ ∑ i ∈ S, (f i).encard := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma ncard_biUnion_le {m n : Type*} (S : Finset m) (f : m → Set n) :
    (⋃ i ∈ S, f i).ncard ≤ ∑ i ∈ S, (f i).ncard := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (Set.ncard_union_le _ _).trans (add_le_add le_rfl ih)

/-- Extended-natural $\ell^0$-sparsity bound: if every `i` with `lam i ≠ 0` lies in `S`, then
`PaperLib.NormedSpace.l0Encard (surrogateRow A lam) ≤ ∑ i ∈ S, (A.rowSupport i).encard`. -/
theorem l0Encard_surrogateRow_le (A : Matrix m n R) (lam : m → R)
    {S : Finset m} (hS : ∀ i, lam i ≠ 0 → i ∈ S) :
    PaperLib.NormedSpace.l0Encard (surrogateRow A lam) ≤ ∑ i ∈ S, (A.rowSupport i).encard := by
  have hsub : Function.support (surrogateRow A lam) ⊆ ⋃ i ∈ S, A.rowSupport i :=
    (support_surrogateRow_subset A lam).trans
      (Set.iUnion₂_subset fun i hi ↦ Set.subset_iUnion₂_of_subset i (hS i hi) Set.Subset.rfl)
  exact (PaperLib.NormedSpace.l0Encard_le_of_support_subset hsub).trans (encard_biUnion_le S _)

/-- Row-nonzero cardinality bound for any finset `S` covering `{i | lam i ≠ 0}`:
`(Function.support (surrogateRow A lam)).ncard ≤ ∑ i ∈ S, A.rowNnz i`. -/
theorem card_support_surrogateRow_le_sum_rowNnz_of_subset [Finite n]
    (A : Matrix m n R) (lam : m → R) {S : Finset m} (hS : ∀ i, lam i ≠ 0 → i ∈ S) :
    (Function.support (surrogateRow A lam)).ncard ≤ ∑ i ∈ S, A.rowNnz i := by
  have hsub : Function.support (surrogateRow A lam) ⊆ ⋃ i ∈ S, A.rowSupport i :=
    (support_surrogateRow_subset A lam).trans
      (Set.iUnion₂_subset fun i hi ↦ Set.subset_iUnion₂_of_subset i (hS i hi) Set.Subset.rfl)
  have hbi : (⋃ i ∈ S, A.rowSupport i).Finite :=
    S.finite_toSet.biUnion fun _ _ ↦ Set.toFinite _
  exact (Set.ncard_le_ncard hsub hbi).trans <| by
    simpa only [Matrix.rowNnz_def] using ncard_biUnion_le S A.rowSupport

/-- Row-nonzero cardinality bound over active multipliers:
`(Function.support (surrogateRow A lam)).ncard ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ lam i ≠ 0),
A.rowNnz i`. -/
theorem card_support_surrogateRow_le_sum_rowNnz [Finite n] (A : Matrix m n R) (lam : m → R)
    [DecidablePred fun i : m ↦ lam i ≠ 0] :
    (Function.support (surrogateRow A lam)).ncard ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ lam i ≠ 0), A.rowNnz i :=
  card_support_surrogateRow_le_sum_rowNnz_of_subset A lam fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩

end SurrogateSparsity

/-! ### 2. Weighted $\ell_0$ cosparsity and $\ell_1$ lasso aggregation formulations -/

section AggrFactor

variable {I R : Type*}

/-- Aggregation-factor normalization predicate: `lam` is coordinatewise nonnegative and
satisfies `1 ≤ lam i₀` on the target row `i₀`. -/
def IsAggrFactor [Zero R] [One R] [LE R] (i₀ : I) (lam : I → R) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ 1 ≤ lam i₀

/-- Definitional equation for `LinearProgramming.IsAggrFactor`. -/
lemma isAggrFactor_def [Zero R] [One R] [LE R] (i₀ : I) (lam : I → R) :
    IsAggrFactor i₀ lam = ((∀ i, 0 ≤ lam i) ∧ 1 ≤ lam i₀) := rfl

@[simp, grind =] lemma isAggrFactor_iff [Zero R] [One R] [LE R] {i₀ : I} {lam : I → R} :
    IsAggrFactor i₀ lam ↔ (∀ i, 0 ≤ lam i) ∧ 1 ≤ lam i₀ := .rfl

/-- Every coordinate of an aggregation factor vector is nonnegative. -/
theorem IsAggrFactor.nonneg [Zero R] [One R] [LE R] {i₀ : I} {lam : I → R}
    (h : IsAggrFactor i₀ lam) (i : I) : 0 ≤ lam i := h.1 i

/-- An aggregation factor vector has weight at least `1` on the designated row `i₀`. -/
theorem IsAggrFactor.one_le [Zero R] [One R] [LE R] {i₀ : I} {lam : I → R}
    (h : IsAggrFactor i₀ lam) : 1 ≤ lam i₀ := h.2

/-- The unit coordinate vector `Pi.single i₀ 1` is an aggregation factor for row `i₀`. -/
theorem isAggrFactor_single [DecidableEq I] [Zero R] [One R] [Preorder R]
    (h01 : (0 : R) ≤ 1) (i₀ : I) : IsAggrFactor i₀ (Pi.single i₀ (1 : R)) := by
  refine ⟨fun i ↦ ?_, by simp⟩
  by_cases hi : i = i₀
  · subst hi; simp [h01]
  · simp [hi]

end AggrFactor

section WeightedNorms

variable {α R : Type*} [Fintype α]

/-- Weighted $\ell_0$-pseudo-norm `∑ a, if v a ≠ 0 then w a else 0`. -/
noncomputable def weightedL0 [Zero R] (w : α → ℝ) (v : α → R) : ℝ :=
  let _ := Classical.decPred fun a ↦ v a ≠ 0
  ∑ a, if v a ≠ 0 then w a else 0

/-- Definitional equation for `LinearProgramming.weightedL0`. -/
lemma weightedL0_def [Zero R] (w : α → ℝ) (v : α → R) :
    weightedL0 w v =
      let _ := Classical.decPred fun a ↦ v a ≠ 0
      ∑ a, if v a ≠ 0 then w a else 0 := rfl

@[simp, grind =] lemma weightedL0_zero [Zero R] (w : α → ℝ) :
    weightedL0 w (0 : α → R) = 0 := by
  classical
  simp [weightedL0_def]

@[simp, grind =] lemma weightedL0_zero_weights [Zero R] (v : α → R) :
    weightedL0 (0 : α → ℝ) v = 0 := by
  classical
  simp [weightedL0_def]

@[simp, grind =] lemma weightedL0_neg [InvolutiveNeg R] [Zero R] (hneg : (-0 : R) = 0)
    (w : α → ℝ) (v : α → R) :
    weightedL0 w (-v) = weightedL0 w v := by
  simp only [weightedL0_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rfl
  · rename_i h1 h2
    exact absurd (by simp [Pi.neg_apply, not_not.mp h2, hneg]) h1
  · rename_i h1 h2
    exact absurd (neg_injective (by simpa [Pi.neg_apply, hneg] using not_not.mp h1)) h2
  · rfl

/-- Characterization of `weightedL0` as a filtered sum over nonzero coordinates. -/
theorem weightedL0_eq_sum_filter [Zero R] (w : α → ℝ) (v : α → R)
    [DecidablePred fun a ↦ v a ≠ 0] :
    weightedL0 w v = ∑ a ∈ Finset.univ.filter (fun a ↦ v a ≠ 0), w a := by
  classical
  rw [weightedL0_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp_all

/-- Nonnegativity of `weightedL0` under nonnegative weights `0 ≤ w`. -/
theorem weightedL0_nonneg [Zero R] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (v : α → R) :
    0 ≤ weightedL0 w v := by
  classical
  rw [weightedL0_def]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  split_ifs
  · exact hw a
  · exact le_rfl

/-- Scaling a vector by a nonzero scalar preserves `weightedL0`. -/
theorem weightedL0_smul_of_ne_zero {𝕜 : Type*} [Ring 𝕜] [AddCommGroup R] [Module 𝕜 R]
    [NoZeroSMulDivisors 𝕜 R] {r : 𝕜} (hr : r ≠ 0) (w : α → ℝ) (v : α → R) :
    weightedL0 w (r • v) = weightedL0 w v := by
  classical
  simp only [weightedL0_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hiff : r • v a ≠ 0 ↔ v a ≠ 0 := by
    constructor <;> intro h h0
    · exact h (by rw [h0, smul_zero])
    · exact h ((eq_zero_or_eq_zero_of_smul_eq_zero h0).resolve_left hr)
  by_cases hv : v a ≠ 0
  · simp [hv, hiff.mpr hv]
  · have hrv : ¬ r • v a ≠ 0 := fun h ↦ hv (hiff.mp h)
    simp [hv, hrv]

/-- Weighted $\ell_1$-norm `∑ a, w a * |v a|`. -/
def weightedL1 (w v : α → ℝ) : ℝ := ∑ a, w a * |v a|

/-- Definitional equation for `LinearProgramming.weightedL1`. -/
lemma weightedL1_def (w v : α → ℝ) : weightedL1 w v = ∑ a, w a * |v a| := rfl

@[simp, grind =] lemma weightedL1_zero (w : α → ℝ) : weightedL1 w 0 = 0 := by simp [weightedL1_def]

@[simp, grind =] lemma weightedL1_zero_weights (v : α → ℝ) : weightedL1 0 v = 0 := by
  simp [weightedL1_def]

@[simp, grind =] lemma weightedL1_neg (w v : α → ℝ) : weightedL1 w (-v) = weightedL1 w v := by
  simp [weightedL1_def]

@[simp, grind =] lemma weightedL1_single [DecidableEq α] (w : α → ℝ) (a : α) (r : ℝ) :
    weightedL1 w (Pi.single a r) = w a * |r| := by
  rw [weightedL1_def]
  refine (Finset.sum_eq_single a (fun b _ hb ↦ ?_) (fun h ↦ (h (Finset.mem_univ a)).elim)).trans
    (by simp)
  simp [Pi.single_eq_of_ne hb]

/-- Positive homogeneity of `weightedL1`: `weightedL1 w (r • v) = |r| * weightedL1 w v`. -/
theorem weightedL1_smul (r : ℝ) (w v : α → ℝ) : weightedL1 w (r • v) = |r| * weightedL1 w v := by
  rw [weightedL1_def, weightedL1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

/-- Nonnegativity of `weightedL1` under nonnegative weights `0 ≤ w`. -/
theorem weightedL1_nonneg {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (v : α → ℝ) : 0 ≤ weightedL1 w v := by
  rw [weightedL1_def]; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (abs_nonneg _)

/-- Triangle inequality for `weightedL1` under nonnegative weights `0 ≤ w`. -/
theorem weightedL1_add_le {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (u v : α → ℝ) :
    weightedL1 w (u + v) ≤ weightedL1 w u + weightedL1 w v := by
  rw [weightedL1_def, weightedL1_def, weightedL1_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc w a * |u a + v a| ≤ w a * (|u a| + |v a|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw a)
    _ = w a * |u a| + w a * |v a| := mul_add _ _ _

/-- On nonnegative vectors `0 ≤ lam`, `weightedL1 w' lam = ∑ i, lam i * w' i`. -/
theorem weightedL1_eq_sum_of_nonneg (w' : α → ℝ) {lam : α → ℝ} (hlam : 0 ≤ lam) :
    weightedL1 w' lam = ∑ i, lam i * w' i := by
  rw [weightedL1_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (hlam i), mul_comm]

end WeightedNorms

section AggregationObjectives

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Weighted $\ell_0$ cosparsity objective `weightedL0 w (Aᵀ *ᵥ lam)` for row aggregation. -/
noncomputable def cosparsityObj (A : Matrix I J ℝ) (w : J → ℝ) (lam : I → ℝ) : ℝ :=
  weightedL0 w (Aᵀ *ᵥ lam)

/-- Definitional equation for `LinearProgramming.cosparsityObj`. -/
lemma cosparsityObj_def (A : Matrix I J ℝ) (w : J → ℝ) (lam : I → ℝ) :
    cosparsityObj A w lam = weightedL0 w (Aᵀ *ᵥ lam) := rfl

@[simp, grind =] lemma cosparsityObj_zero (A : Matrix I J ℝ) (w : J → ℝ) :
    cosparsityObj A w 0 = 0 := by simp [cosparsityObj_def]

@[simp, grind =] lemma cosparsityObj_zero_weights (A : Matrix I J ℝ) (lam : I → ℝ) :
    cosparsityObj A 0 lam = 0 := by simp [cosparsityObj_def]

@[simp, grind =] lemma cosparsityObj_neg (A : Matrix I J ℝ) (w : J → ℝ) (lam : I → ℝ) :
    cosparsityObj A w (-lam) = cosparsityObj A w lam := by
  simp [cosparsityObj_def, Matrix.mulVec_neg]

/-- Nonnegativity of `cosparsityObj` when `0 ≤ w`. -/
theorem cosparsityObj_nonneg (A : Matrix I J ℝ) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (lam : I → ℝ) : 0 ≤ cosparsityObj A w lam := weightedL0_nonneg hw _

/-- Regularized weighted $\ell_0$ cosparsity objective
`weightedL0 w (Aᵀ *ᵥ lam) + weightedL0 w' lam`. -/
noncomputable def regCosparsityObj (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ)
    (lam : I → ℝ) : ℝ :=
  weightedL0 w (Aᵀ *ᵥ lam) + weightedL0 w' lam

/-- Definitional equation for `LinearProgramming.regCosparsityObj`. -/
lemma regCosparsityObj_def (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (lam : I → ℝ) :
    regCosparsityObj A w w' lam = weightedL0 w (Aᵀ *ᵥ lam) + weightedL0 w' lam := rfl

@[simp, grind =] lemma regCosparsityObj_zero (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) :
    regCosparsityObj A w w' 0 = 0 := by simp [regCosparsityObj_def]

@[simp, grind =] lemma regCosparsityObj_zero_right (A : Matrix I J ℝ) (w : J → ℝ)
    (lam : I → ℝ) : regCosparsityObj A w 0 lam = cosparsityObj A w lam := by
  simp [regCosparsityObj_def, cosparsityObj_def]

@[simp, grind =] lemma regCosparsityObj_neg (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ)
    (lam : I → ℝ) : regCosparsityObj A w w' (-lam) = regCosparsityObj A w w' lam := by
  simp [regCosparsityObj_def, Matrix.mulVec_neg]

/-- Nonnegativity of `regCosparsityObj` when `0 ≤ w` and `0 ≤ w'`. -/
theorem regCosparsityObj_nonneg (A : Matrix I J ℝ) {w : J → ℝ} {w' : I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∀ i, 0 ≤ w' i) (lam : I → ℝ) :
    0 ≤ regCosparsityObj A w w' lam :=
  add_nonneg (weightedL0_nonneg hw _) (weightedL0_nonneg hw' _)

/-- Weighted $\ell_1$ lasso row-aggregation objective
`weightedL1 w (Aᵀ *ᵥ lam) + weightedL1 w' lam`. -/
def lassoAggrObj (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (lam : I → ℝ) : ℝ :=
  weightedL1 w (Aᵀ *ᵥ lam) + weightedL1 w' lam

/-- Definitional equation for `LinearProgramming.lassoAggrObj`. -/
lemma lassoAggrObj_def (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (lam : I → ℝ) :
    lassoAggrObj A w w' lam = weightedL1 w (Aᵀ *ᵥ lam) + weightedL1 w' lam := rfl

@[simp, grind =] lemma lassoAggrObj_zero (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) :
    lassoAggrObj A w w' 0 = 0 := by simp [lassoAggrObj_def]

@[simp, grind =] lemma lassoAggrObj_zero_weights (A : Matrix I J ℝ) (lam : I → ℝ) :
    lassoAggrObj A 0 0 lam = 0 := by simp [lassoAggrObj_def]

@[simp, grind =] lemma lassoAggrObj_neg (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ)
    (lam : I → ℝ) : lassoAggrObj A w w' (-lam) = lassoAggrObj A w w' lam := by
  simp [lassoAggrObj_def, Matrix.mulVec_neg]

/-- Nonnegativity of `lassoAggrObj` when `0 ≤ w` and `0 ≤ w'`. -/
theorem lassoAggrObj_nonneg (A : Matrix I J ℝ) {w : J → ℝ} {w' : I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∀ i, 0 ≤ w' i) (lam : I → ℝ) :
    0 ≤ lassoAggrObj A w w' lam :=
  add_nonneg (weightedL1_nonneg hw _) (weightedL1_nonneg hw' _)

/-- For nonnegative `lam`, `lassoAggrObj A w w' lam` linearizes the multiplier penalty term as
`∑ i, lam i * w' i`. -/
theorem lassoAggrObj_eq_of_nonneg (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ)
    {lam : I → ℝ} (hlam : 0 ≤ lam) :
    lassoAggrObj A w w' lam = weightedL1 w (Aᵀ *ᵥ lam) + ∑ i, lam i * w' i := by
  rw [lassoAggrObj_def, weightedL1_eq_sum_of_nonneg w' hlam]

end AggregationObjectives

section LiftedEquivalence

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Image equality between the regularized cosparsity objective over `IsAggrFactor i₀ lam` and
its lifted formulation with auxiliary variable `μ = Aᵀ *ᵥ lam`. -/
theorem regCosparsityObj_image_eq (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I) :
    regCosparsityObj A w w' '' {lam | IsAggrFactor i₀ lam} =
      (fun p : (I → ℝ) × (J → ℝ) ↦ weightedL0 w p.2 + weightedL0 w' p.1) ''
        {p | IsAggrFactor i₀ p.1 ∧ Aᵀ *ᵥ p.1 = p.2} := by
  ext r; constructor
  · rintro ⟨lam, hlam, rfl⟩; exact ⟨(lam, Aᵀ *ᵥ lam), ⟨hlam, rfl⟩, rfl⟩
  · rintro ⟨⟨lam, μ⟩, ⟨hlam, hμ⟩, rfl⟩; exact ⟨lam, hlam, by rw [regCosparsityObj_def, hμ]⟩

/-- Pointwise and `IsLeast` equivalence between the regularized cosparsity formulation and its
lifted formulation with `μ = Aᵀ *ᵥ lam`. -/
theorem regCosparsity_lifted_equiv (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I)
    (lam : I → ℝ) (μ : J → ℝ) (hμ : Aᵀ *ᵥ lam = μ) :
    (IsAggrFactor i₀ lam ∧
        ∀ lam', IsAggrFactor i₀ lam' →
          regCosparsityObj A w w' lam ≤ regCosparsityObj A w w' lam') ↔
      (IsAggrFactor i₀ lam ∧ Aᵀ *ᵥ lam = μ ∧
        ∀ lam' μ', IsAggrFactor i₀ lam' → Aᵀ *ᵥ lam' = μ' →
          weightedL0 w μ + weightedL0 w' lam ≤ weightedL0 w μ' + weightedL0 w' lam') := by
  subst hμ; constructor
  · rintro ⟨hlam, hmin⟩
    refine ⟨hlam, rfl, fun lam' μ' hlam' hμ' ↦ ?_⟩
    rw [← hμ']; exact hmin lam' hlam'
  · rintro ⟨hlam, _, hmin⟩; exact ⟨hlam, fun lam' hlam' ↦ hmin lam' (Aᵀ *ᵥ lam') hlam' rfl⟩

/-- `IsGLB` equivalence between `regCosparsityObj` and its lifted formulation. -/
theorem regCosparsity_lifted_isGLB_iff (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I)
    (r : ℝ) :
    IsGLB (regCosparsityObj A w w' '' {lam | IsAggrFactor i₀ lam}) r ↔
      IsGLB ((fun p : (I → ℝ) × (J → ℝ) ↦ weightedL0 w p.2 + weightedL0 w' p.1) ''
        {p | IsAggrFactor i₀ p.1 ∧ Aᵀ *ᵥ p.1 = p.2}) r := by rw [regCosparsityObj_image_eq]

/-- `sInf` equality between `regCosparsityObj` and its lifted formulation. -/
theorem sInf_regCosparsity_eq_lifted (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I) :
    sInf (regCosparsityObj A w w' '' {lam | IsAggrFactor i₀ lam}) =
      sInf ((fun p : (I → ℝ) × (J → ℝ) ↦ weightedL0 w p.2 + weightedL0 w' p.1) ''
        {p | IsAggrFactor i₀ p.1 ∧ Aᵀ *ᵥ p.1 = p.2}) := by rw [regCosparsityObj_image_eq]

/-- Image equality between `lassoAggrObj` over `IsAggrFactor i₀ lam` and its lifted formulation
with `μ = Aᵀ *ᵥ lam`. -/
theorem lassoAggrObj_image_eq (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I) :
    lassoAggrObj A w w' '' {lam | IsAggrFactor i₀ lam} =
      (fun p : (I → ℝ) × (J → ℝ) ↦ weightedL1 w p.2 + weightedL1 w' p.1) ''
        {p | IsAggrFactor i₀ p.1 ∧ Aᵀ *ᵥ p.1 = p.2} := by
  ext r; constructor
  · rintro ⟨lam, hlam, rfl⟩; exact ⟨(lam, Aᵀ *ᵥ lam), ⟨hlam, rfl⟩, rfl⟩
  · rintro ⟨⟨lam, μ⟩, ⟨hlam, hμ⟩, rfl⟩; exact ⟨lam, hlam, by rw [lassoAggrObj_def, hμ]⟩

/-- Pointwise equivalence between minimizing `lassoAggrObj` over `IsAggrFactor i₀ lam` and its
lifted formulation with `μ = Aᵀ *ᵥ lam`. -/
theorem lassoAggr_lifted_equiv (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I)
    (lam : I → ℝ) (μ : J → ℝ) (hμ : Aᵀ *ᵥ lam = μ) :
    (IsAggrFactor i₀ lam ∧
        ∀ lam', IsAggrFactor i₀ lam' →
          lassoAggrObj A w w' lam ≤ lassoAggrObj A w w' lam') ↔
      (IsAggrFactor i₀ lam ∧ Aᵀ *ᵥ lam = μ ∧
        ∀ lam' μ', IsAggrFactor i₀ lam' → Aᵀ *ᵥ lam' = μ' →
          weightedL1 w μ + weightedL1 w' lam ≤ weightedL1 w μ' + weightedL1 w' lam') := by
  subst hμ; constructor
  · rintro ⟨hlam, hmin⟩
    refine ⟨hlam, rfl, fun lam' μ' hlam' hμ' ↦ ?_⟩
    rw [← hμ']; exact hmin lam' hlam'
  · rintro ⟨hlam, _, hmin⟩; exact ⟨hlam, fun lam' hlam' ↦ hmin lam' (Aᵀ *ᵥ lam') hlam' rfl⟩

/-- `IsGLB` equivalence between `lassoAggrObj` and its lifted formulation. -/
theorem lassoAggr_lifted_isGLB_iff (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I)
    (r : ℝ) :
    IsGLB (lassoAggrObj A w w' '' {lam | IsAggrFactor i₀ lam}) r ↔
      IsGLB ((fun p : (I → ℝ) × (J → ℝ) ↦ weightedL1 w p.2 + weightedL1 w' p.1) ''
        {p | IsAggrFactor i₀ p.1 ∧ Aᵀ *ᵥ p.1 = p.2}) r := by rw [lassoAggrObj_image_eq]

/-- `sInf` equality between `lassoAggrObj` and its lifted formulation. -/
theorem sInf_lassoAggr_eq_lifted (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) (i₀ : I) :
    sInf (lassoAggrObj A w w' '' {lam | IsAggrFactor i₀ lam}) =
      sInf ((fun p : (I → ℝ) × (J → ℝ) ↦ weightedL1 w p.2 + weightedL1 w' p.1) ''
        {p | IsAggrFactor i₀ p.1 ∧ Aᵀ *ᵥ p.1 = p.2}) := by rw [lassoAggrObj_image_eq]

end LiftedEquivalence

section LPAttainment

variable {I J : Type*} [Fintype I] [Fintype J]

private noncomputable def epigraphMatrix (A : Matrix I J ℝ) (i₀ : I) :
    Matrix (Unit ⊕ (J ⊕ J)) (I ⊕ J) ℝ :=
  let _ := Classical.decEq I
  let _ := Classical.decEq J
  Matrix.of fun r col ↦
    match r, col with
    | .inl (), .inl i => if i = i₀ then 1 else 0
    | .inl (), .inr _ => 0
    | .inr (.inl j), .inl i => -A i j
    | .inr (.inl j), .inr j' => if j' = j then 1 else 0
    | .inr (.inr j), .inl i => A i j
    | .inr (.inr j), .inr j' => if j' = j then 1 else 0

private def epigraphRhs : Unit ⊕ (J ⊕ J) → ℝ
  | .inl () => 1
  | .inr _ => 0

private def epigraphCost (w' : I → ℝ) (w : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim w' w

private lemma epigraphCost_dotProduct (w' : I → ℝ) (w : J → ℝ) (x : I ⊕ J → ℝ) :
    epigraphCost w' w ⬝ᵥ x = (∑ i, w' i * x (.inl i)) + ∑ j, w j * x (.inr j) := by
  simp [epigraphCost, dotProduct, Fintype.sum_sum_type]

private lemma epigraphMatrix_mulVec_unit (A : Matrix I J ℝ) (i₀ : I) (x : I ⊕ J → ℝ) :
    (epigraphMatrix A i₀ *ᵥ x) (.inl ()) = x (.inl i₀) := by
  classical
  simp [epigraphMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma epigraphMatrix_mulVec_neg (A : Matrix I J ℝ) (i₀ : I) (x : I ⊕ J → ℝ) (j : J) :
    (epigraphMatrix A i₀ *ᵥ x) (.inr (.inl j)) =
      x (.inr j) - (Aᵀ *ᵥ fun i ↦ x (.inl i)) j := by
  classical
  simp only [epigraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  ring

private lemma epigraphMatrix_mulVec_pos (A : Matrix I J ℝ) (i₀ : I) (x : I ⊕ J → ℝ) (j : J) :
    (epigraphMatrix A i₀ *ᵥ x) (.inr (.inr j)) =
      x (.inr j) + (Aᵀ *ᵥ fun i ↦ x (.inl i)) j := by
  classical
  simp only [epigraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.transpose_apply]
  ring

private lemma isAggrFactor_of_isIneqPrimalFeasible_epigraph {A : Matrix I J ℝ} {i₀ : I}
    {x : I ⊕ J → ℝ} (hx : IsIneqPrimalFeasible (epigraphMatrix A i₀) epigraphRhs x) :
    IsAggrFactor i₀ (fun i ↦ x (.inl i)) := by
  refine ⟨fun i ↦ hx.nonneg (.inl i), ?_⟩
  have h0 := hx.le_mulVec (.inl ())
  rw [epigraphMatrix_mulVec_unit] at h0
  exact h0

private lemma abs_mulVec_le_of_isIneqPrimalFeasible_epigraph {A : Matrix I J ℝ} {i₀ : I}
    {x : I ⊕ J → ℝ} (hx : IsIneqPrimalFeasible (epigraphMatrix A i₀) epigraphRhs x) (j : J) :
    |(Aᵀ *ᵥ fun i ↦ x (.inl i)) j| ≤ x (.inr j) := by
  have hneg := hx.le_mulVec (.inr (.inl j))
  have hpos := hx.le_mulVec (.inr (.inr j))
  rw [epigraphMatrix_mulVec_neg, epigraphRhs] at hneg
  rw [epigraphMatrix_mulVec_pos, epigraphRhs] at hpos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lassoAggrObj_le_epigraphCost (A : Matrix I J ℝ) (w : J → ℝ) (w' : I → ℝ) {i₀ : I}
    (hw : 0 ≤ w) {x : I ⊕ J → ℝ}
    (hx : IsIneqPrimalFeasible (epigraphMatrix A i₀) epigraphRhs x) :
    lassoAggrObj A w w' (fun i ↦ x (.inl i)) ≤ epigraphCost w' w ⬝ᵥ x := by
  rw [lassoAggrObj_def, weightedL1_def, weightedL1_def, epigraphCost_dotProduct]
  have h1 : ∑ j, w j * |(Aᵀ *ᵥ fun i ↦ x (.inl i)) j| ≤ ∑ j, w j * x (.inr j) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (abs_mulVec_le_of_isIneqPrimalFeasible_epigraph hx j) (hw j)
  have h2 : ∑ i, w' i * |x (.inl i)| = ∑ i, w' i * x (.inl i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hx.nonneg (.inl i))]
  linarith

private lemma isIneqPrimalFeasible_epigraph_lift {A : Matrix I J ℝ} {i₀ : I} {lam : I → ℝ}
    (hlam : IsAggrFactor i₀ lam) :
    IsIneqPrimalFeasible (epigraphMatrix A i₀) epigraphRhs
      (Sum.elim lam (fun j ↦ |(Aᵀ *ᵥ lam) j|)) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | (j | j))
    · rw [epigraphMatrix_mulVec_unit, epigraphRhs]
      exact hlam.one_le
    · rw [epigraphMatrix_mulVec_neg, epigraphRhs]
      simp [sub_nonneg, le_abs_self]
    · rw [epigraphMatrix_mulVec_pos, epigraphRhs]
      simp only [Sum.elim_inr, Sum.elim_inl]
      linarith [neg_le_abs ((Aᵀ *ᵥ lam) j)]
  · rintro (i | j)
    · exact hlam.nonneg i
    · exact abs_nonneg _

private lemma epigraphCost_lift_eq {A : Matrix I J ℝ} (w : J → ℝ) (w' : I → ℝ) {lam : I → ℝ}
    (hlam : 0 ≤ lam) :
    epigraphCost w' w ⬝ᵥ Sum.elim lam (fun j ↦ |(Aᵀ *ᵥ lam) j|) = lassoAggrObj A w w' lam := by
  rw [epigraphCost_dotProduct, lassoAggrObj_def, weightedL1_def, weightedL1_def]
  have hsum : ∑ i, w' i * lam i = ∑ i, w' i * |lam i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hlam i)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith

/-- **LP attainment for weighted $\ell_1$ row aggregation**: whenever `0 ≤ w` and `0 ≤ w'`,
`lassoAggrObj A w w'` attains its global minimum over `IsAggrFactor i₀`. -/
theorem exists_isLeast_lassoAggrObj (A : Matrix I J ℝ) {w : J → ℝ} {w' : I → ℝ}
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (i₀ : I) :
    ∃ lamStar : I → ℝ, IsAggrFactor i₀ lamStar ∧
      IsLeast (lassoAggrObj A w w' '' {lam | IsAggrFactor i₀ lam})
        (lassoAggrObj A w w' lamStar) := by
  classical
  let lam₀ : I → ℝ := Pi.single i₀ 1
  have hlam₀ : IsAggrFactor i₀ lam₀ := isAggrFactor_single zero_le_one i₀
  have hfeas : ∃ x, IsIneqPrimalFeasible (epigraphMatrix A i₀) epigraphRhs x :=
    ⟨_, isIneqPrimalFeasible_epigraph_lift hlam₀⟩
  have hbdd : BddBelow ((epigraphCost w' w ⬝ᵥ ·) ''
      {x | IsIneqPrimalFeasible (epigraphMatrix A i₀) epigraphRhs x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (lassoAggrObj_nonneg A hw hw' _).trans (lassoAggrObj_le_epigraphCost A w w' hw hx)
  obtain ⟨xStar, _, hxStar, _, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  let lamStar : I → ℝ := fun i ↦ xStar (.inl i)
  have hlamStar : IsAggrFactor i₀ lamStar :=
    isAggrFactor_of_isIneqPrimalFeasible_epigraph hxStar.isIneqPrimalFeasible
  refine ⟨lamStar, hlamStar, ⟨lamStar, hlamStar, rfl⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  have hle₁ := lassoAggrObj_le_epigraphCost A w w' hw hxStar.isIneqPrimalFeasible
  have hle₂ := hxStar.le_dotProduct (isIneqPrimalFeasible_epigraph_lift hlam)
  rw [epigraphCost_lift_eq w w' hlam.1] at hle₂
  exact hle₁.trans hle₂

/-- **Pointwise minimizer corollary for weighted $\ell_1$ row aggregation**: whenever `0 ≤ w` and
`0 ≤ w'`, there exists `lamStar` with `IsAggrFactor i₀ lamStar` minimizing `lassoAggrObj A w w'`
over all `IsAggrFactor i₀ lam`. -/
theorem exists_lassoAggrObj_minimizer (A : Matrix I J ℝ) {w : J → ℝ} {w' : I → ℝ}
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (i₀ : I) :
    ∃ lamStar : I → ℝ, IsAggrFactor i₀ lamStar ∧
      ∀ lam, IsAggrFactor i₀ lam → lassoAggrObj A w w' lamStar ≤ lassoAggrObj A w w' lam := by
  obtain ⟨lamStar, hlamStar, _, hmin⟩ := exists_isLeast_lassoAggrObj A hw hw' i₀
  exact ⟨lamStar, hlamStar, fun lam hlam ↦ hmin ⟨lam, hlam, rfl⟩⟩

/-- **LP attainment for unregularized reweighted $\ell_1$ row aggregation**: whenever `0 ≤ w`,
`fun lam ↦ weightedL1 w (Aᵀ *ᵥ lam)` attains its global minimum over `IsAggrFactor i₀`. -/
theorem exists_isLeast_reweightedAggrObj (A : Matrix I J ℝ) {w : J → ℝ} (hw : 0 ≤ w) (i₀ : I) :
    ∃ lamStar : I → ℝ, IsAggrFactor i₀ lamStar ∧
      IsLeast ((fun lam ↦ weightedL1 w (Aᵀ *ᵥ lam)) '' {lam | IsAggrFactor i₀ lam})
        (weightedL1 w (Aᵀ *ᵥ lamStar)) := by
  have hw0 : (0 : I → ℝ) ≤ 0 := le_rfl
  obtain ⟨lamStar, hlamStar, _, hmin⟩ := exists_isLeast_lassoAggrObj A hw hw0 i₀
  have hobj : ∀ lam, lassoAggrObj A w 0 lam = weightedL1 w (Aᵀ *ᵥ lam) := fun lam ↦ by
    simp [lassoAggrObj_def]
  refine ⟨lamStar, hlamStar, ⟨lamStar, hlamStar, rfl⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  simpa only [hobj] using hmin ⟨lam, hlam, rfl⟩

/-- Pointwise minimizer corollary for unregularized reweighted $\ell_1$ row aggregation. -/
theorem exists_reweightedAggrObj_minimizer (A : Matrix I J ℝ) {w : J → ℝ} (hw : 0 ≤ w) (i₀ : I) :
    ∃ lamStar : I → ℝ, IsAggrFactor i₀ lamStar ∧
      ∀ lam, IsAggrFactor i₀ lam →
        weightedL1 w (Aᵀ *ᵥ lamStar) ≤ weightedL1 w (Aᵀ *ᵥ lam) := by
  obtain ⟨lamStar, hlamStar, _, hmin⟩ := exists_isLeast_reweightedAggrObj A hw i₀
  exact ⟨lamStar, hlamStar, fun lam hlam ↦ hmin ⟨lam, hlam, rfl⟩⟩

end LPAttainment

section EqualityRowSplitting

/-- Algebraic cancellation on a split equality row `(α, β)` and `(-α, -β)`: subtracting
`min lam₁ lam₂` preserves nonnegativity, sets at least one factor to `0`, and preserves the
combined linear functional and right-hand side. -/
theorem eqRow_split_sub_min {n R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]
    (α : n → R) (β lam₁ lam₂ : R) :
    0 ≤ lam₁ - min lam₁ lam₂ ∧ 0 ≤ lam₂ - min lam₁ lam₂ ∧
      (lam₁ - min lam₁ lam₂ = 0 ∨ lam₂ - min lam₁ lam₂ = 0) ∧
      (lam₁ - min lam₁ lam₂) • α + (lam₂ - min lam₁ lam₂) • (-α) = lam₁ • α + lam₂ • (-α) ∧
      (lam₁ - min lam₁ lam₂) * β + (lam₂ - min lam₁ lam₂) * (-β) = lam₁ * β + lam₂ * (-β) := by
  refine ⟨sub_nonneg.mpr (min_le_left _ _), sub_nonneg.mpr (min_le_right _ _), ?_, ?_, ?_⟩
  · rcases le_total lam₁ lam₂ with h | h
    · left; simp [min_eq_left h]
    · right; simp [min_eq_right h]
  · ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  · ring

/-- Strictly smaller $\ell_1$ penalty after subtracting `min lam₁ lam₂ > 0` on a split equality
row with positive weights `w₁, w₂ > 0`. -/
theorem eqRow_split_weightedL1_lt {w₁ w₂ lam₁ lam₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hmin : 0 < min lam₁ lam₂) :
    w₁ * |lam₁ - min lam₁ lam₂| + w₂ * |lam₂ - min lam₁ lam₂| <
      w₁ * |lam₁| + w₂ * |lam₂| := by
  have h₁ : 0 ≤ lam₁ := hmin.le.trans (min_le_left _ _)
  have h₂ : 0 ≤ lam₂ := hmin.le.trans (min_le_right _ _)
  have hd₁ : 0 ≤ lam₁ - min lam₁ lam₂ := sub_nonneg.mpr (min_le_left _ _)
  have hd₂ : 0 ≤ lam₂ - min lam₁ lam₂ := sub_nonneg.mpr (min_le_right _ _)
  rw [abs_of_nonneg hd₁, abs_of_nonneg hd₂, abs_of_nonneg h₁, abs_of_nonneg h₂]
  nlinarith

private noncomputable def eqRowReduced {I : Type*} [DecidableEq I] (lam : I → ℝ) (i₁ i₂ : I) :
    I → ℝ :=
  fun i ↦ if i = i₁ then lam i₁ - min (lam i₁) (lam i₂)
    else if i = i₂ then lam i₂ - min (lam i₁) (lam i₂)
    else lam i

private lemma eqRowReduced_nonneg {I : Type*} [DecidableEq I] {lam : I → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i₁ i₂ : I) (i : I) : 0 ≤ eqRowReduced lam i₁ i₂ i := by
  simp only [eqRowReduced]
  split_ifs
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact hlam i

private lemma eqRowReduced_zero_or_zero {I : Type*} [DecidableEq I] (lam : I → ℝ)
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) :
    eqRowReduced lam i₁ i₂ i₁ = 0 ∨ eqRowReduced lam i₁ i₂ i₂ = 0 := by
  simp only [eqRowReduced, ↓reduceIte, hne.symm]
  rcases le_total (lam i₁) (lam i₂) with h | h
  · left; simp [min_eq_left h]
  · right; simp [min_eq_right h]

private lemma eqRowReduced_surrogateRow {I J : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I J ℝ} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hrow : A i₂ = -A i₁) (lam : I → ℝ) :
    surrogateRow A (eqRowReduced lam i₁ i₂) = surrogateRow A lam := by
  ext j
  simp only [surrogateRow_apply]
  have hsplit : ∀ f : I → ℝ,
      ∑ i, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := fun f ↦ by
    have h1 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ h1, add_assoc]
  rw [hsplit, hsplit]
  have hi₂ : A i₂ j = -A i₁ j := congrFun hrow j
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, A i j * eqRowReduced lam i₁ i₂ i =
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, A i j * lam i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [eqRowReduced, hi1, hi2]
  rw [hrest]
  simp only [eqRowReduced, ↓reduceIte, hne.symm, hi₂]
  ring

private lemma eqRowReduced_surrogateRhs {I : Type*} [Fintype I] [DecidableEq I]
    {b : I → ℝ} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hb : b i₂ = -b i₁) (lam : I → ℝ) :
    surrogateRhs b (eqRowReduced lam i₁ i₂) = surrogateRhs b lam := by
  simp only [surrogateRhs_apply]
  have hsplit : ∀ f : I → ℝ,
      ∑ i, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := fun f ↦ by
    have h1 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ h1, add_assoc]
  rw [hsplit, hsplit]
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, eqRowReduced lam i₁ i₂ i * b i =
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, lam i * b i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [eqRowReduced, hi1, hi2]
  rw [hrest]
  simp only [eqRowReduced, ↓reduceIte, hne.symm, hb]
  ring

/-- **Equality-row splitting reduction (weak inequality)**: if rows `i₁ ≠ i₂` of `(A, b)` form an
opposite equality-row pair (`A i₂ = -A i₁`, `b i₂ = -b i₁`), then any nonnegative multiplier `lam`
reduces to a nonnegative multiplier `lam'` with `lam' i₁ = 0 ∨ lam' i₂ = 0`, identical
`surrogateRow` and `surrogateRhs`, and no larger `lassoAggrObj` when `0 ≤ w'`. -/
theorem lassoAggrObj_eqRow_split_le {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {w : J → ℝ} {w' : I → ℝ} (hw' : 0 ≤ w')
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hrow : A i₂ = -A i₁) (hb : b i₂ = -b i₁)
    {lam : I → ℝ} (hlam : 0 ≤ lam) :
    ∃ lam' : I → ℝ, 0 ≤ lam' ∧ (lam' i₁ = 0 ∨ lam' i₂ = 0) ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → lam' i = lam i) ∧
      surrogateRow A lam' = surrogateRow A lam ∧
      surrogateRhs b lam' = surrogateRhs b lam ∧
      lassoAggrObj A w w' lam' ≤ lassoAggrObj A w w' lam := by
  classical
  refine ⟨eqRowReduced lam i₁ i₂, eqRowReduced_nonneg hlam i₁ i₂,
    eqRowReduced_zero_or_zero lam hne, fun i hi1 hi2 ↦ by simp [eqRowReduced, hi1, hi2],
    eqRowReduced_surrogateRow hne hrow lam, eqRowReduced_surrogateRhs hne hb lam, ?_⟩
  rw [lassoAggrObj_def, lassoAggrObj_def]
  have hsurr : Aᵀ *ᵥ eqRowReduced lam i₁ i₂ = Aᵀ *ᵥ lam := by
    simpa [surrogateRow_def] using eqRowReduced_surrogateRow hne hrow lam
  rw [hsurr]
  refine add_le_add le_rfl ?_
  rw [weightedL1_def, weightedL1_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw' i)
  rw [abs_of_nonneg (eqRowReduced_nonneg hlam i₁ i₂ i), abs_of_nonneg (hlam i)]
  by_cases h1 : i = i₁
  · subst h1; simp [eqRowReduced, sub_le_self _ (le_min (hlam i) (hlam i₂))]
  · by_cases h2 : i = i₂
    · subst h2; simp [eqRowReduced, h1, sub_le_self _ (le_min (hlam i₁) (hlam i))]
    · simp [eqRowReduced, h1, h2]

/-- **Equality-row splitting strict improvement**: when both split rows carry strictly positive
weights `0 < w' i₁` and `0 < w' i₂`, any multiplier `lam ≥ 0` using both rows (`0 < lam i₁` and
`0 < lam i₂`) admits a reduced multiplier `lam'` with `lam' i₁ = 0 ∨ lam' i₂ = 0`, identical
surrogate row and right-hand side, and strictly smaller `lassoAggrObj`. -/
theorem lassoAggrObj_eqRow_split_lt {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b : I → ℝ} {w : J → ℝ} {w' : I → ℝ}
    {i₁ i₂ : I} (hw₁ : 0 < w' i₁) (hw₂ : 0 < w' i₂)
    (hne : i₁ ≠ i₂) (hrow : A i₂ = -A i₁) (hb : b i₂ = -b i₁)
    {lam : I → ℝ} (hlam : 0 ≤ lam) (h₁ : 0 < lam i₁) (h₂ : 0 < lam i₂) :
    ∃ lam' : I → ℝ, 0 ≤ lam' ∧ (lam' i₁ = 0 ∨ lam' i₂ = 0) ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → lam' i = lam i) ∧
      surrogateRow A lam' = surrogateRow A lam ∧
      surrogateRhs b lam' = surrogateRhs b lam ∧
      lassoAggrObj A w w' lam' < lassoAggrObj A w w' lam := by
  classical
  refine ⟨eqRowReduced lam i₁ i₂, eqRowReduced_nonneg hlam i₁ i₂,
    eqRowReduced_zero_or_zero lam hne, fun i hi1 hi2 ↦ by simp [eqRowReduced, hi1, hi2],
    eqRowReduced_surrogateRow hne hrow lam, eqRowReduced_surrogateRhs hne hb lam, ?_⟩
  rw [lassoAggrObj_def, lassoAggrObj_def]
  have hsurr : Aᵀ *ᵥ eqRowReduced lam i₁ i₂ = Aᵀ *ᵥ lam := by
    simpa [surrogateRow_def] using eqRowReduced_surrogateRow hne hrow lam
  rw [hsurr]
  refine add_lt_add_of_le_of_lt le_rfl ?_
  rw [weightedL1_def, weightedL1_def]
  have h1mem : i₁ ∈ Finset.univ := Finset.mem_univ _
  have h2mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h2mem,
    ← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h2mem]
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, w' i * |eqRowReduced lam i₁ i₂ i| =
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, w' i * |lam i| := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [eqRowReduced, hi1, hi2]
  have hpair : w' i₁ * |eqRowReduced lam i₁ i₂ i₁| + w' i₂ * |eqRowReduced lam i₁ i₂ i₂| <
      w' i₁ * |lam i₁| + w' i₂ * |lam i₂| := by
    simp only [eqRowReduced, ↓reduceIte, hne.symm]
    exact eqRow_split_weightedL1_lt hw₁ hw₂ (lt_min h₁ h₂)
  linarith

end EqualityRowSplitting

/-! ### 3. Nontrivial `Fin 3 × Fin 2` witnesses -/

section Witnesses

/-- Positive `Fin 3 × Fin 2` witness: on the completely dense `3 × 2` matrix with rows
`(1, 1), (-1, -1), (2, -3)` and weights `w = (1, 1)`, `w' = (0, 0, 1)`,
`exists_isLeast_lassoAggrObj` attains a sparse zero-objective minimizer `lamStar` satisfying
`surrogateRow A lamStar = 0` and `lamStar 2 = 0`. -/
theorem exists_isLeast_lassoAggrObj_zero_witness_fin32 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (w : Fin 2 → ℝ) (w' : Fin 3 → ℝ) (lamStar : Fin 3 → ℝ),
      (∀ i j, A i j ≠ 0) ∧ 0 ≤ w ∧ 0 ≤ w' ∧ IsAggrFactor 0 lamStar ∧
        IsLeast (lassoAggrObj A w w' '' {lam | IsAggrFactor 0 lam})
          (lassoAggrObj A w w' lamStar) ∧
        lassoAggrObj A w w' lamStar = 0 ∧
        surrogateRow A lamStar = 0 ∧ lamStar 2 = 0 := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, -1], ![2, -3]]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let w' : Fin 3 → ℝ := ![0, 0, 1]
  have hA : ∀ i j, A i j ≠ 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hw : 0 ≤ w := fun _ ↦ zero_le_one
  have hw' : 0 ≤ w' := fun i ↦ by fin_cases i <;> norm_num [w']
  obtain ⟨lamStar, hlamStar, hleast⟩ := exists_isLeast_lassoAggrObj A hw hw' 0
  let lamWitness : Fin 3 → ℝ := ![1, 1, 0]
  have hW : IsAggrFactor 0 lamWitness := by
    refine ⟨fun i ↦ ?_, by norm_num [lamWitness]⟩
    fin_cases i <;> norm_num [lamWitness]
  have hW_obj : lassoAggrObj A w w' lamWitness = 0 := by
    simp [lassoAggrObj_def, weightedL1_def, A, w, w', lamWitness,
      Fin.sum_univ_two, Fin.sum_univ_three]
  have hle0 : lassoAggrObj A w w' lamStar ≤ 0 := by
    simpa [hW_obj] using hleast.2 ⟨lamWitness, hW, rfl⟩
  have hge0 : 0 ≤ lassoAggrObj A w w' lamStar := lassoAggrObj_nonneg A hw hw' lamStar
  have hzero : lassoAggrObj A w w' lamStar = 0 := le_antisymm hle0 hge0
  have hsurr : surrogateRow A lamStar = 0 := by
    rw [lassoAggrObj_def] at hzero
    have hwL1 : weightedL1 w (Aᵀ *ᵥ lamStar) = 0 := by
      linarith [weightedL1_nonneg hw (Aᵀ *ᵥ lamStar), weightedL1_nonneg hw' lamStar]
    ext j
    rw [surrogateRow_def, Pi.zero_apply]
    rw [weightedL1_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw k) (abs_nonneg _)] at hwL1
    have hj := hwL1 j (Finset.mem_univ j)
    simp only [w, one_mul, abs_eq_zero] at hj
    exact hj
  have h2 : lamStar 2 = 0 := by
    rw [lassoAggrObj_def] at hzero
    have hwL1' : weightedL1 w' lamStar = 0 := by
      linarith [weightedL1_nonneg hw (Aᵀ *ᵥ lamStar), weightedL1_nonneg hw' lamStar]
    rw [weightedL1_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw' k) (abs_nonneg _)] at hwL1'
    simpa [w'] using hwL1' 2 (Finset.mem_univ 2)
  exact ⟨A, w, w', lamStar, hA, hw, hw', hlamStar, hleast, hzero, hsurr, h2⟩

/-- Negative `Fin 3 × Fin 2` witness: when `w` has a negative entry, `lassoAggrObj A w w'` can be
unbounded below over `IsAggrFactor 0` and thus admit no minimizer. -/
theorem exists_lassoAggrObj_unbounded_neg_weight_fin32 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (w : Fin 2 → ℝ) (w' : Fin 3 → ℝ),
      0 ≤ w' ∧ ¬ BddBelow (lassoAggrObj A w w' '' {lam | IsAggrFactor 0 lam}) ∧
        ¬ ∃ lamStar : Fin 3 → ℝ, IsAggrFactor 0 lamStar ∧
          IsLeast (lassoAggrObj A w w' '' {lam | IsAggrFactor 0 lam})
            (lassoAggrObj A w w' lamStar) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  let w : Fin 2 → ℝ := ![-1, 1]
  let w' : Fin 3 → ℝ := 0
  refine ⟨A, w, w', le_rfl, fun hbdd ↦ ?_, fun ⟨lamStar, _, hleast⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hbdd
    let lam : Fin 3 → ℝ := ![1 + max 0 (-c), 0, 0]
    have hlam0 : lam 0 = 1 + max 0 (-c) := rfl
    have hpos : 0 ≤ 1 + max 0 (-c) := by positivity
    have hlam : IsAggrFactor 0 lam := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa [hlam0] using hpos
        · exact le_rfl
        · exact le_rfl
      · rw [hlam0]; linarith [le_max_left (0 : ℝ) (-c)]
    have hm0 : (Aᵀ *ᵥ lam) 0 = 1 + max 0 (-c) := by
      simp [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hm1 : (Aᵀ *ᵥ lam) 1 = 0 := by
      simp [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hval : lassoAggrObj A w w' lam = -(1 + max 0 (-c)) := by
      rw [lassoAggrObj_def, weightedL1_def, weightedL1_def, Fin.sum_univ_two, hm0, hm1,
        abs_of_nonneg hpos]
      simp [w, w']
    have hle : c ≤ lassoAggrObj A w w' lam := hc ⟨lam, hlam, rfl⟩
    rw [hval] at hle
    linarith [le_max_right (0 : ℝ) (-c)]
  · let M : ℝ := |lassoAggrObj A w w' lamStar|
    let lam : Fin 3 → ℝ := ![1 + M, 0, 0]
    have hlam0 : lam 0 = 1 + M := rfl
    have hpos : 0 ≤ 1 + M := by positivity
    have hlam : IsAggrFactor 0 lam := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa [hlam0] using hpos
        · exact le_rfl
        · exact le_rfl
      · rw [hlam0]; linarith [abs_nonneg (lassoAggrObj A w w' lamStar)]
    have hm0 : (Aᵀ *ᵥ lam) 0 = 1 + M := by
      simp [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hm1 : (Aᵀ *ᵥ lam) 1 = 0 := by
      simp [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hval : lassoAggrObj A w w' lam = -(1 + M) := by
      rw [lassoAggrObj_def, weightedL1_def, weightedL1_def, Fin.sum_univ_two, hm0, hm1,
        abs_of_nonneg hpos]
      simp [w, w']
    have hle := hleast.2 ⟨lam, hlam, rfl⟩
    rw [hval] at hle
    linarith [neg_le_abs (lassoAggrObj A w w' lamStar)]

end Witnesses

end LinearProgramming
