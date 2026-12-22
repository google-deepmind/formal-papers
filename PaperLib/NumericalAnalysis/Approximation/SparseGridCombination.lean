module

public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Finsupp.Order

/-!
# Operator-Theoretic Sparse Grids, Combination Technique, and Dimension-Adaptive Expansion

Abstract operator-theoretic theory of hierarchical sparse grid expansions and the generalized
combination technique on downward-closed index sets, in finite dimensions (`Fin d → ℕ`, reusing
`LowerGrid.IsLowerFinset`, `LowerGrid.boxFinset`, and `LowerGrid.combCoeff`) and finitely
supported infinite-dimensional multi-indices (`ℕ →₀ ℕ`), together with Gerstner–Griebel
dimension-adaptive invariants, Seidler–Griebel buffer extension, and benefit–cost optimality.

## Main declarations

* **Finite dimensions (`Fin d → ℕ`)**: `SparseGrid.deltaOp`, `SparseGrid.deltaOp_zero`,
  `SparseGrid.deltaOp_finOne_zero`, `SparseGrid.deltaOp_finOne_succ`,
  `SparseGrid.deltaOp_succ_eq_sub`, `SparseGrid.sparseGridSum`, `SparseGrid.combTechniqueSum`,
  `SparseGrid.isLowerFinset_iff_sub_single`, `SparseGrid.sparseGridSum_eq_combTechniqueSum`,
  `SparseGrid.sum_box_deltaOp_eq`,
  `SparseGrid.exists_sparseGridSum_ne_combTechniqueSum_not_isLowerFinset`.
* **Infinite dimensions (`ℕ →₀ ℕ`)**: `SparseGrid.IsDownwardClosed`,
  `SparseGrid.isDownwardClosed_iff_le`, `SparseGrid.effectiveTruncation`,
  `SparseGrid.eq_zero_of_effectiveTruncation_le`, `SparseGrid.infDeltaOp`,
  `SparseGrid.infDeltaOp_eq_sum_powerset_of_subset`, `SparseGrid.infDeltaOp_eq_zero_of_indep_coord`,
  `SparseGrid.infCombCoeff`, `SparseGrid.infCombCoeff_eq_of_subset`, `SparseGrid.infSparseGridSum`,
  `SparseGrid.infCombTechniqueSum`, `SparseGrid.infSparseGridSum_eq_infCombTechniqueSum`,
  `SparseGrid.norm_infCombTechniqueSum_sub_le`, `SparseGrid.norm_sub_infCombTechniqueSum_le_tsum`.
* **Adaptive expansion & benefit–cost**: `SparseGrid.IsAdmissiblePartition`,
  `SparseGrid.isAdmissiblePartition_init`,
  `SparseGrid.IsAdmissiblePartition.isDownwardClosed_union`, `SparseGrid.admissibleNeighbors`,
  `SparseGrid.IsAdmissiblePartition.step_preserves`,
  `SparseGrid.IsAdmissiblePartition.insert_single_preserves`, `SparseGrid.totalWork`,
  `SparseGrid.globalErrorIndicator`, `SparseGrid.benefitCostRatio`,
  `SparseGrid.exists_max_benefitCostRatio`,
  `SparseGrid.globalErrorIndicator_le_benefitCostRatio_mul_totalWork`,
  `SparseGrid.div_totalWork_le_benefitCostRatio`,
  `SparseGrid.norm_infCombTechniqueSum_union_sub_le_globalErrorIndicator`.

## References

* Uta Seidler, Michael Griebel, *A Dimension-adaptive Combination Technique for Uncertainty
  Quantification*, arXiv:2204.05574 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SparseGrid

/-! ### 1. Finite-Dimensional Difference Operators and Combination Technique -/

section FiniteDim

variable {d : ℕ} {E : Type*} [AddCommGroup E]

/-- Multivariate hierarchical difference operator `Δ_l P` on `Fin d → ℕ`. -/
def deltaOp (P : (Fin d → ℕ) → E) (l : Fin d → ℕ) : E :=
  ∑ z : Fin d → Fin 2, if (∀ i, z i = 1 → 0 < l i) then
    ((-1 : ℤ) ^ (∑ i, (z i : ℕ))) • P (fun i ↦ l i - (z i : ℕ)) else 0

/-- Definitional unfolding of `SparseGrid.deltaOp`. -/
theorem deltaOp_def (P : (Fin d → ℕ) → E) (l : Fin d → ℕ) :
    deltaOp P l = ∑ z : Fin d → Fin 2, if (∀ i, z i = 1 → 0 < l i) then
      ((-1 : ℤ) ^ (∑ i, (z i : ℕ))) • P (fun i ↦ l i - (z i : ℕ)) else 0 := rfl

@[simp, grind =]
theorem deltaOp_zero (P : (Fin d → ℕ) → E) : deltaOp P 0 = P 0 := by
  rw [deltaOp_def, Finset.sum_eq_single (0 : Fin d → Fin 2)]
  · simp; rfl
  · intro z _ hz
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    have hlt := (z i).isLt; have hv : (z i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h i (Fin.ext (by omega))) (Nat.lt_irrefl 0)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp, grind =]
theorem deltaOp_zero_fun (l : Fin d → ℕ) :
    deltaOp (fun _ : Fin d → ℕ ↦ (0 : E)) l = 0 := by simp [deltaOp_def]

/-- Additivity of `SparseGrid.deltaOp` in `P`. -/
theorem deltaOp_add (P Q : (Fin d → ℕ) → E) (l : Fin d → ℕ) :
    deltaOp (P + Q) l = deltaOp P l + deltaOp Q l := by
  simp only [deltaOp_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [smul_add]

/-- Negation equivariance of `SparseGrid.deltaOp`. -/
theorem deltaOp_neg (P : (Fin d → ℕ) → E) (l : Fin d → ℕ) : deltaOp (-P) l = -deltaOp P l := by
  simp only [deltaOp_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Subtraction equivariance of `SparseGrid.deltaOp`. -/
theorem deltaOp_sub (P Q : (Fin d → ℕ) → E) (l : Fin d → ℕ) :
    deltaOp (P - Q) l = deltaOp P l - deltaOp Q l := by
  rw [sub_eq_add_neg, deltaOp_add, deltaOp_neg, sub_eq_add_neg]

/-- One-dimensional base case (`d = 1`, `l = 0`): `deltaOp P 0 = P 0`. -/
theorem deltaOp_finOne_zero (P : (Fin 1 → ℕ) → E) : deltaOp P 0 = P 0 := deltaOp_zero P

/-- One-dimensional successor case (`d = 1`): `deltaOp P (fun _ ↦ n + 1) = P (n + 1) - P n`. -/
theorem deltaOp_finOne_succ (P : (Fin 1 → ℕ) → E) (n : ℕ) :
    deltaOp P (fun _ ↦ n + 1) = P (fun _ ↦ n + 1) - P (fun _ ↦ n) := by
  let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
    { toFun := fun z ↦ z 0, invFun := fun b _ ↦ b,
      left_inv := fun z ↦ funext fun i ↦ by rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
  rw [deltaOp_def, Fintype.sum_equiv e _ (fun b ↦
    ((-1 : ℤ) ^ (b : ℕ)) • P (fun _ ↦ n + 1 - (b : ℕ))) (fun z ↦ ?_), Fin.sum_univ_two]
  · simp [sub_eq_add_neg]
  · simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_one]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h fun _ _ ↦ Nat.succ_pos n)]
    congr 2; ext i; rw [Fin.eq_zero i]

private def fin2SplitEquiv {n : ℕ} (i₀ : Fin (n + 1)) :
    (Fin (n + 1) → Fin 2) ≃ Fin 2 × (Fin n → Fin 2) where
  toFun z := (z i₀, i₀.removeNth z); invFun q := i₀.insertNth q.1 q.2
  left_inv z := by
    ext i; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) i <;> simp [Fin.removeNth]
  right_inv q := by ext <;> simp

private theorem deltaOp_split_coord {n : ℕ} (P : (Fin (n + 1) → ℕ) → E)
    (i₀ : Fin (n + 1)) (l : Fin (n + 1) → ℕ) :
    deltaOp P l = ∑ z' : Fin n → Fin 2, if (∀ j, z' j = 1 → 0 < i₀.removeNth l j) then
      ((-1 : ℤ) ^ (∑ j, (z' j : ℕ))) •
        (P (i₀.insertNth (l i₀) (fun j ↦ i₀.removeNth l j - (z' j : ℕ))) +
          if 0 < l i₀ then -P (i₀.insertNth (l i₀ - 1) (fun j ↦ i₀.removeNth l j - (z' j : ℕ)))
          else 0) else 0 := by
  rw [deltaOp_def, Fintype.sum_equiv (fin2SplitEquiv i₀) _ (fun q ↦
    if ((q.1 = 1 → 0 < l i₀) ∧ ∀ j, q.2 j = 1 → 0 < i₀.removeNth l j) then
      ((-1 : ℤ) ^ ((q.1 : ℕ) + ∑ j, (q.2 j : ℕ))) •
        P (i₀.insertNth (l i₀ - (q.1 : ℕ)) (fun j ↦ i₀.removeNth l j - (q.2 j : ℕ)))
    else 0) (fun z ↦ ?_), Fintype.sum_prod_type_right]
  · refine Finset.sum_congr rfl fun z' _ ↦ ?_
    by_cases hz' : ∀ j, z' j = 1 → 0 < i₀.removeNth l j
    · rw [Fin.sum_univ_two]; dsimp only
      by_cases hl : 0 < l i₀ <;> simp_all [pow_add, smul_add]
    · simp [hz']
  · have hcond : (∀ i, z i = 1 → 0 < l i) ↔ ((fin2SplitEquiv i₀ z).1 = 1 → 0 < l i₀) ∧
        ∀ j, (fin2SplitEquiv i₀ z).2 j = 1 → 0 < i₀.removeNth l j := by
      rw [Fin.forall_iff_succAbove i₀]; simp [fin2SplitEquiv, Fin.removeNth]
    have hsum : ∑ i : Fin (n + 1), (z i : ℕ) = ((fin2SplitEquiv i₀ z).1 : ℕ) +
        ∑ j : Fin n, ((fin2SplitEquiv i₀ z).2 j : ℕ) := by
      rw [Fin.sum_univ_succAbove _ i₀]; simp [fin2SplitEquiv, Fin.removeNth]
    have hfun : (fun i ↦ l i - (z i : ℕ)) = i₀.insertNth (l i₀ - ((fin2SplitEquiv i₀ z).1 : ℕ))
        (fun j ↦ i₀.removeNth l j - ((fin2SplitEquiv i₀ z).2 j : ℕ)) := by
      ext i; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) i <;>
        simp [fin2SplitEquiv, Fin.removeNth]
    rw [if_congr hcond rfl rfl, hsum, hfun]

/-- Coordinatewise difference factorization: splitting off `i₀` with `0 < l i₀` expresses `Δ_l P`
as `Δ_{i₀.removeNth l} (P_{l_{i₀}} - P_{l_{i₀}-1})`. -/
theorem deltaOp_succ_eq_sub {n : ℕ} (P : (Fin (n + 1) → ℕ) → E)
    (i₀ : Fin (n + 1)) (l : Fin (n + 1) → ℕ) (hl : 0 < l i₀) :
    deltaOp P l = deltaOp (fun m ↦ P (i₀.insertNth (l i₀) m) - P (i₀.insertNth (l i₀ - 1) m))
        (i₀.removeNth l) := by
  rw [deltaOp_split_coord P i₀ l, deltaOp_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [hl, sub_eq_add_neg]

/-- Coordinatewise restriction at level zero along coordinate `i₀`. -/
theorem deltaOp_eq_of_coord_zero {n : ℕ} (P : (Fin (n + 1) → ℕ) → E)
    (i₀ : Fin (n + 1)) (l : Fin (n + 1) → ℕ) (hl : l i₀ = 0) :
    deltaOp P l = deltaOp (fun m ↦ P (i₀.insertNth 0 m)) (i₀.removeNth l) := by
  rw [deltaOp_split_coord P i₀ l, deltaOp_def, hl]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Hierarchical sparse-grid sum `∑_{l ∈ I} Δ_l P` over `I : Finset (Fin d → ℕ)`. -/
def sparseGridSum (P : (Fin d → ℕ) → E) (I : Finset (Fin d → ℕ)) : E := ∑ l ∈ I, deltaOp P l

/-- Definitional unfolding of `SparseGrid.sparseGridSum`. -/
theorem sparseGridSum_def (P : (Fin d → ℕ) → E) (I : Finset (Fin d → ℕ)) :
    sparseGridSum P I = ∑ l ∈ I, deltaOp P l := rfl

@[simp, grind =]
theorem sparseGridSum_empty (P : (Fin d → ℕ) → E) :
    sparseGridSum P ∅ = 0 := by simp [sparseGridSum_def]

/-- Combination technique sum `∑_{l ∈ I} c_I(l) • P(l)` using `LowerGrid.combCoeff`. -/
def combTechniqueSum (P : (Fin d → ℕ) → E) (I : Finset (Fin d → ℕ)) : E :=
  ∑ l ∈ I, LowerGrid.combCoeff I l • P l

/-- Definitional unfolding of `SparseGrid.combTechniqueSum`. -/
theorem combTechniqueSum_def (P : (Fin d → ℕ) → E) (I : Finset (Fin d → ℕ)) :
    combTechniqueSum P I = ∑ l ∈ I, LowerGrid.combCoeff I l • P l := rfl

@[simp, grind =]
theorem combTechniqueSum_empty (P : (Fin d → ℕ) → E) :
    combTechniqueSum P ∅ = 0 := by simp [combTechniqueSum_def]

/-- Unit-vector characterization of finite lower sets in `Fin d → ℕ`. -/
theorem isLowerFinset_iff_sub_single (I : Finset (Fin d → ℕ)) :
    LowerGrid.IsLowerFinset I ↔
      ∀ l ∈ I, ∀ j : Fin d, 0 < l j → Function.update l j (l j - 1) ∈ I := by
  rw [LowerGrid.isLowerFinset_iff]
  refine ⟨fun h l hl j _ ↦ h l hl _ fun i ↦ ?_, fun hstep ν hν μ hμ ↦ ?_⟩
  · by_cases hi : i = j <;> simp [hi]
  · refine Nat.strongRecOn (motive := fun n ↦
        ∀ l ∈ I, ∀ m : Fin d → ℕ, m ≤ l → (∑ i : Fin d, (l i - m i)) = n → m ∈ I)
      (∑ i : Fin d, (ν i - μ i)) (fun n ih l hl m hm hsum ↦ ?_) ν hν μ hμ rfl
    by_cases heq : m = l
    · exact heq ▸ hl
    · obtain ⟨j, hj⟩ : ∃ j : Fin d, m j < l j := by
        by_contra hall; push Not at hall; exact heq (funext fun i ↦ Nat.le_antisymm (hm i) (hall i))
      let l' := Function.update l j (l j - 1)
      have hm' : m ≤ l' := fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp only [l', Function.update_self]; omega
        · simp only [l', Function.update_of_ne hi]; exact hm i
      have hlt : ∑ i : Fin d, (l' i - m i) < n := hsum ▸ Finset.sum_lt_sum (fun i _ ↦ by
        by_cases hi : i = j
        · subst hi; simp only [l', Function.update_self]; omega
        · simp only [l', Function.update_of_ne hi, le_rfl])
        ⟨j, Finset.mem_univ j, by simp only [l', Function.update_self]; omega⟩
      exact ih _ hlt l' (hstep l hl j (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)) m hm' rfl

/-- **Generalized combination technique identity**: for every finite lower index set `I` in
`Fin d → ℕ`, `sparseGridSum P I = combTechniqueSum P I`. -/
theorem sparseGridSum_eq_combTechniqueSum (P : (Fin d → ℕ) → E)
    {I : Finset (Fin d → ℕ)} (hI : LowerGrid.IsLowerFinset I) :
    sparseGridSum P I = combTechniqueSum P I := by
  rw [sparseGridSum_def]; simp_rw [deltaOp_def]; rw [Finset.sum_comm]
  have hle_of : ∀ (z : Fin d → Fin 2) (l : Fin d → ℕ),
      (∀ i, z i = 1 → 0 < l i) → ∀ i, (z i : ℕ) ≤ l i := fun z l h i ↦ by
    have hlt := (z i).isLt
    by_cases h1 : z i = 1
    · have hv := congrArg Fin.val h1; have hi := h i h1; omega
    · omega
  have hshift : ∀ z : Fin d → Fin 2, (∑ l ∈ I, if (∀ i, z i = 1 → 0 < l i) then
        ((-1 : ℤ) ^ (∑ i, (z i : ℕ))) • P (fun i ↦ l i - (z i : ℕ)) else 0) =
      ∑ m ∈ I, if (fun i ↦ m i + (z i : ℕ)) ∈ I then
        ((-1 : ℤ) ^ (∑ i, (z i : ℕ))) • P m else 0 := fun z ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun l i ↦ l i - (z i : ℕ)) (fun m i ↦ m i + (z i : ℕ))
      (fun l hl ↦ ?_) (fun m hm ↦ ?_)
      (fun l hl ↦ funext fun i ↦ Nat.sub_add_cancel (hle_of z l (Finset.mem_filter.mp hl).2 i))
      (fun _ _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ _) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hl ⊢
      exact ⟨hI.mem_of_le hl.1 fun _ ↦ Nat.sub_le _ _,
        by simpa [funext fun i ↦ Nat.sub_add_cancel (hle_of z l hl.2 i)] using hl.1⟩
    · rw [Finset.mem_filter] at hm ⊢
      exact ⟨hm.2, fun i hi ↦ by dsimp only; have hv := congrArg Fin.val hi; omega⟩
  simp_rw [hshift]; rw [Finset.sum_comm, combTechniqueSum_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LowerGrid.combCoeff_def, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- **Telescoping full-grid reconstruction**: summing `deltaOp P` over
`LowerGrid.boxFinset (fun i ↦ L i + 1)` recovers `P L`. -/
theorem sum_box_deltaOp_eq (P : (Fin d → ℕ) → E) (L : Fin d → ℕ) :
    ∑ l ∈ LowerGrid.boxFinset (fun i ↦ L i + 1), deltaOp P l = P L := by
  change sparseGridSum P (LowerGrid.boxFinset (fun i ↦ L i + 1)) = P L
  rw [sparseGridSum_eq_combTechniqueSum P (LowerGrid.isLowerFinset_boxFinset _),
    combTechniqueSum_def]
  simp_rw [LowerGrid.combCoeff_boxFinset]
  rw [Finset.sum_eq_single L]
  · simp
  · intro m _ hne
    rw [ite_eq_right_iff.mpr fun hall ↦ absurd (funext fun i ↦ Nat.succ_inj.mp (hall i)) hne,
      zero_smul]
  · exact fun hnot ↦ absurd (LowerGrid.mem_boxFinset.mpr fun i ↦ Nat.lt_succ_self (L i)) hnot

/-- Sharpness witness showing downward closure is necessary for the combination identity. -/
theorem exists_sparseGridSum_ne_combTechniqueSum_not_isLowerFinset :
    ∃ (I : Finset (Fin 1 → ℕ)) (P : (Fin 1 → ℕ) → ℤ),
      I = {fun _ ↦ 1} ∧ P 0 = 1 ∧ P (fun _ ↦ 1) = 1 ∧ ¬ LowerGrid.IsLowerFinset I ∧
      sparseGridSum P I = 0 ∧ combTechniqueSum P I = 1 ∧
      sparseGridSum P I ≠ combTechniqueSum P I := by
  let I : Finset (Fin 1 → ℕ) := {fun _ ↦ 1}; let P : (Fin 1 → ℕ) → ℤ := fun _ ↦ 1
  have hsg : sparseGridSum P I = 0 := by
    rw [sparseGridSum_def, Finset.sum_singleton, deltaOp_finOne_succ P 0]; simp [P]
  have hct : combTechniqueSum P I = 1 := by
    rw [combTechniqueSum_def, Finset.sum_singleton, LowerGrid.combCoeff_def,
      Finset.sum_eq_single (0 : Fin 1 → Fin 2)]
    · simp [I, P]
    · intro ε _ hε
      have hne : (fun i : Fin 1 ↦ 1 + (ε i : ℕ)) ∉ I := by
        rw [Finset.mem_singleton]; intro heq; apply hε; ext i; obtain rfl : i = 0 := Fin.eq_zero i
        have hi : 1 + ((ε 0 : Fin 2) : ℕ) = 1 := congr_fun heq 0
        have hlt := (ε 0).isLt; simp only [Pi.zero_apply, Fin.val_zero]; omega
      simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  exact ⟨I, P, rfl, rfl, rfl, LowerGrid.not_isLowerFinset_singleton_one le_rfl, hsg, hct, by omega⟩

end FiniteDim

/-! ### 2. Finitely Supported Infinite-Dimensional Multi-Indices (`ℕ →₀ ℕ`) -/

section InfiniteDim

/-- Downward closure of `I : Finset (ℕ →₀ ℕ)` under coordinatewise unit decrements. -/
def IsDownwardClosed (I : Finset (ℕ →₀ ℕ)) : Prop :=
  ∀ l ∈ I, ∀ k : ℕ, 0 < l k → l - Finsupp.single k 1 ∈ I

/-- Definitional unfolding of `SparseGrid.IsDownwardClosed`. -/
theorem isDownwardClosed_def (I : Finset (ℕ →₀ ℕ)) :
    IsDownwardClosed I ↔ ∀ l ∈ I, ∀ k : ℕ, 0 < l k → l - Finsupp.single k 1 ∈ I := by rfl

/-- Characterization of `SparseGrid.IsDownwardClosed` via the coordinatewise partial order `≤`. -/
theorem isDownwardClosed_iff_le (I : Finset (ℕ →₀ ℕ)) :
    IsDownwardClosed I ↔ ∀ l ∈ I, ∀ m : ℕ →₀ ℕ, m ≤ l → m ∈ I := by
  rw [isDownwardClosed_def]
  refine ⟨fun hstep l hl m hm ↦ ?_, fun h l hl k _ ↦ h l hl _ tsub_le_self⟩
  refine Nat.strongRecOn (motive := fun n ↦
      ∀ l ∈ I, ∀ m : ℕ →₀ ℕ, m ≤ l → (∑ k ∈ l.support, (l k - m k)) = n → m ∈ I)
    (∑ k ∈ l.support, (l k - m k)) (fun n ih l hl m hm hsum ↦ ?_) l hl m hm rfl
  by_cases heq : m = l
  · exact heq ▸ hl
  · obtain ⟨k₀, hk₀_lt⟩ : ∃ k : ℕ, m k < l k := by
      by_contra hall; push Not at hall
      exact heq (Finsupp.ext fun k ↦ Nat.le_antisymm (hm k) (hall k))
    have hk₀_supp : k₀ ∈ l.support :=
      Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk₀_lt))
    let l' := l - Finsupp.single k₀ 1
    have hm' : m ≤ l' := fun j ↦ by
      by_cases hj : j = k₀
      · subst hj; simp only [l', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [l', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, Nat.sub_zero]; exact hm j
    have hlt : ∑ k ∈ l'.support, (l' k - m k) < n := hsum ▸ lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset Finsupp.support_tsub)
      (Finset.sum_lt_sum (fun k _ ↦ by
        by_cases hk : k = k₀
        · subst hk; simp only [l', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [l', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hk, Nat.sub_zero, le_rfl])
        ⟨k₀, hk₀_supp, by simp only [l', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega⟩)
    exact ih _ hlt l' (hstep l hl k₀ (Nat.lt_of_le_of_lt (Nat.zero_le _) hk₀_lt)) m hm' rfl

/-- Membership downward-closure projection for `SparseGrid.IsDownwardClosed`. -/
theorem IsDownwardClosed.mem_of_le {I : Finset (ℕ →₀ ℕ)} (hI : IsDownwardClosed I)
    {l m : ℕ →₀ ℕ} (hl : l ∈ I) (hm : m ≤ l) : m ∈ I := (isDownwardClosed_iff_le I).mp hI l hl m hm

/-- Every nonempty downward-closed finset contains `0`. -/
theorem IsDownwardClosed.zero_mem_of_nonempty {I : Finset (ℕ →₀ ℕ)} (hI : IsDownwardClosed I)
    (hne : I.Nonempty) : (0 : ℕ →₀ ℕ) ∈ I := let ⟨_, hl⟩ := hne; hI.mem_of_le hl bot_le

@[simp]
theorem isDownwardClosed_empty : IsDownwardClosed (∅ : Finset (ℕ →₀ ℕ)) :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

@[simp]
theorem isDownwardClosed_singleton_zero : IsDownwardClosed ({0} : Finset (ℕ →₀ ℕ)) :=
  fun l hl k hk ↦ by obtain rfl := Finset.mem_singleton.mp hl; simp at hk

/-- Effective truncation dimension of `l : ℕ →₀ ℕ`: `max(supp(l)) + 1` if `l ≠ 0`, else `0`. -/
def effectiveTruncation (l : ℕ →₀ ℕ) : ℕ :=
  if h : l.support.Nonempty then l.support.max' h + 1 else 0

/-- Definitional unfolding of `SparseGrid.effectiveTruncation`. -/
theorem effectiveTruncation_def (l : ℕ →₀ ℕ) :
    effectiveTruncation l = if h : l.support.Nonempty then l.support.max' h + 1 else 0 := rfl

@[simp, grind =]
theorem effectiveTruncation_zero :
    effectiveTruncation (0 : ℕ →₀ ℕ) = 0 := by simp [effectiveTruncation_def]

/-- Every index in `l.support` is strictly below `effectiveTruncation l`. -/
theorem lt_effectiveTruncation_of_mem_support {l : ℕ →₀ ℕ} {k : ℕ} (hk : k ∈ l.support) :
    k < effectiveTruncation l := by
  have hne : l.support.Nonempty := ⟨k, hk⟩
  simp only [effectiveTruncation_def, hne, ↓reduceDIte]
  exact Nat.lt_succ_of_le (Finset.le_max' l.support k hk)

/-- Coordinates at or above `effectiveTruncation l` vanish. -/
theorem eq_zero_of_effectiveTruncation_le {l : ℕ →₀ ℕ} {k : ℕ}
    (hk : effectiveTruncation l ≤ k) : l k = 0 := by
  by_contra hne; have := lt_effectiveTruncation_of_mem_support (Finsupp.mem_support_iff.mpr hne)
  omega

/-- A nonzero multi-index `l ≠ 0` has strictly positive effective truncation dimension. -/
theorem effectiveTruncation_pos_of_ne_zero {l : ℕ →₀ ℕ} (hl : l ≠ 0) :
    0 < effectiveTruncation l := by
  have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl
  simp only [effectiveTruncation_def, hne, ↓reduceDIte]; exact Nat.succ_pos _

private lemma sum_single_one_apply (z : Finset ℕ) (j : ℕ) :
    (∑ k ∈ z, Finsupp.single k (1 : ℕ)) j = if j ∈ z then 1 else 0 := by
  induction z using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih]
    by_cases hja : j = a <;> [subst hja; skip] <;> simp_all

section InfOps

variable {E : Type*} [AddCommGroup E]

/-- Infinite-dimensional hierarchical difference operator `Δ_l P` over `l.support`. -/
noncomputable def infDeltaOp (P : (ℕ →₀ ℕ) → E) (l : ℕ →₀ ℕ) : E :=
  ∑ z ∈ l.support.powerset, (-1 : ℤ) ^ z.card • P (l - ∑ k ∈ z, Finsupp.single k 1)

/-- Definitional unfolding of `SparseGrid.infDeltaOp`. -/
theorem infDeltaOp_def (P : (ℕ →₀ ℕ) → E) (l : ℕ →₀ ℕ) :
    infDeltaOp P l = ∑ z ∈ l.support.powerset,
      (-1 : ℤ) ^ z.card • P (l - ∑ k ∈ z, Finsupp.single k 1) := rfl

@[simp, grind =]
theorem infDeltaOp_zero (P : (ℕ →₀ ℕ) → E) : infDeltaOp P 0 = P 0 := by simp [infDeltaOp_def]

@[simp, grind =]
theorem infDeltaOp_zero_fun (l : ℕ →₀ ℕ) :
    infDeltaOp (fun _ : ℕ →₀ ℕ ↦ (0 : E)) l = 0 := by simp [infDeltaOp_def]

/-- Support-envelope independence of `infDeltaOp` over any finite envelope `S ⊇ l.support`. -/
theorem infDeltaOp_eq_sum_powerset_of_subset (P : (ℕ →₀ ℕ) → E) {l : ℕ →₀ ℕ}
    {S : Finset ℕ} (hS : l.support ⊆ S) :
    infDeltaOp P l = ∑ z ∈ S.powerset, if (∀ k ∈ z, 0 < l k) then
      (-1 : ℤ) ^ z.card • P (l - ∑ k ∈ z, Finsupp.single k 1) else 0 := by
  calc infDeltaOp P l
      = ∑ z ∈ l.support.powerset, if (∀ k ∈ z, 0 < l k) then
          (-1 : ℤ) ^ z.card • P (l - ∑ k ∈ z, Finsupp.single k 1) else 0 := by
        rw [infDeltaOp_def]
        exact Finset.sum_congr rfl fun z hz ↦ (ite_eq_left_iff.mpr fun hnot ↦ absurd (fun k hk ↦
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_powerset.mp hz hk))) hnot).symm
    _ = _ := Finset.sum_subset (Finset.powerset_mono.mpr hS) fun z _ hz_not ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_powerset.mpr fun k hk ↦
          Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (h k hk))) hz_not

/-- Zero-coordinate cancellation: if `0 < l m` and `P` is invariant under unit decrement in
coordinate `m` along backward neighbors `l' ≤ l` with `l' m = l m`, then `infDeltaOp P l = 0`. -/
theorem infDeltaOp_eq_zero_of_indep_coord (P : (ℕ →₀ ℕ) → E) {l : ℕ →₀ ℕ} {m : ℕ}
    (hm : 0 < l m) (hP : ∀ l' ≤ l, l' m = l m → P (l' - Finsupp.single m 1) = P l') :
    infDeltaOp P l = 0 := by
  have hm_supp : m ∈ l.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hm)
  let s := l.support.erase m; have hm_not : m ∉ s := Finset.notMem_erase m l.support
  have hpow : l.support.powerset = s.powerset ∪ s.powerset.image (insert m) := by
    rw [← Finset.insert_erase hm_supp, Finset.powerset_insert]
  have hdisj : Disjoint s.powerset (s.powerset.image (insert m)) := by
    rw [Finset.disjoint_left]; intro z hz hzim
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hzim
    exact hm_not (Finset.mem_powerset.mp hz (Finset.mem_insert_self m w))
  have hinj : Set.InjOn (insert m) (s.powerset : Set (Finset ℕ)) := fun a ha b hb heq ↦ by
    have ha' : m ∉ a := fun h ↦ hm_not (Finset.mem_powerset.mp ha h)
    have hb' : m ∉ b := fun h ↦ hm_not (Finset.mem_powerset.mp hb h)
    simpa [Finset.erase_insert ha', Finset.erase_insert hb'] using congrArg (·.erase m) heq
  rw [infDeltaOp_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hm_z : m ∉ z := fun h ↦ hm_not (Finset.mem_powerset.mp hz h)
  let l' := l - ∑ k ∈ z, Finsupp.single k (1 : ℕ)
  have hl'_m : l' m = l m := by
    rw [Finsupp.tsub_apply, sum_single_one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm_z,
      Nat.sub_zero]
  have hsub_eq : l - ∑ k ∈ insert m z, Finsupp.single k 1 = l' - Finsupp.single m 1 := by
    rw [Finset.sum_insert hm_z]; ext j; simp only [l', Finsupp.tsub_apply, add_apply]; omega
  rw [Finset.card_insert_of_notMem hm_z, pow_succ, hsub_eq, hP l' tsub_le_self hl'_m]
  simp [l', mul_neg, mul_one, neg_smul]

/-- Infinite-dimensional combination coefficient of `I : Finset (ℕ →₀ ℕ)` at `l : ℕ →₀ ℕ`. -/
noncomputable def infCombCoeff (I : Finset (ℕ →₀ ℕ)) (l : ℕ →₀ ℕ) : ℤ :=
  ∑ z ∈ (I.biUnion Finsupp.support).powerset,
    if l + ∑ k ∈ z, Finsupp.single k 1 ∈ I then (-1 : ℤ) ^ z.card else 0

/-- Definitional unfolding of `SparseGrid.infCombCoeff`. -/
theorem infCombCoeff_def (I : Finset (ℕ →₀ ℕ)) (l : ℕ →₀ ℕ) :
    infCombCoeff I l = ∑ z ∈ (I.biUnion Finsupp.support).powerset,
      if l + ∑ k ∈ z, Finsupp.single k 1 ∈ I then (-1 : ℤ) ^ z.card else 0 := rfl

/-- Envelope independence of `infCombCoeff` for any `S' ⊇ I.biUnion Finsupp.support`. -/
theorem infCombCoeff_eq_of_subset (I : Finset (ℕ →₀ ℕ)) (l : ℕ →₀ ℕ) {S' : Finset ℕ}
    (hS' : I.biUnion Finsupp.support ⊆ S') :
    infCombCoeff I l = ∑ z ∈ S'.powerset,
      if l + ∑ k ∈ z, Finsupp.single k 1 ∈ I then (-1 : ℤ) ^ z.card else 0 := by
  rw [infCombCoeff_def]
  refine Finset.sum_subset (Finset.powerset_mono.mpr hS') fun z _ hz_not ↦ ?_
  have hnot : l + ∑ k ∈ z, Finsupp.single k 1 ∉ I := fun hmem ↦ hz_not <|
    Finset.mem_powerset.mpr fun k hk ↦ Finset.mem_biUnion.mpr ⟨_, hmem, by
      rw [Finsupp.mem_support_iff, add_apply, sum_single_one_apply]; simp [hk]⟩
  simp [hnot]

/-- For a downward-closed finset `I`, `infCombCoeff I l` vanishes whenever `l ∉ I`. -/
theorem infCombCoeff_eq_zero_of_not_mem {I : Finset (ℕ →₀ ℕ)} (hI : IsDownwardClosed I)
    {l : ℕ →₀ ℕ} (hl : l ∉ I) : infCombCoeff I l = 0 := by
  rw [infCombCoeff_def]
  exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun hmem ↦
    absurd (hI.mem_of_le hmem le_self_add) hl

/-- Infinite-dimensional sparse-grid hierarchical sum `∑_{l ∈ I} infDeltaOp P l`. -/
noncomputable def infSparseGridSum (P : (ℕ →₀ ℕ) → E) (I : Finset (ℕ →₀ ℕ)) : E :=
  ∑ l ∈ I, infDeltaOp P l

/-- Definitional unfolding of `SparseGrid.infSparseGridSum`. -/
theorem infSparseGridSum_def (P : (ℕ →₀ ℕ) → E) (I : Finset (ℕ →₀ ℕ)) :
    infSparseGridSum P I = ∑ l ∈ I, infDeltaOp P l := rfl

@[simp, grind =]
theorem infSparseGridSum_empty (P : (ℕ →₀ ℕ) → E) :
    infSparseGridSum P ∅ = 0 := by simp [infSparseGridSum_def]

/-- Infinite-dimensional combination technique sum `∑_{l ∈ I} infCombCoeff I l • P l`. -/
noncomputable def infCombTechniqueSum (P : (ℕ →₀ ℕ) → E) (I : Finset (ℕ →₀ ℕ)) : E :=
  ∑ l ∈ I, infCombCoeff I l • P l

/-- Definitional unfolding of `SparseGrid.infCombTechniqueSum`. -/
theorem infCombTechniqueSum_def (P : (ℕ →₀ ℕ) → E) (I : Finset (ℕ →₀ ℕ)) :
    infCombTechniqueSum P I = ∑ l ∈ I, infCombCoeff I l • P l := rfl

@[simp, grind =]
theorem infCombTechniqueSum_empty (P : (ℕ →₀ ℕ) → E) :
    infCombTechniqueSum P ∅ = 0 := by simp [infCombTechniqueSum_def]

/-- **Infinite-dimensional combination technique identity**: for every downward-closed finite
index set `I : Finset (ℕ →₀ ℕ)`, `infSparseGridSum P I = infCombTechniqueSum P I`. -/
theorem infSparseGridSum_eq_infCombTechniqueSum (P : (ℕ →₀ ℕ) → E)
    {I : Finset (ℕ →₀ ℕ)} (hI : IsDownwardClosed I) :
    infSparseGridSum P I = infCombTechniqueSum P I := by
  let S := I.biUnion Finsupp.support; rw [infSparseGridSum_def]
  have hexp : ∀ l ∈ I, infDeltaOp P l = ∑ z ∈ S.powerset, if (∀ k ∈ z, 0 < l k) then
      (-1 : ℤ) ^ z.card • P (l - ∑ k ∈ z, Finsupp.single k 1) else 0 := fun l hl ↦
    infDeltaOp_eq_sum_powerset_of_subset P (Finset.subset_biUnion_of_mem Finsupp.support hl)
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hshift : ∀ z ∈ S.powerset, (∑ l ∈ I, if (∀ k ∈ z, 0 < l k) then
        (-1 : ℤ) ^ z.card • P (l - ∑ k ∈ z, Finsupp.single k 1) else 0) =
      ∑ m ∈ I, if m + ∑ k ∈ z, Finsupp.single k 1 ∈ I then
        (-1 : ℤ) ^ z.card • P m else 0 := fun z _ ↦ by
    let ez : ℕ →₀ ℕ := ∑ k ∈ z, Finsupp.single k 1
    have hadd : ∀ l : ℕ →₀ ℕ, (∀ k ∈ z, 0 < l k) → (l - ez) + ez = l := fun l hl ↦ by
      ext j; rw [add_apply, Finsupp.tsub_apply, sum_single_one_apply]
      split_ifs with hj <;> [exact Nat.sub_add_cancel (hl j hj); rfl]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun l ↦ l - ez) (fun m ↦ m + ez) (fun l hl ↦ ?_) (fun m hm ↦ ?_)
      (fun l hl ↦ hadd l (Finset.mem_filter.mp hl).2) (fun m _ ↦ add_tsub_cancel_right m ez)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hl ⊢; refine ⟨hI.mem_of_le hl.1 tsub_le_self, ?_⟩
      change (l - ez) + ez ∈ I; rw [hadd l hl.2]; exact hl.1
    · rw [Finset.mem_filter] at hm ⊢; refine ⟨hm.2, fun k hk ↦ ?_⟩
      rw [add_apply, sum_single_one_apply]; simp [hk]
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm, infCombTechniqueSum_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [infCombCoeff_def, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

end InfOps

section ErrorBounds

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Reliable finite-difference error bound for downward-closed finite sets `I ⊆ J`. -/
theorem norm_infCombTechniqueSum_sub_le (P : (ℕ →₀ ℕ) → E)
    {I J : Finset (ℕ →₀ ℕ)} (hI : IsDownwardClosed I) (hJ : IsDownwardClosed J)
    (hIJ : I ⊆ J) :
    ‖infCombTechniqueSum P J - infCombTechniqueSum P I‖ ≤ ∑ l ∈ J \ I, ‖infDeltaOp P l‖ := by
  rw [← infSparseGridSum_eq_infCombTechniqueSum P hJ,
    ← infSparseGridSum_eq_infCombTechniqueSum P hI,
    infSparseGridSum_def, infSparseGridSum_def, ← Finset.sum_sdiff_eq_sub hIJ]
  exact norm_sum_le _ _

/-- Reliable global tail error bound for `HasSum (infDeltaOp P) u` and summable norms. -/
theorem norm_sub_infCombTechniqueSum_le_tsum (P : (ℕ →₀ ℕ) → E) {u : E}
    (hsum : HasSum (fun l : ℕ →₀ ℕ ↦ infDeltaOp P l) u)
    (hsummable : Summable (fun l : ℕ →₀ ℕ ↦ ‖infDeltaOp P l‖))
    {I : Finset (ℕ →₀ ℕ)} (hI : IsDownwardClosed I) :
    ‖u - infCombTechniqueSum P I‖ ≤ ∑' l : {l : ℕ →₀ ℕ // l ∉ I}, ‖infDeltaOp P l‖ := by
  rw [← infSparseGridSum_eq_infCombTechniqueSum P hI, infSparseGridSum_def]
  exact ((I.hasSum_iff_compl).mp hsum).norm_le_of_bounded
    ((I.summable_compl_iff).mpr hsummable).hasSum fun _ ↦ le_rfl

end ErrorBounds

end InfiniteDim

/-! ### 3. Admissible Index-Set Expansion (Gerstner–Griebel & Buffer Extension) -/

section AdaptivePartition

/-- Gerstner–Griebel admissible partition invariant on `(O, A)`. -/
def IsAdmissiblePartition (O A : Finset (ℕ →₀ ℕ)) : Prop :=
  Disjoint O A ∧ IsDownwardClosed O ∧ ∀ l ∈ A, ∀ k : ℕ, 0 < l k → l - Finsupp.single k 1 ∈ O

/-- Definitional unfolding of `SparseGrid.IsAdmissiblePartition`. -/
theorem isAdmissiblePartition_def (O A : Finset (ℕ →₀ ℕ)) :
    IsAdmissiblePartition O A ↔ Disjoint O A ∧ IsDownwardClosed O ∧
      ∀ l ∈ A, ∀ k : ℕ, 0 < l k → l - Finsupp.single k 1 ∈ O := by rfl

/-- Disjointness of old and active index sets in an admissible partition. -/
theorem IsAdmissiblePartition.disjoint {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) : Disjoint O A := h.1

/-- Downward closure of `O` in an admissible partition. -/
theorem IsAdmissiblePartition.isDownwardClosed {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) : IsDownwardClosed O := h.2.1

/-- Backward-neighbor containment of active indices in `O`. -/
theorem IsAdmissiblePartition.backward_mem {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) {l : ℕ →₀ ℕ} (hl : l ∈ A) {k : ℕ} (hk : 0 < l k) :
    l - Finsupp.single k 1 ∈ O := h.2.2 l hl k hk

/-- Initial Gerstner–Griebel admissible partition `(∅, {0})`. -/
theorem isAdmissiblePartition_init : IsAdmissiblePartition ∅ {0} := by
  refine ⟨Finset.disjoint_empty_left _, isDownwardClosed_empty, fun l hl k hk ↦ ?_⟩
  obtain rfl := Finset.mem_singleton.mp hl; simp at hk

/-- In any admissible partition `(O, A)`, the combined index set `O ∪ A` is downward closed. -/
theorem IsAdmissiblePartition.isDownwardClosed_union {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) : IsDownwardClosed (O ∪ A) := fun l hl k hk ↦ by
  rcases Finset.mem_union.mp hl with hlO | hlA
  · exact Finset.mem_union_left A (h.isDownwardClosed l hlO k hk)
  · exact Finset.mem_union_left A (h.backward_mem hlA hk)

/-- Forward neighbors `j + Finsupp.single k 1` (`k ∈ S`) whose backward neighbors lie in `O'`. -/
noncomputable def admissibleNeighbors (O' : Finset (ℕ →₀ ℕ)) (j : ℕ →₀ ℕ) (S : Finset ℕ) :
    Finset (ℕ →₀ ℕ) :=
  (S.image fun k ↦ j + Finsupp.single k 1).filter fun m ↦
    ∀ r ∈ m.support, m - Finsupp.single r 1 ∈ O'

/-- Definitional unfolding of `SparseGrid.admissibleNeighbors`. -/
theorem admissibleNeighbors_def (O' : Finset (ℕ →₀ ℕ)) (j : ℕ →₀ ℕ) (S : Finset ℕ) :
    admissibleNeighbors O' j S = (S.image fun k ↦ j + Finsupp.single k 1).filter fun m ↦
      ∀ r ∈ m.support, m - Finsupp.single r 1 ∈ O' := rfl

@[simp, grind =]
theorem mem_admissibleNeighbors {O' : Finset (ℕ →₀ ℕ)} {j : ℕ →₀ ℕ} {S : Finset ℕ}
    {m : ℕ →₀ ℕ} :
    m ∈ admissibleNeighbors O' j S ↔ (∃ k ∈ S, j + Finsupp.single k 1 = m) ∧
      ∀ r : ℕ, 0 < m r → m - Finsupp.single r 1 ∈ O' := by
  rw [admissibleNeighbors_def, Finset.mem_filter, Finset.mem_image]
  exact and_congr_right fun _ ↦
    ⟨fun h r hr ↦ h r (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hr)),
     fun h r hr ↦ h r (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))⟩

/-- **Gerstner–Griebel step invariant**: moving `j ∈ A` into `O' = insert j O` and inserting
`admissibleNeighbors O' j S` into `A' = A.erase j ∪ admissibleNeighbors O' j S` preserves
`IsAdmissiblePartition`, strictly increases `O.card`, and satisfies `O ∪ A ⊆ O' ∪ A'`. -/
theorem IsAdmissiblePartition.step_preserves {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) {j : ℕ →₀ ℕ} (hj : j ∈ A) (S : Finset ℕ) :
    IsAdmissiblePartition (insert j O) (A.erase j ∪ admissibleNeighbors (insert j O) j S) ∧
      O.card < (insert j O).card ∧
      O ∪ A ⊆ insert j O ∪ (A.erase j ∪ admissibleNeighbors (insert j O) j S) := by
  have hj_not_O : j ∉ O := Finset.disjoint_right.mp h.disjoint hj
  have hO'_dc : IsDownwardClosed (insert j O) := fun l hl k hk ↦ by
    rcases Finset.mem_insert.mp hl with rfl | hlO
    · exact Finset.mem_insert_of_mem (h.backward_mem hj hk)
    · exact Finset.mem_insert_of_mem (h.isDownwardClosed l hlO k hk)
  have hdisj : Disjoint (insert j O) (A.erase j ∪ admissibleNeighbors (insert j O) j S) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_insert_left.mpr
      ⟨Finset.notMem_erase j A, h.disjoint.mono_right (Finset.erase_subset j A)⟩, ?_⟩
    rw [Finset.disjoint_right]; intro m hmN hmO'
    obtain ⟨⟨k, _, rfl⟩, _⟩ := mem_admissibleNeighbors.mp hmN
    have hne : j + Finsupp.single k (1 : ℕ) ≠ j := fun heq ↦ by
      have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f k) heq
      simp only [add_apply, Finsupp.single_eq_same] at hk; omega
    have hmO : j + Finsupp.single k (1 : ℕ) ∈ O := (Finset.mem_insert.mp hmO').resolve_left hne
    have hkpos : 0 < (j + Finsupp.single k (1 : ℕ) : ℕ →₀ ℕ) k := by
      rw [add_apply, Finsupp.single_eq_same]; omega
    exact hj_not_O (by simpa [add_tsub_cancel_right] using h.isDownwardClosed _ hmO k hkpos)
  have hback : ∀ l ∈ A.erase j ∪ admissibleNeighbors (insert j O) j S, ∀ r : ℕ, 0 < l r →
      l - Finsupp.single r 1 ∈ insert j O := fun l hl r hr ↦ by
    rcases Finset.mem_union.mp hl with hlA | hlN
    · exact Finset.mem_insert_of_mem (h.backward_mem (Finset.mem_of_mem_erase hlA) hr)
    · exact (mem_admissibleNeighbors.mp hlN).2 r hr
  have hunion : O ∪ A ⊆ insert j O ∪ (A.erase j ∪ admissibleNeighbors (insert j O) j S) :=
    fun l hl ↦ by
      rcases Finset.mem_union.mp hl with hlO | hlA
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hlO)
      · by_cases hlj : l = j <;> [subst hlj; skip]
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ O)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlj, hlA⟩))
  exact ⟨⟨hdisj, hO'_dc, hback⟩,
    (Finset.card_insert_of_notMem hj_not_O).symm ▸ Nat.lt_succ_self _, hunion⟩

/-- **Seidler–Griebel buffer-extension invariant**: if `IsAdmissiblePartition O A`, `0 ∈ O`, and
`Finsupp.single r 1 ∉ O`, inserting `Finsupp.single r 1` into `A` preserves admissibility. -/
theorem IsAdmissiblePartition.insert_single_preserves {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) (h0 : (0 : ℕ →₀ ℕ) ∈ O) {r : ℕ}
    (hr : Finsupp.single r 1 ∉ O) :
    IsAdmissiblePartition O (insert (Finsupp.single r 1) A) := by
  refine ⟨Finset.disjoint_insert_right.mpr ⟨hr, h.disjoint⟩, h.isDownwardClosed, fun l hl k hk ↦ ?_⟩
  rcases Finset.mem_insert.mp hl with rfl | hlA
  · by_cases hkr : k = r <;> [subst hkr; skip]
    · simpa using h0
    · simp only [Finsupp.single_eq_of_ne hkr] at hk; exact absurd hk (Nat.lt_irrefl 0)
  · exact h.backward_mem hlA hk

end AdaptivePartition

/-! ### 4. Gerstner–Griebel Benefit–Cost Ratio Framework and Witnesses -/

section BenefitCost

/-- Total computational work `∑_{l ∈ I} w(l)` over an index set `I`. -/
def totalWork (w : (ℕ →₀ ℕ) → ℝ) (I : Finset (ℕ →₀ ℕ)) : ℝ := ∑ l ∈ I, w l

/-- Definitional unfolding of `SparseGrid.totalWork`. -/
theorem totalWork_def (w : (ℕ →₀ ℕ) → ℝ) (I : Finset (ℕ →₀ ℕ)) :
    totalWork w I = ∑ l ∈ I, w l := rfl

@[simp, grind =]
theorem totalWork_empty (w : (ℕ →₀ ℕ) → ℝ) : totalWork w ∅ = 0 := by simp [totalWork_def]

/-- Global error indicator `∑_{l ∈ A} g(l)` over the active index set `A`. -/
def globalErrorIndicator (g : (ℕ →₀ ℕ) → ℝ) (A : Finset (ℕ →₀ ℕ)) : ℝ := ∑ l ∈ A, g l

/-- Definitional unfolding of `SparseGrid.globalErrorIndicator`. -/
theorem globalErrorIndicator_def (g : (ℕ →₀ ℕ) → ℝ) (A : Finset (ℕ →₀ ℕ)) :
    globalErrorIndicator g A = ∑ l ∈ A, g l := rfl

@[simp, grind =]
theorem globalErrorIndicator_empty (g : (ℕ →₀ ℕ) → ℝ) :
    globalErrorIndicator g ∅ = 0 := by simp [globalErrorIndicator_def]

/-- Gerstner–Griebel benefit–cost ratio `g(l) / w(l)` (division by `0` totalizes to `0`). -/
noncomputable def benefitCostRatio (g w : (ℕ →₀ ℕ) → ℝ) (l : ℕ →₀ ℕ) : ℝ := g l / w l

/-- Definitional unfolding of `SparseGrid.benefitCostRatio`. -/
theorem benefitCostRatio_def (g w : (ℕ →₀ ℕ) → ℝ) (l : ℕ →₀ ℕ) :
    benefitCostRatio g w l = g l / w l := rfl

/-- Existence of a maximizer of `benefitCostRatio g w` on any nonempty active set `A`. -/
theorem exists_max_benefitCostRatio (g w : (ℕ →₀ ℕ) → ℝ) {A : Finset (ℕ →₀ ℕ)}
    (hA : A.Nonempty) : ∃ j ∈ A, ∀ l ∈ A, benefitCostRatio g w l ≤ benefitCostRatio g w j :=
  Finset.exists_max_image A (benefitCostRatio g w) hA

/-- Single-step greedy bound: if `j` maximizes `benefitCostRatio g w` over `A` and `0 < w l` on
`A`, then `globalErrorIndicator g B ≤ benefitCostRatio g w j * totalWork w B` for all `B ⊆ A`. -/
theorem globalErrorIndicator_le_benefitCostRatio_mul_totalWork {g w : (ℕ →₀ ℕ) → ℝ}
    {A B : Finset (ℕ →₀ ℕ)} {j : ℕ →₀ ℕ} (hBA : B ⊆ A) (hw : ∀ l ∈ A, 0 < w l)
    (hmax : ∀ l ∈ A, benefitCostRatio g w l ≤ benefitCostRatio g w j) :
    globalErrorIndicator g B ≤ benefitCostRatio g w j * totalWork w B := by
  rw [globalErrorIndicator_def, totalWork_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hlB ↦ ?_
  have hlA := hBA hlB
  exact (div_le_iff₀ (hw l hlA)).mp (by simpa [benefitCostRatio_def] using hmax l hlA)

/-- Greedy batch optimality: under `0 < w l` on `A`, the greedy maximizer `j` attains at least the
aggregate error-to-work ratio `globalErrorIndicator g B / totalWork w B` of any nonempty `B ⊆ A`. -/
theorem div_totalWork_le_benefitCostRatio {g w : (ℕ →₀ ℕ) → ℝ} {A B : Finset (ℕ →₀ ℕ)}
    {j : ℕ →₀ ℕ} (hB : B.Nonempty) (hBA : B ⊆ A) (hw : ∀ l ∈ A, 0 < w l)
    (hmax : ∀ l ∈ A, benefitCostRatio g w l ≤ benefitCostRatio g w j) :
    globalErrorIndicator g B / totalWork w B ≤ benefitCostRatio g w j := by
  have hpos : 0 < totalWork w B := Finset.sum_pos (fun l hlB ↦ hw l (hBA hlB)) hB
  exact (div_le_iff₀ hpos).mpr (globalErrorIndicator_le_benefitCostRatio_mul_totalWork hBA hw hmax)

/-- Coupling the active error indicator with the exact combination technique difference bound. -/
theorem norm_infCombTechniqueSum_union_sub_le_globalErrorIndicator {E : Type*}
    [SeminormedAddCommGroup E] (P : (ℕ →₀ ℕ) → E) {O A : Finset (ℕ →₀ ℕ)}
    (h : IsAdmissiblePartition O A) :
    ‖infCombTechniqueSum P (O ∪ A) - infCombTechniqueSum P O‖ ≤
      globalErrorIndicator (fun l ↦ ‖infDeltaOp P l‖) A := by
  have hle := norm_infCombTechniqueSum_sub_le P h.isDownwardClosed h.isDownwardClosed_union
    Finset.subset_union_left
  rwa [Finset.union_sdiff_cancel_left h.disjoint] at hle

/-- Work accounting under a Gerstner–Griebel step: moving `j ∈ A` into `O` adds `w(j)`. -/
theorem totalWork_step_insert {O A : Finset (ℕ →₀ ℕ)} (h : IsAdmissiblePartition O A)
    (w : (ℕ →₀ ℕ) → ℝ) {j : ℕ →₀ ℕ} (hj : j ∈ A) :
    totalWork w (insert j O) = totalWork w O + w j := by
  rw [totalWork_def, Finset.sum_insert (Finset.disjoint_right.mp h.disjoint hj),
    ← totalWork_def, add_comm]

private lemma single_one_ne_zero (k : ℕ) : (Finsupp.single k (1 : ℕ) : ℕ →₀ ℕ) ≠ 0 :=
  fun h ↦ by have hc := congrArg (fun f : ℕ →₀ ℕ ↦ f k) h; simp at hc

private lemma single_one_ne_single_one {a b : ℕ} (hab : a ≠ b) :
    (Finsupp.single a (1 : ℕ) : ℕ →₀ ℕ) ≠ Finsupp.single b 1 :=
  fun h ↦ by have hc := congrArg (fun f : ℕ →₀ ℕ ↦ f a) h; simp [hab] at hc

private lemma infDeltaOp_single_one {E : Type*} [AddCommGroup E] (P : (ℕ →₀ ℕ) → E) (k : ℕ) :
    infDeltaOp P (Finsupp.single k 1) = P (Finsupp.single k 1) - P 0 := by
  have hpow : ({k} : Finset ℕ).powerset = {∅, {k}} := by ext s; simp [Finset.subset_singleton_iff]
  rw [infDeltaOp_def, Finsupp.support_single _ one_ne_zero, hpow,
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [sub_eq_add_neg]

/-- Non-vacuity witness: two-step Gerstner–Griebel expansion plus Seidler–Griebel buffer
extension from `(∅, {0})`, with exact verification of `infSparseGridSum = infCombTechniqueSum`. -/
theorem admissiblePartition_two_step_witness :
    let O₀ : Finset (ℕ →₀ ℕ) := ∅; let A₀ : Finset (ℕ →₀ ℕ) := {0}
    let O₁ := insert (0 : ℕ →₀ ℕ) O₀
    let A₁ := A₀.erase 0 ∪ admissibleNeighbors O₁ 0 ({0, 1} : Finset ℕ)
    let A₂ := insert (Finsupp.single 2 1) A₁
    let P : (ℕ →₀ ℕ) → ℝ := fun l ↦ ((l 0 + 1 : ℕ) : ℝ) * ((l 1 + 1 : ℕ) : ℝ)
    IsAdmissiblePartition O₁ A₂ ∧ IsDownwardClosed (O₁ ∪ A₂) ∧
      infSparseGridSum P (O₁ ∪ A₂) = infCombTechniqueSum P (O₁ ∪ A₂) ∧
      infCombTechniqueSum P (O₁ ∪ A₂) = 3 := by
  intro O₀ A₀ O₁ A₁ A₂ P
  have h1 : IsAdmissiblePartition O₁ A₁ :=
    (isAdmissiblePartition_init.step_preserves (Finset.mem_singleton_self 0) {0, 1}).1
  have h2 : IsAdmissiblePartition O₁ A₂ :=
    h1.insert_single_preserves (Finset.mem_insert_self 0 O₀) fun hm ↦
      single_one_ne_zero 2 (by simp [O₁, O₀] at hm)
  have hdc : IsDownwardClosed (O₁ ∪ A₂) := h2.isDownwardClosed_union
  have hcomb := infSparseGridSum_eq_infCombTechniqueSum P hdc
  have hO1 : ∀ l : ℕ →₀ ℕ, l ∈ O₁ ↔ l = 0 := fun l ↦ by simp [O₁, O₀]
  have he_mem : ∀ k ∈ ({0, 1} : Finset ℕ),
      Finsupp.single k 1 ∈ admissibleNeighbors O₁ 0 ({0, 1} : Finset ℕ) := fun k hk ↦ by
    rw [mem_admissibleNeighbors]; refine ⟨⟨k, hk, by simp⟩, fun r hr ↦ ?_⟩
    by_cases hkr : r = k <;> [subst hkr; skip]
    · simp [O₁]
    · simp only [Finsupp.single_eq_of_ne hkr] at hr; exact absurd hr (Nat.lt_irrefl 0)
  have hunion : O₁ ∪ A₂ = {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1} := by
    have hA1 : A₁ = admissibleNeighbors O₁ 0 ({0, 1} : Finset ℕ) := by simp [A₁, A₀]
    ext l; simp only [A₂, hA1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hO1]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | hl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · obtain ⟨⟨k, hk, rfl⟩, _⟩ := mem_admissibleNeighbors.mp hl
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Or.inr (Or.inl (by simp))
        · obtain rfl := Finset.mem_singleton.mp hk'; exact Or.inr (Or.inr (Or.inl (by simp)))
    · rintro (rfl | rfl | rfl | rfl) <;>
        [exact Or.inl rfl; exact Or.inr (Or.inr (he_mem 0 (by simp)));
         exact Or.inr (Or.inr (he_mem 1 (by simp))); exact Or.inr (Or.inl rfl)]
  have hval : infSparseGridSum P (O₁ ∪ A₂) = 3 := by
    rw [infSparseGridSum_def, hunion,
      Finset.sum_insert (by simp [(single_one_ne_zero 0).symm, (single_one_ne_zero 1).symm,
        (single_one_ne_zero 2).symm]),
      Finset.sum_insert (by simp [single_one_ne_single_one (by decide : (0 : ℕ) ≠ 1),
        single_one_ne_single_one (by decide : (0 : ℕ) ≠ 2)]),
      Finset.sum_insert (by simp [single_one_ne_single_one (by decide : (1 : ℕ) ≠ 2)]),
      Finset.sum_singleton]
    have hd0 : infDeltaOp P 0 = 1 := by simp [P]
    have hd1 : infDeltaOp P (Finsupp.single 0 1) = 1 := by rw [infDeltaOp_single_one]; simp [P]
    have hd2 : infDeltaOp P (Finsupp.single 1 1) = 1 := by rw [infDeltaOp_single_one]; simp [P]
    have hd3 : infDeltaOp P (Finsupp.single 2 1) = 0 :=
      infDeltaOp_eq_zero_of_indep_coord P (m := 2) (by simp) fun l' _ _ ↦ by
        simp [P, Finsupp.tsub_apply]
    rw [hd0, hd1, hd2, hd3]; norm_num
  exact ⟨h2, hdc, hcomb, hcomb ▸ hval⟩

/-- Guard-necessity witness for `benefitCostRatio`: when `w(0) = 0` and `g(0) = 1`, totalized
real division forces `benefitCostRatio g w 0 = 0`, so the greedy inequality fails (`1 ≤ 0`). -/
theorem exists_benefitCostRatio_guard_failure :
    ∃ (g w : (ℕ →₀ ℕ) → ℝ) (A : Finset (ℕ →₀ ℕ)) (j : ℕ →₀ ℕ),
      j ∈ A ∧ (∀ l ∈ A, benefitCostRatio g w l ≤ benefitCostRatio g w j) ∧
      ¬ (globalErrorIndicator g A ≤ benefitCostRatio g w j * totalWork w A) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, {0}, 0, Finset.mem_singleton_self 0,
    fun l hl ↦ by obtain rfl := Finset.mem_singleton.mp hl; exact le_rfl, ?_⟩
  simp [globalErrorIndicator_def, benefitCostRatio_def, totalWork_def]

end BenefitCost

end SparseGrid

end
