module

public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Tactic.FinCases

/-!
# Balanced Zero–One Matrices and Odd-Submatrix Characterization

This module defines odd cycle submatrices (`Matrix.IsOddCycleSubmatrix`) and balanced matrices
(`Matrix.IsBalanced`) on top of `Matrix.IsZeroOne`
(`PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov`), establishes their closure under
submatrices, transposition, and column/row replication, and proves the characterization
`Matrix.isBalanced_iff_no_two_sum_odd_submatrix`.

## Main declarations

- `Matrix.IsZeroOne.map`: mapping a zero–one matrix along a `{0, 1}`-preserving function.
- `Matrix.IsOddCycleSubmatrix`, `Matrix.isOddCycleSubmatrix_def`, `Matrix.isOddCycleSubmatrix_iff`,
  `Matrix.isOddCycleSubmatrix_iff_add_one`.
- `Matrix.IsBalanced`, `Matrix.isBalanced_def`, `Matrix.isBalanced_iff`,
  `Matrix.IsBalanced.isZeroOne`, `Matrix.IsBalanced.submatrix`, `Matrix.IsBalanced.transpose`,
  `Matrix.transpose_isBalanced_iff`, `Matrix.IsBalanced.replicateCols`,
  `Matrix.IsBalanced.replicateRows`.
- `Matrix.isBalanced_iff_no_two_sum_odd_submatrix`: equivalence between balancedness and absence
  of odd-order square submatrices with all row and column sums equal to `2`.

## References

* G. Ravindra, Sanghita Ghosh, Abraham V. M, *Odd sun-free Triangulated Graphs are $S$-perfect*,
  arXiv:2305.03540 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Zero–one mapping, odd-cycle submatrices, and balanced matrices -/

section BalancedDefs

/-- Mapping a zero–one matrix along a function preserving `0` and `1` yields a zero–one matrix. -/
theorem IsZeroOne.map {m n R S : Type*} [Zero R] [One R] [Zero S] [One S]
    {A : Matrix m n R} (hA : A.IsZeroOne) (φ : R → S) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    (A.map φ).IsZeroOne := by
  intro i j
  rcases hA i j with hij | hij
  · exact Or.inl (by simp [hij, h0])
  · exact Or.inr (by simp [hij, h1])

/-- An odd-order (`Odd k`, `3 ≤ k`) square submatrix `A.submatrix f g` with injective `f` and `g`
is an *odd cycle submatrix* if its `(i, j)`-entry equals `1` for `j = i` or
`j.1 = (i.1 + 1) % k` in `Fin k` and `0` otherwise. -/
def IsOddCycleSubmatrix {m n R : Type*} [Zero R] [One R]
    (A : Matrix m n R) (k : ℕ) (f : Fin k → m) (g : Fin k → n) : Prop :=
  Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧ Function.Injective g ∧
    ∀ i j : Fin k, A (f i) (g j) = if j = i ∨ j.val = (i.val + 1) % k then 1 else 0

/-- Definitional unfolding of `Matrix.IsOddCycleSubmatrix`. -/
lemma isOddCycleSubmatrix_def {m n R : Type*} [Zero R] [One R]
    (A : Matrix m n R) (k : ℕ) (f : Fin k → m) (g : Fin k → n) :
    A.IsOddCycleSubmatrix k f g =
      (Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧ Function.Injective g ∧
        ∀ i j : Fin k, A (f i) (g j) = if j = i ∨ j.val = (i.val + 1) % k then 1 else 0) :=
  rfl

/-- Characterization of `Matrix.IsOddCycleSubmatrix`. -/
lemma isOddCycleSubmatrix_iff {m n R : Type*} [Zero R] [One R]
    {A : Matrix m n R} {k : ℕ} {f : Fin k → m} {g : Fin k → n} :
    A.IsOddCycleSubmatrix k f g ↔
      Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧ Function.Injective g ∧
        ∀ i j : Fin k, A (f i) (g j) = if j = i ∨ j.val = (i.val + 1) % k then 1 else 0 :=
  Iff.rfl

/-- Equivalence between `j = i ∨ j.1 = (i.1 + 1) % k` and `j = i ∨ j = i + 1` in `Fin k` when
`[NeZero k]`. -/
lemma isOddCycleSubmatrix_iff_add_one {m n R : Type*} [Zero R] [One R]
    {A : Matrix m n R} {k : ℕ} [NeZero k] {f : Fin k → m} {g : Fin k → n} :
    A.IsOddCycleSubmatrix k f g ↔
      Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧ Function.Injective g ∧
        ∀ i j : Fin k, A (f i) (g j) = if j = i ∨ j = i + 1 then 1 else 0 := by
  simp only [isOddCycleSubmatrix_iff, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A matrix `A : Matrix m n R` is *balanced* if it is zero–one and contains no odd cycle
submatrix of any odd order `k ≥ 3`. -/
def IsBalanced {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) : Prop :=
  A.IsZeroOne ∧ ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), ¬ A.IsOddCycleSubmatrix k f g

/-- Definitional unfolding of `Matrix.IsBalanced`. -/
lemma isBalanced_def {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) :
    A.IsBalanced =
      (A.IsZeroOne ∧ ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), ¬ A.IsOddCycleSubmatrix k f g) :=
  rfl

/-- Characterization of `Matrix.IsBalanced`. -/
@[simp, grind =]
lemma isBalanced_iff {m n R : Type*} [Zero R] [One R] {A : Matrix m n R} :
    A.IsBalanced ↔
      A.IsZeroOne ∧ ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), ¬ A.IsOddCycleSubmatrix k f g :=
  Iff.rfl

/-- Every balanced matrix is zero–one. -/
theorem IsBalanced.isZeroOne {m n R : Type*} [Zero R] [One R] {A : Matrix m n R}
    (hA : A.IsBalanced) :
    A.IsZeroOne :=
  hA.1

/-- Extracting a submatrix along injective row and column maps preserves `Matrix.IsBalanced`. -/
theorem IsBalanced.submatrix {m n m' n' R : Type*} [Zero R] [One R] {A : Matrix m n R}
    (hA : A.IsBalanced) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (A.submatrix f g).IsBalanced := by
  refine ⟨hA.isZeroOne.submatrix f g, fun k f' g' hC ↦ ?_⟩
  rcases hC with ⟨hodd, hk, hf', hg', hentry⟩
  exact hA.2 k (f ∘ f') (g ∘ g') ⟨hodd, hk, hf.comp hf', hg.comp hg', hentry⟩

/-- Transposition preserves `Matrix.IsBalanced`. -/
theorem IsBalanced.transpose {m n R : Type*} [Zero R] [One R] {A : Matrix m n R}
    (hA : A.IsBalanced) :
    Aᵀ.IsBalanced := by
  refine ⟨hA.isZeroOne.transpose, fun k f g hC ↦ ?_⟩
  have hk : 3 ≤ k := hC.2.1
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [isOddCycleSubmatrix_iff_add_one] at hC
  rcases hC with ⟨hodd, hk, hf, hg, hentry⟩
  refine hA.2 (r + 3) (fun a ↦ g (-a)) (fun b ↦ f (-b)) ?_
  rw [isOddCycleSubmatrix_iff_add_one]
  refine ⟨hodd, hk, hg.comp neg_injective, hf.comp neg_injective, fun a b ↦ ?_⟩
  have h := hentry (-b) (-a)
  simp only [transpose_apply] at h
  rw [h]
  have hcond : (-a = -b ∨ -a = -b + 1) ↔ (b = a ∨ b = a + 1) := by
    constructor
    · rintro (hab | hab)
      · exact Or.inl (neg_inj.mp hab).symm
      · exact Or.inr (by
          rw [← sub_eq_zero]
          calc
            b - (a + 1) = (-a - (-b + 1)) := by abel
            _ = 0 := sub_eq_zero.mpr hab)
    · rintro (hba | hba)
      · exact Or.inl (congrArg Neg.neg hba).symm
      · exact Or.inr (by rw [hba]; abel)
  simp only [hcond]

/-- A transposed matrix `Aᵀ` is balanced if and only if `A` is balanced. -/
theorem transpose_isBalanced_iff {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) :
    Aᵀ.IsBalanced ↔ A.IsBalanced :=
  ⟨fun h ↦ transpose_transpose A ▸ h.transpose, IsBalanced.transpose⟩

private lemma fin_cycle_cols_distinct {r : ℕ} {j₁ j₂ : Fin (r + 3)} (hne : j₁ ≠ j₂) :
    ∃ i : Fin (r + 3), (j₁ = i ∨ j₁ = i + 1) ∧ ¬ (j₂ = i ∨ j₂ = i + 1) := by
  by_cases h1 : j₂ = j₁ + 1
  · refine ⟨j₁ - 1, Or.inr (sub_add_cancel j₁ 1).symm, ?_⟩
    rintro (h | h)
    · have h2 : (j₁ - 1) + (1 + 1) = j₁ - 1 := by
        calc
          (j₁ - 1) + (1 + 1) = j₁ + 1 := by abel
          _ = j₂ := h1.symm
          _ = j₁ - 1 := h
      have heq := (eq_sub_of_add_eq' h2).symm
      rw [sub_self] at heq
      have hval := congrArg Fin.val heq
      rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [sub_add_cancel] at h
      exact hne h.symm
  · refine ⟨j₁, Or.inl rfl, ?_⟩
    rintro (h | h)
    · exact hne h.symm
    · exact h1 h

/-- Replicating or deleting columns of a balanced matrix over a ring/semiring with `1 ≠ 0`
preserves balancedness. -/
theorem IsBalanced.replicateCols {m n n' R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {A : Matrix m n R} (hA : A.IsBalanced) (g : n' → n) :
    (A.submatrix id g).IsBalanced := by
  refine ⟨hA.isZeroOne.submatrix id g, fun k f' g' hC ↦ ?_⟩
  have hk : 3 ≤ k := hC.2.1
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [isOddCycleSubmatrix_iff_add_one] at hC
  rcases hC with ⟨hodd, hk, hf', hg', hentry⟩
  refine hA.2 (r + 3) f' (g ∘ g') ?_
  rw [isOddCycleSubmatrix_iff_add_one]
  refine ⟨hodd, hk, hf', fun j₁ j₂ hj ↦ ?_, hentry⟩
  by_contra hne
  obtain ⟨i, hi₁, hi₂⟩ := fin_cycle_cols_distinct hne
  have h1 := hentry i j₁
  have h2 := hentry i j₂
  simp only [submatrix_apply, id_eq] at h1 h2
  dsimp at hj
  rw [hj] at h1
  have h1' : A (f' i) (g (g' j₂)) = 1 := by simpa [hi₁] using h1
  have h2' : A (f' i) (g (g' j₂)) = 0 := by simpa [hi₂] using h2
  exact one_ne_zero (h1'.symm.trans h2')

/-- Replicating or deleting rows of a balanced matrix over a ring/semiring with `1 ≠ 0` preserves
balancedness. -/
theorem IsBalanced.replicateRows {m m' n R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {A : Matrix m n R} (hA : A.IsBalanced) (f : m' → m) :
    (A.submatrix f id).IsBalanced := by
  rw [← transpose_isBalanced_iff]
  simpa [transpose_submatrix] using hA.transpose.replicateCols f

end BalancedDefs

/-! ### Row/column-sum-2 odd-submatrix characterization -/

section TwoSumCharacterization

private lemma card_filter_eq_sum_of_isZeroOne {k : ℕ} {v : Fin k → ℤ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) :
    ((Finset.univ.filter fun j ↦ v j = 1).card : ℤ) = ∑ j : Fin k, v j := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hv j with h | h <;> simp [h]

private noncomputable def otherOfCardTwo {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    α :=
  if h : ∃ y ∈ S, y ≠ x then Classical.choose h else x

private lemma otherOfCardTwo_spec {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hcard : S.card = 2) (hx : x ∈ S) :
    otherOfCardTwo S x ∈ S ∧ otherOfCardTwo S x ≠ x := by
  have hex : ∃ y ∈ S, y ≠ x := by
    have h1 : (S.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hcard]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
    exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
  simpa [otherOfCardTwo, hex] using Classical.choose_spec hex

private lemma eq_or_eq_otherOfCardTwo {α : Type*} [DecidableEq α] {S : Finset α} {x z : α}
    (hcard : S.card = 2) (hx : x ∈ S) (hz : z ∈ S) :
    z = x ∨ z = otherOfCardTwo S x := by
  by_contra h
  push Not at h
  obtain ⟨hyS, hyx⟩ := otherOfCardTwo_spec hcard hx
  have hsub : {x, otherOfCardTwo S x, z} ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3 : ({x, otherOfCardTwo S x, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact h.2.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (heq | heq)
      · exact hyx heq.symm
      · exact h.1 heq.symm
  have hle := Finset.card_le_card hsub
  omega

private lemma exists_isOddCycleSubmatrix_of_row_col_sum_two :
    ∀ k : ℕ, Odd k → 3 ≤ k → ∀ B : Matrix (Fin k) (Fin k) ℤ,
      B.IsZeroOne → (∀ i, ∑ j, B i j = 2) → (∀ j, ∑ i, B i j = 2) →
      ∃ (r : ℕ) (f g : Fin r → Fin k), B.IsOddCycleSubmatrix r f g := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hodd hk B hB01 hrow hcol
    classical
    let rowSupp : Fin k → Finset (Fin k) := fun i ↦ Finset.univ.filter fun j ↦ B i j = 1
    let colSupp : Fin k → Finset (Fin k) := fun j ↦ Finset.univ.filter fun i ↦ B i j = 1
    have hrow_card (i : Fin k) : (rowSupp i).card = 2 := by
      have hs : ((rowSupp i).card : ℤ) = 2 := by
        rw [card_filter_eq_sum_of_isZeroOne (fun j ↦ hB01 i j), hrow i]
      exact_mod_cast hs
    have hcol_card (j : Fin k) : (colSupp j).card = 2 := by
      have hs : ((colSupp j).card : ℤ) = 2 := by
        rw [card_filter_eq_sum_of_isZeroOne (fun i ↦ hB01 i j), hcol j]
      exact_mod_cast hs
    let r₀ : Fin k := ⟨0, by omega⟩
    have hc₀_ex : (rowSupp r₀).Nonempty := Finset.card_pos.mp (by rw [hrow_card]; omega)
    let c₀ : Fin k := hc₀_ex.choose
    have hc₀ : B r₀ c₀ = 1 := (Finset.mem_filter.mp hc₀_ex.choose_spec).2
    let seq : ℕ → Fin k × Fin k := Nat.rec (r₀, c₀) fun _ p ↦
      let r' := otherOfCardTwo (colSupp p.2) p.1
      let c' := otherOfCardTwo (rowSupp r') p.2
      (r', c')
    have hseq_mem (t : ℕ) : B (seq t).1 (seq t).2 = 1 := by
      induction t with
      | zero => exact hc₀
      | succ t ht =>
        dsimp [seq]
        have hr' := otherOfCardTwo_spec (hcol_card (seq t).2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        have hc' := otherOfCardTwo_spec (hrow_card (otherOfCardTwo (colSupp (seq t).2) (seq t).1))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr'.1).2⟩)
        exact (Finset.mem_filter.mp hc'.1).2
    have hseq_step (t : ℕ) :
        B (seq (t + 1)).1 (seq t).2 = 1 ∧
          (seq (t + 1)).1 ≠ (seq t).1 ∧ (seq (t + 1)).2 ≠ (seq t).2 := by
      dsimp [seq]
      have hr' := otherOfCardTwo_spec (hcol_card (seq t).2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem t⟩)
      have hc' := otherOfCardTwo_spec (hrow_card (otherOfCardTwo (colSupp (seq t).2) (seq t).1))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr'.1).2⟩)
      exact ⟨(Finset.mem_filter.mp hr'.1).2, hr'.2, hc'.2⟩
    have hrep_ex : ∃ b : ℕ, 0 < b ∧ ∃ a < b, (seq a).1 = (seq b).1 := by
      have hnot : ¬ Function.Injective (fun t : Fin (k + 1) ↦ (seq t.val).1) := by
        intro hinj
        have hle := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.not_injective_iff] at hnot
      obtain ⟨t₁, t₂, heq, hne⟩ := hnot
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact ⟨t₂.val, by omega, t₁.val, hlt, heq⟩
      · exact ⟨t₁.val, by omega, t₂.val, hlt, heq.symm⟩
    let b : ℕ := Nat.find hrep_ex
    have hb_spec : 0 < b ∧ ∃ a < b, (seq a).1 = (seq b).1 := Nat.find_spec hrep_ex
    have hb_min : ∀ m < b, ¬ (0 < m ∧ ∃ a < m, (seq a).1 = (seq m).1) :=
      fun m hm ↦ Nat.find_min hrep_ex hm
    have hb_pos : 0 < b := hb_spec.1
    obtain ⟨a, ha_lt, ha_eq⟩ := hb_spec.2
    have ha0 : a = 0 := by
      by_contra ha_pos
      have ha_pos' : 0 < a := Nat.pos_of_ne_zero ha_pos
      have hbm1 : (seq (b - 1)).1 ≠ (seq b).1 := by
        have h := (hseq_step (b - 1)).2.1.symm
        rwa [Nat.sub_add_cancel hb_pos] at h
      have hB_b : (seq (b - 1)).2 ∈ rowSupp (seq a).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ha_eq]
        have h := (hseq_step (b - 1)).1
        rwa [Nat.sub_add_cancel hb_pos] at h
      have hB_am1 : (seq (a - 1)).2 ∈ rowSupp (seq a).1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h := (hseq_step (a - 1)).1
        rwa [Nat.sub_add_cancel ha_pos'] at h
      have hB_a : (seq a).2 ∈ rowSupp (seq a).1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem a⟩
      have hcol_neq : (seq (a - 1)).2 ≠ (seq a).2 := by
        have h := (hseq_step (a - 1)).2.2.symm
        rwa [Nat.sub_add_cancel ha_pos'] at h
      have hother_col : (seq (a - 1)).2 = otherOfCardTwo (rowSupp (seq a).1) (seq a).2 := by
        rcases eq_or_eq_otherOfCardTwo (hrow_card (seq a).1) hB_a hB_am1 with h | h
        · exact absurd h hcol_neq
        · exact h
      have hchoice := eq_or_eq_otherOfCardTwo (hrow_card (seq a).1) hB_a hB_b
      rw [← hother_col] at hchoice
      rcases hchoice with hca | hcam1
      · have hbm1_mem : (seq (b - 1)).1 ∈ colSupp (seq a).2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hca]
          exact hseq_mem (b - 1)
        have ha_mem : (seq a).1 ∈ colSupp (seq a).2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem a⟩
        have hap1_mem : (seq (a + 1)).1 ∈ colSupp (seq a).2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hseq_step a).1⟩
        have hrow_bm1 : (seq (b - 1)).1 ≠ (seq a).1 := by rwa [ha_eq]
        have hother_r : (seq (b - 1)).1 = otherOfCardTwo (colSupp (seq a).2) (seq a).1 := by
          rcases eq_or_eq_otherOfCardTwo (hcol_card (seq a).2) ha_mem hbm1_mem with h | h
          · exact absurd h hrow_bm1
          · exact h
        have hap1_eq : (seq (a + 1)).1 = (seq (b - 1)).1 := by
          rw [hother_r]
        have hlt_ap1 : a + 1 < b - 1 := by
          rcases lt_trichotomy (a + 1) (b - 1) with hlt | heq' | hgt
          · exact hlt
          · have h1 := (hseq_step a).2.2
            rw [heq', hca] at h1
            exact absurd rfl h1
          · have : a = b - 1 := by omega
            exact absurd (this ▸ rfl) hrow_bm1
        exact hb_min (b - 1) (by omega) ⟨by omega, a + 1, hlt_ap1, hap1_eq⟩
      · have hbm1_mem : (seq (b - 1)).1 ∈ colSupp (seq (a - 1)).2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hcam1]
          exact hseq_mem (b - 1)
        have ha_mem : (seq a).1 ∈ colSupp (seq (a - 1)).2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h := (hseq_step (a - 1)).1
          rwa [Nat.sub_add_cancel ha_pos'] at h
        have ham1_mem : (seq (a - 1)).1 ∈ colSupp (seq (a - 1)).2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem (a - 1)⟩
        have ham1_neq : (seq (a - 1)).1 ≠ (seq a).1 := by
          have h := (hseq_step (a - 1)).2.1.symm
          rwa [Nat.sub_add_cancel ha_pos'] at h
        have hbm1_neq : (seq (b - 1)).1 ≠ (seq a).1 := by rwa [ha_eq]
        have hbm1_eq : (seq (b - 1)).1 = (seq (a - 1)).1 := by
          have ho1 : (seq (a - 1)).1 = otherOfCardTwo (colSupp (seq (a - 1)).2) (seq a).1 :=
            (eq_or_eq_otherOfCardTwo (hcol_card _) ha_mem ham1_mem).resolve_left ham1_neq
          have ho2 : (seq (b - 1)).1 = otherOfCardTwo (colSupp (seq (a - 1)).2) (seq a).1 :=
            (eq_or_eq_otherOfCardTwo (hcol_card _) ha_mem hbm1_mem).resolve_left hbm1_neq
          exact ho2.trans ho1.symm
        exact hb_min (b - 1) (by omega) ⟨by omega, a - 1, by omega, hbm1_eq.symm⟩
    subst ha0
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_trichotomy b 1 with hlt | hb1 | hgt
      · omega
      · rw [hb1] at ha_eq
        exact absurd ha_eq (hseq_step 0).2.1.symm
      · exact hgt
    have hrow_inj : ∀ t₁ < b, ∀ t₂ < b, (seq t₁).1 = (seq t₂).1 → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact False.elim (hb_min t₂ ht₂ ⟨by omega, t₁, hlt, heq⟩)
      · rfl
      · exact False.elim (hb_min t₁ ht₁ ⟨by omega, t₂, hgt, heq.symm⟩)
    have hcol_inj : ∀ t₁ < b, ∀ t₂ < b, (seq t₁).2 = (seq t₂).2 → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases eq_or_ne t₁ t₂ with rfl | hne
      · rfl
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact (this t₂ ht₂ t₁ ht₁ heq.symm hne.symm (by omega)).symm
      have h1 : (seq t₁).1 ∈ colSupp (seq t₁).2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem t₁⟩
      have h2 : (seq (t₁ + 1)).1 ∈ colSupp (seq t₁).2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hseq_step t₁).1⟩
      have h3 : (seq t₂).1 ∈ colSupp (seq t₁).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [heq]
        exact hseq_mem t₂
      have h4 : (seq (t₂ + 1)).1 ∈ colSupp (seq t₁).2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [heq]
        exact (hseq_step t₂).1
      have hother : (seq (t₁ + 1)).1 = otherOfCardTwo (colSupp (seq t₁).2) (seq t₁).1 :=
        (eq_or_eq_otherOfCardTwo (hcol_card _) h1 h2).resolve_left (hseq_step t₁).2.1
      have h3' := eq_or_eq_otherOfCardTwo (hcol_card _) h1 h3
      rw [← hother] at h3'
      have ht2_eq : t₂ = t₁ + 1 := by
        rcases h3' with h3a | h3b
        · exact False.elim (hlt.ne' (hrow_inj t₂ ht₂ t₁ ht₁ h3a))
        · exact hrow_inj t₂ ht₂ (t₁ + 1) (by omega) h3b
      have h4' := eq_or_eq_otherOfCardTwo (hcol_card _) h1 h4
      rw [← hother] at h4'
      rcases h4' with h4a | h4b
      · by_cases ht2b : t₂ + 1 = b
        · have hb_eq2 : b = 2 := by
            have hseq0 : (seq t₁).1 = (seq 0).1 := by rw [← h4a, ht2b, ← ha_eq]
            have : t₁ = 0 := hrow_inj t₁ ht₁ 0 hb_pos hseq0
            omega
          rw [hb_eq2] at ht₁ ht₂
          have ht10 : t₁ = 0 := by omega
          have ht21 : t₂ = 1 := by omega
          rw [ht10, ht21] at heq
          exact absurd heq.symm (hseq_step 0).2.2
        · have : t₂ + 1 = t₁ := hrow_inj (t₂ + 1) (by omega) t₁ ht₁ h4a
          omega
      · by_cases ht2b : t₂ + 1 = b
        · have hseq0 : (seq (t₁ + 1)).1 = (seq 0).1 := by rw [← h4b, ht2b, ← ha_eq]
          have : t₁ + 1 = 0 := hrow_inj (t₁ + 1) (by omega) 0 hb_pos hseq0
          omega
        · have : t₂ + 1 = t₁ + 1 := hrow_inj (t₂ + 1) (by omega) (t₁ + 1) (by omega) h4b
          omega
    rcases Nat.even_or_odd b with heven | hodd_b
    · let R : Finset (Fin k) := Finset.univ.image fun t : Fin b ↦ (seq t.val).1
      let C : Finset (Fin k) := Finset.univ.image fun t : Fin b ↦ (seq t.val).2
      have hR_card : R.card = b := by
        rw [Finset.card_image_of_injective _
          (fun t₁ t₂ h ↦ Fin.ext (hrow_inj t₁.val t₁.isLt t₂.val t₂.isLt h)), Finset.card_fin]
      have hC_card : C.card = b := by
        rw [Finset.card_image_of_injective _
          (fun t₁ t₂ h ↦ Fin.ext (hcol_inj t₁.val t₁.isLt t₂.val t₂.isLt h)), Finset.card_fin]
      have hRC_zero_left : ∀ i ∈ R, ∀ j ∉ C, B i j = 0 := by
        intro i hi j hj
        rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
        rcases hB01 (seq t.val).1 j with h0 | h1
        · exact h0
        · exfalso
          apply hj
          have hmem : j ∈ rowSupp (seq t.val).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          have h_curr : (seq t.val).2 ∈ rowSupp (seq t.val).1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem t.val⟩
          let pm : ℕ := if t.val = 0 then b - 1 else t.val - 1
          have hpm_lt : pm < b := by dsimp [pm]; split_ifs <;> omega
          have h_prev : (seq pm).2 ∈ rowSupp (seq t.val).1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [pm]
            split_ifs with ht0
            · rw [ht0, ha_eq]
              have h := (hseq_step (b - 1)).1
              rwa [Nat.sub_add_cancel hb_pos] at h
            · have h := (hseq_step (t.val - 1)).1
              rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)] at h
          have h_neq : (seq pm).2 ≠ (seq t.val).2 := by
            dsimp [pm]
            split_ifs with ht0
            · intro heq
              have := hcol_inj (b - 1) (by omega) 0 hb_pos (ht0 ▸ heq)
              omega
            · have h := (hseq_step (t.val - 1)).2.2.symm
              rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)] at h
          have ho : (seq pm).2 = otherOfCardTwo (rowSupp (seq t.val).1) (seq t.val).2 :=
            (eq_or_eq_otherOfCardTwo (hrow_card _) h_curr h_prev).resolve_left h_neq
          rcases eq_or_eq_otherOfCardTwo (hrow_card _) h_curr hmem with hj_eq | hj_eq
          · exact hj_eq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
          · rw [← ho] at hj_eq
            exact hj_eq ▸ Finset.mem_image.mpr ⟨⟨pm, hpm_lt⟩, Finset.mem_univ _, rfl⟩
      have hRC_zero_right : ∀ i ∉ R, ∀ j ∈ C, B i j = 0 := by
        intro i hi j hj
        rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
        rcases hB01 i (seq t.val).2 with h0 | h1
        · exact h0
        · exfalso
          apply hi
          have hmem : i ∈ colSupp (seq t.val).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          have h_curr : (seq t.val).1 ∈ colSupp (seq t.val).2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem t.val⟩
          have h_next : (seq (t.val + 1)).1 ∈ colSupp (seq t.val).2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hseq_step t.val).1⟩
          have ho : (seq (t.val + 1)).1 = otherOfCardTwo (colSupp (seq t.val).2) (seq t.val).1 :=
            (eq_or_eq_otherOfCardTwo (hcol_card _) h_curr h_next).resolve_left (hseq_step t.val).2.1
          rcases eq_or_eq_otherOfCardTwo (hcol_card _) h_curr hmem with hi_eq | hi_eq
          · exact hi_eq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
          · rw [← ho] at hi_eq
            by_cases htb : t.val + 1 = b
            · rw [htb] at hi_eq
              exact Finset.mem_image.mpr ⟨⟨0, hb_pos⟩, Finset.mem_univ _, ha_eq.trans hi_eq.symm⟩
            · exact Finset.mem_image.mpr ⟨⟨t.val + 1, by omega⟩, Finset.mem_univ _, hi_eq.symm⟩
      have hb_le : b ≤ k := by rw [← hR_card]; simpa using Finset.card_le_univ R
      have hk'_odd : Odd (k - b) := by
        obtain ⟨x, hx⟩ := heven
        obtain ⟨y, hy⟩ := hodd
        exact ⟨y - x, by omega⟩
      have hnot_c_card : Fintype.card {j : Fin k // j ∉ C} = k - b := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC_card]
      have hnot_r_card : Fintype.card {i : Fin k // i ∉ R} = k - b := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR_card]
      have hk'3 : 3 ≤ k - b := by
        by_contra hlt
        have hk'1 : k - b = 1 := by
          rcases hk'_odd with ⟨m, hm⟩
          omega
        have hpos_r : 0 < Fintype.card {i : Fin k // i ∉ R} := by omega
        obtain ⟨⟨i₀, hi₀⟩⟩ := Fintype.card_pos_iff.mp hpos_r
        have hle1 : ∑ j : Fin k, B i₀ j ≤ 1 := by
          have hsplit : ∑ j : Fin k, B i₀ j = ∑ j ∈ Cᶜ, B i₀ j := by
            rw [← Finset.sum_sdiff (Finset.subset_univ Cᶜ)]
            have hC0 : ∑ j ∈ Finset.univ \ Cᶜ, B i₀ j = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ hRC_zero_right i₀ hi₀ j ?_
              simpa using hj
            rw [hC0, zero_add]
          rw [hsplit]
          have hcard1 : (Cᶜ : Finset (Fin k)).card = 1 := by
            rw [Finset.card_compl, Fintype.card_fin, hC_card, hk'1]
          obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
          rw [hj₀, Finset.sum_singleton]
          rcases hB01 i₀ j₀ with h0 | h1 <;> omega
        linarith [hrow i₀]
      let eR : Fin (k - b) ≃ {i : Fin k // i ∉ R} := (Fintype.equivFinOfCardEq hnot_r_card).symm
      let eC : Fin (k - b) ≃ {j : Fin k // j ∉ C} := (Fintype.equivFinOfCardEq hnot_c_card).symm
      let B' : Matrix (Fin (k - b)) (Fin (k - b)) ℤ :=
        B.submatrix (Subtype.val ∘ eR) (Subtype.val ∘ eC)
      have hrow' (i' : Fin (k - b)) : ∑ j' : Fin (k - b), B' i' j' = 2 := by
        have hsum : ∑ j' : Fin (k - b), B' i' j' = ∑ j ∈ Cᶜ, B (eR i').val j := by
          refine (Fintype.sum_equiv eC _ (fun j ↦ B (eR i').val j.val) (fun _ ↦ rfl)).trans ?_
          exact (Finset.sum_subtype Cᶜ (fun _ ↦ by simp) (fun j ↦ B (eR i').val j)).symm
        rw [hsum]
        have hsplit : ∑ j : Fin k, B (eR i').val j = ∑ j ∈ Cᶜ, B (eR i').val j := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Cᶜ)]
          have h0 : ∑ j ∈ Finset.univ \ Cᶜ, B (eR i').val j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hRC_zero_right (eR i').val (eR i').property j
                (by simpa using hj)
          rw [h0, zero_add]
        rw [← hsplit, hrow]
      have hcol' (j' : Fin (k - b)) : ∑ i' : Fin (k - b), B' i' j' = 2 := by
        have hsum : ∑ i' : Fin (k - b), B' i' j' = ∑ i ∈ Rᶜ, B i (eC j').val := by
          refine (Fintype.sum_equiv eR _ (fun i ↦ B i.val (eC j').val) (fun _ ↦ rfl)).trans ?_
          exact (Finset.sum_subtype Rᶜ (fun _ ↦ by simp) (fun i ↦ B i (eC j').val)).symm
        rw [hsum]
        have hsplit : ∑ i : Fin k, B i (eC j').val = ∑ i ∈ Rᶜ, B i (eC j').val := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Rᶜ)]
          have h0 : ∑ i ∈ Finset.univ \ Rᶜ, B i (eC j').val = 0 :=
            Finset.sum_eq_zero fun i hi ↦ hRC_zero_left i (by simpa using hi) (eC j').val
                (eC j').property
          rw [h0, zero_add]
        rw [← hsplit, hcol]
      obtain ⟨r, f', g', hC'⟩ :=
        ih (k - b) (by omega) hk'_odd hk'3 B' (hB01.submatrix _ _) hrow' hcol'
      rcases hC' with ⟨hrodd, hr3, hf', hg', hentry⟩
      exact ⟨r, Subtype.val ∘ eR ∘ f', Subtype.val ∘ eC ∘ g',
        hrodd, hr3, Subtype.val_injective.comp (eR.injective.comp hf'),
        Subtype.val_injective.comp (eC.injective.comp hg'), hentry⟩
    · have hb3 : 3 ≤ b := by
        obtain ⟨m, hm⟩ := hodd_b
        omega
      let f : Fin b → Fin k := fun t ↦ (seq t.val).1
      let g : Fin b → Fin k := fun s ↦ (seq ((s.val + b - 1) % b)).2
      have hmod_step (x : ℕ) (hx : x < b) :
          (x + b - 1) % b = if x = 0 then b - 1 else x - 1 := by
        split_ifs with hx0
        · rw [hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show x + b - 1 = (x - 1) + b by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hf_inj : Function.Injective f :=
          fun t₁ t₂ h ↦ Fin.ext (hrow_inj t₁.val t₁.isLt t₂.val t₂.isLt h)
      have hg_inj : Function.Injective g := by
        intro s₁ s₂ h
        have hmod := hcol_inj _ (Nat.mod_lt _ hb_pos) _ (Nat.mod_lt _ hb_pos) h
        rw [hmod_step s₁.val s₁.isLt, hmod_step s₂.val s₂.isLt] at hmod
        ext
        split_ifs at hmod <;> omega
      refine ⟨b, f, g, hodd_b, hb3, hf_inj, hg_inj, fun i j ↦ ?_⟩
      have h_curr : (seq i.val).2 ∈ rowSupp (f i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_mem i.val⟩
      let pm : ℕ := if i.val = 0 then b - 1 else i.val - 1
      have hpm_lt : pm < b := by dsimp [pm]; split_ifs <;> omega
      have h_prev : (seq pm).2 ∈ rowSupp (f i) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [pm, f]
        split_ifs with hi0
        · rw [hi0, ha_eq]
          have h := (hseq_step (b - 1)).1
          rwa [Nat.sub_add_cancel hb_pos] at h
        · have h := (hseq_step (i.val - 1)).1
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at h
      have h_neq : (seq pm).2 ≠ (seq i.val).2 := by
        dsimp [pm]
        split_ifs with hi0
        · intro heq
          have := hcol_inj (b - 1) (by omega) 0 hb_pos (hi0 ▸ heq)
          omega
        · have h := (hseq_step (i.val - 1)).2.2.symm
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at h
      have ho : (seq pm).2 = otherOfCardTwo (rowSupp (f i)) (seq i.val).2 :=
        (eq_or_eq_otherOfCardTwo (hrow_card _) h_curr h_prev).resolve_left h_neq
      have hpm_mod : pm = (i.val + b - 1) % b := (hmod_step i.val i.isLt).symm
      have hcurr_mod : i.val = ((i.val + 1) % b + b - 1) % b := by
        have hi_lt : i.val < b := i.isLt
        rw [hmod_step ((i.val + 1) % b) (Nat.mod_lt _ hb_pos)]
        by_cases hi_last : i.val + 1 = b
        · rw [hi_last, Nat.mod_self]; simp; omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          simp
      split_ifs with hcond
      · rcases hcond with rfl | hsucc
        · rw [show g j = (seq pm).2 by dsimp [g]; rw [← hpm_mod]]
          exact (Finset.mem_filter.mp h_prev).2
        · have hg_eq : g j = (seq i.val).2 := by
            dsimp [g]
            rw [hsucc, ← hcurr_mod]
          rw [hg_eq]
          exact hseq_mem i.val
      · rcases hB01 (f i) (g j) with h0 | h1
        · exact h0
        · exfalso
          apply hcond
          have hmem : g j ∈ rowSupp (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          rcases eq_or_eq_otherOfCardTwo (hrow_card _) h_curr hmem with heq | heq
          · right
            have hidx := hcol_inj _ (Nat.mod_lt _ hb_pos) i.val i.isLt heq
            rw [hmod_step j.val j.isLt] at hidx
            by_cases hi_last : i.val + 1 = b
            · have hj0 : j.val = 0 := by split_ifs at hidx <;> omega
              rw [hj0, hi_last, Nat.mod_self]
            · have hj_eq : j.val = i.val + 1 := by split_ifs at hidx <;> omega
              rw [hj_eq, Nat.mod_eq_of_lt (by omega)]
          · left
            rw [← ho] at heq
            have hidx := hcol_inj _ (Nat.mod_lt _ hb_pos) pm hpm_lt heq
            rw [hmod_step j.val j.isLt] at hidx
            dsimp [pm] at hidx
            ext
            split_ifs at hidx <;> omega

/-- An integer matrix `A : Matrix m n ℤ` is balanced if and only if it is zero–one and contains
no odd-order square submatrix (`Odd k`, `3 ≤ k`) all of whose row sums and column sums equal `2`.
-/
theorem isBalanced_iff_no_two_sum_odd_submatrix {m n : Type*} (A : Matrix m n ℤ) :
    A.IsBalanced ↔
      A.IsZeroOne ∧ ∀ (k : ℕ), Odd k → 3 ≤ k →
        ∀ (f : Fin k → m) (g : Fin k → n), Function.Injective f → Function.Injective g →
          ¬ ((∀ i, ∑ j, A (f i) (g j) = 2) ∧ (∀ j, ∑ i, A (f i) (g j) = 2)) := by
  constructor
  · rintro hA
    refine ⟨hA.isZeroOne, fun k hodd hk f g hf hg ⟨hrow, hcol⟩ ↦ ?_⟩
    obtain ⟨r, f', g', hC⟩ := exists_isOddCycleSubmatrix_of_row_col_sum_two k hodd hk
      (A.submatrix f g) (hA.isZeroOne.submatrix f g) hrow hcol
    rcases hC with ⟨hrodd, hr3, hf', hg', hentry⟩
    exact hA.2 r (f ∘ f') (g ∘ g') ⟨hrodd, hr3, hf.comp hf', hg.comp hg', hentry⟩
  · rintro ⟨h01, hno⟩
    refine ⟨h01, fun k f g hC ↦ ?_⟩
    have hk0 : 3 ≤ k := hC.2.1
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
    rw [isOddCycleSubmatrix_iff_add_one] at hC
    rcases hC with ⟨hodd, hk, hf, hg, hentry⟩
    refine hno (r + 3) hodd hk f g hf hg ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hne : i ≠ i + 1 := fun heq ↦ by
        have hi := i.isLt
        have hval := congrArg Fin.val heq
        rw [Fin.val_add, Fin.val_one] at hval
        by_cases hil : i.val + 1 = r + 3
        · rw [hil, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      calc
        ∑ j : Fin (r + 3), A (f i) (g j) =
            ∑ j : Fin (r + 3), if j = i ∨ j = i + 1 then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ hentry i j
        _ = 2 := by
          have hpair : (Finset.univ.filter fun j : Fin (r + 3) ↦ j = i ∨ j = i + 1) =
              {i, i + 1} := by ext j; simp
          have h2 : (Finset.univ.filter fun j : Fin (r + 3) ↦ j = i ∨ j = i + 1).card = 2 := by
            rw [hpair, Finset.card_pair hne]
          simp [h2]
    · have hne : j ≠ j - 1 := fun heq ↦ by
        have hj := j.isLt
        have heq' := congrArg (· + 1) heq
        rw [sub_add_cancel] at heq'
        have hval := congrArg Fin.val heq'
        rw [Fin.val_add, Fin.val_one] at hval
        by_cases hjl : j.val + 1 = r + 3
        · rw [hjl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hcond (i : Fin (r + 3)) : (j = i ∨ j = i + 1) ↔ (i = j ∨ i = j - 1) := by
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (eq_sub_of_add_eq rfl)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (sub_add_cancel j 1).symm
      calc
        ∑ i : Fin (r + 3), A (f i) (g j) =
            ∑ i : Fin (r + 3), if i = j ∨ i = j - 1 then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [hentry i j, hcond i]
        _ = 2 := by
          have hpair : (Finset.univ.filter fun i : Fin (r + 3) ↦ i = j ∨ i = j - 1) =
              {j, j - 1} := by ext i; simp
          have h2 : (Finset.univ.filter fun i : Fin (r + 3) ↦ i = j ∨ i = j - 1).card = 2 := by
            rw [hpair, Finset.card_pair hne]
          simp [h2]

end TwoSumCharacterization

end Matrix
