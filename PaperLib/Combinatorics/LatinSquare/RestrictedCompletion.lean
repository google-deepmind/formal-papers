module

public import PaperLib.Combinatorics.LatinSquare.Avoidance

import PaperLib.Combinatorics.LatinSquare.DefectElimination
import PaperLib.Combinatorics.LatinSquare.ProlongedTemplate
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Andrén–Casselgren–Markström Sparse Restricted Completion Theorem and Consequences

This module proves the sparse restricted partial Latin square completion theorem of Andrén,
Casselgren, and Markström (2019) together with its finite-carrier transfer, large-order partial
avoidance corollary, linear cuboid layer-extension bound, and compatibility sharpness/base-case
theorems:

1. **Compatibility necessity and `k = 1` base-case witness
   (`IsCompatiblePartialArray.of_partialExtends_of_avoidsArray`,
   `not_exists_completion_avoidsArray_of_not_compatible`,
   `exists_latinSquare_avoidsArray_singleton_of_one_lt`)**: cellwise compatibility necessity and
   the `k = 1` cyclic-shift avoidance witness for every order `n > 1`, complementing the `< 1`
   threshold completion, symbol-sparsity counterexample, and `(Fin k → ZMod 2)` isotopy obstruction
   in `PaperLib.Combinatorics.LatinSquare.Avoidance`.
2. **Andrén–Casselgren–Markström theorem (`exists_restricted_completion_constants`)**: existence of
   positive constants `αc, βc > 0` such that on `Fin n` (`n > 0`), every `αc`-sparse partial Latin
   square `P` and compatible `βc`-sparse forbidden-symbol array `A` have a completion `L` avoiding
   `A`, proved by binary-prime prolonged abelian templates, isotopic violation averaging, and
   protected two-row routed column-swap defect elimination.
3. **Finite-carrier transfer, large-order partial avoidance, and linear layer extension
   (`exists_restricted_completion_constants_fintype`,
   `exists_latinSquare_avoidsPartial_of_large_order`,
   `exists_latinSquare_avoidsPartial_of_large_card`,
   `exists_linear_layer_bound_latinSquare_avoiding`)**: consequences transported to arbitrary
   nonempty finite carriers and specialized to `P = none`.

## Main declarations

- `IsCompatiblePartialArray.of_partialExtends_of_avoidsArray`,
  `not_exists_completion_avoidsArray_of_not_compatible`,
  `exists_latinSquare_avoidsArray_singleton_of_one_lt`
- `exists_restricted_completion_constants`
- `exists_restricted_completion_constants_fintype`
- `exists_latinSquare_avoidsPartial_of_large_order`,
  `exists_latinSquare_avoidsPartial_of_large_card`
- `exists_linear_layer_bound_latinSquare_avoiding`

## References

* Stijn Cambie, Ian M. Wanless, *Avoiding a partial Latin square with an isotope of a given
  Latin square*, arXiv:2610.20008 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Unconditional compatibility sharpness, `k = 1` base case, and carrier transport -/

section StandardAxiomResults

/-- Necessity of compatibility: if a Latin square `L` extends `P` and avoids `A`, then `P` and `A`
are compatible. -/
theorem IsCompatiblePartialArray.of_partialExtends_of_avoidsArray {α : Type*}
    {P : α → α → Option α} {A : α → α → Finset α} {L : LatinSquare α}
    (hExt : PartialExtends P L) (hAv : L.AvoidsArray A) :
    IsCompatiblePartialArray P A := by
  rw [isCompatiblePartialArray_iff]
  intro r c s hp
  exact partialExtends_iff.mp hExt r c s hp ▸ LatinSquare.avoidsArray_iff.mp hAv r c

/-- Sharpness of cell compatibility for restricted completion: when
`¬ IsCompatiblePartialArray P A`, no `L : LatinSquare α` simultaneously extends `P` and avoids
`A`. -/
theorem not_exists_completion_avoidsArray_of_not_compatible {α : Type*}
    {P : α → α → Option α} {A : α → α → Finset α}
    (hnc : ¬ IsCompatiblePartialArray P A) :
    ¬ ∃ L : LatinSquare α, PartialExtends P L ∧ L.AvoidsArray A :=
  fun ⟨_, hExt, hAv⟩ ↦ hnc (IsCompatiblePartialArray.of_partialExtends_of_avoidsArray hExt hAv)

/-- Nontrivial `k = 1` layer-extension base case under standard Lean axioms: for every integer
`n > 1` and every `L₀ : LatinSquare (Fin n)`, there exists `L : LatinSquare (Fin n)` avoiding the
singleton forbidden-symbol array `fun r c ↦ {L₀ r c}`. -/
theorem exists_latinSquare_avoidsArray_singleton_of_one_lt {n : ℕ} (hn : 1 < n)
    (L₀ : LatinSquare (Fin n)) :
    ∃ L : LatinSquare (Fin n), L.AvoidsArray (fun r c ↦ {L₀ r c}) :=
  ⟨L₀.principalIsotope (finRotate n) 1,
    LatinSquare.avoids_iff_avoidsArray_singleton.mp (L₀.avoids_principalIsotope_finRotate hn)⟩

private lemma isPartialLatinSquare_map_equiv {α β : Type*} (e : α ≃ β)
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    IsPartialLatinSquare (fun r c ↦ (P (e.symm r) (e.symm c)).map e) := by
  rw [isPartialLatinSquare_iff] at hP ⊢
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
    obtain rfl := e.injective heq
    exact e.symm.injective (hP.1 (e.symm r) (e.symm c₁) (e.symm c₂) s₂ hs₁ hs₂)
  · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
    obtain rfl := e.injective heq
    exact e.symm.injective (hP.2 (e.symm c) (e.symm r₁) (e.symm r₂) s₂ hs₁ hs₂)

private lemma rowFilledCount_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → α → Option α) (r : β) :
    rowFilledCount (fun r' c' ↦ (P (e.symm r') (e.symm c')).map e) r =
      rowFilledCount P (e.symm r) := by
  rw [rowFilledCount_def, rowFilledCount_def]
  refine Finset.card_bij (fun c _ ↦ e.symm c)
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun c' hc' ↦ ⟨e c', ?_, e.symm_apply_apply c'⟩)
  · rw [mem_filledColsInRow_iff] at hc ⊢
    exact fun hn ↦ hc (by simp [hn])
  · rw [mem_filledColsInRow_iff] at hc' ⊢
    simpa using hc'

private lemma colFilledCount_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → α → Option α) (c : β) :
    colFilledCount (fun r' c' ↦ (P (e.symm r') (e.symm c')).map e) c =
      colFilledCount P (e.symm c) := by
  rw [colFilledCount_def, colFilledCount_def]
  refine Finset.card_bij (fun r _ ↦ e.symm r)
    (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun r' hr' ↦ ⟨e r', ?_, e.symm_apply_apply r'⟩)
  · rw [mem_filledRowsInCol_iff] at hr ⊢
    exact fun hn ↦ hr (by simp [hn])
  · rw [mem_filledRowsInCol_iff] at hr' ⊢
    simpa using hr'

private lemma symFilledCount_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : α → α → Option α) (s : β) :
    symFilledCount (fun r' c' ↦ (P (e.symm r') (e.symm c')).map e) s =
      symFilledCount P (e.symm s) := by
  rw [symFilledCount_def, symFilledCount_def]
  refine Finset.card_bij (fun rc _ ↦ (e.symm rc.1, e.symm rc.2))
    (fun rc hrc ↦ ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
      Prod.ext (e.symm.injective (Prod.mk.inj h).1) (e.symm.injective (Prod.mk.inj h).2))
    (fun ⟨r', c'⟩ hrc' ↦
      ⟨(e r', e c'), ?_, Prod.ext (e.symm_apply_apply r') (e.symm_apply_apply c')⟩)
  · rcases Option.map_eq_some_iff.mp (Finset.mem_filter.mp hrc).2 with ⟨s₀, hs₀, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hs₀⟩
  · have hm := (Finset.mem_filter.mp hrc').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [hm]

private lemma isSparsePartialLatinSquare_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {αc : ℝ} {P : α → α → Option α}
    (hP : IsSparsePartialLatinSquare αc P) :
    IsSparsePartialLatinSquare αc (fun r c ↦ (P (e.symm r) (e.symm c)).map e) := by
  rw [isSparsePartialLatinSquare_iff] at hP ⊢
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  refine ⟨isPartialLatinSquare_map_equiv e hP.1, fun r ↦ ?_, fun c ↦ ?_, fun s ↦ ?_⟩
  · rw [rowFilledCount_map_equiv, hcard]; exact hP.2.1 (e.symm r)
  · rw [colFilledCount_map_equiv, hcard]; exact hP.2.2.1 (e.symm c)
  · rw [symFilledCount_map_equiv, hcard]; exact hP.2.2.2 (e.symm s)

private lemma arrayRowSymCount_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : α → α → Finset α) (r s : β) :
    arrayRowSymCount (fun r' c' ↦ (A (e.symm r') (e.symm c')).map e.toEmbedding) r s =
      arrayRowSymCount A (e.symm r) (e.symm s) := by
  rw [arrayRowSymCount_def, arrayRowSymCount_def]
  refine Finset.card_bij (fun c _ ↦ e.symm c)
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun c' hc' ↦ ⟨e c', ?_, e.symm_apply_apply c'⟩)
  · have hm := (Finset.mem_filter.mp hc).2
    rw [Finset.mem_map_equiv] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  · have hm := (Finset.mem_filter.mp hc').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm]⟩

private lemma arrayColSymCount_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : α → α → Finset α) (c s : β) :
    arrayColSymCount (fun r' c' ↦ (A (e.symm r') (e.symm c')).map e.toEmbedding) c s =
      arrayColSymCount A (e.symm c) (e.symm s) := by
  rw [arrayColSymCount_def, arrayColSymCount_def]
  refine Finset.card_bij (fun r _ ↦ e.symm r)
    (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun r' hr' ↦ ⟨e r', ?_, e.symm_apply_apply r'⟩)
  · have hm := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_map_equiv] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  · have hm := (Finset.mem_filter.mp hr').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm]⟩

private lemma isSparseForbiddenArray_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {βc : ℝ} {A : α → α → Finset α}
    (hA : IsSparseForbiddenArray βc A) :
    IsSparseForbiddenArray βc (fun r c ↦ (A (e.symm r) (e.symm c)).map e.toEmbedding) := by
  rw [isSparseForbiddenArray_iff] at hA ⊢
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  refine ⟨fun r c ↦ ?_, fun r s ↦ ?_, fun c s ↦ ?_⟩
  · rw [Finset.card_map, hcard]; exact hA.1 (e.symm r) (e.symm c)
  · rw [arrayRowSymCount_map_equiv, hcard]; exact hA.2.1 (e.symm r) (e.symm s)
  · rw [arrayColSymCount_map_equiv, hcard]; exact hA.2.2 (e.symm c) (e.symm s)

private lemma isCompatiblePartialArray_map_equiv {α β : Type*} (e : α ≃ β)
    {P : α → α → Option α} {A : α → α → Finset α} (hcomp : IsCompatiblePartialArray P A) :
    IsCompatiblePartialArray (fun r c ↦ (P (e.symm r) (e.symm c)).map e)
      (fun r c ↦ (A (e.symm r) (e.symm c)).map e.toEmbedding) := by
  rw [isCompatiblePartialArray_iff] at hcomp ⊢
  intro r c s hp hm
  rcases Option.map_eq_some_iff.mp hp with ⟨s', hs', rfl⟩
  rw [Finset.mem_map_equiv, e.symm_apply_apply] at hm
  exact hcomp (e.symm r) (e.symm c) s' hs' hm

end StandardAxiomResults

/-! ### Andrén–Casselgren–Markström sparse restricted completion theorem and corollaries -/

section RestrictedCompletionPillar

universe u

private lemma nat_le_div_of_cast_le_inv_mul {x n M : ℕ} (hM : 0 < M)
    (h : (x : ℝ) ≤ ((1 : ℝ) / (M : ℝ)) * (n : ℝ)) :
    x ≤ n / M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmul : (x : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
    calc (x : ℝ) * (M : ℝ)
        ≤ (((1 : ℝ) / (M : ℝ)) * (n : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right h hM_pos.le
      _ = (n : ℝ) * ((M : ℝ)⁻¹ * (M : ℝ)) := by rw [one_div]; ring
      _ = (n : ℝ) := by rw [inv_mul_cancel₀ hM_pos.ne', mul_one]
  have hnat : x * M ≤ n := (Nat.cast_le (α := ℝ)).mp (by push_cast; exact hmul)
  exact (Nat.le_div_iff_mul_le hM).mpr hnat

private lemma card_filledDom_le_card_mul {α : Type*} [Fintype α]
    {P : α → α → Option α} {k : ℕ} (hrow : ∀ r : α, rowFilledCount P r ≤ k)
    [DecidablePred (fun rc : α × α ↦ (P rc.1 rc.2).isSome)] :
    (Finset.univ.filter (fun rc : α × α ↦ (P rc.1 rc.2).isSome)).card ≤ Fintype.card α * k := by
  rw [Finset.filter_congr_decidable Finset.univ (fun rc : α × α ↦ (P rc.1 rc.2).isSome)]
  have hprod : (Finset.univ : Finset (α × α)) = Finset.univ ×ˢ Finset.univ :=
    Finset.univ_product_univ.symm
  have hsum : (Finset.univ.filter (fun rc : α × α ↦ (P rc.1 rc.2).isSome)).card =
      ∑ r : α, rowFilledCount P r := by
    rw [hprod]
    simp only [rowFilledCount_def, filledColsInRow_def, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hsum]
  calc ∑ r : α, rowFilledCount P r
      ≤ ∑ _r : α, k := Finset.sum_le_sum fun r _ ↦ hrow r
    _ = Fintype.card α * k := by simp

private lemma prolonged_budgets_of_large_order {n m D t : ℕ}
    (hm_pos : 0 < m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    (hn : 10 ^ 32 ≤ n) (hn_le : n ≤ 2048 * 2 ^ D)
    (ht_div : 24 * (t / m + 1) ≤ 2 ^ D) :
    30 ≤ D ∧ 24 * t ≤ m * 2 ^ D ∧ 0 < 2 ^ D / 10 ^ 8 ∧
      2000000 * (2 ^ D / 10 ^ 8 + 2 * (n / 10 ^ 32) + 80000) ≤ 2 ^ D ∧
      (n * (n / 10 ^ 32) + n * (2 * (n / 10 ^ 32))) *
          PaperLib.LatinSquare.defectStepCellBound m ≤
        (2 ^ D / 10 ^ 8) * (2 ^ D / 10 ^ 8) := by
  have hD48 : 48 ≤ D := by
    by_contra hlt
    have hpow : 2 ^ D ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) (by omega)
    have hn_bound : n ≤ 2048 * 2 ^ 47 := hn_le.trans (Nat.mul_le_mul_left 2048 hpow)
    have hlt_32 : 2048 * 2 ^ 47 < 10 ^ 32 := by decide
    exact not_lt_of_ge hn (lt_of_le_of_lt hn_bound hlt_32)
  have h2D48 : 2 ^ 48 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD48
  have ht_lt : t ≤ m * (t / m + 1) := by
    have hdm := Nat.div_add_mod t m
    have hmod := Nat.mod_lt t hm_pos
    rw [Nat.mul_add, mul_one]
    omega
  have ht_card : 24 * t ≤ m * 2 ^ D := by
    calc 24 * t
        ≤ 24 * (m * (t / m + 1)) := Nat.mul_le_mul_left 24 ht_lt
      _ = m * (24 * (t / m + 1)) := by ring
      _ ≤ m * 2 ^ D := Nat.mul_le_mul_left m ht_div
  let B := 2 ^ D / 10 ^ 8
  let k₀ := n / 10 ^ 32
  have hB_pos : 1 ≤ B :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 8)).mpr
      (by rw [one_mul]; exact (by decide : 10 ^ 8 ≤ 2 ^ 48).trans h2D48)
  have h80000_le_B : 80000 ≤ B :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 8)).mpr
      ((by decide : 80000 * 10 ^ 8 ≤ 2 ^ 48).trans h2D48)
  have hdiv_D : 10 ^ 8 * B + 2 ^ D % 10 ^ 8 = 2 ^ D := Nat.div_add_mod (2 ^ D) (10 ^ 8)
  have hmod_D : 2 ^ D % 10 ^ 8 ≤ 10 ^ 8 :=
    Nat.le_of_lt (Nat.mod_lt (2 ^ D) (by decide : 0 < 10 ^ 8))
  have h2D_le_2B : 2 ^ D ≤ 2 * 10 ^ 8 * B := by
    calc 2 ^ D
        = 10 ^ 8 * B + 2 ^ D % 10 ^ 8 := hdiv_D.symm
      _ ≤ 10 ^ 8 * B + 10 ^ 8 * 1 := by rw [mul_one]; exact Nat.add_le_add_left hmod_D _
      _ ≤ 10 ^ 8 * B + 10 ^ 8 * B :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (10 ^ 8) hB_pos) _
      _ = 2 * 10 ^ 8 * B := by ring
  have hn_le_B : n ≤ 10 ^ 12 * B := by
    calc n
        ≤ 2048 * 2 ^ D := hn_le
      _ ≤ 2048 * (2 * 10 ^ 8 * B) := Nat.mul_le_mul_left 2048 h2D_le_2B
      _ = 409600000000 * B := by ring
      _ ≤ 10 ^ 12 * B := Nat.mul_le_mul_right B (by decide)
  have hk0_mul : (k₀ * 10 ^ 20) * 10 ^ 12 ≤ B * 10 ^ 12 := by
    calc (k₀ * 10 ^ 20) * 10 ^ 12
        = k₀ * 10 ^ 32 := by ring
      _ ≤ n := Nat.div_mul_le_self n (10 ^ 32)
      _ ≤ 10 ^ 12 * B := hn_le_B
      _ = B * 10 ^ 12 := mul_comm _ _
  have hk0_le_B : k₀ * 10 ^ 20 ≤ B :=
    Nat.le_of_mul_le_mul_right hk0_mul (by decide : 0 < 10 ^ 12)
  have h2k0_le_B : 2 * k₀ ≤ B := by
    calc 2 * k₀
        = k₀ * 2 := mul_comm 2 k₀
      _ ≤ k₀ * 10 ^ 20 := Nat.mul_le_mul_left k₀ (by decide)
      _ ≤ B := hk0_le_B
  have hslack : 2000000 * (B + 2 * k₀ + 80000) ≤ 2 ^ D := by
    calc 2000000 * (B + 2 * k₀ + 80000)
        ≤ 2000000 * (B + B + B) :=
          Nat.mul_le_mul_left 2000000 (Nat.add_le_add (Nat.add_le_add_left h2k0_le_B B) h80000_le_B)
      _ = B * 6000000 := by ring
      _ ≤ B * 10 ^ 8 := Nat.mul_le_mul_left B (by decide)
      _ ≤ 2 ^ D := Nat.div_mul_le_self (2 ^ D) (10 ^ 8)
  have hm_le : m ≤ 1021 := by
    rcases hm_cases with rfl | ⟨_, _, hm1021⟩
    · decide
    · exact hm1021
  have hcell_le : PaperLib.LatinSquare.defectStepCellBound m ≤ 10 ^ 5 := by
    rw [PaperLib.LatinSquare.defectStepCellBound_eq]
    calc 72 * m + 3021
        ≤ 72 * 1021 + 3021 := Nat.add_le_add_right (Nat.mul_le_mul_left 72 hm_le) 3021
      _ ≤ 10 ^ 5 := by decide
  have hbudget : (n * k₀ + n * (2 * k₀)) * PaperLib.LatinSquare.defectStepCellBound m ≤ B * B := by
    calc (n * k₀ + n * (2 * k₀)) * PaperLib.LatinSquare.defectStepCellBound m
        = 3 * n * k₀ * PaperLib.LatinSquare.defectStepCellBound m := by ring
      _ ≤ 3 * (10 ^ 12 * B) * k₀ * 10 ^ 5 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_right k₀ (Nat.mul_le_mul_left 3 hn_le_B)) hcell_le
      _ = B * (k₀ * (3 * 10 ^ 17)) := by ring
      _ ≤ B * (k₀ * 10 ^ 20) :=
          Nat.mul_le_mul_left B (Nat.mul_le_mul_left k₀ (by decide))
      _ ≤ B * B := Nat.mul_le_mul_left B hk0_le_B
  exact ⟨by omega, ht_card, hB_pos, hslack, hbudget⟩

/-- **Andrén–Casselgren–Markström Sparse Restricted Completion Theorem**
(L. J. Andrén, C. J. Casselgren, and K. Markström, *Restricted completion of sparse partial Latin
squares*, Combinatorics, Probability and Computing **28** (2019), 675–695, Theorem 1.2): there
exist positive real constants `αc > 0` and `βc > 0` such that for every positive integer `n`, every
`αc`-sparse partial Latin square `P` on `Fin n` (with row, column, and symbol fill counts at most
`αc * n`), and every `βc`-sparse forbidden-symbol list array `A` on `Fin n` (with cell, row-symbol,
and column-symbol counts at most `βc * n`) compatible with `P`, there exists a Latin square
`L : LatinSquare (Fin n)` extending `P` and avoiding `A`. -/
theorem exists_restricted_completion_constants :
    ∃ αc βc : ℝ, 0 < αc ∧ 0 < βc ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (P : Fin n → Fin n → Option (Fin n))
          (A : Fin n → Fin n → Finset (Fin n)),
          IsSparsePartialLatinSquare αc P →
          IsSparseForbiddenArray βc A →
          IsCompatiblePartialArray P A →
          ∃ L : LatinSquare (Fin n), PartialExtends P L ∧ L.AvoidsArray A := by
  let M₀ : ℕ := 10 ^ 32
  have hM₀ : 0 < M₀ := by decide
  let c₀ : ℝ := (1 : ℝ) / (M₀ : ℝ)
  have hc₀ : 0 < c₀ := one_div_pos.mpr (Nat.cast_pos.mpr hM₀)
  refine ⟨c₀, c₀, hc₀, hc₀, fun n hn P A hP hA hcomp ↦ ?_⟩
  by_cases hn_small : n < M₀
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hlt : c₀ * (Fintype.card (Fin n) : ℝ) < 1 := by
      rw [Fintype.card_fin]
      calc c₀ * (n : ℝ)
          < c₀ * (M₀ : ℝ) := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hn_small) hc₀
        _ = 1 := one_div_mul_cancel (Nat.cast_ne_zero.mpr hM₀.ne')
    exact exists_completion_avoidsArray_of_lt_one hlt hlt hP hA
  · have hn_large : 10 ^ 32 ≤ n := Nat.le_of_not_lt hn_small
    have hn_ge : 262144 ≤ n := (by decide : 262144 ≤ 10 ^ 32).trans hn_large
    obtain ⟨m, D, t, hm_pos, hodd, hm_cases, _, hn_eq, hn_le, ht_le, ht_div⟩ :=
      LatinSquare.exists_binaryPrime_order_decomp hn_ge
    have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    obtain ⟨hD30, ht_card, hB_pos, hslack, hbudget⟩ :=
      prolonged_budgets_of_large_order hm_pos hm_cases hn_large hn_le ht_div
    obtain ⟨φ₂, hφ₂, hφ⟩ :=
      LatinSquare.exists_isAddOrthomorphism_zmod_prod_elemAbelianTwo hodd (by omega : 2 ≤ D)
    let S_snd : Finset (Fin D → ZMod 2) := LatinSquare.cosetShiftSndSet m D ht_le
    have hS_snd : 24 * S_snd.card ≤ 2 ^ D :=
      (Nat.mul_le_mul_left 24 (LatinSquare.card_cosetShiftSndSet_le ht_le)).trans ht_div
    let L_T : LatinSquare ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) :=
      LatinSquare.prolongAddLatinSquare hφ
        (LatinSquare.injective_cosetBalancedShift hm_pos ht_le)
        (LatinSquare.finCanonicalLatinSquare t)
    have hLT_clean : ∀ r c : ZMod m × (Fin D → ZMod 2), c.2 - φ₂ r.2 ∉ S_snd →
        L_T (Sum.inl r) (Sum.inl c) = Sum.inl (r + c) := fun r c hnot ↦
      LatinSquare.prolongAddLatinSquare_inl_inl_of_not_mem hφ _ _
        (LatinSquare.not_mem_prolongTransversalSet_of_sub_notMem ht_le φ₂ hnot)
    let Q := (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t
    have hcard_Q : Fintype.card Q = n := by
      dsimp only [Q]
      rw [Fintype.card_sum, Fintype.card_prod, ZMod.card, LatinSquare.card_vec_elemTwo,
        Fintype.card_fin, hn_eq]
    let e : Fin n ≃ Q := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hcard_Q.symm)
    let P_Q : Q → Q → Option Q := fun r c ↦ (P (e.symm r) (e.symm c)).map e
    let A_Q : Q → Q → Finset Q := fun r c ↦ (A (e.symm r) (e.symm c)).map e.toEmbedding
    have hPQ_sp : IsSparsePartialLatinSquare c₀ P_Q := isSparsePartialLatinSquare_map_equiv e hP
    have hAQ_sp : IsSparseForbiddenArray c₀ A_Q := isSparseForbiddenArray_map_equiv e hA
    have hcomp_Q : IsCompatiblePartialArray P_Q A_Q := isCompatiblePartialArray_map_equiv e hcomp
    let k₀ : ℕ := n / M₀
    have hPQ_row : ∀ r : Q, rowFilledCount P_Q r ≤ k₀ := fun r ↦
      nat_le_div_of_cast_le_inv_mul hM₀ (by have h := hPQ_sp.2.1 r; rwa [hcard_Q] at h)
    have hPQ_col : ∀ c : Q, colFilledCount P_Q c ≤ k₀ := fun c ↦
      nat_le_div_of_cast_le_inv_mul hM₀ (by have h := hPQ_sp.2.2.1 c; rwa [hcard_Q] at h)
    have hPQ_sym : ∀ s : Q, symFilledCount P_Q s ≤ k₀ := fun s ↦
      nat_le_div_of_cast_le_inv_mul hM₀ (by have h := hPQ_sp.2.2.2 s; rwa [hcard_Q] at h)
    have hAQ_bdd : IsBoundedForbiddenArray k₀ A_Q :=
      ⟨fun r c ↦ nat_le_div_of_cast_le_inv_mul hM₀
        (by have h := hAQ_sp.1 r c; rwa [hcard_Q] at h),
       fun r s ↦ nat_le_div_of_cast_le_inv_mul hM₀
        (by have h := hAQ_sp.2.1 r s; rwa [hcard_Q] at h),
       fun c s ↦ nat_le_div_of_cast_le_inv_mul hM₀
        (by have h := hAQ_sp.2.2 c s; rwa [hcard_Q] at h)⟩
    obtain ⟨σR, σC, σS, hviol_row, _, _⟩ :=
      LatinSquare.exists_isotopicPullback_bounded_violations L_T hAQ_bdd
    let P_p : Q → Q → Option Q := LatinSquare.isotopicPullbackPartial σR σC σS P_Q
    let A_p : Q → Q → Finset Q := LatinSquare.isotopicPullbackArray σR σC σS A_Q
    have hPp : IsPartialLatinSquare P_p :=
      LatinSquare.isPartialLatinSquare_isotopicPullbackPartial σR σC σS hPQ_sp.1
    have hPp_row_k0 : ∀ r : Q, rowFilledCount P_p r ≤ k₀ := fun r ↦ by
      rw [LatinSquare.rowFilledCount_isotopicPullbackPartial]
      exact hPQ_row (σR r)
    have hPp_row : ∀ r : Q, rowFilledCount P_p r ≤ 2 * k₀ := fun r ↦
      (hPp_row_k0 r).trans (by omega)
    have hPp_col : ∀ c : Q, colFilledCount P_p c ≤ 2 * k₀ := fun c ↦ by
      rw [LatinSquare.colFilledCount_isotopicPullbackPartial]
      exact (hPQ_col (σC c)).trans (by omega)
    have hPp_sym : ∀ s : Q, symFilledCount P_p s ≤ 2 * k₀ := fun s ↦ by
      rw [LatinSquare.symFilledCount_isotopicPullbackPartial]
      exact (hPQ_sym (σS s)).trans (by omega)
    have hAp_bdd : IsBoundedForbiddenArray (2 * k₀) A_p :=
      (LatinSquare.isBoundedForbiddenArray_isotopicPullbackArray σR σC σS hAQ_bdd).mono (by omega)
    have hcomp_p : IsCompatiblePartialArray P_p A_p :=
      LatinSquare.isCompatiblePartialArray_isotopicPullback σR σC σS hcomp_Q
    have hNP : (Finset.univ.filter (fun rc : Q × Q ↦ (P_p rc.1 rc.2).isSome)).card ≤ n * k₀ := by
      have hb := card_filledDom_le_card_mul hPp_row_k0
      rwa [hcard_Q] at hb
    have hNV : L_T.arrayViolationCount A_p ≤ n * (2 * k₀) := by
      rw [← L_T.sum_arrayRowViolations A_p]
      calc ∑ r : Q, L_T.arrayRowViolations A_p r
          ≤ ∑ _r : Q, 2 * k₀ := Finset.sum_le_sum fun r _ ↦ hviol_row r
        _ = Fintype.card Q * (2 * k₀) := by simp
        _ = n * (2 * k₀) := by rw [hcard_Q]
    obtain ⟨L_p, hExt_p, hAv_p⟩ :=
      LatinSquare.exists_latinSquare_extending_avoiding_prolonged
        hB_pos hD30 hodd hm_cases ht_card hφ₂ S_snd hS_snd L_T hLT_clean
        hPp hPp_row hPp_col hPp_sym hAp_bdd hcomp_p hslack hNP hNV hbudget
    let L_Q : LatinSquare Q := L_p.isotopicMap σR σC σS
    have hExt_Q : PartialExtends P_Q L_Q :=
      LatinSquare.partialExtends_isotopicMap_of_isotopicPullback σR σC σS hExt_p
    have hAv_Q : L_Q.AvoidsArray A_Q :=
      LatinSquare.avoidsArray_isotopicMap_of_isotopicPullback σR σC σS hAv_p
    refine ⟨L_Q.congr e.symm, partialExtends_iff.mpr fun r c s hp ↦ ?_,
      LatinSquare.avoidsArray_iff.mpr fun r c hm ↦ ?_⟩
    · have hp' : P_Q (e r) (e c) = some (e s) := by simp [P_Q, hp]
      simpa using congrArg e.symm (partialExtends_iff.mp hExt_Q (e r) (e c) (e s) hp')
    · rw [LatinSquare.congr_apply, Equiv.symm_symm] at hm
      exact LatinSquare.avoidsArray_iff.mp hAv_Q (e r) (e c) (by simp [A_Q, hm])

/-- Universe-polymorphic lift of `exists_restricted_completion_constants` to arbitrary nonempty
finite carriers `ι : Type u`. -/
theorem exists_restricted_completion_constants_fintype :
    ∃ αc βc : ℝ, 0 < αc ∧ 0 < βc ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (P : ι → ι → Option ι) (A : ι → ι → Finset ι),
        IsSparsePartialLatinSquare αc P →
        IsSparseForbiddenArray βc A →
        IsCompatiblePartialArray P A →
        ∃ L : LatinSquare ι, PartialExtends P L ∧ L.AvoidsArray A := by
  obtain ⟨αc, βc, hα, hβ, H⟩ := exists_restricted_completion_constants
  refine ⟨αc, βc, hα, hβ, fun {ι} _ _ _ P A hP hA hcomp ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨L', hExt', hAv'⟩ := H (Fintype.card ι) Fintype.card_pos
    (fun r c ↦ (P (e.symm r) (e.symm c)).map e)
    (fun r c ↦ (A (e.symm r) (e.symm c)).map e.toEmbedding)
    (isSparsePartialLatinSquare_map_equiv e hP)
    (isSparseForbiddenArray_map_equiv e hA)
    (isCompatiblePartialArray_map_equiv e hcomp)
  refine ⟨L'.congr e.symm, partialExtends_iff.mpr fun r c s hp ↦ ?_,
    LatinSquare.avoidsArray_iff.mpr fun r c hm ↦ ?_⟩
  · have hp' : (P (e.symm (e r)) (e.symm (e c))).map e = some (e s) := by simp [hp]
    simpa using congrArg e.symm (partialExtends_iff.mp hExt' (e r) (e c) (e s) hp')
  · rw [LatinSquare.congr_apply, Equiv.symm_symm] at hm
    exact LatinSquare.avoidsArray_iff.mp hAv' (e r) (e c) (by simp [hm])

/-- Large-order partial Latin square avoidance: there exists `N : ℕ` such that for all `n ≥ N`,
every partial Latin square `P` on `Fin n` is avoided by some `L : LatinSquare (Fin n)`. -/
theorem exists_latinSquare_avoidsPartial_of_large_order :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Fin n → Fin n → Option (Fin n)),
      IsPartialLatinSquare P →
      ∃ L : LatinSquare (Fin n), L.AvoidsPartial P := by
  obtain ⟨αc, βc, hα, hβ, H⟩ := exists_restricted_completion_constants
  refine ⟨max 1 ⌈1 / βc⌉₊, fun n hnN P hP ↦ ?_⟩
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hnN)
  have h1le : ((1 : ℕ) : ℝ) ≤ βc * Fintype.card (Fin n) := by
    have hceil : 1 / βc ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / βc)).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hnN))
    calc ((1 : ℕ) : ℝ) = βc * (1 / βc) := by rw [Nat.cast_one, mul_one_div_cancel hβ.ne']
      _ ≤ βc * n := mul_le_mul_of_nonneg_left hceil hβ.le
      _ = βc * Fintype.card (Fin n) := by rw [Fintype.card_fin]
  obtain ⟨L, _, hAv⟩ := H n hn (fun _ _ ↦ none) (fun r c ↦ (P r c).toFinset)
    (isSparsePartialLatinSquare_none_of_nonneg hα.le)
    (hP.isBoundedForbiddenArray_toFinset.isSparseForbiddenArray h1le)
    (isCompatiblePartialArray_none _)
  exact ⟨L, LatinSquare.avoidsPartial_iff_avoidsArray_toFinset.mpr hAv⟩

/-- Universe-polymorphic large-order partial Latin square avoidance on arbitrary finite carriers
`ι : Type u` of cardinality `Fintype.card ι ≥ N`. -/
theorem exists_latinSquare_avoidsPartial_of_large_card :
    ∃ N : ℕ, ∀ {ι : Type u} [Fintype ι], N ≤ Fintype.card ι →
      ∀ (P : ι → ι → Option ι), IsPartialLatinSquare P →
      ∃ L : LatinSquare ι, L.AvoidsPartial P := by
  obtain ⟨N, hN⟩ := exists_latinSquare_avoidsPartial_of_large_order
  refine ⟨N, fun {ι} _ hcard P hP ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨L', hAv'⟩ := hN (Fintype.card ι) hcard
    (fun r c ↦ (P (e.symm r) (e.symm c)).map e) (isPartialLatinSquare_map_equiv e hP)
  refine ⟨L'.congr e.symm, LatinSquare.avoidsPartial_iff.mpr fun r c s hp heq ↦ ?_⟩
  have hp' : (P (e.symm (e r)) (e.symm (e c))).map e = some (e s) := by simp [hp]
  have heq' : L' (e r) (e c) = e s := by
    simpa [LatinSquare.congr_apply] using congrArg e heq
  exact LatinSquare.avoidsPartial_iff.mp hAv' (e r) (e c) (e s) hp' heq'

/-- Linear layer-extension lower bound for Latin cuboids: there exists `βc > 0` such that for every
positive integer `n`, every `k : ℕ` with `(k : ℝ) ≤ βc * n`, and every family
`F : Fin k → LatinSquare (Fin n)`, some `L : LatinSquare (Fin n)` avoids `F m` for all `m`. -/
theorem exists_linear_layer_bound_latinSquare_avoiding :
    ∃ βc : ℝ, 0 < βc ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (k : ℕ), (k : ℝ) ≤ βc * (n : ℝ) →
          ∀ (F : Fin k → LatinSquare (Fin n)),
            ∃ L : LatinSquare (Fin n), ∀ m : Fin k, L.Avoids (F m) := by
  obtain ⟨αc, βc, hα, hβ, H⟩ := exists_restricted_completion_constants
  refine ⟨βc, hβ, fun n hn k hk F ↦ ?_⟩
  have hk' : (Fintype.card (Fin k) : ℝ) ≤ βc * Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hk
  obtain ⟨L, _, hAv⟩ := H n hn (fun _ _ ↦ none)
    (fun r c ↦ Finset.univ.image (fun m : Fin k ↦ F m r c))
    (isSparsePartialLatinSquare_none_of_nonneg hα.le)
    ((isBoundedForbiddenArray_image_apply F).isSparseForbiddenArray hk')
    (isCompatiblePartialArray_none _)
  refine ⟨L, fun m ↦ LatinSquare.avoids_iff.mpr fun r c heq ↦ ?_⟩
  exact LatinSquare.avoidsArray_iff.mp hAv r c
    (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, heq.symm⟩)

end RestrictedCompletionPillar
