module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Weighted Additive Representation Functions and Balanced Partitions

Reusable additive-combinatorial infrastructure on `Set ℕ` for Sárközy–Sós self-representation
counts, Yang–Chen weighted representation counts, balanced partitions in `Ψ_k`
(`Set.equalWeightedRepSet`), signed-indicator convolution telescoping, alternating half-open block
decompositions, and Qu's dilation-shift theorem:

1. **Self-representation counts (`Set.strictSumRepCount`, `Set.weakSumRepCount`)**: strictly
   (`a₁ < a₂`) and weakly (`a₁ ≤ a₂`) ordered pair counts summing to `n`, finiteness, monotonicity,
   and exact diagonal parity identities bridging to `A.sumRepCount A n`.
2. **Weighted representation counts (`Set.weightedRepCount`)**: counts of `(a₁, a₂) ∈ A × A` with
   `k₁ * a₁ + k₂ * a₂ = n`, symmetry, monotonicity, `r_{1,1} = R₁`, injective pair-counting lower
   bound, sharp upper bound `≤ n / k + 1`, and `liminf` / `limsup` bounds for `r_{1,k}(A, n) / n`.
3. **Balanced representations and `Ψ_k` (`Set.IsBalancedWeightedRep`, `Set.equalWeightedRepSet`)**:
   complement symmetry, non-membership of `∅` and `Set.univ` (`k ≥ 1`), signed indicator
   `Set.memSign`, linearized difference and step-`k` telescoping, eventual base-`k` complementation,
   Sárközy's `Ψ₁ = ∅`, infiniteness (`k ≥ 2`), and witness `Set.canonicalEqualWeightedRep`.
4. **Alternating block decompositions and Qu's theorem**: parity and boundary-flip characterizations
   of `A = ⋃ i, Set.Ico (t (2 * i)) (t (2 * i + 1))` for `StrictMono t`, uniqueness and existence
   for infinite co-infinite `A ⊆ ℕ`, Qu's theorem, and iterated power dilations.

## Main declarations

- `Set.strictSumRepCount`, `Set.weakSumRepCount`, `Set.strictSumRepCount_le_weakSumRepCount`,
  `Set.weakSumRepCount_le_sumRepCount`, `Set.weakSumRepCount_eq_strictSumRepCount_add_indicator`,
  `Set.sumRepCount_self_eq_two_mul_strictSumRepCount_add_indicator`.
- `Set.weightedRepCount`, `Set.card_le_weightedRepCount_of_injOn`,
  `Set.weightedRepCount_one_left_le_div_add_one`, `Set.limsup_weightedRepCount_one_left_div_le`,
  `Set.limsup_weightedRepCount_univ_one_left_div`,
  `Set.pos_liminf_weightedRepCount_one_left_div_iff`.
- `Set.IsBalancedWeightedRep`, `Set.equalWeightedRepSet`, `Set.memSign`,
  `Set.two_mul_weightedRepCount_sub_compl_sub_prev`, `Set.equalWeightedRepSet_one_eq_empty`,
  `Set.eventually_mem_iff_div_notMem_of_mem_equalWeightedRepSet`, `Nat.balancedWeightedSign`,
  `Set.canonicalEqualWeightedRep`, `Set.nonempty_equalWeightedRepSet`.
- `Set.exists_eq_block_succ_iff`, `Set.eq_of_strictMono_iUnion_Ico_eq`,
  `Set.exists_strictMono_iUnion_Ico_of_infinite_of_infinite_compl`,
  `Set.exists_odd_shift_eq_mul_of_mem_equalWeightedRepSet`, `Set.block_add_mul_eq_pow_mul`,
  `Set.mem_iff_even_add_of_mem_pow_mul_block_Ico`.

## References

* Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü, Yuhan Zhang, *Correct order on some certain
  weighted representation functions*, arXiv:2306.16820 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Sárközy–Sós self-representation functions and diagonal parity -/

section SelfRepCounts

private lemma finite_sum_le {P : ℕ × ℕ → Prop} (n : ℕ) (h : ∀ a b, P (a, b) → a + b = n) :
    {p : ℕ × ℕ | P p}.Finite :=
  ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset fun ⟨a, b⟩ hp ↦ by
    have := h a b hp; exact ⟨by simp; omega, by simp; omega⟩

/-- Number `R₂(A, n)` of strictly ordered pairs `(a₁, a₂) ∈ A × A` with `a₁ < a₂`, `a₁ + a₂ = n`. -/
noncomputable def strictSumRepCount (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}.ncard

theorem strictSumRepCount_def (A : Set ℕ) (n : ℕ) :
    A.strictSumRepCount n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}.ncard := rfl

/-- Number `R₃(A, n)` of weakly ordered pairs `(a₁, a₂) ∈ A × A` with `a₁ ≤ a₂`, `a₁ + a₂ = n`. -/
noncomputable def weakSumRepCount (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.ncard

theorem weakSumRepCount_def (A : Set ℕ) (n : ℕ) :
    A.weakSumRepCount n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.ncard := rfl

/-- Finiteness of the strictly ordered sum-representation pair set. -/
theorem finite_strictSumRepPairs (A : Set ℕ) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}.Finite :=
  finite_sum_le n fun _ _ h ↦ h.2.2.2

/-- Finiteness of the weakly ordered sum-representation pair set. -/
theorem finite_weakSumRepPairs (A : Set ℕ) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.Finite :=
  finite_sum_le n fun _ _ h ↦ h.2.2.2

@[simp, grind =] theorem strictSumRepCount_empty (n : ℕ) : (∅ : Set ℕ).strictSumRepCount n = 0 := by
  simp [strictSumRepCount_def]

@[simp, grind =] theorem weakSumRepCount_empty (n : ℕ) : (∅ : Set ℕ).weakSumRepCount n = 0 := by
  simp [weakSumRepCount_def]

/-- Subset monotonicity of `Set.strictSumRepCount`. -/
theorem strictSumRepCount_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    A.strictSumRepCount n ≤ B.strictSumRepCount n :=
  Set.ncard_le_ncard (fun _ ⟨h₁, h₂, hlt, hs⟩ ↦ ⟨hAB h₁, hAB h₂, hlt, hs⟩)
    (finite_strictSumRepPairs B n)

/-- Subset monotonicity of `Set.weakSumRepCount`. -/
theorem weakSumRepCount_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    A.weakSumRepCount n ≤ B.weakSumRepCount n :=
  Set.ncard_le_ncard (fun _ ⟨h₁, h₂, hle, hs⟩ ↦ ⟨hAB h₁, hAB h₂, hle, hs⟩)
    (finite_weakSumRepPairs B n)

/-- Positivity characterization for `Set.strictSumRepCount`. -/
theorem strictSumRepCount_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < A.strictSumRepCount n ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ < a₂ ∧ a₁ + a₂ = n := by
  rw [strictSumRepCount_def, Set.ncard_pos (finite_strictSumRepPairs A n)]
  exact ⟨fun ⟨⟨a₁, a₂⟩, h₁, h₂, hlt, hs⟩ ↦ ⟨a₁, h₁, a₂, h₂, hlt, hs⟩,
    fun ⟨a₁, h₁, a₂, h₂, hlt, hs⟩ ↦ ⟨(a₁, a₂), h₁, h₂, hlt, hs⟩⟩

/-- Positivity characterization for `Set.weakSumRepCount`. -/
theorem weakSumRepCount_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < A.weakSumRepCount n ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≤ a₂ ∧ a₁ + a₂ = n := by
  rw [weakSumRepCount_def, Set.ncard_pos (finite_weakSumRepPairs A n)]
  exact ⟨fun ⟨⟨a₁, a₂⟩, h₁, h₂, hle, hs⟩ ↦ ⟨a₁, h₁, a₂, h₂, hle, hs⟩,
    fun ⟨a₁, h₁, a₂, h₂, hle, hs⟩ ↦ ⟨(a₁, a₂), h₁, h₂, hle, hs⟩⟩

/-- Pointwise inequality `R₂(A, n) ≤ R₃(A, n)`. -/
theorem strictSumRepCount_le_weakSumRepCount (A : Set ℕ) (n : ℕ) :
    A.strictSumRepCount n ≤ A.weakSumRepCount n :=
  Set.ncard_le_ncard (fun _ ⟨h₁, h₂, hlt, hs⟩ ↦ ⟨h₁, h₂, hlt.le, hs⟩) (finite_weakSumRepPairs A n)

/-- Pointwise inequality `R₃(A, n) ≤ R₁(A, n)`. -/
theorem weakSumRepCount_le_sumRepCount (A : Set ℕ) (n : ℕ) :
    A.weakSumRepCount n ≤ A.sumRepCount A n := by
  rw [weakSumRepCount_def, sumRepCount_def]
  exact Set.ncard_le_ncard (fun _ ⟨h₁, h₂, _, hs⟩ ↦ ⟨h₁, h₂, hs⟩)
    (finite_sum_le n fun _ _ h ↦ h.2.2)

/-- Exact diagonal relation `R₃(A, n) = R₂(A, n) + 1_{2 ∣ n ∧ n / 2 ∈ A}`. -/
theorem weakSumRepCount_eq_strictSumRepCount_add_indicator (A : Set ℕ) (n : ℕ) :
    A.weakSumRepCount n =
      A.strictSumRepCount n + if 2 ∣ n then A.indicator 1 (n / 2) else 0 := by
  let Slt := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}
  let Seq := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2 ∧ p.1 + p.2 = n}
  have hpart : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n} = Slt ∪ Seq := by
    ext ⟨a₁, a₂⟩; simp only [Slt, Seq, Set.mem_ofPred_eq, Set.mem_union, le_iff_lt_or_eq]; tauto
  have hdisj : Disjoint Slt Seq :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, hlt, _⟩ ⟨_, _, heq, _⟩ ↦ ne_of_lt hlt heq
  rw [weakSumRepCount_def, strictSumRepCount_def, hpart, Set.ncard_union_eq hdisj
    (finite_strictSumRepPairs A n) (finite_sum_le n fun _ _ h ↦ h.2.2.2)]
  congr 1
  by_cases hdvd : 2 ∣ n
  · by_cases hmem : n / 2 ∈ A
    · have hSeq : Seq = {(n / 2, n / 2)} := by
        ext ⟨a₁, a₂⟩; simp only [Seq, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by omega, by omega⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨h₁ ▸ hmem, h₂ ▸ hmem, by omega, by omega⟩⟩
      simp [hSeq, hdvd, hmem]
    · have hSeq : Seq = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨a₁, a₂⟩ ⟨_, _, heq, _⟩ ↦ by
        dsimp only at heq; exact hmem (by rwa [show n / 2 = a₁ by omega])
      simp [hSeq, hdvd, hmem]
  · have hSeq : Seq = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨a₁, a₂⟩ ⟨_, _, heq, _⟩ ↦ by
      dsimp only at heq; exact hdvd ⟨a₁, by omega⟩
    simp [hSeq, hdvd]

/-- Exact sum decomposition `R₁(A, n) = R₂(A, n) + R₃(A, n)`. -/
theorem sumRepCount_self_eq_strictSumRepCount_add_weakSumRepCount (A : Set ℕ) (n : ℕ) :
    A.sumRepCount A n = A.strictSumRepCount n + A.weakSumRepCount n := by
  let Slt := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}
  let Sge := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 ≤ p.1 ∧ p.1 + p.2 = n}
  have hpart : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n} = Slt ∪ Sge := by
    ext ⟨a₁, a₂⟩; simp only [Slt, Sge, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨h₁, h₂, hs⟩ ↦ (lt_or_ge a₁ a₂).elim
        (fun hlt ↦ Or.inl ⟨h₁, h₂, hlt, hs⟩) (fun hge ↦ Or.inr ⟨h₁, h₂, hge, hs⟩),
      fun h ↦ h.elim (fun ⟨h₁, h₂, _, hs⟩ ↦ ⟨h₁, h₂, hs⟩) fun ⟨h₁, h₂, _, hs⟩ ↦ ⟨h₁, h₂, hs⟩⟩
  have hdisj : Disjoint Slt Sge :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, hlt, _⟩ ⟨_, _, hge, _⟩ ↦ not_le_of_gt hlt hge
  rw [sumRepCount_def, strictSumRepCount_def, weakSumRepCount_def, hpart, Set.ncard_union_eq hdisj
    (finite_strictSumRepPairs A n) (finite_sum_le n fun _ _ h ↦ h.2.2.2)]
  congr 1
  exact Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun ⟨_, _⟩ ⟨h₁, h₂, hge, hs⟩ ↦ ⟨h₂, h₁, hge, by dsimp only at *; omega⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun ⟨b₁, b₂⟩ ⟨h₁, h₂, hle, hs⟩ ↦ ⟨(b₂, b₁), ⟨h₂, h₁, hle, by dsimp only at *; omega⟩, rfl⟩)

/-- Exact diagonal parity relation `R₁(A, n) = 2 * R₂(A, n) + 1_{2 ∣ n ∧ n / 2 ∈ A}`. -/
theorem sumRepCount_self_eq_two_mul_strictSumRepCount_add_indicator (A : Set ℕ) (n : ℕ) :
    A.sumRepCount A n =
      2 * A.strictSumRepCount n + if 2 ∣ n then A.indicator 1 (n / 2) else 0 := by
  rw [sumRepCount_self_eq_strictSumRepCount_add_weakSumRepCount,
    weakSumRepCount_eq_strictSumRepCount_add_indicator]; omega

end SelfRepCounts

/-! ### 2. Yang–Chen weighted representation counts -/

section WeightedRepCount

/-- Yang–Chen `(k₁, k₂)`-weighted representation count
`r_{k₁, k₂}(A, n) = #{(a₁, a₂) ∈ A × A : k₁ * a₁ + k₂ * a₂ = n}`. -/
noncomputable def weightedRepCount (A : Set ℕ) (k₁ k₂ n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.ncard

theorem weightedRepCount_def (A : Set ℕ) (k₁ k₂ n : ℕ) :
    A.weightedRepCount k₁ k₂ n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.ncard :=
  rfl

@[simp, grind =] theorem weightedRepCount_empty (k₁ k₂ n : ℕ) :
    (∅ : Set ℕ).weightedRepCount k₁ k₂ n = 0 := by simp [weightedRepCount_def]

/-- Weight symmetry `r_{k₁, k₂}(A, n) = r_{k₂, k₁}(A, n)`. -/
theorem weightedRepCount_comm (A : Set ℕ) (k₁ k₂ n : ℕ) :
    A.weightedRepCount k₁ k₂ n = A.weightedRepCount k₂ k₁ n := by
  rw [weightedRepCount_def, weightedRepCount_def]
  exact Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun ⟨a₁, a₂⟩ ⟨h₁, h₂, hs⟩ ↦ ⟨h₂, h₁, by dsimp only at hs ⊢; omega⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun ⟨b₁, b₂⟩ ⟨h₁, h₂, hs⟩ ↦ ⟨(b₂, b₁), ⟨h₂, h₁, by dsimp only at hs ⊢; omega⟩, rfl⟩)

@[simp, grind =] theorem weightedRepCount_one_one (A : Set ℕ) (n : ℕ) :
    A.weightedRepCount 1 1 n = A.sumRepCount A n := by simp [weightedRepCount_def, sumRepCount_def]

/-- Finiteness of the `(k₁, k₂)`-weighted representation pair set for `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem finite_weightedRepPairs (A : Set ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.Finite := by
  refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset fun ⟨a₁, a₂⟩ ⟨_, _, hsum⟩ ↦ ?_
  dsimp only at hsum
  have := Nat.le_mul_of_pos_left a₁ hk₁; have := Nat.le_mul_of_pos_left a₂ hk₂
  exact ⟨by simp; omega, by simp; omega⟩

/-- Positivity characterization for `Set.weightedRepCount` when `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem weightedRepCount_pos_iff {A : Set ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {n : ℕ} :
    0 < A.weightedRepCount k₁ k₂ n ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, k₁ * a₁ + k₂ * a₂ = n := by
  rw [weightedRepCount_def, Set.ncard_pos (finite_weightedRepPairs A hk₁ hk₂ n)]
  exact ⟨fun ⟨⟨a₁, a₂⟩, h₁, h₂, hs⟩ ↦ ⟨a₁, h₁, a₂, h₂, hs⟩,
    fun ⟨a₁, h₁, a₂, h₂, hs⟩ ↦ ⟨(a₁, a₂), h₁, h₂, hs⟩⟩

/-- Subset monotonicity of `Set.weightedRepCount` for `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem weightedRepCount_mono {A B : Set ℕ} (hAB : A ⊆ B) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    A.weightedRepCount k₁ k₂ n ≤ B.weightedRepCount k₁ k₂ n :=
  Set.ncard_le_ncard (fun _ ⟨ha₁, ha₂, hs⟩ ↦ ⟨hAB ha₁, hAB ha₂, hs⟩)
    (finite_weightedRepPairs B hk₁ hk₂ n)

/-- **Injective pair-counting lower-bound principle**: if `f : ℕ → ℕ × ℕ` is injective on `S`
and sends every `q ∈ S` to a valid `(1, k)`-representation pair of `n` in `A` (`1 ≤ k`), then
`S.card ≤ A.weightedRepCount 1 k n`. -/
theorem card_le_weightedRepCount_of_injOn {A : Set ℕ} {k n : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} {f : ℕ → ℕ × ℕ} (hinj : Set.InjOn f (S : Set ℕ))
    (hmem : ∀ q ∈ S, (f q).1 ∈ A ∧ (f q).2 ∈ A ∧ (f q).1 + k * (f q).2 = n) :
    S.card ≤ A.weightedRepCount 1 k n := by
  rw [weightedRepCount_def]
  have himg : f '' (S : Set ℕ) ⊆ {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 1 * p.1 + k * p.2 = n} := by
    rintro _ ⟨q, hq, rfl⟩; obtain ⟨h₁, h₂, hs⟩ := hmem q hq; exact ⟨h₁, h₂, by simpa using hs⟩
  have hcard : (f '' (S : Set ℕ)).ncard = S.card := by rw [hinj.ncard_image, Set.ncard_coe_finset]
  exact hcard ▸ Set.ncard_le_ncard himg (finite_weightedRepPairs A le_rfl hk n)

/-- Single-parameter index representation of `A.weightedRepCount 1 k n` for `1 ≤ k`. -/
theorem weightedRepCount_one_left_eq_ncard (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    A.weightedRepCount 1 k n = {j : ℕ | j ≤ n / k ∧ n - k * j ∈ A ∧ j ∈ A}.ncard := by
  rw [weightedRepCount_def]; refine Set.ncard_congr (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂, hs⟩; dsimp only at hs ⊢
    have hk_le : a₂ * k ≤ n := by rw [mul_comm]; omega
    exact ⟨(Nat.le_div_iff_mul_le hk).mpr hk_le, by rwa [show n - k * a₂ = a₁ by omega], ha₂⟩
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ h; dsimp only at h₁ h₂ h
    subst h; exact Prod.ext (by omega) rfl
  · intro j ⟨hj_le, hsub, hjA⟩
    have hk_le : k * j ≤ n := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hk).mp hj_le
    exact ⟨(n - k * j, j), ⟨hsub, hjA, by dsimp only; omega⟩, rfl⟩

@[simp] theorem weightedRepCount_univ_one_left {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Set.univ : Set ℕ).weightedRepCount 1 k n = n / k + 1 := by
  rw [weightedRepCount_one_left_eq_ncard Set.univ hk n]
  have heq : {j : ℕ | j ≤ n / k ∧ n - k * j ∈ (Set.univ : Set ℕ) ∧ j ∈ (Set.univ : Set ℕ)} =
      ((Finset.Iic (n / k) : Finset ℕ) : Set ℕ) := by ext j; simp
  rw [heq, Set.ncard_coe_finset, Nat.card_Iic]

/-- Universal upper bound `A.weightedRepCount 1 k n ≤ n / k + 1` for `1 ≤ k`. -/
theorem weightedRepCount_one_left_le_div_add_one (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    A.weightedRepCount 1 k n ≤ n / k + 1 := by
  simpa [weightedRepCount_univ_one_left hk n] using
    weightedRepCount_mono (Set.subset_univ A) le_rfl hk n

end WeightedRepCount

/-! ### 3. Asymptotic `liminf` / `limsup` infrastructure for `r_{1, k}(A, n) / n` -/

section Asymptotics

/-- Nonnegativity of `(A.weightedRepCount 1 k n : ℝ) / n`. -/
theorem weightedRepCount_one_left_div_nonneg (A : Set ℕ) (k n : ℕ) :
    0 ≤ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ) := by positivity

/-- Upper bound `(A.weightedRepCount 1 k n : ℝ) / n ≤ 1 / k + 1 / n` for `1 ≤ k` and `1 ≤ n`. -/
theorem weightedRepCount_one_left_div_le_inv_add_inv (A : Set ℕ) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (A.weightedRepCount 1 k n : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ) + 1 / (n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcount : (A.weightedRepCount 1 k n : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by
    exact_mod_cast weightedRepCount_one_left_le_div_add_one A hk n
  have hdiv_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
  calc (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)
      ≤ (((n / k : ℕ) : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right hcount hn_pos.le
    _ ≤ ((n : ℝ) / (k : ℝ) + 1) / (n : ℝ) := by gcongr
    _ = 1 / (k : ℝ) + 1 / (n : ℝ) := by
        rw [add_div, div_div, mul_comm (k : ℝ) (n : ℝ), ← div_div, div_self hn_pos.ne']

/-- Uniform upper bound `(A.weightedRepCount 1 k n : ℝ) / n ≤ 2` for `1 ≤ k` and all `n : ℕ`. -/
theorem weightedRepCount_one_left_div_le_two (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (A.weightedRepCount 1 k n : ℝ) / (n : ℝ) ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have h1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
    have h2 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
    linarith [weightedRepCount_one_left_div_le_inv_add_inv A hk hn]

private lemma weightedRepCount_one_zero_le_ncard (A : Set ℕ) (n : ℕ) :
    A.weightedRepCount 1 0 n ≤ A.ncard := by
  rw [weightedRepCount_def]
  let P := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 1 * p.1 + 0 * p.2 = n}
  change P.ncard ≤ A.ncard
  rcases A.finite_or_infinite with hfin | hinf
  · have hinj : Set.InjOn Prod.snd P := fun ⟨_, _⟩ ⟨_, _, h₁⟩ ⟨_, _⟩ ⟨_, _, h₂⟩ h ↦ by
      dsimp only at h₁ h₂ h; exact Prod.ext (by omega) h
    exact hinj.ncard_image.symm.trans_le
      (Set.ncard_le_ncard (fun _ ⟨⟨_, _⟩, ⟨_, h₂, _⟩, rfl⟩ ↦ h₂) hfin)
  · rw [hinf.ncard]
    by_cases hnA : n ∈ A
    · have hp_inf : P.Infinite := by
        refine (hinf.image (f := fun a₂ ↦ (n, a₂)) fun _ _ _ _ h ↦ congrArg Prod.snd h).mono ?_
        rintro _ ⟨a₂, ha₂, rfl⟩; exact ⟨hnA, ha₂, by simp⟩
      exact hp_inf.ncard.le
    · have hp_emp : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨a₁, _⟩ ⟨ha₁, _, _⟩ ↦
        hnA (by rwa [show n = a₁ by omega])
      simp [hp_emp]

/-- Upper boundedness along `Filter.atTop` of `(A.weightedRepCount 1 k n : ℝ) / n` for `1 ≤ k`. -/
theorem isBoundedUnder_le_weightedRepCount_one_left_div (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) :=
  ⟨2, Filter.eventually_map.mpr (.of_forall (weightedRepCount_one_left_div_le_two A hk))⟩

private lemma isBoundedUnder_le_weightedRepCount_one_left_div_all (A : Set ℕ) (k : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨(A.ncard : ℝ), Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, ?_⟩)⟩
    intro n hn
    have hle : (A.weightedRepCount 1 0 n : ℝ) ≤ (A.ncard : ℝ) := by
      exact_mod_cast weightedRepCount_one_zero_le_ncard A n
    exact (div_le_self (by positivity) (by exact_mod_cast hn)).trans hle
  · exact isBoundedUnder_le_weightedRepCount_one_left_div A hk

/-- Lower boundedness along `Filter.atTop` of `(A.weightedRepCount 1 k n : ℝ) / n`. -/
theorem isBoundedUnder_ge_weightedRepCount_one_left_div (A : Set ℕ) (k : ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (.of_forall (weightedRepCount_one_left_div_nonneg A k))⟩

/-- `IsCoboundedUnder (· ≤ ·)` along `Filter.atTop` for `(A.weightedRepCount 1 k n : ℝ) / n`. -/
theorem isCoboundedUnder_le_weightedRepCount_one_left_div (A : Set ℕ) (k : ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) :=
  (isBoundedUnder_ge_weightedRepCount_one_left_div A k).isCobounded_le

/-- `IsCoboundedUnder (· ≥ ·)` along `Filter.atTop` for `(A.weightedRepCount 1 k n : ℝ) / n`. -/
theorem isCoboundedUnder_ge_weightedRepCount_one_left_div (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) :=
  (isBoundedUnder_le_weightedRepCount_one_left_div A hk).isCobounded_ge

/-- Sharp asymptotic upper bound `limsup (r_{1, k}(A, n) / n) ≤ 1 / k` for `1 ≤ k`. -/
theorem limsup_weightedRepCount_one_left_div_le (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Filter.limsup (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ≤
      1 / (k : ℝ) := by
  refine (Filter.limsup_le_iff (isCoboundedUnder_le_weightedRepCount_one_left_div A k)
    (isBoundedUnder_le_weightedRepCount_one_left_div A hk)).mpr fun y hy ↦ ?_
  have hε : 0 < y - 1 / (k : ℝ) := sub_pos.mpr hy
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - 1 / (k : ℝ)))
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hgt : 1 / (y - 1 / (k : ℝ)) < (n : ℝ) := hN.trans_le (by exact_mod_cast le_of_max_le_left hn)
  have hinv_lt : 1 / (n : ℝ) < y - 1 / (k : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mpr (((div_lt_iff₀ hε).mp hgt).trans_eq (mul_comm _ _))
  linarith [weightedRepCount_one_left_div_le_inv_add_inv A hk hn1]

/-- Attainment of the upper limit `limsup (r_{1, k}(ℕ, n) / n) = 1 / k` for `1 ≤ k`. -/
theorem limsup_weightedRepCount_univ_one_left_div {k : ℕ} (hk : 1 ≤ k) :
    Filter.limsup (fun n : ℕ ↦ ((Set.univ : Set ℕ).weightedRepCount 1 k n : ℝ) / (n : ℝ))
      Filter.atTop = 1 / (k : ℝ) := by
  refine le_antisymm (limsup_weightedRepCount_one_left_div_le Set.univ hk) ?_
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
    (isBoundedUnder_le_weightedRepCount_one_left_div Set.univ hk)
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [weightedRepCount_univ_one_left hk n, div_le_div_iff₀ (Nat.cast_pos.mpr hk)
    (Nat.cast_pos.mpr hn), one_mul]
  have hlt : n < (n / k + 1) * k := by rw [add_one_mul]; exact Nat.lt_div_mul_add hk
  exact_mod_cast hlt.le

/-- An eventual linear lower bound `c * n - C ≤ r_{1, k}(A, n)` with `0 < c` implies
`0 < liminf_{n → ∞} r_{1, k}(A, n) / n`. -/
theorem pos_liminf_weightedRepCount_one_left_div_of_eventually_ge {A : Set ℕ} {k : ℕ}
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) - C ≤ (A.weightedRepCount 1 k n : ℝ)) :
    0 < Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop := by
  have hbdd := isBoundedUnder_le_weightedRepCount_one_left_div_all A k
  refine lt_of_lt_of_le (half_pos hc) (Filter.le_liminf_of_le hbdd.isCobounded_ge ?_)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 * |C| / c)
  refine Filter.eventually_atTop.mpr ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn1 : N₁ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hmul : 2 * |C| ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp (hN₁.trans (by exact_mod_cast hn1))
  rw [le_div_iff₀ (Nat.cast_pos.mpr (le_of_max_le_right hn))]
  linarith [hN₀ n hn0, le_abs_self C]

/-- Conversely, `0 < liminf_{n → ∞} r_{1, k}(A, n) / n` yields `c > 0` such that
`c * n ≤ r_{1, k}(A, n)` eventually. -/
theorem exists_pos_eventually_le_of_pos_liminf_weightedRepCount_one_left_div {A : Set ℕ} {k : ℕ}
    (h : 0 < Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ≤ (A.weightedRepCount 1 k n : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)
  have hev := Filter.eventually_lt_of_lt_liminf (by linarith : Filter.liminf f Filter.atTop / 2 <
    Filter.liminf f Filter.atTop) (isBoundedUnder_ge_weightedRepCount_one_left_div A k)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Filter.liminf f Filter.atTop / 2, half_pos h, Filter.eventually_atTop.mpr ⟨max N 1, ?_⟩⟩
  exact fun n hn ↦ (le_div_iff₀ (Nat.cast_pos.mpr (le_of_max_le_right hn))).mp
    (hN n (le_of_max_le_left hn)).le

/-- Equivalence between `0 < liminf_{n → ∞} r_{1, k}(A, n) / n` and existence of `c > 0`, `C ≥ 0`
with `c * n - C ≤ r_{1, k}(A, n)` eventually. -/
theorem pos_liminf_weightedRepCount_one_left_div_iff {A : Set ℕ} {k : ℕ} :
    0 < Filter.liminf (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ↔
      ∃ c > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) - C ≤ (A.weightedRepCount 1 k n : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hc, _, _, hev⟩ ↦
    pos_liminf_weightedRepCount_one_left_div_of_eventually_ge hc hev⟩
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_le_of_pos_liminf_weightedRepCount_one_left_div h
  exact ⟨c, hc, 0, le_rfl, hev.mono fun _ hn ↦ by simpa using hn⟩

end Asymptotics

/-! ### 4. Asymptotically balanced weighted representations and the Yang–Chen class `Ψ_k` -/

section BalancedWeightedRep

/-- `A.IsBalancedWeightedRep k₁ k₂` states that `r_{k₁, k₂}(A, n) = r_{k₁, k₂}(ℕ \ A, n)` holds
for all sufficiently large natural numbers `n`. -/
def IsBalancedWeightedRep (A : Set ℕ) (k₁ k₂ : ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, A.weightedRepCount k₁ k₂ n = Aᶜ.weightedRepCount k₁ k₂ n

theorem isBalancedWeightedRep_def (A : Set ℕ) (k₁ k₂ : ℕ) :
    A.IsBalancedWeightedRep k₁ k₂ =
      ∀ᶠ n in Filter.atTop, A.weightedRepCount k₁ k₂ n = Aᶜ.weightedRepCount k₁ k₂ n := rfl

theorem isBalancedWeightedRep_iff {A : Set ℕ} {k₁ k₂ : ℕ} :
    A.IsBalancedWeightedRep k₁ k₂ ↔
      ∃ N : ℕ, ∀ n ≥ N, A.weightedRepCount k₁ k₂ n = Aᶜ.weightedRepCount k₁ k₂ n :=
  Filter.eventually_atTop

/-- Weight symmetry of `Set.IsBalancedWeightedRep`. -/
theorem IsBalancedWeightedRep.symm {A : Set ℕ} {k₁ k₂ : ℕ} (h : A.IsBalancedWeightedRep k₁ k₂) :
    A.IsBalancedWeightedRep k₂ k₁ :=
  h.mono fun _ hn ↦ by rw [weightedRepCount_comm, hn, weightedRepCount_comm]

/-- Weight-commutativity equivalence for `Set.IsBalancedWeightedRep`. -/
theorem isBalancedWeightedRep_comm (A : Set ℕ) (k₁ k₂ : ℕ) :
    A.IsBalancedWeightedRep k₁ k₂ ↔ A.IsBalancedWeightedRep k₂ k₁ := ⟨.symm, .symm⟩

@[simp, grind =] theorem isBalancedWeightedRep_compl_iff {A : Set ℕ} {k₁ k₂ : ℕ} :
    Aᶜ.IsBalancedWeightedRep k₁ k₂ ↔ A.IsBalancedWeightedRep k₁ k₂ := by
  simp only [isBalancedWeightedRep_def, compl_compl, eq_comm]

/-- The Yang–Chen family `Ψ_k` of subsets `A ⊆ ℕ` whose `(1, k)`-weighted representation counts
eventually coincide with those of `ℕ \ A`. -/
def equalWeightedRepSet (k : ℕ) : Set (Set ℕ) := {A : Set ℕ | A.IsBalancedWeightedRep 1 k}

theorem equalWeightedRepSet_def (k : ℕ) :
    equalWeightedRepSet k = {A : Set ℕ | A.IsBalancedWeightedRep 1 k} := rfl

@[simp, grind =] theorem mem_equalWeightedRepSet_iff {A : Set ℕ} {k : ℕ} :
    A ∈ equalWeightedRepSet k ↔ A.IsBalancedWeightedRep 1 k := Iff.rfl

/-- Complement symmetry `Aᶜ ∈ Ψ_k ↔ A ∈ Ψ_k`. -/
@[grind =] theorem compl_mem_equalWeightedRepSet_iff {A : Set ℕ} {k : ℕ} :
    Aᶜ ∈ equalWeightedRepSet k ↔ A ∈ equalWeightedRepSet k := isBalancedWeightedRep_compl_iff

/-- `∅` does not belong to `Ψ_k` for any `1 ≤ k`. -/
theorem empty_notMem_equalWeightedRepSet {k : ℕ} (hk : 1 ≤ k) :
    (∅ : Set ℕ) ∉ equalWeightedRepSet k := by
  rw [mem_equalWeightedRepSet_iff, isBalancedWeightedRep_iff]
  rintro ⟨N, hN⟩; have h := hN N le_rfl; simp [weightedRepCount_univ_one_left hk N] at h

/-- `Set.univ` (`ℕ`) does not belong to `Ψ_k` for any `1 ≤ k`. -/
theorem univ_notMem_equalWeightedRepSet {k : ℕ} (hk : 1 ≤ k) :
    (Set.univ : Set ℕ) ∉ equalWeightedRepSet k := fun h ↦ by
  have hcomp := compl_mem_equalWeightedRepSet_iff.mpr h
  rw [compl_univ] at hcomp; exact empty_notMem_equalWeightedRepSet hk hcomp

end BalancedWeightedRep

/-! ### 5. Signed membership, step-`k` telescoping, Sárközy's obstruction, and `Ψ_k ≠ ∅` -/

section SignedTelescoping

/-- Signed membership indicator `A.memSign m ∈ {-1, 1}`, equal to `1` when `m ∈ A` and `-1` when
`m ∉ A`. -/
noncomputable def memSign (A : Set ℕ) (m : ℕ) : ℤ := by classical exact if m ∈ A then 1 else -1

theorem memSign_def (A : Set ℕ) (m : ℕ) :
    A.memSign m = (by classical exact if m ∈ A then 1 else -1) := rfl

@[simp, grind =] theorem memSign_of_mem {A : Set ℕ} {m : ℕ} (h : m ∈ A) : A.memSign m = 1 := by
  classical simp [memSign_def, h]

@[simp, grind =] theorem memSign_of_notMem {A : Set ℕ} {m : ℕ} (h : m ∉ A) : A.memSign m = -1 := by
  classical simp [memSign_def, h]

@[simp, grind =] theorem memSign_compl (A : Set ℕ) (m : ℕ) : Aᶜ.memSign m = -A.memSign m := by
  by_cases hm : m ∈ A <;> simp [hm]

@[grind =] theorem memSign_empty (m : ℕ) : (∅ : Set ℕ).memSign m = -1 := by simp

@[grind =] theorem memSign_univ (m : ℕ) : (Set.univ : Set ℕ).memSign m = 1 := by simp

/-- `A.memSign m` takes values in `{1, -1}`. -/
theorem memSign_eq_one_or_neg_one (A : Set ℕ) (m : ℕ) : A.memSign m = 1 ∨ A.memSign m = -1 := by
  by_cases hm : m ∈ A <;> simp [hm]

/-- Two signed membership values sum to `0` if and only if exactly one argument lies in `A`. -/
theorem memSign_add_eq_zero_iff {A : Set ℕ} {x y : ℕ} :
    A.memSign x + A.memSign y = 0 ↔ (x ∈ A ↔ y ∉ A) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

private lemma weightedRepCount_one_left_cast_int (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (A.weightedRepCount 1 k n : ℤ) =
      ∑ j ∈ Finset.range (n / k + 1),
        by classical exact if n - k * j ∈ A ∧ j ∈ A then (1 : ℤ) else 0 := by
  classical
  rw [weightedRepCount_one_left_eq_ncard A hk n]
  have heq : {j : ℕ | j ≤ n / k ∧ n - k * j ∈ A ∧ j ∈ A} =
      (((Finset.range (n / k + 1)).filter fun j ↦ n - k * j ∈ A ∧ j ∈ A : Finset ℕ) : Set ℕ) := by
    ext j; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ ⟨Nat.lt_succ_of_le h.1, h.2⟩, fun h ↦ ⟨Nat.le_of_lt_succ h.1, h.2⟩⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : n - k * j ∈ A ∧ j ∈ A <;> simp [h]

/-- **Linearized convolution parity formula**:
`2 * (r_{1, k}(A, n) - r_{1, k}(Aᶜ, n)) = ∑_{j = 0}^{n / k} (ε_A(n - k * j) + ε_A(j))`. -/
theorem two_mul_weightedRepCount_sub_compl (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    2 * ((A.weightedRepCount 1 k n : ℤ) - (Aᶜ.weightedRepCount 1 k n : ℤ)) =
      ∑ j ∈ Finset.range (n / k + 1), (A.memSign (n - k * j) + A.memSign j) := by
  rw [weightedRepCount_one_left_cast_int A hk n, weightedRepCount_one_left_cast_int Aᶜ hk n,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  classical by_cases h₁ : n - k * j ∈ A <;> by_cases h₂ : j ∈ A <;> simp [h₁, h₂]

/-- **Step-`k` telescoping identity** (`1 ≤ k`, `k ≤ n`):
`2 * Δ(n) - 2 * Δ(n - k) = ε_A(n) + ε_A(n / k)`. -/
theorem two_mul_weightedRepCount_sub_compl_sub_prev (A : Set ℕ) {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    2 * ((A.weightedRepCount 1 k n : ℤ) - (Aᶜ.weightedRepCount 1 k n : ℤ)) -
      2 * ((A.weightedRepCount 1 k (n - k) : ℤ) - (Aᶜ.weightedRepCount 1 k (n - k) : ℤ)) =
      A.memSign n + A.memSign (n / k) := by
  rw [two_mul_weightedRepCount_sub_compl A hk n, two_mul_weightedRepCount_sub_compl A hk (n - k),
    ← Nat.div_eq_sub_div hk hkn, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_succ' (fun j ↦ A.memSign (n - k * j)) (n / k),
    Finset.sum_range_succ (fun j ↦ A.memSign j) (n / k),
    Finset.sum_congr rfl fun i (_ : i ∈ Finset.range (n / k)) ↦
      congrArg A.memSign (by rw [Nat.mul_succ, add_comm, ← Nat.sub_sub])]
  simp only [mul_zero, Nat.sub_zero]; ring

/-- **Eventual base-`k` complementation**: for `1 ≤ k` and `A ∈ Ψ_k`, `n ∈ A ↔ n / k ∉ A`
eventually. -/
theorem eventually_mem_iff_div_notMem_of_mem_equalWeightedRepSet {k : ℕ} (hk : 1 ≤ k)
    {A : Set ℕ} (hA : A ∈ equalWeightedRepSet k) : ∀ᶠ n in Filter.atTop, (n ∈ A ↔ n / k ∉ A) := by
  obtain ⟨N₀, hN₀⟩ := isBalancedWeightedRep_iff.mp hA
  refine Filter.eventually_atTop.mpr ⟨N₀ + k, fun n hn ↦ memSign_add_eq_zero_iff.mp ?_⟩
  have htel := two_mul_weightedRepCount_sub_compl_sub_prev A hk (by omega : k ≤ n)
  rw [hN₀ n (by omega), hN₀ (n - k) (by omega)] at htel; linarith

/-- **Sárközy's obstruction**: `Ψ₁ = ∅`. -/
@[simp] theorem equalWeightedRepSet_one_eq_empty : equalWeightedRepSet 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hA ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (eventually_mem_iff_div_notMem_of_mem_equalWeightedRepSet le_rfl hA)
    have h := hN N le_rfl; rw [Nat.div_one] at h; exact iff_not_self h

/-- Every `A ∈ Ψ_k` (`2 ≤ k`) is infinite. -/
theorem infinite_of_mem_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : A ∈ equalWeightedRepSet k) : A.Infinite := by
  by_contra hfin_not; obtain ⟨M, hM⟩ := (Set.not_infinite.mp hfin_not).bddAbove
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_mem_iff_div_notMem_of_mem_equalWeightedRepSet (by omega) hA)
  let m : ℕ := max (M + 1) N
  have hm_not : m ∉ A := fun hmA ↦ by have := hM hmA; omega
  have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
  have hm1 : M + 1 ≤ m := le_max_left _ _; have hm2 : N ≤ m := le_max_right _ _
  have hkm_iff : k * m ∈ A ↔ m ∉ A := by
    simpa [Nat.mul_div_right m (by omega : 0 < k)] using hN (k * m) (by omega)
  have := hM (hkm_iff.mpr hm_not); omega

/-- The complement `Aᶜ` of every `A ∈ Ψ_k` (`2 ≤ k`) is infinite. -/
theorem infinite_compl_of_mem_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : A ∈ equalWeightedRepSet k) : Aᶜ.Infinite :=
  infinite_of_mem_equalWeightedRepSet hk (compl_mem_equalWeightedRepSet_iff.mpr hA)

end SignedTelescoping

end Set

namespace Nat

/-- Recursive `±1` sign sequence for canonical balanced `(1, k)`-weighted representations (`k ≥ 2`):
`balancedWeightedSign k 0 = 1`, `balancedWeightedSign k n = -1` for `1 ≤ n ≤ k`, and
`balancedWeightedSign k n = -balancedWeightedSign k (n / k)` for `k < n`. -/
def balancedWeightedSign (k n : ℕ) : ℤ :=
  if 2 ≤ k then
    if n = 0 then 1 else if n ≤ k then -1 else -balancedWeightedSign k (n / max k 2)
  else 1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (le_max_right k 2)

theorem balancedWeightedSign_def (k n : ℕ) :
    balancedWeightedSign k n =
      if 2 ≤ k then
        if n = 0 then 1 else if n ≤ k then -1 else -balancedWeightedSign k (n / k)
      else 1 := by rw [balancedWeightedSign]; by_cases hk : 2 ≤ k <;> simp [hk]

@[simp, grind =] theorem balancedWeightedSign_zero (k : ℕ) : balancedWeightedSign k 0 = 1 := by
  simp [balancedWeightedSign_def]

/-- Evaluation of `Nat.balancedWeightedSign` on `1 ≤ n ≤ k` for `2 ≤ k`. -/
theorem balancedWeightedSign_of_le {k n : ℕ} (hk : 2 ≤ k) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    balancedWeightedSign k n = -1 := by
  rw [balancedWeightedSign_def]; simp [hk, show n ≠ 0 by omega, hnk]

/-- Recursive step of `Nat.balancedWeightedSign` for `k < n` and `2 ≤ k`. -/
theorem balancedWeightedSign_of_gt {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    balancedWeightedSign k n = -balancedWeightedSign k (n / k) := by
  rw [balancedWeightedSign_def]; simp [hk, show n ≠ 0 by omega, show ¬ n ≤ k by omega]

/-- `Nat.balancedWeightedSign k n` always equals `1` or `-1`. -/
theorem balancedWeightedSign_eq_one_or_neg_one (k n : ℕ) :
    balancedWeightedSign k n = 1 ∨ balancedWeightedSign k n = -1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [balancedWeightedSign_def]; split_ifs with hk hn0 hnk
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases ih (n / k) (Nat.div_lt_self (by omega) hk) with h1 | h1 <;> simp [h1]
    · exact Or.inl rfl

end Nat

namespace Set

section CanonicalWitness

/-- Canonical constructive witness `A_k = {n : ℕ | Nat.balancedWeightedSign k n = 1}` in `Ψ_k`. -/
def canonicalEqualWeightedRep (k : ℕ) : Set ℕ := {n : ℕ | Nat.balancedWeightedSign k n = 1}

theorem canonicalEqualWeightedRep_def (k : ℕ) :
    canonicalEqualWeightedRep k = {n : ℕ | Nat.balancedWeightedSign k n = 1} := rfl

@[simp, grind =] theorem mem_canonicalEqualWeightedRep_iff {k n : ℕ} :
    n ∈ canonicalEqualWeightedRep k ↔ Nat.balancedWeightedSign k n = 1 := Iff.rfl

@[simp, grind =] theorem memSign_canonicalEqualWeightedRep (k n : ℕ) :
    (canonicalEqualWeightedRep k).memSign n = Nat.balancedWeightedSign k n := by
  rcases Nat.balancedWeightedSign_eq_one_or_neg_one k n with h | h
  · rw [memSign_of_mem (mem_canonicalEqualWeightedRep_iff.mpr h), h]
  · rw [memSign_of_notMem (by simp [h]), h]

/-- For `k ≥ 2` and `n ≥ 1`, `canonicalEqualWeightedRep k` and its complement have equal `(1, k)`
counts at `n`. -/
theorem weightedRepCount_canonicalEqualWeightedRep_eq_compl {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (canonicalEqualWeightedRep k).weightedRepCount 1 k n =
      (canonicalEqualWeightedRep k)ᶜ.weightedRepCount 1 k n := by
  let A := canonicalEqualWeightedRep k
  suffices hdiff : 2 * ((A.weightedRepCount 1 k n : ℤ) - (Aᶜ.weightedRepCount 1 k n : ℤ)) = 0 by
    dsimp only [A] at hdiff; omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hk1 : 1 ≤ k := by omega
    rcases lt_trichotomy n k with hlt | heq | hgt
    · rw [two_mul_weightedRepCount_sub_compl A hk1 n, Nat.div_eq_of_lt hlt]
      simp [A, Nat.balancedWeightedSign_of_le hk hn hlt.le]
    · subst heq; rw [two_mul_weightedRepCount_sub_compl A hk1 n, Nat.div_self hk1,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [A, Nat.balancedWeightedSign_of_le hk hk1 le_rfl,
        Nat.balancedWeightedSign_of_le hk le_rfl hk1]
    · have htel := two_mul_weightedRepCount_sub_compl_sub_prev A hk1 hgt.le
      rw [ih (n - k) (by omega) (by omega), sub_zero, memSign_canonicalEqualWeightedRep,
        memSign_canonicalEqualWeightedRep, Nat.balancedWeightedSign_of_gt hk hgt] at htel; linarith

/-- `canonicalEqualWeightedRep k` belongs to `Ψ_k` for every `k ≥ 2`. -/
theorem canonicalEqualWeightedRep_mem_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k) :
    canonicalEqualWeightedRep k ∈ equalWeightedRepSet k :=
  isBalancedWeightedRep_iff.mpr ⟨1, fun _ ↦ weightedRepCount_canonicalEqualWeightedRep_eq_compl hk⟩

/-- The Yang–Chen class `Ψ_k` is nonempty for every `k ≥ 2`. -/
theorem nonempty_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k) : (equalWeightedRepSet k).Nonempty :=
  ⟨canonicalEqualWeightedRep k, canonicalEqualWeightedRep_mem_equalWeightedRepSet hk⟩

end CanonicalWitness

/-! ### 6. Alternating block decompositions and Qu's dilation-shift theorem -/

section AlternatingBlocks

/-- Elements strictly below `t 0` lie outside `A = ⋃ i, Set.Ico (t (2 * i)) (t (2 * i + 1))`. -/
theorem notMem_of_lt_block_zero {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {x : ℕ} (hx : x < t 0) :
    x ∉ A := by
  rw [hAt, Set.mem_iUnion]; rintro ⟨i, hlo, -⟩
  exact absurd ((ht.monotone (Nat.zero_le (2 * i))).trans hlo) (not_le_of_gt hx)

/-- Every `x ≥ t 0` belongs to some half-open block `[t m, t (m + 1))` of `StrictMono t`. -/
theorem exists_mem_block_Ico_of_le {t : ℕ → ℕ} (ht : StrictMono t) {x : ℕ} (hx : t 0 ≤ x) :
    ∃ m : ℕ, x ∈ Set.Ico (t m) (t (m + 1)) := by
  have hex : ∃ k : ℕ, x < t k := ⟨x + 1, (Nat.lt_succ_self x).trans_le (ht.id_le (x + 1))⟩
  set k := Nat.find hex
  have hk_spec : x < t k := Nat.find_spec hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ not_le_of_gt (hk0 ▸ hk_spec) hx
  refine ⟨k - 1, not_lt.mp (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)), ?_⟩
  rw [show k - 1 + 1 = k by omega]; exact hk_spec

/-- For `x ∈ [t m, t (m + 1))`, `x ∈ A` holds if and only if `m` is even. -/
theorem mem_iff_even_of_mem_block_Ico {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {m x : ℕ}
    (hx : x ∈ Set.Ico (t m) (t (m + 1))) :
    x ∈ A ↔ Even m := by
  rw [hAt, Set.mem_iUnion]
  refine ⟨fun ⟨i, hi_lo, hi_hi⟩ ↦ ?_, fun ⟨i, hm⟩ ↦ ⟨i, by simpa [hm, two_mul] using hx⟩⟩
  have hm_eq : m = 2 * i := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_le_of_gt hx.2 ((ht.monotone (by omega : m + 1 ≤ 2 * i)).trans hi_lo)
    · exact not_le_of_gt hi_hi ((ht.monotone (by omega : 2 * i + 1 ≤ m)).trans hx.1)
  exact hm_eq ▸ even_two_mul i

/-- At each block endpoint `t m`, `t m ∈ A` holds if and only if `Even m`. -/
theorem block_mem_iff_even {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) (m : ℕ) :
    t m ∈ A ↔ Even m :=
  mem_iff_even_of_mem_block_Ico ht hAt ⟨le_rfl, ht (Nat.lt_succ_self m)⟩

/-- `t 0 = 0` holds if and only if `0 ∈ A`. -/
theorem zero_eq_block_zero_iff {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) :
    t 0 = 0 ↔ 0 ∈ A :=
  ⟨fun h0 ↦ by simpa [h0] using (block_mem_iff_even ht hAt 0).mpr ⟨0, rfl⟩,
    fun h0 ↦ by by_contra hne; exact notMem_of_lt_block_zero ht hAt (Nat.pos_of_ne_zero hne) h0⟩

/-- **Boundary-flip characterization**: `y + 1` is a block endpoint `t m` if and only if membership
in `A` flips between `y` and `y + 1`. -/
theorem exists_eq_block_succ_iff {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) (y : ℕ) :
    (∃ m : ℕ, y + 1 = t m) ↔ (y ∈ A ↔ y + 1 ∉ A) := by
  rcases lt_trichotomy (y + 1) (t 0) with hlt | heq | hgt
  · have hyA := notMem_of_lt_block_zero ht hAt (by omega : y < t 0)
    have hy1A := notMem_of_lt_block_zero ht hAt hlt
    exact ⟨fun ⟨m, hm⟩ ↦ absurd (hm ▸ ht.monotone (Nat.zero_le m)) (not_le_of_gt hlt),
      by simp [hyA, hy1A]⟩
  · have hyA := notMem_of_lt_block_zero ht hAt (by omega : y < t 0)
    have hy1A : y + 1 ∈ A := heq ▸ (block_mem_iff_even ht hAt 0).mpr ⟨0, rfl⟩
    exact ⟨fun _ ↦ by simp [hyA, hy1A], fun _ ↦ ⟨0, heq⟩⟩
  · obtain ⟨m, hm_lo, hm_hi⟩ := exists_mem_block_Ico_of_le ht (by omega : t 0 ≤ y)
    have hy_iff := mem_iff_even_of_mem_block_Ico ht hAt ⟨hm_lo, hm_hi⟩
    rcases lt_or_eq_of_le (by omega : y + 1 ≤ t (m + 1)) with hlt_m1 | heq_m1
    · have hy1_iff := mem_iff_even_of_mem_block_Ico ht hAt ⟨by omega, hlt_m1⟩
      have hno_flip : ¬ (y ∈ A ↔ y + 1 ∉ A) := by rw [hy_iff, hy1_iff]; exact iff_not_self
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ (hno_flip h).elim⟩
      rcases le_or_gt r m with hrm | hmr
      · have := (ht.monotone hrm).trans hm_lo; omega
      · have := hlt_m1.trans_le (ht.monotone (by omega : m + 1 ≤ r)); omega
    · have hy1_iff : y + 1 ∈ A ↔ Even (m + 1) := heq_m1.symm ▸ block_mem_iff_even ht hAt (m + 1)
      have hflip : y ∈ A ↔ y + 1 ∉ A := by rw [hy_iff, hy1_iff, Nat.even_add_one, not_not]
      exact ⟨fun _ ↦ hflip, fun _ ↦ ⟨m + 1, heq_m1⟩⟩

/-- Intrinsic characterization of the endpoint range `Set.range t` in terms of `A`. -/
theorem mem_range_block_iff {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {x : ℕ} :
    x ∈ Set.range t ↔ (x = 0 ∧ 0 ∈ A) ∨ (∃ y : ℕ, x = y + 1 ∧ (y ∈ A ↔ y + 1 ∉ A)) := by
  rcases x with _ | y
  · refine ⟨fun ⟨m, hm⟩ ↦ Or.inl ⟨rfl, (zero_eq_block_zero_iff ht hAt).mp
      (le_antisymm ((ht.monotone (Nat.zero_le m)).trans_eq hm) (Nat.zero_le _))⟩, ?_⟩
    rintro (⟨-, h0⟩ | ⟨_, hy, -⟩); · exact ⟨0, (zero_eq_block_zero_iff ht hAt).mpr h0⟩
    · exact absurd hy (Nat.zero_ne_add_one _)
  · refine ⟨fun ⟨m, hm⟩ ↦ Or.inr ⟨y, rfl, (exists_eq_block_succ_iff ht hAt y).mp ⟨m, hm.symm⟩⟩, ?_⟩
    rintro (⟨h0, -⟩ | ⟨z, hz, hflip⟩); · exact absurd h0 (Nat.add_one_ne_zero _)
    · obtain ⟨m, hm⟩ := (exists_eq_block_succ_iff ht hAt y).mpr (Nat.succ.inj hz ▸ hflip)
      exact ⟨m, hm.symm⟩

/-- **Uniqueness of alternating block decompositions**: two `StrictMono` sequences defining the
same alternating half-open union are equal. -/
theorem eq_of_strictMono_iUnion_Ico_eq {t₁ t₂ : ℕ → ℕ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (heq : (⋃ i : ℕ, Set.Ico (t₁ (2 * i)) (t₁ (2 * i + 1))) =
      ⋃ i : ℕ, Set.Ico (t₂ (2 * i)) (t₂ (2 * i + 1))) : t₁ = t₂ := by
  let A := ⋃ i : ℕ, Set.Ico (t₁ (2 * i)) (t₁ (2 * i + 1))
  have hrange : Set.range t₁ = Set.range t₂ := by
    ext x; rw [mem_range_block_iff (A := A) ht₁ rfl, mem_range_block_iff (A := A) ht₂ heq]
  funext m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨r, hr⟩ : t₁ m ∈ Set.range t₂ := hrange ▸ Set.mem_range_self m
    have hmr : m ≤ r := not_lt.mp fun hrm ↦
      ne_of_gt hrm (ht₁.injective (hr.symm.trans (ih r hrm).symm))
    obtain ⟨s, hs⟩ : t₂ m ∈ Set.range t₁ := hrange.symm ▸ Set.mem_range_self m
    have hms : m ≤ s := not_lt.mp fun hsm ↦
      ne_of_gt hsm (ht₂.injective (hs.symm.trans (ih s hsm)))
    exact le_antisymm (hs ▸ ht₁.monotone hms) (hr ▸ ht₂.monotone hmr)

private noncomputable def alternatingBlockSeq (A : Set ℕ) (hA : A.Infinite) (hAc : Aᶜ.Infinite) :
    ℕ → ℕ
  | 0 => by classical exact Nat.find hA.nonempty
  | m + 1 => by
      classical exact if Even m then Nat.find (hAc.exists_gt (alternatingBlockSeq A hA hAc m))
        else Nat.find (hA.exists_gt (alternatingBlockSeq A hA hAc m))

/-- **Existence of alternating block decompositions**: every infinite co-infinite `A ⊆ ℕ` admits a
`StrictMono` sequence `t : ℕ → ℕ` with `A = ⋃ i, Set.Ico (t (2 * i)) (t (2 * i + 1))`. -/
theorem exists_strictMono_iUnion_Ico_of_infinite_of_infinite_compl {A : Set ℕ}
    (hA : A.Infinite) (hAc : Aᶜ.Infinite) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1)) := by
  classical
  let t := alternatingBlockSeq A hA hAc
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [t, alternatingBlockSeq]; split_ifs with hm
    · exact (Nat.find_spec (hAc.exists_gt (t m))).2
    · exact (Nat.find_spec (hA.exists_gt (t m))).2
  have ht_mem : ∀ m : ℕ, t m ∈ A ↔ Even m := fun m ↦ by
    induction m with
    | zero => exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ Nat.find_spec hA.nonempty⟩
    | succ m _ =>
      dsimp only [t, alternatingBlockSeq]; split_ifs with hm
      · simp [Nat.even_add_one, hm, show Nat.find (hAc.exists_gt (t m)) ∉ A from
          (Nat.find_spec (hAc.exists_gt (t m))).1]
      · simp [Nat.even_add_one, hm, (Nat.find_spec (hA.exists_gt (t m))).1]
  refine ⟨t, ht, Set.ext fun x ↦ ?_⟩
  rw [Set.mem_iUnion]; refine ⟨fun hxA ↦ ?_, fun ⟨i, hi_lo, hi_hi⟩ ↦ ?_⟩
  · obtain ⟨m, hm_lo, hm_hi⟩ := exists_mem_block_Ico_of_le ht
      (not_lt.mp fun hlt ↦ Nat.find_min hA.nonempty hlt hxA)
    by_cases hm : Even m
    · obtain ⟨i, rfl⟩ := hm
      exact ⟨i, by simpa [two_mul] using hm_lo, by simpa [two_mul] using hm_hi⟩
    · have hgt : t m < x := lt_of_le_of_ne hm_lo fun heq ↦ hm ((ht_mem m).mp (heq ▸ hxA))
      have hm1 : t (m + 1) = Nat.find (hA.exists_gt (t m)) := by
        dsimp only [t, alternatingBlockSeq]; simp [hm]
      exact (Nat.find_min (hA.exists_gt (t m)) (hm1 ▸ hm_hi) ⟨hxA, hgt⟩).elim
  · rcases eq_or_lt_of_le hi_lo with rfl | hgt
    · exact (ht_mem (2 * i)).mpr (even_two_mul i)
    · have hm1 : t (2 * i + 1) = Nat.find (hAc.exists_gt (t (2 * i))) := by
        dsimp only [t, alternatingBlockSeq]; simp [even_two_mul i]
      by_contra hx_not
      exact Nat.find_min (hAc.exists_gt (t (2 * i))) (hm1 ▸ hi_hi) ⟨hx_not, hgt⟩

/-- Every `A ∈ Ψ_k` (`2 ≤ k`) admits an alternating half-open block decomposition. -/
theorem exists_strictMono_iUnion_Ico_of_mem_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : A ∈ equalWeightedRepSet k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1)) :=
  exists_strictMono_iUnion_Ico_of_infinite_of_infinite_compl
    (infinite_of_mem_equalWeightedRepSet hk hA) (infinite_compl_of_mem_equalWeightedRepSet hk hA)

/-- **Qu's dilation-shift theorem**: for every `k ≥ 2` and `A ∈ Ψ_k` with alternating block
decomposition `A = ⋃ i, Set.Ico (t (2 * i)) (t (2 * i + 1))`, there exist an odd integer `a > 0`
and an index `i₀ : ℕ` such that `t (i + a) = k * t i` for all `i ≥ i₀`. -/
theorem exists_odd_shift_eq_mul_of_mem_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k)
    {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) :
    ∃ a i₀ : ℕ, Odd a ∧ 0 < a ∧ ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_mem_iff_div_notMem_of_mem_equalWeightedRepSet (by omega) hA)
  let M : ℕ := N₀ + t 1 + 1
  have ht1_pos : 0 < t 1 := (Nat.zero_le _).trans_lt (ht zero_lt_one)
  have hM_ge : 2 ≤ M := by omega
  have hrange_succ : ∀ z : ℕ, 1 ≤ z → (z ∈ Set.range t ↔ (z - 1 ∈ A ↔ z ∉ A)) := fun z hz ↦ by
    have hz_succ : z = (z - 1) + 1 := by omega
    rw [hz_succ, Set.mem_range]
    simpa [eq_comm, ← hz_succ] using exists_eq_block_succ_iff ht hAt (z - 1)
  have hrange_inv : ∀ n : ℕ, k * M ≤ n →
      (n ∈ Set.range t ↔ k ∣ n ∧ n / k ∈ Set.range t) := fun n hn ↦ by
    have h2M : 2 * M ≤ k * M := Nat.mul_le_mul_right M hk
    rw [hrange_succ n (by omega), show (n - 1 ∈ A ↔ n ∉ A) ↔ ((n - 1) / k ∈ A ↔ n / k ∉ A) by
      rw [hN₀ (n - 1) (by omega), hN₀ n (by omega)]; tauto]
    by_cases hdvd : k ∣ n
    · obtain ⟨z, rfl⟩ := hdvd
      have hz1 : 1 ≤ z := by have := le_of_mul_le_mul_left hn (by omega); omega
      have heq : k * z - 1 = (k - 1) + k * (z - 1) := by
        have : k * z = k * (z - 1) + k := by
          simpa [mul_add, mul_one] using congrArg (k * ·) (Nat.sub_add_cancel hz1).symm
        omega
      rw [Nat.mul_div_right z (by omega), heq, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add, hrange_succ z hz1]; simp
    · have hrem_pos : 1 ≤ n % k := Nat.pos_of_ne_zero fun hmod ↦ hdvd (Nat.dvd_of_mod_eq_zero hmod)
      have hmod_lt : n % k - 1 < k := by have := Nat.mod_lt n (by omega : 0 < k); omega
      have hn_eq : n - 1 = (n % k - 1) + k * (n / k) := by have := Nat.div_add_mod n k; omega
      rw [hn_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hmod_lt, zero_add]
      simp [hdvd, iff_not_self]
  let i₀ : ℕ := M
  have hti0_ge : M ≤ t i₀ := ht.id_le i₀
  obtain ⟨J, hJ⟩ : k * t i₀ ∈ Set.range t := (hrange_inv _ (Nat.mul_le_mul_left k hti0_ge)).mpr
    ⟨dvd_mul_right k _, by rw [Nat.mul_div_right _ (by omega)]; exact Set.mem_range_self i₀⟩
  have hi0_lt_J : i₀ < J := ht.lt_iff_lt.mp <| by
    rw [hJ]; have := Nat.mul_le_mul_right (t i₀) hk; omega
  let a : ℕ := J - i₀
  have hshift_add : ∀ d : ℕ, t (i₀ + d + a) = k * t (i₀ + d) := fun d ↦ by
    induction d with
    | zero => simpa [show i₀ + a = J by omega] using hJ
    | succ d ih =>
      let j := i₀ + d
      have htj_ge : M ≤ t j := hti0_ge.trans (ht.monotone (Nat.le_add_right i₀ d))
      have htj1_ge : M ≤ t (j + 1) := htj_ge.trans (ht (Nat.lt_succ_self j)).le
      obtain ⟨u, hu⟩ : k * t (j + 1) ∈ Set.range t :=
        (hrange_inv _ (Nat.mul_le_mul_left k htj1_ge)).mpr
          ⟨dvd_mul_right k _, by rw [Nat.mul_div_right _ (by omega)]; exact Set.mem_range_self _⟩
      have hja_lt_u : j + a < u := ht.lt_iff_lt.mp <| by
        rw [ih, hu]; exact Nat.mul_lt_mul_of_pos_left (ht (Nat.lt_succ_self j)) (by omega)
      have hu_le : u ≤ j + a + 1 := not_lt.mp fun hlt2 ↦ by
        have ht_mid_lo : k * t j < t (j + a + 1) := ih ▸ ht (Nat.lt_succ_self (j + a))
        have ht_mid_hi : t (j + a + 1) < k * t (j + 1) := hu ▸ ht hlt2
        obtain ⟨hdvd_mid, ⟨v, hv⟩⟩ := (hrange_inv (t (j + a + 1))
          ((Nat.mul_le_mul_left k htj_ge).trans ht_mid_lo.le)).mp (Set.mem_range_self _)
        have hkv : k * t v = t (j + a + 1) := hv ▸ Nat.mul_div_cancel' hdvd_mid
        rw [← hkv] at ht_mid_lo ht_mid_hi
        have := ht.lt_iff_lt.mp (lt_of_mul_lt_mul_left ht_mid_lo (by omega))
        have := ht.lt_iff_lt.mp (lt_of_mul_lt_mul_left ht_mid_hi (by omega))
        omega
      exact (show u = i₀ + (d + 1) + a by omega) ▸ hu
  have hshift : ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i := fun i hi ↦ by
    simpa [Nat.add_sub_of_le hi] using hshift_add (i - i₀)
  have hodd : Odd a := by
    have hkti0_ge_N0 : N₀ ≤ k * t i₀ := by have := Nat.mul_le_mul hk hti0_ge; omega
    have hflip : k * t i₀ ∈ A ↔ t i₀ ∉ A := by
      simpa [Nat.mul_div_right _ (by omega : 0 < k)] using hN₀ (k * t i₀) hkti0_ge_N0
    rw [← hshift i₀ le_rfl, block_mem_iff_even ht hAt (i₀ + a),
      block_mem_iff_even ht hAt i₀, Nat.even_add] at hflip
    rw [← Nat.not_even_iff_odd]; tauto
  exact ⟨a, i₀, hodd, by omega, hshift⟩

/-- Iterated power-dilation identity `t (i + s * a) = k ^ s * t i` for `i ≥ i₀`. -/
theorem block_add_mul_eq_pow_mul {t : ℕ → ℕ} {k a i₀ : ℕ}
    (hshift : ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i) (s : ℕ) {i : ℕ} (hi : i₀ ≤ i) :
    t (i + s * a) = k ^ s * t i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show i + (s + 1) * a = (i + s * a) + a by ring, hshift _ (by omega), ih, pow_succ',
      mul_assoc]

/-- Membership parity on iterated `k ^ s`-dilated blocks `[k ^ s * t i, k ^ s * t (i + 1))`. -/
theorem mem_iff_even_add_of_mem_pow_mul_block_Ico {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {k a i₀ : ℕ} (ha : Odd a)
    (hshift : ∀ j : ℕ, i₀ ≤ j → t (j + a) = k * t j) {s i x : ℕ} (hi : i₀ ≤ i)
    (hx : x ∈ Set.Ico (k ^ s * t i) (k ^ s * t (i + 1))) : x ∈ A ↔ Even (i + s) := by
  have hx' : x ∈ Set.Ico (t (i + s * a)) (t (i + s * a + 1)) := by
    rwa [← block_add_mul_eq_pow_mul hshift s hi,
      ← block_add_mul_eq_pow_mul hshift s (Nat.le_succ_of_le hi),
      show i + 1 + s * a = i + s * a + 1 by omega] at hx
  rw [mem_iff_even_of_mem_block_Ico ht hAt hx']
  obtain ⟨r, rfl⟩ := ha; simp [Nat.even_add, Nat.even_mul]

end AlternatingBlocks

end Set
