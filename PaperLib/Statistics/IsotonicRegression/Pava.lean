module

public import PaperLib.Statistics.IsotonicRegression.Basic

/-!
# The Pool-Adjacent-Violators Algorithm for Monotone Least Squares

Contiguous weighted block stacks, adjacent-violator pooling, the interior-split mean invariant,
summation-by-parts variational optimality, canonical level-set stack uniqueness, pre-pooled
equivalence, and isotonic sign duality for the Pool-Adjacent-Violators Algorithm (PAVA) on `Fin m`.

## Main declarations

- `ProbabilityTheory.finInterval`, `ProbabilityTheory.PavaBlock`,
  `ProbabilityTheory.PavaBlock.finset`, `ProbabilityTheory.PavaBlock.merge`,
  `ProbabilityTheory.PavaBlock.negMean`: intervals, blocks.
- `ProbabilityTheory.pavaPoolRev`, `ProbabilityTheory.pavaPoolTail`,
  `ProbabilityTheory.pavaPushBlock`, `ProbabilityTheory.pavaRunBlocks`,
  `ProbabilityTheory.singletonPavaBlocks`, `ProbabilityTheory.singletonPavaBlocksPrefix`,
  `ProbabilityTheory.standardPavaStack`, `ProbabilityTheory.pavaEvalStack`,
  `ProbabilityTheory.standardPava`: PAVA stack operations and evaluation.
- `ProbabilityTheory.IsPavaBlockChain`, `ProbabilityTheory.IsExactSplitBlock`,
  `ProbabilityTheory.IsPavaStack`: partition chains and stack invariants.
- `ProbabilityTheory.pavaEvalStack_eq_antitoneLSE_of_isPavaStack`,
  `ProbabilityTheory.pavaEvalStack_castLE_eq_antitoneLSE_of_isPavaStack`,
  `ProbabilityTheory.standardPava_eq_antitoneLSE`,
  `ProbabilityTheory.finset_eq_levelFinset_of_mem_standardPavaStack`,
  `ProbabilityTheory.eq_standardPavaStack_of_eval_eq`,
  `ProbabilityTheory.pavaRunBlocks_eq_standardPavaStack_of_const`: optimality and uniqueness.
- `ProbabilityTheory.isotoneStandardPavaStack`, `ProbabilityTheory.isotoneStandardPava`,
  `ProbabilityTheory.isotoneStandardPava_eq_isotoneLSE`,
  `ProbabilityTheory.standardPavaStack_fin_three_benchmark`: isotonic duality and benchmark.

## References

* Alexander Henzi, Alexandre Moesching, Lutz Duembgen, *Accelerating the pool-adjacent-violators
  algorithm for isotonic distributional regression*, arXiv:2006.05527 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Half-open index intervals and `PavaBlock` -/

section IntervalAndBlock
/-- The half-open index interval `{j : Fin m | a ≤ j.1 ∧ j.1 < b}`. -/
def finInterval (m a b : ℕ) : Finset (Fin m) := Finset.univ.filter fun j ↦ a ≤ j.val ∧ j.val < b

theorem finInterval_def (m a b : ℕ) :
    finInterval m a b = Finset.univ.filter fun j ↦ a ≤ j.val ∧ j.val < b := rfl

@[simp, grind =] theorem mem_finInterval_iff {m a b : ℕ} {j : Fin m} :
    j ∈ finInterval m a b ↔ a ≤ j.val ∧ j.val < b := by
  simp only [finInterval_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An empty or inverted interval `[a, b)` with `b ≤ a` is `∅`. -/
theorem finInterval_eq_empty {m a b : ℕ} (h : b ≤ a) : finInterval m a b = ∅ := by
  ext j; simp only [mem_finInterval_iff, Finset.notMem_empty, iff_false]; omega

@[simp, grind =] theorem finInterval_self (m a : ℕ) : finInterval m a a = ∅ :=
  finInterval_eq_empty le_rfl

/-- A unit interval `[j.1, j.1 + 1)` in `Fin m` is `{j}`. -/
theorem finInterval_singleton {m : ℕ} (j : Fin m) : finInterval m j.val (j.val + 1) = {j} := by
  ext i; simp only [mem_finInterval_iff, Finset.mem_singleton, Fin.ext_iff]; omega

/-- A half-open interval with `a < b ≤ m` is nonempty. -/
theorem finInterval_nonempty {m a b : ℕ} (ha : a < b) (hb : b ≤ m) :
    (finInterval m a b).Nonempty :=
  ⟨⟨a, lt_of_lt_of_le ha hb⟩, mem_finInterval_iff.mpr ⟨le_rfl, ha⟩⟩

/-- Separated half-open intervals `[a, b)` and `[c, d)` (`b ≤ c`) are disjoint. -/
theorem disjoint_finInterval {m a b c d : ℕ} (hbc : b ≤ c) :
    Disjoint (finInterval m a b) (finInterval m c d) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
  have := (mem_finInterval_iff.mp h₁).2; have := (mem_finInterval_iff.mp h₂).1; omega

/-- Union decomposition `finInterval m a c ∪ finInterval m c b = finInterval m a b`. -/
theorem finInterval_union_finInterval {m a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    finInterval m a c ∪ finInterval m c b = finInterval m a b := by
  ext j; simp only [Finset.mem_union, mem_finInterval_iff]; omega

/-- The full interval `[0, m)` equals `Finset.univ : Finset (Fin m)`. -/
theorem finInterval_zero_eq_univ (m : ℕ) : finInterval m 0 m = Finset.univ := by
  ext j; simp only [mem_finInterval_iff, Nat.zero_le, j.isLt, and_self, Finset.mem_univ]

/-- Extending `[a, b)` by `⟨b, hb⟩` when `a ≤ b` and `b < m`. -/
theorem finInterval_insert_succ {m a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    finInterval m a (b + 1) = insert ⟨b, hb⟩ (finInterval m a b) := by
  ext j; simp only [mem_finInterval_iff, Finset.mem_insert, Fin.ext_iff]; omega

/-- A contiguous half-open weighted block `[left, right)` with cached `weight` and `mean`. -/
@[ext] structure PavaBlock where
  /-- Inclusive left endpoint. -/ left : ℕ
  /-- Exclusive right endpoint. -/ right : ℕ
  /-- Cached total weight. -/ weight : ℝ
  /-- Cached weighted mean. -/ mean : ℝ

/-- The finite index set `{j : Fin m | B.left ≤ j.1 ∧ j.1 < B.right}` covered by `B`. -/
def PavaBlock.finset (m : ℕ) (B : PavaBlock) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ B.left ≤ j.val ∧ j.val < B.right

theorem PavaBlock.finset_def (m : ℕ) (B : PavaBlock) :
    B.finset m = Finset.univ.filter fun j ↦ B.left ≤ j.val ∧ j.val < B.right := rfl

theorem PavaBlock.finset_eq_finInterval (m : ℕ) (B : PavaBlock) :
    B.finset m = finInterval m B.left B.right := rfl

@[simp, grind =] theorem PavaBlock.mem_finset_iff {m : ℕ} {B : PavaBlock} {j : Fin m} :
    j ∈ B.finset m ↔ B.left ≤ j.val ∧ j.val < B.right := by
  simp only [PavaBlock.finset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Merge adjacent blocks `A` and `B` into `[A.left, B.right)` with pooled weight and mean. -/
noncomputable def PavaBlock.merge (A B : PavaBlock) : PavaBlock := ⟨A.left, B.right,
  A.weight + B.weight, (A.weight * A.mean + B.weight * B.mean) / (A.weight + B.weight)⟩

theorem PavaBlock.merge_def (A B : PavaBlock) : A.merge B = ⟨A.left, B.right, A.weight + B.weight,
    (A.weight * A.mean + B.weight * B.mean) / (A.weight + B.weight)⟩ := rfl

@[simp, grind =] theorem PavaBlock.merge_left (A B : PavaBlock) : (A.merge B).left = A.left := rfl

@[simp, grind =] theorem PavaBlock.merge_right (A B : PavaBlock) :
    (A.merge B).right = B.right := rfl

@[simp, grind =] theorem PavaBlock.merge_weight (A B : PavaBlock) :
    (A.merge B).weight = A.weight + B.weight := rfl

@[simp, grind =] theorem PavaBlock.merge_mean (A B : PavaBlock) :
    (A.merge B).mean = (A.weight * A.mean + B.weight * B.mean) / (A.weight + B.weight) := rfl

/-- Merging contiguous blocks `A` and `B` takes the union of their index finsets. -/
theorem PavaBlock.finset_merge {m : ℕ} {A B : PavaBlock} (h₁ : A.left ≤ A.right)
    (hadj : A.right = B.left) (h₂ : B.left ≤ B.right) :
    (A.merge B).finset m = A.finset m ∪ B.finset m := by
  rw [PavaBlock.finset_eq_finInterval, PavaBlock.finset_eq_finInterval,
    PavaBlock.finset_eq_finInterval, PavaBlock.merge_left, PavaBlock.merge_right,
    ← finInterval_union_finInterval h₁ (hadj.trans_le h₂), hadj]

/-- Two-sided mean bounds when merging positive-weight blocks with `A.mean ≤ B.mean`. -/
theorem le_merge_mean_of_le {A B : PavaBlock} (hw₁ : 0 < A.weight) (hw₂ : 0 < B.weight)
    (hle : A.mean ≤ B.mean) : A.mean ≤ (A.merge B).mean ∧ (A.merge B).mean ≤ B.mean := by
  have hw12 := add_pos hw₁ hw₂
  rw [PavaBlock.merge_mean, le_div_iff₀ hw12, div_le_iff₀ hw12]; constructor <;> nlinarith

/-- Negate the cached mean of `B`, leaving its endpoints and weight unchanged. -/
def PavaBlock.negMean (B : PavaBlock) : PavaBlock := ⟨B.left, B.right, B.weight, -B.mean⟩

@[simp, grind =] theorem PavaBlock.negMean_left (B : PavaBlock) : B.negMean.left = B.left := rfl

@[simp, grind =] theorem PavaBlock.negMean_right (B : PavaBlock) : B.negMean.right = B.right := rfl

@[simp, grind =] theorem PavaBlock.negMean_weight (B : PavaBlock) :
    B.negMean.weight = B.weight := rfl

@[simp, grind =] theorem PavaBlock.negMean_mean (B : PavaBlock) : B.negMean.mean = -B.mean := rfl

@[simp, grind =] theorem PavaBlock.negMean_negMean (B : PavaBlock) : B.negMean.negMean = B := by
  ext <;> simp [PavaBlock.negMean]

@[simp, grind =] theorem PavaBlock.negMean_merge (A B : PavaBlock) :
    (A.merge B).negMean = A.negMean.merge B.negMean := by
  ext <;> simp [PavaBlock.negMean, PavaBlock.merge]; ring

@[simp, grind =] theorem PavaBlock.finset_negMean (m : ℕ) (B : PavaBlock) :
    B.negMean.finset m = B.finset m := rfl
end IntervalAndBlock

/-! ### PAVA stack operations and stack evaluation -/

section StackOps
/-- Adjacent-violator pooling on a reversed prefix stack, pooling when `prev.mean ≤ B.mean`. -/
noncomputable def pavaPoolRev : List PavaBlock → PavaBlock → List PavaBlock
  | [], B => [B]
  | prev :: rest, B =>
    if prev.mean ≤ B.mean then pavaPoolRev rest (prev.merge B) else B :: prev :: rest

@[simp, grind =] theorem pavaPoolRev_nil (B : PavaBlock) : pavaPoolRev [] B = [B] := rfl

theorem pavaPoolRev_cons (prev : PavaBlock) (rest : List PavaBlock) (B : PavaBlock) :
    pavaPoolRev (prev :: rest) B =
      if prev.mean ≤ B.mean then pavaPoolRev rest (prev.merge B) else B :: prev :: rest := rfl

/-- Pool adjacent violators at the right end of `stk` while `M_{d-1} ≤ M_d`. -/
noncomputable def pavaPoolTail (stk : List PavaBlock) : List PavaBlock :=
  match stk.reverse with | [] => [] | last :: revInit => (pavaPoolRev revInit last).reverse

theorem pavaPoolTail_def (stk : List PavaBlock) : pavaPoolTail stk =
    match stk.reverse with | [] => [] | last :: revInit => (pavaPoolRev revInit last).reverse := rfl

@[simp, grind =] theorem pavaPoolTail_nil : pavaPoolTail [] = [] := rfl

@[simp, grind =] theorem pavaPoolTail_singleton (B : PavaBlock) : pavaPoolTail [B] = [B] := rfl

/-- Push `B` onto the right end of `stk` and pool any resulting adjacent violators. -/
noncomputable def pavaPushBlock (stk : List PavaBlock) (B : PavaBlock) : List PavaBlock :=
  (pavaPoolRev stk.reverse B).reverse

theorem pavaPushBlock_def (stk : List PavaBlock) (B : PavaBlock) :
    pavaPushBlock stk B = (pavaPoolRev stk.reverse B).reverse := rfl

@[simp, grind =] theorem pavaPushBlock_nil (B : PavaBlock) : pavaPushBlock [] B = [B] := rfl

/-- Equivalence `pavaPushBlock stk B = pavaPoolTail (stk ++ [B])`. -/
theorem pavaPushBlock_eq_pavaPoolTail (stk : List PavaBlock) (B : PavaBlock) :
    pavaPushBlock stk B = pavaPoolTail (stk ++ [B]) := by
  rw [pavaPoolTail_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    pavaPushBlock_def]

/-- Left-to-right block-list PAVA stack fold. -/
noncomputable def pavaRunBlocks (blocks : List PavaBlock) : List PavaBlock :=
  blocks.foldl pavaPushBlock []

theorem pavaRunBlocks_def (blocks : List PavaBlock) :
    pavaRunBlocks blocks = blocks.foldl pavaPushBlock [] := rfl

@[simp, grind =] theorem pavaRunBlocks_nil : pavaRunBlocks [] = [] := rfl

/-- Appending one block `B` executes one `pavaPushBlock` step. -/
theorem pavaRunBlocks_append_singleton (blocks : List PavaBlock) (B : PavaBlock) :
    pavaRunBlocks (blocks ++ [B]) = pavaPushBlock (pavaRunBlocks blocks) B := by
  rw [pavaRunBlocks_def, List.foldl_concat, ← pavaRunBlocks_def]

/-- Length bound `(pavaRunBlocks blocks).length ≤ blocks.length`. -/
theorem pavaRunBlocks_length_le (blocks : List PavaBlock) :
    (pavaRunBlocks blocks).length ≤ blocks.length := by
  have hrev : ∀ rev B, (pavaPoolRev rev B).length ≤ rev.length + 1 := fun rev ↦ by
    induction rev with | nil => intro _; simp | cons _ _ ih =>
      intro B; rw [pavaPoolRev_cons]; split_ifs
      · exact (ih _).trans (Nat.le_succ _)
      · exact le_rfl
  induction blocks using List.reverseRecOn with | nil => simp | append_singleton _ B ih =>
    rw [pavaRunBlocks_append_singleton, List.length_append, List.length_singleton,
      pavaPushBlock_def, List.length_reverse]
    exact (hrev _ B).trans (by rw [List.length_reverse]; omega)

/-- The `m` calibrated singleton blocks `([j, j + 1), w j, z j)` for `j : Fin m`. -/
def singletonPavaBlocks {m : ℕ} (w z : Fin m → ℝ) : List PavaBlock :=
  (List.finRange m).map fun j ↦ ⟨j.val, j.val + 1, w j, z j⟩

theorem singletonPavaBlocks_def {m : ℕ} (w z : Fin m → ℝ) :
    singletonPavaBlocks w z = (List.finRange m).map fun j ↦ ⟨j.val, j.val + 1, w j, z j⟩ := rfl

/-- The prefix of the first `k` singleton blocks `([j, j + 1), w j, z j)`. -/
def singletonPavaBlocksPrefix {m : ℕ} (w z : Fin m → ℝ) (k : ℕ) : List PavaBlock :=
  ((List.finRange m).take k).map fun j ↦ ⟨j.val, j.val + 1, w j, z j⟩

theorem singletonPavaBlocksPrefix_def {m : ℕ} (w z : Fin m → ℝ) (k : ℕ) :
    singletonPavaBlocksPrefix w z k =
      ((List.finRange m).take k).map fun j ↦ ⟨j.val, j.val + 1, w j, z j⟩ := rfl

@[simp, grind =] theorem singletonPavaBlocksPrefix_zero {m : ℕ} (w z : Fin m → ℝ) :
    singletonPavaBlocksPrefix w z 0 = [] := by simp [singletonPavaBlocksPrefix_def]

/-- Taking `m` prefix singleton blocks recovers `singletonPavaBlocks w z`. -/
theorem singletonPavaBlocksPrefix_eq_singletonPavaBlocks {m k : ℕ} (hk : m ≤ k) (w z : Fin m → ℝ) :
    singletonPavaBlocksPrefix w z k = singletonPavaBlocks w z := by
  rw [singletonPavaBlocksPrefix_def, singletonPavaBlocks_def,
    List.take_of_length_le (by rw [List.length_finRange]; exact hk)]

/-- Extending `singletonPavaBlocksPrefix w z k` by one singleton block when `k < m`. -/
theorem singletonPavaBlocksPrefix_succ {m k : ℕ} (hk : k < m) (w z : Fin m → ℝ) :
    singletonPavaBlocksPrefix w z (k + 1) =
      singletonPavaBlocksPrefix w z k ++ [⟨k, k + 1, w ⟨k, hk⟩, z ⟨k, hk⟩⟩] := by
  rw [singletonPavaBlocksPrefix_def, singletonPavaBlocksPrefix_def, List.take_add_one,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk), List.getElem_finRange,
    Option.toList_some, List.map_append, List.map_singleton]; rfl

/-- The canonical block stack produced by Standard PAVA on `(w, z)` over `Fin m`. -/
noncomputable def standardPavaStack {m : ℕ} (w z : Fin m → ℝ) : List PavaBlock :=
  pavaRunBlocks (singletonPavaBlocks w z)

theorem standardPavaStack_def {m : ℕ} (w z : Fin m → ℝ) :
    standardPavaStack w z = pavaRunBlocks (singletonPavaBlocks w z) := rfl

/-- Evaluate a block stack `stk` at `j : Fin m` as `B.mean` for the first `B ∈ stk` covering
`j.1 ∈ [B.left, B.right)`, or `0` if none. -/
def pavaEvalStack {m : ℕ} : List PavaBlock → Fin m → ℝ
  | [], _ => 0
  | B :: stk, j => if B.left ≤ j.val ∧ j.val < B.right then B.mean else pavaEvalStack stk j

@[simp, grind =] theorem pavaEvalStack_nil {m : ℕ} (j : Fin m) : pavaEvalStack [] j = 0 := rfl

theorem pavaEvalStack_cons {m : ℕ} (B : PavaBlock) (stk : List PavaBlock) (j : Fin m) :
    pavaEvalStack (B :: stk) j =
      if B.left ≤ j.val ∧ j.val < B.right then B.mean else pavaEvalStack stk j := rfl

/-- The standard Pool-Adjacent-Violators antitonic least-squares estimator on `Fin m`. -/
noncomputable def standardPava {m : ℕ} (w z : Fin m → ℝ) : Fin m → ℝ :=
  pavaEvalStack (standardPavaStack w z)

theorem standardPava_def {m : ℕ} (w z : Fin m → ℝ) :
    standardPava w z = pavaEvalStack (standardPavaStack w z) := rfl

@[simp, grind =] theorem standardPava_apply {m : ℕ} (w z : Fin m → ℝ) (j : Fin m) :
    standardPava w z j = pavaEvalStack (standardPavaStack w z) j := rfl
end StackOps

/-! ### Contiguous block chains and stack evaluation lookups -/

section BlockChains
/-- `IsPavaBlockChain a b stk` asserts that `stk` partitions `[a, b)` into nonempty intervals. -/
inductive IsPavaBlockChain : ℕ → ℕ → List PavaBlock → Prop
  | nil (a : ℕ) : IsPavaBlockChain a a []
  | cons {a b : ℕ} (B : PavaBlock) (rest : List PavaBlock) :
      B.left = a → B.left < B.right → IsPavaBlockChain B.right b rest →
      IsPavaBlockChain a b (B :: rest)

@[simp, grind =] theorem isPavaBlockChain_nil_iff {a b : ℕ} : IsPavaBlockChain a b [] ↔ a = b :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ IsPavaBlockChain.nil a⟩

theorem isPavaBlockChain_cons_iff {a b : ℕ} {B : PavaBlock} {rest : List PavaBlock} :
    IsPavaBlockChain a b (B :: rest) ↔
      B.left = a ∧ B.left < B.right ∧ IsPavaBlockChain B.right b rest :=
  ⟨fun h ↦ by cases h with | cons _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ .cons B rest h1 h2 h3⟩

/-- Endpoint ordering `a ≤ b` implied by `IsPavaBlockChain a b stk`. -/
theorem IsPavaBlockChain.le {a b : ℕ} {stk : List PavaBlock} (h : IsPavaBlockChain a b stk) :
    a ≤ b := by
  induction h with | nil _ => exact le_rfl | cons _ _ h1 h2 _ ih => exact h1 ▸ le_trans h2.le ih

@[simp, grind =] theorem isPavaBlockChain_self_iff {a : ℕ} {stk : List PavaBlock} :
    IsPavaBlockChain a a stk ↔ stk = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsPavaBlockChain.nil a⟩
  cases h with | nil _ => rfl | cons _ _ h1 h2 h3 => have := h3.le; omega

/-- Endpoint bounds `a ≤ B.left < B.right ≤ b` for any `B ∈ stk` in a chain. -/
theorem IsPavaBlockChain.bounds_of_mem {a b : ℕ} {stk : List PavaBlock}
    (h : IsPavaBlockChain a b stk) {B : PavaBlock} (hB : B ∈ stk) :
    a ≤ B.left ∧ B.left < B.right ∧ B.right ≤ b := by
  induction h with
  | nil _ => exact absurd hB List.not_mem_nil
  | cons _ _ h1 h2 h3 ih =>
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact ⟨h1.ge, h2, h3.le⟩
    · obtain ⟨a1, a2, a3⟩ := ih hB'; exact ⟨h1 ▸ le_trans h2.le a1, a2, a3⟩

/-- Concatenating adjacent chains `[a, c)` and `[c, b)` gives a chain on `[a, b)`. -/
theorem IsPavaBlockChain.append {a c b : ℕ} {stk₁ stk₂ : List PavaBlock}
    (h₁ : IsPavaBlockChain a c stk₁) (h₂ : IsPavaBlockChain c b stk₂) :
    IsPavaBlockChain a b (stk₁ ++ stk₂) := by
  induction h₁ with | nil _ => exact h₂ | cons B _ h1 h2 _ ih => exact .cons B _ h1 h2 (ih h₂)

theorem isPavaBlockChain_append_singleton_iff {a b : ℕ} {stk : List PavaBlock} {B : PavaBlock} :
    IsPavaBlockChain a b (stk ++ [B]) ↔
      B.right = b ∧ B.left < B.right ∧ IsPavaBlockChain a B.left stk := by
  induction stk generalizing a with
  | nil => simp only [List.nil_append, isPavaBlockChain_cons_iff, isPavaBlockChain_nil_iff]
           exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h2, h1.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h2, h1⟩⟩
  | cons _ _ ih =>
    rw [List.cons_append, isPavaBlockChain_cons_iff, ih, isPavaBlockChain_cons_iff]; tauto

/-- Every index `j : Fin m` in `[a, b)` lies in some block of a chain on `[a, b)`. -/
theorem IsPavaBlockChain.exists_mem_finset {m a b : ℕ} {stk : List PavaBlock}
    (h : IsPavaBlockChain a b stk) {j : Fin m} (haj : a ≤ j.val) (hjb : j.val < b) :
    ∃ B ∈ stk, j ∈ B.finset m := by
  induction h with
  | nil _ => omega
  | cons B _ h1 _ _ ih =>
    by_cases hjB : j.val < B.right
    · exact ⟨B, List.mem_cons_self, PavaBlock.mem_finset_iff.mpr ⟨h1 ▸ haj, hjB⟩⟩
    · obtain ⟨B', hB', hj'⟩ := ih (Nat.le_of_not_lt hjB) hjb
      exact ⟨B', List.mem_cons_of_mem B hB', hj'⟩

/-- Lookup `pavaEvalStack stk j = B.mean` when `B ∈ stk` covers `j` in a chain. -/
theorem IsPavaBlockChain.pavaEvalStack_eq_mean {m a b : ℕ} {stk : List PavaBlock}
    (h : IsPavaBlockChain a b stk) {B : PavaBlock} (hB : B ∈ stk)
    {j : Fin m} (hj : j ∈ B.finset m) : pavaEvalStack stk j = B.mean := by
  rw [PavaBlock.mem_finset_iff] at hj; induction h with
  | nil _ => exact absurd hB List.not_mem_nil
  | cons _ _ h1 h2 h3 ih =>
    rw [pavaEvalStack_cons]; rcases List.mem_cons.mp hB with rfl | hB'
    · split_ifs; rfl
    · obtain ⟨a1, _, _⟩ := h3.bounds_of_mem hB'; split_ifs with h0; · exfalso; omega
      exact ih hB'

/-- Sum of `φ` over `finInterval m a b` decomposes across any chain `IsPavaBlockChain a b stk`. -/
theorem IsPavaBlockChain.sum_finInterval_eq {m a b : ℕ} {stk : List PavaBlock}
    (h : IsPavaBlockChain a b stk) (φ : Fin m → ℝ) :
    ∑ j ∈ finInterval m a b, φ j = (stk.map fun B ↦ ∑ j ∈ B.finset m, φ j).sum := by
  induction h with
  | nil _ => simp
  | cons _ _ h1 h2 h3 ih =>
    rw [List.map_cons, List.sum_cons, ← ih, PavaBlock.finset_eq_finInterval,
      ← Finset.sum_union (disjoint_finInterval le_rfl),
      finInterval_union_finInterval (h1 ▸ h2.le) h3.le, h1]

/-- A chain `IsPavaBlockChain 0 m stk` with antitone block means evaluates into `antitoneCone id`.
-/
theorem IsPavaBlockChain.pavaEvalStack_mem_antitoneCone {m : ℕ} {stk : List PavaBlock}
    (h : IsPavaBlockChain 0 m stk) (hmono : (stk.map PavaBlock.mean).Pairwise (· ≥ ·)) :
    pavaEvalStack stk ∈ antitoneCone (id : Fin m → Fin m) := by
  rw [mem_antitoneCone_iff]; intro i j hij; change i.val ≤ j.val at hij
  suffices hgen : ∀ {a b : ℕ} {s : List PavaBlock}, IsPavaBlockChain a b s →
      (s.map PavaBlock.mean).Pairwise (· ≥ ·) → a ≤ i.val → j.val < b →
      pavaEvalStack s j ≤ pavaEvalStack s i from hgen h hmono (Nat.zero_le i.val) j.isLt
  intro a b s hs hm hai hjb; induction hs with
  | nil _ => omega
  | cons B _ h1 h2 h3 ih =>
    rw [List.map_cons, List.pairwise_cons] at hm
    have hch := isPavaBlockChain_cons_iff.mpr ⟨h1, h2, h3⟩
    by_cases hjB : j.val < B.right
    · rw [hch.pavaEvalStack_eq_mean List.mem_cons_self (PavaBlock.mem_finset_iff.mpr
          ⟨h1 ▸ le_trans hai hij, hjB⟩), hch.pavaEvalStack_eq_mean List.mem_cons_self
          (PavaBlock.mem_finset_iff.mpr ⟨h1 ▸ hai, lt_of_le_of_lt hij hjB⟩)]
    · by_cases hiB : i.val < B.right
      · obtain ⟨B', hB', hj'⟩ := h3.exists_mem_finset (Nat.le_of_not_lt hjB) hjb
        rw [hch.pavaEvalStack_eq_mean (List.mem_cons_of_mem B hB') hj', hch.pavaEvalStack_eq_mean
          List.mem_cons_self (PavaBlock.mem_finset_iff.mpr ⟨h1 ▸ hai, hiB⟩)]
        exact hm.1 B'.mean (List.mem_map_of_mem hB')
      · rw [pavaEvalStack_cons, pavaEvalStack_cons]
        split_ifs <;> [omega; omega; omega; exact ih hm.2 (Nat.le_of_not_lt hiB) hjb]

/-- `singletonPavaBlocksPrefix w z k` forms a chain on `[0, min k m)`. -/
theorem isPavaBlockChain_singletonPavaBlocksPrefix {m : ℕ} (w z : Fin m → ℝ) (k : ℕ) :
    IsPavaBlockChain 0 (min k m) (singletonPavaBlocksPrefix w z k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m
    · rw [singletonPavaBlocksPrefix_succ hk, isPavaBlockChain_append_singleton_iff,
        Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      exact ⟨rfl, Nat.lt_succ_self k, by simpa only [Nat.min_eq_left hk.le] using ih⟩
    · have hm : m ≤ k := Nat.le_of_not_lt hk
      rw [singletonPavaBlocksPrefix_eq_singletonPavaBlocks (Nat.le_succ_of_le hm) w z,
        ← singletonPavaBlocksPrefix_eq_singletonPavaBlocks hm w z,
        Nat.min_eq_right (Nat.le_succ_of_le hm)]; simpa only [Nat.min_eq_right hm] using ih

/-- `singletonPavaBlocks w z` forms a chain on `[0, m)`. -/
theorem isPavaBlockChain_singletonPavaBlocks {m : ℕ} (w z : Fin m → ℝ) :
    IsPavaBlockChain 0 m (singletonPavaBlocks w z) := by
  simpa only [singletonPavaBlocksPrefix_eq_singletonPavaBlocks le_rfl w z, Nat.min_self] using
    isPavaBlockChain_singletonPavaBlocksPrefix w z m
end BlockChains

/-! ### Interior-split mean invariant and PAVA stack invariants -/

section SplitAndStackInvariant
/-- Single-block exactness and interior-split mean invariant on `[B.left, B.right)`. -/
def IsExactSplitBlock {m : ℕ} (w z : Fin m → ℝ) (B : PavaBlock) : Prop :=
  B.left < B.right ∧ B.right ≤ m ∧ B.weight = setWeight w (B.finset m) ∧
    B.mean = weightedMean w z (B.finset m) ∧
    ∀ r, B.left < r → r < B.right → weightedMean w z (finInterval m B.left r) ≤ B.mean

theorem isExactSplitBlock_def {m : ℕ} (w z : Fin m → ℝ) (B : PavaBlock) :
    IsExactSplitBlock w z B ↔ B.left < B.right ∧ B.right ≤ m ∧
      B.weight = setWeight w (B.finset m) ∧ B.mean = weightedMean w z (B.finset m) ∧
      ∀ r, B.left < r → r < B.right → weightedMean w z (finInterval m B.left r) ≤ B.mean := Iff.rfl

/-- Strictly positive weights give `0 < B.weight` for any `IsExactSplitBlock`. -/
theorem IsExactSplitBlock.weight_pos {m : ℕ} {w z : Fin m → ℝ} {B : PavaBlock}
    (hw : ∀ j, 0 < w j) (hB : IsExactSplitBlock w z B) : 0 < B.weight := by
  rw [isExactSplitBlock_def] at hB; rw [hB.2.2.1, PavaBlock.finset_eq_finInterval]
  exact setWeight_pos hw (finInterval_nonempty hB.1 hB.2.1)

/-- Prefix-vs-suffix equivalence on `[a, b)` for an interior cut `a < r < b ≤ m`. -/
theorem weightedMean_finInterval_left_le_iff_le_right {m a r b : ℕ} {w : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) (z : Fin m → ℝ) (har : a < r) (hrb : r < b) (hbm : b ≤ m) :
    weightedMean w z (finInterval m a r) ≤ weightedMean w z (finInterval m a b) ↔
      weightedMean w z (finInterval m a b) ≤ weightedMean w z (finInterval m r b) := by
  have hw1 := setWeight_pos hw (finInterval_nonempty har (le_trans hrb.le hbm))
  have hw2 := setWeight_pos hw (finInterval_nonempty hrb hbm)
  rw [show weightedMean w z (finInterval m a b) = (setWeight w (finInterval m a r) *
      weightedMean w z (finInterval m a r) + setWeight w (finInterval m r b) *
      weightedMean w z (finInterval m r b)) /
      (setWeight w (finInterval m a r) + setWeight w (finInterval m r b)) by
    rw [← finInterval_union_finInterval (m := m) har.le hrb.le,
      weightedMean_union_disjoint hw z (disjoint_finInterval le_rfl)],
    le_div_iff₀ (add_pos hw1 hw2), div_le_iff₀ (add_pos hw1 hw2)]
  constructor <;> intro h <;> nlinarith

/-- Equivalent suffix characterization of `IsExactSplitBlock` under strictly positive weights. -/
theorem isExactSplitBlock_iff_suffix {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {B : PavaBlock} : IsExactSplitBlock w z B ↔ B.left < B.right ∧ B.right ≤ m ∧
      B.weight = setWeight w (B.finset m) ∧ B.mean = weightedMean w z (B.finset m) ∧
      ∀ r, B.left < r → r < B.right → B.mean ≤ weightedMean w z (finInterval m r B.right) := by
  rw [isExactSplitBlock_def]; refine and_congr_right fun _ ↦ and_congr_right fun h2 ↦
    and_congr_right fun _ ↦ and_congr_right fun h4 ↦ forall_congr' fun r ↦
      forall_congr' fun har ↦ forall_congr' fun hrb ↦ ?_
  rw [h4, PavaBlock.finset_eq_finInterval]
  exact weightedMean_finInterval_left_le_iff_le_right hw z har hrb h2

/-- Any singleton block `⟨j.1, j.1 + 1, w j, z j⟩` satisfies `IsExactSplitBlock w z`. -/
theorem isExactSplitBlock_singleton {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (z : Fin m → ℝ) (j : Fin m) : IsExactSplitBlock w z ⟨j.val, j.val + 1, w j, z j⟩ := by
  rw [isExactSplitBlock_def]; refine ⟨Nat.lt_succ_self j.val, j.isLt, ?_, ?_, fun r h1 h2 ↦ by
      dsimp only at h1 h2; omega⟩ <;>
    rw [PavaBlock.finset_eq_finInterval, finInterval_singleton]
  · exact (setWeight_singleton w j).symm
  · exact (weightedMean_singleton z (hw j)).symm

/-- Any calibrated block `[a, b)` on which `z` is constant satisfies `IsExactSplitBlock w z`. -/
theorem isExactSplitBlock_of_const {m a b : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (hab : a < b) (hbm : b ≤ m)
    (hconst : ∀ i ∈ finInterval m a b, ∀ j ∈ finInterval m a b, z i = z j) :
    IsExactSplitBlock w z
      ⟨a, b, setWeight w (finInterval m a b), weightedMean w z (finInterval m a b)⟩ := by
  rw [isExactSplitBlock_def]; refine ⟨hab, hbm, rfl, rfl, fun r har hrb ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := finInterval_nonempty hab hbm
  have hcz : ∀ j ∈ finInterval m a b, z j = z j₀ := fun j hj ↦ hconst j hj j₀ hj₀
  rw [weightedMean_congr hcz, weightedMean_congr (fun j hj ↦ hcz j (mem_finInterval_iff.mpr
      ⟨(mem_finInterval_iff.mp hj).1, lt_trans (mem_finInterval_iff.mp hj).2 hrb⟩)),
    weightedMean_const hw (finInterval_nonempty hab hbm),
    weightedMean_const hw (finInterval_nonempty har (le_trans hrb.le hbm))]

/-- Pooling preservation of `IsExactSplitBlock` under `B₁.right = B₂.left` and `B₁.mean ≤ B₂.mean`.
-/
theorem IsExactSplitBlock.merge {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {B₁ B₂ : PavaBlock} (h₁ : IsExactSplitBlock w z B₁) (h₂ : IsExactSplitBlock w z B₂)
    (hadj : B₁.right = B₂.left) (hviol : B₁.mean ≤ B₂.mean) :
    IsExactSplitBlock w z (B₁.merge B₂) ∧
      B₁.mean ≤ (B₁.merge B₂).mean ∧ (B₁.merge B₂).mean ≤ B₂.mean := by
  have h1' := (isExactSplitBlock_def w z B₁).mp h₁; have h2' := (isExactSplitBlock_def w z B₂).mp h₂
  have hb := le_merge_mean_of_le (h₁.weight_pos hw) (h₂.weight_pos hw) hviol
  refine ⟨?_, hb⟩; rw [isExactSplitBlock_def]
  have hfin := PavaBlock.finset_merge (m := m) h1'.1.le hadj h2'.1.le
  have hdisj : Disjoint (B₁.finset m) (B₂.finset m) := by
    rw [PavaBlock.finset_eq_finInterval, PavaBlock.finset_eq_finInterval]
    exact disjoint_finInterval hadj.le
  have hm : (B₁.merge B₂).mean = weightedMean w z ((B₁.merge B₂).finset m) := by
    rw [PavaBlock.merge_mean, hfin, weightedMean_union_disjoint hw z hdisj,
      h1'.2.2.1, h2'.2.2.1, h1'.2.2.2.1, h2'.2.2.2.1]
  refine ⟨lt_trans h1'.1 (hadj.symm ▸ h2'.1), h2'.2.1, by rw [PavaBlock.merge_weight, hfin,
    setWeight_union_disjoint w hdisj, h1'.2.2.1, h2'.2.2.1], hm, fun r har hrb ↦ ?_⟩
  simp only [PavaBlock.merge_left] at har; simp only [PavaBlock.merge_right] at hrb
  rcases lt_trichotomy r B₁.right with hlt | rfl | hgt
  · exact le_trans (h1'.2.2.2.2 r har hlt) hb.1
  · rw [PavaBlock.merge_left, ← PavaBlock.finset_eq_finInterval, ← h1'.2.2.2.1]; exact hb.1
  · have hs := le_trans hb.2 (((isExactSplitBlock_iff_suffix hw).mp h₂).2.2.2.2 r (hadj ▸ hgt) hrb)
    rw [hm, PavaBlock.finset_eq_finInterval, PavaBlock.merge_left, PavaBlock.merge_right] at hs ⊢
    exact (weightedMean_finInterval_left_le_iff_le_right hw z har hrb h2'.2.1).mpr hs

/-- Stack invariant on `[a, b)`: contiguous `IsExactSplitBlock` chain, strictly decreasing means.
-/
def IsPavaStack {m : ℕ} (w z : Fin m → ℝ) (a b : ℕ) (stk : List PavaBlock) : Prop :=
  IsPavaBlockChain a b stk ∧ (∀ B ∈ stk, IsExactSplitBlock w z B) ∧
    (stk.map PavaBlock.mean).Pairwise (· > ·)

theorem isPavaStack_def {m : ℕ} (w z : Fin m → ℝ) (a b : ℕ) (stk : List PavaBlock) :
    IsPavaStack w z a b stk ↔ IsPavaBlockChain a b stk ∧
      (∀ B ∈ stk, IsExactSplitBlock w z B) ∧ (stk.map PavaBlock.mean).Pairwise (· > ·) := Iff.rfl

/-- Empty stack invariant on `[a, a)`. -/
theorem isPavaStack_nil {m : ℕ} (w z : Fin m → ℝ) (a : ℕ) : IsPavaStack w z a a [] :=
  ⟨IsPavaBlockChain.nil a, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩

private theorem pavaPoolRev_invariant (P : PavaBlock → Prop)
    (hm : ∀ {A B : PavaBlock}, P A → P B → A.right = B.left → A.mean ≤ B.mean → P (A.merge B))
    (hlt : ∀ {B : PavaBlock}, P B → B.left < B.right) {a : ℕ} :
    ∀ (rev : List PavaBlock) (B : PavaBlock), IsPavaBlockChain a B.left rev.reverse →
      (∀ A ∈ rev, P A) → (rev.map PavaBlock.mean).Pairwise (· < ·) → P B →
      IsPavaBlockChain a B.right (pavaPoolRev rev B).reverse ∧
        (∀ A ∈ (pavaPoolRev rev B).reverse, P A) ∧
        (((pavaPoolRev rev B).reverse).map PavaBlock.mean).Pairwise (· > ·)
  | [], B, hch, _, _, hB => by
    simp only [List.reverse_nil, isPavaBlockChain_nil_iff] at hch
    simp only [pavaPoolRev_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      isPavaBlockChain_cons_iff, isPavaBlockChain_nil_iff, List.mem_singleton, forall_eq,
      List.map_cons, List.map_nil, List.pairwise_singleton]
    exact ⟨⟨hch.symm, hlt hB, trivial⟩, hB, trivial⟩
  | prev :: rest, B, hch, hrev, hpair, hB => by
    rw [List.reverse_cons, isPavaBlockChain_append_singleton_iff] at hch
    obtain ⟨hadj, hpl, hrc⟩ := hch; rw [List.map_cons, List.pairwise_cons] at hpair
    have hrest : ∀ A ∈ rest, P A := fun A hA ↦ hrev A (List.mem_cons_of_mem prev hA)
    rw [pavaPoolRev_cons]; split_ifs with hv
    · exact pavaPoolRev_invariant P hm hlt rest (prev.merge B) hrc hrest hpair.2
        (hm (hrev prev List.mem_cons_self) hB hadj hv)
    · have hgt : prev.mean > B.mean := lt_of_not_ge hv
      refine ⟨by simp only [List.reverse_cons]; exact (hrc.append (.cons prev [] rfl hpl
          (.nil prev.right))).append (.cons B [] hadj.symm (hlt hB) (.nil B.right)),
        fun A hA ↦ by rw [List.mem_reverse, List.mem_cons] at hA
                      rcases hA with rfl | hA' <;> [exact hB; exact hrev A hA'], ?_⟩
      rw [List.map_reverse, List.pairwise_reverse, List.map_cons, List.pairwise_cons]
      refine ⟨fun μ hμ ↦ ?_, List.pairwise_cons.mpr hpair⟩
      rw [List.mem_map] at hμ; obtain ⟨A, hA, rfl⟩ := hμ
      rcases List.mem_cons.mp hA with rfl | hA'
      · exact hgt
      · exact lt_trans hgt (hpair.1 A.mean (List.mem_map_of_mem hA'))

private theorem pavaRunBlocks_invariant (P : PavaBlock → Prop)
    (hm : ∀ {A B : PavaBlock}, P A → P B → A.right = B.left → A.mean ≤ B.mean → P (A.merge B))
    (hlt : ∀ {B : PavaBlock}, P B → B.left < B.right) {b : ℕ} {blocks : List PavaBlock}
    (hchain : IsPavaBlockChain 0 b blocks) (hblocks : ∀ B ∈ blocks, P B) :
    IsPavaBlockChain 0 b (pavaRunBlocks blocks) ∧ (∀ B ∈ pavaRunBlocks blocks, P B) ∧
      ((pavaRunBlocks blocks).map PavaBlock.mean).Pairwise (· > ·) := by
  induction blocks using List.reverseRecOn generalizing b with
  | nil => rw [isPavaBlockChain_nil_iff] at hchain; subst hchain; exact ⟨.nil 0, by simp, .nil⟩
  | append_singleton bs B ih =>
    rw [isPavaBlockChain_append_singleton_iff] at hchain; obtain ⟨rfl, _, hbs⟩ := hchain
    have ih' := ih hbs fun A hA ↦ hblocks A (List.mem_append_left [B] hA)
    rw [pavaRunBlocks_append_singleton, pavaPushBlock_def]
    exact pavaPoolRev_invariant P hm hlt (pavaRunBlocks bs).reverse B
      (by rw [List.reverse_reverse]; exact ih'.1) (fun A hA ↦ ih'.2.1 A (List.mem_reverse.mp hA))
      (by rw [List.map_reverse, List.pairwise_reverse]; exact ih'.2.2)
      (hblocks B (List.mem_append_right bs (List.mem_singleton.mpr rfl)))

/-- Pushing an `IsExactSplitBlock` block `B` onto `stk` preserves `IsPavaStack`. -/
theorem isPavaStack_pavaPushBlock {m c a b : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {stk : List PavaBlock} {B : PavaBlock} (hstk : IsPavaStack w z c a stk)
    (hB : IsExactSplitBlock w z B) (hleft : B.left = a) (hright : B.right = b) :
    IsPavaStack w z c b (pavaPushBlock stk B) := by
  rw [isPavaStack_def] at hstk ⊢; rw [pavaPushBlock_def, ← hright]
  exact pavaPoolRev_invariant (IsExactSplitBlock w z)
    (fun h1 h2 hadj hv ↦ (h1.merge hw h2 hadj hv).1) (fun h ↦ h.1) stk.reverse B
    (by rw [List.reverse_reverse, hleft]; exact hstk.1)
    (fun A hA ↦ hstk.2.1 A (List.mem_reverse.mp hA))
    (by rw [List.map_reverse, List.pairwise_reverse]; exact hstk.2.2) hB

/-- Pooling the tail of `stk ++ [B]` preserves `IsPavaStack` on `[c, b)`. -/
theorem isPavaStack_pavaPoolTail_append_singleton {m c a b : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {stk : List PavaBlock} {B : PavaBlock}
    (hstk : IsPavaStack w z c a stk) (hB : IsExactSplitBlock w z B)
    (hleft : B.left = a) (hright : B.right = b) :
    IsPavaStack w z c b (pavaPoolTail (stk ++ [B])) := by
  rw [← pavaPushBlock_eq_pavaPoolTail]; exact isPavaStack_pavaPushBlock hw hstk hB hleft hright

/-- `pavaPoolTail` acts as the identity on any stack already satisfying `IsPavaStack`. -/
theorem pavaPoolTail_eq_self_of_isPavaStack {m a b : ℕ} {w z : Fin m → ℝ}
    {stk : List PavaBlock} (hstk : IsPavaStack w z a b stk) : pavaPoolTail stk = stk := by
  rw [isPavaStack_def] at hstk; rw [pavaPoolTail_def]; cases hrev : stk.reverse with
  | nil => exact (List.reverse_eq_nil_iff.mp hrev).symm
  | cons last revInit =>
    have hstk_eq : stk = revInit.reverse ++ [last] := by
      rw [← List.reverse_reverse stk, hrev, List.reverse_cons]
    have hpair : (stk.reverse.map PavaBlock.mean).Pairwise (· < ·) := by
      rw [List.map_reverse, List.pairwise_reverse]; exact hstk.2.2
    rw [hrev, List.map_cons, List.pairwise_cons] at hpair; cases revInit with
    | nil => simp only [pavaPoolRev_nil, List.reverse_singleton]
             simpa only [List.reverse_nil, List.nil_append] using hstk_eq.symm
    | cons prev _ =>
      dsimp only; rw [pavaPoolRev_cons]; split_ifs with hle
      · exact absurd (hpair.1 prev.mean (List.mem_map_of_mem List.mem_cons_self)) (not_lt_of_ge hle)
      · rw [← hrev, List.reverse_reverse]

/-- Running `pavaRunBlocks` on a chain of `IsExactSplitBlock` blocks yields `IsPavaStack`. -/
theorem isPavaStack_pavaRunBlocks {m b : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {blocks : List PavaBlock} (hchain : IsPavaBlockChain 0 b blocks)
    (hblocks : ∀ B ∈ blocks, IsExactSplitBlock w z B) :
    IsPavaStack w z 0 b (pavaRunBlocks blocks) :=
  pavaRunBlocks_invariant (IsExactSplitBlock w z)
    (fun h1 h2 hadj hv ↦ (h1.merge hw h2 hadj hv).1) (fun h ↦ h.1) hchain hblocks
end SplitAndStackInvariant

/-! ### Summation-by-parts variational optimality and standard PAVA -/

section SummationByPartsAndStandardPava
/-- Discrete summation-by-parts inequality on a single `IsExactSplitBlock`. -/
theorem sum_mul_sub_mul_le_zero_of_isExactSplitBlock {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {B : PavaBlock} (hB : IsExactSplitBlock w z B)
    {g : Fin m → ℝ} (hg : g ∈ antitoneCone (id : Fin m → Fin m)) :
    ∑ j ∈ B.finset m, w j * (z j - B.mean) * (g j - B.mean) ≤ 0 := by
  rw [isExactSplitBlock_def] at hB; obtain ⟨_, hr, _, hm, hsp⟩ := hB
  let R : ℕ → ℝ := fun r ↦ ∑ j ∈ finInterval m B.left r, w j * (z j - B.mean)
  let S : ℕ → ℝ := fun r ↦ ∑ j ∈ finInterval m B.left r, w j * (z j - B.mean) * (g j - B.mean)
  have hRl : ∀ r, B.left < r → r < B.right → R r ≤ 0 := fun r ha hb ↦ by
    rw [show R r = setWeight w (finInterval m B.left r) *
        (weightedMean w z (finInterval m B.left r) - B.mean) by
      dsimp only [R]; rw [mul_sub, setWeight_mul_weightedMean hw z, setWeight_def, Finset.sum_mul,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_nonpos_of_nonneg_of_nonpos
      (setWeight_pos hw (finInterval_nonempty ha (le_trans hb.le hr))).le
      (sub_nonpos.mpr (hsp r ha hb))
  have hRe : R B.right = 0 := by
    dsimp only [R]; rw [← PavaBlock.finset_eq_finInterval, show ∑ j ∈ B.finset m,
        w j * (z j - B.mean) = (∑ j ∈ B.finset m, w j * z j) - setWeight w (B.finset m) * B.mean by
      rw [setWeight_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hm, setWeight_mul_weightedMean hw z (B.finset m), sub_self]
  have hstep : ∀ n : ℕ, ∀ hn : B.left + n < B.right, S (B.left + (n + 1)) -
      R (B.left + (n + 1)) * (g ⟨B.left + n, lt_of_lt_of_le hn hr⟩ - B.mean) ≤ 0 := by
    intro n; induction n with
    | zero => intro hn; simp [S, R, finInterval_singleton (⟨B.left, lt_of_lt_of_le hn hr⟩ : Fin m)]
    | succ n ih =>
      intro hn; let p : Fin m := ⟨B.left + n, lt_of_lt_of_le (Nat.lt_of_succ_lt hn) hr⟩
      let c : Fin m := ⟨B.left + (n + 1), lt_of_lt_of_le hn hr⟩
      have hnot : c ∉ finInterval m B.left (B.left + (n + 1)) := fun h ↦ by
        have hlt := (mem_finInterval_iff.mp h).2; dsimp only [c] at hlt; omega
      have hS : S (B.left + (n + 1) + 1) = S (B.left + (n + 1)) +
          w c * (z c - B.mean) * (g c - B.mean) := by
        dsimp only [S]; rw [finInterval_insert_succ (by omega) (lt_of_lt_of_le hn hr),
          Finset.sum_insert hnot]; ring
      have hR : R (B.left + (n + 1) + 1) = R (B.left + (n + 1)) + w c * (z c - B.mean) := by
        dsimp only [R]; rw [finInterval_insert_succ (by omega) (lt_of_lt_of_le hn hr),
          Finset.sum_insert hnot]; ring
      rw [show S (B.left + (n + 1 + 1)) - R (B.left + (n + 1 + 1)) * (g c - B.mean) =
          (S (B.left + (n + 1)) - R (B.left + (n + 1)) * (g p - B.mean)) +
            R (B.left + (n + 1)) * (g p - g c) by
        rw [← Nat.add_assoc B.left (n + 1) 1, hS, hR]; ring]
      exact add_nonpos (ih (Nat.lt_of_succ_lt hn)) (mul_nonpos_of_nonpos_of_nonneg
        (hRl (B.left + (n + 1)) (by omega) hn) (sub_nonneg.mpr (hg (Nat.le_succ _))))
  have hres := hstep (B.right - B.left - 1) (by omega)
  rw [show B.left + (B.right - B.left - 1 + 1) = B.right by omega,
    hRe, zero_mul, sub_zero] at hres
  simpa only [S, ← PavaBlock.finset_eq_finInterval] using hres

private lemma list_sum_nonpos : ∀ {l : List ℝ}, (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0
  | [], _ => le_rfl
  | x :: _, h => add_nonpos (h x List.mem_cons_self)
      (list_sum_nonpos fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Any stack `stk` satisfying `IsPavaStack w z 0 m stk` evaluates to `antitoneLSE id w z`. -/
theorem pavaEvalStack_eq_antitoneLSE_of_isPavaStack {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {stk : List PavaBlock} (hstk : IsPavaStack w z 0 m stk) :
    pavaEvalStack stk = antitoneLSE (id : Fin m → Fin m) w z := by
  rw [eq_antitoneLSE_iff_variational hw]; rw [isPavaStack_def] at hstk
  refine ⟨hstk.1.pavaEvalStack_mem_antitoneCone (hstk.2.2.imp fun h ↦ h.le), fun g hg ↦ ?_⟩
  rw [← finInterval_zero_eq_univ m, hstk.1.sum_finInterval_eq]
  refine list_sum_nonpos fun x hx ↦ ?_
  rw [List.mem_map] at hx; obtain ⟨B, hB, rfl⟩ := hx
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hstk.1.pavaEvalStack_eq_mean hB hj]]
  exact sum_mul_sub_mul_le_zero_of_isExactSplitBlock hw (hstk.2.1 B hB) hg

private lemma pavaEvalStack_castLE {m k : ℕ} (hk : k ≤ m) :
    ∀ (stk : List PavaBlock) (i : Fin k), pavaEvalStack stk i = pavaEvalStack stk (Fin.castLE hk i)
  | [], _ => rfl
  | _ :: rest, i => by
    simp only [pavaEvalStack_cons, Fin.val_castLE]; split_ifs
    · rfl
    · exact pavaEvalStack_castLE hk rest i

private lemma sum_finInterval_castLE {m k a b : ℕ} (hk : k ≤ m) (hbk : b ≤ k) (φ : Fin m → ℝ) :
    ∑ i ∈ finInterval k a b, φ (Fin.castLE hk i) = ∑ j ∈ finInterval m a b, φ j :=
  Finset.sum_bij (fun i _ ↦ Fin.castLE hk i)
    (fun _ hi ↦ mem_finInterval_iff.mpr
      ⟨(mem_finInterval_iff.mp hi).1, (mem_finInterval_iff.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le (mem_finInterval_iff.mp hj).2 hbk⟩,
      mem_finInterval_iff.mpr ⟨(mem_finInterval_iff.mp hj).1, (mem_finInterval_iff.mp hj).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Prefix optimality for `k ≤ m`: restricting a valid stack on `[0, k)` gives `antitoneLSE`. -/
theorem pavaEvalStack_castLE_eq_antitoneLSE_of_isPavaStack {m k : ℕ} (hk : k ≤ m)
    {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) {stk : List PavaBlock}
    (hstk : IsPavaStack w z 0 k stk) :
    (fun i : Fin k ↦ pavaEvalStack stk (Fin.castLE hk i)) =
      antitoneLSE (id : Fin k → Fin k) (fun i ↦ w (Fin.castLE hk i))
        (fun i ↦ z (Fin.castLE hk i)) := by
  have hwm : ∀ a b, b ≤ k → weightedMean (fun i : Fin k ↦ w (Fin.castLE hk i))
      (fun i : Fin k ↦ z (Fin.castLE hk i)) (finInterval k a b) =
      weightedMean w z (finInterval m a b) := fun a b hbk ↦ by
    rw [weightedMean_def, weightedMean_def, setWeight_def, setWeight_def,
      sum_finInterval_castLE hk hbk (fun j ↦ w j * z j), sum_finInterval_castLE hk hbk w]
  have hstk_k : IsPavaStack (fun i : Fin k ↦ w (Fin.castLE hk i))
      (fun i : Fin k ↦ z (Fin.castLE hk i)) 0 k stk := by
    rw [isPavaStack_def] at hstk ⊢; refine ⟨hstk.1, fun B hB ↦ ?_, hstk.2.2⟩
    have hBk := (hstk.1.bounds_of_mem hB).2.2
    have hBm := (isExactSplitBlock_def w z B).mp (hstk.2.1 B hB)
    rw [isExactSplitBlock_def]; refine ⟨hBm.1, hBk, ?_, ?_, fun r har hrb ↦ ?_⟩
    · rw [hBm.2.2.1, PavaBlock.finset_eq_finInterval, PavaBlock.finset_eq_finInterval,
        setWeight_def, setWeight_def, sum_finInterval_castLE hk hBk w]
    · rw [hBm.2.2.2.1, PavaBlock.finset_eq_finInterval, PavaBlock.finset_eq_finInterval,
        hwm _ _ hBk]
    · rw [hwm _ _ (le_trans hrb.le hBk)]; exact hBm.2.2.2.2 r har hrb
  rw [← funext (pavaEvalStack_castLE hk stk)]
  exact pavaEvalStack_eq_antitoneLSE_of_isPavaStack (fun i ↦ hw _) hstk_k

/-- Standard PAVA produces a valid `IsPavaStack w z 0 m`. -/
theorem isPavaStack_standardPavaStack {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) :
    IsPavaStack w z 0 m (standardPavaStack w z) := by
  rw [standardPavaStack_def]
  refine isPavaStack_pavaRunBlocks hw (isPavaBlockChain_singletonPavaBlocks w z) fun B hB ↦ ?_
  rw [singletonPavaBlocks_def, List.mem_map] at hB; obtain ⟨j, _, rfl⟩ := hB
  exact isExactSplitBlock_singleton hw z j

/-- Main correctness theorem for Standard PAVA: `standardPava w z = antitoneLSE id w z`. -/
theorem standardPava_eq_antitoneLSE {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) :
    standardPava w z = antitoneLSE (id : Fin m → Fin m) w z := by
  rw [standardPava_def]
  exact pavaEvalStack_eq_antitoneLSE_of_isPavaStack hw (isPavaStack_standardPavaStack hw)

/-- The cached block means of `standardPavaStack w z` are strictly decreasing. -/
theorem pairwise_gt_standardPavaStack_mean {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) :
    ((standardPavaStack w z).map PavaBlock.mean).Pairwise (· > ·) :=
  ((isPavaStack_def w z 0 m _).mp (isPavaStack_standardPavaStack hw)).2.2

private lemma mem_eq_of_mean_eq_of_nodup :
    ∀ {stk : List PavaBlock}, (stk.map PavaBlock.mean).Nodup →
      ∀ {B B' : PavaBlock}, B ∈ stk → B' ∈ stk → B'.mean = B.mean → B' = B
  | [], _, _, _, hB, _, _ => absurd hB List.not_mem_nil
  | _ :: _, hn, _, _, hB, hB', hm => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hB with rfl | h1 <;> rcases List.mem_cons.mp hB' with rfl | h2
    · rfl
    · exact absurd (hm ▸ List.mem_map_of_mem h2) hn.1
    · exact absurd (hm.symm ▸ List.mem_map_of_mem h1) hn.1
    · exact mem_eq_of_mean_eq_of_nodup hn.2 h1 h2 hm

/-- Every block `B ∈ standardPavaStack w z` equals `levelFinset (antitoneLSE id w z) B.mean`. -/
theorem finset_eq_levelFinset_of_mem_standardPavaStack {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {B : PavaBlock} (hB : B ∈ standardPavaStack w z) :
    B.finset m = levelFinset (antitoneLSE (id : Fin m → Fin m) w z) B.mean := by
  have hstk := (isPavaStack_def w z 0 m _).mp (isPavaStack_standardPavaStack hw)
  rw [← standardPava_eq_antitoneLSE hw, standardPava_def]; ext j; rw [mem_levelFinset_iff]
  refine ⟨fun hj ↦ hstk.1.pavaEvalStack_eq_mean hB hj, fun hj ↦ ?_⟩
  obtain ⟨B', hB', hj'⟩ := hstk.1.exists_mem_finset (Nat.zero_le j.val) j.isLt
  exact (mem_eq_of_mean_eq_of_nodup (hstk.2.2.imp fun h ↦ h.ne') hB hB'
    ((hstk.1.pavaEvalStack_eq_mean hB' hj').symm.trans hj)) ▸ hj'
end SummationByPartsAndStandardPava

/-! ### Canonical stack uniqueness and pre-pooled equivalence -/

section CanonicalUniquenessAndPrePooled
private lemma right_le_of_eval_eq {m a b : ℕ} (hbm : b ≤ m) {A B : PavaBlock}
    {r₁ r₂ : List PavaBlock} (h1 : IsPavaBlockChain a b (A :: r₁))
    (h2 : IsPavaBlockChain a b (B :: r₂)) (hp : ((A :: r₁).map PavaBlock.mean).Pairwise (· > ·))
    (hm : A.mean = B.mean) (he : ∀ j : Fin m, a ≤ j.val → j.val < b →
      pavaEvalStack (A :: r₁) j = pavaEvalStack (B :: r₂) j) : B.right ≤ A.right := by
  by_contra hlt; rw [not_le] at hlt; have h1' := isPavaBlockChain_cons_iff.mp h1
  have h2' := isPavaBlockChain_cons_iff.mp h2; rw [List.map_cons, List.pairwise_cons] at hp
  let j₁ : Fin m := ⟨A.right, lt_of_lt_of_le hlt (le_trans h2'.2.2.le hbm)⟩
  obtain ⟨B', hB', hj⟩ := h1'.2.2.exists_mem_finset (j := j₁) le_rfl (lt_of_lt_of_le hlt h2'.2.2.le)
  exact absurd ((h1.pavaEvalStack_eq_mean (List.mem_cons_of_mem A hB') hj).symm.trans
    ((he j₁ (by dsimp [j₁]; omega) (lt_of_lt_of_le hlt h2'.2.2.le)).trans ((h2.pavaEvalStack_eq_mean
      List.mem_cons_self (PavaBlock.mem_finset_iff.mpr ⟨by dsimp [j₁]; omega, hlt⟩)).trans
      hm.symm))) (hp.1 B'.mean (List.mem_map_of_mem hB')).ne

private theorem eq_of_isPavaBlockChain_of_eval_eq_aux {m : ℕ} {w z : Fin m → ℝ} :
    ∀ {a b : ℕ} (_ : b ≤ m) {s₁ s₂ : List PavaBlock},
      IsPavaBlockChain a b s₁ → IsPavaBlockChain a b s₂ →
      (∀ B ∈ s₁, B.weight = setWeight w (B.finset m) ∧ B.mean = weightedMean w z (B.finset m)) →
      (∀ B ∈ s₂, B.weight = setWeight w (B.finset m) ∧ B.mean = weightedMean w z (B.finset m)) →
      (s₁.map PavaBlock.mean).Pairwise (· > ·) → (s₂.map PavaBlock.mean).Pairwise (· > ·) →
      (∀ j : Fin m, a ≤ j.val → j.val < b → pavaEvalStack s₁ j = pavaEvalStack s₂ j) → s₁ = s₂
  | _, _, _, [], _, h1, h2, _, _, _, _, _ => by
    rw [isPavaBlockChain_nil_iff] at h1; subst h1
    rw [isPavaBlockChain_self_iff] at h2; exact h2.symm
  | _, _, _, _ :: _, [], h1, h2, _, _, _, _, _ => by
    rw [isPavaBlockChain_nil_iff] at h2; subst h2
    rw [isPavaBlockChain_self_iff] at h1; exact absurd h1 (List.cons_ne_nil _ _)
  | a, b, hbm, B₁ :: r₁, B₂ :: r₂, h1, h2, hc₁, hc₂, hp₁, hp₂, he => by
    have h1' := isPavaBlockChain_cons_iff.mp h1; have h2' := isPavaBlockChain_cons_iff.mp h2
    have ha1 : a < B₁.right := h1'.1 ▸ h1'.2.1; have ha2 : a < B₂.right := h2'.1 ▸ h2'.2.1
    have hm : B₁.mean = B₂.mean := (h1.pavaEvalStack_eq_mean List.mem_cons_self
      (PavaBlock.mem_finset_iff.mpr ⟨h1'.1.le, ha1⟩)).symm.trans
      ((he ⟨a, lt_of_lt_of_le ha1 (le_trans h1'.2.2.le hbm)⟩ le_rfl
        (lt_of_lt_of_le ha1 h1'.2.2.le)).trans (h2.pavaEvalStack_eq_mean List.mem_cons_self
        (PavaBlock.mem_finset_iff.mpr ⟨h2'.1.le, ha2⟩)))
    have hr : B₁.right = B₂.right := le_antisymm
      (right_le_of_eval_eq hbm h2 h1 hp₂ hm.symm fun j ha hb ↦ (he j ha hb).symm)
      (right_le_of_eval_eq hbm h1 h2 hp₁ hm he)
    rw [List.map_cons, List.pairwise_cons] at hp₁ hp₂
    have hB : B₁ = B₂ := by
      ext <;> [exact h1'.1.trans h2'.1.symm; exact hr;
        rw [(hc₁ B₁ List.mem_cons_self).1, (hc₂ B₂ List.mem_cons_self).1,
          PavaBlock.finset_eq_finInterval, PavaBlock.finset_eq_finInterval, h1'.1, h2'.1, hr];
        exact hm]
    rw [hB, eq_of_isPavaBlockChain_of_eval_eq_aux hbm h1'.2.2 (hr ▸ h2'.2.2)
      (fun A hA ↦ hc₁ A (List.mem_cons_of_mem B₁ hA))
      (fun A hA ↦ hc₂ A (List.mem_cons_of_mem B₂ hA)) hp₁.2 hp₂.2 fun j hBj hjb ↦ by
        rw [← show pavaEvalStack (B₁ :: r₁) j = pavaEvalStack r₁ j by
            rw [pavaEvalStack_cons, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)],
          ← show pavaEvalStack (B₂ :: r₂) j = pavaEvalStack r₂ j by
            rw [pavaEvalStack_cons, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]]
        exact he j (h1'.1 ▸ le_trans h1'.2.1.le hBj) hjb]

/-- Canonical stack uniqueness: any calibrated contiguous block partition `stk` of `[0, m)` with
strictly decreasing means evaluating to `antitoneLSE id w z` equals `standardPavaStack w z`. -/
theorem eq_standardPavaStack_of_eval_eq {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {stk : List PavaBlock} (hchain : IsPavaBlockChain 0 m stk)
    (hcal : ∀ B ∈ stk, B.weight = setWeight w (B.finset m) ∧
      B.mean = weightedMean w z (B.finset m))
    (hpair : (stk.map PavaBlock.mean).Pairwise (· > ·))
    (heval : pavaEvalStack stk = antitoneLSE (id : Fin m → Fin m) w z) :
    stk = standardPavaStack w z := by
  have hstd := (isPavaStack_def w z 0 m _).mp (isPavaStack_standardPavaStack hw)
  exact eq_of_isPavaBlockChain_of_eval_eq_aux le_rfl hchain hstd.1 hcal
    (fun B hB ↦ have hB' := (isExactSplitBlock_def w z B).mp (hstd.2.1 B hB)
      ⟨hB'.2.2.1, hB'.2.2.2.1⟩) hpair hstd.2.2
    fun j _ _ ↦ by rw [heval, ← standardPava_def, standardPava_eq_antitoneLSE hw]

private lemma pavaRunBlocks_calibrated {m b : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {blocks : List PavaBlock} (hchain : IsPavaBlockChain 0 b blocks) (hbm : b ≤ m)
    (hcal : ∀ B ∈ blocks, B.weight = setWeight w (B.finset m) ∧
      B.mean = weightedMean w z (B.finset m)) :
    IsPavaBlockChain 0 b (pavaRunBlocks blocks) ∧ (∀ B ∈ pavaRunBlocks blocks,
      B.left < B.right ∧ B.right ≤ m ∧ B.weight = setWeight w (B.finset m) ∧
        B.mean = weightedMean w z (B.finset m)) ∧
      ((pavaRunBlocks blocks).map PavaBlock.mean).Pairwise (· > ·) :=
  pavaRunBlocks_invariant (fun B ↦ B.left < B.right ∧ B.right ≤ m ∧
      B.weight = setWeight w (B.finset m) ∧ B.mean = weightedMean w z (B.finset m))
    (fun {B₁ B₂} h1 h2 hadj _ ↦ by
      have hf := PavaBlock.finset_merge (m := m) h1.1.le hadj h2.1.le
      have hd : Disjoint (B₁.finset m) (B₂.finset m) := by
        rw [PavaBlock.finset_eq_finInterval, PavaBlock.finset_eq_finInterval]
        exact disjoint_finInterval hadj.le
      exact ⟨lt_trans h1.1 (hadj.symm ▸ h2.1), h2.2.1,
        by rw [PavaBlock.merge_weight, hf, setWeight_union_disjoint w hd, h1.2.2.1, h2.2.2.1],
        by rw [PavaBlock.merge_mean, hf, weightedMean_union_disjoint hw z hd,
          h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2]⟩)
    (fun h ↦ h.1) hchain fun B hB ↦
      have hb := hchain.bounds_of_mem hB; ⟨hb.2.1, le_trans hb.2.2 hbm, hcal B hB⟩

private lemma isPavaBlockChain_split_append {a b : ℕ} :
    ∀ {l₁ l₂ : List PavaBlock}, IsPavaBlockChain a b (l₁ ++ l₂) →
      ∃ c, IsPavaBlockChain a c l₁ ∧ IsPavaBlockChain c b l₂
  | [], _, h => ⟨a, .nil a, h⟩
  | B :: _, _, h => by
    rw [List.cons_append, isPavaBlockChain_cons_iff] at h
    obtain ⟨c, h1, h2⟩ := isPavaBlockChain_split_append h.2.2; exact ⟨c, .cons B _ h.1 h.2.1 h1, h2⟩

private def PavaBlockRel (blocks : List PavaBlock) (m k : ℕ) (hk : k = blocks.length)
    (A₁ A₂ : PavaBlock) : Prop := A₁.weight = A₂.weight ∧ A₁.mean = A₂.mean ∧
  A₁.finset m = (A₂.finset k).biUnion fun r ↦ (blocks[r.val]'(hk ▸ r.isLt)).finset m

private lemma pavaPoolRev_forall₂_rel {m k : ℕ} (blocks : List PavaBlock) (hk : k = blocks.length) :
    ∀ (rev₁ rev₂ : List PavaBlock) (B₁ B₂ : PavaBlock),
      IsPavaBlockChain 0 B₁.left rev₁.reverse → B₁.left < B₁.right →
      IsPavaBlockChain 0 B₂.left rev₂.reverse → B₂.left < B₂.right →
      List.Forall₂ (PavaBlockRel blocks m k hk) rev₁ rev₂ → PavaBlockRel blocks m k hk B₁ B₂ →
      List.Forall₂ (PavaBlockRel blocks m k hk) (pavaPoolRev rev₁ B₁) (pavaPoolRev rev₂ B₂)
  | [], _, _, _, _, _, _, _, hF, hB => by cases hF; exact .cons hB .nil
  | p₁ :: _, _, B₁, B₂, hch₁, hB₁, hch₂, hB₂, hF, hB => by
    cases hF with | cons hp hr =>
      rename_i p₂ _
      rw [List.reverse_cons, isPavaBlockChain_append_singleton_iff] at hch₁ hch₂
      obtain ⟨ha₁, hp₁, hr₁⟩ := hch₁; obtain ⟨ha₂, hp₂, hr₂⟩ := hch₂
      rw [pavaPoolRev_cons, pavaPoolRev_cons]
      have hcmp : (p₁.mean ≤ B₁.mean) ↔ (p₂.mean ≤ B₂.mean) := by rw [hp.2.1, hB.2.1]
      split_ifs with h1 h2 h2
      · exact pavaPoolRev_forall₂_rel blocks hk _ _ (p₁.merge B₁) (p₂.merge B₂)
          hr₁ (lt_trans hp₁ (ha₁.symm ▸ hB₁)) hr₂ (lt_trans hp₂ (ha₂.symm ▸ hB₂)) hr
          ⟨by rw [PavaBlock.merge_weight, PavaBlock.merge_weight, hp.1, hB.1],
            by rw [PavaBlock.merge_mean, PavaBlock.merge_mean, hp.1, hp.2.1, hB.1, hB.2.1],
            by rw [PavaBlock.finset_merge hp₁.le ha₁ hB₁.le,
              PavaBlock.finset_merge hp₂.le ha₂ hB₂.le, Finset.union_biUnion, hp.2.2, hB.2.2]⟩
      · exact absurd (hcmp.mp h1) h2
      · exact absurd (hcmp.mpr h2) h1
      · exact .cons hB (.cons hp hr)

private lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {y : β}, y ∈ l₂ → ∃ x ∈ l₁, R x y
  | _, _, .cons hxy hrest, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hR⟩ := forall₂_mem_right hrest hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hR⟩

private lemma left_le_left_of_isPavaBlockChain :
    ∀ {a b : ℕ} {l : List PavaBlock}, IsPavaBlockChain a b l →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i].left ≤ l[j].left
  | _, _, [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _, _, _ :: _, _, 0, 0, _, _, _ => le_rfl
  | _, _, _ :: _, h, 0, _ + 1, _, hj, _ => by
    rw [isPavaBlockChain_cons_iff] at h; exact le_trans (h.1 ▸ h.2.1.le)
      (h.2.2.bounds_of_mem (List.getElem_mem (Nat.succ_lt_succ_iff.mp hj))).1
  | _, _, _ :: _, h, _ + 1, _ + 1, hi, hj, hij => by
    rw [isPavaBlockChain_cons_iff] at h; exact left_le_left_of_isPavaBlockChain h.2.2
      (Nat.succ_lt_succ_iff.mp hi) (Nat.succ_lt_succ_iff.mp hj) (Nat.succ_le_succ_iff.mp hij)

private lemma isPavaBlockChain_of_endpoints :
    ∀ {a b : ℕ} {l₁ l₂ : List PavaBlock}, l₁.length = l₂.length →
      (∀ (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
        l₁[i].left = l₂[i].left ∧ l₁[i].right = l₂[i].right) →
      IsPavaBlockChain a b l₂ → IsPavaBlockChain a b l₁
  | _, _, [], [], _, _, hch => hch
  | _, _, _ :: _, [], hlen, _, _ => absurd hlen (by simp)
  | _, _, [], _ :: _, hlen, _, _ => absurd hlen (by simp)
  | _, _, _ :: _, _ :: _, hlen, hlr, hch => by
    rw [isPavaBlockChain_cons_iff] at hch ⊢
    have h0 := hlr 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    exact ⟨h0.1.trans hch.1, h0.1 ▸ h0.2 ▸ hch.2.1, isPavaBlockChain_of_endpoints
      (Nat.succ.inj hlen) (fun i h1 h2 ↦ hlr (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (h0.2 ▸ hch.2.2)⟩

/-- Pre-pooled PAVA block-list evaluation equivalence: if `blocks` is a calibrated contiguous
partition of `[0, m)` such that `antitoneLSE id w z` is constant on every `B.finset m` for
`B ∈ blocks`, then `pavaEvalStack (pavaRunBlocks blocks) = antitoneLSE id w z`. -/
theorem pavaEvalStack_pavaRunBlocks_eq_antitoneLSE_of_const {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {blocks : List PavaBlock} (hchain : IsPavaBlockChain 0 m blocks)
    (hcal : ∀ B ∈ blocks, B.weight = setWeight w (B.finset m) ∧
      B.mean = weightedMean w z (B.finset m))
    (hconst : ∀ B ∈ blocks, ∀ i ∈ B.finset m, ∀ j ∈ B.finset m,
      antitoneLSE (id : Fin m → Fin m) w z i = antitoneLSE (id : Fin m → Fin m) w z j) :
    pavaEvalStack (pavaRunBlocks blocks) = antitoneLSE (id : Fin m → Fin m) w z := by
  let k := blocks.length; let W : Fin k → ℝ := fun r ↦ blocks[r.val].weight
  let M : Fin k → ℝ := fun r ↦ blocks[r.val].mean
  have hW : ∀ r : Fin k, 0 < W r := fun r ↦ by
    have hbd := hchain.bounds_of_mem (List.getElem_mem r.isLt)
    dsimp only [W]; rw [(hcal _ (List.getElem_mem r.isLt)).1, PavaBlock.finset_eq_finInterval]
    exact setWeight_pos hw (finInterval_nonempty hbd.2.1 hbd.2.2)
  have hprefix : ∀ t ≤ k, List.Forall₂ (PavaBlockRel blocks m k rfl)
      (pavaRunBlocks (blocks.take t)).reverse
      (pavaRunBlocks (singletonPavaBlocksPrefix W M t)).reverse := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have htk : t < blocks.length := ht
      obtain ⟨_, hct, hcd⟩ := isPavaBlockChain_split_append
        ((List.take_append_drop t blocks).symm ▸ hchain)
      rw [List.drop_eq_getElem_cons htk, isPavaBlockChain_cons_iff] at hcd
      have hbd := hchain.bounds_of_mem (List.getElem_mem htk)
      have hr₁ := (pavaRunBlocks_calibrated hw (hcd.1.symm ▸ hct) (le_trans hbd.2.1.le hbd.2.2)
        fun B hB ↦ hcal B (List.mem_of_mem_take hB)).1
      have hr₂ := (isPavaStack_def W M 0 t _).mp (isPavaStack_pavaRunBlocks hW
        ((Nat.min_eq_left (Nat.le_of_succ_le ht)) ▸
          isPavaBlockChain_singletonPavaBlocksPrefix W M t) fun B hB ↦ by
          rw [singletonPavaBlocksPrefix_def, List.mem_map] at hB
          obtain ⟨r, _, rfl⟩ := hB; exact isExactSplitBlock_singleton hW M r)
      rw [show blocks.take (t + 1) = blocks.take t ++ [blocks[t]] by
          rw [List.take_add_one, List.getElem?_eq_getElem htk, Option.toList_some],
        singletonPavaBlocksPrefix_succ htk W M, pavaRunBlocks_append_singleton,
        pavaRunBlocks_append_singleton, pavaPushBlock_def, pavaPushBlock_def,
        List.reverse_reverse, List.reverse_reverse]
      exact pavaPoolRev_forall₂_rel blocks rfl _ _ _ _ (by rw [List.reverse_reverse]; exact hr₁)
        hcd.2.1 (by rw [List.reverse_reverse]; exact hr₂.1) (Nat.lt_succ_self t)
        (ih (Nat.le_of_succ_le ht)) ⟨rfl, rfl, by
          have hs : ({ left := t, right := t + 1, weight := W ⟨t, htk⟩, mean := M ⟨t, htk⟩ } :
              PavaBlock).finset k = {⟨t, htk⟩} := by
            rw [PavaBlock.finset_eq_finInterval]; exact finInterval_singleton ⟨t, htk⟩
          rw [hs, Finset.singleton_biUnion]⟩
  have hF : List.Forall₂ (PavaBlockRel blocks m k rfl) (pavaRunBlocks blocks)
      (standardPavaStack W M) := List.forall₂_reverse_iff.mp (by
    have hFr := hprefix k le_rfl; have htk : blocks.take k = blocks := List.take_length
    rwa [htk, singletonPavaBlocksPrefix_eq_singletonPavaBlocks le_rfl W M,
      ← standardPavaStack_def] at hFr)
  let f := antitoneLSE (id : Fin m → Fin m) w z
  let θ : Fin k → ℝ := fun r ↦ f ⟨blocks[r.val].left, lt_of_lt_of_le
    (hchain.bounds_of_mem (List.getElem_mem r.isLt)).2.1
    (hchain.bounds_of_mem (List.getElem_mem r.isLt)).2.2⟩
  have hfc : ∀ r : Fin k, ∀ j ∈ blocks[r.val].finset m, f j = θ r := fun r j hj ↦
    hconst _ (List.getElem_mem r.isLt) j hj _
      (PavaBlock.mem_finset_iff.mpr ⟨le_rfl, (hchain.bounds_of_mem (List.getElem_mem r.isLt)).2.1⟩)
  have hθ : θ = antitoneLSE (id : Fin k → Fin k) W M := by
    rw [eq_antitoneLSE_iff_variational hW]
    refine ⟨fun r₁ r₂ hr₁₂ ↦ antitoneLSE_mem_antitoneCone (id : Fin m → Fin m) w z
      (left_le_left_of_isPavaBlockChain hchain r₁.isLt r₂.isLt hr₁₂), fun g_k hg_k ↦ ?_⟩
    let gB := List.ofFn fun r : Fin k ↦ (⟨blocks[r.val].left, blocks[r.val].right, 0, g_k r⟩ :
      PavaBlock)
    have hgc : IsPavaBlockChain 0 m gB := isPavaBlockChain_of_endpoints List.length_ofFn
      (fun i _ _ ↦ by simp only [gB, List.getElem_ofFn, and_self]) hchain
    have hgm : (gB.map PavaBlock.mean).Pairwise (· ≥ ·) := by
      rw [show gB.map PavaBlock.mean = List.ofFn g_k by rw [List.map_ofFn]; congr 1,
        List.pairwise_iff_getElem]; intro i j _ _ hij
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact hg_k (Fin.mk_le_mk.mpr hij.le)
    rw [show ∑ r : Fin k, W r * (M r - θ r) * (g_k r - θ r) =
        ∑ j : Fin m, w j * (z j - f j) * (pavaEvalStack gB j - f j) by
      rw [← finInterval_zero_eq_univ m, hchain.sum_finInterval_eq, show (blocks.map fun B ↦
          ∑ j ∈ B.finset m, w j * (z j - f j) * (pavaEvalStack gB j - f j)).sum = ∑ r : Fin k,
          ∑ j ∈ blocks[r.val].finset m, w j * (z j - f j) * (pavaEvalStack gB j - f j) by
        conv_lhs => rw [show blocks = List.ofFn fun r : Fin k ↦ blocks[r.val] from
            List.ext_getElem List.length_ofFn.symm fun i _ _ ↦ (List.getElem_ofFn _).symm,
          List.map_ofFn, List.sum_ofFn]
        rfl]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hg_c : ∀ j ∈ blocks[r.val].finset m, pavaEvalStack gB j = g_k r := fun j hj ↦ by
        have hm := hgc.pavaEvalStack_eq_mean
          (List.getElem_mem (by rw [List.length_ofFn]; exact r.isLt))
          (by simpa only [gB, List.getElem_ofFn, PavaBlock.finset_def] using hj)
        simpa only [gB, List.getElem_ofFn] using hm
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hfc r j hj, hg_c j hj], ← Finset.sum_mul,
        show ∑ j ∈ blocks[r.val].finset m, w j * (z j - θ r) = W r * (M r - θ r) by
          rw [show ∑ j ∈ blocks[r.val].finset m, w j * (z j - θ r) =
              ∑ j ∈ blocks[r.val].finset m, w j * z j -
                  setWeight w (blocks[r.val].finset m) * θ r by
            rw [setWeight_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          have hr := hcal _ (List.getElem_mem r.isLt)
          have hsw := setWeight_mul_weightedMean hw z (blocks[r.val].finset m)
          dsimp only [W, M]; rw [hr.1, hr.2, ← hsw]; ring]]
    exact variational_antitoneLSE hw (hgc.pavaEvalStack_mem_antitoneCone hgm)
  have hrc := pavaRunBlocks_calibrated hw hchain le_rfl hcal
  have hsk := (isPavaStack_def W M 0 k _).mp (isPavaStack_standardPavaStack hW)
  ext j; obtain ⟨B₀, hB₀, hj₀⟩ := hchain.exists_mem_finset (Nat.zero_le j.val) j.isLt
  obtain ⟨r, hrl, rfl⟩ := List.mem_iff_getElem.mp hB₀
  obtain ⟨C, hC, hrC⟩ := hsk.1.exists_mem_finset (j := (⟨r, hrl⟩ : Fin k)) (Nat.zero_le r) hrl
  obtain ⟨B, hB, hR⟩ := forall₂_mem_right hF hC
  rw [hrc.1.pavaEvalStack_eq_mean hB (by rw [hR.2.2, Finset.mem_biUnion]; exact ⟨_, hrC, hj₀⟩),
    hR.2.1, ← hsk.1.pavaEvalStack_eq_mean hC hrC, ← standardPava_apply W M ⟨r, hrl⟩,
    standardPava_eq_antitoneLSE hW, ← hθ, ← hfc ⟨r, hrl⟩ j hj₀]

/-- Pre-pooled PAVA block-list canonical stack equivalence. -/
theorem pavaRunBlocks_eq_standardPavaStack_of_const {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {blocks : List PavaBlock} (hchain : IsPavaBlockChain 0 m blocks)
    (hcal : ∀ B ∈ blocks, B.weight = setWeight w (B.finset m) ∧
      B.mean = weightedMean w z (B.finset m))
    (hconst : ∀ B ∈ blocks, ∀ i ∈ B.finset m, ∀ j ∈ B.finset m,
      antitoneLSE (id : Fin m → Fin m) w z i = antitoneLSE (id : Fin m → Fin m) w z j) :
    pavaRunBlocks blocks = standardPavaStack w z := by
  have hrc := pavaRunBlocks_calibrated hw hchain le_rfl hcal
  exact eq_standardPavaStack_of_eval_eq hw hrc.1 (fun B hB ↦ (hrc.2.1 B hB).2.2) hrc.2.2
    (pavaEvalStack_pavaRunBlocks_eq_antitoneLSE_of_const hw hchain hcal hconst)
end CanonicalUniquenessAndPrePooled

/-! ### Isotonic PAVA via sign duality and concrete `Fin 3` benchmark -/

section IsotonicDualityAndBenchmark
/-- Dual isotonic adjacent-violator pooling on a reversed stack (`B.mean ≤ prev.mean`). -/
noncomputable def isotonePavaPoolRev : List PavaBlock → PavaBlock → List PavaBlock
  | [], B => [B]
  | prev :: rest, B =>
    if B.mean ≤ prev.mean then isotonePavaPoolRev rest (prev.merge B) else B :: prev :: rest

@[simp, grind =] theorem isotonePavaPoolRev_nil (B : PavaBlock) :
    isotonePavaPoolRev [] B = [B] := rfl

theorem isotonePavaPoolRev_cons (prev : PavaBlock) (rest : List PavaBlock) (B : PavaBlock) :
    isotonePavaPoolRev (prev :: rest) B = if B.mean ≤ prev.mean then
      isotonePavaPoolRev rest (prev.merge B) else B :: prev :: rest := rfl

/-- Pool isotonic adjacent violators (`M_{d-1} ≥ M_d`) at the right end of `stk`. -/
noncomputable def isotonePavaPoolTail (stk : List PavaBlock) : List PavaBlock :=
  match stk.reverse with | [] => [] | last :: revInit => (isotonePavaPoolRev revInit last).reverse

/-- Push `B` onto the right end of `stk` and pool any resulting isotonic adjacent violators. -/
noncomputable def isotonePavaPushBlock (stk : List PavaBlock) (B : PavaBlock) : List PavaBlock :=
  (isotonePavaPoolRev stk.reverse B).reverse

/-- Equivalence `isotonePavaPushBlock stk B = isotonePavaPoolTail (stk ++ [B])`. -/
theorem isotonePavaPushBlock_eq_isotonePavaPoolTail (stk : List PavaBlock) (B : PavaBlock) :
    isotonePavaPushBlock stk B = isotonePavaPoolTail (stk ++ [B]) := by
  rw [isotonePavaPoolTail, List.reverse_append, List.reverse_singleton, List.singleton_append,
    isotonePavaPushBlock]

/-- Left-to-right isotonic block-list PAVA stack fold. -/
noncomputable def isotonePavaRunBlocks (blocks : List PavaBlock) : List PavaBlock :=
  blocks.foldl isotonePavaPushBlock []

/-- Canonical block stack produced by isotonic Standard PAVA on `(w, z)` over `Fin m`. -/
noncomputable def isotoneStandardPavaStack {m : ℕ} (w z : Fin m → ℝ) : List PavaBlock :=
  isotonePavaRunBlocks (singletonPavaBlocks w z)

/-- Isotonic standard PAVA estimator `isotoneStandardPava w z := -standardPava w (-z)`. -/
noncomputable def isotoneStandardPava {m : ℕ} (w z : Fin m → ℝ) : Fin m → ℝ := -standardPava w (-z)

theorem isotoneStandardPava_def {m : ℕ} (w z : Fin m → ℝ) :
    isotoneStandardPava w z = -standardPava w (-z) := rfl

@[simp, grind =] theorem isotoneStandardPava_apply {m : ℕ} (w z : Fin m → ℝ) (j : Fin m) :
    isotoneStandardPava w z j = -standardPava w (-z) j := rfl

/-- Sign-duality identification `isotonePavaPoolRev rev B = (pavaPoolRev ...).map negMean`. -/
theorem isotonePavaPoolRev_eq_map_negMean :
    ∀ (rev : List PavaBlock) (B : PavaBlock), isotonePavaPoolRev rev B =
      (pavaPoolRev (rev.map PavaBlock.negMean) B.negMean).map PavaBlock.negMean
  | [], _ => by simp
  | prev :: rest, B => by
    rw [isotonePavaPoolRev_cons, List.map_cons, pavaPoolRev_cons]
    have hc : (B.mean ≤ prev.mean) ↔ (prev.negMean.mean ≤ B.negMean.mean) := by
      simp only [PavaBlock.negMean_mean, neg_le_neg_iff]
    split_ifs with h1 h2 h2
    · rw [← PavaBlock.negMean_merge]; exact isotonePavaPoolRev_eq_map_negMean rest (prev.merge B)
    · exact absurd (hc.mp h1) h2
    · exact absurd (hc.mpr h2) h1
    · simp [Function.comp_def]

/-- Sign-duality identification for `isotoneStandardPavaStack w z`. -/
theorem isotoneStandardPavaStack_eq_map_negMean {m : ℕ} (w z : Fin m → ℝ) :
    isotoneStandardPavaStack w z = (standardPavaStack w (-z)).map PavaBlock.negMean := by
  have hs : singletonPavaBlocks w z = (singletonPavaBlocks w (-z)).map PavaBlock.negMean := by
    simp only [singletonPavaBlocks_def, List.map_map]
    exact List.map_congr_left fun j _ ↦ by simp [PavaBlock.negMean]
  have hr : ∀ l : List PavaBlock,
      isotonePavaRunBlocks (l.map PavaBlock.negMean) = (pavaRunBlocks l).map PavaBlock.negMean := by
    intro l; induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton _ _ ih =>
      rw [List.map_append, List.map_singleton, isotonePavaRunBlocks, List.foldl_concat,
        ← isotonePavaRunBlocks, ih, pavaRunBlocks_append_singleton, isotonePavaPushBlock,
        pavaPushBlock_def, ← List.map_reverse, isotonePavaPoolRev_eq_map_negMean]
      simp [Function.comp_def]
  rw [isotoneStandardPavaStack, hs, hr, standardPavaStack_def]

private lemma pavaEvalStack_map_negMean {m : ℕ} (stk : List PavaBlock) (j : Fin m) :
    pavaEvalStack (stk.map PavaBlock.negMean) j = -pavaEvalStack stk j := by
  induction stk with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, pavaEvalStack_cons, pavaEvalStack_cons, PavaBlock.negMean_left,
      PavaBlock.negMean_right, PavaBlock.negMean_mean]; split_ifs <;> [rfl; exact ih]

/-- Evaluating the direct isotonic PAVA stack agrees with `isotoneStandardPava w z`. -/
theorem pavaEvalStack_isotoneStandardPavaStack {m : ℕ} (w z : Fin m → ℝ) :
    pavaEvalStack (isotoneStandardPavaStack w z) = isotoneStandardPava w z := by
  ext j; rw [isotoneStandardPavaStack_eq_map_negMean, pavaEvalStack_map_negMean,
    isotoneStandardPava_apply, standardPava_apply]

/-- Isotonic PAVA correctness via sign duality: `isotoneStandardPava w z = isotoneLSE id w z`. -/
theorem isotoneStandardPava_eq_isotoneLSE {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) :
    isotoneStandardPava w z = isotoneLSE (id : Fin m → Fin m) w z := by
  rw [isotoneStandardPava_def, isotoneLSE_def, standardPava_eq_antitoneLSE hw]

/-- The block means of `isotoneStandardPavaStack w z` are strictly increasing. -/
theorem pairwise_lt_isotoneStandardPavaStack_mean {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) :
    ((isotoneStandardPavaStack w z).map PavaBlock.mean).Pairwise (· < ·) := by
  rw [isotoneStandardPavaStack_eq_map_negMean, List.map_map,
    show PavaBlock.mean ∘ PavaBlock.negMean = (fun x ↦ -x) ∘ PavaBlock.mean from rfl,
    ← List.map_map]
  exact (pairwise_gt_standardPavaStack_mean (z := -z) hw).map _ fun _ _ hab ↦ neg_lt_neg hab

/-- Every block `B ∈ isotoneStandardPavaStack w z` satisfies the dual interior-split invariant. -/
theorem isDualSplitBlock_of_mem_isotoneStandardPavaStack {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {B : PavaBlock} (hB : B ∈ isotoneStandardPavaStack w z) :
    B.left < B.right ∧ B.right ≤ m ∧
      B.weight = setWeight w (B.finset m) ∧ B.mean = weightedMean w z (B.finset m) ∧
      ∀ r, B.left < r → r < B.right →
        B.mean ≤ weightedMean w z (finInterval m B.left r) ∧
        weightedMean w z (finInterval m r B.right) ≤ B.mean := by
  rw [isotoneStandardPavaStack_eq_map_negMean, List.mem_map] at hB; obtain ⟨A, hA, rfl⟩ := hB
  have hAs := ((isPavaStack_def w (-z) 0 m _).mp (isPavaStack_standardPavaStack hw)).2.1 A hA
  have hwm : ∀ S : Finset (Fin m), weightedMean w (-z) S = -weightedMean w z S := fun S ↦ by
    simp only [weightedMean_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]
  refine ⟨hAs.1, hAs.2.1, hAs.2.2.1, ?_, fun r har hrb ↦ ?_⟩
  · rw [PavaBlock.negMean_mean, PavaBlock.finset_negMean, hAs.2.2.2.1, hwm, neg_neg]
  · have h1 := hAs.2.2.2.2 r har hrb
    have h2 := ((isExactSplitBlock_iff_suffix hw).mp hAs).2.2.2.2 r har hrb
    rw [hwm] at h1 h2; exact ⟨neg_le.mp h1, le_neg.mp h2⟩

/-- Every block `B ∈ isotoneStandardPavaStack w z` equals `levelFinset (isotoneLSE id w z) B.mean`.
-/
theorem finset_eq_levelFinset_of_mem_isotoneStandardPavaStack {m : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) {B : PavaBlock} (hB : B ∈ isotoneStandardPavaStack w z) :
    B.finset m = levelFinset (isotoneLSE (id : Fin m → Fin m) w z) B.mean := by
  rw [isotoneStandardPavaStack_eq_map_negMean, List.mem_map] at hB; obtain ⟨A, hA, rfl⟩ := hB
  rw [PavaBlock.finset_negMean, finset_eq_levelFinset_of_mem_standardPavaStack hw hA]
  ext j; simp only [mem_levelFinset_iff, isotoneLSE_apply, PavaBlock.negMean_mean]
  exact neg_inj.symm

/-- Concrete `Fin 3` benchmark for Standard PAVA: `w = ![1, 1, 1]`, `z = ![1, 3, 0]` pools `[0, 2)`
with mean `2` and leaves `[2, 3)` with mean `0`. -/
theorem standardPavaStack_fin_three_benchmark :
    standardPavaStack (![1, 1, 1] : Fin 3 → ℝ) ![1, 3, 0] = [⟨0, 2, 2, 2⟩, ⟨2, 3, 1, 0⟩] := by
  rw [standardPavaStack_def, singletonPavaBlocks_def]
  have hs : (List.finRange 3).map (fun j ↦ (⟨j.val, j.val + 1, (![1, 1, 1] : Fin 3 → ℝ) j,
      (![1, 3, 0] : Fin 3 → ℝ) j⟩ : PavaBlock)) =
      [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 3⟩, ⟨2, 3, 1, 0⟩] := by simp [List.finRange_succ]
  have h1 : pavaPushBlock [⟨0, 1, 1, 1⟩] ⟨1, 2, 1, 3⟩ = [⟨0, 2, 2, 2⟩] := by
    rw [pavaPushBlock_def, List.reverse_singleton, pavaPoolRev_cons]; split_ifs with h
    · rw [pavaPoolRev_nil, List.reverse_singleton]; simp [PavaBlock.merge]; norm_num
    · exfalso; norm_num at h
  rw [hs, pavaRunBlocks_def, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    pavaPushBlock_nil, h1, pavaPushBlock_def, List.reverse_singleton, pavaPoolRev_cons]
  split_ifs with h2; · exfalso; norm_num at h2
  · simp

/-- Concrete `Fin 3` evaluation benchmark: `standardPava ![1, 1, 1] ![1, 3, 0] = ![2, 2, 0]` and
equals `antitoneLSE id ![1, 1, 1] ![1, 3, 0]`. -/
theorem standardPava_fin_three_benchmark :
    standardPava (![1, 1, 1] : Fin 3 → ℝ) ![1, 3, 0] = ![2, 2, 0] ∧
      antitoneLSE (id : Fin 3 → Fin 3) (![1, 1, 1] : Fin 3 → ℝ) ![1, 3, 0] = ![2, 2, 0] := by
  have hw : ∀ j : Fin 3, (0 : ℝ) < (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hstd : standardPava (![1, 1, 1] : Fin 3 → ℝ) ![1, 3, 0] = ![2, 2, 0] := by
    rw [standardPava_def, standardPavaStack_fin_three_benchmark]
    ext j; fin_cases j <;> simp [pavaEvalStack_cons]
  exact ⟨hstd, (standardPava_eq_antitoneLSE hw).symm.trans hstd⟩
end IsotonicDualityAndBenchmark

end ProbabilityTheory
