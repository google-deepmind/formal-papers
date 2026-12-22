module

public import PaperLib.Combinatorics.PermutationPattern.CayleyPerm
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Burge Words, the Burge Transpose, and the Cerbai–Claesson Pattern Transport Theorem

Combinatorial theory of weak descents on Cayley permutations, two-row Burge words and their
column-sorting transpose involution, the specialized Burge transpose from Cayley permutations to
classical permutations, and the Cerbai–Claesson Fishburn-basis pattern transport theorem, proved
under standard Lean axioms following Burge (*Discrete Math.* 1, 1972, 19–32), Bousquet-Mélou,
Claesson, Dukes, and Kitaev (*J. Combin. Theory Ser. A* 117, 2010, 884–909), and Cerbai and
Claesson (*European J. Combin.* 108, 2023, Paper No. 103630).

## Main declarations

- `Combinatorics.CayleyPerm.IsWeakDescentAt`, `Combinatorics.CayleyPerm.weakDescentSet`,
  `Combinatorics.CayleyPerm.IsWeaklyIncreasing`: weak-descent positions, weak-descent finsets, and
  weakly increasing Cayley permutations.
- `Combinatorics.BurgeWord`, `Combinatorics.BurgeWord.transpose`,
  `Combinatorics.BurgeWord.transpose_transpose`, `Combinatorics.BurgeWord.transposeEquiv`,
  `Combinatorics.BurgeWord.ofId`: two-row Burge biwords, lexicographic column characterization,
  uniqueness from column multisets, and the involutive Burge transpose equivalence.
- `Combinatorics.CayleyPerm.burgeKey`, `Combinatorics.CayleyPerm.burgeTranspose`,
  `Combinatorics.CayleyPerm.burgeTranspose_eq_iff`,
  `Combinatorics.CayleyPerm.burgeTranspose_symm_lt_iff`,
  `Combinatorics.CayleyPerm.burgeTranspose_standardize`,
  `Combinatorics.CayleyPerm.burgeTranspose_ofPerm`: specialized Burge transpose to
  `Equiv.Perm (Fin n)`, lexicographic and strict-ascent characterizations, standardization
  invariance, and surjectivity via classical permutation inversion.
- `Combinatorics.CayleyPerm.fishburnBasis`, `Combinatorics.CayleyPerm.fishburnBasisFinset`,
  `Combinatorics.CayleyPerm.containsPattern_burgeTranspose_iff`,
  `Combinatorics.CayleyPerm.avoidsPattern_burgeTranspose_iff`,
  `Combinatorics.CayleyPerm.burgeTransposeAvoidsEquiv`,
  `Combinatorics.CayleyPerm.fishburnBasis_perm213`: Fishburn bases of classical permutation
  patterns, the Cerbai–Claesson pattern transport theorem, restricted avoidance bijections, and
  explicit computation of the Fishburn bases of `213` and `123`.

## References

* Giulio Cerbai, Anders Claesson, Bruce Sagan, *Modified difference ascent sequences and
  Fishburn structures*, arXiv:2406.12610 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

namespace CayleyPerm

section WeakDescents

/-- Index `i : Fin n` is a weak descent of `α : CayleyPerm n` when `0 < i.val` and
`α i ≤ α ⟨i.val - 1, ...⟩` (comparing entry `i` against its immediate predecessor `i - 1`). -/
def IsWeakDescentAt {n : ℕ} (α : CayleyPerm n) (i : Fin n) : Prop :=
  ∃ h : 0 < i.val, α i ≤ α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩

theorem isWeakDescentAt_def {n : ℕ} (α : CayleyPerm n) (i : Fin n) :
    α.IsWeakDescentAt i ↔
      ∃ h : 0 < i.val, α i ≤ α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ := by rfl

/-- Computable decidability of `CayleyPerm.IsWeakDescentAt`. -/
instance instDecidableIsWeakDescentAt {n : ℕ} (α : CayleyPerm n) (i : Fin n) :
    Decidable (α.IsWeakDescentAt i) :=
  if h : 0 < i.val then
    decidable_of_iff (α i ≤ α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩)
      (by rw [isWeakDescentAt_def]; exact ⟨fun hle ↦ ⟨h, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩)
  else
    isFalse (by rw [isWeakDescentAt_def]; exact fun ⟨h', _⟩ ↦ h h')

/-- At a successor index `j.succ`, `IsWeakDescentAt` is equivalent to `α j.succ ≤ α j.castSucc`. -/
@[simp, grind =] theorem isWeakDescentAt_succ {m : ℕ} (α : CayleyPerm (m + 1)) (j : Fin m) :
    α.IsWeakDescentAt j.succ ↔ α j.succ ≤ α j.castSucc := by
  rw [isWeakDescentAt_def]
  exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨Nat.succ_pos j.val, hle⟩⟩

/-- Index `0` is never a weak descent of a Cayley permutation. -/
@[simp] theorem not_isWeakDescentAt_zero {m : ℕ} (α : CayleyPerm (m + 1)) :
    ¬ α.IsWeakDescentAt 0 := by
  rw [isWeakDescentAt_def]; rintro ⟨h, _⟩; exact Nat.lt_irrefl 0 h

/-- Finset of weak-descent indices of `α : CayleyPerm n`. -/
def weakDescentSet {n : ℕ} (α : CayleyPerm n) : Finset (Fin n) :=
  Finset.univ.filter α.IsWeakDescentAt

theorem weakDescentSet_def {n : ℕ} (α : CayleyPerm n) :
    α.weakDescentSet = Finset.univ.filter α.IsWeakDescentAt := by rfl

@[simp, grind =] theorem mem_weakDescentSet_iff {n : ℕ} {α : CayleyPerm n} {i : Fin n} :
    i ∈ α.weakDescentSet ↔ α.IsWeakDescentAt i := by simp [weakDescentSet_def]

/-- A Cayley permutation has empty weak-descent set if and only if it is strictly increasing. -/
theorem weakDescentSet_eq_empty_iff {n : ℕ} {α : CayleyPerm n} :
    α.weakDescentSet = ∅ ↔ StrictMono α := by
  rw [Finset.eq_empty_iff_forall_notMem]
  cases n with
  | zero => exact ⟨fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ m =>
    rw [Fin.strictMono_iff_lt_succ]
    refine ⟨fun h j ↦ not_le.mp fun hle ↦ h j.succ (mem_weakDescentSet_iff.mpr
      ((isWeakDescentAt_succ α j).mpr hle)), fun h i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [mem_weakDescentSet_iff]; exact not_isWeakDescentAt_zero α
    · rw [mem_weakDescentSet_iff, isWeakDescentAt_succ]; exact (h j).not_ge

/-- The identity Cayley permutation has no weak descents. -/
@[simp] theorem weakDescentSet_id (n : ℕ) : (CayleyPerm.id n).weakDescentSet = ∅ :=
  weakDescentSet_eq_empty_iff.mpr fun _ _ h ↦ h

/-- A Cayley permutation `u : CayleyPerm n` is weakly increasing when `u` is monotone. -/
def IsWeaklyIncreasing {n : ℕ} (u : CayleyPerm n) : Prop := Monotone u

theorem isWeaklyIncreasing_def {n : ℕ} (u : CayleyPerm n) :
    u.IsWeaklyIncreasing ↔ Monotone u := by rfl

@[simp, grind =] theorem isWeaklyIncreasing_iff {n : ℕ} {u : CayleyPerm n} :
    u.IsWeaklyIncreasing ↔ Monotone u := by rfl

/-- Computable decidability of `CayleyPerm.IsWeaklyIncreasing`. -/
instance instDecidableIsWeaklyIncreasing {n : ℕ} (u : CayleyPerm n) :
    Decidable u.IsWeaklyIncreasing :=
  decidable_of_iff (∀ i j : Fin n, i ≤ j → u i ≤ u j) isWeaklyIncreasing_iff.symm

/-- The canonical sorted rearrangement `α.sort` of any Cayley permutation is weakly increasing. -/
theorem isWeaklyIncreasing_sort {n : ℕ} (α : CayleyPerm n) : α.sort.IsWeaklyIncreasing :=
  α.monotone_sort

/-- The identity Cayley permutation is weakly increasing. -/
theorem isWeaklyIncreasing_id (n : ℕ) : (CayleyPerm.id n).IsWeaklyIncreasing :=
  fun _ _ h ↦ h

/-- A Cayley permutation is weakly increasing if and only if it equals its sorted rearrangement. -/
theorem isWeaklyIncreasing_iff_eq_sort {n : ℕ} {u : CayleyPerm n} :
    u.IsWeaklyIncreasing ↔ u = u.sort :=
  ⟨fun h ↦ eq_sort_of_monotone_of_exists_perm h ⟨Equiv.refl (Fin n), fun _ ↦ rfl⟩,
   fun h ↦ h.symm ▸ u.isWeaklyIncreasing_sort⟩

/-- Lexicographic characterization of the Burge biword condition: `u` is monotone and every weak
descent of `u` is a weak descent of `α` if and only if `i ↦ toLex (u i, (α i)ᵒᵈ)` is monotone. -/
theorem monotone_and_weakDescentSet_subset_iff_monotone_lex {n : ℕ} {u α : CayleyPerm n} :
    (Monotone u ∧ u.weakDescentSet ⊆ α.weakDescentSet) ↔
      Monotone (fun i : Fin n ↦ toLex (u i, OrderDual.toDual (α i))) := by
  constructor
  · rintro ⟨hu, hsub⟩
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ m =>
      refine Fin.monotone_iff_le_succ.mpr fun j ↦ ?_
      rw [Prod.Lex.le_iff]
      rcases lt_or_eq_of_le (hu j.castSucc_le_succ) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, OrderDual.toDual_le_toDual.mpr ?_⟩
        have hj : j.succ ∈ u.weakDescentSet :=
          mem_weakDescentSet_iff.mpr ((isWeakDescentAt_succ u j).mpr heq.ge)
        exact (isWeakDescentAt_succ α j).mp (mem_weakDescentSet_iff.mp (hsub hj))
  · intro hlex
    refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Prod.Lex.le_iff.mp (hlex hij) with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    · rcases (isWeakDescentAt_def u i).mp (mem_weakDescentSet_iff.mp hi) with ⟨hpos, hle⟩
      let i' : Fin n := ⟨i.val - 1, (Nat.sub_lt hpos Nat.one_pos).trans i.isLt⟩
      have hi' : i' ≤ i := Fin.le_def.mpr (Nat.sub_le i.val 1)
      rcases Prod.Lex.le_iff.mp (hlex hi') with hlt | ⟨_, hdual⟩
      · exact absurd hlt hle.not_gt
      · exact mem_weakDescentSet_iff.mpr
          ((isWeakDescentAt_def α i).mpr ⟨hpos, OrderDual.toDual_le_toDual.mp hdual⟩)

end WeakDescents

end CayleyPerm

/-- A Burge word of length `n` (Burge, 1972; Cerbai and Claesson, 2023): a two-row biword
`(top, bot)` of length-`n` Cayley permutations in which `top` is weakly increasing and every weak
descent of `top` is also a weak descent of `bot`. -/
@[ext]
structure BurgeWord (n : ℕ) where
  /-- Weakly increasing top row of the Burge biword. -/
  top : CayleyPerm n
  /-- Bottom row of the Burge biword. -/
  bot : CayleyPerm n
  /-- Weakly increasing condition on the top row. -/
  monotone_top : Monotone top
  /-- Inclusion of weak-descent sets from the top row into the bottom row. -/
  weakDescentSet_subset : top.weakDescentSet ⊆ bot.weakDescentSet

namespace BurgeWord

/-- Equivalence between `BurgeWord n` and its defining subtype of pairs of Cayley permutations. -/
def equivSubtype (n : ℕ) :
    BurgeWord n ≃
      {p : CayleyPerm n × CayleyPerm n //
        Monotone p.1 ∧ p.1.weakDescentSet ⊆ p.2.weakDescentSet} where
  toFun w := ⟨(w.top, w.bot), w.monotone_top, w.weakDescentSet_subset⟩
  invFun p := ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply {n : ℕ} (w : BurgeWord n) :
    (equivSubtype n w : CayleyPerm n × CayleyPerm n) = (w.top, w.bot) := by rfl

/-- Computable decidable equality on `BurgeWord n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (BurgeWord n) := fun w₁ w₂ ↦
  decidable_of_iff (w₁.top = w₂.top ∧ w₁.bot = w₂.bot)
    ⟨fun ⟨ht, hb⟩ ↦ BurgeWord.ext ht hb, fun h ↦ ⟨congrArg top h, congrArg bot h⟩⟩

/-- Finite enumeration of `BurgeWord n` via `BurgeWord.equivSubtype`. -/
instance instFintype {n : ℕ} : Fintype (BurgeWord n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- Canonical Burge word `(id, α)` with identity top row and bottom row `α`. -/
def ofId {n : ℕ} (α : CayleyPerm n) : BurgeWord n where
  top := CayleyPerm.id n
  bot := α
  monotone_top := CayleyPerm.isWeaklyIncreasing_id n
  weakDescentSet_subset := by rw [CayleyPerm.weakDescentSet_id]; exact Finset.empty_subset _

@[simp, grind =] theorem top_ofId {n : ℕ} (α : CayleyPerm n) :
    (ofId α).top = CayleyPerm.id n := by rfl

@[simp, grind =] theorem bot_ofId {n : ℕ} (α : CayleyPerm n) : (ofId α).bot = α := by rfl

/-- Embedding `CayleyPerm n` into `BurgeWord n` via `ofId` is injective. -/
theorem ofId_injective {n : ℕ} : Function.Injective (@ofId n) := fun _ _ h ↦ by
  simpa only [bot_ofId] using congrArg bot h

/-- Default Burge word of length `n`, given by `ofId default`. -/
instance instInhabited {n : ℕ} : Inhabited (BurgeWord n) where
  default := ofId default

/-- Columns of a Burge word `w` are weakly increasing in the lexicographic order on
`Fin n ×ₗ (Fin n)ᵒᵈ`. -/
theorem monotone_lex {n : ℕ} (w : BurgeWord n) :
    Monotone (fun i : Fin n ↦ toLex (w.top i, OrderDual.toDual (w.bot i))) :=
  CayleyPerm.monotone_and_weakDescentSet_subset_iff_monotone_lex.mp
    ⟨w.monotone_top, w.weakDescentSet_subset⟩

/-- A Burge word is uniquely determined by the multiset of its column pairs `(top i, bot i)`. -/
theorem eq_of_map_univ_eq {n : ℕ} {w₁ w₂ : BurgeWord n}
    (hmap : Finset.univ.val.map (fun i : Fin n ↦ (w₁.top i, w₁.bot i)) =
      Finset.univ.val.map (fun i : Fin n ↦ (w₂.top i, w₂.bot i))) :
    w₁ = w₂ := by
  let L : BurgeWord n → Fin n → Fin n ×ₗ OrderDual (Fin n) :=
    fun w i ↦ toLex (w.top i, OrderDual.toDual (w.bot i))
  have hval : (List.finRange n : Multiset (Fin n)) = Finset.univ.val := congrArg Finset.val
    (show (⟨List.finRange n, List.nodup_finRange n⟩ : Finset (Fin n)) = Finset.univ from
      Finset.eq_univ_iff_forall.mpr List.mem_finRange)
  have hcoe : ∀ w : BurgeWord n,
      ((List.ofFn (L w) : List (Fin n ×ₗ OrderDual (Fin n))) :
        Multiset (Fin n ×ₗ OrderDual (Fin n))) =
      (Finset.univ.val.map (fun i : Fin n ↦ (w.top i, w.bot i))).map
        (fun p ↦ toLex (p.1, OrderDual.toDual p.2)) := fun w ↦ by
    rw [List.ofFn_eq_map, ← hval, Multiset.map_coe, Multiset.map_coe, List.map_map]; rfl
  have hperm : List.Perm (List.ofFn (L w₁)) (List.ofFn (L w₂)) :=
    Multiset.coe_eq_coe.mp (by rw [hcoe w₁, hcoe w₂, hmap])
  have heq : L w₁ = L w₂ := List.ofFn_injective
    (hperm.eq_of_pairwise' w₁.monotone_lex.sortedLE_ofFn.pairwise
      w₂.monotone_lex.sortedLE_ofFn.pairwise)
  refine BurgeWord.ext (CayleyPerm.ext_apply fun i ↦ ?_) (CayleyPerm.ext_apply fun i ↦ ?_)
  · exact congrArg (Prod.fst ∘ ofLex) (congrFun heq i)
  · exact congrArg (OrderDual.ofDual ∘ Prod.snd ∘ ofLex) (congrFun heq i)

/-- Two Burge words whose columns differ by a permutation of `Fin n` are equal. -/
theorem eq_of_exists_perm {n : ℕ} {w₁ w₂ : BurgeWord n}
    (hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      (w₁.top i, w₁.bot i) = (w₂.top (σ i), w₂.bot (σ i))) :
    w₁ = w₂ := by
  rcases hperm with ⟨σ, hσ⟩
  let L : BurgeWord n → Fin n → Fin n ×ₗ OrderDual (Fin n) :=
    fun w i ↦ toLex (w.top i, OrderDual.toDual (w.bot i))
  have hcomp : L w₁ = L w₂ ∘ σ := funext fun i ↦ by
    dsimp only [L, Function.comp_apply]
    rw [(Prod.mk.inj (hσ i)).1, (Prod.mk.inj (hσ i)).2]
  have hm₁ : Monotone (L w₂ ∘ σ) := hcomp ▸ w₁.monotone_lex
  have hm₂ : Monotone (L w₂ ∘ Equiv.refl (Fin n)) := w₂.monotone_lex
  have heq : L w₁ = L w₂ := hcomp.trans (Tuple.unique_monotone hm₁ hm₂)
  refine BurgeWord.ext (CayleyPerm.ext_apply fun i ↦ ?_) (CayleyPerm.ext_apply fun i ↦ ?_)
  · exact congrArg (Prod.fst ∘ ofLex) (congrFun heq i)
  · exact congrArg (OrderDual.ofDual ∘ Prod.snd ∘ ofLex) (congrFun heq i)

private def compPermCayley {n : ℕ} (α : CayleyPerm n) (σ : Equiv.Perm (Fin n)) : CayleyPerm n :=
  ⟨α ∘ σ, fun _ _ hxy ⟨i, hi⟩ ↦
    let ⟨j, hj⟩ := α.mem_range_of_le hxy ⟨σ i, hi⟩
    ⟨σ.symm j, by simp [hj]⟩⟩

/-- The Burge transpose of `w : BurgeWord n`, obtained by flipping every column `(top i, bot i)` to
`(bot i, top i)` and sorting columns into weakly increasing order in `Fin n ×ₗ (Fin n)ᵒᵈ`. -/
def transpose {n : ℕ} (w : BurgeWord n) : BurgeWord n :=
  let k : Fin n → Fin n ×ₗ OrderDual (Fin n) :=
    fun i ↦ toLex (w.bot i, OrderDual.toDual (w.top i))
  let σ : Equiv.Perm (Fin n) := Tuple.sort k
  have hcond : Monotone (compPermCayley w.bot σ) ∧
      (compPermCayley w.bot σ).weakDescentSet ⊆ (compPermCayley w.top σ).weakDescentSet :=
    CayleyPerm.monotone_and_weakDescentSet_subset_iff_monotone_lex.mpr (Tuple.monotone_sort k)
  ⟨compPermCayley w.bot σ, compPermCayley w.top σ, hcond.1, hcond.2⟩

/-- Columns of `w.transpose` are a permutation of the flipped columns `(w.bot i, w.top i)`. -/
theorem exists_perm_transpose {n : ℕ} (w : BurgeWord n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      (w.transpose.top i, w.transpose.bot i) = (w.bot (σ i), w.top (σ i)) :=
  ⟨Tuple.sort (fun i : Fin n ↦ toLex (w.bot i, OrderDual.toDual (w.top i))), fun _ ↦ rfl⟩

/-- The top row of `w.transpose` is the sorted rearrangement `w.bot.sort` of `w.bot`. -/
@[simp] theorem top_transpose {n : ℕ} (w : BurgeWord n) : w.transpose.top = w.bot.sort :=
  CayleyPerm.eq_sort_of_monotone_of_exists_perm w.transpose.monotone_top
    (let ⟨σ, hσ⟩ := w.exists_perm_transpose; ⟨σ, fun i ↦ congrArg Prod.fst (hσ i)⟩)

/-- `maxVal` of the top row of `w.transpose` equals `w.bot.maxVal`. -/
theorem maxVal_top_transpose {n : ℕ} (w : BurgeWord n) :
    w.transpose.top.maxVal = w.bot.maxVal := by
  rw [top_transpose, CayleyPerm.maxVal_sort]

/-- `maxVal` of the bottom row of `w.transpose` equals `w.top.maxVal`. -/
@[simp] theorem maxVal_bot_transpose {n : ℕ} (w : BurgeWord n) :
    w.transpose.bot.maxVal = w.top.maxVal := by
  rcases w.exists_perm_transpose with ⟨σ, hσ⟩
  simp only [CayleyPerm.maxVal_def]; congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, (congrArg Prod.snd (hσ i)).symm.trans hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨σ.symm j, (congrArg Prod.snd (hσ (σ.symm j))).trans (by simp [hj])⟩⟩

/-- The Burge transpose on `BurgeWord n` is an involution. -/
@[simp] theorem transpose_transpose {n : ℕ} (w : BurgeWord n) : w.transpose.transpose = w := by
  rcases w.exists_perm_transpose with ⟨σ₁, hσ₁⟩
  rcases w.transpose.exists_perm_transpose with ⟨σ₂, hσ₂⟩
  refine eq_of_exists_perm ⟨σ₂.trans σ₁, fun i ↦ (hσ₂ i).trans ?_⟩
  have h := hσ₁ (σ₂ i)
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Self-inverse equivalence on `BurgeWord n` given by the Burge transpose. -/
def transposeEquiv (n : ℕ) : BurgeWord n ≃ BurgeWord n where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose

@[simp, grind =] theorem transposeEquiv_apply {n : ℕ} (w : BurgeWord n) :
    transposeEquiv n w = w.transpose := by rfl

@[simp, grind =] theorem transposeEquiv_symm (n : ℕ) :
    (transposeEquiv n).symm = transposeEquiv n := by rfl

end BurgeWord

namespace CayleyPerm

section SpecializedBurgeTranspose

/-- Lexicographic Burge sorting key `(α i, iᵒᵈ)` of `α : CayleyPerm n` at index `i`, ordering
smaller entries first and breaking ties among equal entries from right to left. -/
def burgeKey {n : ℕ} (α : CayleyPerm n) (i : Fin n) : Fin n ×ₗ OrderDual (Fin n) :=
  toLex (α i, OrderDual.toDual i)

theorem burgeKey_def {n : ℕ} (α : CayleyPerm n) :
    α.burgeKey = fun i : Fin n ↦ toLex (α i, OrderDual.toDual i) := by rfl

@[simp, grind =] theorem burgeKey_apply {n : ℕ} (α : CayleyPerm n) (i : Fin n) :
    α.burgeKey i = toLex (α i, OrderDual.toDual i) := by rfl

/-- `α.burgeKey` is injective for every Cayley permutation `α`. -/
theorem burgeKey_injective {n : ℕ} (α : CayleyPerm n) : Function.Injective α.burgeKey :=
  fun _ _ h ↦ congrArg (OrderDual.ofDual ∘ Prod.snd ∘ ofLex) h

/-- Strict comparison of Burge keys unfolds to strict comparison of values or tie-breaking in
reverse index order. -/
theorem burgeKey_lt_iff {n : ℕ} (α : CayleyPerm n) {i j : Fin n} :
    α.burgeKey i < α.burgeKey j ↔ α i < α j ∨ (α i = α j ∧ j < i) := by
  simp only [burgeKey_apply, Prod.Lex.lt_iff, ofLex_toLex, OrderDual.toDual_lt_toDual]

/-- Specialized Burge transpose `α.burgeTranspose : Equiv.Perm (Fin n)` of a Cayley permutation
`α`, defined as the permutation sorting `Fin n` by `(α i, iᵒᵈ)`. -/
def burgeTranspose {n : ℕ} (α : CayleyPerm n) : Equiv.Perm (Fin n) :=
  Tuple.sort α.burgeKey

theorem burgeTranspose_def {n : ℕ} (α : CayleyPerm n) :
    α.burgeTranspose = Tuple.sort (fun i : Fin n ↦ toLex (α i, OrderDual.toDual i)) := by rfl

/-- Composing `α.burgeKey` with `α.burgeTranspose` yields a strictly increasing map. -/
theorem strictMono_burgeKey_comp_burgeTranspose {n : ℕ} (α : CayleyPerm n) :
    StrictMono (fun j : Fin n ↦ toLex (α (α.burgeTranspose j),
      OrderDual.toDual (α.burgeTranspose j))) :=
  (Tuple.monotone_sort α.burgeKey).strictMono_of_injective
    (α.burgeKey_injective.comp α.burgeTranspose.injective)

/-- Characterization of `α.burgeTranspose`: `α.burgeTranspose = π` if and only if
`j ↦ toLex (α (π j), (π j)ᵒᵈ)` is strictly increasing. -/
theorem burgeTranspose_eq_iff {n : ℕ} {α : CayleyPerm n} {π : Equiv.Perm (Fin n)} :
    α.burgeTranspose = π ↔
      StrictMono (fun j : Fin n ↦ toLex (α (π j), OrderDual.toDual (π j))) := by
  refine ⟨fun h ↦ h ▸ α.strictMono_burgeKey_comp_burgeTranspose, fun hsm ↦ ?_⟩
  have huniq : α.burgeKey ∘ α.burgeTranspose = α.burgeKey ∘ π :=
    Tuple.unique_monotone (Tuple.monotone_sort α.burgeKey) hsm.monotone
  exact Equiv.ext fun j ↦ α.burgeKey_injective (congrFun huniq j)

/-- `α ∘ α.burgeTranspose` is monotone (weakly increasing). -/
theorem monotone_comp_burgeTranspose {n : ℕ} (α : CayleyPerm n) :
    Monotone (α ∘ α.burgeTranspose) := fun _ _ hij ↦ by
  rcases Prod.Lex.le_iff.mp (α.strictMono_burgeKey_comp_burgeTranspose.monotone hij) with
    hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Evaluating `α` along `α.burgeTranspose` at position `j` equals `α.sort j`. -/
@[simp] theorem apply_burgeTranspose_eq_sort {n : ℕ} (α : CayleyPerm n) (j : Fin n) :
    α (α.burgeTranspose j) = α.sort j := by
  let β : CayleyPerm n := ⟨α ∘ α.burgeTranspose, fun _ _ hxy ⟨i, hi⟩ ↦
    let ⟨r, hr⟩ := α.mem_range_of_le hxy ⟨α.burgeTranspose i, hi⟩
    ⟨α.burgeTranspose.symm r, by simp [hr]⟩⟩
  have hβ : β = α.sort :=
    eq_sort_of_monotone_of_exists_perm α.monotone_comp_burgeTranspose
      ⟨α.burgeTranspose, fun _ ↦ rfl⟩
  exact congrArg (· j) hβ

/-- Composing `α` with `α.burgeTranspose` equals the underlying function of `α.sort`. -/
theorem comp_burgeTranspose_eq_sort {n : ℕ} (α : CayleyPerm n) :
    α ∘ α.burgeTranspose = α.sort :=
  funext α.apply_burgeTranspose_eq_sort

private lemma burgeTranspose_symm_lt_iff_burgeKey_lt {n : ℕ} (α : CayleyPerm n) (i₁ i₂ : Fin n) :
    α.burgeTranspose.symm i₁ < α.burgeTranspose.symm i₂ ↔ α.burgeKey i₁ < α.burgeKey i₂ := by
  simpa only [burgeKey_apply, Equiv.apply_symm_apply] using
    (α.strictMono_burgeKey_comp_burgeTranspose.lt_iff_lt
      (a := α.burgeTranspose.symm i₁) (b := α.burgeTranspose.symm i₂)).symm

/-- For `i₁ < i₂`, the inverse Burge transpose preserves their relative order if and only if
`α i₁ < α i₂` is a strict ascent of `α`. -/
theorem burgeTranspose_symm_lt_iff {n : ℕ} (α : CayleyPerm n) {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    α.burgeTranspose.symm i₁ < α.burgeTranspose.symm i₂ ↔ α i₁ < α i₂ := by
  rw [burgeTranspose_symm_lt_iff_burgeKey_lt, burgeKey_lt_iff]
  exact ⟨fun h' ↦ h'.elim (fun x ↦ x) fun ⟨_, hgt⟩ ↦ absurd hgt h.asymm, Or.inl⟩

/-- For `i₁ < i₂`, the inverse Burge transpose reverses their relative order if and only if
`α i₂ ≤ α i₁`. -/
theorem burgeTranspose_symm_gt_iff_le {n : ℕ} (α : CayleyPerm n) {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    α.burgeTranspose.symm i₂ < α.burgeTranspose.symm i₁ ↔ α i₂ ≤ α i₁ := by
  rw [burgeTranspose_symm_lt_iff_burgeKey_lt, burgeKey_lt_iff]
  refine ⟨fun h' ↦ h'.elim le_of_lt fun ⟨heq, _⟩ ↦ heq.le, fun hle ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, h⟩

/-- Two Cayley permutations have the same specialized Burge transpose if and only if they have the
same strict inequalities `α i₁ < α i₂` on all pairs `i₁ < i₂`. -/
theorem burgeTranspose_eq_iff_lt_iff {n : ℕ} {α₁ α₂ : CayleyPerm n} :
    α₁.burgeTranspose = α₂.burgeTranspose ↔
      ∀ i₁ i₂ : Fin n, i₁ < i₂ → (α₁ i₁ < α₁ i₂ ↔ α₂ i₁ < α₂ i₂) := by
  constructor
  · intro heq i₁ i₂ hlt
    rw [← α₁.burgeTranspose_symm_lt_iff hlt, ← α₂.burgeTranspose_symm_lt_iff hlt, heq]
  · intro h
    have hsymm : α₁.burgeTranspose.symm = α₂.burgeTranspose.symm := by
      refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm ((isOrderIsomorphic_def _ _).mpr ?_)
      intro i₁ i₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · rw [α₁.burgeTranspose_symm_lt_iff hlt, α₂.burgeTranspose_symm_lt_iff hlt]
        exact h i₁ i₂ hlt
      · simp
      · rw [α₁.burgeTranspose_symm_gt_iff_le hgt, α₂.burgeTranspose_symm_gt_iff_le hgt,
          ← not_lt, ← not_lt, h i₂ i₁ hgt]
    exact Equiv.symm_bijective.injective hsymm

/-- Sufficient condition for equality of Burge transposes from strict comparisons on `i₁ < i₂`. -/
theorem burgeTranspose_eq_of_lt_iff {n : ℕ} {α₁ α₂ : CayleyPerm n}
    (h : ∀ i₁ i₂ : Fin n, i₁ < i₂ → (α₁ i₁ < α₁ i₂ ↔ α₂ i₁ < α₂ i₂)) :
    α₁.burgeTranspose = α₂.burgeTranspose :=
  burgeTranspose_eq_iff_lt_iff.mpr h

/-- Standardizing a finite word `w : Fin n → β` over a linear order `β` commutes with sorting by
the Burge key `(w i, iᵒᵈ)`. -/
@[simp] theorem burgeTranspose_standardize {β : Type*} [LinearOrder β] {n : ℕ} (w : Fin n → β) :
    (standardize w).burgeTranspose =
      Tuple.sort (fun i : Fin n ↦ toLex (w i, OrderDual.toDual i)) := by
  let kw : Fin n → β ×ₗ OrderDual (Fin n) := fun i ↦ toLex (w i, OrderDual.toDual i)
  have hkw_inj : Function.Injective kw :=
    fun _ _ h ↦ congrArg (OrderDual.ofDual ∘ Prod.snd ∘ ofLex) h
  have hsm : StrictMono (kw ∘ Tuple.sort kw) :=
    (Tuple.monotone_sort kw).strictMono_of_injective (hkw_inj.comp (Tuple.sort kw).injective)
  refine burgeTranspose_eq_iff.mpr fun j₁ j₂ hj ↦ ?_
  have hlt := hsm hj
  simp only [kw, Function.comp_apply, Prod.Lex.lt_iff, ofLex_toLex,
    OrderDual.toDual_lt_toDual] at hlt ⊢
  rcases hlt with hwlt | ⟨hweq, hdual⟩
  · exact Or.inl (standardize_lt_iff.mpr hwlt)
  · exact Or.inr ⟨standardize_eq_iff.mpr hweq, hdual⟩

/-- On a classical permutation `π : Equiv.Perm (Fin n)`, the specialized Burge transpose coincides
with the group inverse `π.symm`. -/
@[simp] theorem burgeTranspose_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (ofPerm π).burgeTranspose = π.symm :=
  burgeTranspose_eq_iff.mpr fun _ _ hj ↦ by
    simp only [Prod.Lex.lt_iff, ofLex_toLex, ofPerm_apply, Equiv.apply_symm_apply]
    exact Or.inl hj

/-- The specialized Burge transpose of `CayleyPerm.id n` is the identity permutation. -/
@[simp] theorem burgeTranspose_id (n : ℕ) :
    (CayleyPerm.id n).burgeTranspose = Equiv.refl (Fin n) :=
  burgeTranspose_ofPerm (Equiv.refl (Fin n))

/-- The specialized Burge transpose `CayleyPerm n → Equiv.Perm (Fin n)` is surjective. -/
theorem burgeTranspose_surjective {n : ℕ} : Function.Surjective (@burgeTranspose n) :=
  fun π ↦ ⟨ofPerm π.symm, by simp⟩

end SpecializedBurgeTranspose

end CayleyPerm

namespace BurgeWord

/-- The top row of `(BurgeWord.ofId α).transpose` is `α.sort`. -/
theorem top_transpose_ofId {n : ℕ} (α : CayleyPerm n) :
    (ofId α).transpose.top = α.sort :=
  top_transpose (ofId α)

/-- The bottom row of `(BurgeWord.ofId α).transpose` is `CayleyPerm.ofPerm α.burgeTranspose`. -/
@[simp] theorem bot_transpose_ofId {n : ℕ} (α : CayleyPerm n) :
    (ofId α).transpose.bot = CayleyPerm.ofPerm α.burgeTranspose :=
  CayleyPerm.ext_apply fun _ ↦ rfl

/-- On classical permutation biwords `ofId (ofPerm π)`, the Burge transpose acts as permutation
inversion `ofId (ofPerm π.symm)`. -/
@[simp] theorem transpose_ofId_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (ofId (CayleyPerm.ofPerm π)).transpose = ofId (CayleyPerm.ofPerm π.symm) := by
  refine BurgeWord.ext ?_ ?_
  · rw [top_transpose_ofId, top_ofId]
    have hmax : (CayleyPerm.ofPerm π).sort.maxVal = n := by simp
    rcases CayleyPerm.exists_ofPerm_iff_maxVal_eq.mpr hmax with ⟨σ, hσ⟩
    have hsm : StrictMono σ :=
      (hσ.symm ▸ (CayleyPerm.ofPerm π).monotone_sort).strictMono_of_injective σ.injective
    have hσ_eq : σ = Equiv.refl (Fin n) := Equiv.ext (congrFun hsm.eq_id)
    exact hσ.symm.trans (congrArg CayleyPerm.ofPerm hσ_eq)
  · rw [bot_transpose_ofId, bot_ofId, CayleyPerm.burgeTranspose_ofPerm]

end BurgeWord

namespace CayleyPerm

section FishburnBasisAndTransport

/-- The Fishburn basis of a classical permutation pattern `τ : PatternPerm` (Cerbai and Claesson,
2023): the set of Cayley patterns `p` whose specialized Burge transpose is `τ`. -/
def fishburnBasis (τ : PatternPerm) : Set Pattern :=
  {p : Pattern | PatternPerm.ofPerm p.size_pos p.cayley.burgeTranspose = τ}

theorem fishburnBasis_def (τ : PatternPerm) :
    fishburnBasis τ =
      {p : Pattern | PatternPerm.ofPerm p.size_pos p.cayley.burgeTranspose = τ} := by rfl

@[simp, grind =] theorem mem_fishburnBasis_iff {τ : PatternPerm} {p : Pattern} :
    p ∈ fishburnBasis τ ↔ PatternPerm.ofPerm p.size_pos p.cayley.burgeTranspose = τ := by rfl

/-- Every pattern in `fishburnBasis τ` has length `τ.size`. -/
theorem size_eq_of_mem_fishburnBasis {τ : PatternPerm} {p : Pattern}
    (hp : p ∈ fishburnBasis τ) : p.size = τ.size := by
  simpa only [PatternPerm.size_ofPerm] using congrArg PatternPerm.size (mem_fishburnBasis_iff.mp hp)

/-- Computable finite set of Cayley patterns in the Fishburn basis of `τ`. -/
def fishburnBasisFinset (τ : PatternPerm) : Finset Pattern :=
  (Finset.univ.filter fun α : CayleyPerm τ.size ↦ α.burgeTranspose = τ.perm).map
    ⟨fun α ↦ ⟨τ.size, τ.size_pos, α⟩, fun _ _ h ↦ by cases h; rfl⟩

/-- Coercing `fishburnBasisFinset τ` to `Set Pattern` recovers `fishburnBasis τ`. -/
@[simp] theorem coe_fishburnBasisFinset (τ : PatternPerm) :
    (fishburnBasisFinset τ : Set Pattern) = fishburnBasis τ := by
  ext p
  simp only [Finset.mem_coe, fishburnBasisFinset, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_fishburnBasis_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact (congrArg (PatternPerm.ofPerm τ.size_pos) hα).trans τ.ofPerm_perm
  · intro hp
    rcases p with ⟨k, hk, α⟩
    have hk_eq : k = τ.size := by
      simpa only [PatternPerm.size_ofPerm] using congrArg PatternPerm.size hp
    subst hk_eq
    exact ⟨α, PatternPerm.ofPerm_injective τ.size_pos (hp.trans τ.ofPerm_perm.symm), rfl⟩

@[simp, grind =] theorem mem_fishburnBasisFinset_iff {τ : PatternPerm} {p : Pattern} :
    p ∈ fishburnBasisFinset τ ↔ p ∈ fishburnBasis τ := by
  rw [← Finset.mem_coe, coe_fishburnBasisFinset]

/-- The Fishburn basis of every classical permutation pattern is finite. -/
theorem finite_fishburnBasis (τ : PatternPerm) : (fishburnBasis τ).Finite := by
  rw [← coe_fishburnBasisFinset]; exact Finset.finite_toSet _

/-- The classical pattern `Pattern.ofPatternPerm τ.inv` always belongs to `fishburnBasis τ`. -/
theorem ofPatternPerm_inv_mem_fishburnBasis (τ : PatternPerm) :
    Pattern.ofPatternPerm τ.inv ∈ fishburnBasis τ := by
  rw [mem_fishburnBasis_iff]
  change PatternPerm.ofPerm τ.size_pos (ofPerm τ.perm.symm).burgeTranspose = τ
  rw [burgeTranspose_ofPerm, Equiv.symm_symm, PatternPerm.ofPerm_perm]

/-- Every Fishburn basis `fishburnBasis τ` is nonempty. -/
theorem fishburnBasis_nonempty (τ : PatternPerm) : (fishburnBasis τ).Nonempty :=
  ⟨Pattern.ofPatternPerm τ.inv, ofPatternPerm_inv_mem_fishburnBasis τ⟩

/-- Distinct classical permutation patterns have disjoint Fishburn bases. -/
theorem fishburnBasis_disjoint {τ₁ τ₂ : PatternPerm} (hne : τ₁ ≠ τ₂) :
    Disjoint (fishburnBasis τ₁) (fishburnBasis τ₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_fishburnBasis_iff.mp h₁).symm.trans (mem_fishburnBasis_iff.mp h₂))

private lemma burgeKey_standardize_comp_lt_iff {k n : ℕ} (α : CayleyPerm n)
    (e : Fin k ↪o Fin n) (a b : Fin k) :
    (standardize (α ∘ e)).burgeKey a < (standardize (α ∘ e)).burgeKey b ↔
      α.burgeKey (e a) < α.burgeKey (e b) := by
  simp only [burgeKey_lt_iff, Function.comp_apply, standardize_lt_iff, standardize_eq_iff,
    e.lt_iff_lt]

private lemma eq_orderEmbOfFin_of_strictMono {k n : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {g : Fin k → Fin n} (hg : StrictMono g) (hmem : ∀ s : Fin k, g s ∈ S) :
    ∀ s : Fin k, g s = S.orderEmbOfFin hS s := by
  let φ : Fin k → Fin k := fun s ↦ (S.orderIsoOfFin hS).symm ⟨g s, hmem s⟩
  have hφ : StrictMono φ := fun a b hab ↦
    (S.orderIsoOfFin hS).symm.strictMono (Subtype.mk_lt_mk.mpr (hg hab))
  intro s
  have hs : (S.orderIsoOfFin hS) (φ s) = (S.orderIsoOfFin hS) s :=
    congrArg (S.orderIsoOfFin hS) (congrFun hφ.eq_id s)
  simpa only [φ, OrderIso.apply_symm_apply, Finset.coe_orderIsoOfFin_apply] using
    congrArg Subtype.val hs

/-- Cerbai–Claesson Pattern Transport Theorem: for any `α : CayleyPerm n` and `τ : PatternPerm`,
`α.burgeTranspose` contains `τ` as a classical permutation pattern if and only if `α` contains
some Cayley pattern `p` in `fishburnBasis τ`. -/
theorem containsPattern_burgeTranspose_iff {n : ℕ} (α : CayleyPerm n) (τ : PatternPerm) :
    α.burgeTranspose.ContainsPattern τ ↔ ∃ p ∈ fishburnBasis τ, α.Contains p := by
  constructor
  · intro hcont
    rcases (Equiv.Perm.containsPattern_iff_exists_orderEmbedding α.burgeTranspose τ).mp
      hcont with ⟨j, hiso⟩
    let f : Fin τ.size ↪ Fin n := j.toEmbedding.trans α.burgeTranspose.toEmbedding
    let S : Finset (Fin n) := Finset.univ.map f
    have hS : S.card = τ.size := by simp [S]
    let e : Fin τ.size ↪o Fin n := S.orderEmbOfFin hS
    let g : Fin τ.size → Fin n := fun s ↦ α.burgeTranspose (j (τ.perm.symm s))
    have hg_sm : StrictMono g := fun s₁ s₂ hs ↦
      ((isOrderIsomorphic_def _ _).mp hiso (τ.perm.symm s₁) (τ.perm.symm s₂)).mpr
        (by simpa only [Equiv.apply_symm_apply] using hs)
    have hg_mem : ∀ s : Fin τ.size, g s ∈ S := fun s ↦
      Finset.mem_map.mpr ⟨τ.perm.symm s, Finset.mem_univ _, rfl⟩
    have hge : ∀ r : Fin τ.size, α.burgeTranspose (j r) = e (τ.perm r) := fun r ↦ by
      simpa only [g, Equiv.symm_apply_apply] using
        eq_orderEmbOfFin_of_strictMono hS hg_sm hg_mem (τ.perm r)
    refine ⟨⟨τ.size, τ.size_pos, standardize (α ∘ e)⟩, ?_, contains_iff_standardize.mpr ⟨e, rfl⟩⟩
    rw [mem_fishburnBasis_iff]
    refine (congrArg (PatternPerm.ofPerm τ.size_pos)
      (burgeTranspose_eq_iff.mpr fun r₁ r₂ hr ↦ ?_)).trans τ.ofPerm_perm
    change (standardize (α ∘ e)).burgeKey (τ.perm r₁) <
      (standardize (α ∘ e)).burgeKey (τ.perm r₂)
    rw [burgeKey_standardize_comp_lt_iff, ← hge r₁, ← hge r₂]
    exact α.strictMono_burgeKey_comp_burgeTranspose (j.strictMono hr)
  · rintro ⟨⟨k', hk', γ⟩, hp_mem, hp_cont⟩
    rw [mem_fishburnBasis_iff] at hp_mem
    have hkeq : k' = τ.size := by
      simpa only [PatternPerm.size_ofPerm] using congrArg PatternPerm.size hp_mem
    subst hkeq
    have hγ : γ.burgeTranspose = τ.perm :=
      PatternPerm.ofPerm_injective τ.size_pos (hp_mem.trans τ.ofPerm_perm.symm)
    rcases contains_iff_standardize.mp hp_cont with ⟨e, he⟩
    change Fin τ.size ↪o Fin n at e
    have hstd : (standardize (α ∘ e)).burgeTranspose = τ.perm :=
      (congrArg burgeTranspose he).trans hγ
    let jfn : Fin τ.size → Fin n := fun r ↦ α.burgeTranspose.symm (e (τ.perm r))
    have hj_sm : StrictMono jfn := fun r₁ r₂ hr ↦ by
      rw [burgeTranspose_symm_lt_iff_burgeKey_lt, ← burgeKey_standardize_comp_lt_iff]
      exact (burgeTranspose_eq_iff.mp hstd) hr
    let j : Fin τ.size ↪o Fin n := OrderEmbedding.ofStrictMono jfn hj_sm
    refine (Equiv.Perm.containsPattern_iff_exists_orderEmbedding α.burgeTranspose τ).mpr
      ⟨j, (isOrderIsomorphic_def _ _).mpr fun r₁ r₂ ↦ ?_⟩
    change α.burgeTranspose (α.burgeTranspose.symm (e (τ.perm r₁))) <
      α.burgeTranspose (α.burgeTranspose.symm (e (τ.perm r₂))) ↔ τ.perm r₁ < τ.perm r₂
    simp only [Equiv.apply_symm_apply, e.lt_iff_lt]

/-- Avoidance form of the Cerbai–Claesson Pattern Transport Theorem: `α.burgeTranspose` avoids `τ`
if and only if `α` avoids every Cayley pattern in `fishburnBasis τ`. -/
theorem avoidsPattern_burgeTranspose_iff {n : ℕ} (α : CayleyPerm n) (τ : PatternPerm) :
    α.burgeTranspose.AvoidsPattern τ ↔ α.AvoidsSet (fishburnBasis τ) := by
  rw [Equiv.Perm.avoidsPattern_iff, containsPattern_burgeTranspose_iff, avoidsSet_iff]
  push Not; simp only [avoids_iff]

/-- On any subset `S : Set (CayleyPerm n)` where `CayleyPerm.burgeTranspose` is injective,
`CayleyPerm.burgeTranspose` restricts to a bijection between `fishburnBasis τ`-avoiding elements
of `S` and `τ`-avoiding permutations in `CayleyPerm.burgeTranspose '' S`. -/
noncomputable def burgeTransposeAvoidsEquiv {n : ℕ} (S : Set (CayleyPerm n))
    (hInj : Set.InjOn CayleyPerm.burgeTranspose S) (τ : PatternPerm) :
    {α : CayleyPerm n // α ∈ S ∧ α.AvoidsSet (fishburnBasis τ)} ≃
      {π : Equiv.Perm (Fin n) // π ∈ CayleyPerm.burgeTranspose '' S ∧ π.AvoidsPattern τ} :=
  ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (·.AvoidsSet (fishburnBasis τ))).symm.trans
    ((Equiv.Set.imageOfInjOn CayleyPerm.burgeTranspose S hInj).subtypeEquiv fun α ↦ by
      change α.val.AvoidsSet (fishburnBasis τ) ↔ α.val.burgeTranspose.AvoidsPattern τ
      exact (avoidsPattern_burgeTranspose_iff α.val τ).symm)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (· ∈ CayleyPerm.burgeTranspose '' S) (·.AvoidsPattern τ))

@[simp, grind =] theorem val_burgeTransposeAvoidsEquiv_apply {n : ℕ} (S : Set (CayleyPerm n))
    (hInj : Set.InjOn CayleyPerm.burgeTranspose S) (τ : PatternPerm)
    (α : {α : CayleyPerm n // α ∈ S ∧ α.AvoidsSet (fishburnBasis τ)}) :
    (burgeTransposeAvoidsEquiv S hInj τ α : Equiv.Perm (Fin n)) = α.val.burgeTranspose := by rfl

/-- The Fishburn basis of `213` is `{112, 213}`. -/
theorem fishburnBasis_perm213 :
    fishburnBasis PatternPerm.perm213 = {Pattern.pat112, Pattern.pat213} := by
  have h213 : Pattern.pat213 ∈ fishburnBasis PatternPerm.perm213 := by
    rw [Pattern.pat213_def]
    have hinv := ofPatternPerm_inv_mem_fishburnBasis PatternPerm.perm213
    rwa [PatternPerm.inv_perm213] at hinv
  let c112 : CayleyPerm 3 := Pattern.pat112.cayley
  let c213 : CayleyPerm 3 := Pattern.pat213.cayley
  have h112_val : ∀ i : Fin 3, (c112 i : ℕ) = (![0, 0, 1] : Fin 3 → ℕ) i :=
    Pattern.val_pat112
  have h213_val : ∀ i : Fin 3, (c213 i : ℕ) = (![1, 0, 2] : Fin 3 → ℕ) i :=
    Pattern.val_pat213
  have h112_lt : ∀ x y : Fin 3, c112 x < c112 y ↔
      (![0, 0, 1] : Fin 3 → ℕ) x < (![0, 0, 1] : Fin 3 → ℕ) y := fun x y ↦ by
    simp only [Fin.lt_def, h112_val]
  have h213_lt : ∀ x y : Fin 3, c213 x < c213 y ↔
      (![1, 0, 2] : Fin 3 → ℕ) x < (![1, 0, 2] : Fin 3 → ℕ) y := fun x y ↦ by
    simp only [Fin.lt_def, h213_val]
  have hbt112 : c112.burgeTranspose = c213.burgeTranspose :=
    burgeTranspose_eq_of_lt_iff (n := 3) fun i₁ i₂ hlt ↦ by
      rw [h112_lt i₁ i₂, h213_lt i₁ i₂]
      fin_cases i₁ <;> fin_cases i₂ <;> revert hlt <;> decide
  have h112 : Pattern.pat112 ∈ fishburnBasis PatternPerm.perm213 := by
    rw [mem_fishburnBasis_iff]
    change PatternPerm.ofPerm Pattern.pat213.size_pos c112.burgeTranspose = _
    rw [hbt112]; exact mem_fishburnBasis_iff.mp h213
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim (fun h ↦ h ▸ h112) (fun h ↦ h ▸ h213)⟩
  rcases p with ⟨k, hk, α⟩
  have hk3 : k = 3 := (size_eq_of_mem_fishburnBasis hp).trans PatternPerm.size_perm213
  subst hk3
  have hbt : α.burgeTranspose = c213.burgeTranspose :=
    PatternPerm.ofPerm_injective hk ((mem_fishburnBasis_iff.mp hp).trans
      (mem_fishburnBasis_iff.mp h213).symm)
  have hlt := burgeTranspose_eq_iff_lt_iff.mp hbt
  have h01 : ¬ α 0 < α 1 := mt (hlt 0 1 (by decide)).mp ((h213_lt 0 1).not.mpr (by decide))
  have h02 : α 0 < α 2 := (hlt 0 2 (by decide)).mpr ((h213_lt 0 2).mpr (by decide))
  have h12 : α 1 < α 2 := (hlt 1 2 (by decide)).mpr ((h213_lt 1 2).mpr (by decide))
  rcases lt_or_eq_of_le (not_lt.mp h01) with h10 | heq
  · have hpat : α = c213 := eq_of_lt_iff (n := 3) fun a b : Fin 3 ↦ by
      rw [h213_lt a b, Fin.lt_def]
      have ha02 := Fin.lt_def.mp h02; have ha12 := Fin.lt_def.mp h12
      have ha10 := Fin.lt_def.mp h10
      fin_cases a <;> fin_cases b <;> dsimp <;> omega
    exact Or.inr (Pattern.ext rfl (heq_of_eq hpat))
  · have hpat : α = c112 := eq_of_lt_iff (n := 3) fun a b : Fin 3 ↦ by
      rw [h112_lt a b, Fin.lt_def]
      have ha02 := Fin.lt_def.mp h02; have ha12 := Fin.lt_def.mp h12
      have haeq : (α 1 : ℕ) = (α 0 : ℕ) := congrArg Fin.val heq
      fin_cases a <;> fin_cases b <;> dsimp <;> omega
    exact Or.inl (Pattern.ext rfl (heq_of_eq hpat))

/-- Computable finset identity: the Fishburn basis of `213` consists of `112` and `213`. -/
theorem fishburnBasisFinset_perm213 :
    fishburnBasisFinset PatternPerm.perm213 = {Pattern.pat112, Pattern.pat213} := by
  rw [← Finset.coe_inj, coe_fishburnBasisFinset, fishburnBasis_perm213]; simp

/-- `α.burgeTranspose` avoids `213` if and only if `α` avoids both `112` and `213`. -/
theorem avoidsPattern_burgeTranspose_perm213_iff {n : ℕ} (α : CayleyPerm n) :
    α.burgeTranspose.AvoidsPattern PatternPerm.perm213 ↔
      α.Avoids Pattern.pat112 ∧ α.Avoids Pattern.pat213 := by
  rw [avoidsPattern_burgeTranspose_iff, fishburnBasis_perm213, avoidsSet_iff]; simp

/-- The Fishburn basis of `123` is the singleton `{123}`. -/
theorem fishburnBasis_perm123 :
    fishburnBasis PatternPerm.perm123 = {Pattern.ofPatternPerm PatternPerm.perm123} := by
  have h123 : Pattern.ofPatternPerm PatternPerm.perm123 ∈ fishburnBasis PatternPerm.perm123 := by
    have hinv := ofPatternPerm_inv_mem_fishburnBasis PatternPerm.perm123
    rwa [PatternPerm.inv_perm123] at hinv
  let c123 : CayleyPerm 3 := (Pattern.ofPatternPerm PatternPerm.perm123).cayley
  ext p
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ h123⟩
  rcases p with ⟨k, hk, α⟩
  have hk3 : k = 3 := (size_eq_of_mem_fishburnBasis hp).trans PatternPerm.size_perm123
  subst hk3
  have hbt : α.burgeTranspose = c123.burgeTranspose :=
    PatternPerm.ofPerm_injective hk ((mem_fishburnBasis_iff.mp hp).trans
      (mem_fishburnBasis_iff.mp h123).symm)
  have hlt := burgeTranspose_eq_iff_lt_iff.mp hbt
  have h123_val : ∀ i : Fin 3, (c123 i : ℕ) = i.val := fun i ↦ by
    have hp123 : (PatternPerm.perm123.perm i : ℕ) = i.val := by fin_cases i <;> rfl
    exact hp123
  have h123_lt : ∀ x y : Fin 3, c123 x < c123 y ↔ (x : ℕ) < (y : ℕ) := fun x y ↦ by
    simp only [Fin.lt_def, h123_val]
  have h01 : α 0 < α 1 := (hlt 0 1 (by decide)).mpr ((h123_lt 0 1).mpr (by decide))
  have h02 : α 0 < α 2 := (hlt 0 2 (by decide)).mpr ((h123_lt 0 2).mpr (by decide))
  have h12 : α 1 < α 2 := (hlt 1 2 (by decide)).mpr ((h123_lt 1 2).mpr (by decide))
  have hpat : α = c123 :=
    eq_of_lt_iff (n := 3) fun a b : Fin 3 ↦ by
      rw [h123_lt a b, Fin.lt_def]
      have ha01 := Fin.lt_def.mp h01; have ha02 := Fin.lt_def.mp h02
      have ha12 := Fin.lt_def.mp h12
      fin_cases a <;> fin_cases b <;> dsimp <;> omega
  exact Pattern.ext rfl (heq_of_eq hpat)

/-- Computable finset identity: the Fishburn basis of `123` is `{123}`. -/
theorem fishburnBasisFinset_perm123 :
    fishburnBasisFinset PatternPerm.perm123 = {Pattern.ofPatternPerm PatternPerm.perm123} := by
  rw [← Finset.coe_inj, coe_fishburnBasisFinset, fishburnBasis_perm123]; simp

end FishburnBasisAndTransport

end CayleyPerm

end Combinatorics
