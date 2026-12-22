module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cayley Permutations, Standardization, and Pattern Avoidance

Foundational theory of Cayley permutations of length `n` (`Combinatorics.CayleyPerm n`), proved
under standard Lean axioms: endofunctions `Fin n → Fin n` whose image is a downward-closed initial
segment `{0, …, k - 1}` of `Fin n`, following Cayley (1857), Mor and Fraenkel (*Discrete Math.* 48,
1984, 101–112), and Cerbai (*Australas. J. Combin.* 80, 2021, 322–341).

## Main declarations

- `Combinatorics.CayleyPerm`, `Combinatorics.CayleyPerm.equivSubtype`,
  `Combinatorics.CayleyPerm.ofNatFun`, `Combinatorics.CayleyPerm.maxVal`,
  `Combinatorics.CayleyPerm.nub`: finite carrier, distinct-value count, and leftmost occurrences.
- `Combinatorics.CayleyPerm.standardize`, `Combinatorics.CayleyPerm.eq_of_lt_iff`,
  `Combinatorics.CayleyPerm.standardize_coe`, `Combinatorics.CayleyPerm.ofPerm`,
  `Combinatorics.CayleyPerm.id`, `Combinatorics.CayleyPerm.sort`: standardization over
  `[LinearOrder β]`, comparison uniqueness, permutation embedding, and canonical sorting.
- `Combinatorics.CayleyPerm.fiberBlock`, `Combinatorics.CayleyPerm.orderedPartitionEquiv`,
  `Combinatorics.CayleyPerm.Pattern`, `Combinatorics.CayleyPerm.Contains`,
  `Combinatorics.CayleyPerm.Avoids`, `Combinatorics.CayleyPerm.AvoidsSet`,
  `Combinatorics.CayleyPerm.avoids_ofPerm_ofPatternPerm`,
  `Combinatorics.CayleyPerm.Pattern.pat112`, `Combinatorics.CayleyPerm.Pattern.pat213`: ordered
  set partitions bijection, Cayley pattern avoidance, `112`/`213` criteria, and Fubini counts.

## References

* Giulio Cerbai, Anders Claesson, Bruce Sagan, *Modified difference ascent sequences and
  Fishburn structures*, arXiv:2406.12610 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-- A Cayley permutation of length `n`: an endofunction `Fin n → Fin n` whose image is a
downward-closed initial segment `{0, 1, …, k - 1}` of `Fin n`. -/
structure CayleyPerm (n : ℕ) where
  /-- Underlying endofunction of `Fin n`. -/
  toFun : Fin n → Fin n
  /-- Initial-segment condition: any value in `Fin n` below an attained value is also attained. -/
  mem_range_of_le' : ∀ ⦃x y : Fin n⦄, x ≤ y → y ∈ Set.range toFun → x ∈ Set.range toFun

namespace CayleyPerm

section Core

/-- Coercion of a `CayleyPerm n` to its underlying function `Fin n → Fin n`. -/
instance instFunLike {n : ℕ} : FunLike (CayleyPerm n) (Fin n) (Fin n) where
  coe := CayleyPerm.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe {n : ℕ} (α : CayleyPerm n) : α.toFun = ⇑α := rfl

@[simp, grind =] theorem coe_mk {n : ℕ} (f : Fin n → Fin n)
    (hf : ∀ ⦃x y : Fin n⦄, x ≤ y → y ∈ Set.range f → x ∈ Set.range f) :
    ⇑(⟨f, hf⟩ : CayleyPerm n) = f := rfl

/-- Pointwise extensionality for `CayleyPerm n`. -/
@[ext] theorem ext_apply {n : ℕ} {α β : CayleyPerm n} (h : ∀ i : Fin n, α i = β i) : α = β :=
  DFunLike.ext α β h

/-- Any value in `Fin n` less than or equal to an attained value of `α` is also attained. -/
theorem mem_range_of_le {n : ℕ} (α : CayleyPerm n) {x y : Fin n} (hxy : x ≤ y)
    (hy : y ∈ Set.range α) : x ∈ Set.range α := α.mem_range_of_le' hxy hy

/-- Equivalence between `CayleyPerm n` and the subtype of initial-segment maps `Fin n → Fin n`. -/
@[expose] def equivSubtype (n : ℕ) :
    CayleyPerm n ≃
      {f : Fin n → Fin n // ∀ x y : Fin n, x ≤ y → y ∈ Set.range f → x ∈ Set.range f} :=
  ⟨fun α ↦ ⟨α, fun _ _ hxy hy ↦ α.mem_range_of_le hxy hy⟩,
   fun f ↦ ⟨f.val, fun _ _ hxy hy ↦ f.property _ _ hxy hy⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Computable decidable equality on `CayleyPerm n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (CayleyPerm n) := fun α β ↦
  decidable_of_iff (⇑α = ⇑β) DFunLike.coe_fn_eq

/-- Finite enumeration of `CayleyPerm n` via `equivSubtype`. -/
instance instFintype {n : ℕ} : Fintype (CayleyPerm n) :=
  @Fintype.ofEquiv _ _ (@Subtype.fintype (Fin n → Fin n) _
    (fun f ↦ decidable_of_iff (∀ x y : Fin n, x ≤ y → (∃ i, f i = y) → ∃ j, f j = x)
      (by simp only [Set.mem_range])) inferInstance) (equivSubtype n).symm

/-- Default Cayley permutation of length `n`: constant `0` for `n > 0` and empty for `n = 0`. -/
instance instInhabited {n : ℕ} : Inhabited (CayleyPerm n) where
  default := ⟨fun i ↦ ⟨0, i.pos⟩, by
    rintro x y hxy ⟨i, rfl⟩; exact ⟨i, Fin.ext (Nat.eq_zero_of_le_zero hxy).symm⟩⟩

/-- Construct a `CayleyPerm n` from a natural-valued map `f : Fin n → ℕ` bounded by `n` whose
attained values are downward closed. -/
@[expose] def ofNatFun {n : ℕ} (f : Fin n → ℕ) (hlt : ∀ i, f i < n)
    (hlow : ∀ k m, k ≤ m → (∃ i, f i = m) → ∃ j, f j = k) : CayleyPerm n :=
  ⟨fun i ↦ ⟨f i, hlt i⟩, fun x y hxy ⟨i, hi⟩ ↦
    let ⟨j, hj⟩ := hlow x.val y.val hxy ⟨i, congrArg Fin.val hi⟩; ⟨j, Fin.ext hj⟩⟩

@[simp, grind =] theorem val_ofNatFun_apply {n : ℕ} (f : Fin n → ℕ) (hlt : ∀ i, f i < n)
    (hlow : ∀ k m, k ≤ m → (∃ i, f i = m) → ∃ j, f j = k) (i : Fin n) :
    (ofNatFun f hlt hlow i : ℕ) = f i := rfl

end Core

section MaxValAndNub

/-- Number of distinct values attained by `α` (the 1-indexed maximum when `n > 0`). -/
def maxVal {n : ℕ} (α : CayleyPerm n) : ℕ := (Finset.univ.image α).card

theorem maxVal_def {n : ℕ} (α : CayleyPerm n) : α.maxVal = (Finset.univ.image α).card := by rfl

private lemma mem_range_iff_lt_sup {n : ℕ} (α : CayleyPerm n) (x : Fin n) :
    x ∈ Set.range α ↔ (x : ℕ) < Finset.univ.sup fun i : Fin n ↦ (α i : ℕ) + 1 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.le_sup (f := fun j : Fin n ↦ (α j : ℕ) + 1)
    (Finset.mem_univ i), fun hx ↦ ?_⟩
  by_contra hnr; refine hx.not_ge (Finset.sup_le fun i _ ↦ ?_); by_contra! hle
  exact hnr (α.mem_range_of_le (Nat.lt_succ_iff.mp hle) ⟨i, rfl⟩)

/-- `maxVal` equals the supremum over `i : Fin n` of `(α i : ℕ) + 1` (`0` when `n = 0`). -/
theorem maxVal_eq_sup {n : ℕ} (α : CayleyPerm n) :
    α.maxVal = Finset.univ.sup fun i : Fin n ↦ (α i : ℕ) + 1 := by
  set M := Finset.univ.sup fun i : Fin n ↦ (α i : ℕ) + 1
  have hMn : M ≤ n := Finset.sup_le fun i _ ↦ (α i).isLt
  rw [maxVal_def, ← Finset.card_range M]
  refine Finset.card_bij (fun (x : Fin n) _ ↦ (x : ℕ)) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr ((α.mem_range_iff_lt_sup (α i)).mp ⟨i, rfl⟩)
  · have hkM : k < M := Finset.mem_range.mp hk
    rcases (α.mem_range_iff_lt_sup ⟨k, hkM.trans_le hMn⟩).mpr hkM with ⟨i, hi⟩
    exact ⟨⟨k, hkM.trans_le hMn⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩, rfl⟩

/-- `x : Fin n` lies in the range of `α` if and only if `(x : ℕ) < α.maxVal`. -/
@[grind =] theorem mem_range_iff_lt_maxVal {n : ℕ} {α : CayleyPerm n} {x : Fin n} :
    x ∈ Set.range α ↔ (x : ℕ) < α.maxVal := by
  rw [maxVal_eq_sup]; exact α.mem_range_iff_lt_sup x

/-- Every attained value of `α` is strictly less than `α.maxVal`. -/
theorem val_apply_lt_maxVal {n : ℕ} (α : CayleyPerm n) (i : Fin n) : (α i : ℕ) < α.maxVal :=
  mem_range_iff_lt_maxVal.mp ⟨i, rfl⟩

/-- The unique Cayley permutation of length `0` has `maxVal = 0`. -/
@[simp] theorem maxVal_zero (α : CayleyPerm 0) : α.maxVal = 0 := by simp [maxVal_eq_sup]

/-- `α.maxVal` never exceeds the length `n`. -/
theorem maxVal_le {n : ℕ} (α : CayleyPerm n) : α.maxVal ≤ n := by
  rw [maxVal_eq_sup]; exact Finset.sup_le fun i _ ↦ (α i).isLt

/-- For `0 < n`, `α.maxVal` is strictly positive. -/
theorem maxVal_pos {n : ℕ} (hn : 0 < n) (α : CayleyPerm n) : 0 < α.maxVal :=
  (Nat.zero_le _).trans_lt (α.val_apply_lt_maxVal ⟨0, hn⟩)

/-- Every Cayley permutation of length `1` has `maxVal = 1`. -/
@[simp] theorem maxVal_one (α : CayleyPerm 1) : α.maxVal = 1 :=
  le_antisymm α.maxVal_le (α.maxVal_pos Nat.zero_lt_one)

/-- Finset of leftmost-occurrence indices of distinct values in `α`. -/
def nub {n : ℕ} (α : CayleyPerm n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → α j ≠ α i

theorem nub_def {n : ℕ} (α : CayleyPerm n) :
    α.nub = Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → α j ≠ α i := by rfl

@[simp] theorem mem_nub_iff {n : ℕ} {α : CayleyPerm n} {i : Fin n} :
    i ∈ α.nub ↔ ∀ j : Fin n, j < i → α j ≠ α i := by simp [nub_def]

/-- `i ∈ α.nub` iff `i` is the least index in the fiber `{j | α j = α i}`. -/
theorem mem_nub_iff_isLeast {n : ℕ} {α : CayleyPerm n} {i : Fin n} :
    i ∈ α.nub ↔ IsLeast {j : Fin n | α j = α i} i := by
  rw [mem_nub_iff, IsLeast, mem_lowerBounds]
  exact ⟨fun h ↦ ⟨rfl, fun j hj ↦ not_lt.mp fun hji ↦ h j hji hj⟩,
    fun ⟨_, h⟩ j hji hj ↦ hji.not_ge (h j hj)⟩

/-- `α` is injective on its leftmost-occurrence set `α.nub`. -/
theorem injOn_nub {n : ℕ} (α : CayleyPerm n) : Set.InjOn α α.nub := fun i hi j hj hij ↦
  (lt_trichotomy i j).elim (fun hlt ↦ absurd hij ((mem_nub_iff.mp hj) i hlt))
    (Or.elim · id fun hgt ↦ absurd hij.symm ((mem_nub_iff.mp hi) j hgt))

/-- Restricting `α` to `α.nub` preserves the full image of `α`. -/
@[simp] theorem image_nub {n : ℕ} (α : CayleyPerm n) : α.nub.image α = Finset.univ.image α := by
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
  intro y hy; rcases Finset.mem_image.mp hy with ⟨i₀, _, rfl⟩
  let S := Finset.univ.filter fun j : Fin n ↦ α j = α i₀
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hm : α (S.min' hS) = α i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine Finset.mem_image.mpr ⟨S.min' hS, mem_nub_iff.mpr fun j hj hjm ↦ ?_, hm⟩
  exact hj.not_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm.trans hm⟩))

/-- The cardinality of `α.nub` equals `α.maxVal`. -/
@[simp, grind =] theorem card_nub {n : ℕ} (α : CayleyPerm n) : α.nub.card = α.maxVal := by
  rw [maxVal_def, ← image_nub, Finset.card_image_of_injOn α.injOn_nub]

end MaxValAndNub

section StandardizeAndSort

private lemma exists_rank_eq {β : Type*} [LinearOrder β] {n : ℕ} (w : Fin n → β) :
    ∀ k m : ℕ, k ≤ m → (∃ i : Fin n, ((Finset.univ.image w).filter (· < w i)).card = m) →
      ∃ j : Fin n, ((Finset.univ.image w).filter (· < w j)).card = k
  | _, 0, _, ⟨i, hi⟩ => ⟨i, by omega⟩
  | k, m + 1, hkm, ⟨i, hi⟩ => by
    rcases eq_or_lt_of_le hkm with rfl | hklt
    · exact ⟨i, hi⟩
    · let S := Finset.univ.image w; let T := S.filter (· < w i)
      have hT : T.Nonempty := Finset.card_pos.mp (by dsimp [T, S]; omega)
      have hbT : T.max' hT ∈ T := Finset.max'_mem T hT
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hbT).1 with ⟨i', _, hi'⟩
      rw [← hi'] at hbT
      have herase : S.filter (· < w i') = T.erase (w i') := by
        ext x; simp only [S, T, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hxS, hxx⟩ ↦ ⟨hxx.ne, hxS, hxx.trans (Finset.mem_filter.mp hbT).2⟩,
          fun ⟨hne, hxS, hxi⟩ ↦
            ⟨hxS, lt_of_le_of_ne (hi' ▸ Finset.le_max' T x (Finset.mem_filter.mpr ⟨hxS, hxi⟩)) hne⟩⟩
      exact exists_rank_eq w k m (Nat.lt_succ_iff.mp hklt)
        ⟨i', by rw [herase, Finset.card_erase_of_mem hbT, hi]; rfl⟩

/-- Order-rank standardization of `w : Fin n → β` over `[LinearOrder β]`, sending `i` to
`#((Finset.univ.image w).filter (· < w i))`. -/
def standardize {β : Type*} [LinearOrder β] {n : ℕ} (w : Fin n → β) : CayleyPerm n :=
  ofNatFun (fun i ↦ ((Finset.univ.image w).filter (· < w i)).card)
    (fun i ↦ by
      have hss : (Finset.univ.image w).filter (· < w i) ⊂ Finset.univ.image w :=
        Finset.filter_ssubset.mpr ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i), lt_irrefl _⟩
      exact (Finset.card_lt_card hss).trans_le (Finset.card_image_le.trans_eq (Finset.card_fin n)))
    (exists_rank_eq w)

/-- Natural-number value of `standardize w` at index `i`. -/
theorem val_standardize_apply {β : Type*} [LinearOrder β] {n : ℕ} (w : Fin n → β) (i : Fin n) :
    (standardize w i : ℕ) = ((Finset.univ.image w).filter (· < w i)).card := by rfl

private lemma card_filter_lt_of_lt {β : Type*} [LinearOrder β] {n : ℕ} {w : Fin n → β}
    {i j : Fin n} (hij : w i < w j) :
    ((Finset.univ.image w).filter (· < w i)).card <
      ((Finset.univ.image w).filter (· < w j)).card :=
  Finset.card_lt_card ⟨fun _ hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hij⟩,
    fun hsub ↦ lt_irrefl (w i) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem w (Finset.mem_univ i), hij⟩))).2⟩

/-- `standardize w` reflects and preserves strict inequalities. -/
@[simp, grind =] theorem standardize_lt_iff {β : Type*} [LinearOrder β] {n : ℕ} {w : Fin n → β}
    {i j : Fin n} : standardize w i < standardize w j ↔ w i < w j := by
  rw [Fin.lt_def, val_standardize_apply, val_standardize_apply]
  refine ⟨fun hlt ↦ (lt_trichotomy (w i) (w j)).elim id (Or.elim · (fun h ↦ ?_) fun h ↦ ?_),
    card_filter_lt_of_lt⟩
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (card_filter_lt_of_lt h).asymm

/-- `standardize w` reflects and preserves weak inequalities. -/
@[simp, grind =] theorem standardize_le_iff {β : Type*} [LinearOrder β] {n : ℕ} {w : Fin n → β}
    {i j : Fin n} : standardize w i ≤ standardize w j ↔ w i ≤ w j := by
  rw [← not_lt, standardize_lt_iff, not_lt]

/-- `standardize w` reflects and preserves equality of entries. -/
@[simp, grind =] theorem standardize_eq_iff {β : Type*} [LinearOrder β] {n : ℕ} {w : Fin n → β}
    {i j : Fin n} : standardize w i = standardize w j ↔ w i = w j := by
  simp only [le_antisymm_iff, standardize_le_iff]

/-- Leftmost-occurrence indices of `standardize w` coincide with those of `w`. -/
theorem nub_standardize {β : Type*} [LinearOrder β] {n : ℕ} (w : Fin n → β) :
    (standardize w).nub = Finset.univ.filter fun i ↦ ∀ j < i, w j ≠ w i := by
  ext i; simp [mem_nub_iff]

/-- `maxVal` of `standardize w` equals the number of distinct values of `w`. -/
@[simp] theorem maxVal_standardize {β : Type*} [LinearOrder β] {n : ℕ} (w : Fin n → β) :
    (standardize w).maxVal = (Finset.univ.image w).card := by
  rw [← card_nub]
  have himg : (standardize w).nub.image w = Finset.univ.image w := by
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _)) fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    have hmem : standardize w i ∈ (standardize w).nub.image (standardize w) :=
      (image_nub (standardize w)).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
    exact Finset.mem_image.mpr ⟨j, hj, standardize_eq_iff.mp hji⟩
  rw [← himg, Finset.card_image_of_injOn
    (fun i hi j hj hij ↦ (standardize w).injOn_nub hi hj (standardize_eq_iff.mpr hij))]

/-- Standardizing the underlying function of a Cayley permutation recovers it. -/
@[simp] theorem standardize_coe {n : ℕ} (α : CayleyPerm n) :
    standardize (α : Fin n → Fin n) = α :=
  ext_apply fun i ↦ Fin.ext <| by
    rw [val_standardize_apply, show (Finset.univ.image α).filter (· < α i) = Finset.Iio (α i) by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_Iio]; exact ⟨And.right, fun hx ↦ ⟨α.mem_range_of_le hx.le ⟨i, rfl⟩, hx⟩⟩,
      Fin.card_Iio]

/-- Two Cayley permutations with identical strict pairwise comparisons are equal. -/
theorem eq_of_lt_iff {n : ℕ} {α₁ α₂ : CayleyPerm n}
    (h : ∀ i j : Fin n, α₁ i < α₁ j ↔ α₂ i < α₂ j) : α₁ = α₂ := by
  have heq : ∀ i j : Fin n, α₁ i = α₁ j ↔ α₂ i = α₂ j := fun i j ↦ by
    simp only [le_antisymm_iff, ← not_lt, h]
  have hnub : α₁.nub = α₂.nub := by ext j; simp only [mem_nub_iff, ne_eq, heq]
  have hval : ∀ (α : CayleyPerm n) (i : Fin n),
      (α i : ℕ) = (α.nub.filter fun j ↦ α j < α i).card := fun α i ↦ by
    conv_lhs => rw [← standardize_coe α]
    rw [val_standardize_apply, ← image_nub, Finset.filter_image, Finset.card_image_of_injOn
      (α.injOn_nub.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  refine ext_apply fun i ↦ Fin.ext ?_
  rw [hval α₁ i, hval α₂ i, hnub]; congr 1; ext j; simp only [Finset.mem_filter, h j i]

/-- View a permutation `π : Equiv.Perm (Fin n)` as a Cayley permutation of length `n`. -/
@[expose] def ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : CayleyPerm n :=
  ⟨π, fun _ _ _ _ ↦ π.surjective _⟩

@[simp, grind =] theorem ofPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ofPerm π i = π i := rfl

/-- Embedding permutations into Cayley permutations is injective. -/
theorem ofPerm_injective {n : ℕ} : Function.Injective (@ofPerm n) := fun _ _ h ↦
  Equiv.ext fun i ↦ congrArg (· i) h

/-- Every permutation `π : Equiv.Perm (Fin n)` has `maxVal = n`. -/
@[simp] theorem maxVal_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : (ofPerm π).maxVal = n := by
  rw [maxVal_def, show ⇑(ofPerm π) = ⇑π from rfl,
    Finset.card_image_of_injective _ π.injective, Finset.card_fin]

/-- Every permutation `π : Equiv.Perm (Fin n)` has `nub = Finset.univ`. -/
@[simp] theorem nub_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : (ofPerm π).nub = Finset.univ := by
  ext i; simp only [mem_nub_iff, ofPerm_apply, Finset.mem_univ, iff_true]
  exact fun _ hj ↦ π.injective.ne hj.ne

/-- `α : CayleyPerm n` comes from `Equiv.Perm (Fin n)` if and only if `α.maxVal = n`. -/
theorem exists_ofPerm_iff_maxVal_eq {n : ℕ} {α : CayleyPerm n} :
    (∃ π : Equiv.Perm (Fin n), ofPerm π = α) ↔ α.maxVal = n := by
  refine ⟨fun ⟨π, hπ⟩ ↦ hπ ▸ maxVal_ofPerm π, fun h ↦ ?_⟩
  have himg := Finset.eq_univ_of_card _ (h.trans (Finset.card_fin n).symm)
  have hsurj : Function.Surjective α := fun y ↦ by
    rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ y) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  exact ⟨Equiv.ofBijective α ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
    ext_apply fun _ ↦ rfl⟩

/-- The identity Cayley permutation `i ↦ i` of length `n`. -/
@[expose] def id (n : ℕ) : CayleyPerm n := ofPerm (Equiv.refl (Fin n))

theorem id_def (n : ℕ) : CayleyPerm.id n = ofPerm (Equiv.refl (Fin n)) := rfl

@[simp, grind =] theorem id_apply {n : ℕ} (i : Fin n) : CayleyPerm.id n i = i := rfl

/-- Canonical weakly increasing rearrangement of `α`, defined via `Tuple.sort α`. -/
def sort {n : ℕ} (α : CayleyPerm n) : CayleyPerm n :=
  ⟨α ∘ Tuple.sort α, fun _ _ hxy ⟨i, hi⟩ ↦
    let ⟨j, hj⟩ := α.mem_range_of_le hxy ⟨Tuple.sort α i, hi⟩
    ⟨(Tuple.sort α).symm j, by simp [hj]⟩⟩

theorem sort_apply {n : ℕ} (α : CayleyPerm n) (i : Fin n) :
    α.sort i = α (Tuple.sort α i) := by rfl

/-- `α.sort` is monotone (weakly increasing). -/
theorem monotone_sort {n : ℕ} (α : CayleyPerm n) : Monotone α.sort := Tuple.monotone_sort α

/-- `α.sort` is obtained from `α` by permuting indices via `Equiv.Perm (Fin n)`. -/
theorem exists_perm_sort {n : ℕ} (α : CayleyPerm n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, α.sort i = α (σ i) :=
  ⟨Tuple.sort α, fun _ ↦ sort_apply α _⟩

/-- Sorting a Cayley permutation preserves `maxVal`. -/
@[simp] theorem maxVal_sort {n : ℕ} (α : CayleyPerm n) : α.sort.maxVal = α.maxVal := by
  simp only [maxVal_def]; congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, sort_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Tuple.sort α i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨(Tuple.sort α).symm j, by simp [hj]⟩⟩

/-- Any monotone Cayley permutation obtained by permuting the entries of `α` equals `α.sort`. -/
theorem eq_sort_of_monotone_of_exists_perm {n : ℕ} {α β : CayleyPerm n} (hmono : Monotone β)
    (hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, β i = α (σ i)) : β = α.sort := by
  rcases hperm with ⟨σ, hσ⟩
  have hfn : ⇑β = ⇑α ∘ ⇑σ := funext hσ; rw [hfn] at hmono
  have huniq := Tuple.unique_monotone hmono (Tuple.monotone_sort α)
  exact ext_apply fun i ↦ (hσ i).trans ((congrFun huniq i).trans (sort_apply α i).symm)

/-- Any monotone Cayley permutation with the same multiset of values as `α` equals `α.sort`. -/
theorem eq_sort_of_monotone_of_map_univ_eq {n : ℕ} {α β : CayleyPerm n} (hmono : Monotone β)
    (hmap : Finset.univ.val.map β = Finset.univ.val.map α) : β = α.sort := by
  have hval : (List.finRange n : Multiset (Fin n)) = Finset.univ.val := congrArg Finset.val
    (show (⟨List.finRange n, List.nodup_finRange n⟩ : Finset (Fin n)) = Finset.univ from
      Finset.eq_univ_iff_forall.mpr List.mem_finRange)
  have hcoe : ∀ f : Fin n → Fin n, ((List.ofFn f : List (Fin n)) : Multiset (Fin n)) =
      Finset.univ.val.map f := fun f ↦ by rw [List.ofFn_eq_map, ← hval, Multiset.map_coe]
  have hperm₁ : List.Perm (List.ofFn β) (List.ofFn α) :=
    Multiset.coe_eq_coe.mp (by rw [hcoe, hcoe, hmap])
  have hfn : ⇑α.sort = ⇑α ∘ ⇑(Tuple.sort α) := funext (sort_apply α)
  have hperm₂ : List.Perm (List.ofFn β) (List.ofFn α.sort) :=
    hperm₁.trans (hfn ▸ ((Tuple.sort α).ofFn_comp_perm α).symm)
  exact ext_apply (congrFun (List.ofFn_injective
    (hperm₂.eq_of_pairwise' hmono.sortedLE_ofFn.pairwise α.monotone_sort.sortedLE_ofFn.pairwise)))

end StandardizeAndSort

section OrderedPartitions

/-- The `k`-th value-fiber block `{i : Fin n | (α i : ℕ) = k.val}` of `α`. -/
def fiberBlock {n : ℕ} (α : CayleyPerm n) (k : Fin α.maxVal) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (α i : ℕ) = k.val

theorem fiberBlock_def {n : ℕ} (α : CayleyPerm n) (k : Fin α.maxVal) :
    α.fiberBlock k = Finset.univ.filter fun i ↦ (α i : ℕ) = k.val := by rfl

@[simp, grind =] theorem mem_fiberBlock_iff {n : ℕ} {α : CayleyPerm n} {k : Fin α.maxVal}
    {i : Fin n} : i ∈ α.fiberBlock k ↔ (α i : ℕ) = k.val := by simp [fiberBlock_def]

/-- Every value-fiber block `α.fiberBlock k` for `k : Fin α.maxVal` is nonempty. -/
theorem fiberBlock_nonempty {n : ℕ} (α : CayleyPerm n) (k : Fin α.maxVal) :
    (α.fiberBlock k).Nonempty := by
  rcases mem_range_iff_lt_maxVal.mpr
      (show (⟨k.val, k.isLt.trans_le α.maxVal_le⟩ : Fin n).val < α.maxVal from k.isLt) with ⟨i, hi⟩
  exact ⟨i, mem_fiberBlock_iff.mpr (congrArg Fin.val hi)⟩

/-- Distinct fiber blocks of `α` are disjoint. -/
theorem disjoint_fiberBlock {n : ℕ} (α : CayleyPerm n) {k₁ k₂ : Fin α.maxVal} (hne : k₁ ≠ k₂) :
    Disjoint (α.fiberBlock k₁) (α.fiberBlock k₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (Fin.ext ((mem_fiberBlock_iff.mp h₁).symm.trans (mem_fiberBlock_iff.mp h₂)))

/-- The union of all fiber blocks of `α` is `Finset.univ`. -/
theorem biUnion_fiberBlock {n : ℕ} (α : CayleyPerm n) :
    Finset.univ.biUnion α.fiberBlock = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_fiberBlock_iff, true_and, iff_true]
  exact ⟨⟨(α i : ℕ), α.val_apply_lt_maxVal i⟩, rfl⟩

/-- Ordered list of nonempty fiber blocks `[B₀(α), …, B_{maxVal - 1}(α)]`. -/
def fiberBlocks {n : ℕ} (α : CayleyPerm n) : List (Finset (Fin n)) := List.ofFn α.fiberBlock

theorem fiberBlocks_def {n : ℕ} (α : CayleyPerm n) : α.fiberBlocks = List.ofFn α.fiberBlock := by
  rfl

private lemma mem_foldr_union_iff {γ : Type*} [DecidableEq γ] {L : List (Finset γ)} {x : γ} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, x ∈ B := by
  induction L with | nil => simp | cons B L ih => simp [ih]

private lemma pairwise_fiberBlocks {n : ℕ} (α : CayleyPerm n) :
    α.fiberBlocks.Pairwise Disjoint := by
  rw [fiberBlocks_def]; exact List.pairwise_ofFn.mpr fun _ _ hlt ↦ α.disjoint_fiberBlock hlt.ne

private lemma findIdx_mem_eq_iff {n : ℕ} {L : List (Finset (Fin n))}
    (hdisj : L.Pairwise Disjoint) (i : Fin n) (k : Fin L.length) :
    L.findIdx (fun B ↦ decide (i ∈ B)) = k.val ↔ i ∈ L[k] := by
  rw [List.findIdx_eq k.isLt]; simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun ⟨hi, _⟩ ↦ hi, fun hi ↦ ⟨hi, fun j hj hmem ↦ Finset.disjoint_left.mp
    (List.pairwise_iff_getElem.mp hdisj j k.val (hj.trans k.isLt) k.isLt hj) hmem hi⟩⟩

private def ofOrderedPartition {n : ℕ} (L : List (Finset (Fin n)))
    (hne : ∀ B ∈ L, B.Nonempty) (hdisj : L.Pairwise Disjoint)
    (hcov : L.foldr (· ∪ ·) ∅ = Finset.univ) : CayleyPerm n :=
  have hlen : L.length ≤ n := by
    let rep : Fin L.length → Fin n := fun k ↦ L[k].min' (hne L[k] (List.getElem_mem k.isLt))
    have hlt_disj : ∀ ⦃a b : Fin L.length⦄, a < b → rep a ∈ L[a] → rep a ∈ L[b] → False :=
      fun a b hab ma mb ↦ Finset.disjoint_left.mp
        (List.pairwise_iff_getElem.mp hdisj a b a.isLt b.isLt hab) ma mb
    have hinj : Function.Injective rep := fun k₁ k₂ heq ↦
      (lt_trichotomy k₁ k₂).elim
        (fun hlt ↦ False.elim (hlt_disj hlt (Finset.min'_mem _ _) (heq ▸ Finset.min'_mem _ _)))
        (Or.elim · (fun h ↦ h) fun hgt ↦
          False.elim (hlt_disj hgt (Finset.min'_mem _ _) (heq.symm ▸ Finset.min'_mem _ _)))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rep hinj
  ofNatFun (fun i ↦ L.findIdx (fun B ↦ decide (i ∈ B)))
    (fun i ↦ by
      rcases mem_foldr_union_iff.mp (hcov.symm ▸ Finset.mem_univ i) with ⟨B, hBL, hiB⟩
      exact (List.findIdx_lt_length_of_exists ⟨B, hBL, decide_eq_true hiB⟩).trans_le hlen)
    (fun k _ hkm hm ↦ by
      rcases hm with ⟨i, rfl⟩
      rcases mem_foldr_union_iff.mp (hcov.symm ▸ Finset.mem_univ i) with ⟨B, hBL, hiB⟩
      have hklt := hkm.trans_lt (List.findIdx_lt_length_of_exists ⟨B, hBL, decide_eq_true hiB⟩)
      rcases hne L[k] (List.getElem_mem hklt) with ⟨j, hj⟩
      exact ⟨j, (findIdx_mem_eq_iff hdisj j ⟨k, hklt⟩).mpr hj⟩)

/-- Bijection between `CayleyPerm n` and ordered set partitions of `Fin n`. -/
def orderedPartitionEquiv (n : ℕ) :
    CayleyPerm n ≃
      {L : List (Finset (Fin n)) //
        (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = Finset.univ} where
  toFun α := ⟨α.fiberBlocks,
    ⟨by intro B hB; rw [fiberBlocks_def] at hB; rcases List.mem_ofFn.mp hB with ⟨k, rfl⟩
        exact α.fiberBlock_nonempty k, α.pairwise_fiberBlocks,
     by ext i; rw [mem_foldr_union_iff]
        simp only [fiberBlocks_def, List.mem_ofFn, exists_exists_eq_and, mem_fiberBlock_iff,
          Finset.mem_univ, iff_true]
        exact ⟨⟨(α i : ℕ), α.val_apply_lt_maxVal i⟩, rfl⟩⟩⟩
  invFun P := ofOrderedPartition P.val P.property.1 P.property.2.1 P.property.2.2
  left_inv α := ext_apply fun i ↦ Fin.ext <| by
    dsimp only [ofOrderedPartition]; rw [val_ofNatFun_apply]
    let k : Fin α.fiberBlocks.length :=
      ⟨(α i : ℕ), by rw [fiberBlocks_def, List.length_ofFn]; exact α.val_apply_lt_maxVal i⟩
    exact (findIdx_mem_eq_iff α.pairwise_fiberBlocks i k).mpr (by simp [k, fiberBlocks_def])
  right_inv := by
    rintro ⟨L, hne, hdisj, hcov⟩; apply Subtype.ext; dsimp only
    set α := ofOrderedPartition L hne hdisj hcov
    have hval : ∀ (j : Fin n) (k : Fin L.length), (α j : ℕ) = k.val ↔ j ∈ L[k] := fun j k ↦ by
      dsimp only [α, ofOrderedPartition]; rw [val_ofNatFun_apply]
      exact findIdx_mem_eq_iff hdisj j k
    have hmax : α.maxVal = L.length := le_antisymm
      (by rw [maxVal_eq_sup]; refine Finset.sup_le fun i _ ↦ ?_
          rcases mem_foldr_union_iff.mp (hcov.symm ▸ Finset.mem_univ i) with ⟨B, hBL, hiB⟩
          dsimp only [α, ofOrderedPartition]; rw [val_ofNatFun_apply]
          exact List.findIdx_lt_length_of_exists ⟨B, hBL, decide_eq_true hiB⟩)
      (by by_contra! hlt; rcases hne L[α.maxVal] (List.getElem_mem hlt) with ⟨j, hj⟩
          exact (α.val_apply_lt_maxVal j).ne ((hval j ⟨α.maxVal, hlt⟩).mpr hj))
    refine List.ext_getElem (by rw [fiberBlocks_def, List.length_ofFn, hmax]) fun k hk₁ hk₂ ↦ ?_
    ext i; simp only [fiberBlocks_def, List.getElem_ofFn, mem_fiberBlock_iff]
    exact hval i ⟨k, hk₂⟩

end OrderedPartitions

section Patterns

/-- A nonempty Cayley permutation pattern of positive length `size`. -/
@[ext]
structure Pattern where
  /-- Length of the pattern. -/
  size : ℕ
  /-- Positivity of the pattern length. -/
  size_pos : 0 < size
  /-- Underlying Cayley permutation of length `size`. -/
  cayley : CayleyPerm size

/-- Computable decidable equality on `CayleyPerm.Pattern`. -/
instance Pattern.instDecidableEq : DecidableEq Pattern := fun p q ↦
  if hsz : p.size = q.size then
    match p, q, hsz with
    | ⟨_, _, c₁⟩, ⟨_, _, c₂⟩, rfl =>
      if hc : c₁ = c₂ then isTrue (by subst hc; rfl) else isFalse (fun h ↦ hc (by cases h; rfl))
  else isFalse (fun h ↦ hsz (congrArg Pattern.size h))

/-- `α : CayleyPerm n` contains `p : Pattern` when there is an order embedding
`e : Fin p.size ↪o Fin n` along which `α ∘ e` has the same strict comparisons as `p.cayley`. -/
def Contains {n : ℕ} (α : CayleyPerm n) (p : Pattern) : Prop :=
  ∃ e : Fin p.size ↪o Fin n, ∀ i j : Fin p.size, α (e i) < α (e j) ↔ p.cayley i < p.cayley j

theorem contains_def {n : ℕ} (α : CayleyPerm n) (p : Pattern) :
    α.Contains p ↔ ∃ e : Fin p.size ↪o Fin n,
      ∀ i j : Fin p.size, α (e i) < α (e j) ↔ p.cayley i < p.cayley j := by rfl

/-- `α` contains `p` iff some order embedding `e : Fin p.size ↪o Fin n` standardizes to
`p.cayley`. -/
theorem contains_iff_standardize {n : ℕ} {α : CayleyPerm n} {p : Pattern} :
    α.Contains p ↔ ∃ e : Fin p.size ↪o Fin n, standardize (α ∘ e) = p.cayley := by
  rw [contains_def]
  refine exists_congr fun e ↦ ⟨fun h ↦ eq_of_lt_iff fun i j ↦ ?_, fun heq i j ↦ ?_⟩
  · rw [standardize_lt_iff]; exact h i j
  · rw [← heq, standardize_lt_iff]; rfl

/-- Computable decidability of `CayleyPerm.Contains`. -/
instance instDecidableContains {n : ℕ} (α : CayleyPerm n) (p : Pattern) :
    Decidable (α.Contains p) :=
  decidable_of_iff
    (∃ f : Fin p.size → Fin n, (∀ i j : Fin p.size, i < j → f i < f j) ∧
      ∀ i j : Fin p.size, α (f i) < α (f j) ↔ p.cayley i < p.cayley j)
    ⟨fun ⟨f, hsm, h⟩ ↦ (contains_def α p).mpr ⟨OrderEmbedding.ofStrictMono f hsm, h⟩,
     fun hc ↦ let ⟨e, h⟩ := (contains_def α p).mp hc; ⟨e, e.strictMono, h⟩⟩

/-- `α : CayleyPerm n` avoids `p : Pattern` when it does not contain `p`. -/
def Avoids {n : ℕ} (α : CayleyPerm n) (p : Pattern) : Prop := ¬ α.Contains p

@[simp, grind =] theorem avoids_iff {n : ℕ} {α : CayleyPerm n} {p : Pattern} :
    α.Avoids p ↔ ¬ α.Contains p := by rfl

theorem avoids_def {n : ℕ} (α : CayleyPerm n) (p : Pattern) :
    α.Avoids p ↔ ¬ α.Contains p := avoids_iff

/-- Computable decidability of `CayleyPerm.Avoids`. -/
instance instDecidableAvoids {n : ℕ} (α : CayleyPerm n) (p : Pattern) : Decidable (α.Avoids p) :=
  decidable_of_iff (¬ α.Contains p) avoids_iff.symm

/-- `α : CayleyPerm n` avoids a set `S` of patterns when it avoids every `p ∈ S`. -/
def AvoidsSet {n : ℕ} (α : CayleyPerm n) (S : Set Pattern) : Prop := ∀ p ∈ S, α.Avoids p

@[simp] theorem avoidsSet_iff {n : ℕ} {α : CayleyPerm n} {S : Set Pattern} :
    α.AvoidsSet S ↔ ∀ p ∈ S, α.Avoids p := by rfl

theorem avoidsSet_def {n : ℕ} (α : CayleyPerm n) (S : Set Pattern) :
    α.AvoidsSet S ↔ ∀ p ∈ S, α.Avoids p := avoidsSet_iff

/-- Embed a classical nonempty permutation pattern `τ : PatternPerm` as a `CayleyPerm.Pattern`. -/
@[expose] def Pattern.ofPatternPerm (τ : PatternPerm) : Pattern :=
  ⟨τ.size, τ.size_pos, ofPerm τ.perm⟩

@[simp, grind =] theorem Pattern.size_ofPatternPerm (τ : PatternPerm) :
    (Pattern.ofPatternPerm τ).size = τ.size := rfl

@[simp, grind =] theorem Pattern.cayley_ofPatternPerm (τ : PatternPerm) :
    (Pattern.ofPatternPerm τ).cayley = ofPerm τ.perm := rfl

/-- Containment of `Pattern.ofPatternPerm τ` in `ofPerm π` agrees with `π.ContainsPattern τ`. -/
@[simp] theorem contains_ofPerm_ofPatternPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : PatternPerm) :
    (ofPerm π).Contains (Pattern.ofPatternPerm τ) ↔ π.ContainsPattern τ := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding, contains_def]; rfl

/-- Avoidance of `Pattern.ofPatternPerm τ` in `ofPerm π` agrees with `π.AvoidsPattern τ`. -/
theorem avoids_ofPerm_ofPatternPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : PatternPerm) :
    (ofPerm π).Avoids (Pattern.ofPatternPerm τ) ↔ π.AvoidsPattern τ := by
  rw [avoids_iff, contains_ofPerm_ofPatternPerm, Equiv.Perm.avoidsPattern_iff]

/-- The length-`3` Cayley pattern `112` (with 0-indexed values `0, 0, 1` on `Fin 3`). -/
@[expose] def Pattern.pat112 : Pattern :=
  ⟨3, by decide, ⟨![0, 0, 1], by
    rintro x y hxy ⟨i, rfl⟩; fin_cases i <;> fin_cases x <;>
      first | exact ⟨0, rfl⟩ | exact ⟨2, rfl⟩ | exact absurd hxy (by decide)⟩⟩

@[simp, grind =] theorem Pattern.val_pat112 (i : Fin 3) :
    (Pattern.pat112.cayley i : ℕ) = (![0, 0, 1] : Fin 3 → ℕ) i := by fin_cases i <;> rfl

/-- The length-`3` Cayley pattern `213` (with 0-indexed values `1, 0, 2` on `Fin 3`). -/
@[expose] def Pattern.pat213 : Pattern := Pattern.ofPatternPerm PatternPerm.perm213

theorem Pattern.pat213_def : Pattern.pat213 = Pattern.ofPatternPerm PatternPerm.perm213 := by rfl

@[simp, grind =] theorem Pattern.val_pat213 (i : Fin 3) :
    (Pattern.pat213.cayley i : ℕ) = (![1, 0, 2] : Fin 3 → ℕ) i := by
  fin_cases i <;> rfl

@[simp] theorem Pattern.lt_pat112_iff (a b : Fin 3) :
    Pattern.pat112.cayley a < Pattern.pat112.cayley b ↔
      (![0, 0, 1] : Fin 3 → ℕ) a < (![0, 0, 1] : Fin 3 → ℕ) b := by
  simp only [Fin.lt_def, Pattern.val_pat112]

@[simp] theorem Pattern.lt_pat213_iff (a b : Fin 3) :
    Pattern.pat213.cayley a < Pattern.pat213.cayley b ↔
      (![1, 0, 2] : Fin 3 → ℕ) a < (![1, 0, 2] : Fin 3 → ℕ) b := by
  simp only [Fin.lt_def, Pattern.val_pat213]

private def emb3 {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j, k] <| Fin.strictMono_iff_lt_succ.mpr fun t ↦ by
    fin_cases t <;> assumption

/-- `α` contains `112` iff there exist `i < j < k` with `α i = α j` and `α j < α k`. -/
theorem contains_pat112_iff {n : ℕ} {α : CayleyPerm n} :
    α.Contains Pattern.pat112 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧ α i = α j ∧ α j < α k := by
  rw [contains_def]
  change (∃ e : Fin 3 ↪o Fin n,
    ∀ a b : Fin 3, α (e a) < α (e b) ↔ Pattern.pat112.cayley a < Pattern.pat112.cayley b) ↔ _
  refine ⟨fun ⟨e, h⟩ ↦ ⟨e 0, e 1, e 2, e.strictMono (by decide : (0 : Fin 3) < 1),
    e.strictMono (by decide : (1 : Fin 3) < 2),
    le_antisymm (not_lt.mp (mt (h 1 0).mp (by decide))) (not_lt.mp (mt (h 0 1).mp (by decide))),
    (h 1 2).mpr (by decide)⟩, fun ⟨i, j, k, hij, hjk, heq, hlt⟩ ↦ ⟨emb3 hij hjk, fun a b ↦ ?_⟩⟩
  have hik : α i < α k := heq.trans_lt hlt
  fin_cases a <;> fin_cases b <;> dsimp [emb3]
  exacts [iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_false heq.not_lt (by decide),
    iff_of_true hik (by decide), iff_of_false heq.symm.not_lt (by decide),
    iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_true hlt (by decide),
    iff_of_false (lt_asymm hik) (by decide), iff_of_false (lt_asymm hlt) (by decide),
    iff_of_false (lt_irrefl _) (lt_irrefl _)]

/-- `α` avoids `112` iff no `i < j < k` satisfy `α i = α j` and `α j < α k`. -/
theorem avoids_pat112_iff {n : ℕ} {α : CayleyPerm n} :
    α.Avoids Pattern.pat112 ↔ ∀ i j k : Fin n, i < j → j < k → ¬ (α i = α j ∧ α j < α k) := by
  rw [avoids_iff, contains_pat112_iff]
  exact ⟨fun h i j k hij hjk hp ↦ h ⟨i, j, k, hij, hjk, hp⟩,
    fun h ⟨i, j, k, hij, hjk, hp⟩ ↦ h i j k hij hjk hp⟩

/-- `α` contains `213` iff there exist `i < j < k` with `α j < α i` and `α i < α k`. -/
theorem contains_pat213_iff {n : ℕ} {α : CayleyPerm n} :
    α.Contains Pattern.pat213 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧ α j < α i ∧ α i < α k := by
  rw [contains_def]
  change (∃ e : Fin 3 ↪o Fin n,
    ∀ a b : Fin 3, α (e a) < α (e b) ↔ Pattern.pat213.cayley a < Pattern.pat213.cayley b) ↔ _
  refine ⟨fun ⟨e, h⟩ ↦ ⟨e 0, e 1, e 2, e.strictMono (by decide : (0 : Fin 3) < 1),
    e.strictMono (by decide : (1 : Fin 3) < 2), (h 1 0).mpr (by decide), (h 0 2).mpr (by decide)⟩,
    fun ⟨i, j, k, hij, hjk, hji, hik⟩ ↦ ⟨emb3 hij hjk, fun a b ↦ ?_⟩⟩
  have hjk' : α j < α k := hji.trans hik
  fin_cases a <;> fin_cases b <;> dsimp [emb3]
  exacts [iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_false (lt_asymm hji) (by decide),
    iff_of_true hik (by decide), iff_of_true hji (by decide),
    iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_true hjk' (by decide),
    iff_of_false (lt_asymm hik) (by decide), iff_of_false (lt_asymm hjk') (by decide),
    iff_of_false (lt_irrefl _) (lt_irrefl _)]

/-- `α` avoids `213` iff no `i < j < k` satisfy `α j < α i` and `α i < α k`. -/
theorem avoids_pat213_iff {n : ℕ} {α : CayleyPerm n} :
    α.Avoids Pattern.pat213 ↔ ∀ i j k : Fin n, i < j → j < k → ¬ (α j < α i ∧ α i < α k) := by
  rw [avoids_iff, contains_pat213_iff]
  exact ⟨fun h i j k hij hjk hp ↦ h ⟨i, j, k, hij, hjk, hp⟩,
    fun h ⟨i, j, k, hij, hjk, hp⟩ ↦ h i j k hij hjk hp⟩

/-- There is `1` Cayley permutation of length `1` (Fubini number `a₁ = 1`). -/
theorem card_cayleyPerm_one : Fintype.card (CayleyPerm 1) = 1 := by decide

/-- There are `3` Cayley permutations of length `2` (Fubini number `a₂ = 3`). -/
theorem card_cayleyPerm_two : Fintype.card (CayleyPerm 2) = 3 := by decide

/-- There are `13` Cayley permutations of length `3` (Fubini number `a₃ = 13`). -/
theorem card_cayleyPerm_three : Fintype.card (CayleyPerm 3) = 13 := by decide

end Patterns

end CayleyPerm

end Combinatorics
