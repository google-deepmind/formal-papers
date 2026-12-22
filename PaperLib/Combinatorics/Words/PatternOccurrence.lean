module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Standardization

/-!
# Word Pattern Occurrences, Exact-Letter Words, and Exact-Occurrence Families

Canonical carriers and foundational API for pattern occurrences and pattern avoidance in finite
words over linearly ordered alphabets, connecting word enumeration on finite letter sets with
exact-letter word decompositions and permutation pattern embeddings.

## Main declarations

- `List.isOrderIsomorphic_eq_iff`, `List.isOrderIsomorphic_iff_lt_and_eq`: equality preservation.
- `List.wordsOn`, `List.mem_wordsOn`, `List.card_wordsOn`, `List.wordsOn_univ`,
  `List.image_map_wordsOn`, `List.exactLetterWords`, `List.mem_exactLetterWords`,
  `List.exactLetterWords_eq_sdiff_biUnion`, `List.pairwiseDisjoint_exactLetterWords`,
  `List.biUnion_exactLetterWords_eq_wordsOn`, `List.mem_exactLetterWords_univ_fin_iff`,
  `List.card_exactLetterWords_univ_fin`: words on `A` and exact-letter words (`Fin n ↔ S_n`).
- `List.PatternOccEmbedding`, `List.patternOccFinset`, `List.patternOccCount`,
  `List.AvoidsWordPattern`, `List.patternSetOccCount`, `List.AvoidsWordPatternSet`,
  `List.patternOccCount_map_of_strictMono`, `List.patternOccCount_sublist_le`,
  `List.patternOccCount_extractSubword_le`, `List.avoidsWordPattern_toWord_iff_avoidsPattern`,
  `List.patternOccCount_toWord_eq_embeddingCount`, `List.eq_of_extractSubword_eq`:
  pattern occurrences, avoidance, subword reconstruction, and permutation bridge.
- `List.exactOccWords`, `List.exactOccSetWords`, `List.exactOccExactLetterWords`,
  `List.exactOccSetExactLetterWords`, `List.exactOccPerm`, `List.exactOccSetPerm`,
  `List.card_exactOccPerm_zero_eq_card_avoidsPattern`, `List.card_exactOccWords_eq_of_card_eq`,
  `List.card_exactOccExactLetterWords_eq_of_card_eq`,
  `List.card_exactOccWords_eq_sum_exactLetterWords`:
  exact-occurrence families, alphabet-size invariance, and exact-letter partition.

## References

* Toufik Mansour, Reza Rastegar, *Pattern occurrences in $k$-ary words revisited: a few new and
  old observations*, arXiv:2102.00443 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section OrderIsoHelpers

/-- For sequences into linear orders, order-isomorphism preserves and reflects pairwise equality. -/
theorem isOrderIsomorphic_eq_iff {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : ι → α} {b : ι → β} (h : IsOrderIsomorphic a b) (i j : ι) :
    a i = a j ↔ b i = b j := by
  have hlt := (isOrderIsomorphic_def a b).mp h
  constructor <;> intro hij
  · exact le_antisymm (not_lt.mp fun hji ↦ lt_irrefl (a i) (hij ▸ (hlt j i).mpr hji))
      (not_lt.mp fun hji ↦ lt_irrefl (a j) (hij ▸ (hlt i j).mpr hji))
  · exact le_antisymm (not_lt.mp fun hji ↦ lt_irrefl (b i) (hij ▸ (hlt j i).mp hji))
      (not_lt.mp fun hji ↦ lt_irrefl (b j) (hij ▸ (hlt i j).mp hji))

/-- On linear orders, `IsOrderIsomorphic a b` is equivalent to preserving both pairwise strict
inequality and pairwise equality. -/
theorem isOrderIsomorphic_iff_lt_and_eq {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : ι → α) (b : ι → β) :
    IsOrderIsomorphic a b ↔ (∀ i j, a i < a j ↔ b i < b j) ∧ (∀ i j, a i = a j ↔ b i = b j) :=
  ⟨fun h ↦ ⟨(isOrderIsomorphic_def a b).mp h, isOrderIsomorphic_eq_iff h⟩,
   fun ⟨hlt, _⟩ ↦ (isOrderIsomorphic_def a b).mpr hlt⟩

end OrderIsoHelpers

section WordsOnAndExactLetters

variable {α β : Type*}

section WordsOn

variable [DecidableEq α]

/-- The finite set of all words of exact length `n` whose letters all belong to `A : Finset α`. -/
def wordsOn (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => A.biUnion fun a ↦ (wordsOn A n).image (a :: ·)

lemma wordsOn_def (A : Finset α) (n : ℕ) : wordsOn A n = match n with
  | 0 => {[]} | m + 1 => A.biUnion fun a ↦ (wordsOn A m).image (a :: ·) := by cases n <;> rfl

@[simp, grind =] lemma wordsOn_zero (A : Finset α) : wordsOn A 0 = {[]} := rfl

@[simp, grind =] lemma wordsOn_succ (A : Finset α) (n : ℕ) :
    wordsOn A (n + 1) = A.biUnion fun a ↦ (wordsOn A n).image (a :: ·) := rfl

@[simp, grind =] theorem mem_wordsOn {A : Finset α} {n : ℕ} {w : List α} :
    w ∈ wordsOn A n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ A := by
  induction n generalizing w with
  | zero =>
    simp only [wordsOn_zero, Finset.mem_singleton, length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun x hx ↦ by cases h ▸ hx⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ n ih =>
    simp only [wordsOn_succ, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ha, u, ⟨hu, hua⟩, rfl⟩
      exact ⟨by simp [hu], fun x hx ↦ (mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (hua x)⟩
    · rintro ⟨hw, hmem⟩; cases w with
      | nil => simp at hw
      | cons a u =>
        exact ⟨a, hmem a mem_cons_self, u,
          ⟨by simpa using hw, fun x hx ↦ hmem x (mem_cons_of_mem a hx)⟩, rfl⟩

@[simp, grind =] theorem card_wordsOn (A : Finset α) (n : ℕ) : (wordsOn A n).card = A.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordsOn_succ, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ cons_injective, ih, Finset.sum_const,
        smul_eq_mul, pow_succ']
    · intro a _ b _ hab; change _root_.Disjoint _ _; rw [Finset.disjoint_left]
      rintro w ha hb; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hb; exact hab (cons.inj hv).1.symm

@[simp, grind =] theorem wordsOn_univ [Fintype α] (n : ℕ) :
    wordsOn (Finset.univ : Finset α) n = wordsOfLength α n := by ext w; simp [mem_wordsOfLength]

theorem wordsOn_mono {A B : Finset α} (hAB : A ⊆ B) (n : ℕ) : wordsOn A n ⊆ wordsOn B n := by
  intro w hw; rw [mem_wordsOn] at hw ⊢; exact ⟨hw.1, fun x hx ↦ hAB (hw.2 x hx)⟩

theorem wordsOn_inter (A B : Finset α) (n : ℕ) :
    wordsOn (A ∩ B) n = wordsOn A n ∩ wordsOn B n := by
  ext w; simp only [Finset.mem_inter, mem_wordsOn]
  exact ⟨fun ⟨hl, h⟩ ↦ ⟨⟨hl, fun x hx ↦ (h x hx).1⟩, ⟨hl, fun x hx ↦ (h x hx).2⟩⟩,
    fun ⟨⟨hl, hA⟩, ⟨_, hB⟩⟩ ↦ ⟨hl, fun x hx ↦ ⟨hA x hx, hB x hx⟩⟩⟩

@[simp, grind =] theorem wordsOn_empty_succ (n : ℕ) : wordsOn (∅ : Finset α) (n + 1) = ∅ := by simp

@[simp, grind =] theorem image_map_wordsOn [DecidableEq β] (f : α → β) (A : Finset α) (n : ℕ) :
    (wordsOn A n).image (List.map f) = wordsOn (A.image f) n := by
  ext w; simp only [Finset.mem_image, mem_wordsOn]
  constructor
  · rintro ⟨u, ⟨hu, hua⟩, rfl⟩; refine ⟨by simp [hu], fun y hy ↦ ?_⟩
    obtain ⟨x, hxu, rfl⟩ := mem_map.mp hy; exact ⟨x, hua x hxu, rfl⟩
  · rintro ⟨hw, hy⟩
    suffices h : ∀ l : List β, (∀ y ∈ l, ∃ x ∈ A, f x = y) →
        ∃ u : List α, u.length = l.length ∧ (∀ x ∈ u, x ∈ A) ∧ u.map f = l by
      obtain ⟨u, hlen, hua, hmap⟩ := h w hy; exact ⟨u, ⟨hlen.trans hw, hua⟩, hmap⟩
    intro l hl; induction l with
    | nil => exact ⟨[], rfl, (fun _ hx ↦ by cases hx), rfl⟩
    | cons y l ihl =>
      obtain ⟨x, hxA, hfx⟩ := hl y mem_cons_self
      obtain ⟨u, hlen, huA, hmap⟩ := ihl fun z hz ↦ hl z (mem_cons_of_mem y hz)
      exact ⟨x :: u, by simp [hlen], fun z hz ↦ (mem_cons.mp hz).elim (· ▸ hxA) (huA z),
        by simp [hfx, hmap]⟩

/-- The finite set of all length-`n` words over `A` using every letter of `A` (`w.toFinset = A`). -/
def exactLetterWords (A : Finset α) (n : ℕ) : Finset (List α) :=
  (wordsOn A n).filter fun w ↦ ∀ a ∈ A, a ∈ w

lemma exactLetterWords_def (A : Finset α) (n : ℕ) :
    exactLetterWords A n = (wordsOn A n).filter fun w ↦ ∀ a ∈ A, a ∈ w := rfl

@[simp, grind =] theorem mem_exactLetterWords {A : Finset α} {n : ℕ} {w : List α} :
    w ∈ exactLetterWords A n ↔ w.length = n ∧ w.toFinset = A := by
  simp only [exactLetterWords_def, Finset.mem_filter, mem_wordsOn, Finset.ext_iff, mem_toFinset]
  exact ⟨fun ⟨⟨hl, hsub⟩, hsup⟩ ↦ ⟨hl, fun a ↦ ⟨hsub a, hsup a⟩⟩,
    fun ⟨hl, heq⟩ ↦ ⟨⟨hl, fun a ha ↦ (heq a).mp ha⟩, fun a ha ↦ (heq a).mpr ha⟩⟩

/-- Every word in `exactLetterWords A n` is a word on `A` that avoids none of the letters in `A`. -/
theorem exactLetterWords_eq_sdiff_biUnion (A : Finset α) (n : ℕ) :
    exactLetterWords A n = wordsOn A n \ A.biUnion fun e ↦ wordsOn (A.erase e) n := by
  ext w; simp only [mem_exactLetterWords, Finset.mem_sdiff, mem_wordsOn, Finset.mem_biUnion,
    Finset.mem_erase, not_exists, not_and]
  constructor
  · rintro ⟨hl, hset⟩
    refine ⟨⟨hl, fun x hx ↦ hset ▸ mem_toFinset.mpr hx⟩, fun e heA _ hsub ↦ ?_⟩
    exact (hsub e (mem_toFinset.mp (hset.symm ▸ heA))).1 rfl
  · rintro ⟨⟨hl, hsub⟩, hnot⟩
    refine ⟨hl, Finset.ext fun a ↦ ⟨fun ha ↦ hsub a (mem_toFinset.mp ha), fun haA ↦ ?_⟩⟩
    by_contra ha_not
    exact hnot a haA hl (fun x hx ↦ ⟨fun heq ↦ ha_not (mem_toFinset.mpr (heq ▸ hx)), hsub x hx⟩)

theorem disjoint_exactLetterWords {B C : Finset α} (hBC : B ≠ C) (n : ℕ) :
    _root_.Disjoint (exactLetterWords B n) (exactLetterWords C n) := by
  rw [Finset.disjoint_left]; intro w hwB hwC; rw [mem_exactLetterWords] at hwB hwC
  exact hBC (hwB.2.symm.trans hwC.2)

theorem pairwiseDisjoint_exactLetterWords (A : Finset α) (n : ℕ) :
    (A.powerset : Set (Finset α)).PairwiseDisjoint fun I ↦ exactLetterWords (A \ I) n := by
  intro I hI J hJ hIJ; rw [Finset.mem_coe, Finset.mem_powerset] at hI hJ
  refine disjoint_exactLetterWords (fun heq ↦ hIJ ?_) n
  rw [← Finset.sdiff_sdiff_eq_self hI, ← Finset.sdiff_sdiff_eq_self hJ, heq]

/-- Partitioning `wordsOn A n` by missing letter sets `I ⊆ A` recovers `wordsOn A n`. -/
theorem biUnion_exactLetterWords_eq_wordsOn (A : Finset α) (n : ℕ) :
    (A.powerset.biUnion fun I ↦ exactLetterWords (A \ I) n) = wordsOn A n := by
  ext w; simp only [Finset.mem_biUnion, Finset.mem_powerset, mem_exactLetterWords, mem_wordsOn]
  constructor
  · rintro ⟨I, _, hl, hset⟩; exact ⟨hl, fun x hx ↦ Finset.sdiff_subset (hset ▸ mem_toFinset.mpr hx)⟩
  · rintro ⟨hl, hmem⟩
    refine ⟨A \ w.toFinset, Finset.sdiff_subset, hl, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self fun x hx ↦ hmem x (mem_toFinset.mp hx)]

private lemma toFinset_map_eq_image [DecidableEq β] (f : α → β) (u : List α) :
    (u.map f).toFinset = u.toFinset.image f := by ext y; simp

theorem image_map_exactLetterWords [DecidableEq β] {f : α → β} {A : Finset α}
    (hf : Set.InjOn f A) (n : ℕ) :
    (exactLetterWords A n).image (List.map f) = exactLetterWords (A.image f) n := by
  ext w; simp only [Finset.mem_image, mem_exactLetterWords]
  constructor
  · rintro ⟨u, ⟨hu, rfl⟩, rfl⟩; exact ⟨by simp [hu], toFinset_map_eq_image f u⟩
  · rintro ⟨hw, hset⟩
    have hmem : w ∈ wordsOn (A.image f) n :=
      mem_wordsOn.mpr ⟨hw, fun y hy ↦ hset ▸ mem_toFinset.mpr hy⟩
    rw [← image_map_wordsOn] at hmem; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
    rw [mem_wordsOn] at hu
    have himg_eq : u.toFinset.image f = A.image f := by rwa [← toFinset_map_eq_image]
    have hc1 := Finset.card_image_of_injOn (hf.mono fun x hx ↦ hu.2 x (mem_toFinset.mp hx))
    have hc2 := Finset.card_image_of_injOn hf; rw [himg_eq] at hc1
    exact ⟨u, ⟨hu.1, Finset.eq_of_subset_of_card_le (fun x hx ↦ hu.2 x (mem_toFinset.mp hx))
      (by omega)⟩, rfl⟩

end WordsOn

section PermExactLetters

theorem toWord_mem_exactLetterWords {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.toWord ∈ exactLetterWords (Finset.univ : Finset (Fin n)) n := by
  rw [mem_exactLetterWords]
  exact ⟨Equiv.Perm.length_toWord ω, Finset.eq_univ_iff_forall.mpr fun x ↦
    mem_toFinset.mpr (Equiv.Perm.mem_toWord ω x)⟩

/-- A word `w : List (Fin n)` lies in `exactLetterWords Finset.univ n` iff it is `ω.toWord`. -/
theorem mem_exactLetterWords_univ_fin_iff {n : ℕ} {w : List (Fin n)} :
    w ∈ exactLetterWords (Finset.univ : Finset (Fin n)) n ↔
      ∃ ω : Equiv.Perm (Fin n), ω.toWord = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨ω, hω⟩ ↦ hω ▸ toWord_mem_exactLetterWords ω⟩
  rw [mem_exactLetterWords] at hw
  let g : Fin n → Fin n := fun i ↦ w.get (i.cast hw.1.symm)
  have hsurj : Function.Surjective g := fun x ↦ by
    obtain ⟨i, rfl⟩ := mem_iff_get.mp (mem_toFinset.mp (hw.2.symm ▸ Finset.mem_univ x))
    exact ⟨i.cast hw.1, by simp [g]⟩
  refine ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
    ext_getElem (by simp [hw.1]) fun i hi1 _ ↦ ?_⟩
  rw [Equiv.Perm.getElem_toWord]; simp [g]

/-- Exact-letter words of length `n` over `Fin n` have cardinality `n!`. -/
@[simp] theorem card_exactLetterWords_univ_fin (n : ℕ) :
    (exactLetterWords (Finset.univ : Finset (Fin n)) n).card = n.factorial := by
  have himg : (Finset.univ : Finset (Equiv.Perm (Fin n))).image Equiv.Perm.toWord =
      exactLetterWords (Finset.univ : Finset (Fin n)) n := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_exactLetterWords_univ_fin_iff]
  rw [← himg, Finset.card_image_of_injective _ Equiv.Perm.toWord_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

end PermExactLetters

end WordsOnAndExactLetters

section WordPatternOccurrences

/-- A pattern occurrence embedding of `v : List α` into `w : List β` is a strictly increasing map
on positions `Fin v.length ↪o Fin w.length` preserving pairwise strict-order comparisons. -/
structure PatternOccEmbedding {α β : Type*} [LT α] [LT β] (v : List α) (w : List β) where
  /-- The strictly increasing map of positions from `Fin v.length` to `Fin w.length`. -/
  toOrderEmbedding : Fin v.length ↪o Fin w.length
  /-- Preservation of pairwise strict-order comparisons on letters. -/
  orderIso_values : IsOrderIsomorphic (fun i ↦ w.get (toOrderEmbedding i)) v.get

namespace PatternOccEmbedding

variable {α β γ : Type*} [LT α] [LT β] [LT γ] {u : List α} {v : List β} {w : List γ}

/-- Coercion of a `PatternOccEmbedding u v` to a function `Fin u.length → Fin v.length`. -/
instance instFunLike : FunLike (PatternOccEmbedding u v) (Fin u.length) (Fin v.length) where
  coe f := f.toOrderEmbedding
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toOrderEmbedding (f : PatternOccEmbedding u v) : ⇑f.toOrderEmbedding = ⇑f := rfl

@[ext] theorem ext {f g : PatternOccEmbedding u v} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- Computable `DecidableEq` instance on `PatternOccEmbedding u v`. -/
instance instDecidableEq : DecidableEq (PatternOccEmbedding u v) := fun f g ↦
  decidable_of_iff (∀ i, f i = g i) ⟨ext, fun h i ↦ congrArg (· i) h⟩

theorem strictMono (f : PatternOccEmbedding u v) : StrictMono f := f.toOrderEmbedding.strictMono

theorem injective (f : PatternOccEmbedding u v) : Function.Injective f :=
  f.toOrderEmbedding.injective

theorem get_apply_lt_iff (f : PatternOccEmbedding u v) (i j : Fin u.length) :
    v.get (f i) < v.get (f j) ↔ u.get i < u.get j := f.orderIso_values i j

/-- The identity pattern occurrence embedding of a word into itself. -/
def refl (w : List α) : PatternOccEmbedding w w where
  toOrderEmbedding := (OrderIso.refl (Fin w.length)).toOrderEmbedding
  orderIso_values _ _ := Iff.rfl

@[simp, grind =] theorem refl_apply (w : List α) (i : Fin w.length) : refl w i = i := rfl

/-- Composition of pattern occurrence embeddings. -/
def trans (f : PatternOccEmbedding u v) (g : PatternOccEmbedding v w) :
    PatternOccEmbedding u w where
  toOrderEmbedding := f.toOrderEmbedding.trans g.toOrderEmbedding
  orderIso_values i j := (g.orderIso_values (f i) (f j)).trans (f.orderIso_values i j)

@[simp, grind =] theorem trans_apply (f : PatternOccEmbedding u v) (g : PatternOccEmbedding v w)
    (i : Fin u.length) : (f.trans g) i = g (f i) := rfl

/-- The image finset of positions in `Fin v.length` hit by a pattern occurrence embedding. -/
def img (f : PatternOccEmbedding u v) : Finset (Fin v.length) :=
  Finset.univ.map f.toOrderEmbedding.toEmbedding

@[simp, grind =] theorem mem_img {f : PatternOccEmbedding u v} {x : Fin v.length} :
    x ∈ f.img ↔ ∃ i, f i = x := by simp [img]

@[simp, grind =] theorem card_img (f : PatternOccEmbedding u v) : f.img.card = u.length := by
  simp [img]

theorem toOrderEmbedding_eq_orderEmbOfFin (f : PatternOccEmbedding u v) :
    f.toOrderEmbedding = f.img.orderEmbOfFin f.card_img :=
  Finset.orderEmbOfFin_unique' f.card_img fun i ↦ mem_img.mpr ⟨i, rfl⟩

/-- Two pattern occurrence embeddings of `u` into `v` with equal images are equal. -/
theorem eq_of_img_eq {f g : PatternOccEmbedding u v} (h : f.img = g.img) : f = g := by
  have hord : f.toOrderEmbedding = g.toOrderEmbedding := by
    rw [f.toOrderEmbedding_eq_orderEmbOfFin, g.toOrderEmbedding_eq_orderEmbOfFin]
    ext i; simp [h]
  exact ext fun i ↦ congrArg (fun e : Fin u.length ↪o Fin v.length ↦ e i) hord

theorem img_injective (u : List α) (v : List β) :
    Function.Injective (@PatternOccEmbedding.img α β _ _ u v) := fun _ _ h ↦ eq_of_img_eq h

end PatternOccEmbedding

section PatternOccFinsetAndCount

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β]

/-- Computable finset of all pattern occurrence embeddings of `v` into `w`. -/
def patternOccFinset (v : List α) (w : List β) : Finset (PatternOccEmbedding v w) :=
  let P : {S // S ∈ Finset.powersetCard v.length (Finset.univ : Finset (Fin w.length))} → Prop :=
    fun S ↦ ∀ i j : Fin v.length,
      w.get (PatternPerm.enumFinset S.val (i.cast (Finset.mem_powersetCard.mp S.property).2.symm)) <
        w.get (PatternPerm.enumFinset S.val (j.cast
            (Finset.mem_powersetCard.mp S.property).2.symm)) ↔
      v.get i < v.get j
  ((Finset.powersetCard v.length (Finset.univ : Finset (Fin w.length))).attach.filter P).attach.map
    ⟨fun S ↦
      { toOrderEmbedding :=
          (Fin.castOrderIso (Finset.mem_powersetCard.mp
              S.val.property).2.symm).toOrderEmbedding.trans
            (PatternPerm.enumFinset S.val.val)
        orderIso_values := by have hP : P S.val := (Finset.mem_filter.mp S.property).2; exact hP },
      fun S₁ S₂ h ↦ Subtype.ext <| Subtype.ext <| by
        have himg : ∀ (T : Finset (Fin w.length)) (hT : T.card = v.length),
            Finset.univ.map ((Fin.castOrderIso hT.symm).toOrderEmbedding.trans
              (PatternPerm.enumFinset T)).toEmbedding = T := fun T hT ↦ by
          ext x; rw [Finset.mem_map]
          change (∃ i : Fin v.length,
            i ∈ Finset.univ ∧ PatternPerm.enumFinset T (i.cast hT.symm) = x) ↔ x ∈ T
          constructor
          · rintro ⟨i, _, rfl⟩; exact PatternPerm.enumFinset_mem T _
          · intro hx
            rcases Finset.mem_map.mp ((PatternPerm.map_univ_enumFinset T).symm ▸ hx) with
              ⟨k, _, rfl⟩
            exact ⟨k.cast hT, Finset.mem_univ _, by simp⟩
        rw [← himg S₁.val.val (Finset.mem_powersetCard.mp S₁.val.property).2,
            ← himg S₂.val.val (Finset.mem_powersetCard.mp S₂.val.property).2]
        exact congrArg PatternOccEmbedding.img h⟩

@[simp] theorem mem_patternOccFinset (v : List α) (w : List β) (f : PatternOccEmbedding v w) :
    f ∈ patternOccFinset v w := by
  dsimp only [patternOccFinset]
  have hmem : f.img ∈ Finset.powersetCard v.length (Finset.univ : Finset (Fin w.length)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_img⟩
  have hcast : ∀ i : Fin v.length,
      PatternPerm.enumFinset f.img (i.cast (Finset.mem_powersetCard.mp hmem).2.symm) = f i :=
    fun i ↦ by
      have hord : f.toOrderEmbedding =
          (Fin.castOrderIso f.card_img.symm).toOrderEmbedding.trans
            (PatternPerm.enumFinset f.img) := by
        rw [f.toOrderEmbedding_eq_orderEmbOfFin, PatternPerm.enumFinset_eq_orderEmbOfFin]
        ext k; simp [Finset.orderEmbOfFin_apply]
      exact (congrArg (fun e : Fin v.length ↪o Fin w.length ↦ e i) hord).symm
  refine Finset.mem_map.mpr ⟨⟨⟨f.img, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
    fun i j ↦ ?_⟩⟩, Finset.mem_attach _ _, PatternOccEmbedding.ext hcast⟩
  rw [hcast i, hcast j]; exact f.get_apply_lt_iff i j

/-- Computable `Fintype` instance on `PatternOccEmbedding v w`. -/
instance instFintypePatternOccEmbedding (v : List α) (w : List β) :
    Fintype (PatternOccEmbedding v w) where
  elems := patternOccFinset v w
  complete := mem_patternOccFinset v w

/-- The number of order-isomorphic pattern occurrences of `v` in `w`. -/
def patternOccCount (v : List α) (w : List β) : ℕ := (patternOccFinset v w).card

theorem patternOccCount_def (v : List α) (w : List β) :
    patternOccCount v w = (patternOccFinset v w).card := rfl

theorem patternOccCount_eq_card_fintype (v : List α) (w : List β) :
    patternOccCount v w = Fintype.card (PatternOccEmbedding v w) := rfl

theorem patternOccCount_pos_iff (v : List α) (w : List β) :
    0 < patternOccCount v w ↔ Nonempty (PatternOccEmbedding v w) := by
  rw [patternOccCount_eq_card_fintype, Fintype.card_pos_iff]

/-- A word `w` avoids the pattern `v` when `v` has zero pattern occurrences in `w`. -/
def AvoidsWordPattern (v : List α) (w : List β) : Prop := patternOccCount v w = 0

theorem avoidsWordPattern_def (v : List α) (w : List β) :
    AvoidsWordPattern v w ↔ patternOccCount v w = 0 := Iff.rfl

theorem avoidsWordPattern_iff_isEmpty (v : List α) (w : List β) :
    AvoidsWordPattern v w ↔ IsEmpty (PatternOccEmbedding v w) := by
  rw [avoidsWordPattern_def, patternOccCount_eq_card_fintype, Fintype.card_eq_zero_iff]

theorem avoidsWordPattern_iff_forall (v : List α) (w : List β) :
    AvoidsWordPattern v w ↔
      ∀ f : Fin v.length ↪o Fin w.length, ¬ IsOrderIsomorphic (fun i ↦ w.get (f i)) v.get := by
  rw [avoidsWordPattern_iff_isEmpty, ← not_nonempty_iff]
  exact ⟨fun h f hiso ↦ h ⟨⟨f, hiso⟩⟩, fun h ⟨⟨f, hiso⟩⟩ ↦ h f hiso⟩

/-- Computable `Decidable` instance for `AvoidsWordPattern v w`. -/
instance instDecidableAvoidsWordPattern (v : List α) (w : List β) :
    Decidable (AvoidsWordPattern v w) := inferInstanceAs (Decidable (patternOccCount v w = 0))

/-- The total number of pattern occurrences in `w` summed over a finite pattern set `P`. -/
def patternSetOccCount (P : Finset (List α)) (w : List β) : ℕ := ∑ v ∈ P, patternOccCount v w

theorem patternSetOccCount_def (P : Finset (List α)) (w : List β) :
    patternSetOccCount P w = ∑ v ∈ P, patternOccCount v w := rfl

@[simp, grind =] theorem patternSetOccCount_singleton (v : List α) (w : List β) :
    patternSetOccCount {v} w = patternOccCount v w := by simp [patternSetOccCount_def]

/-- A word `w` avoids a finite pattern set `P` when it avoids every `v ∈ P`. -/
def AvoidsWordPatternSet (P : Finset (List α)) (w : List β) : Prop :=
  ∀ v ∈ P, AvoidsWordPattern v w

theorem avoidsWordPatternSet_def (P : Finset (List α)) (w : List β) :
    AvoidsWordPatternSet P w ↔ ∀ v ∈ P, AvoidsWordPattern v w := Iff.rfl

@[simp, grind =] theorem avoidsWordPatternSet_singleton (v : List α) (w : List β) :
    AvoidsWordPatternSet {v} w ↔ AvoidsWordPattern v w := by simp [avoidsWordPatternSet_def]

/-- Computable `Decidable` instance for `AvoidsWordPatternSet P w`. -/
instance instDecidableAvoidsWordPatternSet (P : Finset (List α)) (w : List β) :
    Decidable (AvoidsWordPatternSet P w) :=
  inferInstanceAs (Decidable (∀ v ∈ P, AvoidsWordPattern v w))

theorem patternSetOccCount_eq_zero_iff (P : Finset (List α)) (w : List β) :
    patternSetOccCount P w = 0 ↔ AvoidsWordPatternSet P w := by
  rw [patternSetOccCount_def, Finset.sum_eq_zero_iff, avoidsWordPatternSet_def]; rfl

theorem patternOccCount_eq_zero_of_length_lt {v : List α} {w : List β} (h : w.length < v.length) :
    patternOccCount v w = 0 := by
  rw [← avoidsWordPattern_def, avoidsWordPattern_iff_isEmpty]
  exact ⟨fun e ↦ not_le_of_gt h (by simpa using Fintype.card_le_of_injective e e.injective)⟩

/-- Mapping a word by a strictly monotone function preserves `patternOccCount`. -/
theorem patternOccCount_map_of_strictMono [LinearOrder γ] {f : β → γ} (hf : StrictMono f)
    (v : List α) (w : List β) :
    patternOccCount v (w.map f) = patternOccCount v w := by
  let c : Fin (w.map f).length ≃o Fin w.length := Fin.castOrderIso (w.length_map f)
  have hget : ∀ j : Fin (w.map f).length, (w.map f).get j = f (w.get (c j)) :=
    fun j ↦ by simp [c]
  let e : PatternOccEmbedding v (w.map f) ≃ PatternOccEmbedding v w :=
    { toFun := fun g ↦
        { toOrderEmbedding := g.toOrderEmbedding.trans c.toOrderEmbedding
          orderIso_values := fun i j ↦ by
            have hg := g.get_apply_lt_iff i j; rwa [hget (g i), hget (g j), hf.lt_iff_lt] at hg }
      invFun := fun g ↦
        { toOrderEmbedding := g.toOrderEmbedding.trans c.symm.toOrderEmbedding
          orderIso_values := fun i j ↦ by
            change (w.map f).get (c.symm (g i)) < (w.map f).get (c.symm (g j)) ↔
              v.get i < v.get j
            rw [hget (c.symm (g i)), hget (c.symm (g j)), c.apply_symm_apply,
              c.apply_symm_apply, hf.lt_iff_lt]
            exact g.get_apply_lt_iff i j }
      left_inv := fun g ↦ PatternOccEmbedding.ext fun i ↦ c.symm_apply_apply (g i)
      right_inv := fun g ↦ PatternOccEmbedding.ext fun i ↦ c.apply_symm_apply (g i) }
  rw [patternOccCount_eq_card_fintype, patternOccCount_eq_card_fintype]; exact Fintype.card_congr e

/-- Mapping the pattern by a strictly monotone function preserves `patternOccCount`. -/
theorem patternOccCount_map_left_of_strictMono [LinearOrder γ] {f : α → γ} (hf : StrictMono f)
    (v : List α) (w : List β) :
    patternOccCount (v.map f) w = patternOccCount v w := by
  let c : Fin (v.map f).length ≃o Fin v.length := Fin.castOrderIso (v.length_map f)
  have hget : ∀ i : Fin (v.map f).length, (v.map f).get i = f (v.get (c i)) :=
    fun i ↦ by simp [c]
  let e : PatternOccEmbedding (v.map f) w ≃ PatternOccEmbedding v w :=
    { toFun := fun g ↦
        { toOrderEmbedding := c.symm.toOrderEmbedding.trans g.toOrderEmbedding
          orderIso_values := fun i j ↦ by
            have hg := g.get_apply_lt_iff (c.symm i) (c.symm j)
            rwa [hget (c.symm i), hget (c.symm j), c.apply_symm_apply, c.apply_symm_apply,
              hf.lt_iff_lt] at hg }
      invFun := fun g ↦
        { toOrderEmbedding := c.toOrderEmbedding.trans g.toOrderEmbedding
          orderIso_values := fun i j ↦ by
            rw [hget i, hget j, hf.lt_iff_lt]; exact g.get_apply_lt_iff (c i) (c j) }
      left_inv := fun g ↦ PatternOccEmbedding.ext fun i ↦ by
        change g (c.symm (c i)) = g i; rw [c.symm_apply_apply]
      right_inv := fun g ↦ PatternOccEmbedding.ext fun i ↦ by
        change g (c (c.symm i)) = g i; rw [c.apply_symm_apply] }
  rw [patternOccCount_eq_card_fintype, patternOccCount_eq_card_fintype]; exact Fintype.card_congr e

/-- Occurrence counts are monotone along scattered sublists `u <+ w`. -/
theorem patternOccCount_sublist_le {v : List α} {u w : List β} (h : u <+ w) :
    patternOccCount v u ≤ patternOccCount v w := by
  obtain ⟨emb, heq⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  let lift : PatternOccEmbedding v u → PatternOccEmbedding v w := fun g ↦
    { toOrderEmbedding := g.toOrderEmbedding.trans emb
      orderIso_values := fun i j ↦ by
        change w.get (emb (g i)) < w.get (emb (g j)) ↔ v.get i < v.get j
        rw [← heq (g i), ← heq (g j)]; exact g.get_apply_lt_iff i j }
  have hlift : Function.Injective lift := fun g₁ g₂ hg ↦ PatternOccEmbedding.ext fun i ↦
    emb.injective (congrArg (fun f : PatternOccEmbedding v w ↦ f i) hg)
  rw [patternOccCount_eq_card_fintype, patternOccCount_eq_card_fintype]
  exact Fintype.card_le_of_injective lift hlift

/-- Extracting a subword at `I : Finset (Fin w.length)` never increases `patternOccCount`. -/
theorem patternOccCount_extractSubword_le (v : List α) (w : List β) (I : Finset (Fin w.length)) :
    patternOccCount v (w.extractSubword I) ≤ patternOccCount v w :=
  patternOccCount_sublist_le (extractSubword_sublist w I)

theorem AvoidsWordPattern.sublist {v : List α} {u w : List β} (hw : AvoidsWordPattern v w)
    (huw : u <+ w) : AvoidsWordPattern v u :=
  Nat.eq_zero_of_le_zero ((patternOccCount_sublist_le huw).trans hw.le)

theorem AvoidsWordPattern.extractSubword {v : List α} {w : List β} (hw : AvoidsWordPattern v w)
    (I : Finset (Fin w.length)) : AvoidsWordPattern v (w.extractSubword I) :=
  hw.sublist (extractSubword_sublist w I)

end PatternOccFinsetAndCount

section PermBridge

private def permOccEmbeddingEquiv {n : ℕ} (π : PatternPerm) (ω : Equiv.Perm (Fin n)) :
    PatternOccEmbedding π.perm.toWord ω.toWord ≃
      {e : Fin π.size ↪o Fin n // IsOrderIsomorphic (fun i ↦ ω (e i)) π.perm} :=
  let c₁ : Fin π.perm.toWord.length ≃o Fin π.size :=
    Fin.castOrderIso (Equiv.Perm.length_toWord π.perm)
  let c₂ : Fin ω.toWord.length ≃o Fin n := Fin.castOrderIso (Equiv.Perm.length_toWord ω)
  have hπ : ∀ i : Fin π.perm.toWord.length, π.perm.toWord.get i = π.perm (c₁ i) := fun i ↦ by
    rw [List.get_eq_getElem, Equiv.Perm.getElem_toWord]; rfl
  have hω : ∀ j : Fin ω.toWord.length, ω.toWord.get j = ω (c₂ j) := fun j ↦ by
    rw [List.get_eq_getElem, Equiv.Perm.getElem_toWord]; rfl
  { toFun := fun g ↦
      ⟨c₁.symm.toOrderEmbedding.trans (g.toOrderEmbedding.trans c₂.toOrderEmbedding),
        fun i j ↦ by
          have hg := g.get_apply_lt_iff (c₁.symm i) (c₁.symm j)
          rwa [hω, hω, hπ, hπ, c₁.apply_symm_apply, c₁.apply_symm_apply] at hg⟩
    invFun := fun e ↦
      { toOrderEmbedding := c₁.toOrderEmbedding.trans (e.val.trans c₂.symm.toOrderEmbedding)
        orderIso_values := fun i j ↦ by
          change ω.toWord.get (c₂.symm (e.val (c₁ i))) < ω.toWord.get (c₂.symm (e.val (c₁ j))) ↔
            π.perm.toWord.get i < π.perm.toWord.get j
          rw [hω, hω, c₂.apply_symm_apply, c₂.apply_symm_apply, hπ, hπ]
          exact e.property (c₁ i) (c₁ j) }
    left_inv := fun g ↦ PatternOccEmbedding.ext fun i ↦ by
      change c₂.symm (c₂ (g (c₁.symm (c₁ i)))) = g i
      rw [c₁.symm_apply_apply, c₂.symm_apply_apply]
    right_inv := fun e ↦ Subtype.ext <| RelEmbedding.ext fun i ↦ by
      change c₂ (c₂.symm (e.val (c₁ (c₁.symm i)))) = e.val i
      rw [c₁.apply_symm_apply, c₂.apply_symm_apply] }

/-- Word-level pattern avoidance on `ω.toWord` agrees with permutation pattern avoidance. -/
theorem avoidsWordPattern_toWord_iff_avoidsPattern {n : ℕ} (π : PatternPerm)
    (ω : Equiv.Perm (Fin n)) :
    AvoidsWordPattern π.perm.toWord ω.toWord ↔ ω.AvoidsPattern π := by
  rw [avoidsWordPattern_iff_isEmpty, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding, ← not_nonempty_iff]
  refine ⟨fun h ⟨e, hiso⟩ ↦ h ⟨(permOccEmbeddingEquiv π ω).symm ⟨e, hiso⟩⟩, fun h ⟨g⟩ ↦ ?_⟩
  obtain ⟨e, hiso⟩ := permOccEmbeddingEquiv π ω g; exact h ⟨e, hiso⟩

/-- For positive `n`, `patternOccCount π.perm.toWord ω.toWord` equals `embeddingCount`. -/
theorem patternOccCount_toWord_eq_embeddingCount {n : ℕ} (hn : 0 < n) (π : PatternPerm)
    (ω : Equiv.Perm (Fin n)) :
    patternOccCount π.perm.toWord ω.toWord =
      PatternPerm.embeddingCount π (PatternPerm.ofPerm hn ω) := by
  let e₂ : {e : Fin π.size ↪o Fin n // IsOrderIsomorphic (fun i ↦ ω (e i)) π.perm} ≃
      PatternEmbedding π (PatternPerm.ofPerm hn ω) :=
    ⟨fun ⟨e, hiso⟩ ↦ ⟨e, hiso⟩, fun f ↦ ⟨f.toOrderEmbedding, f.orderIso_values⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [patternOccCount_eq_card_fintype, PatternPerm.embeddingCount_eq_card]
  exact Fintype.card_congr ((permOccEmbeddingEquiv π ω).trans e₂)

end PermBridge

end WordPatternOccurrences

section ExtractSubwordHelpers

variable {β : Type*}

private lemma get_extractSubword_cast {n : ℕ} {w : List β} (hw : w.length = n)
    (T : Finset (Fin n)) (k : Fin T.card) :
    (w.extractSubword (T.map (Fin.castOrderIso hw.symm).toEmbedding)).get
        (k.cast ((length_extractSubword _ _).trans (Finset.card_map _)).symm) =
      w.get ((T.orderEmbOfFin rfl k).cast hw.symm) := by
  rw [get_extractSubword]; congr 1
  let T' := T.map (Fin.castOrderIso hw.symm).toEmbedding
  have huniq : T'.orderEmbOfFin (Finset.card_map _) =
      (T.orderEmbOfFin rfl).trans (Fin.castOrderIso hw.symm).toOrderEmbedding :=
    (Finset.orderEmbOfFin_unique' (Finset.card_map _) fun j ↦
      Finset.mem_map.mpr ⟨T.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem T rfl j, rfl⟩).symm
  have hcast : T'.orderEmbOfFin rfl ((k.cast ((length_extractSubword _ _).trans
        (Finset.card_map _)).symm).cast (length_extractSubword w T')) =
      T'.orderEmbOfFin (Finset.card_map _) k := by simp [Finset.orderEmbOfFin_apply]
  rw [hcast, huniq]; rfl

private lemma getElem_eq_of_extractSubword_eq {n : ℕ} {w₁ w₂ : List β}
    (hw₁ : w₁.length = n) (hw₂ : w₂.length = n) (T : Finset (Fin n))
    (hext : w₁.extractSubword (T.map (Fin.castOrderIso hw₁.symm).toEmbedding) =
      w₂.extractSubword (T.map (Fin.castOrderIso hw₂.symm).toEmbedding))
    {p : ℕ} (hp : p < n) (hpT : (⟨p, hp⟩ : Fin n) ∈ T) :
    w₁[p]'(hw₁ ▸ hp) = w₂[p]'(hw₂ ▸ hp) := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ T rfl).symm ▸ hpT)
  have hlt1 : k.val <
      (w₁.extractSubword (T.map (Fin.castOrderIso hw₁.symm).toEmbedding)).length := by
    rw [length_extractSubword, Finset.card_map]; exact k.isLt
  have hlt2 : k.val <
      (w₂.extractSubword (T.map (Fin.castOrderIso hw₂.symm).toEmbedding)).length := by
    rw [length_extractSubword, Finset.card_map]; exact k.isLt
  have hg := congrArg (fun l : List β ↦ l[k.val]?) hext
  rw [getElem?_eq_getElem hlt1, getElem?_eq_getElem hlt2, Option.some.injEq] at hg
  have g1 := get_extractSubword_cast hw₁ T k
  have g2 := get_extractSubword_cast hw₂ T k
  rw [List.get_eq_getElem, List.get_eq_getElem] at g1 g2
  have hkp : (T.orderEmbOfFin rfl k).val = p := congrArg Fin.val hk
  simp only [Fin.val_cast, hkp] at g1 g2
  exact g1.symm.trans (hg.trans g2)

private lemma compl_map_castOrderIso {n m : ℕ} (h : n = m) (S : Finset (Fin n)) :
    (S.map (Fin.castOrderIso h).toEmbedding)ᶜ = Sᶜ.map (Fin.castOrderIso h).toEmbedding := by
  subst h; ext x; simp

/-- Two words of the same length `n` whose extracted subwords agree on a subset of positions
`S : Finset (Fin n)` and on its complement are equal. -/
theorem eq_of_extractSubword_eq {n : ℕ} {w₁ w₂ : List β}
    (hw₁ : w₁.length = n) (hw₂ : w₂.length = n) (S : Finset (Fin n))
    (h1 : w₁.extractSubword (S.map (Fin.castOrderIso hw₁.symm).toEmbedding) =
      w₂.extractSubword (S.map (Fin.castOrderIso hw₂.symm).toEmbedding))
    (h2 : w₁.extractSubword (S.map (Fin.castOrderIso hw₁.symm).toEmbedding)ᶜ =
      w₂.extractSubword (S.map (Fin.castOrderIso hw₂.symm).toEmbedding)ᶜ) :
    w₁ = w₂ := by
  refine List.ext_getElem (hw₁.trans hw₂.symm) fun p hp₁ _ ↦ ?_
  have hp : p < n := hw₁ ▸ hp₁
  by_cases hpS : (⟨p, hp⟩ : Fin n) ∈ S
  · exact getElem_eq_of_extractSubword_eq hw₁ hw₂ S h1 hp hpS
  · rw [compl_map_castOrderIso, compl_map_castOrderIso] at h2
    exact getElem_eq_of_extractSubword_eq hw₁ hw₂ Sᶜ h2 hp (Finset.mem_compl.mpr hpS)

end ExtractSubwordHelpers

section ExactOccurrenceEnumeration

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β]

/-- Words of length `n` over `A : Finset β` with exact occurrence count `r` of `v`. -/
def exactOccWords (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) : Finset (List β) :=
  (wordsOn A n).filter fun w ↦ patternOccCount v w = r

lemma exactOccWords_def (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    exactOccWords v r A n = (wordsOn A n).filter fun w ↦ patternOccCount v w = r := rfl

@[simp, grind =] theorem mem_exactOccWords {v : List α} {r : ℕ} {A : Finset β} {n : ℕ}
    {w : List β} : w ∈ exactOccWords v r A n ↔ w ∈ wordsOn A n ∧ patternOccCount v w = r := by
  simp [exactOccWords_def]

/-- Words of length `n` over `A : Finset β` with exact total occurrence count `r` across `P`. -/
def exactOccSetWords (P : Finset (List α)) (r : ℕ) (A : Finset β) (n : ℕ) : Finset (List β) :=
  (wordsOn A n).filter fun w ↦ patternSetOccCount P w = r

lemma exactOccSetWords_def (P : Finset (List α)) (r : ℕ) (A : Finset β) (n : ℕ) :
    exactOccSetWords P r A n = (wordsOn A n).filter fun w ↦ patternSetOccCount P w = r := rfl

@[simp, grind =] theorem mem_exactOccSetWords {P : Finset (List α)} {r : ℕ} {A : Finset β}
    {n : ℕ} {w : List β} :
    w ∈ exactOccSetWords P r A n ↔ w ∈ wordsOn A n ∧ patternSetOccCount P w = r := by
  simp [exactOccSetWords_def]

@[simp, grind =] theorem exactOccSetWords_singleton (v : List α) (r : ℕ) (A : Finset β)
    (n : ℕ) : exactOccSetWords {v} r A n = exactOccWords v r A n := by ext w; simp

/-- Exact-letter words of length `n` over `A : Finset β` with exact occurrence count `r` of `v`. -/
def exactOccExactLetterWords (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) : Finset (List β) :=
  (exactLetterWords A n).filter fun w ↦ patternOccCount v w = r

lemma exactOccExactLetterWords_def (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    exactOccExactLetterWords v r A n =
      (exactLetterWords A n).filter fun w ↦ patternOccCount v w = r := rfl

@[simp, grind =] theorem mem_exactOccExactLetterWords {v : List α} {r : ℕ} {A : Finset β}
    {n : ℕ} {w : List β} : w ∈ exactOccExactLetterWords v r A n ↔
      w ∈ exactLetterWords A n ∧ patternOccCount v w = r := by simp [exactOccExactLetterWords_def]

/-- Exact-letter words of length `n` over `A` with exact total occurrence count `r` across `P`. -/
def exactOccSetExactLetterWords (P : Finset (List α)) (r : ℕ) (A : Finset β) (n : ℕ) :
    Finset (List β) := (exactLetterWords A n).filter fun w ↦ patternSetOccCount P w = r

lemma exactOccSetExactLetterWords_def (P : Finset (List α)) (r : ℕ) (A : Finset β) (n : ℕ) :
    exactOccSetExactLetterWords P r A n =
      (exactLetterWords A n).filter fun w ↦ patternSetOccCount P w = r := rfl

@[simp, grind =] theorem mem_exactOccSetExactLetterWords {P : Finset (List α)} {r : ℕ}
    {A : Finset β} {n : ℕ} {w : List β} : w ∈ exactOccSetExactLetterWords P r A n ↔
      w ∈ exactLetterWords A n ∧ patternSetOccCount P w = r := by
  simp [exactOccSetExactLetterWords_def]

@[simp, grind =] theorem exactOccSetExactLetterWords_singleton (v : List α) (r : ℕ) (A : Finset β)
    (n : ℕ) : exactOccSetExactLetterWords {v} r A n = exactOccExactLetterWords v r A n := by
  ext w; simp

/-- Permutations in `Equiv.Perm (Fin n)` with exact occurrence count `r` of `v`. -/
def exactOccPerm (v : List α) (r n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ω ↦ patternOccCount v ω.toWord = r

lemma exactOccPerm_def (v : List α) (r n : ℕ) : exactOccPerm v r n =
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ω ↦ patternOccCount v ω.toWord = r := rfl

@[simp, grind =] theorem mem_exactOccPerm {v : List α} {r n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ exactOccPerm v r n ↔ patternOccCount v ω.toWord = r := by simp [exactOccPerm_def]

/-- Permutations in `Equiv.Perm (Fin n)` with exact total occurrence count `r` across `P`. -/
def exactOccSetPerm (P : Finset (List α)) (r n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ω ↦ patternSetOccCount P ω.toWord = r

lemma exactOccSetPerm_def (P : Finset (List α)) (r n : ℕ) : exactOccSetPerm P r n =
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      fun ω ↦ patternSetOccCount P ω.toWord = r := rfl

@[simp, grind =] theorem mem_exactOccSetPerm {P : Finset (List α)} {r n : ℕ}
    {ω : Equiv.Perm (Fin n)} :
    ω ∈ exactOccSetPerm P r n ↔ patternSetOccCount P ω.toWord = r := by simp [exactOccSetPerm_def]

@[simp, grind =] theorem exactOccSetPerm_singleton (v : List α) (r n : ℕ) :
    exactOccSetPerm {v} r n = exactOccPerm v r n := by ext ω; simp

theorem card_exactOccPerm_zero_eq_card_avoidsPattern (π : PatternPerm) (n : ℕ) :
    (exactOccPerm π.perm.toWord 0 n).card =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern π).card := by
  congr 1; ext ω; simp only [mem_exactOccPerm, Finset.mem_filter, Finset.mem_univ, true_and,
    ← avoidsWordPattern_def, avoidsWordPattern_toWord_iff_avoidsPattern]

private theorem patternSetOccCount_map_of_strictMono [LinearOrder γ] {f : β → γ}
    (hf : StrictMono f) (P : Finset (List α)) (w : List β) :
    patternSetOccCount P (w.map f) = patternSetOccCount P w :=
  Finset.sum_congr rfl fun v _ ↦ patternOccCount_map_of_strictMono hf v w

private theorem card_filter_patternSetOccCount_eq_fin_card (P : Finset (List α)) (r : ℕ)
    {k : ℕ} (A : Finset β) (hk : A.card = k) (S₀ : Finset (List (Fin k))) (S₁ : Finset (List β))
    (hmap : S₀.image (List.map (A.orderEmbOfFin hk)) = S₁) :
    (S₁.filter fun w ↦ patternSetOccCount P w = r).card =
      (S₀.filter fun w ↦ patternSetOccCount P w = r).card := by
  let φ : Fin k ↪o β := A.orderEmbOfFin hk
  have himg : (S₀.filter fun w ↦ patternSetOccCount P w = r).image (List.map φ) =
      S₁.filter fun w ↦ patternSetOccCount P w = r := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨u, ⟨hu, hcnt⟩, rfl⟩
      exact ⟨hmap ▸ Finset.mem_image_of_mem _ hu,
        (patternSetOccCount_map_of_strictMono φ.strictMono P u).trans hcnt⟩
    · intro ⟨hw, hcnt⟩
      rw [← hmap] at hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨u, ⟨hu, (patternSetOccCount_map_of_strictMono φ.strictMono P u).symm.trans hcnt⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (map_injective_iff.mpr φ.injective)]

theorem card_exactOccSetWords_eq_of_card_eq [LinearOrder γ] (P : Finset (List α)) (r : ℕ)
    {A : Finset β} {B : Finset γ} (hcard : A.card = B.card) (n : ℕ) :
    (exactOccSetWords P r A n).card = (exactOccSetWords P r B n).card := by
  have h1 := card_filter_patternSetOccCount_eq_fin_card P r A rfl (wordsOn Finset.univ n)
    (wordsOn A n) (by rw [image_map_wordsOn, Finset.image_orderEmbOfFin_univ])
  have h2 := card_filter_patternSetOccCount_eq_fin_card P r B hcard.symm (wordsOn Finset.univ n)
    (wordsOn B n) (by rw [image_map_wordsOn, Finset.image_orderEmbOfFin_univ])
  exact h1.trans h2.symm

theorem card_exactOccWords_eq_of_card_eq [LinearOrder γ] (v : List α) (r : ℕ)
    {A : Finset β} {B : Finset γ} (hcard : A.card = B.card) (n : ℕ) :
    (exactOccWords v r A n).card = (exactOccWords v r B n).card := by
  simpa only [exactOccSetWords_singleton] using card_exactOccSetWords_eq_of_card_eq {v} r hcard n

theorem card_exactOccSetExactLetterWords_eq_of_card_eq [LinearOrder γ] (P : Finset (List α))
    (r : ℕ) {A : Finset β} {B : Finset γ} (hcard : A.card = B.card) (n : ℕ) :
    (exactOccSetExactLetterWords P r A n).card =
      (exactOccSetExactLetterWords P r B n).card := by
  have h1 := card_filter_patternSetOccCount_eq_fin_card P r A rfl
    (exactLetterWords Finset.univ n) (exactLetterWords A n)
    (by rw [image_map_exactLetterWords (A.orderEmbOfFin rfl).injective.injOn,
      Finset.image_orderEmbOfFin_univ])
  have h2 := card_filter_patternSetOccCount_eq_fin_card P r B hcard.symm
    (exactLetterWords Finset.univ n) (exactLetterWords B n)
    (by rw [image_map_exactLetterWords (B.orderEmbOfFin hcard.symm).injective.injOn,
      Finset.image_orderEmbOfFin_univ])
  exact h1.trans h2.symm

theorem card_exactOccExactLetterWords_eq_of_card_eq [LinearOrder γ] (v : List α) (r : ℕ)
    {A : Finset β} {B : Finset γ} (hcard : A.card = B.card) (n : ℕ) :
    (exactOccExactLetterWords v r A n).card = (exactOccExactLetterWords v r B n).card := by
  simpa only [exactOccSetExactLetterWords_singleton] using
    card_exactOccSetExactLetterWords_eq_of_card_eq {v} r hcard n

/-- Exact-letter partition identity for total occurrence counts over `P`. -/
theorem card_exactOccSetWords_eq_sum_exactLetterWords (P : Finset (List α)) (r : ℕ)
    (A : Finset β) (n : ℕ) :
    (exactOccSetWords P r A n).card =
      ∑ I ∈ A.powerset, (exactOccSetExactLetterWords P r (A \ I) n).card := by
  have hpart : exactOccSetWords P r A n =
      A.powerset.biUnion fun I ↦ exactOccSetExactLetterWords P r (A \ I) n := by
    ext w; simp only [mem_exactOccSetWords, Finset.mem_biUnion, mem_exactOccSetExactLetterWords]
    constructor
    · rintro ⟨hw, hcnt⟩; rw [← biUnion_exactLetterWords_eq_wordsOn] at hw
      obtain ⟨I, hIA, hI⟩ := Finset.mem_biUnion.mp hw; exact ⟨I, hIA, hI, hcnt⟩
    · rintro ⟨I, hIA, hI, hcnt⟩; refine ⟨?_, hcnt⟩
      rw [← biUnion_exactLetterWords_eq_wordsOn]; exact Finset.mem_biUnion.mpr ⟨I, hIA, hI⟩
  have hdisj : (A.powerset : Set (Finset β)).PairwiseDisjoint
      fun I ↦ exactOccSetExactLetterWords P r (A \ I) n := fun I hI J hJ hIJ ↦
    (pairwiseDisjoint_exactLetterWords A n hI hJ hIJ).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart, Finset.card_biUnion hdisj]

/-- Exact-letter partition identity for single-pattern occurrence counts. -/
theorem card_exactOccWords_eq_sum_exactLetterWords (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    (exactOccWords v r A n).card =
      ∑ I ∈ A.powerset, (exactOccExactLetterWords v r (A \ I) n).card := by
  simpa only [exactOccSetWords_singleton, exactOccSetExactLetterWords_singleton] using
    card_exactOccSetWords_eq_sum_exactLetterWords {v} r A n


end ExactOccurrenceEnumeration

section Witnesses

/-- Positive pattern occurrence count witness on `List ℕ`. -/
theorem patternOccCount_witness_nat : patternOccCount ([1, 2] : List ℕ) [1, 3, 2, 4] = 5 := by
  decide

/-- Positive and negative single-pattern avoidance witnesses on `List ℕ`. -/
theorem avoidsWordPattern_witness_nat :
    AvoidsWordPattern ([1, 2] : List ℕ) [3, 2, 1] ∧
      ¬ AvoidsWordPattern ([1, 2] : List ℕ) [1, 3, 2, 4] := by decide

/-- Positive and negative pattern-set avoidance witnesses on `List ℕ`. -/
theorem avoidsWordPatternSet_witness_nat :
    AvoidsWordPatternSet ({[1, 2], [2, 1]} : Finset (List ℕ)) [1, 1, 1] ∧
      ¬ AvoidsWordPatternSet ({[1, 2], [2, 1]} : Finset (List ℕ)) [1, 2, 1] := by decide

/-- Exact word and permutation occurrence count witnesses on `Fin n` (including `n = 0`). -/
theorem exactOcc_fin_witness :
    (exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin 3)) 2).card = 6 ∧
      (exactOccPerm ([0, 1] : List (Fin 2)) 0 3).card = 1 ∧
      (exactOccPerm PatternPerm.perm231.perm.toWord 0 3).card = 5 ∧
      (exactOccPerm ([0, 1] : List (Fin 2)) 0 0).card = 1 := by decide

end Witnesses

end List
