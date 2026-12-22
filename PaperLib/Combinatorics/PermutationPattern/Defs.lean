module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# The Permutation Pattern Poset

Foundational theory of finite nonempty permutations ordered by pattern containment:
order-isomorphism of sequences (`IsOrderIsomorphic`), nonempty finite permutations (`PatternPerm`)
with standardization (`PatternPerm.ofTuple`, `PatternPerm.ofList`), pattern embeddings
(`PatternEmbedding`), induced subpermutations and the image-subset bijection
(`PatternPerm.subpermEquiv`), the locally finite bounded-below permutation pattern poset, pattern
avoidance (`PatternPerm.Avoids`), monotone patterns, dihedral symmetries (`reverse`, `complement`,
`revComplement`, `inv`), and direct sums with top-element adjunction (`directSum`, `appendTop`).

## Main declarations

- `IsOrderIsomorphic`, `IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm`: order-isomorphism of
  sequences and permutation uniqueness.
- `PatternPerm`, `PatternPerm.ofPerm`, `PatternPerm.ofTuple`, `PatternPerm.ofList`,
  `PatternPerm.sizeEquiv`, `PatternPerm.permsOfSize`, `PatternPerm.diagram`: nonempty finite
  permutations, standardization, size enumeration, and planar diagrams.
- `PatternEmbedding`, `PatternEmbedding.refl`, `PatternEmbedding.trans`, `PatternEmbedding.img`,
  `PatternEmbedding.eq_of_img_eq`: pattern embeddings and image finsets.
- `PatternPerm.subperm`, `PatternPerm.subpermEmbedding`, `PatternPerm.subpermEquiv`,
  `PatternPerm.embeddings`, `PatternPerm.embeddingCount`: induced subpermutations, the image-subset
  bijection, and computable embedding counts.
- `PatternPerm.instPartialOrder`, `PatternPerm.instDecidableLE`, `PatternPerm.instDecidableLT`,
  `PatternPerm.instLocallyFiniteOrder`, `PatternPerm.instOrderBot`,
  `PatternPerm.instLocallyFiniteOrderBot`, `PatternPerm.Avoids`: the pattern poset and avoidance.
- `PatternPerm.increasingPerm`, `PatternPerm.decreasingPerm`, `PatternPerm.perm1`,
  `PatternPerm.perm12`, `PatternPerm.perm21`, `PatternPerm.perm123`, `PatternPerm.perm321`,
  `PatternPerm.reverse`, `PatternPerm.complement`, `PatternPerm.revComplement`, `PatternPerm.inv`,
  `PatternPerm.reverseOrderIso`, `PatternPerm.complementOrderIso`,
  `PatternPerm.revComplementOrderIso`, `PatternPerm.invOrderIso`: monotone patterns and dihedral
  automorphisms.
- `PatternPerm.directSum`, `PatternPerm.appendTop`, `PatternPerm.dropTop`,
  `PatternPerm.le_appendTop_iff`, `PatternPerm.appendTop_le_appendTop_iff`: direct sum and
  top-element adjunction.
-/

@[expose] public section

section OrderIsomorphic

/-- Two sequences `a : ι → α` and `b : ι → β` into types with `<` are order-isomorphic when they
have identical pairwise strict-order comparisons. -/
def IsOrderIsomorphic {ι α β : Type*} [LT α] [LT β] (a : ι → α) (b : ι → β) : Prop :=
  ∀ i j, a i < a j ↔ b i < b j

theorem isOrderIsomorphic_def {ι α β : Type*} [LT α] [LT β] (a : ι → α) (b : ι → β) :
    IsOrderIsomorphic a b ↔ ∀ i j, a i < a j ↔ b i < b j := Iff.rfl

namespace IsOrderIsomorphic

/-- Order-isomorphism of sequences is reflexive. -/
@[refl] theorem refl {ι α : Type*} [LT α] (a : ι → α) : IsOrderIsomorphic a a := fun _ _ ↦ Iff.rfl

/-- Order-isomorphism of sequences is symmetric. -/
@[symm] theorem symm {ι α β : Type*} [LT α] [LT β] {a : ι → α} {b : ι → β}
    (h : IsOrderIsomorphic a b) : IsOrderIsomorphic b a := fun i j ↦ (h i j).symm

/-- Order-isomorphism of sequences is transitive. -/
@[trans] theorem trans {ι α β γ : Type*} [LT α] [LT β] [LT γ] {a : ι → α} {b : ι → β} {c : ι → γ}
    (hab : IsOrderIsomorphic a b) (hbc : IsOrderIsomorphic b c) : IsOrderIsomorphic a c :=
  fun i j ↦ (hab i j).trans (hbc i j)

/-- Precomposing order-isomorphic sequences by a common index map preserves order-isomorphism. -/
theorem comp {ι' ι α β : Type*} [LT α] [LT β] {a : ι → α} {b : ι → β}
    (h : IsOrderIsomorphic a b) (g : ι' → ι) : IsOrderIsomorphic (a ∘ g) (b ∘ g) :=
  fun i j ↦ h (g i) (g j)

/-- Two permutations of `Fin n` that are order-isomorphic as sequences are equal. -/
theorem eq_of_isOrderIsomorphic_perm {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : IsOrderIsomorphic p q) : p = q := by
  have hsm : StrictMono (p ∘ q.symm) := fun i j hij ↦
    (h (q.symm i) (q.symm j)).mpr (by simpa using hij)
  ext i
  simpa using congrArg Fin.val (congrFun hsm.eq_id (q i))

end IsOrderIsomorphic

end OrderIsomorphic

/-- A finite nonempty permutation, represented by its positive length `size` and a bijection
`perm` on `Fin size`. -/
structure PatternPerm where
  /-- The length (number of elements) of the permutation. -/
  size : ℕ
  /-- Positivity of the permutation length. -/
  size_pos : 0 < size
  /-- The underlying bijection on `Fin size`. -/
  perm : Equiv.Perm (Fin size)

namespace PatternPerm

section Core

/-- Two `PatternPerm` values with equal sizes and equal pointwise values (in `ℕ`) are equal. -/
theorem eq_of_size_eq {σ π : PatternPerm} (hsz : σ.size = π.size)
    (hperm : ∀ i : Fin σ.size, (σ.perm i).val = (π.perm (i.cast hsz)).val) : σ = π := by
  cases σ; cases π; dsimp at hsz; subst hsz; congr 1; ext i; exact hperm i

theorem ext_iff {σ π : PatternPerm} :
    σ = π ↔ ∃ hsz : σ.size = π.size,
      ∀ i : Fin σ.size, (σ.perm i).val = (π.perm (i.cast hsz)).val :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hsz, hperm⟩ ↦ eq_of_size_eq hsz hperm⟩

/-- Computable decidable equality on `PatternPerm`. -/
instance instDecidableEq : DecidableEq PatternPerm := fun σ π ↦
  if hsz : σ.size = π.size then
    match σ, π, hsz with
    | ⟨_, _, p⟩, ⟨_, _, q⟩, rfl =>
      if hp : p = q then isTrue (by subst hp; rfl) else isFalse (fun h ↦ hp (by cases h; rfl))
  else
    isFalse (fun h ↦ hsz (congrArg size h))

/-- Construct a `PatternPerm` from a positive size and an `Equiv.Perm (Fin n)`. -/
def ofPerm {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) : PatternPerm := ⟨n, hn, p⟩

@[simp, grind =] theorem size_ofPerm {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    (ofPerm hn p).size = n := rfl

@[simp, grind =] theorem perm_ofPerm {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    (ofPerm hn p).perm = p := rfl

@[simp, grind =] theorem ofPerm_perm (π : PatternPerm) : ofPerm π.size_pos π.perm = π := rfl

theorem ofPerm_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ofPerm hn) := by
  intro _ _ h; cases h; rfl

private theorem tupleRank_eq_card {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) (i : Fin n) :
    ((List.finRange n).filter (fun j ↦ decide (f j < f i))).length =
      (Finset.univ.filter (fun j : Fin n ↦ f j < f i)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext j; simp

private theorem tupleRank_lt_iff {n : ℕ} {α : Type*} [LinearOrder α] {f : Fin n → α}
    (hf : Function.Injective f) (i j : Fin n) :
    ((List.finRange n).filter (fun k ↦ decide (f k < f i))).length <
      ((List.finRange n).filter (fun k ↦ decide (f k < f j))).length ↔ f i < f j := by
  have himp : ∀ a b : Fin n, f a < f b →
      ((List.finRange n).filter (fun k ↦ decide (f k < f a))).length <
        ((List.finRange n).filter (fun k ↦ decide (f k < f b))).length := fun a b hab ↦ by
    rw [tupleRank_eq_card, tupleRank_eq_card]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hab⟩,
       fun h ↦ by
         have ha : a ∈ Finset.univ.filter (fun j : Fin n ↦ f j < f a) :=
           h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
         exact lt_irrefl (f a) (Finset.mem_filter.mp ha).2⟩)
  refine ⟨fun h ↦ ?_, himp i j⟩
  rcases lt_trichotomy (f i) (f j) with h1 | h1 | h1
  · exact h1
  · exact absurd (hf h1) fun heq ↦ lt_irrefl _ (heq ▸ h)
  · exact absurd (himp j i h1) (not_lt_of_gt h)

/-- Standardize an injective tuple `f : Fin n → α` (with `0 < n`) into the unique permutation of
size `n` order-isomorphic to `f`, computing ranks directly so concrete tuples reduce by `decide`. -/
def ofTuple {n : ℕ} (hn : 0 < n) {α : Type*} [LinearOrder α] (f : Fin n → α)
    (hf : Function.Injective f) : PatternPerm :=
  let rk : Fin n → ℕ := fun i ↦ ((List.finRange n).filter (fun j ↦ decide (f j < f i))).length
  have hrk_lt : ∀ i, rk i < n := fun i ↦ by
    dsimp only [rk]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    have hss : ((List.finRange n).filter (fun j ↦ decide (f j < f i))).toFinset ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hi : i ∈ ((List.finRange n).filter (fun j ↦ decide (f j < f i))).toFinset :=
          h ▸ Finset.mem_univ i
        simp at hi⟩
    exact (Finset.card_lt_card hss).trans_eq (Finset.card_fin n)
  let toF : Fin n → Fin n := fun i ↦ ⟨rk i, hrk_lt i⟩
  have hrk_mono : ∀ a b : Fin n, f a < f b → rk a < rk b := fun a b hab ↦ by
    dsimp only [rk]
    have himp : ((List.finRange n).filter (fun k ↦ decide (f k < f a))).toFinset ⊂
        ((List.finRange n).filter (fun k ↦ decide (f k < f b))).toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and] at hx ⊢
        exact hx.trans hab,
        fun heq ↦ by
          have ha : a ∈ ((List.finRange n).filter (fun k ↦ decide (f k < f a))).toFinset :=
            heq ▸ by simp [hab]
          simp at ha⟩
    simpa only [List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)] using
      Finset.card_lt_card himp
  have htoF_inj : Function.Injective toF := fun i j hij ↦ by
    have hval : rk i = rk j := congrArg Fin.val hij
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact absurd (hrk_mono i j h) (by omega)
    · exact hf h
    · exact absurd (hrk_mono j i h) (by omega)
  have hfilt_pos : ∀ k : Fin n,
      0 < ((List.finRange n).filter (fun i ↦ decide (rk i = k.val))).length := fun k ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj k
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_finRange i, decide_eq_true (congrArg Fin.val hi)⟩)
  ofPerm hn
    { toFun := toF
      invFun := fun k ↦ ((List.finRange n).filter (fun i ↦ decide (rk i = k.val)))[0]'(hfilt_pos k)
      left_inv := fun i ↦ htoF_inj <| Fin.ext <|
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos (toF i)))).2
      right_inv := fun k ↦ Fin.ext <|
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos k))).2 }

@[simp, grind =] theorem size_ofTuple {n : ℕ} (hn : 0 < n) {α : Type*} [LinearOrder α]
    (f : Fin n → α) (hf : Function.Injective f) : (ofTuple hn f hf).size = n := rfl

/-- The standardization `ofTuple hn f hf` is order-isomorphic to `f`. -/
theorem isOrderIsomorphic_ofTuple {n : ℕ} (hn : 0 < n) {α : Type*} [LinearOrder α]
    (f : Fin n → α) (hf : Function.Injective f) :
    IsOrderIsomorphic (ofTuple hn f hf).perm f :=
  fun i j ↦ tupleRank_lt_iff hf i j

/-- Any permutation of size `n` order-isomorphic to an injective tuple `f : Fin n → α` equals
`ofTuple hn f hf`. -/
theorem ofTuple_eq_of_isOrderIsomorphic {n : ℕ} (hn : 0 < n) {α : Type*} [LinearOrder α]
    {f : Fin n → α} (hf : Function.Injective f) {π : PatternPerm} (hsz : π.size = n)
    (hiso : IsOrderIsomorphic (fun i : Fin n ↦ π.perm (i.cast hsz.symm)) f) :
    π = ofTuple hn f hf := by
  cases π with
  | mk m hm p =>
    dsimp at hsz; subst hsz
    exact congrArg (ofPerm hn) (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      (hiso.trans (isOrderIsomorphic_ofTuple hn f hf).symm))

@[simp, grind =] theorem ofTuple_perm (π : PatternPerm) :
    ofTuple π.size_pos π.perm π.perm.injective = π :=
  (ofTuple_eq_of_isOrderIsomorphic π.size_pos π.perm.injective rfl
    (IsOrderIsomorphic.refl π.perm)).symm

/-- Construct a `PatternPerm` from a nonempty duplicate-free 1-indexed list `l` of elements in
`{1, ..., l.length}`. Computable so small concrete permutations evaluate by `decide`. -/
def ofList (l : List ℕ) (hne : l ≠ []) (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length)
    (hnodup : l.Nodup) : PatternPerm :=
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  let toF : Fin l.length → Fin l.length := fun i ↦
    ⟨l[i.val] - 1, by have := hmem l[i.val] (List.getElem_mem i.isLt); omega⟩
  have htoF_inj : Function.Injective toF := fun i j hij ↦ by
    have hi := hmem l[i.val] (List.getElem_mem i.isLt)
    have hj := hmem l[j.val] (List.getElem_mem j.isLt)
    have hval : l[i.val] - 1 = l[j.val] - 1 := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by omega))
  have hsucc_mem : ∀ j : Fin l.length, j.val + 1 ∈ l := fun j ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj j
    have hi_mem := hmem l[i.val] (List.getElem_mem i.isLt)
    have hval : l[i.val] - 1 = j.val := congrArg Fin.val hi
    exact (show l[i.val] = j.val + 1 by omega) ▸ List.getElem_mem i.isLt
  ofPerm hpos
    { toFun := toF
      invFun := fun j ↦ ⟨l.idxOf (j.val + 1), List.idxOf_lt_length_iff.mpr (hsucc_mem j)⟩
      left_inv := fun i ↦ Fin.ext <| by
        have hi_mem := hmem l[i.val] (List.getElem_mem i.isLt)
        change l.idxOf (l[i.val] - 1 + 1) = i.val
        rw [show l[i.val] - 1 + 1 = l[i.val] by omega]
        exact hnodup.idxOf_getElem i.val i.isLt
      right_inv := fun j ↦ Fin.ext <| by
        have hidx := List.idxOf_lt_length_iff.mpr (hsucc_mem j)
        change l[l.idxOf (j.val + 1)] - 1 = j.val
        rw [List.getElem_idxOf hidx]; omega }

@[simp, grind =] theorem size_ofList (l : List ℕ) (hne : l ≠ [])
    (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hnodup : l.Nodup) :
    (ofList l hne hmem hnodup).size = l.length := rfl

@[grind =] theorem val_perm_ofList (l : List ℕ) (hne : l ≠ [])
    (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hnodup : l.Nodup) (i : Fin l.length) :
    ((ofList l hne hmem hnodup).perm i).val = l[i.val] - 1 := rfl

/-- Canonical bijection between permutations of fixed positive size `n` and `Equiv.Perm (Fin n)`. -/
def sizeEquiv (n : ℕ) (hn : 0 < n) : {π : PatternPerm // π.size = n} ≃ Equiv.Perm (Fin n) where
  toFun := fun ⟨π, h⟩ ↦ match π, h with | ⟨_, _, p⟩, rfl => p
  invFun p := ⟨ofPerm hn p, rfl⟩
  left_inv := fun ⟨π, h⟩ ↦ match π, h with | ⟨_, _, _⟩, rfl => rfl
  right_inv _ := rfl

@[simp, grind =] theorem sizeEquiv_symm_apply {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    ((sizeEquiv n hn).symm p : PatternPerm) = ofPerm hn p := rfl

@[simp, grind =] theorem sizeEquiv_ofPerm {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    sizeEquiv n hn ⟨ofPerm hn p, rfl⟩ = p := rfl

/-- The finset of all permutations of a given size `n` (empty when `n = 0`). -/
def permsOfSize (n : ℕ) : Finset PatternPerm :=
  if hn : 0 < n then Finset.univ.map ⟨ofPerm hn, ofPerm_injective hn⟩ else ∅

@[simp, grind =] theorem mem_permsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ permsOfSize n ↔ π.size = n := by
  unfold permsOfSize
  split_ifs with hn
  · simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨_, hp⟩ ↦ hp ▸ rfl, fun hsz ↦ by cases π; dsimp at hsz; subst hsz; exact ⟨_, rfl⟩⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hsz ↦ hn (hsz ▸ π.size_pos)

@[simp, grind =] theorem card_permsOfSize (n : ℕ) :
    (permsOfSize n).card = if 0 < n then n.factorial else 0 := by
  unfold permsOfSize
  split_ifs with hn
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · simp

@[simp, grind =] theorem permsOfSize_zero : permsOfSize 0 = ∅ := by simp [permsOfSize]

/-- The planar diagram `{(i, π(i)) | i : Fin π.size}` of a permutation `π`. -/
def diagram (π : PatternPerm) : Finset (Fin π.size × Fin π.size) :=
  Finset.univ.map ⟨fun i ↦ (i, π.perm i), fun _ _ h ↦ (Prod.mk.inj h).1⟩

@[simp, grind =] theorem mem_diagram {π : PatternPerm} {p : Fin π.size × Fin π.size} :
    p ∈ π.diagram ↔ π.perm p.1 = p.2 := by
  simp only [diagram, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hi⟩ ↦ by cases hi; rfl, fun h ↦ ⟨p.1, Prod.ext rfl h⟩⟩

@[simp, grind =] theorem card_diagram (π : PatternPerm) : π.diagram.card = π.size := by
  simp [diagram]

end Core

end PatternPerm

/-- A pattern embedding of `σ` into `π` consists of a strictly increasing map on positions whose
composed values under `π` are order-isomorphic to `σ`. -/
structure PatternEmbedding (σ π : PatternPerm) where
  /-- The strictly increasing map of positions from `Fin σ.size` to `Fin π.size`. -/
  toOrderEmbedding : Fin σ.size ↪o Fin π.size
  /-- Preservation of relative order on values. -/
  orderIso_values : IsOrderIsomorphic (fun i ↦ π.perm (toOrderEmbedding i)) σ.perm

namespace PatternEmbedding

section Basic

variable {σ τ π : PatternPerm}

/-- Coercion of a pattern embedding to a function on positions. -/
instance instFunLike : FunLike (PatternEmbedding σ π) (Fin σ.size) (Fin π.size) where
  coe f := f.toOrderEmbedding
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toOrderEmbedding (f : PatternEmbedding σ π) : ⇑f.toOrderEmbedding = ⇑f := rfl

/-- Two pattern embeddings with the same underlying position map are equal. -/
@[ext] theorem ext {f g : PatternEmbedding σ π} (h : ∀ i, f i = g i) : f = g := DFunLike.ext f g h

/-- Computable decidable equality on `PatternEmbedding σ π`. -/
instance instDecidableEq : DecidableEq (PatternEmbedding σ π) := fun f g ↦
  decidable_of_iff (∀ i, f i = g i) ⟨ext, fun h i ↦ congrArg (· i) h⟩

/-- Every pattern embedding is strictly increasing on positions. -/
theorem strictMono (f : PatternEmbedding σ π) : StrictMono f := f.toOrderEmbedding.strictMono

/-- Every pattern embedding is injective on positions. -/
theorem injective (f : PatternEmbedding σ π) : Function.Injective f := f.toOrderEmbedding.injective

/-- Relative order of values is preserved by a pattern embedding. -/
theorem perm_apply_lt_iff (f : PatternEmbedding σ π) (i j : Fin σ.size) :
    π.perm (f i) < π.perm (f j) ↔ σ.perm i < σ.perm j := f.orderIso_values i j

/-- The identity pattern embedding of a permutation into itself. -/
def refl (π : PatternPerm) : PatternEmbedding π π where
  toOrderEmbedding := (OrderIso.refl (Fin π.size)).toOrderEmbedding
  orderIso_values := IsOrderIsomorphic.refl π.perm

@[simp, grind =] theorem refl_apply (π : PatternPerm) (i : Fin π.size) : refl π i = i := rfl

/-- Composition of pattern embeddings. -/
def trans (f : PatternEmbedding σ τ) (g : PatternEmbedding τ π) : PatternEmbedding σ π where
  toOrderEmbedding := f.toOrderEmbedding.trans g.toOrderEmbedding
  orderIso_values i j := (g.orderIso_values (f i) (f j)).trans (f.orderIso_values i j)

@[simp, grind =] theorem trans_apply (f : PatternEmbedding σ τ) (g : PatternEmbedding τ π)
    (i : Fin σ.size) : (f.trans g) i = g (f i) := rfl

/-- The image finset of positions in `Fin π.size` hit by a pattern embedding `f`. -/
def img (f : PatternEmbedding σ π) : Finset (Fin π.size) :=
  Finset.univ.map f.toOrderEmbedding.toEmbedding

@[simp, grind =] theorem mem_img {f : PatternEmbedding σ π} {x : Fin π.size} :
    x ∈ f.img ↔ ∃ i, f i = x := by simp [img]

@[simp, grind =] theorem card_img (f : PatternEmbedding σ π) : f.img.card = σ.size := by simp [img]

/-- The image of a pattern embedding is always nonempty. -/
theorem img_nonempty (f : PatternEmbedding σ π) : f.img.Nonempty :=
  Finset.card_pos.mp (f.card_img.symm ▸ σ.size_pos)

@[simp, grind =] theorem img_refl (π : PatternPerm) : (refl π).img = Finset.univ := by ext; simp

theorem img_trans_subset (f : PatternEmbedding σ τ) (g : PatternEmbedding τ π) :
    (f.trans g).img ⊆ g.img := fun _ hx ↦ by
  rcases mem_img.mp hx with ⟨i, rfl⟩; exact mem_img.mpr ⟨f i, rfl⟩

end Basic

end PatternEmbedding

namespace PatternPerm

section SubpermAndEmbeddings

/-- Kernel-reducible sorted list of elements of `S : Finset (Fin n)`. -/
def sortedListFinset {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i ↦ decide (i ∈ S))

theorem mem_sortedListFinset {n : ℕ} (S : Finset (Fin n)) {i : Fin n} :
    i ∈ sortedListFinset S ↔ i ∈ S := by simp [sortedListFinset]

@[simp, grind =] theorem length_sortedListFinset {n : ℕ} (S : Finset (Fin n)) :
    (sortedListFinset S).length = S.card := by
  dsimp only [sortedListFinset]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

/-- Kernel-reducible strictly increasing enumeration `Fin S.card ↪o Fin n` of a finset `S`. -/
def enumFinset {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪o Fin n :=
  have hpw : (sortedListFinset S).Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).filter _
  OrderEmbedding.ofStrictMono
    (fun i ↦ (sortedListFinset S)[i.val]'(by rw [length_sortedListFinset]; exact i.isLt))
    (fun i j hij ↦
      List.pairwise_iff_getElem.mp hpw i.val j.val
        (by rw [length_sortedListFinset]; exact i.isLt)
        (by rw [length_sortedListFinset]; exact j.isLt) hij)

theorem enumFinset_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : enumFinset S i ∈ S :=
  (mem_sortedListFinset S).mp (List.getElem_mem _)

@[simp, grind =] theorem map_univ_enumFinset {n : ℕ} (S : Finset (Fin n)) :
    Finset.univ.map (enumFinset S).toEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ i : Fin S.card,
    (sortedListFinset S)[i.val]'(by rw [length_sortedListFinset]; exact i.isLt) = x) ↔ x ∈ S
  rw [← mem_sortedListFinset, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, by rw [length_sortedListFinset]; exact i.isLt, hi⟩,
    fun ⟨k, hk, hxk⟩ ↦ ⟨⟨k, by rw [← length_sortedListFinset]; exact hk⟩, hxk⟩⟩

private theorem orderEmb_eq_enumFinset {k n : ℕ} (e : Fin k ↪o Fin n) :
    e = (Fin.castOrderIso
      (by simp : k = (Finset.univ.map e.toEmbedding).card)).toOrderEmbedding.trans
      (enumFinset (Finset.univ.map e.toEmbedding)) := by
  let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
  have hS : S.card = k := by simp [S]
  let g : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hg : StrictMono g := fun _ _ hij ↦
    (S.orderIsoOfFin hS).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hij)
  let h : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨enumFinset S (i.cast hS.symm), enumFinset_mem S _⟩
  have hh : StrictMono h := fun _ _ hij ↦
    (S.orderIsoOfFin hS).symm.strictMono (show (⟨enumFinset S _, _⟩ : S) < ⟨enumFinset S _, _⟩ from
      (enumFinset S).strictMono hij)
  refine DFunLike.ext _ _ fun i ↦ ?_
  exact congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective
    ((congrFun hg.eq_id i).trans (congrFun hh.eq_id i).symm))

private theorem enumFinset_cast_congr {n k : ℕ} {S T : Finset (Fin n)} (hST : S = T)
    (hS : k = S.card) (hT : k = T.card) :
    (Fin.castOrderIso hS).toOrderEmbedding.trans (enumFinset S) =
      (Fin.castOrderIso hT).toOrderEmbedding.trans (enumFinset T) := by
  subst hST; rfl

/-- `enumFinset S` agrees with Mathlib's `Finset.orderEmbOfFin`. -/
theorem enumFinset_eq_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) :
    enumFinset S = S.orderEmbOfFin rfl := by
  have h1 := orderEmb_eq_enumFinset (S.orderEmbOfFin rfl)
  have h2 := enumFinset_cast_congr (Finset.map_orderEmbOfFin_univ S rfl)
    (by simp : S.card = (Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding).card) rfl
  exact (h1.trans h2).symm ▸ rfl

/-- Two embeddings of the same pattern `σ` into `π` with equal images are equal. -/
theorem _root_.PatternEmbedding.eq_of_img_eq {σ π : PatternPerm} {f g : PatternEmbedding σ π}
    (h : f.img = g.img) : f = g := by
  have hfg : f.toOrderEmbedding = g.toOrderEmbedding :=
    (orderEmb_eq_enumFinset f.toOrderEmbedding).trans
      ((enumFinset_cast_congr h _ _).trans (orderEmb_eq_enumFinset g.toOrderEmbedding).symm)
  exact PatternEmbedding.ext fun i ↦ congrArg (fun e : Fin σ.size ↪o Fin π.size ↦ e i) hfg

/-- The image map `PatternEmbedding.img` is injective for fixed `σ` and `π`. -/
theorem _root_.PatternEmbedding.img_injective (σ π : PatternPerm) :
    Function.Injective (@PatternEmbedding.img σ π) := fun _ _ h ↦ PatternEmbedding.eq_of_img_eq h

/-- The subpermutation of `π` induced on a nonempty subset `S` of positions, obtained by
standardizing `π.perm` restricted to `S` in increasing position order. -/
def subperm (π : PatternPerm) (S : Finset (Fin π.size)) (hS : S.Nonempty) : PatternPerm :=
  ofTuple (Finset.card_pos.mpr hS) (fun i ↦ π.perm (enumFinset S i))
    (π.perm.injective.comp (enumFinset S).injective)

@[simp, grind =] theorem size_subperm (π : PatternPerm) (S : Finset (Fin π.size))
    (hS : S.Nonempty) : (π.subperm S hS).size = S.card := rfl

/-- The induced subpermutation `π.subperm S hS` is order-isomorphic to the values of `π` on `S`. -/
theorem isOrderIsomorphic_subperm (π : PatternPerm) (S : Finset (Fin π.size)) (hS : S.Nonempty) :
    IsOrderIsomorphic (π.subperm S hS).perm (fun i ↦ π.perm (enumFinset S i)) :=
  isOrderIsomorphic_ofTuple _ _ _

/-- The canonical pattern embedding of `π.subperm S hS` into `π` with image `S`. -/
def subpermEmbedding (π : PatternPerm) (S : Finset (Fin π.size)) (hS : S.Nonempty) :
    PatternEmbedding (π.subperm S hS) π where
  toOrderEmbedding := enumFinset S
  orderIso_values := (isOrderIsomorphic_subperm π S hS).symm

@[simp, grind =] theorem img_subpermEmbedding (π : PatternPerm) (S : Finset (Fin π.size))
    (hS : S.Nonempty) : (π.subpermEmbedding S hS).img = S := map_univ_enumFinset S

/-- Restricting `π` to the image of any embedding `f : PatternEmbedding σ π` recovers `σ`. -/
@[simp, grind =] theorem subperm_img_eq {σ π : PatternPerm} (f : PatternEmbedding σ π) :
    π.subperm f.img f.img_nonempty = σ := by
  symm
  refine ofTuple_eq_of_isOrderIsomorphic (Finset.card_pos.mpr f.img_nonempty)
    (π.perm.injective.comp (enumFinset f.img).injective) f.card_img.symm fun i j ↦ ?_
  have hcast : ∀ k : Fin f.img.card, enumFinset f.img k = f (k.cast f.card_img) := fun k ↦ by
    have hf := congrArg (fun e : Fin σ.size ↪o Fin π.size ↦ e (k.cast f.card_img))
      (orderEmb_eq_enumFinset f.toOrderEmbedding)
    exact (congrArg (enumFinset f.img) (Fin.ext rfl)).trans hf.symm
  change σ.perm (i.cast f.card_img) < σ.perm (j.cast f.card_img) ↔
    π.perm (enumFinset f.img i) < π.perm (enumFinset f.img j)
  rw [hcast i, hcast j]
  exact (f.perm_apply_lt_iff _ _).symm

@[simp, grind =] theorem subperm_univ (π : PatternPerm)
    (h : (Finset.univ : Finset (Fin π.size)).Nonempty) : π.subperm Finset.univ h = π := by
  simpa only [PatternEmbedding.img_refl] using subperm_img_eq (PatternEmbedding.refl π)

/-- Canonical bijection between nonempty subsets of `Fin π.size` and dependent pairs `(σ, f)` of
patterns `σ` with embeddings `f : PatternEmbedding σ π`. -/
def subpermEquiv (π : PatternPerm) :
    {S : Finset (Fin π.size) // S.Nonempty} ≃ Σ σ : PatternPerm, PatternEmbedding σ π where
  toFun S := ⟨π.subperm S.val S.property, π.subpermEmbedding S.val S.property⟩
  invFun p := ⟨p.2.img, p.2.img_nonempty⟩
  left_inv S := Subtype.ext (img_subpermEmbedding π S.val S.property)
  right_inv := fun ⟨σ, f⟩ ↦ by
    have aux : ∀ (τ : PatternPerm) (g : PatternEmbedding τ π),
        τ = σ → g.img = f.img → (⟨τ, g⟩ : Σ ρ, PatternEmbedding ρ π) = ⟨σ, f⟩ := by
      rintro _ g rfl hg
      exact congrArg (Sigma.mk _) (PatternEmbedding.eq_of_img_eq hg)
    exact aux _ _ (subperm_img_eq f) (img_subpermEmbedding π f.img f.img_nonempty)

@[simp, grind =] theorem subpermEquiv_apply (π : PatternPerm)
    (S : {S : Finset (Fin π.size) // S.Nonempty}) :
    π.subpermEquiv S = ⟨π.subperm S.val S.property, π.subpermEmbedding S.val S.property⟩ := rfl

@[simp, grind =] theorem subpermEquiv_symm_apply (π : PatternPerm)
    (p : Σ σ : PatternPerm, PatternEmbedding σ π) :
    (π.subpermEquiv.symm p : Finset (Fin π.size)) = p.2.img := rfl

/-- Two embeddings into the same target permutation `π` with equal images determine the same
dependent pair `(σ, f)`. -/
theorem sigma_mk_eq_of_img_eq {σ₁ σ₂ π : PatternPerm} (f₁ : PatternEmbedding σ₁ π)
    (f₂ : PatternEmbedding σ₂ π) (h : f₁.img = f₂.img) :
    (⟨σ₁, f₁⟩ : Σ ρ : PatternPerm, PatternEmbedding ρ π) = ⟨σ₂, f₂⟩ :=
  π.subpermEquiv.symm.injective (Subtype.ext h)

/-- Two embeddings into the same target permutation `π` with equal images have equal source
patterns. -/
theorem pattern_eq_of_img_eq {σ₁ σ₂ π : PatternPerm} (f₁ : PatternEmbedding σ₁ π)
    (f₂ : PatternEmbedding σ₂ π) (h : f₁.img = f₂.img) : σ₁ = σ₂ :=
  congrArg Sigma.fst (sigma_mk_eq_of_img_eq f₁ f₂ h)

/-- The computable, kernel-reducible finset of all pattern embeddings of `σ` into `π`. -/
def embeddings (σ π : PatternPerm) : Finset (PatternEmbedding σ π) :=
  let P : {S // S ∈ Finset.powersetCard σ.size (Finset.univ : Finset (Fin π.size))} → Prop :=
    fun S ↦ ∀ i j : Fin σ.size,
      π.perm (enumFinset S.val (i.cast (Finset.mem_powersetCard.mp S.property).2.symm)) <
        π.perm (enumFinset S.val (j.cast (Finset.mem_powersetCard.mp S.property).2.symm)) ↔
      σ.perm i < σ.perm j
  ((Finset.powersetCard σ.size (Finset.univ : Finset (Fin π.size))).attach.filter P).attach.map
    ⟨fun S ↦
      { toOrderEmbedding :=
          (Fin.castOrderIso
            (Finset.mem_powersetCard.mp S.val.property).2.symm).toOrderEmbedding.trans
            (enumFinset S.val.val)
        orderIso_values := by
          have hP : P S.val := (Finset.mem_filter.mp S.property).2
          exact hP },
      fun S₁ S₂ h ↦ Subtype.ext <| Subtype.ext <| by
        have himg : ∀ (T : Finset (Fin π.size)) (hT : T.card = σ.size),
            Finset.univ.map ((Fin.castOrderIso hT.symm).toOrderEmbedding.trans
              (enumFinset T)).toEmbedding = T := fun T hT ↦ by
          ext x
          rw [Finset.mem_map]
          change (∃ i : Fin σ.size, i ∈ Finset.univ ∧ enumFinset T (i.cast hT.symm) = x) ↔ x ∈ T
          constructor
          · rintro ⟨i, _, rfl⟩; exact enumFinset_mem T _
          · intro hx
            have hx' : x ∈ Finset.univ.map (enumFinset T).toEmbedding :=
              (map_univ_enumFinset T).symm ▸ hx
            rcases Finset.mem_map.mp hx' with ⟨k, _, rfl⟩
            exact ⟨k.cast hT, Finset.mem_univ _, by simp⟩
        rw [← himg S₁.val.val (Finset.mem_powersetCard.mp S₁.val.property).2,
            ← himg S₂.val.val (Finset.mem_powersetCard.mp S₂.val.property).2]
        exact congrArg PatternEmbedding.img h⟩

/-- Every pattern embedding of `σ` into `π` belongs to `embeddings σ π`. -/
@[simp] theorem mem_embeddings {σ π : PatternPerm} (f : PatternEmbedding σ π) :
    f ∈ embeddings σ π := by
  dsimp only [embeddings]
  have hmem : f.img ∈ Finset.powersetCard σ.size (Finset.univ : Finset (Fin π.size)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_img⟩
  have hcast : ∀ i : Fin σ.size,
      enumFinset f.img (i.cast (Finset.mem_powersetCard.mp hmem).2.symm) = f i := fun i ↦ by
    have hf := congrArg (fun e : Fin σ.size ↪o Fin π.size ↦ e i)
      (orderEmb_eq_enumFinset f.toOrderEmbedding)
    exact (congrArg (enumFinset f.img) (Fin.ext rfl)).trans hf.symm
  refine Finset.mem_map.mpr ⟨⟨⟨f.img, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
    fun i j ↦ by rw [hcast i, hcast j]; exact f.perm_apply_lt_iff i j⟩⟩, Finset.mem_attach _ _,
    PatternEmbedding.ext hcast⟩

/-- Computable `Fintype` instance on `PatternEmbedding σ π`. -/
instance instFintypePatternEmbedding (σ π : PatternPerm) : Fintype (PatternEmbedding σ π) where
  elems := embeddings σ π
  complete := mem_embeddings

/-- The number of pattern embeddings of `σ` into `π`. -/
def embeddingCount (σ π : PatternPerm) : ℕ := (embeddings σ π).card

theorem embeddingCount_eq_card (σ π : PatternPerm) :
    embeddingCount σ π = Fintype.card (PatternEmbedding σ π) := rfl

/-- The number of embeddings of `σ` into `π` is at most `C(|π|, |σ|)`. -/
theorem embeddingCount_le_choose (σ π : PatternPerm) :
    embeddingCount σ π ≤ π.size.choose σ.size := by
  unfold embeddingCount embeddings
  rw [Finset.card_map, Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_powersetCard])

/-- A permutation has a unique pattern embedding into itself. -/
@[simp, grind =] theorem embeddingCount_self (π : PatternPerm) : embeddingCount π π = 1 := by
  have hunique : ∀ f : PatternEmbedding π π, f = PatternEmbedding.refl π := fun f ↦
    PatternEmbedding.eq_of_img_eq <| by
      rw [PatternEmbedding.img_refl]
      exact Finset.eq_univ_of_card f.img (by rw [f.card_img, Fintype.card_fin])
  have : Unique (PatternEmbedding π π) := ⟨⟨PatternEmbedding.refl π⟩, hunique⟩
  rw [embeddingCount_eq_card]
  exact Fintype.card_unique

end SubpermAndEmbeddings

section PartialOrder

/-- The permutation pattern containment partial order: `σ ≤ π` iff there exists a pattern
embedding of `σ` into `π`. -/
instance instPartialOrder : PartialOrder PatternPerm where
  le σ π := Nonempty (PatternEmbedding σ π)
  le_refl π := ⟨PatternEmbedding.refl π⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩
  le_antisymm σ π := fun ⟨f⟩ ⟨g⟩ ↦ by
    have hsz : σ.size = π.size := le_antisymm
      (by simpa using Fintype.card_le_of_injective f f.injective)
      (by simpa using Fintype.card_le_of_injective g g.injective)
    cases σ with
    | mk m hm p =>
      cases π with
      | mk n hn q =>
        dsimp at hsz; subst hsz
        have hid : (f : Fin m → Fin m) = id := f.strictMono.eq_id
        congr 1
        refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
        have hi : f i = i := congrFun hid i
        have hj : f j = j := congrFun hid j
        simpa [hi, hj] using (f.perm_apply_lt_iff i j).symm

theorem le_iff_nonempty_embedding {σ π : PatternPerm} :
    σ ≤ π ↔ Nonempty (PatternEmbedding σ π) := Iff.rfl

/-- Pattern containment `σ ≤ π` holds iff `σ` is an induced subpermutation of `π`. -/
theorem le_iff_exists_subperm {σ π : PatternPerm} :
    σ ≤ π ↔ ∃ (S : Finset (Fin π.size)) (hS : S.Nonempty), π.subperm S hS = σ :=
  ⟨fun ⟨f⟩ ↦ ⟨f.img, f.img_nonempty, subperm_img_eq f⟩,
   fun ⟨S, hS, h⟩ ↦ h ▸ ⟨π.subpermEmbedding S hS⟩⟩

/-- Pattern containment is monotone in permutation size. -/
theorem size_le_of_le {σ π : PatternPerm} (h : σ ≤ π) : σ.size ≤ π.size := by
  rcases h with ⟨f⟩; simpa using Fintype.card_le_of_injective f f.injective

/-- If `σ ≤ π` and `|π| ≤ |σ|`, then `σ = π`. -/
theorem eq_of_le_of_size_le {σ π : PatternPerm} (hle : σ ≤ π) (hsz : π.size ≤ σ.size) :
    σ = π := by
  rcases hle with ⟨f⟩
  have heq : σ.size = π.size := le_antisymm (size_le_of_le ⟨f⟩) hsz
  have himg : f.img = Finset.univ :=
    Finset.eq_univ_of_card f.img (by rw [f.card_img, heq, Fintype.card_fin])
  have huniv : (Finset.univ : Finset (Fin π.size)).Nonempty := himg ▸ f.img_nonempty
  have hsub : π.subperm f.img f.img_nonempty = π.subperm Finset.univ huniv := by congr 1
  rw [← subperm_img_eq f, hsub, subperm_univ]

/-- Strict containment `σ < π` is equivalent to `σ ≤ π` with strictly smaller size. -/
theorem lt_iff_le_and_size_lt {σ π : PatternPerm} : σ < π ↔ σ ≤ π ∧ σ.size < π.size :=
  ⟨fun h ↦ ⟨h.le, lt_of_le_of_ne (size_le_of_le h.le) fun heq ↦
    h.ne (eq_of_le_of_size_le h.le heq.ge)⟩,
   fun ⟨hle, hlt⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hlt.ne (congrArg size heq)⟩

/-- Strict pattern containment implies strictly smaller size. -/
theorem size_lt_of_lt {σ π : PatternPerm} (h : σ < π) : σ.size < π.size :=
  (lt_iff_le_and_size_lt.mp h).2

/-- Every induced subpermutation of `π` is contained in `π`. -/
theorem subperm_le (π : PatternPerm) (S : Finset (Fin π.size)) (hS : S.Nonempty) :
    π.subperm S hS ≤ π := ⟨π.subpermEmbedding S hS⟩

/-- If an embedding `f : PatternEmbedding σ π` has image contained in `S`, then
`σ ≤ π.subperm S hS`. -/
theorem le_subperm_of_img_subset {σ π : PatternPerm} {S : Finset (Fin π.size)} (hS : S.Nonempty)
    (f : PatternEmbedding σ π) (hsub : f.img ⊆ S) : σ ≤ π.subperm S hS := by
  let g : Fin σ.size → Fin S.card := fun i ↦
    (S.orderIsoOfFin rfl).symm ⟨f i, hsub (PatternEmbedding.mem_img.mpr ⟨i, rfl⟩)⟩
  have hg : StrictMono g := fun _ _ hij ↦
    (S.orderIsoOfFin rfl).symm.strictMono (show (⟨f _, _⟩ : S) < ⟨f _, _⟩ from f.strictMono hij)
  refine ⟨⟨OrderEmbedding.ofStrictMono g hg, fun i j ↦ ?_⟩⟩
  have hgi : enumFinset S (g i) = f i := by
    rw [enumFinset_eq_orderEmbOfFin]
    change ((S.orderIsoOfFin rfl (g i) : S) : Fin π.size) = f i; simp [g]
  have hgj : enumFinset S (g j) = f j := by
    rw [enumFinset_eq_orderEmbOfFin]
    change ((S.orderIsoOfFin rfl (g j) : S) : Fin π.size) = f j; simp [g]
  refine (isOrderIsomorphic_subperm π S hS (g i) (g j)).trans ?_
  dsimp only; rw [hgi, hgj]; exact f.perm_apply_lt_iff i j

/-- There is a pattern embedding of `σ` into `π` iff `embeddingCount σ π > 0`. -/
theorem embeddingCount_pos_iff {σ π : PatternPerm} : 0 < embeddingCount σ π ↔ σ ≤ π := by
  rw [embeddingCount, Finset.card_pos, le_iff_nonempty_embedding]
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, mem_embeddings f⟩⟩

/-- If `σ` is not contained in `π`, then there are zero embeddings of `σ` into `π`. -/
theorem embeddingCount_eq_zero_of_not_le {σ π : PatternPerm} (h : ¬ σ ≤ π) :
    embeddingCount σ π = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ h (embeddingCount_pos_iff.mp hp))

/-- If `|π| < |σ|`, then there are zero embeddings of `σ` into `π`. -/
theorem embeddingCount_eq_zero_of_size_lt {σ π : PatternPerm} (h : π.size < σ.size) :
    embeddingCount σ π = 0 :=
  embeddingCount_eq_zero_of_not_le (fun hle ↦ not_le_of_gt h (size_le_of_le hle))

/-- Computable decidability of pattern containment `σ ≤ π`. -/
instance instDecidableLE : DecidableLE PatternPerm := fun σ π ↦
  decidable_of_iff (0 < embeddingCount σ π) embeddingCount_pos_iff

/-- Computable decidability of strict pattern containment `σ < π`. -/
instance instDecidableLT : DecidableLT PatternPerm := fun σ π ↦
  decidable_of_iff (σ ≤ π ∧ σ.size < π.size) lt_iff_le_and_size_lt.symm

/-- The finite principal lower set `{σ | σ ≤ π}` of all subpermutations of `π`. -/
def lowerSetFinset (π : PatternPerm) : Finset PatternPerm :=
  ((Finset.univ : Finset (Fin π.size)).powerset.erase ∅).attach.image
    fun S ↦ π.subperm S.val (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp S.property).1)

@[simp, grind =] theorem mem_lowerSetFinset {σ π : PatternPerm} :
    σ ∈ lowerSetFinset π ↔ σ ≤ π := by
  simp only [lowerSetFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true, le_iff_exists_subperm]
  exact ⟨fun ⟨S, hne, h⟩ ↦ ⟨S, Finset.ne_empty_iff_nonempty.mp hne, h⟩,
    fun ⟨S, hS, h⟩ ↦ ⟨S, hS.ne_empty, h⟩⟩

/-- Computable `LocallyFiniteOrder` instance on `PatternPerm`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder PatternPerm where
  finsetIcc σ π := (lowerSetFinset π).filter (σ ≤ ·)
  finsetIco σ π := (lowerSetFinset π).filter (fun τ ↦ σ ≤ τ ∧ τ < π)
  finsetIoc σ π := (lowerSetFinset π).filter (σ < ·)
  finsetIoo σ π := (lowerSetFinset π).filter (fun τ ↦ σ < τ ∧ τ < π)
  finset_mem_Icc _ _ _ := by simp only [Finset.mem_filter, mem_lowerSetFinset]; tauto
  finset_mem_Ico _ _ _ := by
    simp only [Finset.mem_filter, mem_lowerSetFinset]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.le, h1, h2⟩⟩
  finset_mem_Ioc _ _ _ := by simp only [Finset.mem_filter, mem_lowerSetFinset]; tauto
  finset_mem_Ioo _ _ _ := by
    simp only [Finset.mem_filter, mem_lowerSetFinset]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.le, h1, h2⟩⟩

/-- A permutation `π` avoids a pattern `σ` when `σ` is not contained in `π`. -/
def Avoids (π σ : PatternPerm) : Prop := ¬ σ ≤ π

@[simp, grind =] theorem avoids_iff {π σ : PatternPerm} : π.Avoids σ ↔ ¬ σ ≤ π := Iff.rfl

/-- Computable decidability of pattern avoidance. -/
instance instDecidableAvoids (π σ : PatternPerm) : Decidable (π.Avoids σ) :=
  inferInstanceAs (Decidable (¬ σ ≤ π))

/-- Avoidance is closed downward in the host permutation. -/
theorem Avoids.anti_left {τ π σ : PatternPerm} (hπ : π.Avoids σ) (hτπ : τ ≤ π) : τ.Avoids σ :=
  fun hστ ↦ hπ (hστ.trans hτπ)

/-- Avoidance is closed upward in the forbidden pattern. -/
theorem Avoids.mono_right {π σ τ : PatternPerm} (hπ : π.Avoids σ) (hστ : σ ≤ τ) : π.Avoids τ :=
  fun hτπ ↦ hπ (hστ.trans hτπ)

end PartialOrder

section CanonicalPatterns

/-- The increasing (identity) permutation `12...n` of size `n > 0`. -/
def increasingPerm (n : ℕ) (hn : 0 < n) : PatternPerm := ofPerm hn 1

@[simp, grind =] theorem size_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).size = n := rfl

@[simp, grind =] theorem perm_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).perm = 1 := rfl

/-- The decreasing permutation `n...21` of size `n > 0`. -/
def decreasingPerm (n : ℕ) (hn : 0 < n) : PatternPerm := ofPerm hn Fin.revPerm

@[simp, grind =] theorem size_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).size = n := rfl

@[simp, grind =] theorem perm_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).perm = Fin.revPerm := rfl

/-- The unique permutation `1` of size `1`. -/
def perm1 : PatternPerm := increasingPerm 1 (by decide)

/-- The increasing permutation `12` of size `2`. -/
def perm12 : PatternPerm := increasingPerm 2 (by decide)

/-- The decreasing permutation `21` of size `2`. -/
def perm21 : PatternPerm := decreasingPerm 2 (by decide)

/-- The increasing permutation `123` of size `3`. -/
def perm123 : PatternPerm := increasingPerm 3 (by decide)

/-- The decreasing permutation `321` of size `3`. -/
def perm321 : PatternPerm := decreasingPerm 3 (by decide)

@[simp, grind =] theorem size_perm1 : perm1.size = 1 := rfl

@[simp, grind =] theorem size_perm12 : perm12.size = 2 := rfl

@[simp, grind =] theorem size_perm21 : perm21.size = 2 := rfl

@[simp, grind =] theorem size_perm123 : perm123.size = 3 := rfl

@[simp, grind =] theorem size_perm321 : perm321.size = 3 := rfl

@[simp, grind =] theorem increasingPerm_one (hn : 0 < 1) : increasingPerm 1 hn = perm1 := rfl

@[simp, grind =] theorem decreasingPerm_one (hn : 0 < 1) : decreasingPerm 1 hn = perm1 :=
  eq_of_size_eq rfl fun i ↦ by fin_cases i; rfl

/-- Increasing permutations are ordered by size. -/
theorem increasingPerm_le_increasingPerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    increasingPerm a ha ≤ increasingPerm b hb :=
  ⟨{ toOrderEmbedding := Fin.castLEOrderEmb hab
     orderIso_values _ _ := Fin.castLE_lt_castLE_iff hab }⟩

/-- Decreasing permutations are ordered by size. -/
theorem decreasingPerm_le_decreasingPerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    decreasingPerm a ha ≤ decreasingPerm b hb :=
  ⟨{ toOrderEmbedding := Fin.castLEOrderEmb hab
     orderIso_values i j := by
       change (Fin.castLE hab i).rev < (Fin.castLE hab j).rev ↔ i.rev < j.rev
       rw [Fin.rev_lt_rev, Fin.rev_lt_rev]
       exact Fin.castLE_lt_castLE_iff hab }⟩

/-- The permutation `1` is contained in every permutation `π`. -/
theorem perm1_le (π : PatternPerm) : perm1 ≤ π :=
  ⟨{ toOrderEmbedding := OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, π.size_pos⟩)
       (fun i j hij ↦ by have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; omega)
     orderIso_values i j := by
       have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt
       have hij : i = j := Fin.ext (by omega)
       subst hij
       exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩ }⟩

/-- Any permutation of size `1` equals `perm1`. -/
theorem eq_perm1_of_size_eq_one {π : PatternPerm} (h : π.size = 1) : π = perm1 :=
  eq_of_size_eq h fun i ↦ by
    have h1 : (π.perm i).val < 1 := h ▸ (π.perm i).isLt
    have h2 : (perm1.perm (i.cast h)).val < 1 := (perm1.perm (i.cast h)).isLt
    omega

/-- `perm1` is the least element of the permutation pattern poset. -/
instance instOrderBot : OrderBot PatternPerm where bot := perm1; bot_le := perm1_le

@[simp, grind =] theorem bot_eq_perm1 : (⊥ : PatternPerm) = perm1 := rfl

/-- Computable `LocallyFiniteOrderBot` instance on `PatternPerm`. -/
instance instLocallyFiniteOrderBot : LocallyFiniteOrderBot PatternPerm where
  finsetIic π := lowerSetFinset π
  finsetIio π := (lowerSetFinset π).filter (· < π)
  finset_mem_Iic _ _ := mem_lowerSetFinset
  finset_mem_Iio _ _ := by
    simp only [Finset.mem_filter, mem_lowerSetFinset]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.le, h⟩⟩

/-- `PatternPerm` is nontrivial, witnessed by `perm1 ≠ perm12`. -/
instance instNontrivial : Nontrivial PatternPerm := ⟨⟨perm1, perm12, by decide⟩⟩

end CanonicalPatterns

section DihedralSymmetries

/-- Reversal `πʳ` of a permutation: `(πʳ)(i) = π(|π| - 1 - i)`. -/
def reverse (π : PatternPerm) : PatternPerm := ofPerm π.size_pos (Fin.revPerm.trans π.perm)

/-- Complement `πᶜ` of a permutation: `(πᶜ)(i) = |π| - 1 - π(i)`. -/
def complement (π : PatternPerm) : PatternPerm := ofPerm π.size_pos (π.perm.trans Fin.revPerm)

/-- Reverse-complement `πʳᶜ` of a permutation: `(πʳᶜ)(i) = |π| - 1 - π(|π| - 1 - i)`. -/
def revComplement (π : PatternPerm) : PatternPerm := π.reverse.complement

/-- Inverse `π⁻¹` of a permutation. -/
def inv (π : PatternPerm) : PatternPerm := ofPerm π.size_pos π.perm.symm

theorem revComplement_def (π : PatternPerm) : π.revComplement = π.reverse.complement := rfl

@[simp, grind =] theorem size_reverse (π : PatternPerm) : π.reverse.size = π.size := rfl

@[simp, grind =] theorem size_complement (π : PatternPerm) : π.complement.size = π.size := rfl

@[simp, grind =] theorem size_revComplement (π : PatternPerm) : π.revComplement.size = π.size := rfl

@[simp, grind =] theorem size_inv (π : PatternPerm) : π.inv.size = π.size := rfl

@[grind =] theorem perm_reverse_apply (π : PatternPerm) (i : Fin π.size) :
    π.reverse.perm i = π.perm i.rev := rfl

@[grind =] theorem perm_complement_apply (π : PatternPerm) (i : Fin π.size) :
    π.complement.perm i = (π.perm i).rev := rfl

@[grind =] theorem perm_revComplement_apply (π : PatternPerm) (i : Fin π.size) :
    π.revComplement.perm i = (π.perm i.rev).rev := rfl

@[grind =] theorem perm_inv_apply (π : PatternPerm) (i : Fin π.size) :
    π.inv.perm i = π.perm.symm i := rfl

@[grind =] theorem perm_inv_apply_perm (π : PatternPerm) (i : Fin π.size) :
    π.inv.perm (π.perm i) = i := π.perm.symm_apply_apply i

@[grind =] theorem perm_apply_perm_inv (π : PatternPerm) (i : Fin π.size) :
    π.perm (π.inv.perm i) = i := π.perm.apply_symm_apply i

@[simp, grind =] theorem reverse_reverse (π : PatternPerm) : π.reverse.reverse = π :=
  congrArg (ofPerm π.size_pos) (by
    ext i; change (π.perm i.rev.rev).val = (π.perm i).val; rw [Fin.rev_rev])

@[simp, grind =] theorem complement_complement (π : PatternPerm) : π.complement.complement = π :=
  congrArg (ofPerm π.size_pos) (by
    ext i; change (π.perm i).rev.rev.val = (π.perm i).val; rw [Fin.rev_rev])

/-- Reversal and complement commute. -/
theorem reverse_complement (π : PatternPerm) : π.reverse.complement = π.complement.reverse :=
  congrArg (ofPerm π.size_pos) (by ext i; rfl)

@[simp, grind =] theorem revComplement_revComplement (π : PatternPerm) :
    π.revComplement.revComplement = π :=
  congrArg (ofPerm π.size_pos) (by
    ext i; change ((π.perm i.rev.rev).rev.rev).val = (π.perm i).val
    rw [Fin.rev_rev, Fin.rev_rev])

@[simp, grind =] theorem inv_inv (π : PatternPerm) : π.inv.inv = π :=
  congrArg (ofPerm π.size_pos) (by ext i; rfl)

/-- Taking the inverse intertwines reversal and complement. -/
theorem inv_reverse (π : PatternPerm) : π.reverse.inv = π.inv.complement :=
  congrArg (ofPerm π.size_pos) (by ext i; rfl)

/-- Taking the inverse intertwines complement and reversal. -/
theorem inv_complement (π : PatternPerm) : π.complement.inv = π.inv.reverse :=
  congrArg (ofPerm π.size_pos) (by ext i; rfl)

@[simp, grind =] theorem reverse_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).reverse = decreasingPerm n hn := congrArg (ofPerm hn) (by ext i; rfl)

@[simp, grind =] theorem reverse_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).reverse = increasingPerm n hn :=
  congrArg (ofPerm hn) (by ext i; change i.rev.rev.val = i.val; rw [Fin.rev_rev])

@[simp, grind =] theorem complement_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).complement = decreasingPerm n hn := congrArg (ofPerm hn) (by ext i; rfl)

@[simp, grind =] theorem complement_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).complement = increasingPerm n hn :=
  congrArg (ofPerm hn) (by ext i; change i.rev.rev.val = i.val; rw [Fin.rev_rev])

@[simp, grind =] theorem revComplement_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).revComplement = increasingPerm n hn :=
  congrArg (ofPerm hn) (by ext i; change i.rev.rev.val = i.val; rw [Fin.rev_rev])

@[simp, grind =] theorem revComplement_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).revComplement = decreasingPerm n hn :=
  congrArg (ofPerm hn) (by ext i; change i.rev.rev.rev.val = i.rev.val; rw [Fin.rev_rev])

@[simp, grind =] theorem inv_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).inv = increasingPerm n hn := congrArg (ofPerm hn) (by ext i; rfl)

@[simp, grind =] theorem inv_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).inv = decreasingPerm n hn := congrArg (ofPerm hn) (by ext i; rfl)

@[simp, grind =] theorem reverse_perm1 : perm1.reverse = perm1 := by decide

@[simp, grind =] theorem complement_perm1 : perm1.complement = perm1 := by decide

@[simp, grind =] theorem revComplement_perm1 : perm1.revComplement = perm1 := by decide

@[simp, grind =] theorem inv_perm1 : perm1.inv = perm1 := by decide

@[simp, grind =] theorem reverse_perm12 : perm12.reverse = perm21 := by decide

@[simp, grind =] theorem reverse_perm21 : perm21.reverse = perm12 := by decide

@[simp, grind =] theorem complement_perm12 : perm12.complement = perm21 := by decide

@[simp, grind =] theorem complement_perm21 : perm21.complement = perm12 := by decide

@[simp, grind =] theorem revComplement_perm12 : perm12.revComplement = perm12 := by decide

@[simp, grind =] theorem revComplement_perm21 : perm21.revComplement = perm21 := by decide

@[simp, grind =] theorem inv_perm12 : perm12.inv = perm12 := by decide

@[simp, grind =] theorem inv_perm21 : perm21.inv = perm21 := by decide

/-- Bijection between embeddings of `σ` into `π` and embeddings of `σʳ` into `πʳ`. -/
def reverseEmbeddingEquiv (σ π : PatternPerm) :
    PatternEmbedding σ π ≃ PatternEmbedding σ.reverse π.reverse where
  toFun f :=
    { toOrderEmbedding := OrderEmbedding.ofStrictMono (fun i : Fin σ.size ↦ (f i.rev).rev)
        fun _ _ hij ↦ Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hij))
      orderIso_values i j := by
        change π.perm ((f i.rev).rev.rev) < π.perm ((f j.rev).rev.rev) ↔
          σ.perm i.rev < σ.perm j.rev
        rw [Fin.rev_rev, Fin.rev_rev]; exact f.perm_apply_lt_iff i.rev j.rev }
  invFun g :=
    { toOrderEmbedding := OrderEmbedding.ofStrictMono (fun i : Fin σ.size ↦ (g i.rev).rev)
        fun _ _ hij ↦ Fin.rev_lt_rev.mpr (g.strictMono (Fin.rev_lt_rev.mpr hij))
      orderIso_values i j := by
        have h : π.perm (g i.rev).rev < π.perm (g j.rev).rev ↔
            σ.perm i.rev.rev < σ.perm j.rev.rev := g.perm_apply_lt_iff i.rev j.rev
        rwa [Fin.rev_rev, Fin.rev_rev] at h }
  left_inv f := PatternEmbedding.ext fun i ↦ by
    change ((f i.rev.rev).rev).rev = f i; rw [Fin.rev_rev, Fin.rev_rev]
  right_inv g := PatternEmbedding.ext fun i ↦ by
    change ((g i.rev.rev).rev).rev = g i; rw [Fin.rev_rev, Fin.rev_rev]

/-- Bijection between embeddings of `σ` into `π` and embeddings of `σᶜ` into `πᶜ`. -/
def complementEmbeddingEquiv (σ π : PatternPerm) :
    PatternEmbedding σ π ≃ PatternEmbedding σ.complement π.complement where
  toFun f :=
    { toOrderEmbedding := f.toOrderEmbedding
      orderIso_values i j := by
        change (π.perm (f i)).rev < (π.perm (f j)).rev ↔ (σ.perm i).rev < (σ.perm j).rev
        rw [Fin.rev_lt_rev, Fin.rev_lt_rev]; exact f.perm_apply_lt_iff j i }
  invFun g :=
    { toOrderEmbedding := g.toOrderEmbedding
      orderIso_values i j := by
        have h : (π.perm (g j)).rev < (π.perm (g i)).rev ↔ (σ.perm j).rev < (σ.perm i).rev :=
          g.perm_apply_lt_iff j i
        rwa [Fin.rev_lt_rev, Fin.rev_lt_rev] at h }
  left_inv _ := PatternEmbedding.ext fun _ ↦ rfl
  right_inv _ := PatternEmbedding.ext fun _ ↦ rfl

/-- Bijection between embeddings of `σ` into `π` and embeddings of `σʳᶜ` into `πʳᶜ`. -/
def revComplementEmbeddingEquiv (σ π : PatternPerm) :
    PatternEmbedding σ π ≃ PatternEmbedding σ.revComplement π.revComplement :=
  (reverseEmbeddingEquiv σ π).trans (complementEmbeddingEquiv σ.reverse π.reverse)

/-- Bijection between embeddings of `σ` into `π` and embeddings of `σ⁻¹` into `π⁻¹`. -/
def invEmbeddingEquiv (σ π : PatternPerm) :
    PatternEmbedding σ π ≃ PatternEmbedding σ.inv π.inv where
  toFun f :=
    { toOrderEmbedding := OrderEmbedding.ofStrictMono
        (fun i : Fin σ.size ↦ π.perm (f (σ.perm.symm i))) fun i j hij ↦ by
          let i' : Fin σ.size := i; let j' : Fin σ.size := j
          change π.perm (f (σ.perm.symm i')) < π.perm (f (σ.perm.symm j'))
          rw [f.perm_apply_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hij
      orderIso_values i j := by
        let i' : Fin σ.size := i; let j' : Fin σ.size := j
        change π.perm.symm (π.perm (f (σ.perm.symm i'))) <
          π.perm.symm (π.perm (f (σ.perm.symm j'))) ↔ σ.perm.symm i' < σ.perm.symm j'
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact f.toOrderEmbedding.lt_iff_lt }
  invFun g :=
    { toOrderEmbedding := OrderEmbedding.ofStrictMono
        (fun i : Fin σ.size ↦ π.perm.symm (g (σ.perm i))) fun i j hij ↦ by
          have h : π.perm.symm (g (σ.perm i)) < π.perm.symm (g (σ.perm j)) ↔
              σ.perm.symm (σ.perm i) < σ.perm.symm (σ.perm j) :=
            g.perm_apply_lt_iff (σ.perm i) (σ.perm j)
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h; exact h.mpr hij
      orderIso_values i j := by
        let gi : Fin π.size := g (σ.perm i); let gj : Fin π.size := g (σ.perm j)
        change π.perm (π.perm.symm gi) < π.perm (π.perm.symm gj) ↔ σ.perm i < σ.perm j
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact g.toOrderEmbedding.lt_iff_lt }
  left_inv f := PatternEmbedding.ext fun i ↦ by
    change π.perm.symm (π.perm (f (σ.perm.symm (σ.perm i)))) = f i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv g := PatternEmbedding.ext fun i ↦ by
    let ii : Fin σ.size := i
    have h1 : σ.perm (σ.perm.symm ii) = ii := Equiv.apply_symm_apply σ.perm ii
    let gi : Fin π.size := g (σ.perm (σ.perm.symm ii))
    have h2 : π.perm (π.perm.symm gi) = gi := Equiv.apply_symm_apply π.perm gi
    change π.perm (π.perm.symm gi) = g ii
    rw [h2]
    exact congrArg (fun x : Fin σ.inv.size ↦ g x) h1

/-- Reversal as an order automorphism of the permutation pattern poset. -/
def reverseOrderIso : PatternPerm ≃o PatternPerm where
  toFun := reverse; invFun := reverse
  left_inv := reverse_reverse; right_inv := reverse_reverse
  map_rel_iff' := (reverseEmbeddingEquiv _ _).nonempty_congr.symm

@[simp, grind =] theorem reverseOrderIso_apply (π : PatternPerm) :
    reverseOrderIso π = π.reverse := rfl

@[simp, grind =] theorem reverseOrderIso_symm_apply (π : PatternPerm) :
    reverseOrderIso.symm π = π.reverse := rfl

/-- Complement as an order automorphism of the permutation pattern poset. -/
def complementOrderIso : PatternPerm ≃o PatternPerm where
  toFun := complement; invFun := complement
  left_inv := complement_complement; right_inv := complement_complement
  map_rel_iff' := (complementEmbeddingEquiv _ _).nonempty_congr.symm

@[simp, grind =] theorem complementOrderIso_apply (π : PatternPerm) :
    complementOrderIso π = π.complement := rfl

@[simp, grind =] theorem complementOrderIso_symm_apply (π : PatternPerm) :
    complementOrderIso.symm π = π.complement := rfl

/-- Reverse-complement as an order automorphism of the permutation pattern poset. -/
def revComplementOrderIso : PatternPerm ≃o PatternPerm where
  toFun := revComplement; invFun := revComplement
  left_inv := revComplement_revComplement; right_inv := revComplement_revComplement
  map_rel_iff' := (revComplementEmbeddingEquiv _ _).nonempty_congr.symm

@[simp, grind =] theorem revComplementOrderIso_apply (π : PatternPerm) :
    revComplementOrderIso π = π.revComplement := rfl

@[simp, grind =] theorem revComplementOrderIso_symm_apply (π : PatternPerm) :
    revComplementOrderIso.symm π = π.revComplement := rfl

/-- Inversion as an order automorphism of the permutation pattern poset. -/
def invOrderIso : PatternPerm ≃o PatternPerm where
  toFun := inv; invFun := inv
  left_inv := inv_inv; right_inv := inv_inv
  map_rel_iff' := (invEmbeddingEquiv _ _).nonempty_congr.symm

@[simp, grind =] theorem invOrderIso_apply (π : PatternPerm) : invOrderIso π = π.inv := rfl

@[simp, grind =] theorem invOrderIso_symm_apply (π : PatternPerm) :
    invOrderIso.symm π = π.inv := rfl

/-- Reversal preserves pattern embedding counts. -/
@[simp, grind =] theorem embeddingCount_reverse (σ π : PatternPerm) :
    embeddingCount σ.reverse π.reverse = embeddingCount σ π :=
  (Fintype.card_congr (reverseEmbeddingEquiv σ π)).symm

/-- Complement preserves pattern embedding counts. -/
@[simp, grind =] theorem embeddingCount_complement (σ π : PatternPerm) :
    embeddingCount σ.complement π.complement = embeddingCount σ π :=
  (Fintype.card_congr (complementEmbeddingEquiv σ π)).symm

/-- Reverse-complement preserves pattern embedding counts. -/
@[simp, grind =] theorem embeddingCount_revComplement (σ π : PatternPerm) :
    embeddingCount σ.revComplement π.revComplement = embeddingCount σ π :=
  (Fintype.card_congr (revComplementEmbeddingEquiv σ π)).symm

/-- Inversion preserves pattern embedding counts. -/
@[simp, grind =] theorem embeddingCount_inv (σ π : PatternPerm) :
    embeddingCount σ.inv π.inv = embeddingCount σ π :=
  (Fintype.card_congr (invEmbeddingEquiv σ π)).symm

end DihedralSymmetries

section DirectSumAndAppendTop

/-- The direct sum `σ ⊕ τ` of two permutations, placing `σ` on the lower block and `τ` shifted up
on the upper block. -/
def directSum (σ τ : PatternPerm) : PatternPerm :=
  ofPerm (Nat.add_pos_left σ.size_pos τ.size)
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr σ.perm τ.perm).trans finSumFinEquiv))

@[simp, grind =] theorem size_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).size = σ.size + τ.size := rfl

@[grind =] theorem perm_directSum_castAdd (σ τ : PatternPerm) (i : Fin σ.size) :
    (σ.directSum τ).perm (Fin.castAdd τ.size i) = Fin.castAdd τ.size (σ.perm i) := by
  change finSumFinEquiv (Equiv.sumCongr σ.perm τ.perm (finSumFinEquiv.symm (Fin.castAdd τ.size i)))
    = Fin.castAdd τ.size (σ.perm i)
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl

@[grind =] theorem perm_directSum_natAdd (σ τ : PatternPerm) (j : Fin τ.size) :
    (σ.directSum τ).perm (Fin.natAdd σ.size j) = Fin.natAdd σ.size (τ.perm j) := by
  change finSumFinEquiv (Equiv.sumCongr σ.perm τ.perm (finSumFinEquiv.symm (Fin.natAdd σ.size j)))
    = Fin.natAdd σ.size (τ.perm j)
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl

theorem val_perm_directSum (σ τ : PatternPerm) (x : Fin (σ.directSum τ).size) :
    ((σ.directSum τ).perm x).val =
      if h : x.val < σ.size then (σ.perm ⟨x.val, h⟩).val
      else σ.size + (τ.perm ⟨x.val - σ.size,
        by have := x.isLt; simp only [size_directSum] at this; omega⟩).val := by
  have hxlt : x.val < σ.size + τ.size := x.isLt
  split_ifs with h
  · have hx : x = Fin.castAdd τ.size ⟨x.val, h⟩ := Fin.ext rfl
    have heq : (σ.directSum τ).perm x = Fin.castAdd τ.size (σ.perm ⟨x.val, h⟩) :=
      (congrArg (σ.directSum τ).perm hx).trans (perm_directSum_castAdd σ τ ⟨x.val, h⟩)
    rw [heq]; rfl
  · have hx : x = Fin.natAdd σ.size ⟨x.val - σ.size, by omega⟩ := Fin.ext (by simp; omega)
    have heq : (σ.directSum τ).perm x =
        Fin.natAdd σ.size (τ.perm ⟨x.val - σ.size, by omega⟩) :=
      (congrArg (σ.directSum τ).perm hx).trans
        (perm_directSum_natAdd σ τ ⟨x.val - σ.size, by omega⟩)
    rw [heq]; rfl

/-- The left summand is contained in the direct sum. -/
theorem le_directSum_left (σ τ : PatternPerm) : σ ≤ σ.directSum τ :=
  ⟨{ toOrderEmbedding := Fin.castAddOrderEmb τ.size
     orderIso_values i j := by
       change (σ.directSum τ).perm (Fin.castAdd τ.size i) <
         (σ.directSum τ).perm (Fin.castAdd τ.size j) ↔ σ.perm i < σ.perm j
       rw [perm_directSum_castAdd, perm_directSum_castAdd]
       exact (Fin.strictMono_castAdd τ.size).lt_iff_lt }⟩

/-- The right summand is contained in the direct sum. -/
theorem le_directSum_right (σ τ : PatternPerm) : τ ≤ σ.directSum τ :=
  ⟨{ toOrderEmbedding := Fin.natAddOrderEmb σ.size
     orderIso_values i j := by
       change (σ.directSum τ).perm (Fin.natAdd σ.size i) <
         (σ.directSum τ).perm (Fin.natAdd σ.size j) ↔ τ.perm i < τ.perm j
       rw [perm_directSum_natAdd, perm_directSum_natAdd]
       exact Fin.natAdd_lt_natAdd_iff σ.size }⟩

/-- Direct sum is monotone in both arguments. -/
theorem directSum_mono {σ₁ σ₂ τ₁ τ₂ : PatternPerm} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁.directSum τ₁ ≤ σ₂.directSum τ₂ := by
  rcases hσ with ⟨f⟩; rcases hτ with ⟨g⟩
  let hfun : Fin (σ₁.size + τ₁.size) → Fin (σ₂.size + τ₂.size) := fun x ↦
    if hx : x.val < σ₁.size then Fin.castAdd τ₂.size (f ⟨x.val, hx⟩)
    else Fin.natAdd σ₂.size (g ⟨x.val - σ₁.size, by omega⟩)
  have hsm : StrictMono hfun := fun x y hxy ↦ by
    rw [Fin.lt_def] at hxy ⊢
    dsimp only [hfun]
    split_ifs with hx hy hy
    · exact f.strictMono (Fin.lt_def.mpr hxy)
    · have := (f ⟨x.val, hx⟩).isLt; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
    · omega
    · simp only [Fin.val_natAdd]
      exact Nat.add_lt_add_left (g.strictMono (Fin.lt_def.mpr (by simp; omega))) _
  refine ⟨⟨OrderEmbedding.ofStrictMono hfun hsm, fun x y ↦ ?_⟩⟩
  change ((σ₂.directSum τ₂).perm (hfun x)).val < ((σ₂.directSum τ₂).perm (hfun y)).val ↔
    ((σ₁.directSum τ₁).perm x).val < ((σ₁.directSum τ₁).perm y).val
  rw [val_perm_directSum σ₁ τ₁ x, val_perm_directSum σ₁ τ₁ y]
  dsimp only [hfun]
  split_ifs with hx hy hy
  · rw [perm_directSum_castAdd, perm_directSum_castAdd]; exact f.perm_apply_lt_iff _ _
  · rw [perm_directSum_castAdd, perm_directSum_natAdd]
    have h1 := (σ₂.perm (f ⟨x.val, hx⟩)).isLt; have h2 := (σ₁.perm ⟨x.val, hx⟩).isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
  · rw [perm_directSum_natAdd, perm_directSum_castAdd]
    have h1 := (σ₂.perm (f ⟨y.val, hy⟩)).isLt; have h2 := (σ₁.perm ⟨y.val, hy⟩).isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
  · rw [perm_directSum_natAdd, perm_directSum_natAdd]
    simp only [Fin.val_natAdd, Nat.add_lt_add_iff_left]; exact g.perm_apply_lt_iff _ _

/-- Direct sum of permutations is associative. -/
theorem directSum_assoc (σ τ ρ : PatternPerm) :
    (σ.directSum τ).directSum ρ = σ.directSum (τ.directSum ρ) := by
  refine eq_of_size_eq (Nat.add_assoc _ _ _) fun x ↦ ?_
  have hx : x.val < σ.size + τ.size + ρ.size := x.isLt
  let y : Fin (σ.size + (τ.directSum ρ).size) := x.cast (Nat.add_assoc _ _ _)
  have hy : y.val = x.val := rfl
  have hL := val_perm_directSum (σ.directSum τ) ρ x
  have hR := val_perm_directSum σ (τ.directSum ρ) y
  refine hL.trans (Eq.trans ?_ hR.symm)
  by_cases h1 : x.val < σ.size
  · have h12 : x.val < (σ.directSum τ).size := by simp only [size_directSum]; omega
    have h1' : y.val < σ.size := hy ▸ h1
    rw [dite_eq_left h12, dite_eq_left h1', val_perm_directSum σ τ, dite_eq_left h1]
    rfl
  · by_cases h2 : x.val < σ.size + τ.size
    · have h12 : x.val < (σ.directSum τ).size := h2
      have h1' : ¬ y.val < σ.size := hy ▸ h1
      rw [dite_eq_left h12, dite_eq_right h1', val_perm_directSum σ τ, dite_eq_right h1,
        val_perm_directSum τ ρ, dite_eq_left (show y.val - σ.size < τ.size by omega)]
      rfl
    · have h12 : ¬ x.val < (σ.directSum τ).size := h2
      have h1' : ¬ y.val < σ.size := hy ▸ h1
      rw [dite_eq_right h12, dite_eq_right h1', val_perm_directSum τ ρ,
        dite_eq_right (show ¬ (y.val - σ.size < τ.size) by omega)]
      have heq : (⟨x.val - (σ.directSum τ).size, by simp only [size_directSum]; omega⟩ :
          Fin ρ.size) = ⟨(⟨y.val - σ.size, by simp only [size_directSum]; omega⟩ :
            Fin (τ.directSum ρ).size).val - τ.size, by dsimp; omega⟩ :=
        Fin.ext (by simp only [size_directSum, hy]; omega)
      rw [heq, size_directSum]; omega

/-- Append a new maximum element at the end of `π` (corresponding to `π ⊕ 1`): maps
`Fin.castSucc i ↦ Fin.castSucc (π.perm i)` and `Fin.last π.size ↦ Fin.last π.size`. -/
def appendTop (π : PatternPerm) : PatternPerm :=
  ofPerm (Nat.succ_pos π.size)
    { toFun := Fin.lastCases (Fin.last π.size) (fun i ↦ Fin.castSucc (π.perm i))
      invFun := Fin.lastCases (Fin.last π.size) (fun i ↦ Fin.castSucc (π.perm.symm i))
      left_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x
      right_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x }

@[simp, grind =] theorem size_appendTop (π : PatternPerm) : π.appendTop.size = π.size + 1 := rfl

@[grind =] theorem perm_appendTop_castSucc (π : PatternPerm) (i : Fin π.size) :
    π.appendTop.perm (Fin.castSucc i) = Fin.castSucc (π.perm i) := by
  change Fin.lastCases (motive := fun _ ↦ Fin (π.size + 1)) (Fin.last π.size)
    (fun j ↦ Fin.castSucc (π.perm j)) (Fin.castSucc i) = _
  simp only [Fin.lastCases_castSucc]

@[grind =] theorem perm_appendTop_last (π : PatternPerm) :
    π.appendTop.perm (Fin.last π.size) = Fin.last π.size := by
  change Fin.lastCases (motive := fun _ ↦ Fin (π.size + 1)) (Fin.last π.size)
    (fun j ↦ Fin.castSucc (π.perm j)) (Fin.last π.size) = _
  simp only [Fin.lastCases_last]

/-- Appending a top element coincides with taking the direct sum with `perm1`. -/
theorem directSum_perm1_eq_appendTop (π : PatternPerm) : π.directSum perm1 = π.appendTop := by
  refine eq_of_size_eq rfl fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · have hlast : Fin.last π.size = Fin.natAdd π.size (⟨0, by decide⟩ : Fin perm1.size) :=
      Fin.ext rfl
    change ((π.directSum perm1).perm (Fin.last π.size)).val =
      (π.appendTop.perm (Fin.last π.size)).val
    rw [hlast, perm_directSum_natAdd, ← hlast, perm_appendTop_last]; rfl
  · change ((π.directSum perm1).perm (Fin.castAdd perm1.size i)).val =
      (π.appendTop.perm (Fin.castSucc i)).val
    rw [perm_directSum_castAdd, perm_appendTop_castSucc]; rfl

/-- Every permutation is contained in `π.appendTop`. -/
theorem le_appendTop (π : PatternPerm) : π ≤ π.appendTop :=
  ⟨{ toOrderEmbedding := Fin.castSuccOrderEmb
     orderIso_values i j := by
       change π.appendTop.perm (Fin.castSucc i) < π.appendTop.perm (Fin.castSucc j) ↔
         π.perm i < π.perm j
       rw [perm_appendTop_castSucc, perm_appendTop_castSucc]
       exact Fin.castSucc_lt_castSucc_iff }⟩

/-- `appendTop` is injective. -/
theorem appendTop_injective : Function.Injective appendTop := by
  intro σ π h
  have hsz : σ.size = π.size := Nat.succ.inj (congrArg size h)
  refine eq_of_size_eq hsz fun i ↦ ?_
  have hval := (ext_iff.mp h).2 (Fin.castSucc i)
  have hcs : (Fin.castSucc i).cast (congrArg size h) = Fin.castSucc (i.cast hsz) := Fin.ext rfl
  rw [hcs, perm_appendTop_castSucc, perm_appendTop_castSucc] at hval
  exact hval

/-- Remove the final fixed maximum element of a permutation `σ` of size `> 1` satisfying
`σ(|σ| - 1) = |σ| - 1`. -/
def dropTop (σ : PatternPerm) (hsz : 1 < σ.size)
    (hfix : σ.perm ⟨σ.size - 1, by omega⟩ = ⟨σ.size - 1, by omega⟩) : PatternPerm :=
  have hlt_of_lt : ∀ i : Fin (σ.size - 1), (σ.perm ⟨i.val, by omega⟩).val < σ.size - 1 := fun i ↦ by
    have hne : (σ.perm ⟨i.val, by omega⟩).val ≠ σ.size - 1 := fun h ↦
      Nat.ne_of_lt i.isLt (congrArg Fin.val (σ.perm.injective ((Fin.ext h).trans hfix.symm)))
    have := (σ.perm ⟨i.val, by omega⟩).isLt; omega
  have hsymm_lt : ∀ i : Fin (σ.size - 1),
      (σ.perm.symm ⟨i.val, by omega⟩).val < σ.size - 1 := fun i ↦ by
    have hfix_s : σ.perm.symm ⟨σ.size - 1, by omega⟩ = ⟨σ.size - 1, by omega⟩ := by
      simpa using congrArg σ.perm.symm hfix.symm
    have hne : (σ.perm.symm ⟨i.val, by omega⟩).val ≠ σ.size - 1 := fun h ↦
      Nat.ne_of_lt i.isLt (congrArg Fin.val (σ.perm.symm.injective ((Fin.ext h).trans hfix_s.symm)))
    have := (σ.perm.symm ⟨i.val, by omega⟩).isLt; omega
  ofPerm (by omega)
    { toFun := fun i ↦ ⟨(σ.perm ⟨i.val, by omega⟩).val, hlt_of_lt i⟩
      invFun := fun i ↦ ⟨(σ.perm.symm ⟨i.val, by omega⟩).val, hsymm_lt i⟩
      left_inv := fun i ↦ Fin.ext <| by
        change (σ.perm.symm (σ.perm ⟨i.val, by omega⟩)).val = i.val; simp
      right_inv := fun i ↦ Fin.ext <| by
        change (σ.perm (σ.perm.symm ⟨i.val, by omega⟩)).val = i.val; simp }

@[simp, grind =] theorem size_dropTop (σ : PatternPerm) (hsz : 1 < σ.size)
    (hfix : σ.perm ⟨σ.size - 1, by omega⟩ = ⟨σ.size - 1, by omega⟩) :
    (σ.dropTop hsz hfix).size = σ.size - 1 := rfl

@[grind =] theorem val_perm_dropTop (σ : PatternPerm) (hsz : 1 < σ.size)
    (hfix : σ.perm ⟨σ.size - 1, by omega⟩ = ⟨σ.size - 1, by omega⟩) (i : Fin (σ.size - 1)) :
    ((σ.dropTop hsz hfix).perm i).val = (σ.perm ⟨i.val, by omega⟩).val := rfl

/-- Applying `appendTop` after `dropTop` recovers the original permutation. -/
theorem appendTop_dropTop (σ : PatternPerm) (hsz : 1 < σ.size)
    (hfix : σ.perm ⟨σ.size - 1, by omega⟩ = ⟨σ.size - 1, by omega⟩) :
    (σ.dropTop hsz hfix).appendTop = σ := by
  have hsz_eq : (σ.dropTop hsz hfix).appendTop.size = σ.size := by
    simp only [size_appendTop, size_dropTop]; omega
  refine eq_of_size_eq hsz_eq fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · have hcast : (Fin.last (σ.dropTop hsz hfix).size).cast hsz_eq =
        (⟨σ.size - 1, by omega⟩ : Fin σ.size) := Fin.ext rfl
    rw [perm_appendTop_last, hcast, hfix]; rfl
  · have hi : i.val < σ.size - 1 := i.isLt
    have hcast : (Fin.castSucc i).cast hsz_eq = (⟨i.val, by omega⟩ : Fin σ.size) := Fin.ext rfl
    rw [perm_appendTop_castSucc, hcast]; rfl

/-- Applying `dropTop` after `appendTop` recovers the original permutation. -/
theorem dropTop_appendTop (π : PatternPerm) :
    π.appendTop.dropTop (Nat.lt_add_of_pos_left π.size_pos) (perm_appendTop_last π) = π :=
  appendTop_injective (appendTop_dropTop _ _ _)

private theorem le_of_embedding_appendTop_lt {σ π : PatternPerm}
    (f : PatternEmbedding σ π.appendTop) (hlt : ∀ i : Fin σ.size, (f i).val < π.size) :
    σ ≤ π := by
  let g : Fin σ.size → Fin π.size := fun i ↦ ⟨(f i).val, hlt i⟩
  refine ⟨⟨OrderEmbedding.ofStrictMono g (fun _ _ hij ↦ f.strictMono hij), fun i j ↦ ?_⟩⟩
  have hfi : Fin.castSucc (g i) = f i := Fin.ext rfl
  have hfj : Fin.castSucc (g j) = f j := Fin.ext rfl
  have h1 : π.perm (g i) < π.perm (g j) ↔ π.appendTop.perm (f i) < π.appendTop.perm (f j) := by
    rw [← hfi, ← hfj, perm_appendTop_castSucc, perm_appendTop_castSucc]
    exact Fin.castSucc_lt_castSucc_iff.symm
  exact h1.trans (f.perm_apply_lt_iff i j)

/-- Exact characterization of patterns contained in `π.appendTop`: either `σ ≤ π`, or `σ` has the
form `τ.appendTop` for some `τ ≤ π`. -/
theorem le_appendTop_iff {σ π : PatternPerm} :
    σ ≤ π.appendTop ↔ σ ≤ π ∨ ∃ τ : PatternPerm, σ = τ.appendTop ∧ τ ≤ π := by
  constructor
  · rintro ⟨f⟩
    by_cases hsz1 : σ.size = 1
    · exact Or.inl ((eq_perm1_of_size_eq_one hsz1).symm ▸ perm1_le π)
    · have hsz : 1 < σ.size := by have := σ.size_pos; omega
      let lastσ : Fin σ.size := ⟨σ.size - 1, by omega⟩
      by_cases hlast : f lastσ = Fin.last π.size
      · have hfix : σ.perm lastσ = lastσ := by
          by_contra hne
          have hlt : σ.perm lastσ < lastσ :=
            lt_of_le_of_ne (by change (σ.perm lastσ).val ≤ σ.size - 1; omega) hne
          obtain ⟨j, hj⟩ := σ.perm.surjective lastσ
          have hf_lt : π.appendTop.perm (f lastσ) < π.appendTop.perm (f j) :=
            (f.perm_apply_lt_iff lastσ j).mpr (hj.symm ▸ hlt)
          rw [hlast, perm_appendTop_last] at hf_lt
          exact not_le_of_gt hf_lt (Fin.le_last _)
        refine Or.inr ⟨σ.dropTop hsz hfix, (appendTop_dropTop σ hsz hfix).symm, ?_⟩
        let f' : PatternEmbedding (σ.dropTop hsz hfix) π.appendTop :=
          { toOrderEmbedding := OrderEmbedding.ofStrictMono
              (fun i : Fin (σ.size - 1) ↦ f ⟨i.val, by omega⟩)
              (fun _ _ hij ↦ f.strictMono (Fin.lt_def.mpr hij))
            orderIso_values i j := by
              have hi : i.val < σ.size - 1 := i.isLt; have hj : j.val < σ.size - 1 := j.isLt
              exact f.perm_apply_lt_iff ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ }
        exact le_of_embedding_appendTop_lt f' fun i ↦ by
          have hi : i.val < σ.size - 1 := i.isLt
          exact Fin.lt_def.mp (hlast ▸ f.strictMono
            (show (⟨i.val, by omega⟩ : Fin σ.size) < lastσ from Fin.lt_def.mpr hi))
      · exact Or.inl <| le_of_embedding_appendTop_lt f fun i ↦
          Fin.lt_def.mp (lt_of_le_of_lt
            (f.toOrderEmbedding.monotone (show i.val ≤ σ.size - 1 by omega))
            (lt_of_le_of_ne (Fin.le_last _) hlast))
  · rintro (h | ⟨τ, rfl, hτ⟩)
    · exact h.trans (le_appendTop π)
    · rw [← directSum_perm1_eq_appendTop, ← directSum_perm1_eq_appendTop]
      exact directSum_mono hτ le_rfl

/-- Appending a top element is an order embedding on `PatternPerm`. -/
@[simp, grind =] theorem appendTop_le_appendTop_iff {σ π : PatternPerm} :
    σ.appendTop ≤ π.appendTop ↔ σ ≤ π := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [← directSum_perm1_eq_appendTop, ← directSum_perm1_eq_appendTop]
    exact directSum_mono h le_rfl⟩
  rcases le_appendTop_iff.mp h with hle | ⟨τ, heq, hτ⟩
  · exact (le_appendTop σ).trans hle
  · exact (appendTop_injective heq) ▸ hτ

end DirectSumAndAppendTop

section Witnesses

/-- Distinctness witness `perm1 ≠ perm12`. -/
theorem perm1_ne_perm12 : perm1 ≠ perm12 := by decide

/-- Distinctness witness `perm12 ≠ perm21`. -/
theorem perm12_ne_perm21 : perm12 ≠ perm21 := by decide

/-- Containment witness `21 ≤ 321`. -/
theorem perm21_le_perm321 : perm21 ≤ perm321 := by decide

/-- Non-containment witness `¬ (21 ≤ 12)`. -/
theorem not_perm21_le_perm12 : ¬ perm21 ≤ perm12 := by decide

/-- Positive avoidance witness: `123` avoids `21`. -/
theorem avoids_perm123_perm21 : perm123.Avoids perm21 := by rw [avoids_iff]; decide

/-- Negative avoidance witness: `321` does not avoid `21`. -/
theorem not_avoids_perm321_perm21 : ¬ perm321.Avoids perm21 := by rw [avoids_iff]; decide

end Witnesses

end PatternPerm

/-- Positive nontrivial witness for `IsOrderIsomorphic` on distinct sequences `Fin 2 → ℕ`. -/
theorem exists_isOrderIsomorphic_ne :
    ∃ (a b : Fin 2 → ℕ), a ≠ b ∧ IsOrderIsomorphic a b := by
  refine ⟨(fun i ↦ i.val), (fun i ↦ i.val + 1), fun h ↦ ?_, fun i j ↦ by simp⟩
  have := congrFun h 0; omega

/-- Negative nontrivial witness for `IsOrderIsomorphic` on sequences `Fin 2 → ℕ`. -/
theorem exists_not_isOrderIsomorphic :
    ∃ (a b : Fin 2 → ℕ), ¬ IsOrderIsomorphic a b := by
  refine ⟨(fun i ↦ i.val), (fun i ↦ 1 - i.val), fun h ↦ ?_⟩
  have h01 : (1 - (0 : Fin 2).val) < (1 - (1 : Fin 2).val) := (h 0 1).mp (by decide)
  norm_num at h01
