module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.PartitionRefinement
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Solomon's Descent Algebra and Mackey Formula

This module develops Solomon's descent algebra of `Equiv.Perm (Fin n)` via its composition
$\mathbf{B}$-basis over an arbitrary semiring or commutative semiring, characterizes permutations
with `w.descentSet ⊆ compSet α` via blockwise monotonicity and canonical block-partition
permutations, and proves Solomon's Mackey product formula under standard Lean axioms.

## Main declarations

- `DescentAlgebra.compBlock`, `DescentAlgebra.compSet`, `DescentAlgebra.compSet_injective`,
  `DescentAlgebra.descentSet_subset_compSet_iff`: blocks, endpoint sets, and monotonicity.
- `DescentAlgebra.permOfBlockPartition`, `DescentAlgebra.perm_eq_permOfBlockPartition`,
  `DescentAlgebra.perm_eq_of_image_compBlock`: canonical block-partition permutations.
- `DescentAlgebra.bElemSet`, `DescentAlgebra.bElem`, `DescentAlgebra.NonnegCompMatrix`,
  `DescentAlgebra.bElem_mul_bElem`, `DescentAlgebra.descentSubalgebra`: Mackey formula & algebra.

## References

* Darij Grinberg, Ekaterina A. Vassilieva, *The left-to-right minima basis of the group algebra
  of the symmetric group (updated version)*, arXiv:2601.02952 (2026) (source licensed under CC
  BY 4.0).
-/

public section
open scoped Finset
namespace DescentAlgebra

/-- The `i`-th block `{x : Fin n | α.sizeUpTo i ≤ x.val ∧ x.val < α.sizeUpTo (i.val + 1)}`. -/
def compBlock {n : ℕ} (α : Composition n) (i : Fin α.length) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ α.sizeUpTo i ≤ x.val ∧ x.val < α.sizeUpTo (i.val + 1)

/-- Definitional expansion of `DescentAlgebra.compBlock`. -/
theorem compBlock_def {n : ℕ} (α : Composition n) (i : Fin α.length) :
    compBlock α i = Finset.univ.filter
      fun x : Fin n ↦ α.sizeUpTo i ≤ x.val ∧ x.val < α.sizeUpTo (i.val + 1) := by rfl

@[simp, grind =] theorem mem_compBlock_iff {n : ℕ} {α : Composition n} {i : Fin α.length}
    {x : Fin n} : x ∈ compBlock α i ↔ α.sizeUpTo i ≤ x.val ∧ x.val < α.sizeUpTo (i.val + 1) := by
  simp [compBlock_def]

/-- `compBlock α i` coincides with the image of `Finset.univ` under `α.embedding i`. -/
theorem compBlock_eq_image_embedding {n : ℕ} (α : Composition n) (i : Fin α.length) :
    compBlock α i = Finset.univ.image (α.embedding i) := by
  ext x; rw [mem_compBlock_iff, Finset.mem_image]
  exact ⟨fun hx ↦ let ⟨t, ht⟩ := α.mem_range_embedding_iff.mpr hx; ⟨t, Finset.mem_univ _, ht⟩,
    fun ⟨t, _, ht⟩ ↦ α.mem_range_embedding_iff.mp ⟨t, ht⟩⟩

/-- The cardinality of `compBlock α i` equals `α.blocksFun i`. -/
@[simp, grind =] theorem card_compBlock {n : ℕ} (α : Composition n) (i : Fin α.length) :
    (compBlock α i).card = α.blocksFun i := by
  rw [compBlock_eq_image_embedding, Finset.card_image_of_injective _ (α.embedding i).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Every block `compBlock α i` of a composition is nonempty. -/
theorem compBlock_nonempty {n : ℕ} (α : Composition n) (i : Fin α.length) :
    (compBlock α i).Nonempty := Finset.card_pos.mp (card_compBlock α i ▸ α.one_le_blocksFun i)

/-- Elements of `compBlock α i` are strictly less than elements of `compBlock α j` for `i < j`. -/
theorem compBlock_lt_of_lt {n : ℕ} {α : Composition n} {i j : Fin α.length} (hij : i < j)
    {x y : Fin n} (hx : x ∈ compBlock α i) (hy : y ∈ compBlock α j) : x < y := by
  rw [mem_compBlock_iff] at hx hy
  exact Fin.lt_def.mpr (lt_of_lt_of_le hx.2
    ((α.monotone_sizeUpTo (Nat.succ_le_of_lt hij)).trans hy.1))

/-- Distinct blocks of `α` are pairwise disjoint. -/
theorem pairwiseDisjoint_compBlock {n : ℕ} (α : Composition n) :
    (Set.univ : Set (Fin α.length)).PairwiseDisjoint (compBlock α) := fun i _ j _ hij ↦ by
  change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxi hxj
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ (compBlock_lt_of_lt h hxi hxj).ne rfl)
    (fun h ↦ (compBlock_lt_of_lt h hxj hxi).ne rfl)

/-- The disjoint union of all `compBlock α i` covers `Finset.univ : Finset (Fin n)`. -/
@[simp] theorem biUnion_compBlock {n : ℕ} (α : Composition n) :
    Finset.univ.biUnion (compBlock α) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_compBlock_iff]
  exact ⟨α.index x, α.sizeUpTo_index_le x, α.lt_sizeUpTo_index_succ x⟩

/-- Internal right-endpoint finset `{x : Fin n | x + 1 < n ∧ x + 1 ∈ α.boundaries}` of `α`. -/
def compSet {n : ℕ} (α : Composition n) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    ∃ h : x.val + 1 < n, (⟨x.val + 1, by omega⟩ : Fin (n + 1)) ∈ α.boundaries

/-- Definitional expansion of `DescentAlgebra.compSet`. -/
theorem compSet_def {n : ℕ} (α : Composition n) :
    compSet α = Finset.univ.filter fun x : Fin n ↦
      ∃ h : x.val + 1 < n, (⟨x.val + 1, by omega⟩ : Fin (n + 1)) ∈ α.boundaries := by rfl

@[simp, grind =] theorem mem_compSet_iff {n : ℕ} {α : Composition n} {x : Fin n} :
    x ∈ compSet α ↔
      ∃ h : x.val + 1 < n, (⟨x.val + 1, by omega⟩ : Fin (n + 1)) ∈ α.boundaries := by
  simp [compSet_def]

/-- `compSet` is injective on `Composition n`. -/
theorem compSet_injective (n : ℕ) : Function.Injective (compSet (n := n)) := fun α β h ↦ by
  apply PaperLib.Combinatorics.Enumerative.boundaries_injective n; ext b
  rcases eq_or_ne b 0 with rfl | hb0; · simp
  rcases eq_or_ne b (Fin.last n) with rfl | hblast; · simp
  have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h0 ↦ hb0 (Fin.ext h0)
  have hb_lt : b.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) fun hn ↦ hblast (Fin.ext hn)
  let x : Fin n := ⟨b.val - 1, by omega⟩; have hx : x.val + 1 = b.val := Nat.sub_add_cancel hb_pos
  have hb_eq : (⟨x.val + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext hx
  have hmem := (mem_compSet_iff (α := α) (x := x)).symm.trans
    ((Finset.ext_iff.mp h x).trans (mem_compSet_iff (α := β) (x := x)))
  exact ⟨fun hb ↦ hb_eq ▸ (hmem.mp ⟨hx ▸ hb_lt, hb_eq.symm ▸ hb⟩).2,
    fun hb ↦ hb_eq ▸ (hmem.mpr ⟨hx ▸ hb_lt, hb_eq.symm ▸ hb⟩).2⟩

private lemma strictMono_of_step {n : ℕ} {w : Equiv.Perm (Fin n)} {lo hi : ℕ} (hhi : hi ≤ n)
    (hstep : ∀ z, (hz : z + 1 < hi) → lo ≤ z →
      w ⟨z, lt_of_lt_of_le (Nat.lt_of_succ_lt hz) hhi⟩ < w ⟨z + 1, lt_of_lt_of_le hz hhi⟩)
    {x y : Fin n} (hx : lo ≤ x.val) (hy : y.val < hi) (hxy : x < y) : w x < w y := by
  have haux : ∀ d : ℕ, ∀ (hd : x.val + d + 1 < hi),
      w x < w ⟨x.val + d + 1, lt_of_lt_of_le hd hhi⟩ := fun d ↦ by
    induction d with
    | zero => exact fun hd ↦ by simpa using hstep x.val hd hx
    | succ d ih =>
      exact fun hd ↦ (ih (by omega)).trans
        (by simpa [add_assoc] using hstep (x.val + d + 1) hd (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hxy)
  have hy_b : x.val + d + 1 < hi := by omega
  exact (Fin.ext (by omega) : y = ⟨x.val + d + 1, lt_of_lt_of_le hy_b hhi⟩) ▸ haux d hy_b

private lemma eq_one_of_strictMono {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : StrictMono (w : Fin n → Fin n)) : w = 1 := by
  have huniq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) (by simp)
    (fun _ ↦ Finset.mem_univ _) hw
  have h1 := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) (by simp)
    (f := ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n)) (fun _ ↦ Finset.mem_univ _) (fun _ _ h ↦ h)
  exact Equiv.ext fun x ↦ congrFun (huniq.trans h1.symm) x

/-- `w.descentSet ⊆ compSet α` holds iff `w` is strictly increasing on every `compBlock α i`. -/
theorem descentSet_subset_compSet_iff_blocks {n : ℕ} {α : Composition n}
    {w : Equiv.Perm (Fin n)} : w.descentSet ⊆ compSet α ↔
      ∀ i : Fin α.length, ∀ x ∈ compBlock α i, ∀ y ∈ compBlock α i, x < y → w x < w y := by
  refine ⟨fun hsub i x hx y hy hxy ↦ ?_, fun hinc x hx ↦ ?_⟩
  · rw [mem_compBlock_iff] at hx hy
    refine strictMono_of_step (α.sizeUpTo_le _) (fun z hz hge ↦ ?_) hx.1 hy.2 hxy
    have hz_n : z + 1 < n := lt_of_lt_of_le hz (α.sizeUpTo_le _); by_contra! hle
    have hdesc : (⟨z, Nat.lt_of_succ_lt hz_n⟩ : Fin n) ∈ w.descentSet := by
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨hz_n, lt_of_le_of_ne hle fun heq ↦ ?_⟩
      have hinj := Fin.ext_iff.mp (w.injective heq); dsimp at hinj; omega
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (mem_compSet_iff.mp (hsub hdesc)).2
    have hk_val : α.sizeUpTo k.val = z + 1 := by
      simpa [Composition.boundary, Fin.ext_iff] using hk
    rcases lt_or_ge i.val k.val with hik | hki
    · exact absurd (lt_of_lt_of_le hz (α.monotone_sizeUpTo (Nat.succ_le_of_lt hik)))
        (not_lt_of_ge (hk_val ▸ le_rfl))
    · exact absurd (lt_of_le_of_lt ((α.monotone_sizeUpTo hki).trans hge)
        (hk_val ▸ Nat.lt_succ_self z)) (lt_irrefl _)
  · rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hx
    obtain ⟨hxn, hlt⟩ := hx; refine mem_compSet_iff.mpr ⟨hxn, ?_⟩
    let x1 : Fin n := ⟨x.val + 1, hxn⟩; let i := α.index x
    have hxi := mem_compBlock_iff.mpr ⟨α.sizeUpTo_index_le x, α.lt_sizeUpTo_index_succ x⟩
    by_cases hx1i : x1 ∈ compBlock α i
    · exact absurd hlt (not_lt_of_gt (hinc i x hxi x1 hx1i (Fin.lt_def.mpr (Nat.lt_succ_self _))))
    · rw [mem_compBlock_iff, not_and] at hx1i
      exact Finset.mem_map.mpr ⟨i.succ, Finset.mem_univ _, Fin.ext (le_antisymm
        (not_lt.mp (hx1i ((α.sizeUpTo_index_le x).trans (Nat.le_succ _))))
        (α.lt_sizeUpTo_index_succ x))⟩

/-- `w.descentSet ⊆ compSet α` iff `t ↦ w (α.embedding i t)` is strictly monotone for all `i`. -/
theorem descentSet_subset_compSet_iff {n : ℕ} {α : Composition n} {w : Equiv.Perm (Fin n)} :
    w.descentSet ⊆ compSet α ↔
      ∀ i : Fin α.length, StrictMono (fun t : Fin (α.blocksFun i) ↦ w (α.embedding i t)) := by
  rw [descentSet_subset_compSet_iff_blocks]
  have himg : ∀ i t, α.embedding i t ∈ compBlock α i := fun i t ↦ by
    rw [compBlock_eq_image_embedding]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  refine ⟨fun h i t₁ t₂ ht ↦ h i _ (himg i t₁) _ (himg i t₂) ((α.embedding i).strictMono ht),
    fun h i x hx y hy hxy ↦ ?_⟩
  rw [compBlock_eq_image_embedding, Finset.mem_image] at hx hy
  obtain ⟨t₁, _, rfl⟩ := hx; obtain ⟨t₂, _, rfl⟩ := hy
  exact h i ((α.embedding i).lt_iff_lt.mp hxy)

private lemma disjoint_image_of_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (hst : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left] at hst ⊢; intro y hy₁ hy₂
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy₁; obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy₂
  exact hst ha (hf hab ▸ hb)

/-- Unique permutation of `Fin n` sending each `compBlock α i` order-preservingly onto `C i`. -/
noncomputable def permOfBlockPartition {n : ℕ} (α : Composition n)
    (C : Fin α.length → Finset (Fin n)) (hcard : ∀ i, (C i).card = α.blocksFun i)
    (hdisj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint C) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x ↦ ((C (α.blocksFinEquiv.symm x).1).orderEmbOfFin
      (hcard (α.blocksFinEquiv.symm x).1)) (α.blocksFinEquiv.symm x).2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h ↦ α.blocksFinEquiv.symm.injective ?_, rfl⟩
    rcases hx : α.blocksFinEquiv.symm x with ⟨i, tx⟩
    rcases hy : α.blocksFinEquiv.symm y with ⟨j, ty⟩; dsimp only at h; rw [hx, hy] at h
    by_cases hij : i = j
    · subst hij; exact Sigma.ext rfl (heq_of_eq (((C i).orderEmbOfFin (hcard i)).injective h))
    · exact False.elim (Finset.disjoint_left.mp (hdisj (Set.mem_univ _) (Set.mem_univ _) hij)
        (h ▸ Finset.orderEmbOfFin_mem (C i) (hcard i) tx)
        (Finset.orderEmbOfFin_mem (C j) (hcard j) ty))

/-- Evaluation of `permOfBlockPartition` on `α.embedding i t` via `(C i).orderEmbOfFin`. -/
theorem permOfBlockPartition_apply_embedding {n : ℕ} (α : Composition n)
    (C : Fin α.length → Finset (Fin n)) (hcard : ∀ i, (C i).card = α.blocksFun i)
    (hdisj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint C)
    (i : Fin α.length) (t : Fin (α.blocksFun i)) :
    permOfBlockPartition α C hcard hdisj (α.embedding i t) =
      (C i).orderEmbOfFin (hcard i) t := by
  change ((C (α.blocksFinEquiv.symm (α.blocksFinEquiv ⟨i, t⟩)).1).orderEmbOfFin (hcard _))
    (α.blocksFinEquiv.symm (α.blocksFinEquiv ⟨i, t⟩)).2 = _
  rw [α.blocksFinEquiv.symm_apply_apply]

/-- `permOfBlockPartition α C hcard hdisj` maps `compBlock α i` onto `C i` for every `i`. -/
theorem permOfBlockPartition_image_compBlock {n : ℕ} (α : Composition n)
    (C : Fin α.length → Finset (Fin n)) (hcard : ∀ i, (C i).card = α.blocksFun i)
    (hdisj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint C) (i : Fin α.length) :
    (compBlock α i).image (permOfBlockPartition α C hcard hdisj) = C i := by
  have hcomp : (permOfBlockPartition α C hcard hdisj ∘ α.embedding i) =
      (C i).orderEmbOfFin (hcard i) :=
    funext (permOfBlockPartition_apply_embedding α C hcard hdisj i)
  rw [compBlock_eq_image_embedding, Finset.image_image, hcomp, ← Finset.coe_inj,
    Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

/-- The descent set of `permOfBlockPartition α C hcard hdisj` is contained in `compSet α`. -/
theorem permOfBlockPartition_descentSet_subset {n : ℕ} (α : Composition n)
    (C : Fin α.length → Finset (Fin n)) (hcard : ∀ i, (C i).card = α.blocksFun i)
    (hdisj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint C) :
    (permOfBlockPartition α C hcard hdisj).descentSet ⊆ compSet α := by
  rw [descentSet_subset_compSet_iff]; intro i t₁ t₂ ht; dsimp only
  rw [permOfBlockPartition_apply_embedding, permOfBlockPartition_apply_embedding]
  exact ((C i).orderEmbOfFin (hcard i)).strictMono ht

/-- Any `u` with `u.descentSet ⊆ compSet α` mapping each `compBlock α i` onto `C i` equals
`permOfBlockPartition α C hcard hdisj`. -/
theorem perm_eq_permOfBlockPartition {n : ℕ} (α : Composition n) {u : Equiv.Perm (Fin n)}
    (hu : u.descentSet ⊆ compSet α) (C : Fin α.length → Finset (Fin n))
    (hcard : ∀ i, (C i).card = α.blocksFun i)
    (hdisj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint C)
    (him : ∀ i, (compBlock α i).image u = C i) : u = permOfBlockPartition α C hcard hdisj := by
  refine Equiv.ext fun x ↦ ?_; rw [← α.embedding_comp_inv x, permOfBlockPartition_apply_embedding]
  have hmem : ∀ t, u (α.embedding (α.index x) t) ∈ C (α.index x) := fun t ↦ by
    rw [← him _, compBlock_eq_image_embedding, Finset.image_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  exact congrFun (Finset.orderEmbOfFin_unique (hcard _) hmem
    (descentSet_subset_compSet_iff.mp hu _)) (α.invEmbedding x)

/-- Two permutations with descent sets in `compSet α` and identical `α`-block images are equal. -/
theorem perm_eq_of_image_compBlock {n : ℕ} (α : Composition n) {u₁ u₂ : Equiv.Perm (Fin n)}
    (hu₁ : u₁.descentSet ⊆ compSet α) (hu₂ : u₂.descentSet ⊆ compSet α)
    (him : ∀ i, (compBlock α i).image u₁ = (compBlock α i).image u₂) : u₁ = u₂ := by
  have hcard : ∀ i, ((compBlock α i).image u₂).card = α.blocksFun i := fun i ↦ by
    rw [Finset.card_image_of_injective _ u₂.injective, card_compBlock]
  have hdisj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint
      (fun i ↦ (compBlock α i).image u₂) := fun i₁ _ i₂ _ hne ↦
    disjoint_image_of_injective u₂.injective
      (pairwiseDisjoint_compBlock α (Set.mem_univ _) (Set.mem_univ _) hne)
  exact (perm_eq_permOfBlockPartition α hu₁ _ hcard hdisj him).trans
    (perm_eq_permOfBlockPartition α hu₂ _ hcard hdisj (fun _ ↦ rfl)).symm

/-- Solomon's $\mathbf{B}$-element indexed by `I ⊆ Fin n` in the symmetric group algebra. -/
noncomputable def bElemSet (R : Type*) [Semiring R] {n : ℕ} (I : Finset (Fin n)) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ w.descentSet ⊆ I),
    MonoidAlgebra.single w 1

/-- Definitional expansion of `DescentAlgebra.bElemSet`. -/
theorem bElemSet_def (R : Type*) [Semiring R] {n : ℕ} (I : Finset (Fin n)) :
    bElemSet R I = ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ w.descentSet ⊆ I),
      MonoidAlgebra.single w 1 := by rfl

/-- `bElemSet R ∅` equals `1` in `MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
@[simp] theorem bElemSet_empty (R : Type*) [Semiring R] (n : ℕ) :
    bElemSet R (∅ : Finset (Fin n)) = 1 := by
  rw [bElemSet_def]
  have hfilter : Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ w.descentSet ⊆ ∅) = {1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_empty,
      Finset.mem_singleton]
    refine ⟨fun hw ↦ eq_one_of_strictMono fun a b hab ↦
      strictMono_of_step le_rfl (fun z hz _ ↦ ?_) (Nat.zero_le _) b.isLt hab,
      fun h ↦ h ▸ Equiv.Perm.descentSet_perm_one n⟩
    by_contra! hle
    have hmem : (⟨z, Nat.lt_of_succ_lt hz⟩ : Fin n) ∈ w.descentSet := by
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨hz, lt_of_le_of_ne hle fun heq ↦ ?_⟩
      have hinj := Fin.ext_iff.mp (w.injective heq); dsimp at hinj; omega
    exact Finset.notMem_empty _ (hw ▸ hmem)
  rw [hfilter, Finset.sum_singleton, MonoidAlgebra.one_def]

/-- Solomon's $\mathbf{B}$-basis element $\mathbf{B}_\alpha$ indexed by `α : Composition n`. -/
noncomputable def bElem (R : Type*) [Semiring R] {n : ℕ} (α : Composition n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) := bElemSet R (compSet α)

/-- Definitional expansion of `DescentAlgebra.bElem`. -/
theorem bElem_def (R : Type*) [Semiring R] {n : ℕ} (α : Composition n) :
    bElem R α = bElemSet R (compSet α) := by rfl

/-- The coarse composition `⊤ : Composition n` has empty internal right-endpoint set. -/
@[simp] theorem compSet_top (n : ℕ) : compSet (⊤ : Composition n) = ∅ := by
  ext x; simp only [mem_compSet_iff, Composition.boundaries_top, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last, Finset.notMem_empty,
    iff_false, not_exists]; omega

/-- `bElem R (⊤ : Composition n)` equals `1` in `MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
@[simp] theorem bElem_top (R : Type*) [Semiring R] (n : ℕ) : bElem R (⊤ : Composition n) = 1 := by
  rw [bElem_def, compSet_top, bElemSet_empty]

private lemma list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with | nil => simp | cons a l ih => simp [List.flatMap_cons, ih]

private lemma list_sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [List.filter_cons_of_neg (by simp), List.sum_cons, zero_add, ih]
    · rw [List.filter_cons_of_pos (by simp [ha]), List.sum_cons, List.sum_cons, ih]

private lemma eq_of_ordered_biUnion {m n : ℕ} {A B : Fin m → Finset (Fin n)}
    (hcov : Finset.univ.biUnion A = Finset.univ.biUnion B) (hcard : ∀ k, (A k).card = (B k).card)
    (hA : ∀ {k₁ k₂}, k₁ < k₂ → ∀ {x y}, x ∈ A k₁ → y ∈ A k₂ → x < y)
    (hB : ∀ {k₁ k₂}, k₁ < k₂ → ∀ {x y}, x ∈ B k₁ → y ∈ B k₂ → x < y) (k : Fin m) :
    A k = B k := by
  refine WellFounded.induction (C := fun k ↦ A k = B k)
    (InvImage.wf Fin.val Nat.lt_wfRel.wf) k fun k ih ↦ ?_
  by_contra hne
  obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp
    (fun h ↦ hne (Finset.eq_of_subset_of_card_le h (hcard k).ge))
  obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp
    (fun h ↦ hne (Finset.eq_of_subset_of_card_le h (hcard k).le).symm)
  obtain ⟨k₂, _, hxB₂⟩ := Finset.mem_biUnion.mp
    (hcov ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxA⟩)
  obtain ⟨k₁, _, hyA₁⟩ := Finset.mem_biUnion.mp
    (hcov.symm ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hyB⟩)
  have hk₂ : k < k₂ := (lt_trichotomy k₂ k).elim
    (fun hlt ↦ False.elim ((hA hlt (ih k₂ hlt ▸ hxB₂) hxA).ne rfl))
    (·.elim (fun heq ↦ False.elim (hxB (heq ▸ hxB₂))) id)
  have hk₁ : k < k₁ := (lt_trichotomy k₁ k).elim
    (fun hlt ↦ False.elim ((hB hlt (ih k₁ hlt ▸ hyA₁) hyB).ne rfl))
    (·.elim (fun heq ↦ False.elim (hyA (heq ▸ hyA₁))) id)
  exact lt_asymm (hA hk₁ hxA hyA₁) (hB hk₂ hyB hxB₂)

/-- A `β.length × α.length` non-negative integer matrix with column sums `α` and row sums `β`. -/
@[ext] structure NonnegCompMatrix {n : ℕ} (α β : Composition n) where
  /-- The underlying `β.length × α.length` matrix of non-negative integers. -/
  toMatrix : Matrix (Fin β.length) (Fin α.length) ℕ
  /-- Each column `i` sums to `α.blocksFun i`. -/
  col_sum : ∀ i, ∑ j, toMatrix j i = α.blocksFun i
  /-- Each row `j` sums to `β.blocksFun j`. -/
  row_sum : ∀ j, ∑ i, toMatrix j i = β.blocksFun j
  deriving DecidableEq

/-- `Fintype` instance on `NonnegCompMatrix α β` via bounded tables over `Fin (n + 1)`. -/
instance instFintypeNonnegCompMatrix {n : ℕ} (α β : Composition n) :
    Fintype (NonnegCompMatrix α β) :=
  Fintype.ofEquiv { f : Fin β.length → Fin α.length → Fin (n + 1) //
      (∀ i, ∑ j, (f j i).val = α.blocksFun i) ∧ (∀ j, ∑ i, (f j i).val = β.blocksFun j) }
    { toFun := fun ⟨f, hcol, hrow⟩ ↦ ⟨Matrix.of fun j i ↦ (f j i).val, hcol, hrow⟩
      invFun := fun M ↦ ⟨fun j i ↦ ⟨M.toMatrix j i, Nat.lt_succ_of_le <|
          (Finset.single_le_sum (f := fun j' ↦ M.toMatrix j' i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)).trans ((M.col_sum i).trans_le (α.blocksFun_le i))⟩,
        M.col_sum, M.row_sum⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ NonnegCompMatrix.ext <| Matrix.ext fun _ _ ↦ rfl }

private lemma sum_row_filter_ne_zero {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (j : Fin β.length) :
    (((List.finRange α.length).map fun i ↦ M.toMatrix j i).filter (· ≠ 0)).sum =
      β.blocksFun j := by
  rw [list_sum_filter_ne_zero, ← List.ofFn_eq_map, List.sum_ofFn, M.row_sum j]

/-- Composition of `n` obtained by reading the positive entries of `M` row by row. -/
def NonnegCompMatrix.readComp {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β) :
    Composition n where
  blocks := (List.finRange β.length).flatMap fun j ↦
    ((List.finRange α.length).map fun i ↦ M.toMatrix j i).filter (· ≠ 0)
  blocks_pos hx := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
      decide_eq_true_eq] at hx
    exact Nat.pos_of_ne_zero hx.choose_spec.2
  blocks_sum := by
    rw [list_sum_flatMap, List.map_congr_left (g := β.blocksFun)
      (fun j _ ↦ sum_row_filter_ne_zero M j), ← List.ofFn_eq_map, List.sum_ofFn, β.sum_blocksFun]

/-- Explicit block-list formula for `M.readComp`. -/
theorem NonnegCompMatrix.readComp_blocks {n : ℕ} {α β : Composition n}
    (M : NonnegCompMatrix α β) : M.readComp.blocks = (List.finRange β.length).flatMap fun j ↦
      ((List.finRange α.length).map fun i ↦ M.toMatrix j i).filter (· ≠ 0) := by rfl

/-- For every `M : NonnegCompMatrix α β`, `M.readComp` refines `β`. -/
theorem readComp_le {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β) :
    M.readComp ≤ β := by
  let rb := fun j : Fin β.length ↦
    ((List.finRange α.length).map fun i ↦ M.toMatrix j i).filter (· ≠ 0)
  rw [Composition.le_iff_boundaries_subset]; intro b hb
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hb
  have hpref : ((List.finRange β.length).take k.val).flatMap rb <+: M.readComp.blocks :=
    ⟨((List.finRange β.length).drop k.val).flatMap rb,
      by rw [M.readComp_blocks, ← List.flatMap_append, List.take_append_drop]⟩
  refine Finset.mem_map.mpr ⟨⟨_, Nat.lt_succ_of_le hpref.length_le⟩, Finset.mem_univ _, ?_⟩; ext
  change (M.readComp.blocks.take (((List.finRange β.length).take k.val).flatMap rb).length).sum =
    (β.blocks.take k.val).sum
  rw [← List.prefix_iff_eq_take.mp hpref, list_sum_flatMap, ← β.ofFn_blocksFun,
    List.ofFn_eq_map, ← List.map_take]
  congr 1; exact List.map_congr_left fun j _ ↦ sum_row_filter_ne_zero M j

private lemma sum_col_lt {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (j : Fin β.length) (i : Fin α.length) :
    β.sizeUpTo j + ∑ i' ∈ Finset.univ.filter (· < i), M.toMatrix j i' + M.toMatrix j i ≤
      β.sizeUpTo (j.val + 1) := by
  rw [β.sizeUpTo_succ' j, add_assoc, ← M.row_sum j]
  refine Nat.add_le_add_left ?_ _
  rw [add_comm, ← Finset.sum_insert (f := fun i' ↦ M.toMatrix j i') (by simp)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private def cellInterval {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (j : Fin β.length) (i : Fin α.length) : Finset (Fin n) :=
  let start := β.sizeUpTo j + ∑ i' ∈ Finset.univ.filter (· < i), M.toMatrix j i'
  Finset.univ.filter fun x : Fin n ↦ start ≤ x.val ∧ x.val < start + M.toMatrix j i

private lemma card_cellInterval {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (j : Fin β.length) (i : Fin α.length) : (cellInterval M j i).card = M.toMatrix j i := by
  let start := β.sizeUpTo j + ∑ i' ∈ Finset.univ.filter (· < i), M.toMatrix j i'
  have hb : start + M.toMatrix j i ≤ n := (sum_col_lt M j i).trans (β.sizeUpTo_le _)
  let emb : Fin (M.toMatrix j i) ↪ Fin n := ⟨fun t ↦ ⟨start + t.val, by omega⟩,
    fun t₁ t₂ h' ↦ Fin.ext (by
      have : start + t₁.val = start + t₂.val := Fin.ext_iff.mp h'; omega)⟩
  have heq : cellInterval M j i = Finset.univ.map emb := by
    ext x; simp only [cellInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      emb, Fin.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.val - start, by omega⟩, Nat.add_sub_of_le h1⟩,
      fun ⟨t, ht⟩ ↦ by have : start + t.val = x.val := ht; omega⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma cellInterval_lt_of_col_lt {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (j : Fin β.length) {i₁ i₂ : Fin α.length} (hi : i₁ < i₂)
    {x y : Fin n} (hx : x ∈ cellInterval M j i₁) (hy : y ∈ cellInterval M j i₂) : x < y := by
  simp only [cellInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hle : ∑ i' ∈ Finset.univ.filter (· < i₁), M.toMatrix j i' + M.toMatrix j i₁ ≤
      ∑ i' ∈ Finset.univ.filter (· < i₂), M.toMatrix j i' := by
    rw [add_comm, ← Finset.sum_insert (f := fun i' ↦ M.toMatrix j i') (by simp)]
    refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.elim (· ▸ hi) (·.trans hi)
  exact Fin.lt_def.mpr (by omega)

private lemma biUnion_col_cellInterval {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (j : Fin β.length) : Finset.univ.biUnion (cellInterval M j) = compBlock β j := by
  refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun i _ x hx ↦ ?_) ?_
  · simp only [cellInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_compBlock_iff]; have := sum_col_lt M j i; omega
  · rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ (cellInterval_lt_of_col_lt M j h hx₁ hx₂).ne rfl)
        (fun h ↦ (cellInterval_lt_of_col_lt M j h hx₂ hx₁).ne rfl))]
    simp_rw [card_cellInterval]; rw [M.row_sum j, card_compBlock]

private lemma pairwiseDisjoint_all_cellInterval {n : ℕ} {α β : Composition n}
    (M : NonnegCompMatrix α β) : (Set.univ : Set (Fin β.length × Fin α.length)).PairwiseDisjoint
      (fun p ↦ cellInterval M p.1 p.2) := by
  rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ hne; change Disjoint _ _
  by_cases hj : j₁ = j₂
  · subst hj; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact (lt_or_gt_of_ne (fun hi ↦ hne (Prod.ext rfl hi))).elim
      (fun h ↦ (cellInterval_lt_of_col_lt M j₁ h hx₁ hx₂).ne rfl)
      (fun h ↦ (cellInterval_lt_of_col_lt M j₁ h hx₂ hx₁).ne rfl)
  · refine Disjoint.mono (Finset.subset_biUnion_of_mem (cellInterval M j₁) (Finset.mem_univ i₁))
      (Finset.subset_biUnion_of_mem (cellInterval M j₂) (Finset.mem_univ i₂)) ?_
    rw [biUnion_col_cellInterval, biUnion_col_cellInterval]
    exact pairwiseDisjoint_compBlock β (Set.mem_univ _) (Set.mem_univ _) hj

private def posSupportList {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β) :
    List (Fin β.length × Fin α.length) :=
  (List.finRange β.length).flatMap fun j ↦
    ((List.finRange α.length).filter fun i ↦ M.toMatrix j i != 0).map (j, ·)

private lemma map_posSupportList_eq_readComp_blocks {n : ℕ} {α β : Composition n}
    (M : NonnegCompMatrix α β) :
    (posSupportList M).map (fun p ↦ M.toMatrix p.1 p.2) = M.readComp.blocks := by
  rw [M.readComp_blocks, posSupportList, List.map_flatMap]
  congr 1; ext j; rw [List.map_map, List.filter_map]; rfl

private lemma pairwise_posSupportList {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β) :
    List.Pairwise (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) (posSupportList M) := by
  let rp := fun j : Fin β.length ↦
    ((List.finRange α.length).filter fun i ↦ M.toMatrix j i != 0).map (j, ·)
  suffices h : ∀ l : List (Fin β.length), l.Pairwise (· < ·) →
      List.Pairwise (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) (l.flatMap rp) from
    h _ (List.pairwise_lt_finRange _)
  intro l hl; induction l with
  | nil => simp
  | cons j ls ih =>
    obtain ⟨hj_lt, hls⟩ := List.pairwise_cons.mp hl; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (((List.pairwise_lt_finRange _).filter _).imp fun h ↦
      Or.inr ⟨rfl, h⟩), ih hls, fun p hp q hq ↦ ?_⟩
    simp only [rp, List.mem_map, List.mem_flatMap] at hp hq
    obtain ⟨_, _, rfl⟩ := hp; obtain ⟨j', hj', _, _, rfl⟩ := hq; exact Or.inl (hj_lt j' hj')

private lemma nodup_posSupportList {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β) :
    (posSupportList M).Nodup :=
  (pairwise_posSupportList M).imp fun h heq ↦
    h.elim (fun h1 ↦ h1.ne (congrArg Prod.fst heq)) (fun h2 ↦ h2.2.ne (congrArg Prod.snd heq))

private lemma mem_posSupportList_iff {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    (p : Fin β.length × Fin α.length) : p ∈ posSupportList M ↔ 0 < M.toMatrix p.1 p.2 := by
  rcases p with ⟨j, i⟩; simp only [posSupportList, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, hne, rfl, rfl⟩ ↦ Nat.pos_of_ne_zero hne,
    fun hpos ↦ ⟨j, i, hpos.ne', rfl, rfl⟩⟩

/-- For every `M : NonnegCompMatrix α β`, `ofComposition n M.readComp` refines
`ofComposition n α`. -/
theorem ofComposition_readComp_refines {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β) :
    (Nat.Partition.ofComposition n M.readComp).Refines (Nat.Partition.ofComposition n α) := by
  classical
  rw [Nat.Partition.refines_ofComposition_iff]
  have hlen : (posSupportList M).length = M.readComp.length := by
    simpa using congrArg List.length (map_posSupportList_eq_readComp_blocks M)
  let getPos : Fin M.readComp.length → Fin β.length × Fin α.length :=
    fun k ↦ (posSupportList M)[k.val]'(by omega)
  let getPosEmb : Fin M.readComp.length ↪ Fin β.length × Fin α.length :=
    ⟨getPos, fun _ _ h ↦ Fin.ext ((nodup_posSupportList M).getElem_inj_iff.mp h)⟩
  have hblocks : ∀ k, M.readComp.blocksFun k = M.toMatrix (getPos k).1 (getPos k).2 := fun k ↦ by
    change M.readComp.blocks[k.val]'k.isLt = _
    simpa [getPos] using List.getElem_of_eq (map_posSupportList_eq_readComp_blocks M).symm k.isLt
  have hmap : Finset.univ.map getPosEmb =
      Finset.univ.filter (fun p : Fin β.length × Fin α.length ↦ 0 < M.toMatrix p.1 p.2) := by
    ext p; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      ← mem_posSupportList_iff, List.mem_iff_getElem, getPosEmb, getPos]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.val, by omega, hk⟩, fun ⟨k, hk, hp⟩ ↦ ⟨⟨k, by omega⟩, hp⟩⟩
  refine ⟨fun k ↦ (getPos k).2, fun i ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.univ.filter (fun k ↦ (getPos k).2 = i), M.readComp.blocksFun k =
      ∑ p ∈ (Finset.univ.map getPosEmb).filter (fun p ↦ p.2 = i), M.toMatrix p.1 p.2 := by
    rw [Finset.filter_map, Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ hblocks k
  rw [hsum, hmap, ← M.col_sum i, ← Finset.sum_filter_of_ne (p := fun j ↦ 0 < M.toMatrix j i)
    (fun _ _ hne ↦ Nat.pos_of_ne_zero hne)]
  refine Finset.sum_bij (fun j _ ↦ (j, i)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun ⟨j, i'⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨hj, trivial⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp.2 ▸ hp.1⟩, Prod.ext rfl hp.2.symm⟩

/-- If `M.toMatrix j i₀ = β.blocksFun j`, then every other entry in row `j` is zero. -/
theorem NonnegCompMatrix.eq_zero_of_row_entry_eq_blocksFun {n : ℕ} {α β : Composition n}
    (M : NonnegCompMatrix α β) {j : Fin β.length} {i₀ i : Fin α.length}
    (hi₀ : M.toMatrix j i₀ = β.blocksFun j) (hne : i ≠ i₀) : M.toMatrix j i = 0 := by
  have hsum := M.row_sum j; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at hsum
  exact Finset.sum_eq_zero_iff.mp (by omega : ∑ x ∈ Finset.univ.erase i₀, M.toMatrix j x = 0)
    i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)

/-- `M.readComp = β` iff each row `j` of `M` contains an entry equal to `β.blocksFun j`. -/
theorem NonnegCompMatrix.readComp_eq_right_iff {n : ℕ} {α β : Composition n}
    (M : NonnegCompMatrix α β) :
    M.readComp = β ↔ ∀ j : Fin β.length, ∃ i : Fin α.length, M.toMatrix j i = β.blocksFun j := by
  let rowNe : Fin β.length → Finset (Fin α.length) :=
    fun j' ↦ Finset.univ.filter fun i ↦ M.toMatrix j' i ≠ 0
  have hrow_pos : ∀ j', 1 ≤ (rowNe j').card := fun j' ↦ Finset.card_pos.mpr <| by
    by_contra hemp; have hsum := M.row_sum j'; have := β.one_le_blocksFun j'
    have h0 : ∀ i, M.toMatrix j' i = 0 := fun i ↦ by
      by_contra hne; exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    simp only [h0, Finset.sum_const_zero] at hsum; omega
  have hsum_cards : ∑ j', (rowNe j').card = M.readComp.length := by
    have hlen : (posSupportList M).length = M.readComp.length := by
      simpa using congrArg List.length (map_posSupportList_eq_readComp_blocks M)
    rw [← hlen, ← List.toFinset_card_of_nodup (nodup_posSupportList M)]
    have hset : (posSupportList M).toFinset = (Finset.univ.sigma rowNe).map
        ⟨fun x ↦ (x.1, x.2), fun _ _ h ↦ Sigma.ext (Prod.ext_iff.mp h).1
          (heq_of_eq (Prod.ext_iff.mp h).2)⟩ := by
      ext ⟨j, i⟩; simp only [List.mem_toFinset, mem_posSupportList_iff, Finset.mem_map,
        Finset.mem_sigma, Finset.mem_univ, true_and, rowNe, Finset.mem_filter,
        Nat.pos_iff_ne_zero]
      exact ⟨fun h ↦ ⟨⟨j, i⟩, h, rfl⟩, fun ⟨⟨_, _⟩, h, hp⟩ ↦ by cases hp; exact h⟩
    rw [hset, Finset.card_map, Finset.card_sigma]
  have hlen_iff : M.readComp = β ↔ M.readComp.length = β.length :=
    ⟨congrArg Composition.length, fun hlen ↦ by
      by_contra hne
      exact (Composition.length_strictAnti (lt_of_le_of_ne (readComp_le M) hne)).ne' hlen⟩
  have hcard_iff : (∑ j', #(rowNe j') = β.length) ↔ ∀ j' ∈ Finset.univ, 1 = #(rowNe j') := by
    rw [← Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ ↦ 1)
      (g := fun j' ↦ #(rowNe j')) (fun j' _ ↦ hrow_pos j')]; simp [eq_comm]
  rw [hlen_iff, ← hsum_cards, hcard_iff]; refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (h j (Finset.mem_univ j)).symm
    have hsum_j := M.row_sum j
    rw [← Finset.sum_filter_of_ne (p := fun i' ↦ M.toMatrix j i' ≠ 0) (fun _ _ h' ↦ h')] at hsum_j
    change ∑ x ∈ rowNe j, M.toMatrix j x = β.blocksFun j at hsum_j
    exact ⟨i, by rwa [hi, Finset.sum_singleton] at hsum_j⟩
  · obtain ⟨i₀, hi₀⟩ := h j; have heq : rowNe j = {i₀} := by
      ext i; simp only [rowNe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hne ↦ by by_contra h'; exact hne (M.eq_zero_of_row_entry_eq_blocksFun hi₀ h'),
        fun h' ↦ h' ▸ hi₀ ▸ Nat.ne_of_gt (β.one_le_blocksFun j)⟩
    rw [heq, Finset.card_singleton]

private lemma descentSet_subset_compSet_readComp_iff {n : ℕ} {α β : Composition n}
    (M : NonnegCompMatrix α β) (w : Equiv.Perm (Fin n)) :
    w.descentSet ⊆ compSet M.readComp ↔ ∀ (j : Fin β.length) (i : Fin α.length),
      ∀ x ∈ cellInterval M j i, ∀ y ∈ cellInterval M j i, x < y → w x < w y := by
  rw [descentSet_subset_compSet_iff_blocks]
  have hlen : (posSupportList M).length = M.readComp.length := by
    simpa using congrArg List.length (map_posSupportList_eq_readComp_blocks M)
  let p : Fin M.readComp.length → Fin β.length × Fin α.length :=
    fun k ↦ (posSupportList M)[k.val]'(by omega)
  let B : Fin M.readComp.length → Finset (Fin n) := fun k ↦ cellInterval M (p k).1 (p k).2
  have hB_cov : Finset.univ.biUnion (compBlock M.readComp) = Finset.univ.biUnion B := by
    rw [biUnion_compBlock]; symm; rw [Finset.eq_univ_iff_forall]; intro x
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (biUnion_compBlock β ▸ Finset.mem_univ x)
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (biUnion_col_cellInterval M j ▸ hxj)
    have hpos : 0 < M.toMatrix j i := card_cellInterval M j i ▸ Finset.card_pos.mpr ⟨x, hxi⟩
    have hlt := List.idxOf_lt_length_of_mem ((mem_posSupportList_iff M (j, i)).mpr hpos)
    refine Finset.mem_biUnion.mpr ⟨⟨(posSupportList M).idxOf (j, i), by omega⟩,
      Finset.mem_univ _, ?_⟩; dsimp only [B, p]; rwa [List.getElem_idxOf hlt]
  have hB_card : ∀ k, (compBlock M.readComp k).card = (B k).card := fun k ↦ by
    dsimp only [B, p]; rw [card_compBlock, card_cellInterval]
    change M.readComp.blocks[k.val]'k.isLt = _
    simpa using List.getElem_of_eq (map_posSupportList_eq_readComp_blocks M).symm k.isLt
  have hB_lt : ∀ {k₁ k₂}, k₁ < k₂ → ∀ {x y}, x ∈ B k₁ → y ∈ B k₂ → x < y :=
    fun {k₁ k₂} hk {x y} hx hy ↦ by
      rcases List.pairwise_iff_getElem.mp (pairwise_posSupportList M) k₁.val k₂.val
        (by omega) (by omega) hk with hj | ⟨hj, hi⟩
      · have hsub : ∀ k, B k ⊆ compBlock β (p k).1 := fun k _ hz ↦ biUnion_col_cellInterval M _ ▸
          Finset.mem_biUnion.mpr ⟨(p k).2, Finset.mem_univ _, hz⟩
        exact compBlock_lt_of_lt hj (hsub k₁ hx) (hsub k₂ hy)
      · dsimp only [B, p] at hx hy; rw [hj] at hx; exact cellInterval_lt_of_col_lt M _ hi hx hy
  have hblock_eq := eq_of_ordered_biUnion hB_cov hB_card compBlock_lt_of_lt hB_lt
  refine ⟨fun h j i x hx y hy hxy ↦ ?_, fun h k x hx y hy hxy ↦ ?_⟩
  · have hpos : 0 < M.toMatrix j i := card_cellInterval M j i ▸ Finset.card_pos.mpr ⟨x, hx⟩
    have hlt := List.idxOf_lt_length_of_mem ((mem_posSupportList_iff M (j, i)).mpr hpos)
    let k : Fin M.readComp.length := ⟨(posSupportList M).idxOf (j, i), by omega⟩
    have hb : compBlock M.readComp k = cellInterval M j i := by
      rw [hblock_eq k]; dsimp only [B, p]; rw [List.getElem_idxOf hlt]
    exact h k x (hb ▸ hx) y (hb ▸ hy) hxy
  · rw [hblock_eq k] at hx hy; exact h (p k).1 (p k).2 x hx y hy hxy

private def mackeyMatrix {n : ℕ} (α β : Composition n) (v : Equiv.Perm (Fin n)) :
    NonnegCompMatrix α β where
  toMatrix := Matrix.of fun j i ↦ ((compBlock β j).filter fun x ↦ v x ∈ compBlock α i).card
  col_sum i := by
    simp only [Matrix.of_apply]; rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (pairwiseDisjoint_compBlock β (Set.mem_univ _) (Set.mem_univ _) hne))]
    have hbi : (Finset.univ.biUnion fun j ↦ (compBlock β j).filter fun x ↦ v x ∈ compBlock α i) =
        (compBlock α i).map v.symm.toEmbedding := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨fun ⟨_, _, hvx⟩ ↦ ⟨v x, hvx, v.symm_apply_apply x⟩, fun ⟨y, hy, hx⟩ ↦ ?_⟩; subst hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp
        (biUnion_compBlock β ▸ Finset.mem_univ (v.symm y))
      exact ⟨j, hxj, by simpa using hy⟩
    rw [hbi, Finset.card_map, card_compBlock]
  row_sum j := by
    simp only [Matrix.of_apply]; rw [← Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_filter]; intro x _ h₁ h₂
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_compBlock α (Set.mem_univ _) (Set.mem_univ _) hne) h₁ h₂)]
    have hbi : (Finset.univ.biUnion fun i ↦ (compBlock β j).filter fun x ↦ v x ∈ compBlock α i) =
        compBlock β j := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
        let ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (biUnion_compBlock α ▸ Finset.mem_univ (v x))
        ⟨i, hx, hvi⟩⟩
    rw [hbi, card_compBlock]

private lemma cellInterval_mackeyMatrix_eq {n : ℕ} {α β : Composition n} {v : Equiv.Perm (Fin n)}
    (hv : v.descentSet ⊆ compSet β) (j : Fin β.length) (i : Fin α.length) :
    cellInterval (mackeyMatrix α β v) j i =
      (compBlock β j).filter (fun x ↦ v x ∈ compBlock α i) := by
  let S := fun i' : Fin α.length ↦ (compBlock β j).filter (fun x ↦ v x ∈ compBlock α i')
  refine eq_of_ordered_biUnion (B := S) ?_ (fun i' ↦ card_cellInterval _ j i')
    (cellInterval_lt_of_col_lt (mackeyMatrix α β v) j) (fun {i₁ i₂} hi {x y} hx hy ↦ ?_) i
  · rw [biUnion_col_cellInterval]; symm; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨i', _, hvi⟩ := Finset.mem_biUnion.mp (biUnion_compBlock α ▸ Finset.mem_univ (v x))
      ⟨i', hx, hvi⟩⟩
  · simp only [S, Finset.mem_filter] at hx hy; have hvlt := compBlock_lt_of_lt hi hx.2 hy.2
    by_contra! hyx; rcases eq_or_lt_of_le hyx with rfl | hlt; · exact hvlt.ne rfl
    · exact absurd (hvlt.trans ((descentSet_subset_compSet_iff_blocks.mp hv) j y hy.1 x hx.1 hlt))
        (lt_irrefl _)

private lemma mackey_left_inv {n : ℕ} {α β : Composition n} {u₁ v₁ u₂ v₂ : Equiv.Perm (Fin n)}
    (hu₁ : u₁.descentSet ⊆ compSet α) (hv₁ : v₁.descentSet ⊆ compSet β)
    (hu₂ : u₂.descentSet ⊆ compSet α) (hv₂ : v₂.descentSet ⊆ compSet β)
    (hM : mackeyMatrix α β v₁ = mackeyMatrix α β v₂) (hw : u₁ * v₁ = u₂ * v₂) :
    (u₁, v₁) = (u₂, v₂) := by
  have him : ∀ (u v : Equiv.Perm (Fin n)), v.descentSet ⊆ compSet β → ∀ i : Fin α.length,
      (compBlock α i).image u = Finset.univ.biUnion fun j ↦
        (cellInterval (mackeyMatrix α β v) j i).image (u * v) := fun u v hv i ↦ by
    ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨y, hy, hzy⟩ ↦ ?_, fun ⟨j, x, hx, hzx⟩ ↦ ?_⟩
    · subst hzy; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp
        (biUnion_compBlock β ▸ Finset.mem_univ (v.symm y))
      refine ⟨j, v.symm y, ?_, by simp⟩; rw [cellInterval_mackeyMatrix_eq hv, Finset.mem_filter]
      exact ⟨hj, by simpa using hy⟩
    · rw [cellInterval_mackeyMatrix_eq hv, Finset.mem_filter] at hx; exact ⟨v x, hx.2, hzx⟩
  have hu : u₁ = u₂ := perm_eq_of_image_compBlock α hu₁ hu₂ fun i ↦ by
    rw [him u₁ v₁ hv₁ i, him u₂ v₂ hv₂ i, hM, hw]
  subst hu; exact Prod.ext rfl (mul_left_cancel hw)

private lemma mackey_surj {n : ℕ} {α β : Composition n} (M : NonnegCompMatrix α β)
    {w : Equiv.Perm (Fin n)} (hMw : w.descentSet ⊆ compSet M.readComp) :
    ∃ u v : Equiv.Perm (Fin n), u.descentSet ⊆ compSet α ∧ v.descentSet ⊆ compSet β ∧
      mackeyMatrix α β v = M ∧ u * v = w := by
  let C : Fin α.length → Finset (Fin n) := fun i ↦
    Finset.univ.biUnion fun j ↦ (cellInterval M j i).image w
  have hC_disj : (Set.univ : Set (Fin α.length)).PairwiseDisjoint C := fun i₁ _ i₂ _ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨j₁, _, hzj₁⟩ := Finset.mem_biUnion.mp hz₁
    obtain ⟨j₂, _, hzj₂⟩ := Finset.mem_biUnion.mp hz₂
    exact Finset.disjoint_left.mp (disjoint_image_of_injective w.injective
      (pairwiseDisjoint_all_cellInterval M (Set.mem_univ (j₁, i₁)) (Set.mem_univ (j₂, i₂))
        (fun h ↦ hne (Prod.ext_iff.mp h).2))) hzj₁ hzj₂
  have hC_card : ∀ i, (C i).card = α.blocksFun i := fun i ↦ by
    dsimp only [C]; rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ disjoint_image_of_injective
      w.injective (pairwiseDisjoint_all_cellInterval M (Set.mem_univ (j₁, i))
        (Set.mem_univ (j₂, i)) (fun h ↦ hne (Prod.ext_iff.mp h).1)))]
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.card_image_of_injective _ w.injective, card_cellInterval], M.col_sum i]
  let u := permOfBlockPartition α C hC_card hC_disj; let v := u⁻¹ * w
  have hu_desc := permOfBlockPartition_descentSet_subset α C hC_card hC_disj
  have hv_maps : ∀ j i, ∀ x ∈ cellInterval M j i, v x ∈ compBlock α i := fun j i x hx ↦ by
    have hwx : w x ∈ C i :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem w hx⟩
    rw [← permOfBlockPartition_image_compBlock α C hC_card hC_disj i] at hwx
    obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp hwx
    rwa [show v x = y by change u⁻¹ (w x) = y; rw [← hyw]; exact u.symm_apply_apply y]
  have hv_desc : v.descentSet ⊆ compSet β := by
    rw [descentSet_subset_compSet_iff_blocks]; intro j x hx y hy hxy
    rw [← biUnion_col_cellInterval M j, Finset.mem_biUnion] at hx hy
    obtain ⟨i₁, _, hx₁⟩ := hx; obtain ⟨i₂, _, hy₂⟩ := hy
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact compBlock_lt_of_lt hlt (hv_maps j i₁ x hx₁) (hv_maps j i₂ y hy₂)
    · have hwxy := (descentSet_subset_compSet_readComp_iff M w).mp hMw j i₁ x hx₁ y hy₂ hxy
      rw [show w x = u (v x) by simp [v], show w y = u (v y) by simp [v]] at hwxy
      by_contra! hvyx; rcases eq_or_lt_of_le hvyx with heq | hlt_vy
      · rw [heq] at hwxy; exact lt_irrefl _ hwxy
      · exact absurd (hwxy.trans ((descentSet_subset_compSet_iff_blocks.mp hu_desc) i₁
          (v y) (hv_maps j i₁ y hy₂) (v x) (hv_maps j i₁ x hx₁) hlt_vy)) (lt_irrefl _)
    · exact absurd (hxy.trans (cellInterval_lt_of_col_lt M j hgt hy₂ hx₁)) (lt_irrefl _)
  have hM_eq : mackeyMatrix α β v = M := by
    ext j i; change ((compBlock β j).filter fun x ↦ v x ∈ compBlock α i).card = M.toMatrix j i
    have hset : ((compBlock β j).filter fun x ↦ v x ∈ compBlock α i) = cellInterval M j i := by
      ext x; simp only [Finset.mem_filter]; refine ⟨fun ⟨hxB, hvx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨i', _, hxi'⟩ := Finset.mem_biUnion.mp (biUnion_col_cellInterval M j ▸ hxB)
        exact (eq_or_ne i' i).elim (· ▸ hxi') fun hi ↦ absurd hvx (Finset.disjoint_left.mp
          (pairwiseDisjoint_compBlock α (Set.mem_univ _) (Set.mem_univ _) hi)
          (hv_maps j i' x hxi'))
      · exact ⟨biUnion_col_cellInterval M j ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩,
          hv_maps j i x hx⟩
    rw [hset, card_cellInterval]
  exact ⟨u, v, hu_desc, hv_desc, hM_eq, by simp [v]⟩

/-- **Solomon's Mackey Formula**: `bElem R α * bElem R β = ∑ M, bElem R M.readComp`. -/
theorem bElem_mul_bElem (R : Type*) [Semiring R] {n : ℕ} (α β : Composition n) :
    bElem R α * bElem R β = ∑ M : NonnegCompMatrix α β, bElem R M.readComp := by
  classical
  simp only [bElem_def, bElemSet_def]; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_sigma (s := (Finset.univ : Finset (NonnegCompMatrix α β)))
    (t := fun M ↦
      Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ w.descentSet ⊆ compSet M.readComp)
    (f := fun p ↦ MonoidAlgebra.single p.2 (1 : R))]
  refine Finset.sum_bij (fun uv _ ↦ ⟨mackeyMatrix α β uv.2, uv.1 * uv.2⟩) ?_ ?_ ?_
    (fun ⟨_, _⟩ _ ↦ by simp [MonoidAlgebra.single_mul_single])
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [descentSet_subset_compSet_readComp_iff]; intro j i x hx y hy hxy
    rw [cellInterval_mackeyMatrix_eq huv.2, Finset.mem_filter] at hx hy
    exact (descentSet_subset_compSet_iff_blocks.mp huv.1) i (v x) hx.2 (v y) hy.2
      ((descentSet_subset_compSet_iff_blocks.mp huv.2) j x hx.1 y hy.1 hxy)
  · rintro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at huv₁ huv₂
    obtain ⟨hM, hw⟩ := Sigma.mk.inj_iff.mp heq
    exact mackey_left_inv huv₁.1 huv₁.2 huv₂.1 huv₂.2 hM (eq_of_heq hw)
  · rintro ⟨M, w⟩ hMw
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hMw
    obtain ⟨u, v, hu, hv, hM, hw⟩ := mackey_surj M hMw
    refine ⟨(u, v), ?_, Sigma.ext hM (heq_of_eq hw)⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hu, hv⟩

/-- Solomon's descent subalgebra $\Sigma_n(R) \subseteq R[S_n]$, spanned by `bElem R α`. -/
noncomputable def descentSubalgebra (R : Type*) [CommSemiring R] (n : ℕ) :
    Subalgebra R (MonoidAlgebra R (Equiv.Perm (Fin n))) where
  carrier := Submodule.span R (Set.range (bElem R (n := n)))
  add_mem' ha hb := add_mem ha hb
  mul_mem' {a b} ha hb := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
      (fun r x _ hx ↦ by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r hx) ha
    rintro _ ⟨α, rfl⟩; refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
      (fun r x _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r hx) hb
    rintro _ ⟨β, rfl⟩; rw [bElem_mul_bElem]
    exact sum_mem fun M _ ↦ Submodule.subset_span ⟨M.readComp, rfl⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← bElem_top R n]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⊤, rfl⟩)

/-- Membership in `descentSubalgebra R n` iff in `Submodule.span R (Set.range (bElem R))`. -/
@[grind =] theorem mem_descentSubalgebra_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {a : MonoidAlgebra R (Equiv.Perm (Fin n))} :
    a ∈ descentSubalgebra R n ↔ a ∈ Submodule.span R (Set.range (bElem R (n := n))) := by rfl

/-- Every $\mathbf{B}$-basis element `bElem R α` belongs to `descentSubalgebra R n`. -/
@[simp] theorem bElem_mem_descentSubalgebra (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : bElem R α ∈ descentSubalgebra R n :=
  mem_descentSubalgebra_iff.mpr (Submodule.subset_span ⟨α, rfl⟩)

end DescentAlgebra
