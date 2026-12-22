module

public import PaperLib.AlgebraicTopology.MergeTree.Basic
public import PaperLib.AlgebraicTopology.MergeTree.Barcode
public import PaperLib.AlgebraicTopology.MergeTree.Interleaving

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Elder Rule for Cellular Merge Trees

This module formalizes the Elder Rule assigning a canonical extended persistence barcode to any
finite cellular merge tree `T : MergeTree V`. Starting from monotone leaf orderings
`MonoLeafOrder T`, we construct the elder death point `T.elderDeath ord i hi` for each non-initial
leaf index `i > 0`, characterize it as the unique ancestor above `ord i` and some earlier leaf
minimizing height, prove that the elder death points exhaust all branch points of `T`, and define
the ordered barcode `T.elderBarcodeWith ord`.

By proving invariance under adjacent swaps of equal-height leaves and inducting on inversion
count, we establish complete order independence and obtain the canonical invariant
`T.elderBarcode`, verify its cardinality, infinite-bar count, isomorphism invariance, and
behavior under height shifts `shiftHeight`, lift it to a pseudometric `MT.bottleneckPseudoMetric`
on the isomorphism moduli space `MT`, and evaluate concrete witnesses on `trivialOneLeafTree`
and `starThreeLeafTree`.

## Main declarations

- `AlgebraicTopology.MergeTree.MonoLeafOrder`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.leavesEquiv`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.indexOf`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.ofOrderKey`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.monotone_ofOrderKey`,
  `AlgebraicTopology.MergeTree.defaultMonoLeafOrder`,
  `AlgebraicTopology.MergeTree.exists_monoLeafOrder`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.ofIso`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.perm`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.swap`,
  `AlgebraicTopology.MergeTree.MonoLeafOrder.swapAdjacent`: monotone leaf orderings and
  operations.
- `AlgebraicTopology.MergeTree.elderDeath`, `AlgebraicTopology.MergeTree.le_elderDeath`,
  `AlgebraicTopology.MergeTree.exists_lt_le_elderDeath`,
  `AlgebraicTopology.MergeTree.elderDeath_le_of_le`,
  `AlgebraicTopology.MergeTree.toFun_le_toFun_elderDeath`,
  `AlgebraicTopology.MergeTree.existsUnique_elderDeath`,
  `AlgebraicTopology.MergeTree.isBranchPoint_elderDeath`,
  `AlgebraicTopology.MergeTree.exists_elderDeath_eq_of_isBranchPoint`: elder death points and
  branch-point correspondence.
- `AlgebraicTopology.ExtendedPersistence.BarcodeInterval.shift`,
  `AlgebraicTopology.MergeTree.elderInterval`,
  `AlgebraicTopology.MergeTree.elderBarcodeWith`,
  `AlgebraicTopology.MergeTree.elderBarcodeWith_swapAdjacent`,
  `AlgebraicTopology.MergeTree.elderBarcodeWith_eq_of_eq`,
  `AlgebraicTopology.MergeTree.elderBarcode`,
  `AlgebraicTopology.MergeTree.elderBarcode_eq_elderBarcodeWith`,
  `AlgebraicTopology.MergeTree.elderBarcode_card`,
  `AlgebraicTopology.MergeTree.elderBarcode_infiniteCount`,
  `AlgebraicTopology.MergeTree.Iso.elderBarcode_eq`,
  `AlgebraicTopology.MergeTree.elderBarcode_shiftHeight`: elder barcode and invariance theorems.
- `AlgebraicTopology.MT.elderBarcode`, `AlgebraicTopology.toMT_elderBarcode`,
  `AlgebraicTopology.MT.bottleneckPseudoMetric`,
  `AlgebraicTopology.MT.bottleneckPseudoMetric_dist`,
  `AlgebraicTopology.trivialOneLeafTree_elderBarcode`,
  `AlgebraicTopology.starThreeLeafTree_elderBarcode`,
  `AlgebraicTopology.bottleneckPseudoMetric_dist_trivialOneLeafTree_starThreeLeafTree`: moduli
  barcode, bottleneck pseudometric, and concrete witnesses.

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

open Filter Function Set ExtendedPersistence

namespace ExtendedPersistence

namespace BarcodeInterval

/-- Shift both endpoints of an extended barcode interval `[b, d)` by a real constant `c`. -/
noncomputable def shift (c : ℝ) (I : BarcodeInterval) : BarcodeInterval where
  birth := I.birth + c
  death := I.death.map (· + c)
  birth_le := by
    cases hd : I.death with
    | top => simp
    | coe d =>
      have h := I.birth_le
      rw [hd, WithTop.coe_le_coe] at h
      simpa using show I.birth + c ≤ d + c by linarith

lemma shift_def (c : ℝ) (I : BarcodeInterval) :
    I.shift c = ⟨I.birth + c, I.death.map (· + c), by
      cases hd : I.death with
      | top => simp
      | coe d =>
        have h := I.birth_le
        rw [hd, WithTop.coe_le_coe] at h
        simpa using show I.birth + c ≤ d + c by linarith⟩ := by rfl

@[simp, grind =] lemma shift_birth (c : ℝ) (I : BarcodeInterval) :
    (I.shift c).birth = I.birth + c := by rfl

@[simp, grind =] lemma shift_death (c : ℝ) (I : BarcodeInterval) :
    (I.shift c).death = I.death.map (· + c) := by rfl

@[simp, grind =] lemma shift_ofFinite (c b d : ℝ) (h : b ≤ d) :
    (BarcodeInterval.ofFinite b d h).shift c =
      BarcodeInterval.ofFinite (b + c) (d + c) (by linarith) := by
  ext <;> simp

@[simp, grind =] lemma shift_ofInfinite (c b : ℝ) :
    (BarcodeInterval.ofInfinite b).shift c = BarcodeInterval.ofInfinite (b + c) := by
  ext <;> simp

end BarcodeInterval

end ExtendedPersistence

namespace MergeTree

/-! ### 1. Monotone Leaf Orderings -/

section MonoLeafOrderDefs

variable {V : Type*} [Fintype V] (T : MergeTree V)

/-- A height-nondecreasing enumeration of all leaves of a cellular merge tree `T`. -/
structure MonoLeafOrder where
  /-- Leaf assignment on `Fin T.leaves.card`. -/
  toFun : Fin T.leaves.card → T
  /-- Injectivity of the enumeration. -/
  injective : Function.Injective toFun
  /-- Every enumerated point is a leaf of `T`. -/
  mem_leaves : ∀ i, toFun i ∈ T.leaves
  /-- Leaf heights are nondecreasing along `i : Fin T.leaves.card`. -/
  monotone_height : Monotone (fun i ↦ T (toFun i))

namespace MonoLeafOrder

variable {T}

instance instFunLike : FunLike (MonoLeafOrder T) (Fin T.leaves.card) T where
  coe := MonoLeafOrder.toFun
  coe_injective ord₁ ord₂ h := by cases ord₁; cases ord₂; cases h; rfl

@[ext] theorem ext {ord₁ ord₂ : MonoLeafOrder T} (h : ∀ i, ord₁ i = ord₂ i) : ord₁ = ord₂ :=
  DFunLike.ext ord₁ ord₂ h

@[simp, grind =] lemma coe_mk (f : Fin T.leaves.card → T) (hinj : Function.Injective f)
    (hmem : ∀ i, f i ∈ T.leaves) (hmono : Monotone (fun i ↦ T (f i))) (i : Fin T.leaves.card) :
    (⟨f, hinj, hmem, hmono⟩ : MonoLeafOrder T) i = f i := by rfl

@[simp] lemma toFun_eq_coe (ord : MonoLeafOrder T) : ord.toFun = ord := by rfl

theorem apply_injective (ord : MonoLeafOrder T) : Function.Injective ord := ord.injective

@[simp] theorem apply_eq_iff (ord : MonoLeafOrder T) {i j : Fin T.leaves.card} :
    ord i = ord j ↔ i = j := ord.apply_injective.eq_iff

theorem apply_mem_leaves (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    ord i ∈ T.leaves := ord.mem_leaves i

theorem isLeaf (ord : MonoLeafOrder T) (i : Fin T.leaves.card) : T.IsLeaf (ord i) :=
  T.mem_leaves_iff.mp (ord.mem_leaves i)

theorem monotone_toFun (ord : MonoLeafOrder T) : Monotone (fun i ↦ T (ord i)) :=
  ord.monotone_height

/-- Surjectivity of a `MonoLeafOrder T` onto `T.leaves`. -/
theorem surjective_leaves (ord : MonoLeafOrder T) :
    ∀ l ∈ T.leaves, ∃ i : Fin T.leaves.card, ord i = l := by
  classical
  have himg : Finset.univ.image (fun i : Fin T.leaves.card ↦ ord i) = T.leaves := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ ↦ ord.mem_leaves i) ?_
    rw [Finset.card_image_of_injective _ ord.apply_injective, Finset.card_fin]
  intro l hl
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ hl)
  exact ⟨i, hi⟩

/-- Bijection between `Fin T.leaves.card` and the subtype `T.leaves` induced by `ord`. -/
noncomputable def leavesEquiv (ord : MonoLeafOrder T) : Fin T.leaves.card ≃ T.leaves :=
  Equiv.ofBijective (fun i ↦ ⟨ord i, ord.mem_leaves i⟩)
    ⟨fun _ _ h ↦ ord.apply_injective (congrArg Subtype.val h),
     fun ⟨l, hl⟩ ↦ let ⟨i, hi⟩ := ord.surjective_leaves l hl; ⟨i, Subtype.ext hi⟩⟩

lemma leavesEquiv_def (ord : MonoLeafOrder T) :
    ord.leavesEquiv = Equiv.ofBijective (fun i ↦ ⟨ord i, ord.mem_leaves i⟩)
      ⟨fun _ _ h ↦ ord.apply_injective (congrArg Subtype.val h),
       fun ⟨l, hl⟩ ↦ let ⟨i, hi⟩ := ord.surjective_leaves l hl; ⟨i, Subtype.ext hi⟩⟩ := by
  rfl

@[simp, grind =] lemma leavesEquiv_apply (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    (ord.leavesEquiv i : T) = ord i := by rfl

/-- Unique index in `Fin T.leaves.card` of a leaf `l ∈ T.leaves` under `ord`. -/
noncomputable def indexOf (ord : MonoLeafOrder T) {l : T} (hl : l ∈ T.leaves) :
    Fin T.leaves.card :=
  ord.leavesEquiv.symm ⟨l, hl⟩

lemma indexOf_def (ord : MonoLeafOrder T) {l : T} (hl : l ∈ T.leaves) :
    ord.indexOf hl = ord.leavesEquiv.symm ⟨l, hl⟩ := by rfl

@[simp, grind =] lemma apply_indexOf (ord : MonoLeafOrder T) {l : T} (hl : l ∈ T.leaves) :
    ord (ord.indexOf hl) = l :=
  congrArg Subtype.val (ord.leavesEquiv.apply_symm_apply ⟨l, hl⟩)

@[simp, grind =] lemma indexOf_apply (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    ord.indexOf (ord.mem_leaves i) = i :=
  ord.leavesEquiv.symm_apply_apply i

lemma indexOf_eq_iff (ord : MonoLeafOrder T) {l : T} (hl : l ∈ T.leaves)
    {i : Fin T.leaves.card} : ord.indexOf hl = i ↔ l = ord i :=
  ⟨fun h ↦ by rw [← h, ord.apply_indexOf hl], fun h ↦ by subst h; exact ord.indexOf_apply i⟩

/-- Construct a `MonoLeafOrder T` by sorting leaves with respect to any linear order key `key`
strictly refining height `T`. -/
noncomputable def ofOrderKey {α : Type*} [LinearOrder α] (key : T → α)
    (hkey : ∀ {x y : T}, T x < T y → key x < key y) : MonoLeafOrder T :=
  let e : Fin T.leaves.card ≃ T.leaves := T.leaves.equivFin.symm
  let raw : Fin T.leaves.card → T := fun i ↦ (e i : T)
  let σ : Equiv.Perm (Fin T.leaves.card) := Tuple.sort (fun i ↦ key (raw i))
  { toFun := raw ∘ σ
    injective := (Subtype.coe_injective.comp e.injective).comp σ.injective
    mem_leaves := fun i ↦ (e (σ i)).property
    monotone_height := fun _ _ hij ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (hkey hlt) (not_lt_of_ge (Tuple.monotone_sort (fun k ↦ key (raw k)) hij)) }

theorem monotone_ofOrderKey {α : Type*} [LinearOrder α] (key : T → α)
    (hkey : ∀ {x y : T}, T x < T y → key x < key y) :
    Monotone (fun i ↦ key (ofOrderKey key hkey i)) := by
  let e : Fin T.leaves.card ≃ T.leaves := T.leaves.equivFin.symm
  exact Tuple.monotone_sort fun i ↦ key (e i : T)

/-- Push forward a monotone leaf ordering along a merge tree isomorphism `φ : T₁.Iso T₂`. -/
noncomputable def ofIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} (φ : T₁.Iso T₂) (ord : MonoLeafOrder T₁) :
    MonoLeafOrder T₂ where
  toFun i := φ.toHomeomorph (ord (Fin.cast φ.leaves_card_eq.symm i))
  injective := (φ.toHomeomorph.injective.comp ord.apply_injective).comp (Fin.cast_injective _)
  mem_leaves i := T₂.mem_leaves_iff.mpr ((φ.isLeaf_iff _).mpr (ord.isLeaf _))
  monotone_height i j hij := by
    change T₂ (φ.toHomeomorph (ord (Fin.cast φ.leaves_card_eq.symm i))) ≤
      T₂ (φ.toHomeomorph (ord (Fin.cast φ.leaves_card_eq.symm j)))
    rw [φ.map_toFun, φ.map_toFun]
    exact ord.monotone_height hij

lemma ofIso_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} (φ : T₁.Iso T₂) (ord : MonoLeafOrder T₁) :
    ord.ofIso φ = ⟨fun i ↦ φ.toHomeomorph (ord (Fin.cast φ.leaves_card_eq.symm i)),
      (φ.toHomeomorph.injective.comp ord.apply_injective).comp (Fin.cast_injective _),
      fun i ↦ T₂.mem_leaves_iff.mpr ((φ.isLeaf_iff _).mpr (ord.isLeaf _)),
      fun _ _ hij ↦ by
        change T₂ (φ.toHomeomorph _) ≤ T₂ (φ.toHomeomorph _)
        rw [φ.map_toFun, φ.map_toFun]; exact ord.monotone_height hij⟩ := by rfl

@[simp, grind =] lemma ofIso_apply {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} (φ : T₁.Iso T₂) (ord : MonoLeafOrder T₁)
    (i : Fin T₂.leaves.card) :
    ord.ofIso φ i = φ.toHomeomorph (ord (Fin.cast φ.leaves_card_eq.symm i)) := by rfl

/-- Permute a monotone leaf ordering by a permutation `σ` preserving leaf heights. -/
noncomputable def perm (ord : MonoLeafOrder T) (σ : Equiv.Perm (Fin T.leaves.card))
    (hσ : ∀ i, T (ord (σ i)) = T (ord i)) : MonoLeafOrder T where
  toFun := ord ∘ σ
  injective := ord.apply_injective.comp σ.injective
  mem_leaves i := ord.mem_leaves (σ i)
  monotone_height i j hij := by
    change T (ord (σ i)) ≤ T (ord (σ j))
    rw [hσ i, hσ j]; exact ord.monotone_height hij

lemma perm_def (ord : MonoLeafOrder T) (σ : Equiv.Perm (Fin T.leaves.card))
    (hσ : ∀ i, T (ord (σ i)) = T (ord i)) :
    ord.perm σ hσ = ⟨ord ∘ σ, ord.apply_injective.comp σ.injective, fun i ↦ ord.mem_leaves (σ i),
      fun _ _ hij ↦ by
        change T (ord (σ _)) ≤ T (ord (σ _))
        rw [hσ, hσ]; exact ord.monotone_height hij⟩ := by rfl

@[simp, grind =] lemma perm_apply (ord : MonoLeafOrder T) (σ : Equiv.Perm (Fin T.leaves.card))
    (hσ : ∀ i, T (ord (σ i)) = T (ord i)) (i : Fin T.leaves.card) :
    ord.perm σ hσ i = ord (σ i) := by rfl

/-- Swap two equal-height leaves at indices `k₁, k₂` in a monotone leaf ordering. -/
noncomputable def swap (ord : MonoLeafOrder T) (k₁ k₂ : Fin T.leaves.card)
    (heq : T (ord k₁) = T (ord k₂)) : MonoLeafOrder T :=
  ord.perm (Equiv.swap k₁ k₂) fun i ↦ by
    by_cases h1 : i = k₁
    · subst h1; simp [heq]
    · by_cases h2 : i = k₂
      · subst h2; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma swap_def (ord : MonoLeafOrder T) (k₁ k₂ : Fin T.leaves.card)
    (heq : T (ord k₁) = T (ord k₂)) :
    ord.swap k₁ k₂ heq = ord.perm (Equiv.swap k₁ k₂) (fun i ↦ by
      by_cases h1 : i = k₁
      · subst h1; simp [heq]
      · by_cases h2 : i = k₂
        · subst h2; simp [heq]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]) := by rfl

@[simp, grind =] lemma swap_apply (ord : MonoLeafOrder T) (k₁ k₂ : Fin T.leaves.card)
    (heq : T (ord k₁) = T (ord k₂)) (i : Fin T.leaves.card) :
    ord.swap k₁ k₂ heq i = ord (Equiv.swap k₁ k₂ i) := by rfl

/-- Swap two adjacent equal-height leaves at positions `k` and `k + 1`. -/
noncomputable def swapAdjacent (ord : MonoLeafOrder T) (k : Fin T.leaves.card)
    (hk : k.val + 1 < T.leaves.card) (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩)) :
    MonoLeafOrder T :=
  ord.swap k ⟨k.val + 1, hk⟩ heq

lemma swapAdjacent_def (ord : MonoLeafOrder T) (k : Fin T.leaves.card)
    (hk : k.val + 1 < T.leaves.card) (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩)) :
    ord.swapAdjacent k hk heq = ord.swap k ⟨k.val + 1, hk⟩ heq := by rfl

@[simp, grind =] lemma swapAdjacent_apply (ord : MonoLeafOrder T) (k : Fin T.leaves.card)
    (hk : k.val + 1 < T.leaves.card) (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩))
    (i : Fin T.leaves.card) :
    ord.swapAdjacent k hk heq i = ord (Equiv.swap k ⟨k.val + 1, hk⟩ i) := by rfl

end MonoLeafOrder

/-- Canonical monotone leaf ordering of `T` obtained by sorting leaves by height `T`. -/
noncomputable def defaultMonoLeafOrder : MonoLeafOrder T :=
  MonoLeafOrder.ofOrderKey (T : T → ℝ) fun h ↦ h

lemma defaultMonoLeafOrder_def :
    T.defaultMonoLeafOrder = MonoLeafOrder.ofOrderKey (T : T → ℝ) fun h ↦ h := by rfl

/-- Every finite cellular merge tree admits at least one monotone leaf ordering. -/
theorem exists_monoLeafOrder : Nonempty (MonoLeafOrder T) := ⟨T.defaultMonoLeafOrder⟩

end MonoLeafOrderDefs

/-! ### 2. Elder Death Points and Branch-Point Correspondence -/

section ElderDeath

variable {V : Type*} [Fintype V] (T : MergeTree V)

/-- Candidate least-common-ancestor merge points for leaf `ord i` with earlier leaves `j < i`. -/
noncomputable def elderDeathCandidates (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    Finset T := by
  classical exact (Finset.univ.filter (· < i)).image fun j ↦ T.lca (ord i) (ord j)

lemma elderDeathCandidates_def [DecidableEq T] (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    T.elderDeathCandidates ord i =
      (Finset.univ.filter (· < i)).image fun j ↦ T.lca (ord i) (ord j) := by
  classical
  dsimp only [elderDeathCandidates]
  exact congrArg (fun inst : DecidableEq T ↦
    @Finset.image (Fin T.leaves.card) T inst (fun j ↦ T.lca (ord i) (ord j))
      (Finset.univ.filter (· < i))) (Subsingleton.elim _ _)

lemma mem_elderDeathCandidates_iff (ord : MonoLeafOrder T) (i : Fin T.leaves.card) (x : T) :
    x ∈ T.elderDeathCandidates ord i ↔ ∃ j < i, T.lca (ord i) (ord j) = x := by
  classical simp [elderDeathCandidates_def]

lemma elderDeathCandidates_nonempty (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : (T.elderDeathCandidates ord i).Nonempty :=
  ⟨T.lca (ord i) (ord ⟨0, lt_trans hi i.isLt⟩),
    (T.mem_elderDeathCandidates_iff ord i _).mpr ⟨⟨0, lt_trans hi i.isLt⟩, hi, rfl⟩⟩

/-- Unique `T`-height minimizer among candidate merge points `lca (ord i) (ord j)` (`j < i`). -/
theorem existsUnique_min_elderDeathCandidates (ord : MonoLeafOrder T)
    (i : Fin T.leaves.card) (hi : 0 < i.val) :
    ∃! d ∈ T.elderDeathCandidates ord i, ∀ x ∈ T.elderDeathCandidates ord i, T d ≤ T x := by
  obtain ⟨d, hd, hdmin⟩ :=
    (T.elderDeathCandidates ord i).exists_min_image T (T.elderDeathCandidates_nonempty ord i hi)
  refine ⟨d, ⟨hd, hdmin⟩, fun d' ⟨hd', hd'min⟩ ↦ ?_⟩
  obtain ⟨j, _, rfl⟩ := (T.mem_elderDeathCandidates_iff ord i d).mp hd
  obtain ⟨j', _, rfl⟩ := (T.mem_elderDeathCandidates_iff ord i d').mp hd'
  rcases T.totalOrder_above (T.le_lca_left (ord i) (ord j))
      (T.le_lca_left (ord i) (ord j')) with hle | hle
  · exact (eq_of_le_of_not_lt hle fun hlt ↦
      absurd (T.strictMono_of_le hlt) (not_lt_of_ge (hd'min _ hd))).symm
  · exact eq_of_le_of_not_lt hle fun hlt ↦
      absurd (T.strictMono_of_le hlt) (not_lt_of_ge (hdmin _ hd'))

/-- The elder death point of leaf `ord i` (`0 < i.val`): the unique height-minimizing merge
ancestor of `ord i` with some earlier leaf `ord j` (`j < i`). -/
noncomputable def elderDeath (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : T :=
  (T.existsUnique_min_elderDeathCandidates ord i hi).choose

lemma elderDeath_def (ord : MonoLeafOrder T) (i : Fin T.leaves.card) (hi : 0 < i.val) :
    T.elderDeath ord i hi = (T.existsUnique_min_elderDeathCandidates ord i hi).choose := by rfl

lemma elderDeath_mem_candidates (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : T.elderDeath ord i hi ∈ T.elderDeathCandidates ord i := by
  rw [elderDeath_def]; exact (T.existsUnique_min_elderDeathCandidates ord i hi).choose_spec.1.1

lemma elderDeath_min_candidates (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) {x : T} (hx : x ∈ T.elderDeathCandidates ord i) :
    T (T.elderDeath ord i hi) ≤ T x := by
  rw [elderDeath_def]
  exact (T.existsUnique_min_elderDeathCandidates ord i hi).choose_spec.1.2 x hx

theorem exists_lt_elderDeath_eq_lca (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : ∃ j < i, T.elderDeath ord i hi = T.lca (ord i) (ord j) :=
  let ⟨j, hj, hEq⟩ :=
    (T.mem_elderDeathCandidates_iff ord i _).mp (T.elderDeath_mem_candidates ord i hi)
  ⟨j, hj, hEq.symm⟩

theorem le_elderDeath (ord : MonoLeafOrder T) (i : Fin T.leaves.card) (hi : 0 < i.val) :
    ord i ≤ T.elderDeath ord i hi := by
  obtain ⟨j, _, hEq⟩ := T.exists_lt_elderDeath_eq_lca ord i hi
  rw [hEq]; exact T.le_lca_left (ord i) (ord j)

theorem exists_lt_le_elderDeath (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : ∃ j < i, ord j ≤ T.elderDeath ord i hi :=
  let ⟨j, hj, hEq⟩ := T.exists_lt_elderDeath_eq_lca ord i hi
  ⟨j, hj, hEq ▸ T.le_lca_right (ord i) (ord j)⟩

theorem toFun_le_toFun_elderDeath (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : T (ord i) ≤ T (T.elderDeath ord i hi) :=
  T.monotone_toFun (T.le_elderDeath ord i hi)

/-- In the ancestor partial order, `T.elderDeath ord i hi` precedes every common ancestor of
`ord i` and any earlier leaf `ord j` (`j < i`). -/
theorem elderDeath_le_of_le (ord : MonoLeafOrder T) (i : Fin T.leaves.card) (hi : 0 < i.val)
    {x : T} (hix : ord i ≤ x) {j : Fin T.leaves.card} (hji : j < i) (hjx : ord j ≤ x) :
    T.elderDeath ord i hi ≤ x := by
  have hmem : T.lca (ord i) (ord j) ∈ T.elderDeathCandidates ord i :=
    (T.mem_elderDeathCandidates_iff ord i _).mpr ⟨j, hji, rfl⟩
  have hle_cand : T.elderDeath ord i hi ≤ T.lca (ord i) (ord j) := by
    rcases T.totalOrder_above (T.le_elderDeath ord i hi) (T.le_lca_left (ord i) (ord j)) with
      hle | hle
    · exact hle
    · exact (eq_of_le_of_not_lt hle fun hlt ↦
        absurd (T.strictMono_of_le hlt)
          (not_lt_of_ge (T.elderDeath_min_candidates ord i hi hmem))).ge
  exact hle_cand.trans (T.lca_le hix hjx)

/-- Optimization characterization of `elderDeath`: `T.elderDeath ord i hi` is the unique ancestor
of `ord i` and at least one earlier leaf `ord j` (`j < i`) minimizing the height function `T`. -/
theorem existsUnique_elderDeath (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) :
    ∃! d : T, (ord i ≤ d ∧ ∃ j < i, ord j ≤ d) ∧
      ∀ x : T, ord i ≤ x → (∃ j < i, ord j ≤ x) → T d ≤ T x := by
  refine ⟨T.elderDeath ord i hi,
    ⟨⟨T.le_elderDeath ord i hi, T.exists_lt_le_elderDeath ord i hi⟩,
      fun _ hix ⟨_, hji, hjx⟩ ↦ T.monotone_toFun (T.elderDeath_le_of_le ord i hi hix hji hjx)⟩,
    fun d' ⟨⟨hid', ⟨_, hji, hjd'⟩⟩, hd'min⟩ ↦ ?_⟩
  exact (eq_of_le_of_not_lt (T.elderDeath_le_of_le ord i hi hid' hji hjd') fun hlt ↦
    absurd (T.strictMono_of_le hlt)
      (not_lt_of_ge (hd'min _ (T.le_elderDeath ord i hi)
        (T.exists_lt_le_elderDeath ord i hi)))).symm

/-- Every elder death point `T.elderDeath ord i hi` is a branch point of `T`. -/
theorem isBranchPoint_elderDeath (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : T.IsBranchPoint (T.elderDeath ord i hi) :=
  let ⟨j, hji, hEq⟩ := T.exists_lt_elderDeath_eq_lca ord i hi
  ⟨ord i, ord j, ord.isLeaf i, ord.isLeaf j, fun h ↦ hji.ne (ord.apply_injective h).symm, hEq⟩

theorem toFun_elderDeath_mem_criticalValues (ord : MonoLeafOrder T) (i : Fin T.leaves.card)
    (hi : 0 < i.val) : T (T.elderDeath ord i hi) ∈ T.criticalValues :=
  T.mem_criticalValues_iff.mpr
    ⟨T.elderDeath ord i hi, Or.inr (T.isBranchPoint_elderDeath ord i hi), rfl⟩

/-- Merge tree isomorphisms commute with elder death points. -/
theorem Iso.map_elderDeath {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} (φ : T₁.Iso T₂) (ord : MonoLeafOrder T₁)
    (i : Fin T₁.leaves.card) (hi : 0 < i.val) :
    T₂.elderDeath (ord.ofIso φ) (Fin.cast φ.leaves_card_eq i) hi =
      φ.toHomeomorph (T₁.elderDeath ord i hi) := by
  obtain ⟨d, _, huniq⟩ :=
    T₂.existsUnique_elderDeath (ord.ofIso φ) (Fin.cast φ.leaves_card_eq i) hi
  have h1 : d = T₂.elderDeath (ord.ofIso φ) (Fin.cast φ.leaves_card_eq i) hi :=
    (huniq _ ⟨⟨T₂.le_elderDeath _ _ _, T₂.exists_lt_le_elderDeath _ _ _⟩,
      fun _ hx ⟨_, hj, hjx⟩ ↦ T₂.monotone_toFun (T₂.elderDeath_le_of_le _ _ _ hx hj hjx)⟩).symm
  have h2 : d = φ.toHomeomorph (T₁.elderDeath ord i hi) := by
    refine (huniq (φ.toHomeomorph (T₁.elderDeath ord i hi)) ⟨⟨?_, ?_⟩, ?_⟩).symm
    · simp only [MonoLeafOrder.ofIso_apply, Fin.cast_cast, Fin.cast_eq_self, φ.le_iff]
      exact T₁.le_elderDeath ord i hi
    · obtain ⟨j, hji, hje⟩ := T₁.exists_lt_le_elderDeath ord i hi
      refine ⟨Fin.cast φ.leaves_card_eq j, hji, ?_⟩
      simpa only [MonoLeafOrder.ofIso_apply, Fin.cast_cast, Fin.cast_eq_self, φ.le_iff] using hje
    · intro x hx ⟨j, hji, hjx⟩
      have hx_eq : T₂ x = T₁ (φ.toHomeomorph.symm x) := by
        have hm := φ.map_toFun (φ.toHomeomorph.symm x)
        rwa [Homeomorph.apply_symm_apply] at hm
      change T₂ (φ.toHomeomorph (T₁.elderDeath ord i hi)) ≤ T₂ x
      rw [φ.map_toFun, hx_eq]
      refine T₁.monotone_toFun (T₁.elderDeath_le_of_le ord i hi ?_
        (show Fin.cast φ.leaves_card_eq.symm j < i from hji) ?_)
      · rw [← φ.le_iff, Homeomorph.apply_symm_apply]
        simpa only [MonoLeafOrder.ofIso_apply, Fin.cast_cast, Fin.cast_eq_self] using hx
      · rw [← φ.le_iff, Homeomorph.apply_symm_apply]
        simpa only [MonoLeafOrder.ofIso_apply] using hjx
  exact h1.symm.trans h2

private lemma lca_lt_trans {u v w b : T} (huv : T.lca u v < b) (hvw : T.lca v w < b) :
    T.lca u w < b := by
  rcases T.totalOrder_above (T.le_lca_right u v) (T.le_lca_left v w) with h | h
  · exact (T.lca_le ((T.le_lca_left u v).trans h) (T.le_lca_right v w)).trans_lt hvw
  · exact (T.lca_le (T.le_lca_left u v) ((T.le_lca_right v w).trans h)).trans_lt huv

/-- Every branch point of `T` is realized as `T.elderDeath ord i hi` for any monotone leaf
ordering `ord` and some index `i` with `0 < i.val`. -/
theorem exists_elderDeath_eq_of_isBranchPoint (ord : MonoLeafOrder T) {b : T}
    (hb : T.IsBranchPoint b) :
    ∃ (i : Fin T.leaves.card) (hi : 0 < i.val), T.elderDeath ord i hi = b := by
  classical
  rcases hb with ⟨l₁, l₂, hl₁, hl₂, hne, rfl⟩
  let L : Finset (Fin T.leaves.card) := Finset.univ.filter fun k ↦ ord k ≤ T.lca l₁ l₂
  have hL_lt : ∀ k ∈ L, ord k < T.lca l₁ l₂ := fun k hk ↦
    lt_of_le_of_ne (Finset.mem_filter.mp hk).2 fun heq ↦ hne
      ((ord.isLeaf k l₁ (heq ▸ T.le_lca_left l₁ l₂)).trans
        (ord.isLeaf k l₂ (heq ▸ T.le_lca_right l₁ l₂)).symm)
  let i₁ := ord.indexOf (T.mem_leaves_iff.mpr hl₁)
  let i₂ := ord.indexOf (T.mem_leaves_iff.mpr hl₂)
  have hi₁L : i₁ ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [i₁] using T.le_lca_left l₁ l₂⟩
  have hi₂L : i₂ ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [i₂] using T.le_lca_right l₁ l₂⟩
  let k₀ := L.min' ⟨i₁, hi₁L⟩
  have hk₀L : k₀ ∈ L := Finset.min'_mem L ⟨i₁, hi₁L⟩
  let R : Finset (Fin T.leaves.card) := L.filter fun k ↦ T.lca (ord k₀) (ord k) = T.lca l₁ l₂
  have hR_ne : R.Nonempty := by
    by_contra hR; rw [Finset.not_nonempty_iff_eq_empty] at hR
    have hlt1 : T.lca (ord k₀) (ord i₁) < T.lca l₁ l₂ :=
      lt_of_le_of_ne (T.lca_le (Finset.mem_filter.mp hk₀L).2 (Finset.mem_filter.mp hi₁L).2)
        fun heq ↦ by have h : i₁ ∈ R := Finset.mem_filter.mpr ⟨hi₁L, heq⟩; rw [hR] at h; simp at h
    have hlt2 : T.lca (ord k₀) (ord i₂) < T.lca l₁ l₂ :=
      lt_of_le_of_ne (T.lca_le (Finset.mem_filter.mp hk₀L).2 (Finset.mem_filter.mp hi₂L).2)
        fun heq ↦ by have h : i₂ ∈ R := Finset.mem_filter.mpr ⟨hi₂L, heq⟩; rw [hR] at h; simp at h
    have hcontra := T.lca_lt_trans (T.lca_comm (ord i₁) (ord k₀) ▸ hlt1) hlt2
    simp only [i₁, i₂, ord.apply_indexOf] at hcontra; exact lt_irrefl _ hcontra
  let m := R.min' hR_ne
  have hmR : m ∈ R := R.min'_mem hR_ne
  have hmL : m ∈ L := (Finset.mem_filter.mp hmR).1
  have hm_eq : T.lca (ord k₀) (ord m) = T.lca l₁ l₂ := (Finset.mem_filter.mp hmR).2
  have hk₀_ne_m : k₀ ≠ m := fun heq ↦ (hL_lt k₀ hk₀L).ne (by
    have h := hm_eq; rwa [← heq, T.lca_eq_self_of_le le_rfl] at h)
  have hk₀_lt_m : k₀ < m := lt_of_le_of_ne (L.min'_le m hmL) hk₀_ne_m
  have hm_pos : 0 < m.val := lt_of_le_of_lt (Nat.zero_le _) hk₀_lt_m
  refine ⟨m, hm_pos, le_antisymm ?_ ?_⟩
  · exact T.elderDeath_le_of_le ord m hm_pos (Finset.mem_filter.mp hmL).2
      hk₀_lt_m (Finset.mem_filter.mp hk₀L).2
  · obtain ⟨j, hjm, hdeath⟩ := T.exists_lt_elderDeath_eq_lca ord m hm_pos
    rw [hdeath]
    rcases T.totalOrder_above (Finset.mem_filter.mp hmL).2 (T.le_lca_left (ord m) (ord j))
        with hle | hle
    · exact hle
    · rcases eq_or_lt_of_le hle with hEq | hj_lt
      · exact hEq.ge
      · exfalso
        have hjL : j ∈ L := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (T.le_lca_right (ord m) (ord j)).trans hj_lt.le⟩
        have hkj_lt : T.lca (ord k₀) (ord j) < T.lca l₁ l₂ :=
          lt_of_le_of_ne (T.lca_le (Finset.mem_filter.mp hk₀L).2 (Finset.mem_filter.mp hjL).2)
            fun hEq' ↦ (R.min'_le j (Finset.mem_filter.mpr ⟨hjL, hEq'⟩)).not_gt hjm
        exact (T.lca_lt_trans hkj_lt (T.lca_comm (ord m) (ord j) ▸ hj_lt)).ne hm_eq

end ElderDeath

/-! ### 3. Elder Barcode, Adjacent-Swap Invariance, and Order Independence -/

section ElderBarcode

variable {V : Type*} [Fintype V] (T : MergeTree V)

/-- The persistence interval paired with leaf `ord i` under the Elder Rule (`[T (ord 0), ∞)` for
`i = 0`, and `[T (ord i), T (T.elderDeath ord i hi))` for `i > 0`). -/
noncomputable def elderInterval (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    BarcodeInterval :=
  if hi : 0 < i.val then
    BarcodeInterval.ofFinite (T (ord i)) (T (T.elderDeath ord i hi))
      (T.toFun_le_toFun_elderDeath ord i hi)
  else
    BarcodeInterval.ofInfinite (T (ord i))

lemma elderInterval_def (ord : MonoLeafOrder T) (i : Fin T.leaves.card) :
    T.elderInterval ord i =
      if hi : 0 < i.val then
        BarcodeInterval.ofFinite (T (ord i)) (T (T.elderDeath ord i hi))
          (T.toFun_le_toFun_elderDeath ord i hi)
      else
        BarcodeInterval.ofInfinite (T (ord i)) := by rfl

@[simp] lemma elderInterval_of_pos (ord : MonoLeafOrder T) {i : Fin T.leaves.card}
    (hi : 0 < i.val) :
    T.elderInterval ord i = BarcodeInterval.ofFinite (T (ord i)) (T (T.elderDeath ord i hi))
      (T.toFun_le_toFun_elderDeath ord i hi) := by
  rw [elderInterval_def, dite_eq_left hi]

@[simp] lemma elderInterval_of_eq_zero (ord : MonoLeafOrder T) {i : Fin T.leaves.card}
    (hi : i.val = 0) :
    T.elderInterval ord i = BarcodeInterval.ofInfinite (T (ord i)) := by
  rw [elderInterval_def, dite_eq_right (by omega)]

@[simp, grind =] lemma elderInterval_death_eq_top_iff (ord : MonoLeafOrder T)
    (i : Fin T.leaves.card) : (T.elderInterval ord i).death = ⊤ ↔ i.val = 0 := by
  by_cases hi : 0 < i.val
  · rw [T.elderInterval_of_pos ord hi, BarcodeInterval.ofFinite_death]
    exact ⟨fun h ↦ absurd h (WithTop.coe_ne_top), fun h ↦ absurd h (Nat.ne_of_gt hi)⟩
  · have hi0 : i.val = 0 := by omega
    rw [T.elderInterval_of_eq_zero ord hi0, BarcodeInterval.ofInfinite_death]
    exact ⟨fun _ ↦ hi0, fun _ ↦ rfl⟩

/-- Elder barcode of `T` computed with respect to a chosen monotone leaf ordering `ord`. -/
noncomputable def elderBarcodeWith (ord : MonoLeafOrder T) : Barcode :=
  (Finset.univ : Finset (Fin T.leaves.card)).val.map (T.elderInterval ord)

lemma elderBarcodeWith_def (ord : MonoLeafOrder T) :
    T.elderBarcodeWith ord =
      (Finset.univ : Finset (Fin T.leaves.card)).val.map (T.elderInterval ord) := by rfl

lemma elderBarcodeWith_eq_cons (ord : MonoLeafOrder T) :
    T.elderBarcodeWith ord =
      BarcodeInterval.ofInfinite (T (ord ⟨0, T.one_le_leaves_card⟩)) ::ₘ
        ((Finset.univ.filter (fun i : Fin T.leaves.card ↦ 0 < i.val)).val.map
          (T.elderInterval ord)) := by
  classical
  let z : Fin T.leaves.card := ⟨0, T.one_le_leaves_card⟩
  have hsub : Finset.univ.erase z =
      Finset.univ.filter (fun i : Fin T.leaves.card ↦ 0 < i.val) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, z]
    exact ⟨fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0),
      fun h heq ↦ by rw [heq] at h; exact lt_irrefl 0 h⟩
  have hpart : (Finset.univ : Finset (Fin T.leaves.card)).val =
      z ::ₘ (Finset.univ.filter (fun i : Fin T.leaves.card ↦ 0 < i.val)).val := by
    rw [← hsub, Finset.erase_val]; exact (Multiset.cons_erase (Finset.mem_univ z)).symm
  rw [elderBarcodeWith_def, hpart, Multiset.map_cons, T.elderInterval_of_eq_zero ord rfl]

@[simp, grind =] theorem elderBarcodeWith_card (ord : MonoLeafOrder T) :
    (T.elderBarcodeWith ord).card = T.leaves.card := by
  rw [elderBarcodeWith_def, Multiset.card_map, Finset.card_val, Finset.card_fin]

@[simp, grind =] theorem elderBarcodeWith_infiniteCount (ord : MonoLeafOrder T) :
    (T.elderBarcodeWith ord).infiniteCount = 1 := by
  classical
  rw [elderBarcodeWith_def, Barcode.infiniteCount_def, Multiset.filter_map, Multiset.card_map]
  have hfilt : (Finset.univ : Finset (Fin T.leaves.card)).val.filter
      ((fun I : BarcodeInterval ↦ I.death = ⊤) ∘ T.elderInterval ord) =
      {⟨0, T.one_le_leaves_card⟩} := by
    rw [Multiset.Nodup.ext (Multiset.Nodup.filter _ (Finset.univ : Finset _).nodup)
      (Multiset.nodup_singleton _)]
    intro i
    simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and,
      Function.comp_apply, elderInterval_death_eq_top_iff, Multiset.mem_singleton, Fin.ext_iff]
  rw [hfilt, Multiset.card_singleton]

private lemma elderDeath_eq_of_candidates_eq {ord₁ ord₂ : MonoLeafOrder T}
    {i : Fin T.leaves.card} (hi : 0 < i.val)
    (hcand : T.elderDeathCandidates ord₁ i = T.elderDeathCandidates ord₂ i) :
    T.elderDeath ord₁ i hi = T.elderDeath ord₂ i hi :=
  (T.existsUnique_min_elderDeathCandidates ord₁ i hi).unique
    ⟨T.elderDeath_mem_candidates ord₁ i hi, fun _ hx ↦ T.elderDeath_min_candidates ord₁ i hi hx⟩
    ⟨hcand ▸ T.elderDeath_mem_candidates ord₂ i hi,
      fun _ hx ↦ T.elderDeath_min_candidates ord₂ i hi (hcand ▸ hx)⟩

private lemma swapAdjacent_ne {ord : MonoLeafOrder T} {k : Fin T.leaves.card}
    (hk : k.val + 1 < T.leaves.card) (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩))
    {i : Fin T.leaves.card} (hik : i ≠ k) (hik' : i ≠ ⟨k.val + 1, hk⟩) :
    ord.swapAdjacent k hk heq i = ord i := by
  rw [MonoLeafOrder.swapAdjacent_apply, Equiv.swap_apply_of_ne_of_ne hik hik']

private lemma elderDeath_eq_of_swapAdjacent_ne {ord : MonoLeafOrder T}
    {k : Fin T.leaves.card} (hk : k.val + 1 < T.leaves.card)
    (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩))
    {i : Fin T.leaves.card} (hi : 0 < i.val) (hik : i ≠ k)
    (hik' : i ≠ ⟨k.val + 1, hk⟩) :
    T.elderDeath (ord.swapAdjacent k hk heq) i hi = T.elderDeath ord i hi := by
  classical
  let k' : Fin T.leaves.card := ⟨k.val + 1, hk⟩
  let ord' := ord.swapAdjacent k hk heq
  have hik'_val : k.val + 1 ≠ i.val := fun h ↦ hik' (Fin.ext h.symm)
  have hord'i : ord' i = ord i := swapAdjacent_ne T hk heq hik hik'
  refine T.elderDeath_eq_of_candidates_eq hi ?_
  ext x; simp only [mem_elderDeathCandidates_iff]
  constructor <;> rintro ⟨j, hji, rfl⟩
  · by_cases hjk : j = k
    · refine ⟨k', Fin.lt_def.mpr (by
        have hlt : j.val < i.val := hji; rw [hjk] at hlt; dsimp [k']; omega), ?_⟩
      simp [ord', hjk, hord'i, k']
    · by_cases hjk' : j = k'
      · refine ⟨k, Fin.lt_def.mpr (by
          have hlt : j.val < i.val := hji; rw [hjk'] at hlt; dsimp [k'] at hlt; omega), ?_⟩
        simp [ord', hjk', hord'i, k']
      · exact ⟨j, hji, by rw [hord'i, swapAdjacent_ne T hk heq hjk hjk']⟩
  · by_cases hjk : j = k
    · refine ⟨k', Fin.lt_def.mpr (by
        have hlt : j.val < i.val := hji; rw [hjk] at hlt; dsimp [k']; omega), ?_⟩
      simp [ord', hjk, hord'i, k']
    · by_cases hjk' : j = k'
      · refine ⟨k, Fin.lt_def.mpr (by
          have hlt : j.val < i.val := hji; rw [hjk'] at hlt; dsimp [k'] at hlt; omega), ?_⟩
        simp [ord', hjk', hord'i, k']
      · exact ⟨j, hji, by rw [hord'i, swapAdjacent_ne T hk heq hjk hjk']⟩

private lemma elderDeath_succ_eq_min {ord : MonoLeafOrder T}
    {k : Fin T.leaves.card} (hk : k.val + 1 < T.leaves.card)
    (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩)) (hk_pos : 0 < k.val) :
    let k' : Fin T.leaves.card := ⟨k.val + 1, hk⟩
    let hk' : 0 < k'.val := by dsimp [k']; omega
    let ord' := ord.swapAdjacent k hk heq
    T (T.elderDeath ord k' hk') =
      min (T (T.elderDeath ord' k hk_pos)) (T (T.lca (ord k) (ord k'))) := by
  intro k' hk' ord'
  let b₁ := T.elderDeath ord' k hk_pos
  let m := T.lca (ord k) (ord k')
  have hle_b₁ : T.elderDeath ord k' hk' ≤ b₁ := by
    obtain ⟨j₁, hj₁k, hj₁b⟩ := T.exists_lt_le_elderDeath ord' k hk_pos
    have hj₁_ne_k' : j₁ ≠ k' := fun h ↦ by
      have h1 : j₁.val < k.val := hj₁k; have h2 : j₁.val = k.val + 1 := congrArg Fin.val h; omega
    have hj₁_ord : ord j₁ ≤ b₁ := by rwa [swapAdjacent_ne T hk heq hj₁k.ne hj₁_ne_k'] at hj₁b
    exact T.elderDeath_le_of_le ord k' hk'
      (by simpa [ord', k'] using T.le_elderDeath ord' k hk_pos)
      (lt_trans hj₁k (Fin.lt_def.mpr (by dsimp [k']; omega))) hj₁_ord
  have hle_m : T.elderDeath ord k' hk' ≤ m :=
    T.elderDeath_le_of_le ord k' hk' (T.le_lca_right (ord k) (ord k'))
      (Fin.lt_def.mpr (by dsimp [k']; omega)) (T.le_lca_left (ord k) (ord k'))
  have hle_min : T (T.elderDeath ord k' hk') ≤ min (T b₁) (T m) :=
    le_min (T.monotone_toFun hle_b₁) (T.monotone_toFun hle_m)
  obtain ⟨j, hjk', hj_eq⟩ := T.exists_lt_elderDeath_eq_lca ord k' hk'
  have hj_le : j ≤ k := Fin.le_def.mpr (by have h1 : j.val < k.val + 1 := hjk'; omega)
  rcases eq_or_lt_of_le hj_le with rfl | hjk
  · exact le_antisymm hle_min ((hj_eq.trans (T.lca_comm (ord k') (ord j))) ▸ min_le_right _ _)
  · have hb₁_le : b₁ ≤ T.elderDeath ord k' hk' := by
      rw [hj_eq]
      refine T.elderDeath_le_of_le ord' k hk_pos ?_ hjk ?_
      · simpa [ord', k'] using T.le_lca_left (ord k') (ord j)
      · rw [swapAdjacent_ne T hk heq hjk.ne hjk'.ne]; exact T.le_lca_right (ord k') (ord j)
    exact le_antisymm hle_min ((min_le_left _ _).trans (T.monotone_toFun hb₁_le))

/-- **Adjacent-swap invariance** of the elder barcode: swapping two adjacent leaves of equal
height in a monotone leaf ordering leaves `T.elderBarcodeWith` unchanged. -/
theorem elderBarcodeWith_swapAdjacent (ord : MonoLeafOrder T) (k : Fin T.leaves.card)
    (hk : k.val + 1 < T.leaves.card) (heq : T (ord k) = T (ord ⟨k.val + 1, hk⟩)) :
    T.elderBarcodeWith (ord.swapAdjacent k hk heq) = T.elderBarcodeWith ord := by
  classical
  let k' : Fin T.leaves.card := ⟨k.val + 1, hk⟩
  let ord' := ord.swapAdjacent k hk heq
  have hk_ne_k' : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
  have hrest : ∀ i ∈ (Finset.univ.erase k).erase k',
      T.elderInterval ord' i = T.elderInterval ord i := by
    intro i hi
    have hik' : i ≠ k' := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hord'i : ord' i = ord i := swapAdjacent_ne T hk heq hik hik'
    by_cases hi0 : 0 < i.val
    · rw [T.elderInterval_of_pos ord' hi0, T.elderInterval_of_pos ord hi0]
      have hd := T.elderDeath_eq_of_swapAdjacent_ne hk heq hi0 hik hik'
      ext <;> simp [hord'i, show T.elderDeath ord' i hi0 = T.elderDeath ord i hi0 from hd]
    · have hieq : i.val = 0 := by omega
      rw [T.elderInterval_of_eq_zero ord' hieq, T.elderInterval_of_eq_zero ord hieq, hord'i]
  have hpair : T.elderInterval ord' k ::ₘ T.elderInterval ord' k' ::ₘ 0 =
      T.elderInterval ord k ::ₘ T.elderInterval ord k' ::ₘ 0 := by
    have hk'pos : 0 < k'.val := by dsimp [k']; omega
    have hord'k : ord' k = ord k' := by simp [ord', k']
    have hord'k' : ord' k' = ord k := by simp [ord', k']
    have heq_kk' : T (ord k) = T (ord k') := heq
    by_cases hk0 : 0 < k.val
    · let b₀ := T.elderDeath ord k hk0
      let b₁ := T.elderDeath ord' k hk0
      let m := T.lca (ord k) (ord k')
      have heq' : T (ord' k) = T (ord' k') := by rw [hord'k, hord'k', heq_kk']
      have hswap_back : ord'.swapAdjacent k hk heq' = ord := by
        ext i; simp [ord', Equiv.swap_apply_self]
      have hd_ord : T (T.elderDeath ord k' hk'pos) = min (T b₁) (T m) :=
        T.elderDeath_succ_eq_min hk heq hk0
      have hd_ord' : T (T.elderDeath ord' k' hk'pos) = min (T b₀) (T m) := by
        have h := T.elderDeath_succ_eq_min hk heq' hk0
        change T (T.elderDeath ord' k' hk'pos) =
          min (T (T.elderDeath (ord'.swapAdjacent k hk heq') k hk0))
            (T (T.lca (ord' k) (ord' k'))) at h
        rwa [hswap_back, hord'k, hord'k', T.lca_comm (ord k') (ord k)] at h
      have hbm_iff : b₀ ≤ m ↔ b₁ ≤ m := by
        constructor <;> intro hb
        · obtain ⟨j₀, hj₀, hj₀b⟩ := T.exists_lt_le_elderDeath ord k hk0
          have hj₀_ne_k' : j₀ ≠ k' := fun h ↦ by
            have h1 : j₀.val < k.val := hj₀; have h2 : j₀.val = k.val + 1 := congrArg Fin.val h
            omega
          exact T.elderDeath_le_of_le ord' k hk0 (hord'k ▸ T.le_lca_right _ _) hj₀
            ((swapAdjacent_ne T hk heq hj₀.ne hj₀_ne_k').symm ▸ hj₀b.trans hb)
        · obtain ⟨j₁, hj₁, hj₁b⟩ := T.exists_lt_le_elderDeath ord' k hk0
          have hj₁_ne_k' : j₁ ≠ k' := fun h ↦ by
            have h1 : j₁.val < k.val := hj₁; have h2 : j₁.val = k.val + 1 := congrArg Fin.val h
            omega
          exact T.elderDeath_le_of_le ord k hk0 (T.le_lca_left _ _) hj₁
            ((swapAdjacent_ne T hk heq hj₁.ne hj₁_ne_k' ▸ hj₁b).trans hb)
      rw [T.elderInterval_of_pos ord' hk0, T.elderInterval_of_pos ord' hk'pos,
        T.elderInterval_of_pos ord hk0, T.elderInterval_of_pos ord hk'pos]
      by_cases hbm : b₀ ≤ m
      · have he1 : BarcodeInterval.ofFinite (T (ord' k)) (T (T.elderDeath ord' k hk0))
            (T.toFun_le_toFun_elderDeath ord' k hk0) =
            BarcodeInterval.ofFinite (T (ord k')) (T (T.elderDeath ord k' hk'pos))
              (T.toFun_le_toFun_elderDeath ord k' hk'pos) := by
          ext <;> simp [hord'k, hd_ord, min_eq_left (T.monotone_toFun (hbm_iff.mp hbm)), b₁]
        have he2 : BarcodeInterval.ofFinite (T (ord' k')) (T (T.elderDeath ord' k' hk'pos))
            (T.toFun_le_toFun_elderDeath ord' k' hk'pos) =
            BarcodeInterval.ofFinite (T (ord k)) (T (T.elderDeath ord k hk0))
              (T.toFun_le_toFun_elderDeath ord k hk0) := by
          ext <;> simp [hord'k', hd_ord', min_eq_left (T.monotone_toFun hbm), b₀]
        rw [he1, he2, Multiset.cons_swap]
      · have hm_le_b₀ : m ≤ b₀ :=
          (T.totalOrder_above (T.le_lca_left (ord k) (ord k'))
            (T.le_elderDeath ord k hk0)).resolve_right hbm
        have hm_le_b₁ : m ≤ b₁ :=
          (T.totalOrder_above (T.le_lca_right (ord k) (ord k'))
            (hord'k ▸ T.le_elderDeath ord' k hk0)).resolve_right fun h ↦ hbm (hbm_iff.mpr h)
        have hb₁_le_b₀ : b₁ ≤ b₀ := by
          obtain ⟨j₀, hj₀, hj₀b⟩ := T.exists_lt_le_elderDeath ord k hk0
          have hj₀_ne_k' : j₀ ≠ k' := fun h ↦ by
            have h1 : j₀.val < k.val := hj₀; have h2 : j₀.val = k.val + 1 := congrArg Fin.val h
            omega
          exact T.elderDeath_le_of_le ord' k hk0 (hord'k ▸ (T.le_lca_right _ _).trans hm_le_b₀)
            hj₀ ((swapAdjacent_ne T hk heq hj₀.ne hj₀_ne_k').symm ▸ hj₀b)
        have hb₀_le_b₁ : b₀ ≤ b₁ := by
          obtain ⟨j₁, hj₁, hj₁b⟩ := T.exists_lt_le_elderDeath ord' k hk0
          have hj₁_ne_k' : j₁ ≠ k' := fun h ↦ by
            have h1 : j₁.val < k.val := hj₁; have h2 : j₁.val = k.val + 1 := congrArg Fin.val h
            omega
          exact T.elderDeath_le_of_le ord k hk0 ((T.le_lca_left _ _).trans hm_le_b₁)
            hj₁ (swapAdjacent_ne T hk heq hj₁.ne hj₁_ne_k' ▸ hj₁b)
        have hb_eq : b₀ = b₁ := le_antisymm hb₀_le_b₁ hb₁_le_b₀
        have he1 : BarcodeInterval.ofFinite (T (ord' k)) (T (T.elderDeath ord' k hk0))
            (T.toFun_le_toFun_elderDeath ord' k hk0) =
            BarcodeInterval.ofFinite (T (ord k)) (T (T.elderDeath ord k hk0))
              (T.toFun_le_toFun_elderDeath ord k hk0) := by
          ext <;> simp [hord'k, heq_kk'.symm, ← hb_eq, b₀, b₁]
        have he2 : BarcodeInterval.ofFinite (T (ord' k')) (T (T.elderDeath ord' k' hk'pos))
            (T.toFun_le_toFun_elderDeath ord' k' hk'pos) =
            BarcodeInterval.ofFinite (T (ord k')) (T (T.elderDeath ord k' hk'pos))
              (T.toFun_le_toFun_elderDeath ord k' hk'pos) := by
          ext <;> simp [hord'k', heq_kk', hd_ord, hd_ord',
            min_eq_right (T.monotone_toFun hm_le_b₀), min_eq_right (T.monotone_toFun hm_le_b₁)]
        rw [he1, he2]
    · have hk_eq0 : k.val = 0 := by omega
      have hcand : T.elderDeathCandidates ord' k' = T.elderDeathCandidates ord k' := by
        ext x; simp only [mem_elderDeathCandidates_iff]
        constructor <;> rintro ⟨j, hjk', rfl⟩
        · have hjk : j = k := Fin.ext (by change j.val < k.val + 1 at hjk'; omega)
          exact ⟨k, hjk ▸ hjk', by simp [ord', hjk, hord'k', T.lca_comm, k']⟩
        · have hjk : j = k := Fin.ext (by change j.val < k.val + 1 at hjk'; omega)
          exact ⟨k, hjk ▸ hjk', by simp [ord', hjk, hord'k', T.lca_comm, k']⟩
      have hd_eq : T.elderDeath ord' k' hk'pos = T.elderDeath ord k' hk'pos :=
        T.elderDeath_eq_of_candidates_eq hk'pos hcand
      rw [T.elderInterval_of_eq_zero ord' hk_eq0, T.elderInterval_of_pos ord' hk'pos,
        T.elderInterval_of_eq_zero ord hk_eq0, T.elderInterval_of_pos ord hk'pos]
      have he1 :
          BarcodeInterval.ofInfinite (T (ord' k)) = BarcodeInterval.ofInfinite (T (ord k)) :=
        by rw [hord'k, heq_kk']
      have he2 : BarcodeInterval.ofFinite (T (ord' k')) (T (T.elderDeath ord' k' hk'pos))
          (T.toFun_le_toFun_elderDeath ord' k' hk'pos) =
          BarcodeInterval.ofFinite (T (ord k')) (T (T.elderDeath ord k' hk'pos))
            (T.toFun_le_toFun_elderDeath ord k' hk'pos) := by
        ext <;> simp [hord'k', heq_kk', hd_eq]
      rw [he1, he2]
  have hk'_mem : k' ∈ Finset.univ.erase k :=
    Finset.mem_erase.mpr ⟨hk_ne_k'.symm, Finset.mem_univ _⟩
  have h1 : k ::ₘ ((Finset.univ : Finset (Fin T.leaves.card)).erase k).val = Finset.univ.val := by
    rw [Finset.erase_val]; exact Multiset.cons_erase (Finset.mem_univ k)
  have h2 : k' ::ₘ ((Finset.univ.erase k).erase k').val = (Finset.univ.erase k).val := by
    rw [Finset.erase_val]; exact Multiset.cons_erase hk'_mem
  have hsplit : (Finset.univ : Finset (Fin T.leaves.card)).val =
      k ::ₘ k' ::ₘ ((Finset.univ.erase k).erase k').val := by rw [← h1, ← h2]
  have hrest_map : ((Finset.univ.erase k).erase k').val.map (T.elderInterval ord') =
      ((Finset.univ.erase k).erase k').val.map (T.elderInterval ord) :=
    Multiset.map_congr rfl fun i hi ↦ hrest i hi
  rw [elderBarcodeWith_def, elderBarcodeWith_def, hsplit, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_cons, hrest_map]
  calc T.elderInterval ord' k ::ₘ T.elderInterval ord' k' ::ₘ
        ((Finset.univ.erase k).erase k').val.map (T.elderInterval ord)
      = (T.elderInterval ord' k ::ₘ T.elderInterval ord' k' ::ₘ 0) +
          ((Finset.univ.erase k).erase k').val.map (T.elderInterval ord) := by simp
    _ = (T.elderInterval ord k ::ₘ T.elderInterval ord k' ::ₘ 0) +
          ((Finset.univ.erase k).erase k').val.map (T.elderInterval ord) := by rw [hpair]
    _ = T.elderInterval ord k ::ₘ T.elderInterval ord k' ::ₘ
          ((Finset.univ.erase k).erase k').val.map (T.elderInterval ord) := by simp

private noncomputable def invCount (ord₁ ord₂ : MonoLeafOrder T) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin T.leaves.card × Fin T.leaves.card)).filter
    fun q ↦ q.1 < q.2 ∧ ord₂.indexOf (ord₁.mem_leaves q.2) <
      ord₂.indexOf (ord₁.mem_leaves q.1)).card

private lemma swap_lt_swap_of_ne {n : ℕ} {k : Fin n} (hk : k.val + 1 < n) {a b : Fin n}
    (hab : a < b) (hnot : (a, b) ≠ (k, ⟨k.val + 1, hk⟩)) :
    Equiv.swap k ⟨k.val + 1, hk⟩ a < Equiv.swap k ⟨k.val + 1, hk⟩ b := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have hval : ∀ x : Fin n, (Equiv.swap k k' x).val =
      if x.val = k.val then k.val + 1 else
        if x.val = k.val + 1 then k.val else x.val := fun x ↦ by
    by_cases h1 : x = k
    · simp [h1, k']
    · by_cases h2 : x = k'
      · simp [h2, k']
      · have hne1 : x.val ≠ k.val := fun h ↦ h1 (Fin.ext h)
        have hne2 : x.val ≠ k.val + 1 := fun h ↦ h2 (Fin.ext h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hne1, hne2]
  rw [Fin.lt_def, hval a, hval b]
  have habv : a.val < b.val := hab
  have hne_pair : ¬ (a.val = k.val ∧ b.val = k.val + 1) :=
    fun ⟨h1, h2⟩ ↦ hnot (Prod.ext (Fin.ext h1) (Fin.ext (by dsimp [k']; exact h2)))
  split_ifs <;> omega

private lemma invCount_swapAdjacent {ord₁ ord₂ : MonoLeafOrder T} (k : Fin T.leaves.card)
    (hk : k.val + 1 < T.leaves.card) (heq : T (ord₁ k) = T (ord₁ ⟨k.val + 1, hk⟩))
    (hinv : ord₂.indexOf (ord₁.mem_leaves ⟨k.val + 1, hk⟩) <
      ord₂.indexOf (ord₁.mem_leaves k)) :
    T.invCount (ord₁.swapAdjacent k hk heq) ord₂ < T.invCount ord₁ ord₂ := by
  classical
  let k' : Fin T.leaves.card := ⟨k.val + 1, hk⟩
  let ord₁' := ord₁.swapAdjacent k hk heq
  let p := fun i : Fin T.leaves.card ↦ ord₂.indexOf (ord₁.mem_leaves i)
  let p' := fun i : Fin T.leaves.card ↦ ord₂.indexOf (ord₁'.mem_leaves i)
  have hp'_eq : ∀ i, p' i = p (Equiv.swap k k' i) := fun i ↦ by
    dsimp [p', p, ord₁']; rw [ord₂.indexOf_eq_iff]; simp [MonoLeafOrder.swapAdjacent_apply, k']
  let S := (Finset.univ : Finset (Fin T.leaves.card × Fin T.leaves.card)).filter
    fun q ↦ q.1 < q.2 ∧ p q.2 < p q.1
  let S' := (Finset.univ : Finset (Fin T.leaves.card × Fin T.leaves.card)).filter
    fun q ↦ q.1 < q.2 ∧ p' q.2 < p' q.1
  change S'.card < S.card
  let φ : Fin T.leaves.card × Fin T.leaves.card → Fin T.leaves.card × Fin T.leaves.card :=
    Prod.map (Equiv.swap k k') (Equiv.swap k k')
  have hkk' : k < k' := Fin.lt_def.mpr (by dsimp [k']; omega)
  have hmem : (k, k') ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk', hinv⟩
  have himg_sub : S' ⊆ (S.erase (k, k')).image φ := by
    intro ⟨a, b⟩ hab; rw [Finset.mem_filter] at hab; rcases hab with ⟨_, hab_lt, hp_lt⟩
    have hnot : (a, b) ≠ (k, k') := by
      rintro ⟨rfl, rfl⟩
      rw [hp'_eq, hp'_eq, Equiv.swap_apply_left, Equiv.swap_apply_right] at hp_lt
      exact lt_asymm hinv hp_lt
    let a₀ := Equiv.swap k k' a; let b₀ := Equiv.swap k k' b
    have hφ_eq : φ (a₀, b₀) = (a, b) := by simp [φ, a₀, b₀]
    have hnot' : (a₀, b₀) ≠ (k, k') := fun hEq ↦ by
      have h1 : φ (a₀, b₀) = φ (k, k') := congrArg φ hEq
      rw [hφ_eq] at h1
      simp only [φ, Prod.map_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Prod.mk.injEq]
        at h1
      rw [h1.1, h1.2] at hab_lt; exact lt_asymm hkk' hab_lt
    have hmem' : (a₀, b₀) ∈ S.erase (k, k') := Finset.mem_erase.mpr
      ⟨hnot', Finset.mem_filter.mpr ⟨Finset.mem_univ _, swap_lt_swap_of_ne hk hab_lt hnot,
        by simpa only [hp'_eq, a₀, b₀, Equiv.swap_swap] using hp_lt⟩⟩
    exact Finset.mem_image.mpr ⟨(a₀, b₀), hmem', hφ_eq⟩
  exact (Finset.card_le_card himg_sub).trans_lt
    ((Finset.card_image_le).trans_lt (Finset.card_erase_lt_of_mem hmem))

/-- **Order independence** of the elder barcode: any two monotone leaf orderings of `T` produce
the exact same extended persistence barcode. -/
theorem elderBarcodeWith_eq_of_eq (ord₁ ord₂ : MonoLeafOrder T) :
    T.elderBarcodeWith ord₁ = T.elderBarcodeWith ord₂ := by
  classical
  have hind : ∀ n : ℕ, ∀ o : MonoLeafOrder T, T.invCount o ord₂ = n →
      T.elderBarcodeWith o = T.elderBarcodeWith ord₂ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro o hn
      let p : Equiv.Perm (Fin T.leaves.card) := o.leavesEquiv.trans ord₂.leavesEquiv.symm
      have hp_apply : ∀ i, p i = ord₂.indexOf (o.mem_leaves i) := fun _ ↦ rfl
      by_cases hmono : Monotone p
      · have hp1 : p = 1 := Equiv.Perm.monotone_iff p |>.mp hmono
        have ho_eq : o = ord₂ := by
          ext i; have hi : p i = i := by rw [hp1]; rfl
          rwa [hp_apply, ord₂.indexOf_eq_iff] at hi
        rw [ho_eq]
      · have hex : ∃ k : Fin T.leaves.card, ∃ hk : k.val + 1 < T.leaves.card,
            p ⟨k.val + 1, hk⟩ < p k := by
          by_contra hnone; push Not at hnone
          refine hmono fun a b hab ↦ ?_
          have hind_step : ∀ d : ℕ, ∀ (a b : Fin T.leaves.card),
              b.val = a.val + d → p a ≤ p b := by
            intro d; induction d with
            | zero => intro a b hd; rw [Fin.ext hd.symm]
            | succ d ihd =>
              intro a b hd
              have ha1 : a.val + 1 < T.leaves.card := by omega
              exact (hnone a ha1).trans (ihd ⟨a.val + 1, ha1⟩ b (by dsimp; omega))
          exact hind_step (b.val - a.val) a b (by omega)
        rcases hex with ⟨k, hk, hp_lt⟩
        let k' : Fin T.leaves.card := ⟨k.val + 1, hk⟩
        have hle1 : T (o k) ≤ T (o k') := o.monotone_height (by change k.val ≤ k.val + 1; omega)
        have hle2 : T (o k') ≤ T (o k) := by
          have hk'eq : o k' = ord₂ (p k') := by rw [hp_apply]; exact (ord₂.apply_indexOf _).symm
          have hkeq : o k = ord₂ (p k) := by rw [hp_apply]; exact (ord₂.apply_indexOf _).symm
          rw [hk'eq, hkeq]; exact ord₂.monotone_height hp_lt.le
        have heq : T (o k) = T (o k') := le_antisymm hle1 hle2
        have hlt_inv : T.invCount (o.swapAdjacent k hk heq) ord₂ < n :=
          hn ▸ T.invCount_swapAdjacent k hk heq (by simpa only [hp_apply] using hp_lt)
        exact (T.elderBarcodeWith_swapAdjacent o k hk heq).symm.trans
          (ih _ hlt_inv (o.swapAdjacent k hk heq) rfl)
  exact hind (T.invCount ord₁ ord₂) ord₁ rfl

/-- Canonical Elder Rule barcode of a finite cellular merge tree `T`. -/
noncomputable def elderBarcode : Barcode :=
  T.elderBarcodeWith T.defaultMonoLeafOrder

lemma elderBarcode_def : T.elderBarcode = T.elderBarcodeWith T.defaultMonoLeafOrder := by rfl

theorem elderBarcode_eq_elderBarcodeWith (ord : MonoLeafOrder T) :
    T.elderBarcode = T.elderBarcodeWith ord :=
  T.elderBarcodeWith_eq_of_eq T.defaultMonoLeafOrder ord

@[simp, grind =] theorem elderBarcode_card : T.elderBarcode.card = T.leaves.card := by
  rw [elderBarcode_def, T.elderBarcodeWith_card]

@[simp, grind =] theorem elderBarcode_infiniteCount : T.elderBarcode.infiniteCount = 1 := by
  rw [elderBarcode_def, T.elderBarcodeWith_infiniteCount]

/-- Merge tree isomorphisms preserve the canonical Elder Rule barcode. -/
theorem Iso.elderBarcode_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} (φ : T₁.Iso T₂) :
    T₁.elderBarcode = T₂.elderBarcode := by
  let ord₁ := T₁.defaultMonoLeafOrder
  rw [T₁.elderBarcode_eq_elderBarcodeWith ord₁,
    T₂.elderBarcode_eq_elderBarcodeWith (ord₁.ofIso φ),
    elderBarcodeWith_def, elderBarcodeWith_def]
  have hcast : (Finset.univ : Finset (Fin T₂.leaves.card)).val =
      (Finset.univ : Finset (Fin T₁.leaves.card)).val.map (Fin.cast φ.leaves_card_eq) :=
    (congrArg Finset.val (Finset.map_univ_equiv (finCongr φ.leaves_card_eq))).symm
  rw [hcast, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_def]
  by_cases hi : 0 < i.val
  · have hi' : 0 < (Fin.cast φ.leaves_card_eq i).val := hi
    rw [T₂.elderInterval_of_pos (ord₁.ofIso φ) hi', T₁.elderInterval_of_pos ord₁ hi]
    ext <;> simp [φ.map_toFun, φ.map_elderDeath ord₁ i hi]
  · have hi0 : i.val = 0 := by omega
    have hi'0 : (Fin.cast φ.leaves_card_eq i).val = 0 := hi0
    rw [T₂.elderInterval_of_eq_zero (ord₁.ofIso φ) hi'0, T₁.elderInterval_of_eq_zero ord₁ hi0]
    ext <;> simp [φ.map_toFun]

private lemma le_shiftHeightHomeomorph_iff (c : ℝ) {u v : T} :
    T.shiftHeightHomeomorph c u ≤ T.shiftHeightHomeomorph c v ↔ u ≤ v := by
  constructor
  · intro huv; rw [(T.shiftHeight c).le_iff] at huv
    rcases huv with heq | ⟨γ, hγ⟩
    · exact ((T.shiftHeightHomeomorph c).injective heq) ▸ le_rfl
    · refine (T.le_iff u v).mpr (Or.inr ⟨(γ.map (T.shiftHeightHomeomorph c).symm.continuous).cast
        (Homeomorph.symm_apply_apply _ _).symm (Homeomorph.symm_apply_apply _ _).symm,
        fun s t hst ↦ ?_⟩)
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
        shiftHeightHomeomorph_symm_apply]
      linarith [hγ hst]
  · intro huv; rw [T.le_iff] at huv
    rcases huv with rfl | ⟨γ, hγ⟩
    · exact le_rfl
    · refine ((T.shiftHeight c).le_iff _ _).mpr
        (Or.inr ⟨γ.map (T.shiftHeightHomeomorph c).continuous, fun s t hst ↦ ?_⟩)
      simp only [Path.map_coe, Function.comp_apply, shiftHeightHomeomorph_apply]
      linarith [hγ hst]

private lemma isLeaf_shiftHeightHomeomorph_iff (c : ℝ) (x : T) :
    (T.shiftHeight c).IsLeaf (T.shiftHeightHomeomorph c x) ↔ T.IsLeaf x :=
  ⟨fun hx y hy ↦ (T.shiftHeightHomeomorph c).injective
      (hx _ ((T.le_shiftHeightHomeomorph_iff c).mpr hy)),
    fun hx y hy ↦ ((congrArg (T.shiftHeightHomeomorph c)
      (hx _ ((T.le_shiftHeightHomeomorph_iff c).mp
      (by simpa only [Homeomorph.apply_symm_apply] using hy))).symm).trans
      (Homeomorph.apply_symm_apply _ _)).symm⟩

/-- Uniformly shifting the height function of `T` by `c : ℝ` shifts every endpoint of
`T.elderBarcode` by `c`. -/
theorem elderBarcode_shiftHeight (c : ℝ) :
    (T.shiftHeight c).elderBarcode = T.elderBarcode.map (BarcodeInterval.shift c) := by
  let h := T.shiftHeightHomeomorph c
  have hleaves_card : T.leaves.card = (T.shiftHeight c).leaves.card :=
    Finset.card_bij (fun l _ ↦ h l)
      (fun l hl ↦ (T.shiftHeight c).mem_leaves_iff.mpr
        ((T.isLeaf_shiftHeightHomeomorph_iff c l).mpr (T.mem_leaves_iff.mp hl)))
      (fun _ _ _ _ heq ↦ h.injective heq)
      (fun l' hl' ↦ by
        have hleaf : (T.shiftHeight c).IsLeaf (h (h.symm l')) := by
          rw [Homeomorph.apply_symm_apply]; exact (T.shiftHeight c).mem_leaves_iff.mp hl'
        exact ⟨h.symm l',
          T.mem_leaves_iff.mpr ((T.isLeaf_shiftHeightHomeomorph_iff c _).mp hleaf),
          Homeomorph.apply_symm_apply _ _⟩)
  let ord := T.defaultMonoLeafOrder
  let ord' : MonoLeafOrder (T.shiftHeight c) :=
    { toFun := fun i ↦ h (ord (Fin.cast hleaves_card.symm i))
      injective := (h.injective.comp ord.apply_injective).comp (Fin.cast_injective _)
      mem_leaves := fun i ↦ (T.shiftHeight c).mem_leaves_iff.mpr
        ((T.isLeaf_shiftHeightHomeomorph_iff c _).mpr (ord.isLeaf _))
      monotone_height := fun i j hij ↦ by
        change (T.shiftHeight c) (h (ord _)) ≤ (T.shiftHeight c) (h (ord _))
        rw [shiftHeightHomeomorph_apply, shiftHeightHomeomorph_apply]
        have hij' : Fin.cast hleaves_card.symm i ≤ Fin.cast hleaves_card.symm j := hij
        have hle : T (ord (Fin.cast hleaves_card.symm i)) ≤
            T (ord (Fin.cast hleaves_card.symm j)) := ord.monotone_height hij'
        linarith }
  have hdeath : ∀ (i : Fin T.leaves.card) (hi : 0 < i.val),
      (T.shiftHeight c).elderDeath ord' (Fin.cast hleaves_card i) hi =
        h (T.elderDeath ord i hi) := fun i hi ↦ by
    obtain ⟨d, _, huniq⟩ :=
      (T.shiftHeight c).existsUnique_elderDeath ord' (Fin.cast hleaves_card i) hi
    have h1 : d = (T.shiftHeight c).elderDeath ord' (Fin.cast hleaves_card i) hi :=
      (huniq _ ⟨⟨(T.shiftHeight c).le_elderDeath _ _ _,
          (T.shiftHeight c).exists_lt_le_elderDeath _ _ _⟩,
        fun _ hx ⟨_, hj, hjx⟩ ↦ (T.shiftHeight c).monotone_toFun
          ((T.shiftHeight c).elderDeath_le_of_le _ _ _ hx hj hjx)⟩).symm
    have h2 : d = h (T.elderDeath ord i hi) := by
      refine (huniq (h (T.elderDeath ord i hi)) ⟨⟨?_, ?_⟩, ?_⟩).symm
      · change h (ord _) ≤ h (T.elderDeath ord i hi)
        rw [Fin.cast_cast, Fin.cast_eq_self, T.le_shiftHeightHomeomorph_iff c]
        exact T.le_elderDeath ord i hi
      · obtain ⟨j, hji, hje⟩ := T.exists_lt_le_elderDeath ord i hi
        refine ⟨Fin.cast hleaves_card j, hji, ?_⟩
        change h (ord _) ≤ h (T.elderDeath ord i hi)
        rw [Fin.cast_cast, Fin.cast_eq_self, T.le_shiftHeightHomeomorph_iff c]; exact hje
      · intro x hx ⟨j, hji, hjx⟩
        have hx' : ord i ≤ h.symm x := by
          rw [← T.le_shiftHeightHomeomorph_iff c, Homeomorph.apply_symm_apply]
          have hx0 : h (ord (Fin.cast hleaves_card.symm (Fin.cast hleaves_card i))) ≤ x := hx
          rwa [Fin.cast_cast, Fin.cast_eq_self] at hx0
        have hjx' : ord (Fin.cast hleaves_card.symm j) ≤ h.symm x := by
          rw [← T.le_shiftHeightHomeomorph_iff c, Homeomorph.apply_symm_apply]; exact hjx
        have hle := T.elderDeath_le_of_le ord i hi hx'
          (show Fin.cast hleaves_card.symm j < i from hji) hjx'
        have hxeq : (T.shiftHeight c) x = T (h.symm x) + c := by
          have hm := shiftHeightHomeomorph_apply T c (h.symm x)
          rwa [Homeomorph.apply_symm_apply] at hm
        change (T.shiftHeight c) (h (T.elderDeath ord i hi)) ≤ (T.shiftHeight c) x
        rw [shiftHeightHomeomorph_apply, hxeq]; linarith [T.monotone_toFun hle]
    exact h1.symm.trans h2
  rw [(T.shiftHeight c).elderBarcode_eq_elderBarcodeWith ord',
    T.elderBarcode_eq_elderBarcodeWith ord,
    elderBarcodeWith_def, elderBarcodeWith_def, Multiset.map_map]
  have hcast : (Finset.univ : Finset (Fin (T.shiftHeight c).leaves.card)).val =
      (Finset.univ : Finset (Fin T.leaves.card)).val.map (Fin.cast hleaves_card) :=
    (congrArg Finset.val (Finset.map_univ_equiv (finCongr hleaves_card))).symm
  rw [hcast, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_def]
  have hbirth : (T.shiftHeight c) (ord' (Fin.cast hleaves_card i)) = T (ord i) + c := by
    change (T.shiftHeight c) (h (ord (Fin.cast hleaves_card.symm (Fin.cast hleaves_card i)))) =
      T (ord i) + c
    rw [Fin.cast_cast, Fin.cast_eq_self, shiftHeightHomeomorph_apply]
  by_cases hi : 0 < i.val
  · have hi' : 0 < (Fin.cast hleaves_card i).val := hi
    rw [(T.shiftHeight c).elderInterval_of_pos ord' hi', T.elderInterval_of_pos ord hi]
    have hdeath' :
        (T.shiftHeight c) ((T.shiftHeight c).elderDeath ord' (Fin.cast hleaves_card i) hi') =
          T (T.elderDeath ord i hi) + c := by
      rw [hdeath i hi]; exact shiftHeightHomeomorph_apply T c _
    ext <;> simp [hbirth, hdeath']
  · have hi0 : i.val = 0 := by omega
    have hi'0 : (Fin.cast hleaves_card i).val = 0 := hi0
    rw [(T.shiftHeight c).elderInterval_of_eq_zero ord' hi'0, T.elderInterval_of_eq_zero ord hi0]
    ext <;> simp [hbirth]

end ElderBarcode

end MergeTree

/-! ### 4. Moduli Space `MT`, Bottleneck Pseudometric, and Concrete Witnesses -/

section ModuliAndWitnesses

/-- Canonical Elder Rule barcode descended to the merge tree moduli space `MT`. -/
noncomputable def MT.elderBarcode : MT → Barcode :=
  Quotient.lift (fun a ↦ a.2.elderBarcode) fun _ _ ⟨φ⟩ ↦ φ.elderBarcode_eq

lemma MT.elderBarcode_def (x : MT) :
    MT.elderBarcode x =
      Quotient.lift (s := mtSetoid) (fun a ↦ a.2.elderBarcode)
        (fun _ _ ⟨φ⟩ ↦ φ.elderBarcode_eq) x := by rfl

@[simp, grind =] theorem toMT_elderBarcode {V : Type*} [Fintype V] (T : MergeTree V) :
    MT.elderBarcode T.toMT = T.elderBarcode :=
  (MergeTree.isoReindex (Fintype.equivFin V) T).elderBarcode_eq.symm

@[simp, grind =] theorem MT.elderBarcode_infiniteCount (x : MT) :
    (MT.elderBarcode x).infiniteCount = 1 := by
  induction x using Quotient.ind with
  | _ a => exact a.2.elderBarcode_infiniteCount

@[simp, grind =] theorem MT.elderBarcode_card (x : MT) :
    (MT.elderBarcode x).card = x.numLeaves := by
  induction x using Quotient.ind with
  | _ a =>
    change a.2.elderBarcode.card = a.2.leaves.card
    exact a.2.elderBarcode_card

/-- Extended bottleneck pseudometric on the merge tree moduli space `MT` pulled back along
`MT.elderBarcode`. -/
@[instance_reducible]
noncomputable def MT.bottleneckPseudoMetric : PseudoMetricSpace MT where
  dist x y := bottleneckRealDist (MT.elderBarcode x) (MT.elderBarcode y)
  dist_self x := bottleneckRealDist_self (MT.elderBarcode x)
  dist_comm x y := bottleneckRealDist_comm (MT.elderBarcode x) (MT.elderBarcode y)
  dist_triangle x y z :=
    bottleneckRealDist_triangle
      ((MT.elderBarcode_infiniteCount x).trans (MT.elderBarcode_infiniteCount y).symm)
      ((MT.elderBarcode_infiniteCount y).trans (MT.elderBarcode_infiniteCount z).symm)

@[simp, grind =] theorem MT.bottleneckPseudoMetric_dist (x y : MT) :
    MT.bottleneckPseudoMetric.dist x y =
      bottleneckRealDist (MT.elderBarcode x) (MT.elderBarcode y) := by rfl

/-- Concrete evaluation of the Elder Rule barcode on the 1-leaf tree `trivialOneLeafTree`:
`{[0, ∞)}`. -/
theorem trivialOneLeafTree_elderBarcode :
    trivialOneLeafTree.elderBarcode = {BarcodeInterval.ofInfinite 0} := by
  classical
  let _ : Fact trivialOneLeafTree.graph.Connected := ⟨trivialOneLeafTree.isTree.connected⟩
  let ord := trivialOneLeafTree.defaultMonoLeafOrder
  rw [trivialOneLeafTree.elderBarcode_eq_elderBarcodeWith ord, MergeTree.elderBarcodeWith_def]
  have hsub : (Finset.univ : Finset (Fin trivialOneLeafTree.leaves.card)).val =
      {⟨0, trivialOneLeafTree.one_le_leaves_card⟩} := by
    rw [Multiset.Nodup.ext (Finset.univ : Finset _).nodup (Multiset.nodup_singleton _)]
    intro i; simp only [Finset.mem_val, Finset.mem_univ, Multiset.mem_singleton, true_iff,
      Fin.ext_iff]
    have := i.isLt; have := trivialOneLeafTree_leaves_card; omega
  rw [hsub, Multiset.map_singleton,
    trivialOneLeafTree.elderInterval_of_eq_zero ord (rfl : (⟨0, _⟩ : Fin _).val = 0)]
  have hleaf0 : trivialOneLeafTree.IsLeaf (MergeTreeSpace.toTree (.vertex 0)) := by
    intro y hy
    rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨z, rfl⟩ | ⟨t, rfl⟩
    · cases z with
      | vertex v => rw [Subsingleton.elim v 0]
      | edge e _ =>
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ u v =>
          rw [Subsingleton.elim u v, SimpleGraph.mem_edgeSet] at hp
          exact False.elim (trivialOneLeafTree.graph.loopless.irrefl v hp)
      | ray r _ => exact Empty.elim r
    · obtain ⟨ht0, _⟩ := (trivialOneLeafTree.toRay_le_toTree_iff t _).mp hy
      rw [show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext ht0, ← MergeTreeSpace.toTree_root]
      rfl
  have hleaves : trivialOneLeafTree.leaves = {MergeTreeSpace.toTree (.vertex 0)} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨trivialOneLeafTree.mem_leaves_iff.mpr hleaf0,
      fun l hl ↦ by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp trivialOneLeafTree_leaves_card
        exact (Finset.mem_singleton.mp (hu ▸ hl)).trans
          (Finset.mem_singleton.mp (hu ▸ trivialOneLeafTree.mem_leaves_iff.mpr hleaf0)).symm⟩
  have hl :
      ord ⟨0, trivialOneLeafTree.one_le_leaves_card⟩ = MergeTreeSpace.toTree (.vertex 0) :=
    Finset.mem_singleton.mp
      (hleaves.subset (ord.mem_leaves ⟨0, trivialOneLeafTree.one_le_leaves_card⟩))
  rw [hl]
  have hval : trivialOneLeafTree (MergeTreeSpace.toTree (.vertex 0)) = 0 :=
    MergeTree.ofRootedHeights_toTree_vertex ⊥ SimpleGraph.IsTree.of_subsingleton 0 (fun _ ↦ 0)
      (fun h ↦ False.elim h) 0
  change {BarcodeInterval.ofInfinite (trivialOneLeafTree (MergeTreeSpace.toTree (.vertex 0)))} = _
  rw [hval]

private lemma starThreeLeafTree_lca_leaves {i j : Fin 4} (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hij : i ≠ j) :
    starThreeLeafTree.lca (MergeTreeSpace.toTree (.vertex i))
      (MergeTreeSpace.toTree (.vertex j)) = MergeTreeSpace.toTree (.vertex 0) := by
  let Γ := SimpleGraph.starGraph (0 : Fin 4)
  let _ : Fact Γ.Connected := ⟨(SimpleGraph.isTree_starGraph 0).connected⟩
  let _ : Metric.IsRealTree Γ.toUnitMetricGraph.Point :=
    isRealTree_toUnitMetricGraph (SimpleGraph.isTree_starGraph 0)
  let P := Γ.toUnitMetricGraph.Point
  have hdi : Γ.dist i 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_center_adj hi0.symm).symm
  have hdj : Γ.dist 0 j = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_center_adj hj0.symm)
  have hdij : Γ.dist i j = 2 := by
    have hnotadj : ¬ Γ.Adj i j := by
      rw [SimpleGraph.starGraph_adj]; rintro ⟨_, rfl | rfl⟩; exacts [hi0 rfl, hj0 rfl]
    have hge2 : 2 ≤ Γ.dist i j := by
      by_contra hlt; have h01 : Γ.dist i j = 0 ∨ Γ.dist i j = 1 := by omega
      rcases h01 with h0 | h1
      · exact hij (((SimpleGraph.isTree_starGraph 0).connected.dist_eq_zero_iff).mp h0)
      · exact hnotadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    have htri : dist (.vertex i : P) (.vertex j) ≤
        dist (.vertex i : P) (.vertex 0) + dist (.vertex 0 : P) (.vertex j) :=
      dist_triangle (.vertex i : P) (.vertex 0) (.vertex j)
    simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex] at htri
    have hle2 : (Γ.dist i j : ℝ) ≤ (Γ.dist i 0 : ℝ) + (Γ.dist 0 j : ℝ) := htri
    rw [hdi, hdj] at hle2; norm_cast at hle2; omega
  have hseg : (.vertex 0 : P) ∈ Metric.metricSegment P (.vertex i) (.vertex j) := by
    rw [Metric.mem_metricSegment_iff]
    simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hdi, hdj, hdij]; norm_num
  have htrip : (.vertex 0 : P) = tripodCenter (.vertex i) (.vertex j) (.vertex 0) :=
    eq_tripodCenter_of_mem hseg (Metric.right_mem_metricSegment _ _)
      (Metric.right_mem_metricSegment _ _)
  let _ : Fact starThreeLeafTree.graph.Connected := ⟨starThreeLeafTree.isTree.connected⟩
  let _ : Metric.IsRealTree starThreeLeafTree.graph.toUnitMetricGraph.Point :=
    isRealTree_toUnitMetricGraph starThreeLeafTree.isTree
  change starThreeLeafTree.lca (MergeTreeSpace.toTree (.vertex i))
    (MergeTreeSpace.toTree (.vertex j)) = MergeTreeSpace.toTree (.vertex 0)
  rw [MergeTree.lca_toTree_toTree]
  exact congrArg MergeTreeSpace.toTree htrip.symm

private lemma star4Height_eq (i : Fin 4) :
    star4Height i = if i = 0 then 3 else (i : ℝ) - 1 := by rfl

private lemma starThreeLeafTree_vertex (v : Fin 4) :
    starThreeLeafTree (MergeTreeSpace.toTree (.vertex v)) = star4Height v :=
  MergeTree.ofRootedHeights_toTree_vertex (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.isTree_starGraph 0) 0 star4Height (fun {u v} hadj hlt ↦ by
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨hne, rfl | rfl⟩
      · simp [SimpleGraph.dist_self] at hlt
      · fin_cases u
        · exact absurd rfl hne
        · rw [star4Height_eq, star4Height_eq]; norm_num
        · rw [star4Height_eq, star4Height_eq]; norm_num
        · rw [star4Height_eq, star4Height_eq]; norm_num) v

/-- Concrete evaluation of the Elder Rule barcode on the 3-leaf tree `starThreeLeafTree`:
`{[0, ∞), [1, 3), [2, 3)}`. -/
theorem starThreeLeafTree_elderBarcode :
    starThreeLeafTree.elderBarcode =
      {BarcodeInterval.ofInfinite 0,
       BarcodeInterval.ofFinite 1 3 (by norm_num),
       BarcodeInterval.ofFinite 2 3 (by norm_num)} := by
  classical
  have hcard : starThreeLeafTree.leaves.card = 3 := starThreeLeafTree_leaves_card
  let l : Fin 3 → starThreeLeafTree := fun i ↦
    MergeTreeSpace.toTree (.vertex (⟨i.val + 1, by omega⟩ : Fin 4))
  have hl_height : ∀ i : Fin 3, starThreeLeafTree (l i) = (i.val : ℝ) := fun i ↦ by
    dsimp only [l]; rw [starThreeLeafTree_vertex, star4Height_eq]
    have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ 0 :=
      fun h ↦ absurd (congrArg Fin.val h) (by simp)
    simp [hne]
  let ord : MergeTree.MonoLeafOrder starThreeLeafTree :=
    { toFun := fun i ↦ l (Fin.cast hcard i)
      injective := fun a b hab ↦ by
        have hv := congrArg Fin.val
          (MetricGraph.Point.vertex.inj (MergeTreeSpace.toTree_injective hab))
        exact Fin.ext (by dsimp at hv; omega)
      mem_leaves := fun i ↦ starThreeLeafTree.mem_leaves_iff.mpr
        ((starThreeLeafTree_isLeaf_iff _).mpr (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega))
      monotone_height := fun a b hab ↦ by
        dsimp only; rw [hl_height, hl_height]; exact Nat.cast_le.mpr hab }
  rw [starThreeLeafTree.elderBarcode_eq_elderBarcodeWith ord, MergeTree.elderBarcodeWith_def]
  let i0 : Fin starThreeLeafTree.leaves.card := ⟨0, by omega⟩
  let i1 : Fin starThreeLeafTree.leaves.card := ⟨1, by omega⟩
  let i2 : Fin starThreeLeafTree.leaves.card := ⟨2, by omega⟩
  have hnodup : ({i0, i1, i2} : Multiset (Fin starThreeLeafTree.leaves.card)).Nodup := by
    have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    simp [Multiset.insert_eq_cons, h01, h02, h12]
  have huniv : (Finset.univ : Finset (Fin starThreeLeafTree.leaves.card)).val = {i0, i1, i2} := by
    rw [Multiset.Nodup.ext (Finset.univ : Finset _).nodup hnodup]
    intro i
    simp only [Finset.mem_val, Finset.mem_univ, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, true_iff]
    have hi : i.val < 3 := hcard ▸ i.isLt
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Fin.ext (by dsimp [i0]; exact h))
    · exact Or.inr (Or.inl (Fin.ext (by dsimp [i1]; exact h)))
    · exact Or.inr (Or.inr (Fin.ext (by dsimp [i2]; exact h)))
  have hord0 : ord i0 = MergeTreeSpace.toTree (.vertex 1) := rfl
  have hord1 : ord i1 = MergeTreeSpace.toTree (.vertex 2) := rfl
  have hord2 : ord i2 = MergeTreeSpace.toTree (.vertex 3) := rfl
  have hroot : starThreeLeafTree (MergeTreeSpace.toTree (.vertex 0)) = 3 := by
    rw [starThreeLeafTree_vertex, star4Height_eq]; norm_num
  have hi0 : starThreeLeafTree.elderInterval ord i0 = BarcodeInterval.ofInfinite 0 := by
    rw [starThreeLeafTree.elderInterval_of_eq_zero ord rfl]
    change BarcodeInterval.ofInfinite (starThreeLeafTree (l 0)) = _
    rw [hl_height 0]; simp
  have hd1 : starThreeLeafTree.elderDeath ord i1 (by dsimp [i1]; decide) =
      MergeTreeSpace.toTree (.vertex 0) := by
    obtain ⟨j, hj, hEq⟩ :=
      starThreeLeafTree.exists_lt_elderDeath_eq_lca ord i1 (by dsimp [i1]; decide)
    have hj0 : j = i0 := Fin.ext (by change j.val < 1 at hj; dsimp [i0]; omega)
    rw [hEq, hj0, hord1, hord0]
    exact starThreeLeafTree_lca_leaves (by decide) (by decide) (by decide)
  have hi1 :
      starThreeLeafTree.elderInterval ord i1 = BarcodeInterval.ofFinite 1 3 (by norm_num) := by
    rw [starThreeLeafTree.elderInterval_of_pos ord (by dsimp [i1]; decide)]
    have hb : starThreeLeafTree (ord i1) = 1 := by
      change starThreeLeafTree (l 1) = 1; rw [hl_height 1]; norm_num
    have hd :
        starThreeLeafTree (starThreeLeafTree.elderDeath ord i1 (by dsimp [i1]; decide)) = 3 := by
      rw [hd1, hroot]
    ext <;> simp [hb, hd]
  have hd2 : starThreeLeafTree.elderDeath ord i2 (by dsimp [i2]; decide) =
      MergeTreeSpace.toTree (.vertex 0) := by
    obtain ⟨j, hj, hEq⟩ :=
      starThreeLeafTree.exists_lt_elderDeath_eq_lca ord i2 (by dsimp [i2]; decide)
    have hj01 : j = i0 ∨ j = i1 := by
      change j.val < 2 at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h0 | h1
      · exact Or.inl (Fin.ext (by dsimp [i0]; omega))
      · exact Or.inr (Fin.ext (by dsimp [i1]; exact h1))
    rcases hj01 with rfl | rfl
    · rw [hEq, hord2, hord0]
      exact starThreeLeafTree_lca_leaves (by decide) (by decide) (by decide)
    · rw [hEq, hord2, hord1]
      exact starThreeLeafTree_lca_leaves (by decide) (by decide) (by decide)
  have hi2 :
      starThreeLeafTree.elderInterval ord i2 = BarcodeInterval.ofFinite 2 3 (by norm_num) := by
    rw [starThreeLeafTree.elderInterval_of_pos ord (by dsimp [i2]; decide)]
    have hb : starThreeLeafTree (ord i2) = 2 := by
      change starThreeLeafTree (l 2) = 2; rw [hl_height 2]; norm_num
    have hd :
        starThreeLeafTree (starThreeLeafTree.elderDeath ord i2 (by dsimp [i2]; decide)) = 3 := by
      rw [hd2, hroot]
    ext <;> simp [hb, hd]
  rw [huniv, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_singleton, hi0, hi1, hi2]
  rfl

/-- Concrete positive-distance witness for `MT.bottleneckPseudoMetric`: the 1-leaf tree
`trivialOneLeafTree` and the 3-leaf tree `starThreeLeafTree` have bottleneck distance `1`. -/
theorem bottleneckPseudoMetric_dist_trivialOneLeafTree_starThreeLeafTree :
    MT.bottleneckPseudoMetric.dist trivialOneLeafTree.toMT starThreeLeafTree.toMT = 1 := by
  classical
  rw [MT.bottleneckPseudoMetric_dist, toMT_elderBarcode, toMT_elderBarcode,
    trivialOneLeafTree_elderBarcode, starThreeLeafTree_elderBarcode]
  let I₀ := BarcodeInterval.ofInfinite 0
  let I₁₃ := BarcodeInterval.ofFinite 1 3 (by norm_num)
  let I₂₃ := BarcodeInterval.ofFinite 2 3 (by norm_num)
  let B₁ : Barcode := {I₀}
  let B₂ : Barcode := {I₀, I₁₃, I₂₃}
  have hdist_eq : bottleneckDist B₁ B₂ = 1 := by
    refine le_antisymm ?_ ((le_bottleneckDist_iff B₁ B₂ 1).mpr fun M ↦ ?_)
    · let M : PartialMatching B₁ B₂ := ⟨{(I₀, I₀)}, by simp [B₁],
        by simp [B₂, Multiset.insert_eq_cons]⟩
      have hfst : M.pairs.map Prod.fst = B₁ := by simp [B₁, M]
      have hsnd : M.pairs.map Prod.snd = {I₀} := by simp [M]
      have hsub : B₂ = {I₀} + {I₁₃, I₂₃} := by
        simp only [B₂, Multiset.insert_eq_cons, Multiset.singleton_add]
      refine (bottleneckDist_le_cost M).trans ((M.cost_le_iff 1).mpr ⟨?_, ?_, ?_⟩)
      · intro p hp; simp only [M, Multiset.mem_singleton] at hp; subst hp; simp
      · intro I hI; rw [PartialMatching.unmatchedLeft_def, hfst] at hI
        exact False.elim (lt_irrefl _ (Multiset.mem_sub.mp hI))
      · intro J hJ
        rw [PartialMatching.unmatchedRight_def, hsnd, hsub, add_tsub_cancel_left] at hJ
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · rw [BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _)]
          norm_num
        · rw [BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _)]
          norm_num
    · rcases Multiset.mem_add.mp (M.snd_add_unmatchedRight.symm ▸
          (by simp [B₂, Multiset.insert_eq_cons] : I₁₃ ∈ B₂)) with hmatch | hunm
      · rcases Multiset.mem_map.mp hmatch with ⟨⟨I, J⟩, hp, hEq⟩
        dsimp at hEq; subst hEq
        have hI : I = I₀ := by
          simpa [B₁] using Multiset.mem_of_le M.fst_le (Multiset.mem_map.mpr ⟨(I, I₁₃), hp, rfl⟩)
        subst hI
        have htop : intervalDist I₀ I₁₃ = ⊤ := intervalDist_top_coe
          (BarcodeInterval.ofInfinite_death _) (BarcodeInterval.ofFinite_death _ _ _)
        exact le_top.trans (htop ▸ M.intervalDist_le_cost hp)
      · have hdiag : I₁₃.diagCost = 1 := by
          rw [BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _)]
          norm_num
        exact hdiag ▸ M.diagCost_right_le_cost hunm
  rw [bottleneckRealDist_def, hdist_eq, ENNReal.toReal_one]

end ModuliAndWitnesses

end AlgebraicTopology
