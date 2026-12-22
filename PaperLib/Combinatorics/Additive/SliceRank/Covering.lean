module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat

/-!
# Coordinate-Box Subspaces and Covering Numbers

This module develops the combinatorial theory of coordinate-box subspaces, family covering numbers,
coordinate restrictions, reindexing invariance, and slice coverings on finite dependent product
spaces $\prod_{i \in \iota} \alpha_i$.

Given a finite set of free coordinates $B \subseteq \iota$, a subset $S \subseteq \prod_i \alpha_i$
is **coordinate-constant outside $B$** (`PaperLib.Combinatorics.IsCoordConstantOn`) if all
elements of $S$ agree on every coordinate $i \notin B$. A **$B$-box subspace**
(`PaperLib.Combinatorics.IsBoxSubspace`) is a maximal such subset; under `[Fintype ι]`,
`[∀ i, Fintype (α i)]`, and `[∀ i, Nonempty (α i)]`, these coincide with the concrete fiber sets
`PaperLib.Combinatorics.boxSubspace B c` fixing coordinates outside $B$ to a basepoint $c$.

For a finite family $M$ of coordinate sets $B \subseteq \iota$, the **$M$-covering number**
`PaperLib.Combinatorics.coveringNumber M A` is the least $k \in \mathbb{N}$ such that $A$ can be
covered by $k$ subspaces from `PaperLib.Combinatorics.IsFamilySubspace M`. When $M$ is the slice
family `PaperLib.Combinatorics.sliceFamily ι` of all codimension-$1$ coordinate sets
$\iota \setminus \{j\}$, this yields the **slice covering number**
`PaperLib.Combinatorics.sliceCoveringNumber A`.

## Main definitions

* `PaperLib.Combinatorics.IsCoordConstantOn`, `PaperLib.Combinatorics.IsBoxSubspace`,
  `PaperLib.Combinatorics.boxSubspace`: coordinate-constant sets, maximal coordinate-box
  subspaces, and concrete fiber boxes.
* `PaperLib.Combinatorics.IsFamilySubspace`, `PaperLib.Combinatorics.HasCoveringNumberLe`,
  `PaperLib.Combinatorics.coveringNumber`: family subspaces, bounded-cover predicates, and minimum
  covering numbers.
* `PaperLib.Combinatorics.boxRestrict`, `PaperLib.Combinatorics.boxRestrictSubtype`:
  coordinate-box restrictions in the ambient product and in the product of coordinate subtypes.
* `PaperLib.Combinatorics.sliceFamily`, `PaperLib.Combinatorics.sliceCoveringNumber`:
  codimension-$1$ slice family and slice covering number.

## Main results

* **Coordinate-box subspaces**: `PaperLib.Combinatorics.isBoxSubspace_iff_exists_eq_boxSubspace`,
  `PaperLib.Combinatorics.card_boxSubspace`, `PaperLib.Combinatorics.boxSubspace_inter_eq`,
  `PaperLib.Combinatorics.boxSubspace_subset_iff`, `PaperLib.Combinatorics.boxSubspace_eq_iff`.
* **Covering numbers**: `PaperLib.Combinatorics.coveringNumber_le_iff`,
  `PaperLib.Combinatorics.le_coveringNumber_iff`, `PaperLib.Combinatorics.coveringNumber_mono`,
  `PaperLib.Combinatorics.coveringNumber_mono_family`,
  `PaperLib.Combinatorics.coveringNumber_union_le`,
  `PaperLib.Combinatorics.coveringNumber_erase_add_one_ge`,
  `PaperLib.Combinatorics.exists_subset_coveringNumber_eq`,
  `PaperLib.Combinatorics.coveringNumber_singleton_empty`.
* **Restriction and reindexing invariance**:
  `PaperLib.Combinatorics.coveringNumber_boxRestrictSubtype_eq`,
  `PaperLib.Combinatorics.coveringNumber_image_coordEmb`,
  `PaperLib.Combinatorics.coveringNumber_reindex`,
  `PaperLib.Combinatorics.coveringNumber_subset_boxSubspace_reindex`.
* **Slice covering numbers and witnesses**: `PaperLib.Combinatorics.hasSliceCoveringLe_iff`,
  `PaperLib.Combinatorics.sliceCoveringNumber_univ_const`,
  `PaperLib.Combinatorics.sliceCoveringNumber_horizontalLine_fin_two`,
  `PaperLib.Combinatorics.not_hasCoveringNumberLe_sliceFamily_diagonal_fin_two_one`,
  `PaperLib.Combinatorics.sliceCoveringNumber_diagonal_fin_two`.

## References

* E. Naslund and W. F. Sawin, *Upper Bounds for Sunflower-Free Sets*, Forum of Mathematics,
  Sigma (2017), DOI: 10.1017/fms.2017.12.
* L. Milićević, *Polynomial bound for partition rank in terms of analytic rank*, Geometric
  and Functional Analysis (2019), DOI: 10.1007/s00039-019-00505-4.
* E. Naslund, *The partition rank of a tensor and $k$-right corners in $\mathbb{F}_q^n$*, Journal
  of Combinatorial Theory, Series A (2020), DOI: 10.1016/j.jcta.2019.105190.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI: 10.1017/cbo9780511755149.
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Cambridge University Press, 2001,
  DOI: 10.1017/cbo9780511987045.
* Thomas Karam, *Simple proofs for lattice coverings and sparse tensors*, arXiv:2311.03344
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### Coordinate-Box Subspaces -/

section CoordConstant

variable {ι : Type*} {α : ι → Type*}

/-- A finite set $S \subseteq \prod_{i \in \iota} \alpha_i$ is coordinate-constant outside
$B \subseteq \iota$ if every two points of $S$ agree on every coordinate $i \notin B$. -/
def IsCoordConstantOn (B : Finset ι) (S : Finset (∀ i, α i)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i ∉ B, x i = y i

/-- Definitional unfolding of `PaperLib.Combinatorics.IsCoordConstantOn`. -/
lemma isCoordConstantOn_def (B : Finset ι) (S : Finset (∀ i, α i)) :
    IsCoordConstantOn B S = (∀ x ∈ S, ∀ y ∈ S, ∀ i ∉ B, x i = y i) := by rfl

@[grind =]
lemma isCoordConstantOn_iff (B : Finset ι) (S : Finset (∀ i, α i)) :
    IsCoordConstantOn B S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ i ∉ B, x i = y i := by rfl

/-- Subsets preserve `PaperLib.Combinatorics.IsCoordConstantOn`. -/
lemma IsCoordConstantOn.subset {B : Finset ι} {S T : Finset (∀ i, α i)}
    (hT : IsCoordConstantOn B T) (hST : S ⊆ T) : IsCoordConstantOn B S :=
  fun x hx y hy i hi ↦ hT x (hST hx) y (hST hy) i hi

/-- Enlarging the set of free coordinates preserves `PaperLib.Combinatorics.IsCoordConstantOn`. -/
lemma IsCoordConstantOn.mono {B₁ B₂ : Finset ι} {S : Finset (∀ i, α i)}
    (hB : B₁ ⊆ B₂) (hS : IsCoordConstantOn B₁ S) : IsCoordConstantOn B₂ S :=
  fun x hx y hy i hi ↦ hS x hx y hy i (fun hi₁ ↦ hi (hB hi₁))

lemma isCoordConstantOn_empty (B : Finset ι) :
    IsCoordConstantOn (α := α) B ∅ := fun _ hx ↦ (Finset.notMem_empty _ hx).elim

lemma isCoordConstantOn_singleton (B : Finset ι) (x : ∀ i, α i) :
    IsCoordConstantOn B {x} := by
  intro a ha b hb i _
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

/-- A finite set $S \subseteq \prod_{i \in \iota} \alpha_i$ is a **$B$-box subspace** if it is
maximal among finite subsets coordinate-constant outside $B$. -/
def IsBoxSubspace (B : Finset ι) (S : Finset (∀ i, α i)) : Prop :=
  Maximal (IsCoordConstantOn B) S

/-- Definitional unfolding of `PaperLib.Combinatorics.IsBoxSubspace`. -/
lemma isBoxSubspace_def (B : Finset ι) (S : Finset (∀ i, α i)) :
    IsBoxSubspace B S = Maximal (IsCoordConstantOn B) S := by rfl

/-- Characterization of `PaperLib.Combinatorics.IsBoxSubspace` as coordinate-constancy outside $B$
together with inclusion maximality. -/
lemma isBoxSubspace_iff (B : Finset ι) (S : Finset (∀ i, α i)) :
    IsBoxSubspace B S ↔
      IsCoordConstantOn B S ∧ ∀ T, IsCoordConstantOn B T → S ⊆ T → T ⊆ S := by
  rfl

end CoordConstant

section BoxSubspace

variable {ι : Type*} {α : ι → Type*}

/-- The concrete coordinate-box subspace with free coordinates $B \subseteq \iota$ passing through
$c \in \prod_{i \in \iota} \alpha_i$, consisting of all tuples agreeing with $c$ outside $B$. -/
noncomputable def boxSubspace [Finite ι] [∀ i, Finite (α i)] (B : Finset ι)
    (c : ∀ i, α i) : Finset (∀ i, α i) := by
  classical
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (α i)
  exact Finset.univ.filter (fun x ↦ ∀ i ∉ B, x i = c i)

/-- Definitional unfolding of `PaperLib.Combinatorics.boxSubspace`. -/
lemma boxSubspace_def [Finite ι] [∀ i, Finite (α i)] (B : Finset ι) (c : ∀ i, α i) :
    boxSubspace B c = by
      classical
      have := Fintype.ofFinite ι
      have := fun i ↦ Fintype.ofFinite (α i)
      exact Finset.univ.filter (fun x ↦ ∀ i ∉ B, x i = c i) := by rfl

@[grind =]
lemma mem_boxSubspace_iff [Finite ι] [∀ i, Finite (α i)] {B : Finset ι} {c x : ∀ i, α i} :
    x ∈ boxSubspace B c ↔ ∀ i ∉ B, x i = c i := by
  classical
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (α i)
  simp [boxSubspace_def]

lemma self_mem_boxSubspace [Finite ι] [∀ i, Finite (α i)] (B : Finset ι) (c : ∀ i, α i) :
    c ∈ boxSubspace B c := mem_boxSubspace_iff.mpr fun _ _ ↦ rfl

/-- Every concrete coordinate-box subspace `PaperLib.Combinatorics.boxSubspace B c` is nonempty
(it contains its basepoint `c`). -/
lemma boxSubspace_nonempty [Finite ι] [∀ i, Finite (α i)] (B : Finset ι) (c : ∀ i, α i) :
    (boxSubspace B c).Nonempty :=
  ⟨c, self_mem_boxSubspace B c⟩

/-- Every concrete coordinate-box subspace `PaperLib.Combinatorics.boxSubspace B c` is
coordinate-constant outside `B`. -/
lemma isCoordConstantOn_boxSubspace [Finite ι] [∀ i, Finite (α i)] (B : Finset ι)
    (c : ∀ i, α i) :
    IsCoordConstantOn B (boxSubspace B c) := fun _ hx _ hy i hi ↦
  (mem_boxSubspace_iff.mp hx i hi).trans (mem_boxSubspace_iff.mp hy i hi).symm

/-- Every concrete coordinate-box subspace `PaperLib.Combinatorics.boxSubspace B c` is a `B`-box
subspace. -/
lemma isBoxSubspace_boxSubspace [Finite ι] [∀ i, Finite (α i)] (B : Finset ι) (c : ∀ i, α i) :
    IsBoxSubspace B (boxSubspace B c) :=
  ⟨isCoordConstantOn_boxSubspace B c, fun _ hT hsub x hx ↦
    mem_boxSubspace_iff.mpr fun i hi ↦ hT x hx c (hsub (self_mem_boxSubspace B c)) i hi⟩

/-- Changing the basepoint of `PaperLib.Combinatorics.boxSubspace B c` to any member leaves the
subspace unchanged. -/
lemma boxSubspace_eq_of_mem [Finite ι] [∀ i, Finite (α i)] {B : Finset ι} {c z : ∀ i, α i}
    (hz : z ∈ boxSubspace B c) :
    boxSubspace B z = boxSubspace B c := by
  ext x
  simp only [mem_boxSubspace_iff]
  exact ⟨fun hx i hi ↦ (hx i hi).trans (mem_boxSubspace_iff.mp hz i hi),
    fun hx i hi ↦ (hx i hi).trans (mem_boxSubspace_iff.mp hz i hi).symm⟩

/-- The intersection of two coordinate-box subspaces containing a common point `z` is the
coordinate-box subspace through `z` with free coordinates `B₁ ∩ B₂`. -/
lemma boxSubspace_inter_eq [Finite ι] [∀ i, Finite (α i)] [DecidableEq ι]
    [DecidableEq (∀ i, α i)] {B₁ B₂ : Finset ι} {c₁ c₂ z : ∀ i, α i}
    (hz₁ : z ∈ boxSubspace B₁ c₁) (hz₂ : z ∈ boxSubspace B₂ c₂) :
    boxSubspace B₁ c₁ ∩ boxSubspace B₂ c₂ = boxSubspace (B₁ ∩ B₂) z := by
  rw [← boxSubspace_eq_of_mem hz₁, ← boxSubspace_eq_of_mem hz₂]
  ext x
  simp only [Finset.mem_inter, mem_boxSubspace_iff]
  refine ⟨fun ⟨h₁, h₂⟩ i hi ↦ ?_,
    fun h ↦ ⟨fun i hi ↦ h i (fun h' ↦ hi h'.1), fun i hi ↦ h i (fun h' ↦ hi h'.2)⟩⟩
  by_cases hi₁ : i ∈ B₁
  · exact h₂ i (fun hi₂ ↦ hi ⟨hi₁, hi₂⟩)
  · exact h₁ i hi₁

@[simp]
lemma boxSubspace_empty [Finite ι] [∀ i, Finite (α i)] (c : ∀ i, α i) :
    boxSubspace (∅ : Finset ι) c = {c} := by
  ext x
  simp only [mem_boxSubspace_iff, Finset.notMem_empty, not_false_eq_true, forall_true_left,
    Finset.mem_singleton]
  exact ⟨funext, fun h i ↦ by rw [h]⟩

@[simp]
lemma boxSubspace_univ [Fintype ι] [∀ i, Fintype (α i)] [DecidableEq ι] (c : ∀ i, α i) :
    boxSubspace (Finset.univ : Finset ι) c = Finset.univ := by
  ext x; simp [mem_boxSubspace_iff]

/-- If `B₁ ⊆ B₂` and `c₁ ∈ boxSubspace B₂ c₂`, then `boxSubspace B₁ c₁ ⊆ boxSubspace B₂ c₂`. -/
lemma boxSubspace_subset_of_subset [Finite ι] [∀ i, Finite (α i)]
    {B₁ B₂ : Finset ι} {c₁ c₂ : ∀ i, α i}
    (hB : B₁ ⊆ B₂) (hc : c₁ ∈ boxSubspace B₂ c₂) :
    boxSubspace B₁ c₁ ⊆ boxSubspace B₂ c₂ := fun _ hx ↦
  mem_boxSubspace_iff.mpr fun i hi ↦
    (mem_boxSubspace_iff.mp hx i (fun hi₁ ↦ hi (hB hi₁))).trans (mem_boxSubspace_iff.mp hc i hi)

/-- When every fiber has cardinality at least $2$, inclusion of concrete coordinate-box subspaces
is characterized by `B₁ ⊆ B₂ ∧ c₁ ∈ boxSubspace B₂ c₂`. -/
lemma boxSubspace_subset_iff [Finite ι] [∀ i, Fintype (α i)]
    (hcard : ∀ i, 2 ≤ Fintype.card (α i)) {B₁ B₂ : Finset ι} {c₁ c₂ : ∀ i, α i} :
    boxSubspace B₁ c₁ ⊆ boxSubspace B₂ c₂ ↔ B₁ ⊆ B₂ ∧ c₁ ∈ boxSubspace B₂ c₂ := by
  classical
  refine ⟨fun hsub ↦ ⟨?_, hsub (self_mem_boxSubspace B₁ c₁)⟩,
    fun ⟨hB, hc⟩ ↦ boxSubspace_subset_of_subset hB hc⟩
  intro i hi₁
  by_contra hi₂
  have hnt : Nontrivial (α i) := Fintype.one_lt_card_iff_nontrivial.mp (by have := hcard i; omega)
  obtain ⟨a, ha⟩ := exists_ne (c₁ i)
  let x : ∀ j, α j := Function.update c₁ i a
  have hx₁ : x ∈ boxSubspace B₁ c₁ :=
    mem_boxSubspace_iff.mpr fun j hj ↦ by simp [x, show j ≠ i from fun h ↦ hj (h ▸ hi₁)]
  have hxi : x i = c₂ i := mem_boxSubspace_iff.mp (hsub hx₁) i hi₂
  have hci : c₁ i = c₂ i := mem_boxSubspace_iff.mp (hsub (self_mem_boxSubspace B₁ c₁)) i hi₂
  simp only [x, Function.update_self] at hxi
  exact ha (hxi.trans hci.symm)

/-- When every fiber has cardinality at least $2$, equality of concrete coordinate-box subspaces
is characterized by `B₁ = B₂ ∧ c₁ ∈ boxSubspace B₂ c₂`. -/
lemma boxSubspace_eq_iff [Finite ι] [∀ i, Fintype (α i)]
    (hcard : ∀ i, 2 ≤ Fintype.card (α i)) {B₁ B₂ : Finset ι} {c₁ c₂ : ∀ i, α i} :
    boxSubspace B₁ c₁ = boxSubspace B₂ c₂ ↔ B₁ = B₂ ∧ c₁ ∈ boxSubspace B₂ c₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hB, hc⟩ ↦ ?_⟩
  · have h₁ := (boxSubspace_subset_iff hcard).mp heq.subset
    have h₂ := (boxSubspace_subset_iff hcard).mp heq.symm.subset
    exact ⟨Finset.Subset.antisymm h₁.1 h₂.1, h₁.2⟩
  · subst hB
    exact boxSubspace_eq_of_mem hc

/-- If `S` is a `B`-box subspace containing `z`, then `S = boxSubspace B z`. -/
lemma IsBoxSubspace.eq_boxSubspace_of_mem [Finite ι] [∀ i, Finite (α i)]
    {B : Finset ι} {S : Finset (∀ i, α i)} {z : ∀ i, α i}
    (hS : IsBoxSubspace B S) (hz : z ∈ S) : S = boxSubspace B z := by
  have hsub : S ⊆ boxSubspace B z :=
    fun x hx ↦ mem_boxSubspace_iff.mpr fun i hi ↦ hS.1 x hx z hz i hi
  exact Finset.Subset.antisymm hsub (hS.2 (isCoordConstantOn_boxSubspace B z) hsub)

/-- Under `[∀ i, Nonempty (α i)]`, every `B`-box subspace is nonempty. -/
lemma IsBoxSubspace.nonempty [Finite ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {B : Finset ι} {S : Finset (∀ i, α i)} (hS : IsBoxSubspace B S) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  let c : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  exact Finset.notMem_empty c
    (hS.2 (isCoordConstantOn_boxSubspace B c) (Finset.empty_subset _) (self_mem_boxSubspace B c))

/-- Under `[∀ i, Nonempty (α i)]`, a finite subset `S` is a `B`-box subspace if and only if it is
of the form `boxSubspace B c` for some basepoint `c`. -/
lemma isBoxSubspace_iff_exists_eq_boxSubspace [Finite ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {B : Finset ι} {S : Finset (∀ i, α i)} :
    IsBoxSubspace B S ↔ ∃ c : ∀ i, α i, S = boxSubspace B c :=
  ⟨fun hS ↦ let ⟨z, hz⟩ := hS.nonempty; ⟨z, hS.eq_boxSubspace_of_mem hz⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ isBoxSubspace_boxSubspace B c⟩

/-- The cardinality of `boxSubspace B c` equals the product of the fiber cardinalities over `B`. -/
theorem card_boxSubspace [Finite ι] [∀ i, Fintype (α i)] (B : Finset ι) (c : ∀ i, α i) :
    (boxSubspace B c).card = ∏ i ∈ B, Fintype.card (α i) := by
  classical
  let e : {x : ∀ i, α i // x ∈ boxSubspace B c} ≃ (∀ i : B, α i.val) :=
    { toFun := fun x i ↦ x.val i.val
      invFun := fun y ↦
        ⟨fun i ↦ if hi : i ∈ B then y ⟨i, hi⟩ else c i,
          mem_boxSubspace_iff.mpr fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ B <;> simp [hi, mem_boxSubspace_iff.mp hx]
      right_inv := fun y ↦ by ext ⟨i, hi⟩; simp [hi] }
  calc
    (boxSubspace B c).card = Fintype.card {x : ∀ i, α i // x ∈ boxSubspace B c} :=
      (Fintype.card_coe (boxSubspace B c)).symm
    _ = Fintype.card (∀ i : B, α i.val) := Fintype.card_congr e
    _ = ∏ i : B, Fintype.card (α i.val) := Fintype.card_pi
    _ = ∏ i ∈ B, Fintype.card (α i) := Finset.prod_coe_sort B (fun i ↦ Fintype.card (α i))

/-- Under `[∀ i, Nonempty (α i)]`, every `B`-box subspace has cardinality
$\prod_{i \in B} |\alpha_i|$. -/
lemma IsBoxSubspace.card_eq [Finite ι] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {B : Finset ι} {S : Finset (∀ i, α i)} (hS : IsBoxSubspace B S) :
    S.card = ∏ i ∈ B, Fintype.card (α i) := by
  obtain ⟨c, rfl⟩ := isBoxSubspace_iff_exists_eq_boxSubspace.mp hS
  exact card_boxSubspace B c

end BoxSubspace

/-! ### Family Subspaces and Covering Numbers -/

section FamilyCovering

variable {ι : Type*} {α : ι → Type*}

/-- A finite set $S \subseteq \prod_{i \in \iota} \alpha_i$ is an **$M$-subspace** (for a family
$M$ of coordinate sets $B \subseteq \iota$) if $S$ is a $B$-box subspace for some $B \in M$. -/
def IsFamilySubspace (M : Finset (Finset ι)) (S : Finset (∀ i, α i)) : Prop :=
  ∃ B ∈ M, IsBoxSubspace B S

/-- Definitional unfolding of `PaperLib.Combinatorics.IsFamilySubspace`. -/
lemma isFamilySubspace_def (M : Finset (Finset ι)) (S : Finset (∀ i, α i)) :
    IsFamilySubspace M S = (∃ B ∈ M, IsBoxSubspace B S) := by rfl

@[grind =]
lemma isFamilySubspace_iff (M : Finset (Finset ι)) (S : Finset (∀ i, α i)) :
    IsFamilySubspace M S ↔ ∃ B ∈ M, IsBoxSubspace B S := by rfl

/-- Enlarging the coordinate-set family preserves `PaperLib.Combinatorics.IsFamilySubspace`. -/
lemma IsFamilySubspace.mono {M₁ M₂ : Finset (Finset ι)} {S : Finset (∀ i, α i)}
    (hM : M₁ ⊆ M₂) (hS : IsFamilySubspace M₁ S) : IsFamilySubspace M₂ S :=
  let ⟨B, hBM, hBS⟩ := hS; ⟨B, hM hBM, hBS⟩

/-- Every concrete coordinate-box subspace `boxSubspace B c` with `B ∈ M` is an $M$-subspace. -/
lemma isFamilySubspace_boxSubspace [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} {B : Finset ι} (hB : B ∈ M) (c : ∀ i, α i) :
    IsFamilySubspace M (boxSubspace B c) :=
  ⟨B, hB, isBoxSubspace_boxSubspace B c⟩

/-- Predicate expressing that `A` can be covered by `k` subspaces from `IsFamilySubspace M`. -/
def HasCoveringNumberLe (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) (k : ℕ) : Prop :=
  ∃ S : Fin k → Finset (∀ i, α i),
    (∀ r, IsFamilySubspace M (S r)) ∧ ∀ x ∈ A, ∃ r, x ∈ S r

/-- Definitional unfolding of `PaperLib.Combinatorics.HasCoveringNumberLe`. -/
lemma hasCoveringNumberLe_def (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) (k : ℕ) :
    HasCoveringNumberLe M A k =
      (∃ S : Fin k → Finset (∀ i, α i),
        (∀ r, IsFamilySubspace M (S r)) ∧ ∀ x ∈ A, ∃ r, x ∈ S r) := by rfl

/-- Expanded characterization of `PaperLib.Combinatorics.HasCoveringNumberLe`. -/
lemma hasCoveringNumberLe_iff (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) (k : ℕ) :
    HasCoveringNumberLe M A k ↔
      ∃ S : Fin k → Finset (∀ i, α i),
        (∀ r, IsFamilySubspace M (S r)) ∧ ∀ x ∈ A, ∃ r, x ∈ S r := by rfl

/-- `HasCoveringNumberLe M A k` is equivalent to the existence of `k` subsets `T r` each contained
in some `M`-subspace and together covering `A`. -/
lemma hasCoveringNumberLe_iff_exists_subsets (M : Finset (Finset ι)) (A : Finset (∀ i, α i))
    (k : ℕ) :
    HasCoveringNumberLe M A k ↔
      ∃ T : Fin k → Finset (∀ i, α i),
        (∀ r, ∃ S, IsFamilySubspace M S ∧ T r ⊆ S) ∧ ∀ x ∈ A, ∃ r, x ∈ T r := by
  refine ⟨fun ⟨S, hS, hcov⟩ ↦ ⟨S, fun r ↦ ⟨S r, hS r, Finset.Subset.rfl⟩, hcov⟩, ?_⟩
  rintro ⟨T, hT, hcov⟩
  choose S hS hTS using hT
  exact ⟨S, hS, fun x hx ↦ let ⟨r, hr⟩ := hcov x hx; ⟨r, hTS r hr⟩⟩

/-- Under `[Finite ι]`, `[∀ i, Finite (α i)]`, and `[∀ i, Nonempty (α i)]`,
`HasCoveringNumberLe M A k` holds if and only if `A` is covered by `k` sets `T r` each
coordinate-constant outside some `B r ∈ M`. -/
lemma hasCoveringNumberLe_iff_exists_coordConstant [Finite ι] [∀ i, Finite (α i)]
    [∀ i, Nonempty (α i)] (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) (k : ℕ) :
    HasCoveringNumberLe M A k ↔
      ∃ (B : Fin k → Finset ι) (T : Fin k → Finset (∀ i, α i)),
        (∀ r, B r ∈ M) ∧ (∀ r, IsCoordConstantOn (B r) (T r)) ∧ ∀ x ∈ A, ∃ r, x ∈ T r := by
  constructor
  · rintro ⟨S, hS, hcov⟩
    choose B hBM hBS using hS
    exact ⟨B, S, hBM, fun r ↦ (hBS r).1, hcov⟩
  · rintro ⟨B, T, hBM, hconst, hcov⟩
    classical
    let c₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
    let c : Fin k → ∀ i, α i := fun r ↦ if h : (T r).Nonempty then h.choose else c₀
    refine ⟨fun r ↦ boxSubspace (B r) (c r),
      fun r ↦ isFamilySubspace_boxSubspace (hBM r) (c r), fun x hx ↦ ?_⟩
    obtain ⟨r, hr⟩ := hcov x hx
    have hne : (T r).Nonempty := ⟨x, hr⟩
    refine ⟨r, mem_boxSubspace_iff.mpr fun i hi ↦ ?_⟩
    simpa [c, hne] using hconst r x hr hne.choose hne.choose_spec i hi

@[simp]
lemma hasCoveringNumberLe_zero_iff (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    HasCoveringNumberLe M A 0 ↔ A = ∅ := by
  refine ⟨fun ⟨_, _, hcov⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr
    fun x hx ↦ Fin.elim0 (hcov x hx).choose, ?_⟩
  rintro rfl
  exact ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

/-- Monotonicity of `HasCoveringNumberLe` in the covered set `A`. -/
lemma HasCoveringNumberLe.subset {M : Finset (Finset ι)} {A₁ A₂ : Finset (∀ i, α i)} {k : ℕ}
    (h : HasCoveringNumberLe M A₂ k) (hA : A₁ ⊆ A₂) : HasCoveringNumberLe M A₁ k :=
  let ⟨S, hS, hcov⟩ := h; ⟨S, hS, fun x hx ↦ hcov x (hA hx)⟩

/-- Monotonicity of `HasCoveringNumberLe` in the coordinate-set family `M`. -/
lemma HasCoveringNumberLe.mono_family {M₁ M₂ : Finset (Finset ι)} {A : Finset (∀ i, α i)} {k : ℕ}
    (h : HasCoveringNumberLe M₁ A k) (hM : M₁ ⊆ M₂) : HasCoveringNumberLe M₂ A k :=
  let ⟨S, hS, hcov⟩ := h; ⟨S, fun r ↦ (hS r).mono hM, hcov⟩

/-- Monotonicity of `HasCoveringNumberLe` in the covering bound `k` when `M` is nonempty and
every fiber is finite and nonempty. -/
lemma HasCoveringNumberLe.mono_nat [Finite ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) {A : Finset (∀ i, α i)} {k₁ k₂ : ℕ}
    (h : HasCoveringNumberLe M A k₁) (hk : k₁ ≤ k₂) : HasCoveringNumberLe M A k₂ := by
  obtain ⟨S, hS, hcov⟩ := h
  obtain ⟨B₀, hB₀⟩ := hM
  let c₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  refine ⟨fun r ↦ if hr : r.val < k₁ then S ⟨r.val, hr⟩ else boxSubspace B₀ c₀, fun r ↦ ?_, ?_⟩
  · by_cases hr : r.val < k₁
    · simp only [hr, ↓reduceDIte]
      exact hS ⟨r.val, hr⟩
    · simp only [hr, ↓reduceDIte]
      exact isFamilySubspace_boxSubspace hB₀ c₀
  · intro x hx
    obtain ⟨r, hr⟩ := hcov x hx
    exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hk⟩, by simp [r.isLt, hr]⟩

/-- Subadditivity of `HasCoveringNumberLe` under finite union. -/
lemma HasCoveringNumberLe.union [DecidableEq (∀ i, α i)] {M : Finset (Finset ι)}
    {A₁ A₂ : Finset (∀ i, α i)} {k₁ k₂ : ℕ}
    (h₁ : HasCoveringNumberLe M A₁ k₁) (h₂ : HasCoveringNumberLe M A₂ k₂) :
    HasCoveringNumberLe M (A₁ ∪ A₂) (k₁ + k₂) := by
  obtain ⟨S₁, hS₁, hcov₁⟩ := h₁
  obtain ⟨S₂, hS₂, hcov₂⟩ := h₂
  refine ⟨Fin.append S₁ S₂, Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hS₁ i)
    (fun j ↦ by simpa [Fin.append_right] using hS₂ j), fun x hx ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hx₁ | hx₂
  · obtain ⟨i, hi⟩ := hcov₁ x hx₁
    exact ⟨Fin.castAdd k₂ i, by simpa [Fin.append_left] using hi⟩
  · obtain ⟨j, hj⟩ := hcov₂ x hx₂
    exact ⟨Fin.natAdd k₁ j, by simpa [Fin.append_right] using hj⟩

/-- Any finite subset `A` can be covered by `A.card` subspaces from a nonempty family `M`. -/
lemma hasCoveringNumberLe_card [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A : Finset (∀ i, α i)) :
    HasCoveringNumberLe M A A.card := by
  obtain ⟨B₀, hB₀⟩ := hM
  let e : Fin A.card ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨fun r ↦ boxSubspace B₀ (e r).val,
    fun r ↦ isFamilySubspace_boxSubspace hB₀ (e r).val, fun x hx ↦ ?_⟩
  refine ⟨e.symm ⟨x, hx⟩, ?_⟩
  have hval : (e (e.symm ⟨x, hx⟩)).val = x := by simp
  dsimp only
  rw [hval]
  exact self_mem_boxSubspace B₀ x

/-- The **$M$-covering number** of a finite subset $A \subseteq \prod_{i \in \iota} \alpha_i$,
defined as the least $k \in \mathbb{N}$ such that `HasCoveringNumberLe M A k`. -/
noncomputable def coveringNumber (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) : ℕ :=
  sInf {k : ℕ | HasCoveringNumberLe M A k}

/-- Definitional unfolding of `PaperLib.Combinatorics.coveringNumber`. -/
lemma coveringNumber_def (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    coveringNumber M A = sInf {k : ℕ | HasCoveringNumberLe M A k} := by rfl

/-- When `M` is nonempty and fibers are finite, the infimum `coveringNumber M A` is attained. -/
lemma hasCoveringNumberLe_coveringNumber [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A : Finset (∀ i, α i)) :
    HasCoveringNumberLe M A (coveringNumber M A) :=
  Nat.sInf_mem (s := {k : ℕ | HasCoveringNumberLe M A k}) ⟨A.card, hasCoveringNumberLe_card hM A⟩

/-- Upper-bound characterization of `PaperLib.Combinatorics.coveringNumber`. -/
lemma coveringNumber_le_iff [Finite ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) {A : Finset (∀ i, α i)} {k : ℕ} :
    coveringNumber M A ≤ k ↔ HasCoveringNumberLe M A k :=
  ⟨fun hk ↦ (hasCoveringNumberLe_coveringNumber hM A).mono_nat hM hk, fun hk ↦ Nat.sInf_le hk⟩

/-- Lower-bound characterization of `PaperLib.Combinatorics.coveringNumber`. -/
lemma le_coveringNumber_iff [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) {A : Finset (∀ i, α i)} {k : ℕ} :
    k ≤ coveringNumber M A ↔ ∀ m, HasCoveringNumberLe M A m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (Nat.sInf_le hm),
    fun h ↦ h (coveringNumber M A) (hasCoveringNumberLe_coveringNumber hM A)⟩

@[simp]
lemma coveringNumber_empty (M : Finset (Finset ι)) :
    coveringNumber (α := α) M ∅ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ((hasCoveringNumberLe_zero_iff M ∅).mpr rfl))

/-- The covering number of `A` vanishes if and only if `A = ∅` (for nonempty `M` and finite
fibers). -/
lemma coveringNumber_eq_zero_iff [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) {A : Finset (∀ i, α i)} :
    coveringNumber M A = 0 ↔ A = ∅ :=
  ⟨fun h ↦ (hasCoveringNumberLe_zero_iff M A).mp
    (h ▸ hasCoveringNumberLe_coveringNumber hM A), fun h ↦ h ▸ coveringNumber_empty M⟩

/-- Any singleton has covering number `1` with respect to a nonempty family `M`. -/
lemma coveringNumber_singleton [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (x : ∀ i, α i) :
    coveringNumber M {x} = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (by simpa using hasCoveringNumberLe_card hM ({x} : Finset (∀ i, α i)))
  · by_contra hlt
    exact (Finset.singleton_nonempty x).ne_empty ((coveringNumber_eq_zero_iff hM).mp (by omega))

/-- The covering number of `A` is at most `A.card`. -/
lemma coveringNumber_le_card [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A : Finset (∀ i, α i)) :
    coveringNumber M A ≤ A.card :=
  Nat.sInf_le (hasCoveringNumberLe_card hM A)

/-- Monotonicity of `PaperLib.Combinatorics.coveringNumber` in the covered set `A`. -/
lemma coveringNumber_mono [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) {A₁ A₂ : Finset (∀ i, α i)} (hA : A₁ ⊆ A₂) :
    coveringNumber M A₁ ≤ coveringNumber M A₂ :=
  Nat.sInf_le ((hasCoveringNumberLe_coveringNumber hM A₂).subset hA)

/-- Antitonicity of `PaperLib.Combinatorics.coveringNumber` in the coordinate-set family `M`. -/
lemma coveringNumber_mono_family [Finite ι] [∀ i, Finite (α i)]
    {M₁ M₂ : Finset (Finset ι)} (hM₁ : M₁.Nonempty) (hM : M₁ ⊆ M₂) (A : Finset (∀ i, α i)) :
    coveringNumber M₂ A ≤ coveringNumber M₁ A :=
  Nat.sInf_le ((hasCoveringNumberLe_coveringNumber hM₁ A).mono_family hM)

/-- Subadditivity of `PaperLib.Combinatorics.coveringNumber` under finite union. -/
theorem coveringNumber_union_le [Finite ι] [∀ i, Finite (α i)] [DecidableEq (∀ i, α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A₁ A₂ : Finset (∀ i, α i)) :
    coveringNumber M (A₁ ∪ A₂) ≤ coveringNumber M A₁ + coveringNumber M A₂ :=
  Nat.sInf_le
    ((hasCoveringNumberLe_coveringNumber hM A₁).union (hasCoveringNumberLe_coveringNumber hM A₂))

/-- Removing a single point reduces the covering number by at most `1`. -/
lemma coveringNumber_erase_add_one_ge [Finite ι] [∀ i, Finite (α i)] [DecidableEq (∀ i, α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A : Finset (∀ i, α i)) (x : ∀ i, α i) :
    coveringNumber M A ≤ coveringNumber M (A.erase x) + 1 := by
  have hsub : A ⊆ A.erase x ∪ {x} := fun y hy ↦ by
    by_cases hyx : y = x <;> simp [hyx, hy]
  calc
    coveringNumber M A ≤ coveringNumber M (A.erase x ∪ {x}) := coveringNumber_mono hM hsub
    _ ≤ coveringNumber M (A.erase x) + coveringNumber M {x} :=
      coveringNumber_union_le hM (A.erase x) {x}
    _ = coveringNumber M (A.erase x) + 1 := by rw [coveringNumber_singleton hM x]

/-- Intermediate-value property for covering numbers: for every `l ≤ coveringNumber M A`, there
exists a subset `A₀ ⊆ A` with `coveringNumber M A₀ = l`. -/
theorem exists_subset_coveringNumber_eq [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A : Finset (∀ i, α i)) {l : ℕ}
    (hl : l ≤ coveringNumber M A) :
    ∃ A₀ ⊆ A, coveringNumber M A₀ = l := by
  classical
  induction A using Finset.induction_on generalizing l with
  | empty =>
    rw [coveringNumber_empty] at hl
    exact ⟨∅, Finset.Subset.rfl, by simp [Nat.le_zero.mp hl]⟩
  | @insert x s hxs ih =>
    by_cases hle : l ≤ coveringNumber M s
    · obtain ⟨A₀, hA₀s, hA₀⟩ := ih hle
      exact ⟨A₀, hA₀s.trans (Finset.subset_insert x s), hA₀⟩
    · have hstep : coveringNumber M (insert x s) ≤ coveringNumber M s + 1 := by
        simpa [Finset.erase_insert hxs] using coveringNumber_erase_add_one_ge hM (insert x s) x
      exact ⟨insert x s, Finset.Subset.rfl, by omega⟩

/-- For the singleton family `{∅}`, every box subspace is a singleton, so
`coveringNumber {∅} A = A.card`. -/
theorem coveringNumber_singleton_empty [Finite ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    (A : Finset (∀ i, α i)) :
    coveringNumber ({∅} : Finset (Finset ι)) A = A.card := by
  classical
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (α i)
  have hM : ({∅} : Finset (Finset ι)).Nonempty := Finset.singleton_nonempty ∅
  apply le_antisymm (coveringNumber_le_card hM A)
  obtain ⟨S, hS, hcov⟩ := hasCoveringNumberLe_coveringNumber hM A
  have hcard_S : ∀ r, (S r).card = 1 := fun r ↦ by
    obtain ⟨B, hBM, hBS⟩ := hS r
    rw [Finset.mem_singleton.mp hBM] at hBS
    simpa using hBS.card_eq
  have hsub : A ⊆ Finset.univ.biUnion S := fun x hx ↦
    let ⟨r, hr⟩ := hcov x hx; Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩
  calc
    A.card ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ r : Fin (coveringNumber ({∅} : Finset (Finset ι)) A), (S r).card :=
      Finset.card_biUnion_le
    _ = ∑ _r : Fin (coveringNumber ({∅} : Finset (Finset ι)) A), 1 :=
      Finset.sum_congr rfl fun r _ ↦ hcard_S r
    _ = coveringNumber ({∅} : Finset (Finset ι)) A := by simp

/-- If `Finset.univ ∈ M`, then every finite subset `A` has covering number at most `1`. -/
lemma coveringNumber_univ_mem_le_one [Fintype ι] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {M : Finset (Finset ι)} (huniv : (Finset.univ : Finset ι) ∈ M) (A : Finset (∀ i, α i)) :
    coveringNumber M A ≤ 1 := by
  let c₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  exact Nat.sInf_le ⟨fun _ ↦ boxSubspace Finset.univ c₀,
    fun _ ↦ isFamilySubspace_boxSubspace huniv c₀,
    fun _ _ ↦ ⟨0, mem_boxSubspace_iff.mpr fun i hi ↦ (hi (Finset.mem_univ i)).elim⟩⟩

end FamilyCovering

/-! ### Coordinate Restriction, Embedding, and Reindexing Invariance -/

section RestrictionAndReindexing

variable {ι : Type*} {α : ι → Type*}

private lemma coveringNumber_eq_of_hasCoveringNumberLe_iff
    {ι₁ ι₂ : Type*} {α₁ : ι₁ → Type*} {α₂ : ι₂ → Type*}
    {M₁ : Finset (Finset ι₁)} {M₂ : Finset (Finset ι₂)}
    {A₁ : Finset (∀ i, α₁ i)} {A₂ : Finset (∀ i, α₂ i)}
    (hiff : ∀ k, HasCoveringNumberLe M₁ A₁ k ↔ HasCoveringNumberLe M₂ A₂ k) :
    coveringNumber M₁ A₁ = coveringNumber M₂ A₂ := by
  simp only [coveringNumber_def]
  congr 1
  ext k
  exact hiff k

private lemma exists_mem_image_of_cov {γ δ : Type*} [DecidableEq δ] {k : ℕ}
    {A : Finset γ} {T : Fin k → Finset γ} (g : γ → δ)
    (hcov : ∀ x ∈ A, ∃ r, x ∈ T r) :
    ∀ y ∈ A.image g, ∃ r, y ∈ (T r).image g := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r, hr⟩ := hcov x hx
  exact ⟨r, Finset.mem_image.mpr ⟨x, hr, rfl⟩⟩

/-- Restriction of a finite subset $A \subseteq \prod_{i \in \iota} \alpha_i$ to the coordinate
box $\prod_{i \in \iota} X_i$. -/
noncomputable def boxRestrict (A : Finset (∀ i, α i)) (X : ∀ i, Finset (α i)) :
    Finset (∀ i, α i) :=
  @Finset.filter _ (fun x ↦ ∀ i, x i ∈ X i) (Classical.decPred _) A

/-- Definitional unfolding of `PaperLib.Combinatorics.boxRestrict`. -/
lemma boxRestrict_def (A : Finset (∀ i, α i)) (X : ∀ i, Finset (α i)) :
    boxRestrict A X =
      @Finset.filter _ (fun x ↦ ∀ i, x i ∈ X i) (Classical.decPred _) A := by rfl

@[grind =]
lemma mem_boxRestrict_iff {A : Finset (∀ i, α i)} {X : ∀ i, Finset (α i)} {x : ∀ i, α i} :
    x ∈ boxRestrict A X ↔ x ∈ A ∧ ∀ i, x i ∈ X i := by
  simp [boxRestrict_def]

/-- `boxRestrict A X` is a subset of `A`. -/
lemma boxRestrict_subset (A : Finset (∀ i, α i)) (X : ∀ i, Finset (α i)) :
    boxRestrict A X ⊆ A :=
  fun _ hx ↦ (mem_boxRestrict_iff.mp hx).1

/-- Monotonicity of `PaperLib.Combinatorics.boxRestrict` in the set `A`. -/
lemma boxRestrict_mono_left {A₁ A₂ : Finset (∀ i, α i)} (hA : A₁ ⊆ A₂)
    (X : ∀ i, Finset (α i)) :
    boxRestrict A₁ X ⊆ boxRestrict A₂ X := fun _ hx ↦
  let ⟨hxA, hxX⟩ := mem_boxRestrict_iff.mp hx; mem_boxRestrict_iff.mpr ⟨hA hxA, hxX⟩

/-- Monotonicity of `PaperLib.Combinatorics.boxRestrict` in the coordinate sets `X`. -/
lemma boxRestrict_mono_right (A : Finset (∀ i, α i)) {X₁ X₂ : ∀ i, Finset (α i)}
    (hX : ∀ i, X₁ i ⊆ X₂ i) :
    boxRestrict A X₁ ⊆ boxRestrict A X₂ := fun _ hx ↦
  let ⟨hxA, hxX⟩ := mem_boxRestrict_iff.mp hx; mem_boxRestrict_iff.mpr ⟨hxA, fun i ↦ hX i (hxX i)⟩

/-- If every point of `A` already lies in the coordinate box `X`, then `boxRestrict A X = A`. -/
lemma boxRestrict_eq_self_of_subset {A : Finset (∀ i, α i)} {X : ∀ i, Finset (α i)}
    (h : ∀ x ∈ A, ∀ i, x i ∈ X i) :
    boxRestrict A X = A := by
  ext x
  simp only [mem_boxRestrict_iff, and_iff_left_iff_imp]
  exact h x

/-- The subtype-valued restriction of $A \subseteq \prod_{i \in \iota} \alpha_i$ to the product of
subtypes $\prod_{i \in \iota} X_i$. -/
noncomputable def boxRestrictSubtype [Fintype ι] (A : Finset (∀ i, α i))
    (X : ∀ i, Finset (α i)) : Finset (∀ i, X i) := by
  classical
  exact Finset.univ.filter (fun x : ∀ i, X i ↦ (fun i ↦ (x i).val) ∈ A)

/-- Definitional unfolding of `PaperLib.Combinatorics.boxRestrictSubtype`. -/
lemma boxRestrictSubtype_def [Fintype ι] (A : Finset (∀ i, α i)) (X : ∀ i, Finset (α i)) :
    boxRestrictSubtype A X = by
      classical
      exact Finset.univ.filter (fun x : ∀ i, X i ↦ (fun i ↦ (x i).val) ∈ A) := by rfl

@[simp, grind =]
lemma mem_boxRestrictSubtype_iff [Fintype ι] {A : Finset (∀ i, α i)}
    {X : ∀ i, Finset (α i)} {x : ∀ i, X i} :
    x ∈ boxRestrictSubtype A X ↔ (fun i ↦ (x i).val) ∈ A := by
  classical
  simp [boxRestrictSubtype_def]

/-- `boxRestrictSubtype A X` and `boxRestrict A X` have the same cardinality. -/
lemma card_boxRestrictSubtype_eq_card_boxRestrict [Fintype ι] (A : Finset (∀ i, α i))
    (X : ∀ i, Finset (α i)) :
    (boxRestrictSubtype A X).card = (boxRestrict A X).card := by
  refine Finset.card_bij (fun x _ i ↦ (x i).val) ?_ ?_ ?_
  · intro x hx
    exact mem_boxRestrict_iff.mpr ⟨mem_boxRestrictSubtype_iff.mp hx, fun i ↦ (x i).property⟩
  · intro _ _ _ _ h
    ext i
    exact congr_fun h i
  · intro y hy
    obtain ⟨hyA, hyX⟩ := mem_boxRestrict_iff.mp hy
    exact ⟨fun i ↦ ⟨y i, hyX i⟩, mem_boxRestrictSubtype_iff.mpr hyA, rfl⟩

/-- Restricting to the product of coordinate subtypes `∀ i, X i` preserves the $M$-covering number
of `boxRestrict A X`. -/
theorem coveringNumber_boxRestrictSubtype_eq [Fintype ι] [∀ i, Finite (α i)]
    [∀ i, Nonempty (α i)] {M : Finset (Finset ι)} (_hM : M.Nonempty)
    (A : Finset (∀ i, α i)) (X : ∀ i, Finset (α i)) :
    coveringNumber M (boxRestrictSubtype A X) = coveringNumber M (boxRestrict A X) := by
  classical
  by_cases hX : ∀ i, (X i).Nonempty
  · have : ∀ i, Nonempty (X i) := fun i ↦ let ⟨a, ha⟩ := hX i; ⟨⟨a, ha⟩⟩
    apply coveringNumber_eq_of_hasCoveringNumberLe_iff
    intro k
    rw [hasCoveringNumberLe_iff_exists_coordConstant, hasCoveringNumberLe_iff_exists_coordConstant]
    constructor
    · rintro ⟨B, T, hBM, hconst, hcov⟩
      refine ⟨B, fun r ↦ (T r).image (fun x i ↦ (x i).val), hBM, fun r x hx y hy i hi ↦ ?_, ?_⟩
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        exact congr_arg Subtype.val (hconst r x' hx' y' hy' i hi)
      · intro x hx
        obtain ⟨hxA, hxX⟩ := mem_boxRestrict_iff.mp hx
        obtain ⟨r, hr⟩ := hcov (fun i ↦ ⟨x i, hxX i⟩) (mem_boxRestrictSubtype_iff.mpr hxA)
        exact ⟨r, Finset.mem_image.mpr ⟨fun i ↦ ⟨x i, hxX i⟩, hr, rfl⟩⟩
    · rintro ⟨B, T, hBM, hconst, hcov⟩
      refine ⟨B, fun r ↦ boxRestrictSubtype (T r) X, hBM,
        fun r x hx y hy i hi ↦ Subtype.ext ?_, ?_⟩
      · exact hconst r (fun j ↦ (x j).val) (mem_boxRestrictSubtype_iff.mp hx)
          (fun j ↦ (y j).val) (mem_boxRestrictSubtype_iff.mp hy) i hi
      · intro x hx
        obtain ⟨r, hr⟩ := hcov (fun i ↦ (x i).val)
          (mem_boxRestrict_iff.mpr ⟨mem_boxRestrictSubtype_iff.mp hx, fun i ↦ (x i).property⟩)
        exact ⟨r, mem_boxRestrictSubtype_iff.mpr hr⟩
  · push Not at hX
    obtain ⟨i₀, hi₀⟩ := hX
    have hi₀' : ∀ a, a ∉ X i₀ := fun a ha ↦ by simp [hi₀] at ha
    have hsub : boxRestrictSubtype A X = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hi₀' (x i₀).val (x i₀).property
    have hres : boxRestrict A X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ hi₀' (x i₀) ((mem_boxRestrict_iff.mp hx).2 i₀)
    rw [hsub, hres, coveringNumber_empty, coveringNumber_empty]

/-- Coordinatewise injective embeddings preserve the $M$-covering number. -/
theorem coveringNumber_image_coordEmb {β : ι → Type*} [Finite ι]
    [∀ i, Finite (α i)] [∀ i, Finite (β i)] [∀ i, Nonempty (α i)] [∀ i, Nonempty (β i)]
    [DecidableEq (∀ i, β i)] {M : Finset (Finset ι)} (_hM : M.Nonempty)
    (f : ∀ i, α i ↪ β i) (A : Finset (∀ i, α i)) :
    coveringNumber M (A.image fun x i ↦ f i (x i)) = coveringNumber M A := by
  classical
  apply coveringNumber_eq_of_hasCoveringNumberLe_iff
  intro k
  rw [hasCoveringNumberLe_iff_exists_coordConstant, hasCoveringNumberLe_iff_exists_coordConstant]
  constructor
  · rintro ⟨B, T, hBM, hconst, hcov⟩
    refine ⟨B, fun r ↦ A.filter (fun x ↦ (fun i ↦ f i (x i)) ∈ T r), hBM, ?_, ?_⟩
    · intro r x hx y hy i hi
      exact (f i).injective
        (hconst r _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 i hi)
    · intro x hx
      obtain ⟨r, hr⟩ := hcov (fun i ↦ f i (x i)) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      exact ⟨r, Finset.mem_filter.mpr ⟨hx, hr⟩⟩
  · rintro ⟨B, T, hBM, hconst, hcov⟩
    refine ⟨B, fun r ↦ (T r).image (fun x i ↦ f i (x i)), hBM, fun r x hx y hy i hi ↦ ?_,
      exists_mem_image_of_cov (fun x i ↦ f i (x i)) hcov⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact congr_arg (f i) (hconst r x' hx' y' hy' i hi)

/-- Reindexing coordinates by a bijection `σ : ι' ≃ ι` preserves the covering number. -/
theorem coveringNumber_reindex {ι' : Type*} [Finite ι] [Finite ι'] [DecidableEq ι']
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] (σ : ι' ≃ ι) [DecidableEq (∀ j : ι', α (σ j))]
    {M : Finset (Finset ι)} (_hM : M.Nonempty) (A : Finset (∀ i, α i)) :
    coveringNumber (M.image fun B ↦ B.map σ.symm.toEmbedding) (A.image fun x j ↦ x (σ j)) =
      coveringNumber M A := by
  classical
  apply coveringNumber_eq_of_hasCoveringNumberLe_iff
  intro k
  rw [hasCoveringNumberLe_iff_exists_coordConstant, hasCoveringNumberLe_iff_exists_coordConstant]
  constructor
  · rintro ⟨B', T', hBM', hconst', hcov'⟩
    choose B hBM hBeq using fun r ↦ Finset.mem_image.mp (hBM' r)
    refine ⟨B, fun r ↦ (T' r).image (fun y i ↦ cast (by rw [σ.apply_symm_apply]) (y (σ.symm i))),
      hBM, fun r x hx y hy i hi ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      have hi' : σ.symm i ∉ B' r := by
        rw [← hBeq r, Finset.mem_map]
        rintro ⟨i', hi'B, heq⟩
        exact hi (σ.symm.injective heq ▸ hi'B)
      exact congr_arg (cast (by rw [σ.apply_symm_apply]))
        (hconst' r x' hx' y' hy' (σ.symm i) hi')
    · obtain ⟨r, hr⟩ := hcov' (fun j ↦ x (σ j)) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      refine ⟨r, Finset.mem_image.mpr ⟨fun j ↦ x (σ j), hr, funext fun i ↦ ?_⟩⟩
      exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq x (σ.apply_symm_apply i)))
  · rintro ⟨B, T, hBM, hconst, hcov⟩
    refine ⟨fun r ↦ (B r).map σ.symm.toEmbedding,
      fun r ↦ (T r).image (fun x j ↦ x (σ j)),
      fun r ↦ Finset.mem_image.mpr ⟨B r, hBM r, rfl⟩, fun r x hx y hy j hj ↦ ?_,
      exists_mem_image_of_cov (fun x j ↦ x (σ j)) hcov⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hconst r x' hx' y' hy' (σ j)
      (fun hmem ↦ hj (Finset.mem_map.mpr ⟨σ j, hmem, σ.symm_apply_apply j⟩))

/-- Restricting a set `E ⊆ boxSubspace C c` and a family `M_C` of subsets of `C` to the free
coordinates `C` (reindexed by `σ : ι' ≃ {i // i ∈ C}`) preserves the covering number. -/
theorem coveringNumber_subset_boxSubspace_reindex {ι' : Type*} [Finite ι] [Fintype ι']
    [DecidableEq ι'] [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {C : Finset ι} {c : ∀ i, α i} {E : Finset (∀ i, α i)}
    (hE : E ⊆ boxSubspace C c) (σ : ι' ≃ {i // i ∈ C})
    [DecidableEq (∀ j : ι', α (σ j).val)]
    {M_C : Finset (Finset ι)} (_hM : M_C.Nonempty) (_hMC : ∀ B ∈ M_C, B ⊆ C) :
    coveringNumber (M_C.image fun B ↦ @Finset.filter _ (fun j : ι' ↦ (σ j).val ∈ B)
        (Classical.decPred _) Finset.univ)
      (E.image fun x j ↦ x (σ j).val) = coveringNumber M_C E := by
  classical
  let lift : (∀ j : ι', α (σ j).val) → (∀ i, α i) := fun y i ↦
    if hi : i ∈ C then
      cast (by rw [congr_arg Subtype.val (σ.apply_symm_apply ⟨i, hi⟩)]) (y (σ.symm ⟨i, hi⟩))
    else c i
  have hlift_proj : ∀ x ∈ E, lift (fun j ↦ x (σ j).val) = x := fun x hx ↦ funext fun i ↦ by
    by_cases hi : i ∈ C
    · simp only [lift, hi, ↓reduceDIte]
      exact eq_of_heq
        ((cast_heq _ _).trans (by rw [congr_arg Subtype.val (σ.apply_symm_apply ⟨i, hi⟩)]))
    · simp only [lift, hi, ↓reduceDIte]
      exact (mem_boxSubspace_iff.mp (hE hx) i hi).symm
  apply coveringNumber_eq_of_hasCoveringNumberLe_iff
  intro k
  rw [hasCoveringNumberLe_iff_exists_coordConstant, hasCoveringNumberLe_iff_exists_coordConstant]
  constructor
  · rintro ⟨B', T', hBM', hconst', hcov'⟩
    choose B hBM hBeq using fun r ↦ Finset.mem_image.mp (hBM' r)
    refine ⟨B, fun r ↦ (T' r).image lift, hBM, fun r x hx y hy i hi ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      by_cases hiC : i ∈ C
      · simp only [lift, hiC, ↓reduceDIte]
        have hj : σ.symm ⟨i, hiC⟩ ∉ B' r := by
          rw [← hBeq r]
          intro hmem
          have hmem' : (σ (σ.symm ⟨i, hiC⟩)).val ∈ B r := by simpa using hmem
          have hval : (σ (σ.symm ⟨i, hiC⟩)).val = i :=
            congr_arg Subtype.val (σ.apply_symm_apply ⟨i, hiC⟩)
          exact hi (hval ▸ hmem')
        exact congr_arg (cast (by rw [congr_arg Subtype.val (σ.apply_symm_apply ⟨i, hiC⟩)]))
          (hconst' r x' hx' y' hy' (σ.symm ⟨i, hiC⟩) hj)
      · simp [lift, hiC]
    · obtain ⟨r, hr⟩ := hcov' (fun j ↦ x (σ j).val) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      exact ⟨r, Finset.mem_image.mpr ⟨fun j ↦ x (σ j).val, hr, hlift_proj x hx⟩⟩
  · rintro ⟨B, T, hBM, hconst, hcov⟩
    refine ⟨fun r ↦ @Finset.filter _ (fun j : ι' ↦ (σ j).val ∈ B r)
        (Classical.decPred _) Finset.univ,
      fun r ↦ (T r).image (fun x j ↦ x (σ j).val),
      fun r ↦ Finset.mem_image.mpr ⟨B r, hBM r, rfl⟩, fun r x hx y hy j hj ↦ ?_,
      exists_mem_image_of_cov (fun x j ↦ x (σ j).val) hcov⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hconst r x' hx' y' hy' (σ j).val fun hmem ↦ by
      apply hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem

end RestrictionAndReindexing

/-! ### Slice Family and Slice Covering Number -/

section SliceCovering

variable {ι : Type*} {α : ι → Type*}

/-- The codimension-$1$ **slice family** on a finite index set $\iota$, consisting of all
complemented singletons $\iota \setminus \{j\}$ for $j \in \iota$. -/
def sliceFamily (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  Finset.univ.image fun j : ι ↦ ({j} : Finset ι)ᶜ

/-- Definitional unfolding of `PaperLib.Combinatorics.sliceFamily`. -/
lemma sliceFamily_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    sliceFamily ι = Finset.univ.image fun j : ι ↦ ({j} : Finset ι)ᶜ := by rfl

@[grind =]
lemma mem_sliceFamily_iff [Fintype ι] [DecidableEq ι] {B : Finset ι} :
    B ∈ sliceFamily ι ↔ ∃ j : ι, ({j} : Finset ι)ᶜ = B := by
  simp [sliceFamily_def]

/-- The cardinality of `PaperLib.Combinatorics.sliceFamily ι` equals `Fintype.card ι`. -/
lemma card_sliceFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (sliceFamily ι).card = Fintype.card ι := by
  rw [sliceFamily_def, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · exact fun _ _ h ↦ Finset.singleton_injective (compl_injective h)

/-- When `ι` is nonempty, `PaperLib.Combinatorics.sliceFamily ι` is nonempty. -/
lemma sliceFamily_nonempty (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (sliceFamily ι).Nonempty :=
  let ⟨j⟩ := ‹Nonempty ι›; ⟨({j} : Finset ι)ᶜ, mem_sliceFamily_iff.mpr ⟨j, rfl⟩⟩

/-- `Finset.univ` is never a member of `PaperLib.Combinatorics.sliceFamily ι`. -/
lemma univ_notMem_sliceFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Finset.univ : Finset ι) ∉ sliceFamily ι := by
  rw [mem_sliceFamily_iff]
  rintro ⟨j, hj⟩
  have hmem : j ∈ (Finset.univ : Finset ι) := Finset.mem_univ j
  rw [← hj, Finset.mem_compl, Finset.mem_singleton] at hmem
  exact hmem rfl

/-- The **slice covering number** of a finite subset $A \subseteq \prod_{i \in \iota} \alpha_i$,
defined as its covering number with respect to `PaperLib.Combinatorics.sliceFamily ι`. -/
noncomputable def sliceCoveringNumber [Fintype ι] [DecidableEq ι] (A : Finset (∀ i, α i)) : ℕ :=
  coveringNumber (sliceFamily ι) A

/-- Definitional unfolding of `PaperLib.Combinatorics.sliceCoveringNumber`. -/
lemma sliceCoveringNumber_def [Fintype ι] [DecidableEq ι] (A : Finset (∀ i, α i)) :
    sliceCoveringNumber A = coveringNumber (sliceFamily ι) A := by rfl

/-- A set `A` can be covered by `k` codimension-$1$ slices if and only if there exist coordinates
`f : Fin k → ι` and values `a : ∀ r, α (f r)` such that every `x ∈ A` satisfies `x (f r) = a r`
for some `r`. -/
theorem hasSliceCoveringLe_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] (A : Finset (∀ i, α i)) (k : ℕ) :
    HasCoveringNumberLe (sliceFamily ι) A k ↔
      ∃ (f : Fin k → ι) (a : ∀ r, α (f r)), ∀ x ∈ A, ∃ r, x (f r) = a r := by
  constructor
  · rintro ⟨S, hS, hcov⟩
    have hS' : ∀ r, ∃ j : ι, ∃ c : ∀ i, α i, S r = boxSubspace ({j} : Finset ι)ᶜ c := fun r ↦ by
      obtain ⟨B, hBM, hBS⟩ := hS r
      obtain ⟨j, rfl⟩ := mem_sliceFamily_iff.mp hBM
      obtain ⟨c, hc⟩ := isBoxSubspace_iff_exists_eq_boxSubspace.mp hBS
      exact ⟨j, c, hc⟩
    choose f c hSc using hS'
    refine ⟨f, fun r ↦ c r (f r), fun x hx ↦ ?_⟩
    obtain ⟨r, hr⟩ := hcov x hx
    rw [hSc r, mem_boxSubspace_iff] at hr
    exact ⟨r, hr (f r) (by simp)⟩
  · rintro ⟨f, a, hcov⟩
    let c₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
    let c : Fin k → ∀ i, α i := fun r ↦ Function.update c₀ (f r) (a r)
    refine ⟨fun r ↦ boxSubspace ({f r} : Finset ι)ᶜ (c r),
      fun r ↦ isFamilySubspace_boxSubspace (mem_sliceFamily_iff.mpr ⟨f r, rfl⟩) (c r),
      fun x hx ↦ ?_⟩
    obtain ⟨r, hr⟩ := hcov x hx
    refine ⟨r, mem_boxSubspace_iff.mpr fun i hi ↦ ?_⟩
    have hif : i = f r := by simpa [Finset.mem_compl, Finset.mem_singleton] using hi
    subst hif
    simpa [c] using hr

/-- Upper-bound characterization of `PaperLib.Combinatorics.sliceCoveringNumber`. -/
lemma sliceCoveringNumber_le_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] {A : Finset (∀ i, α i)} {k : ℕ} :
    sliceCoveringNumber A ≤ k ↔
      ∃ (f : Fin k → ι) (a : ∀ r, α (f r)), ∀ x ∈ A, ∃ r, x (f r) = a r := by
  rw [sliceCoveringNumber_def, coveringNumber_le_iff (sliceFamily_nonempty ι),
    hasSliceCoveringLe_iff]

/-- Lower-bound characterization of `PaperLib.Combinatorics.sliceCoveringNumber`. -/
lemma le_sliceCoveringNumber_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] {A : Finset (∀ i, α i)} {k : ℕ} :
    k ≤ sliceCoveringNumber A ↔
      ∀ m, (∃ (f : Fin m → ι) (a : ∀ r, α (f r)), ∀ x ∈ A, ∃ r, x (f r) = a r) → k ≤ m := by
  rw [sliceCoveringNumber_def, le_coveringNumber_iff (sliceFamily_nonempty ι)]
  refine forall_congr' fun m ↦ ?_
  rw [hasSliceCoveringLe_iff]

@[simp]
lemma sliceCoveringNumber_empty [Fintype ι] [DecidableEq ι] :
    sliceCoveringNumber (ι := ι) (α := α) ∅ = 0 :=
  coveringNumber_empty (sliceFamily ι)

/-- Monotonicity of `PaperLib.Combinatorics.sliceCoveringNumber` in the covered set `A`. -/
lemma sliceCoveringNumber_mono [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [∀ i, Finite (α i)] {A₁ A₂ : Finset (∀ i, α i)} (hA : A₁ ⊆ A₂) :
    sliceCoveringNumber A₁ ≤ sliceCoveringNumber A₂ :=
  coveringNumber_mono (sliceFamily_nonempty ι) hA

/-- The slice covering number of the full cube `(ι → Fin n)` for nonempty `ι` and `0 < n` equals
`n`. -/
theorem sliceCoveringNumber_univ_const [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) :
    sliceCoveringNumber (Finset.univ : Finset (ι → Fin n)) = n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_antisymm
  · rw [sliceCoveringNumber_le_iff]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨fun _ ↦ i₀, fun r ↦ r, fun x _ ↦ ⟨x i₀, rfl⟩⟩
  · rw [le_sliceCoveringNumber_iff]
    intro m ⟨f, a, hcov⟩
    by_contra hlt
    have hm : m < n := Nat.lt_of_not_ge hlt
    have hex : ∀ i : ι, ∃ v : Fin n, ∀ r : Fin m, f r = i → a r ≠ v := fun i ↦ by
      let used : Finset (Fin n) := Finset.univ.image a
      have hcard : used.card < (Finset.univ : Finset (Fin n)).card :=
        calc
          used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := by simp
          _ < n := hm
          _ = (Finset.univ : Finset (Fin n)).card := by simp
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨v, fun r _ hEq ↦ hv (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hEq⟩)⟩
    choose x hx using hex
    obtain ⟨r, hr⟩ := hcov x (Finset.mem_univ x)
    exact hx (f r) r rfl hr.symm

end SliceCovering

/-! ### Concrete Witnesses on `Fin 2 → Fin 2` -/

section Witnesses

/-- Positive witness: on `Fin 2 → Fin 2`, the horizontal line `boxSubspace {0} (fun _ ↦ 0)` has
slice covering number `1`. -/
theorem sliceCoveringNumber_horizontalLine_fin_two :
    sliceCoveringNumber (boxSubspace ({0} : Finset (Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))) = 1 := by
  apply le_antisymm
  · rw [sliceCoveringNumber_le_iff]
    exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ hx ↦ ⟨0, mem_boxSubspace_iff.mp hx 1 (by decide)⟩⟩
  · by_contra hlt
    have h0 : sliceCoveringNumber
        (boxSubspace ({0} : Finset (Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))) = 0 := by omega
    rw [sliceCoveringNumber_def, coveringNumber_eq_zero_iff (sliceFamily_nonempty (Fin 2))] at h0
    exact (boxSubspace_nonempty _ _).ne_empty h0

/-- Negative witness: on `Fin 2 → Fin 2`, the diagonal `{(0, 0), (1, 1)}` cannot be covered by
`1` codimension-$1$ slice. -/
theorem not_hasCoveringNumberLe_sliceFamily_diagonal_fin_two_one :
    ¬ HasCoveringNumberLe (sliceFamily (Fin 2))
      ({(fun _ : Fin 2 ↦ (0 : Fin 2)), (fun _ : Fin 2 ↦ (1 : Fin 2))} : Finset (Fin 2 → Fin 2))
      1 := by
  rw [hasSliceCoveringLe_iff]
  rintro ⟨f, a, hcov⟩
  obtain ⟨r₀, hr₀⟩ := hcov (fun _ ↦ 0) (by simp)
  obtain ⟨r₁, hr₁⟩ := hcov (fun _ ↦ 1) (by simp)
  rw [← Subsingleton.elim r₀ r₁] at hr₁
  exact Fin.zero_ne_one (hr₀.trans hr₁.symm)

/-- Positive witness: on `Fin 2 → Fin 2`, the diagonal `{(0, 0), (1, 1)}` has slice covering
number `2`. -/
theorem sliceCoveringNumber_diagonal_fin_two :
    sliceCoveringNumber
      ({(fun _ : Fin 2 ↦ (0 : Fin 2)), (fun _ : Fin 2 ↦ (1 : Fin 2))} : Finset (Fin 2 → Fin 2)) =
      2 := by
  apply le_antisymm
  · rw [sliceCoveringNumber_le_iff]
    refine ⟨fun _ ↦ 0, fun r ↦ r, fun x hx ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · by_contra hlt
    have hle1 : sliceCoveringNumber
        ({(fun _ : Fin 2 ↦ (0 : Fin 2)), (fun _ : Fin 2 ↦ (1 : Fin 2))} : Finset (Fin 2 → Fin 2)) ≤
        1 := by omega
    rw [sliceCoveringNumber_def, coveringNumber_le_iff (sliceFamily_nonempty (Fin 2))] at hle1
    exact not_hasCoveringNumberLe_sliceFamily_diagonal_fin_two_one hle1

end Witnesses

end PaperLib.Combinatorics

