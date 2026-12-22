module

public import PaperLib.Order.Frame.SmallJoinFrame.Basic
public import Mathlib.Logic.Small.Basic

import Mathlib.Data.List.Basic
import Mathlib.Logic.Small.List
import Mathlib.Order.Directed

/-!
# Bases, Directed Families, Way-Below, Well-Inside, Spectral and Stone Small-Join Frames

Predicative small bases (`PaperLib.Order.SmallBasis`, `PaperLib.Order.SmallIntensionalBasis`),
directed `Type w` families (`PaperLib.Order.IsSmallDirected`), directification over `List I`,
extensionalization via image factorization, the way-below (`PaperLib.Order.SmallWayBelow`) and
well-inside (`PaperLib.Order.SmallWellInside`) relations, compact opens
(`PaperLib.Order.IsSmallCompact`), clopens (`PaperLib.Order.IsSmallClopen`), and predicative
spectral (`PaperLib.Order.IsSmallSpectral`) and Stone (`PaperLib.Order.IsSmallStone`) small-join
frames.

## Main definitions

* `PaperLib.Order.IsSmallDirected`: `Nonempty I ∧ Directed (· ≤ ·) f` for `Type w`-indexed
  families.
* `PaperLib.Order.listSup`: finite-join lift `List.foldr (· ⊔ ·) ⊥` over lists in `I`.
* `PaperLib.Order.SmallIntensionalBasis`, `PaperLib.Order.SmallBasis`: specified small bases
  covering every element by a directed subfamily
  (`PaperLib.Order.SmallIntensionalBasis.toSmallBasis`,
  `PaperLib.Order.SmallIntensionalBasis.ofUndirected`).
* `PaperLib.Order.SmallWayBelow`, `PaperLib.Order.IsSmallCompact`,
  `PaperLib.Order.IsSmallCompactFrame`: predicative way-below relation `u ≪_w v` over
  `Type w`-indexed directed families, compact elements, and compact frames.
* `PaperLib.Order.SmallWellInside`, `PaperLib.Order.IsSmallClopen`: complementation-witnessed
  `u ≺ v` and clopen elements.
* `PaperLib.Order.IsSmallSpectral`, `PaperLib.Order.IsSmallStone`: predicative spectral and Stone
  conditions requiring `Small.{w}` on compact opens and clopens.

## Main results

* `PaperLib.Order.famSup_listSup_eq`: directification of an arbitrary `Type w`-indexed family via
  `listSup`.
* `PaperLib.Order.SmallWellInside.smallWayBelow`,
  `PaperLib.Order.IsSmallStone.smallWayBelow_implies_wellInside`,
  `PaperLib.Order.IsSmallStone.isSmallCompact_iff_isSmallClopen`,
  `PaperLib.Order.IsSmallStone.toIsSmallSpectral`: compact-clopen duality in compact and Stone
  small-join frames.
* `PaperLib.Order.IsSmallSpectral.le_iff_forall_compact`,
  `PaperLib.Order.SmallIntensionalBasis.exists_eq_of_isSmallCompact`,
  `PaperLib.Order.IsSmallSpectral.toSmallBasis`: order determination and canonical extensional
  small basis of compact opens in spectral small-join frames.

## References

* G. Sambin, *Some points in formal topology*, Theoretical Computer Science **305** (2003),
  347–408, DOI `10.1016/s0304-3975(02)00704-1`.
* J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), DOI `10.1007/978-3-0348-0154-6`, ISBN `978-3-0348-0153-9`.
* P. T. Johnstone, *Stone Spaces*, Cambridge University Press (1982), ISBN `0-521-23893-5`.
* Igor Arrieta, Martín Hötzel Escardó, Ayberk Tosun, *The Patch Topology in Univalent
  Foundations*, arXiv:2402.03134 (2024) (source licensed under CC BY 4.0).
-/

public section

universe v v' w

namespace PaperLib

namespace Order

section DirectedAndBasis

/-- A `Type w`-indexed family `f : I → P` is small-directed if `I` is nonempty and every pair of
indices has an upper bound in `f`. -/
@[expose]
def IsSmallDirected {P : Type v} [Preorder P] {I : Type w} (f : I → P) : Prop :=
  Nonempty I ∧ Directed (· ≤ ·) f

/-- Unfolding formula for `PaperLib.Order.IsSmallDirected`. -/
lemma isSmallDirected_def {P : Type v} [Preorder P] {I : Type w} (f : I → P) :
    IsSmallDirected f = (Nonempty I ∧ Directed (· ≤ ·) f) :=
  rfl

@[grind =]
lemma isSmallDirected_iff {P : Type v} [Preorder P] {I : Type w} {f : I → P} :
    IsSmallDirected f ↔ Nonempty I ∧ Directed (· ≤ ·) f :=
  Iff.rfl

/-- Constant families over a nonempty index type are small-directed. -/
lemma isSmallDirected_const {P : Type v} [Preorder P] (I : Type w) [Nonempty I] (a : P) :
    IsSmallDirected (fun _ : I ↦ a) :=
  ⟨inferInstance, fun i _ ↦ ⟨i, le_rfl, le_rfl⟩⟩

/-- Singleton family over `PUnit` is small-directed. -/
lemma isSmallDirected_punit {P : Type v} [Preorder P] (a : P) :
    IsSmallDirected (fun _ : PUnit.{w + 1} ↦ a) :=
  isSmallDirected_const PUnit.{w + 1} a

/-- Monotonic maps preserve `PaperLib.Order.IsSmallDirected`. -/
lemma IsSmallDirected.comp_mono {P : Type v} {Q : Type*} [Preorder P] [Preorder Q]
    {I : Type w} {f : I → P} (hf : IsSmallDirected f) {g : P → Q} (hg : Monotone g) :
    IsSmallDirected (g ∘ f) :=
  ⟨hf.1, hf.2.mono_comp (· ≤ ·) fun _ _ h ↦ hg h⟩

/-- Reindexing a small-directed family along a surjective map stays small-directed. -/
lemma IsSmallDirected.comp_surjective {P : Type v} [Preorder P] {I J : Type w} {f : I → P}
    (hf : IsSmallDirected f) {g : J → I} (hg : Function.Surjective g) :
    IsSmallDirected (f ∘ g) := by
  obtain ⟨i₀⟩ := hf.1
  obtain ⟨j₀, _⟩ := hg i₀
  exact ⟨⟨j₀⟩, hf.2.comp_of_surjective hg⟩

/-- Equivalence invariance of `PaperLib.Order.IsSmallDirected`. -/
lemma isSmallDirected_equiv {P : Type v} [Preorder P] {I J : Type w} (e : J ≃ I) (f : I → P) :
    IsSmallDirected (f ∘ e) ↔ IsSmallDirected f :=
  ⟨fun ⟨hJ, hdir⟩ ↦ ⟨hJ.map e, fun i₁ i₂ ↦ by
    obtain ⟨j, hj₁, hj₂⟩ := hdir (e.symm i₁) (e.symm i₂)
    exact ⟨e j, by simpa using hj₁, by simpa using hj₂⟩⟩,
   fun hf ↦ hf.comp_surjective e.surjective⟩

/-- Product indexing of two small-directed families in a `SemilatticeInf` is small-directed. -/
lemma IsSmallDirected.prod_inf {L : Type v} [SemilatticeInf L] {I J : Type w}
    {f : I → L} {g : J → L} (hf : IsSmallDirected f) (hg : IsSmallDirected g) :
    IsSmallDirected (fun p : I × J ↦ f p.1 ⊓ g p.2) := by
  obtain ⟨⟨i₀⟩, hfi⟩ := hf
  obtain ⟨⟨j₀⟩, hgj⟩ := hg
  refine ⟨⟨(i₀, j₀)⟩, fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩
  obtain ⟨i, hi₁, hi₂⟩ := hfi i₁ i₂
  obtain ⟨j, hj₁, hj₂⟩ := hgj j₁ j₂
  exact ⟨(i, j), inf_le_inf hi₁ hj₁, inf_le_inf hi₂ hj₂⟩

/-- In a `SemilatticeSup`, the finite-join lift `List.foldr (· ⊔ ·) ⊥` over lists in `I`. -/
@[expose]
def listSup {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w} (b : I → L) : List I → L
  | [] => ⊥
  | i :: s => b i ⊔ listSup b s

@[simp]
lemma listSup_nil {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w} (b : I → L) :
    listSup b [] = ⊥ :=
  rfl

@[simp]
lemma listSup_cons {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w} (b : I → L)
    (i : I) (s : List I) : listSup b (i :: s) = b i ⊔ listSup b s :=
  rfl

/-- Concatenating lists takes `listSup` to binary join. -/
@[simp]
lemma listSup_append {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w} (b : I → L)
    (s t : List I) : listSup b (s ++ t) = listSup b s ⊔ listSup b t := by
  induction s with
  | nil => simp
  | cons i s ih => simp [ih, sup_assoc]

/-- Every list entry lies below `listSup`. -/
lemma le_listSup {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w} (b : I → L)
    {i : I} {s : List I} (hi : i ∈ s) : b i ≤ listSup b s := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact le_sup_left
    · exact (ih hmem).trans le_sup_right

/-- Upper-bound universal property of `listSup`. -/
lemma listSup_le {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w} (b : I → L)
    {s : List I} {a : L} (h : ∀ i ∈ s, b i ≤ a) : listSup b s ≤ a := by
  induction s with
  | nil => exact bot_le
  | cons j s ih =>
    exact sup_le (h j (List.mem_cons_self ..)) (ih fun i hi ↦ h i (List.mem_cons_of_mem j hi))

/-- `listSup` over `List I` is small-directed under `⊔`. -/
lemma isSmallDirected_listSup {L : Type v} [SemilatticeSup L] [OrderBot L] {I : Type w}
    (b : I → L) : IsSmallDirected (listSup b) :=
  ⟨⟨[]⟩, fun s t ↦ ⟨s ++ t, by simp, by simp⟩⟩

/-- Directification of an arbitrary covering family `{f j | j : J}` via `listSup` on `List J`. -/
theorem famSup_listSup_eq {L : Type v} [SmallJoinFrame.{v, w} L] {J : Type w} (f : J → L) :
    famSup (listSup f) = famSup f := by
  refine le_antisymm ?_ ?_
  · refine SmallJoinFrame.famSup_le _ fun s ↦ listSup_le f fun j _ ↦ ?_
    exact SmallJoinFrame.le_famSup f j
  · refine SmallJoinFrame.famSup_le _ fun j ↦ ?_
    have hj : f j ≤ listSup f [j] := by simp
    exact hj.trans (SmallJoinFrame.le_famSup (listSup f) [j])

/-- `Set.range` of any `Type w`-indexed family is `Type w`-small. -/
theorem small_range_of_small_index {A : Type v} {I : Type w} (f : I → A) :
    Small.{w} (Set.range f) :=
  small_of_surjective Set.rangeFactorization_surjective

/-- An intensional `Type w`-small basis for a `SmallJoinFrame.{v, w} L`: a `Type w`-indexed family
`elem : index → L` such that every `a : L` equals the join of a specified `Type w`-indexed
small-directed subfamily. -/
structure SmallIntensionalBasis (L : Type v) [SmallJoinFrame.{v, w} L] : Type (max v (w + 1)) where
  /-- Index type in universe `Type w`. -/
  index : Type w
  /-- Basis map from `index` into `L`. -/
  elem : index → L
  /-- Covering index type for each element `a : L`. -/
  coverIndex : L → Type w
  /-- Covering map into `index` for each `a : L`. -/
  coverMap : (a : L) → coverIndex a → index
  /-- Directedness of each covering family. -/
  cover_directed : ∀ a : L, IsSmallDirected (fun j ↦ elem (coverMap a j))
  /-- Exact join representation of each `a : L`. -/
  cover_eq : ∀ a : L, a = famSup (fun j ↦ elem (coverMap a j))

/-- An extensional `Type w`-small basis for `L`: a `SmallIntensionalBasis` whose underlying map
`elem : index → L` is an embedding (`Function.Injective`). -/
structure SmallBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    SmallIntensionalBasis.{v, w} L where
  /-- Extensionality (embedding / injectivity) of `elem`. -/
  embedding : IsEmbedding elem

/-- Extensionalize an intensional basis by passing to `Shrink.{w} (Set.range B.elem)`. -/
@[expose]
noncomputable def SmallIntensionalBasis.toSmallBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : SmallIntensionalBasis.{v, w} L) : SmallBasis.{v, w} L :=
  let img := Set.range B.elem
  have : Small.{w} img := small_range_of_small_index B.elem
  let e : Shrink.{w} img ≃ img := (equivShrink img).symm
  { index := Shrink.{w} img
    elem := fun x ↦ (e x).val
    coverIndex := B.coverIndex
    coverMap := fun a j ↦ e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩
    cover_directed := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).val) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j
        simp
      rw [h]
      exact B.cover_directed a
    cover_eq := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).val) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j
        simp
      rw [h]
      exact B.cover_eq a
    embedding := isEmbedding_iff_injective.mpr fun x₁ x₂ hx ↦
      e.injective (Subtype.ext hx) }

/-- Directify any family `elem : index → L` whose elements cover every `a : L` via undirected
`Type w` families into a `SmallIntensionalBasis.{v, w} L` indexed by `List index`. -/
@[expose]
def SmallIntensionalBasis.ofUndirected {L : Type v} [SmallJoinFrame.{v, w} L]
    (index : Type w) (elem : index → L)
    (coverIndex : L → Type w)
    (coverMap : (a : L) → coverIndex a → index)
    (cover_eq : ∀ a : L, a = famSup (fun j ↦ elem (coverMap a j))) :
    SmallIntensionalBasis.{v, w} L where
  index := List index
  elem := listSup elem
  coverIndex a := List (coverIndex a)
  coverMap a js := js.map (coverMap a)
  cover_directed a := by
    have heq : (fun js : List (coverIndex a) ↦ listSup elem (js.map (coverMap a))) =
        listSup (fun j ↦ elem (coverMap a j)) := by
      ext js
      induction js with
      | nil => rfl
      | cons j js ih => simp [ih]
    rw [heq]
    exact isSmallDirected_listSup (fun j ↦ elem (coverMap a j))
  cover_eq a := by
    have heq : (fun js : List (coverIndex a) ↦ listSup elem (js.map (coverMap a))) =
        listSup (fun j ↦ elem (coverMap a j)) := by
      ext js
      induction js with
      | nil => rfl
      | cons j js ih => simp [ih]
    rw [heq, famSup_listSup_eq]
    exact cover_eq a

end DirectedAndBasis

section WayBelowAndWellInside

variable {L : Type v}

section WayBelow

variable [SmallJoinFrame.{v, w} L]

/-- In a `SmallJoinFrame.{v, w} L`, `u` is *small way below* `v` (`SmallWayBelow.{v, w} u v`)
if for every small-directed `Type w`-indexed family `f : I → L` with `v ≤ famSup f`, there is an
index `i : I` with `u ≤ f i`. -/
@[expose]
def SmallWayBelow (u v : L) : Prop :=
  ∀ ⦃I : Type w⦄ (f : I → L), IsSmallDirected f → v ≤ famSup f → ∃ i : I, u ≤ f i

/-- Definitional formula for `PaperLib.Order.SmallWayBelow`. -/
lemma smallWayBelow_def (u v : L) :
    SmallWayBelow.{v, w} u v =
      (∀ ⦃I : Type w⦄ (f : I → L), IsSmallDirected f → v ≤ famSup f → ∃ i : I, u ≤ f i) :=
  rfl

@[grind =]
lemma smallWayBelow_iff {u v : L} :
    SmallWayBelow.{v, w} u v ↔
      ∀ ⦃I : Type w⦄ (f : I → L), IsSmallDirected f → v ≤ famSup f → ∃ i : I, u ≤ f i :=
  Iff.rfl

/-- An element `k : L` is *small compact* if `SmallWayBelow.{v, w} k k`. -/
@[expose]
def IsSmallCompact (k : L) : Prop :=
  SmallWayBelow.{v, w} k k

/-- Definitional formula for `PaperLib.Order.IsSmallCompact`. -/
lemma isSmallCompact_def (k : L) : IsSmallCompact.{v, w} k = SmallWayBelow.{v, w} k k :=
  rfl

@[grind =]
lemma isSmallCompact_iff {k : L} : IsSmallCompact.{v, w} k ↔ SmallWayBelow.{v, w} k k :=
  Iff.rfl

/-- A `SmallJoinFrame` is *small compact* if `⊤` is small compact. -/
@[expose]
def IsSmallCompactFrame (L : Type v) [SmallJoinFrame.{v, w} L] : Prop :=
  IsSmallCompact.{v, w} (⊤ : L)

lemma isSmallCompactFrame_def :
    IsSmallCompactFrame.{v, w} L = IsSmallCompact.{v, w} (⊤ : L) :=
  rfl

@[grind =]
lemma isSmallCompactFrame_iff :
    IsSmallCompactFrame.{v, w} L ↔ IsSmallCompact.{v, w} (⊤ : L) :=
  Iff.rfl

/-- If `SmallWayBelow u v`, then `u ≤ v`. -/
theorem SmallWayBelow.le {u v : L} (h : SmallWayBelow.{v, w} u v) : u ≤ v := by
  obtain ⟨_, hi⟩ := h (fun _ : PUnit.{w + 1} ↦ v) (isSmallDirected_punit v)
    (by simp)
  exact hi

/-- `SmallWayBelow` is antitone on the left and monotone on the right. -/
theorem SmallWayBelow.mono {u' u v v' : L} (hu : u' ≤ u) (huv : SmallWayBelow.{v, w} u v)
    (hv : v ≤ v') : SmallWayBelow.{v, w} u' v' := fun _ f hf hv' ↦
  let ⟨i, hi⟩ := huv f hf (hv.trans hv')
  ⟨i, hu.trans hi⟩

/-- `⊥` is small way below every element `u : L`. -/
@[simp]
theorem bot_smallWayBelow (u : L) : SmallWayBelow.{v, w} ⊥ u := fun _ _ hf _ ↦
  let ⟨i⟩ := hf.1
  ⟨i, bot_le⟩

/-- `⊥` is always small compact. -/
@[simp]
theorem isSmallCompact_bot : IsSmallCompact.{v, w} (⊥ : L) :=
  bot_smallWayBelow ⊥

/-- Finite joins of small-compact elements are small compact. -/
theorem IsSmallCompact.sup {k₁ k₂ : L} (h₁ : IsSmallCompact.{v, w} k₁)
    (h₂ : IsSmallCompact.{v, w} k₂) : IsSmallCompact.{v, w} (k₁ ⊔ k₂) := by
  intro I f hdir hle
  obtain ⟨i₁, hi₁⟩ := h₁ f hdir (le_sup_left.trans hle)
  obtain ⟨i₂, hi₂⟩ := h₂ f hdir (le_sup_right.trans hle)
  obtain ⟨i, hfi₁, hfi₂⟩ := hdir.2 i₁ i₂
  exact ⟨i, sup_le (hi₁.trans hfi₁) (hi₂.trans hfi₂)⟩

/-- `listSup` of small-compact elements is small compact. -/
theorem isSmallCompact_listSup {I : Type w} {b : I → L} (hb : ∀ i, IsSmallCompact.{v, w} (b i))
    (s : List I) : IsSmallCompact.{v, w} (listSup b s) := by
  induction s with
  | nil => simp
  | cons i s ih => exact (hb i).sup ih

/-- Left-finite-join monotonicity for `SmallWayBelow`. -/
theorem SmallWayBelow.sup_left {u₁ u₂ v : L} (h₁ : SmallWayBelow.{v, w} u₁ v)
    (h₂ : SmallWayBelow.{v, w} u₂ v) : SmallWayBelow.{v, w} (u₁ ⊔ u₂) v := by
  intro I f hdir hle
  obtain ⟨i₁, hi₁⟩ := h₁ f hdir hle
  obtain ⟨i₂, hi₂⟩ := h₂ f hdir hle
  obtain ⟨i, hfi₁, hfi₂⟩ := hdir.2 i₁ i₂
  exact ⟨i, sup_le (hi₁.trans hfi₁) (hi₂.trans hfi₂)⟩

/-- A `SmallFrameHom` whose right adjoint preserves small-directed joins preserves
`SmallWayBelow`. -/
theorem SmallWayBelow.map_of_rightAdjoint_dirSup {M : Type*} [SmallJoinFrame.{_, w} M]
    (f : SmallFrameHom.{_, v, w} M L) (g : L → M) (hgc : ∀ x y, f x ≤ y ↔ x ≤ g y)
    (hg_dir : ∀ {I : Type w} (d : I → L), IsSmallDirected d →
      g (famSup d) = famSup (fun i ↦ g (d i)))
    {a b : M} (hab : SmallWayBelow.{_, w} a b) :
    SmallWayBelow.{v, w} (f a) (f b) := by
  intro I d hd hle
  have hle' : b ≤ g (famSup d) := (hgc b (famSup d)).mp hle
  rw [hg_dir d hd] at hle'
  obtain ⟨i, hi⟩ := hab (fun i ↦ g (d i)) (hd.comp_mono fun x y hxy ↦
    (hgc _ _).mp (hxy.trans' (by rw [hgc]))) hle'
  exact ⟨i, (hgc a (d i)).mpr hi⟩

end WayBelow

section WellInside

variable [Lattice L] [BoundedOrder L]

/-- In a bounded lattice `L`, `u` is *well inside* `v` (`SmallWellInside u v`) if there exists a
complementing witness `w : L` with `u ⊓ w = ⊥` and `v ⊔ w = ⊤`. -/
@[expose]
def SmallWellInside (u v : L) : Prop :=
  ∃ w : L, u ⊓ w = ⊥ ∧ v ⊔ w = ⊤

/-- Definitional formula for `PaperLib.Order.SmallWellInside`. -/
lemma smallWellInside_def (u v : L) :
    SmallWellInside u v = (∃ w : L, u ⊓ w = ⊥ ∧ v ⊔ w = ⊤) :=
  rfl

@[grind =]
lemma smallWellInside_iff {u v : L} :
    SmallWellInside u v ↔ ∃ w : L, u ⊓ w = ⊥ ∧ v ⊔ w = ⊤ :=
  Iff.rfl

/-- An element `c : L` is *clopen* (`IsSmallClopen c`) if it is well inside itself, i.e., has a
Boolean complement in `L`. -/
@[expose]
def IsSmallClopen (c : L) : Prop :=
  SmallWellInside c c

/-- Definitional formula for `PaperLib.Order.IsSmallClopen`. -/
lemma isSmallClopen_def (c : L) : IsSmallClopen c = SmallWellInside c c :=
  rfl

@[grind =]
lemma isSmallClopen_iff {c : L} : IsSmallClopen c ↔ ∃ w : L, c ⊓ w = ⊥ ∧ c ⊔ w = ⊤ :=
  Iff.rfl

/-- Upward and downward monotonicity of `SmallWellInside`. -/
theorem SmallWellInside.mono {u' u v v' : L} (hu : u' ≤ u) (huv : SmallWellInside u v)
    (hv : v ≤ v') : SmallWellInside u' v' := by
  obtain ⟨w, huw, hvw⟩ := huv
  exact ⟨w, le_antisymm ((inf_le_inf_right w hu).trans huw.le) bot_le,
    top_unique (hvw.symm.le.trans (sup_le_sup_right hv w))⟩

/-- `⊥` is clopen. -/
@[simp]
theorem isSmallClopen_bot : IsSmallClopen (⊥ : L) :=
  ⟨⊤, inf_top_eq ⊥, bot_sup_eq ⊤⟩

/-- `⊤` is clopen. -/
@[simp]
theorem isSmallClopen_top : IsSmallClopen (⊤ : L) :=
  ⟨⊥, inf_bot_eq ⊤, sup_bot_eq ⊤⟩

/-- Equivalence of `IsSmallClopen c` with `IsCompl c w`. -/
lemma isSmallClopen_iff_exists_isCompl {c : L} :
    IsSmallClopen c ↔ ∃ w : L, IsCompl c w := by
  simp only [isSmallClopen_iff, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Complements of clopens are clopen. -/
lemma IsSmallClopen.of_isCompl {c w : L} (h : IsCompl c w) : IsSmallClopen w :=
  isSmallClopen_iff_exists_isCompl.mpr ⟨c, h.symm⟩

end WellInside

section WellInsideSmallJoinFrame

variable [SmallJoinFrame.{v, w} L]

/-- In a `SmallJoinFrame`, `SmallWellInside u v` implies `u ≤ v`. -/
theorem SmallWellInside.le {u v : L} (h : SmallWellInside u v) : u ≤ v := by
  obtain ⟨w, huw, hvw⟩ := h
  calc u = u ⊓ ⊤ := (inf_top_eq u).symm
    _ = u ⊓ (v ⊔ w) := by rw [hvw]
    _ = (u ⊓ v) ⊔ (u ⊓ w) := SmallJoinFrame.inf_sup_left u v w
    _ = (u ⊓ v) ⊔ ⊥ := by rw [huw]
    _ = u ⊓ v := sup_bot_eq _
    _ ≤ v := inf_le_right

/-- Finite joins of clopens in a `SmallJoinFrame` are clopen. -/
theorem IsSmallClopen.sup {c₁ c₂ : L} (h₁ : IsSmallClopen c₁) (h₂ : IsSmallClopen c₂) :
    IsSmallClopen (c₁ ⊔ c₂) := by
  let _ : DistribLattice L := SmallJoinFrame.toDistribLattice
  obtain ⟨w₁, hw₁⟩ := isSmallClopen_iff_exists_isCompl.mp h₁
  obtain ⟨w₂, hw₂⟩ := isSmallClopen_iff_exists_isCompl.mp h₂
  exact isSmallClopen_iff_exists_isCompl.mpr ⟨w₁ ⊓ w₂, hw₁.sup_inf hw₂⟩

/-- Finite meets of clopens in a `SmallJoinFrame` are clopen. -/
theorem IsSmallClopen.inf {c₁ c₂ : L} (h₁ : IsSmallClopen c₁) (h₂ : IsSmallClopen c₂) :
    IsSmallClopen (c₁ ⊓ c₂) := by
  let _ : DistribLattice L := SmallJoinFrame.toDistribLattice
  obtain ⟨w₁, hw₁⟩ := isSmallClopen_iff_exists_isCompl.mp h₁
  obtain ⟨w₂, hw₂⟩ := isSmallClopen_iff_exists_isCompl.mp h₂
  exact isSmallClopen_iff_exists_isCompl.mpr ⟨w₁ ⊔ w₂, hw₁.inf_sup hw₂⟩

/-- In a `SmallJoinFrame`, Boolean complements of an element are unique. -/
theorem eq_of_isCompl_of_isCompl {c w₁ w₂ : L} (h₁ : IsCompl c w₁) (h₂ : IsCompl c w₂) :
    w₁ = w₂ := by
  let _ : DistribLattice L := SmallJoinFrame.toDistribLattice
  exact h₁.right_unique h₂

/-- `listSup` of clopens is clopen. -/
theorem isSmallClopen_listSup {I : Type w} {b : I → L} (hb : ∀ i, IsSmallClopen (b i))
    (s : List I) : IsSmallClopen (listSup b s) := by
  induction s with
  | nil => simp
  | cons i s ih => exact (hb i).sup ih

/-- `SmallFrameHom` preserves `IsSmallClopen`. -/
theorem IsSmallClopen.map {M : Type*} [SmallJoinFrame.{_, w} M] (f : SmallFrameHom.{_, v, w} M L)
    {c : M} (hc : IsSmallClopen c) : IsSmallClopen (f c) := by
  obtain ⟨w, hcw, hcw'⟩ := hc
  refine ⟨f w, ?_, ?_⟩
  · rw [← f.map_inf, hcw, f.map_bot]
  · rw [← f.map_sup, hcw', f.map_top]

/-- In any small-compact `SmallJoinFrame`, `SmallWellInside u v` implies `SmallWayBelow u v`. -/
theorem SmallWellInside.smallWayBelow (hcomp : IsSmallCompactFrame.{v, w} L)
    {u v : L} (huv : SmallWellInside u v) : SmallWayBelow.{v, w} u v := by
  obtain ⟨w, huw, hvw⟩ := huv
  intro I f hdir hvf
  let g : I → L := fun i ↦ f i ⊔ w
  have hgdir : IsSmallDirected g :=
    ⟨hdir.1, hdir.2.mono_comp (· ≤ ·) fun _ _ hab ↦ sup_le_sup_right hab w⟩
  have : Nonempty I := hdir.1
  have htop : (⊤ : L) ≤ famSup g := by
    calc (⊤ : L) = v ⊔ w := hvw.symm
      _ ≤ famSup f ⊔ w := sup_le_sup_right hvf w
      _ = famSup g := by
        rw [sup_comm (famSup f) w, SmallJoinFrame.sup_famSup_eq w f]
        congr 1
        ext i
        exact sup_comm w (f i)
  obtain ⟨i, hi⟩ := hcomp g hgdir htop
  refine ⟨i, ?_⟩
  calc u = u ⊓ ⊤ := (inf_top_eq u).symm
    _ ≤ u ⊓ (f i ⊔ w) := inf_le_inf_left u hi
    _ = (u ⊓ f i) ⊔ (u ⊓ w) := SmallJoinFrame.inf_sup_left u (f i) w
    _ = (u ⊓ f i) ⊔ ⊥ := by rw [huw]
    _ = u ⊓ f i := sup_bot_eq _
    _ ≤ f i := inf_le_right

/-- In a small-compact `SmallJoinFrame`, every clopen element is small compact. -/
theorem IsSmallClopen.isSmallCompact (hcomp : IsSmallCompactFrame.{v, w} L)
    {c : L} (hc : IsSmallClopen c) : IsSmallCompact.{v, w} c :=
  hc.smallWayBelow hcomp

end WellInsideSmallJoinFrame

end WayBelowAndWellInside

section SpectralAndStone

variable (L : Type v) [SmallJoinFrame.{v, w} L]

/-- Type of small-compact opens of `L`. -/
abbrev SmallCompactOpens : Type v :=
  {k : L // IsSmallCompact.{v, w} k}

/-- Type of clopens of `L`. -/
abbrev SmallClopens : Type v :=
  {c : L // IsSmallClopen c}

/-- A `SmallJoinFrame.{v, w} L` is *predicatively spectral* (`IsSmallSpectral`) if `⊤` is small
compact, binary meets of small compacts are small compact, every element is the join of a
small-directed family of small compacts, and `SmallCompactOpens.{v, w} L` is `Type w`-small. -/
class IsSmallSpectral : Prop where
  /-- Compactness of `⊤`. -/
  compact_top : IsSmallCompact.{v, w} (⊤ : L)
  /-- Closure of small compacts under binary meets. -/
  compact_inf : ∀ {k₁ k₂ : L}, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
    IsSmallCompact.{v, w} (k₁ ⊓ k₂)
  /-- Every element is the join of a `Type w`-indexed directed family of small compacts. -/
  eq_famSup_compact : ∀ a : L, ∃ (I : Type w) (f : I → L),
    (∀ i, IsSmallCompact.{v, w} (f i)) ∧ IsSmallDirected f ∧ a = famSup f
  /-- Smallness of the type of small-compact opens in universe `Type w`. -/
  small_compactOpens : Small.{w} (SmallCompactOpens.{v, w} L)

/-- Unfolding characterization of `PaperLib.Order.IsSmallSpectral`. -/
lemma isSmallSpectral_iff :
    IsSmallSpectral.{v, w} L ↔
      IsSmallCompact.{v, w} (⊤ : L) ∧
      (∀ {k₁ k₂ : L}, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
        IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
      (∀ a : L, ∃ (I : Type w) (f : I → L),
        (∀ i, IsSmallCompact.{v, w} (f i)) ∧ IsSmallDirected f ∧ a = famSup f) ∧
      Small.{w} (SmallCompactOpens.{v, w} L) :=
  ⟨fun h ↦ ⟨h.compact_top, h.compact_inf, h.eq_famSup_compact, h.small_compactOpens⟩, fun ⟨h1, h2,
      h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A `SmallJoinFrame.{v, w} L` is *predicatively Stone* (`IsSmallStone`) if `⊤` is small compact,
every element is the join of a small-directed family of clopens, and `SmallClopens L` is
`Type w`-small. -/
class IsSmallStone : Prop where
  /-- Compactness of `⊤`. -/
  compact_top : IsSmallCompact.{v, w} (⊤ : L)
  /-- Every element is the join of a `Type w`-indexed directed family of clopens. -/
  eq_famSup_clopen : ∀ a : L, ∃ (I : Type w) (f : I → L),
    (∀ i, IsSmallClopen (f i)) ∧ IsSmallDirected f ∧ a = famSup f
  /-- Smallness of the type of clopens in universe `Type w`. -/
  small_clopens : Small.{w} (SmallClopens L)

/-- Unfolding characterization of `PaperLib.Order.IsSmallStone`. -/
lemma isSmallStone_iff :
    IsSmallStone.{v, w} L ↔
      IsSmallCompact.{v, w} (⊤ : L) ∧
      (∀ a : L, ∃ (I : Type w) (f : I → L),
        (∀ i, IsSmallClopen (f i)) ∧ IsSmallDirected f ∧ a = famSup f) ∧
      Small.{w} (SmallClopens L) :=
  ⟨fun h ↦ ⟨h.compact_top, h.eq_famSup_clopen, h.small_clopens⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

variable {L}

/-- In a Stone `SmallJoinFrame`, `SmallWayBelow u v` implies `SmallWellInside u v`. -/
theorem IsSmallStone.smallWayBelow_implies_wellInside [IsSmallStone.{v, w} L]
    {u v : L} (huv : SmallWayBelow.{v, w} u v) : SmallWellInside u v := by
  obtain ⟨I, f, hcl, hdir, hfeq⟩ := IsSmallStone.eq_famSup_clopen v
  obtain ⟨i, hi⟩ := huv f hdir hfeq.le
  exact SmallWellInside.mono hi (hcl i) (hfeq ▸ SmallJoinFrame.le_famSup f i)

/-- In a Stone `SmallJoinFrame`, an element is small compact if and only if it is clopen. -/
theorem IsSmallStone.isSmallCompact_iff_isSmallClopen [IsSmallStone.{v, w} L] {u : L} :
    IsSmallCompact.{v, w} u ↔ IsSmallClopen u :=
  ⟨fun hu ↦ IsSmallStone.smallWayBelow_implies_wellInside hu,
   fun hu ↦ hu.isSmallCompact IsSmallStone.compact_top⟩

/-- Equivalence between `SmallCompactOpens.{v, w} L` and `SmallClopens L` in a Stone
`SmallJoinFrame`. -/
@[expose]
def IsSmallStone.compactEquivClopen [IsSmallStone.{v, w} L] :
    SmallCompactOpens.{v, w} L ≃ SmallClopens L where
  toFun k := ⟨k.val, IsSmallStone.isSmallCompact_iff_isSmallClopen.mp k.property⟩
  invFun c := ⟨c.val, IsSmallStone.isSmallCompact_iff_isSmallClopen.mpr c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every Stone `SmallJoinFrame` is spectral. -/
instance (priority := 100) IsSmallStone.toIsSmallSpectral [IsSmallStone.{v, w} L] :
    IsSmallSpectral.{v, w} L where
  compact_top := IsSmallStone.compact_top
  compact_inf hk₁ hk₂ := by
    rw [IsSmallStone.isSmallCompact_iff_isSmallClopen] at hk₁ hk₂ ⊢
    exact hk₁.inf hk₂
  eq_famSup_compact a := by
    obtain ⟨I, f, hcl, hdir, heq⟩ := IsSmallStone.eq_famSup_clopen a
    exact ⟨I, f, fun i ↦ IsSmallStone.isSmallCompact_iff_isSmallClopen.mpr (hcl i), hdir, heq⟩
  small_compactOpens := by
    have : Small.{w} (SmallClopens L) := IsSmallStone.small_clopens
    exact small_map IsSmallStone.compactEquivClopen

/-- In a spectral `SmallJoinFrame`, `u ≤ v` iff every small compact below `u` lies below `v`. -/
theorem IsSmallSpectral.le_iff_forall_compact [IsSmallSpectral.{v, w} L] {u v : L} :
    u ≤ v ↔ ∀ k : L, IsSmallCompact.{v, w} k → k ≤ u → k ≤ v := by
  refine ⟨fun huv k _ hku ↦ hku.trans huv, fun h ↦ ?_⟩
  obtain ⟨I, f, hcmp, _, heq⟩ := IsSmallSpectral.eq_famSup_compact u
  rw [heq]
  exact SmallJoinFrame.famSup_le f fun i ↦
    h (f i) (hcmp i) (heq ▸ SmallJoinFrame.le_famSup f i)

/-- Every `SmallCompactOpens.{v, w} L` sits inside any `SmallIntensionalBasis.{v, w} L`. -/
theorem SmallIntensionalBasis.exists_eq_of_isSmallCompact (B : SmallIntensionalBasis.{v, w} L)
    {k : L} (hk : IsSmallCompact.{v, w} k) : ∃ i : B.index, B.elem i = k := by
  obtain ⟨i, hi⟩ := hk (fun j ↦ B.elem (B.coverMap k j)) (B.cover_directed k)
    (B.cover_eq k).le
  have hle : B.elem (B.coverMap k i) ≤ k :=
    calc B.elem (B.coverMap k i)
        ≤ famSup (fun j ↦ B.elem (B.coverMap k j)) :=
          SmallJoinFrame.le_famSup (fun j ↦ B.elem (B.coverMap k j)) i
      _ = k := (B.cover_eq k).symm
  exact ⟨B.coverMap k i, le_antisymm hle hi⟩

/-- Construct a `SmallBasis.{v, w} L` of small compacts from `IsSmallSpectral.{v, w} L`. -/
@[expose]
noncomputable def IsSmallSpectral.toSmallBasis [IsSmallSpectral.{v, w} L] :
    SmallBasis.{v, w} L :=
  let hsm : Small.{w} (SmallCompactOpens.{v, w} L) := IsSmallSpectral.small_compactOpens
  let hsmSub (a : L) : Small.{w} {k : SmallCompactOpens.{v, w} L // k.val ≤ a} :=
    @small_subtype _ hsm _
  let e := @equivShrink.{w} (SmallCompactOpens.{v, w} L) hsm
  { index := @Shrink.{w} (SmallCompactOpens.{v, w} L) hsm
    elem := fun i ↦ (e.symm i).val
    coverIndex := fun a ↦ @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.val ≤ a} (hsmSub a)
    coverMap := fun a j ↦
      e ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.val ≤ a} (hsmSub a)).symm j).val
    cover_directed := fun a ↦ by
      let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.val ≤ a} (hsmSub a)
      have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).val)).val) =
          fun j ↦ (eSub.symm j).val.val := by
        ext j; simp [eSub]
      rw [hsimp]
      refine ⟨⟨eSub ⟨⟨⊥, isSmallCompact_bot⟩, bot_le⟩⟩, fun j₁ j₂ ↦ ?_⟩
      let k₁ := (eSub.symm j₁).val
      let k₂ := (eSub.symm j₂).val
      let k₁₂ : SmallCompactOpens.{v, w} L := ⟨k₁.val ⊔ k₂.val, k₁.property.sup k₂.property⟩
      have hk₁₂ : k₁₂.val ≤ a := sup_le (eSub.symm j₁).property (eSub.symm j₂).property
      refine ⟨eSub ⟨k₁₂, hk₁₂⟩, ?_, ?_⟩
      · simp [k₁₂, k₁]
      · simp [k₁₂, k₂]
    cover_eq := fun a ↦ by
      let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.val ≤ a} (hsmSub a)
      have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).val)).val) =
          fun j ↦ (eSub.symm j).val.val := by
        ext j; simp [eSub]
      rw [hsimp]
      refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun j ↦ (eSub.symm j).property)
      rw [IsSmallSpectral.le_iff_forall_compact]
      intro k hk hka
      exact SmallJoinFrame.le_famSup_of_le _ (eSub ⟨⟨k, hk⟩, hka⟩) (by simp)
    embedding := isEmbedding_iff_injective.mpr fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext h) }

end SpectralAndStone

section ULiftInstancesAndWitnesses

variable {L : Type v} [SmallJoinFrame.{v, w} L]

private lemma smallWayBelow_ulift_iff {a b : ULift.{v'} L} :
    SmallWayBelow.{max v v', w} a b ↔ SmallWayBelow.{v, w} a.down b.down :=
  ⟨fun hab _ f hf hle ↦ hab (fun i ↦ ⟨f i⟩) ⟨hf.1, fun i j ↦ hf.2 i j⟩ hle,
   fun hab _ f hf hle ↦ hab (fun i ↦ (f i).down) ⟨hf.1, fun i j ↦ hf.2 i j⟩ hle⟩

private lemma smallWellInside_ulift_iff {a b : ULift.{v'} L} :
    SmallWellInside a b ↔ SmallWellInside a.down b.down :=
  ⟨fun ⟨w, h₁, h₂⟩ ↦ ⟨w.down, congrArg ULift.down h₁, congrArg ULift.down h₂⟩,
   fun ⟨w, h₁, h₂⟩ ↦ ⟨⟨w⟩, ULift.ext h₁, ULift.ext h₂⟩⟩

/-- Universe lifting preserves `PaperLib.Order.IsSmallStone`. -/
instance IsSmallStone.instULift [IsSmallStone.{v, w} L] :
    IsSmallStone.{max v v', w} (ULift.{v'} L) where
  compact_top := smallWayBelow_ulift_iff.mpr IsSmallStone.compact_top
  eq_famSup_clopen a := by
    obtain ⟨I, f, hcl, hdir, heq⟩ := IsSmallStone.eq_famSup_clopen a.down
    refine ⟨I, fun i ↦ ⟨f i⟩, fun i ↦ smallWellInside_ulift_iff.mpr (hcl i),
      ⟨hdir.1, fun i j ↦ hdir.2 i j⟩, ULift.ext heq⟩
  small_clopens := by
    have hsm : Small.{w} (SmallClopens L) := IsSmallStone.small_clopens
    let e : SmallClopens (ULift.{v'} L) ≃ SmallClopens L :=
      { toFun := fun c ↦ ⟨c.val.down, smallWellInside_ulift_iff.mp c.property⟩
        invFun := fun c ↦ ⟨⟨c.val⟩, smallWellInside_ulift_iff.mpr c.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact small_map e

/-- Universe lifting preserves `PaperLib.Order.IsSmallSpectral`. -/
instance IsSmallSpectral.instULift [IsSmallSpectral.{v, w} L] :
    IsSmallSpectral.{max v v', w} (ULift.{v'} L) where
  compact_top := smallWayBelow_ulift_iff.mpr IsSmallSpectral.compact_top
  compact_inf hk₁ hk₂ := by
    have hk₁' := smallWayBelow_ulift_iff.mp hk₁
    have hk₂' := smallWayBelow_ulift_iff.mp hk₂
    exact smallWayBelow_ulift_iff.mpr (IsSmallSpectral.compact_inf hk₁' hk₂')
  eq_famSup_compact a := by
    obtain ⟨I, f, hcmp, hdir, heq⟩ := IsSmallSpectral.eq_famSup_compact a.down
    refine ⟨I, fun i ↦ ⟨f i⟩, fun i ↦ smallWayBelow_ulift_iff.mpr (hcmp i),
      ⟨hdir.1, fun i j ↦ hdir.2 i j⟩, ULift.ext heq⟩
  small_compactOpens := by
    have hsm : Small.{w} (SmallCompactOpens.{v, w} L) := IsSmallSpectral.small_compactOpens
    let e : SmallCompactOpens.{max v v', w} (ULift.{v'} L) ≃ SmallCompactOpens.{v, w} L :=
      { toFun := fun k ↦ ⟨k.val.down, smallWayBelow_ulift_iff.mp k.property⟩
        invFun := fun k ↦ ⟨⟨k.val⟩, smallWayBelow_ulift_iff.mpr k.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact small_map e

-- Joint non-vacuity witness on nontrivial `ULift.{v + 1} (Set Bool)` (`v = w + 1`):
-- satisfies `IsSmallCompactFrame`, `IsSmallStone`, `IsSmallSpectral`, and `SmallBasis`.
example :
    ∃ (L : Type (v + 1)) (_ : Nontrivial L) (inst : SmallJoinFrame.{v + 1, v} L),
      @IsSmallCompactFrame L inst ∧
      @IsSmallStone L inst ∧
      @IsSmallSpectral L inst ∧
      Nonempty (@SmallBasis L inst) := by
  let inst0 : SmallJoinFrame.{0, v} (Set Bool) := SmallJoinFrame.ofFrame.{0, v} (Set Bool)
  let inst : SmallJoinFrame.{v + 1, v} (ULift.{v + 1} (Set Bool)) :=
    @SmallJoinFrame.instULift (Set Bool) inst0
  let _ := inst0
  let _ := inst
  let L := ULift.{v + 1} (Set Bool)
  have hnt : Nontrivial L :=
    ⟨⟨⟨∅⟩, ⟨Set.univ⟩, fun h ↦ Set.empty_ne_univ (congrArg ULift.down h)⟩⟩
  have hcomp : IsSmallCompactFrame.{v + 1, v} L := by
    intro I d hdir htop
    have htop' : ∀ x : Bool, x ∈ ⋃ i, (d i).down := fun x ↦ by
      have hmem : x ∈ (famSup d : L).down := htop (Set.mem_univ x)
      change x ∈ (⨆ i, (d i).down) at hmem
      rwa [Set.iSup_eq_iUnion] at hmem
    obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (htop' true)
    obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp (htop' false)
    obtain ⟨i, hle₁, hle₂⟩ := hdir.2 i₁ i₂
    refine ⟨i, fun x _ ↦ ?_⟩
    cases x
    · exact hle₂ hi₂
    · exact hle₁ hi₁
  have hstone : IsSmallStone.{v + 1, v} L := by
    refine ⟨hcomp, ?_, ?_⟩
    · intro a
      refine ⟨ULift.{v} Unit, fun _ ↦ a, fun _ ↦ ⟨⟨a.downᶜ⟩, ?_, ?_⟩,
        isSmallDirected_const _ a, (SmallJoinFrame.famSup_const a).symm⟩
      · exact ULift.ext (Set.inter_compl_self _)
      · exact ULift.ext (Set.union_compl_self _)
    · have hsm : Small.{v} L :=
        small_of_surjective (f := fun s : ULift.{v} (Bool → Bool) ↦ ⟨{b | s.down b = true}⟩) <| by
          rintro ⟨s⟩
          classical
          refine ⟨⟨fun b ↦ decide (b ∈ s)⟩, ULift.ext ?_⟩
          ext b; simp
      exact @small_subtype L hsm (fun c ↦ @IsSmallClopen L inst.toLattice inst.toBoundedOrder c)
  have hspec : IsSmallSpectral.{v + 1, v} L := IsSmallStone.toIsSmallSpectral
  exact ⟨L, hnt, inst, hcomp, hstone, hspec, ⟨IsSmallSpectral.toSmallBasis⟩⟩

-- Separation witness: `SmallSubsetOrUniv.{v}` is compact yet not spectral.
example :
    IsSmallCompactFrame.{v + 1, v} SmallSubsetOrUniv.{v} ∧
    ¬ IsSmallSpectral.{v + 1, v} SmallSubsetOrUniv.{v} := by
  refine ⟨?_, ?_⟩
  · intro I d _ htop
    classical
    by_cases h : ∃ i : I, (d i).val = Set.univ
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun x _ ↦ by rw [hi]; trivial⟩
    · exfalso
      have : ∀ i : I, Small.{v} (d i).val := fun i ↦
        (d i).property.resolve_right fun hi ↦ h ⟨i, hi⟩
      have hsurj : Function.Surjective (fun p : Σ i : I, (d i).val ↦ p.2.val) := by
        intro α
        have hmem : α ∈ (famSup d : SmallSubsetOrUniv.{v}).val := htop trivial
        rw [SmallSubsetOrUniv.famSup_val, Set.mem_iUnion] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact ⟨⟨i, ⟨α, hi⟩⟩, rfl⟩
      exact not_small_type.{v, v} (small_of_surjective hsurj)
  · intro hspec
    have : Small.{v} (SmallCompactOpens.{v + 1, v} SmallSubsetOrUniv.{v}) :=
      IsSmallSpectral.small_compactOpens
    let sgl : Type v → SmallSubsetOrUniv.{v} := fun α ↦ ⟨{α}, Or.inl inferInstance⟩
    have hcomp_sgl : ∀ α : Type v, IsSmallCompact.{v + 1, v} (sgl α) := by
      intro α I d _ hle
      have hmem : α ∈ (famSup d : SmallSubsetOrUniv.{v}).val := hle (Set.mem_singleton α)
      rw [SmallSubsetOrUniv.famSup_val, Set.mem_iUnion] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Set.singleton_subset_iff.mpr hi⟩
    have hinj : Function.Injective (fun α : Type v ↦
        (⟨sgl α, hcomp_sgl α⟩ :
          SmallCompactOpens.{v + 1, v} SmallSubsetOrUniv.{v})) := by
      intro α β h
      have hv : ({α} : Set (Type v)) = {β} := congrArg (fun p ↦ p.val.val) h
      exact Set.singleton_eq_singleton_iff.mp hv
    exact not_small_type.{v, v} (small_of_injective hinj)

end ULiftInstancesAndWitnesses

end Order

end PaperLib
