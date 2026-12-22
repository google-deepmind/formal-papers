module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Nat.Choose.Sum

/-!
# Free Coordinates, Combinatorial Dimension, Facets, Intervals, and Subcube Enumeration

This module builds on `PaperLib.Combinatorics.CubicalComplex.Subcube.Basic` to develop free
coordinate sets, finite-dimensional subcubes over arbitrary index types `ι`, combinatorial
dimension `Subcube.dim`, codimension-`1` facets, Boolean interval order isomorphisms, Cartesian
products across `ι ⊕ κ`, global and local face enumerations, the alternating Euler face identity,
and separating witnesses.

## Main declarations

- `Subcube.freeSet`, `Subcube.IsFiniteDim`, `Subcube.IsFiniteDim.freeFinset`, `Subcube.dim`:
  free coordinate sets, finite-dimensional subcubes over arbitrary index types, and combinatorial
  dimension.
- `Subcube.facet`, `Subcube.iccOrderIsoSet`, `Subcube.sumEquivProd`: codimension-`1` facets,
  Boolean upper interval order isomorphism, and product order isomorphism across `ι ⊕ κ`.
- `Subcube.card_subcube`, `Subcube.card_filter_dim_eq`, `Subcube.IsFiniteDim.ncard_Iic`,
  `Subcube.IsFiniteDim.ncard_Iic_dim_eq`, `Subcube.sum_alternating_cube_face_count`: global and
  local face enumerations and the alternating Euler face identity.
- `Subcube.exists_not_compatible_sup_eq_top_fin_two`, `Subcube.exists_ne_compatible_fin_two`,
  `Subcube.not_isFiniteDim_top_of_infinite`, `Subcube.exists_not_isFiniteDim_nat`: separating
  compatibility and infinite-dimensional witnesses.

## References

* Alexander Barvinok, *Smoothed counting of 0-1 points in polyhedra*, arXiv:2103.05488 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Subcube

section FreeSetAndDim
variable {ι : Type*}

/-- The set of free coordinates `{i | c i = none}` of a subcube `c`. -/
def freeSet (c : Subcube ι) : Set ι :=
  {i | c i = none}

/-- Definitional expansion of `Subcube.freeSet`. -/
lemma freeSet_def (c : Subcube ι) : c.freeSet = {i | c i = none} := rfl

/-- Membership characterization for `Subcube.freeSet`. -/
@[simp, grind =]
lemma mem_freeSet_iff {c : Subcube ι} {i : ι} : i ∈ c.freeSet ↔ c i = none := Iff.rfl

/-- A vertex subcube `vertex x` has no free coordinates. -/
@[simp] theorem freeSet_vertex (x : ι → Bool) : (vertex x).freeSet = ∅ := by ext i; simp

/-- All coordinates are free in `⊤ : Subcube ι`. -/
@[simp] theorem freeSet_top : (⊤ : Subcube ι).freeSet = Set.univ := by ext i; simp

/-- Larger subcubes have larger sets of free coordinates. -/
theorem freeSet_mono {c₁ c₂ : Subcube ι} (h : c₁ ≤ c₂) : c₁.freeSet ⊆ c₂.freeSet := by
  intro i hi
  rw [mem_freeSet_iff] at hi ⊢
  cases hc₂ : c₂ i with
  | none => rfl
  | some b => exact (Option.some_ne_none b ((h i b hc₂).symm.trans hi)).elim

/-- The free coordinate set of `ofVertexSet x S` is `S`. -/
@[simp] theorem freeSet_ofVertexSet (x : ι → Bool) (S : Set ι) : (ofVertexSet x S).freeSet = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The free coordinate set of `ofVertexFinset x σ` is `(σ : Set ι)`. -/
@[simp] theorem freeSet_ofVertexFinset (x : ι → Bool) (σ : Finset ι) :
    (ofVertexFinset x σ).freeSet = (σ : Set ι) := freeSet_ofVertexSet x (σ : Set ι)

/-- The free coordinate set of `c₁.inter c₂` is the intersection of the free coordinate sets. -/
@[simp] theorem freeSet_inter (c₁ c₂ : Subcube ι) :
    (c₁.inter c₂).freeSet = c₁.freeSet ∩ c₂.freeSet := by
  ext i
  cases c₁ i <;> cases c₂ i <;> simp

/-- Reconstructing `c` from any of its vertices `x ∈ c.verts` and `c.freeSet` yields `c`. -/
theorem ofVertexSet_eq_self_of_mem_verts {c : Subcube ι} {x : ι → Bool} (hx : x ∈ c.verts) :
    ofVertexSet x c.freeSet = c := by
  ext i
  cases hc : c i with
  | none => simp [hc]
  | some b =>
    have hni : i ∉ c.freeSet := by simp [hc]
    rw [ofVertexSet_apply_of_notMem hni, hx i b hc]

/-- Every subcube is recovered from its lower corner and its set of free coordinates. -/
theorem ofVertexSet_lowerVertex_freeSet (c : Subcube ι) :
    ofVertexSet c.lowerVertex c.freeSet = c :=
  ofVertexSet_eq_self_of_mem_verts c.lowerVertex_mem_verts

/-- Comparable subcubes with the same set of free coordinates are equal. -/
theorem eq_of_le_of_freeSet_eq {c₁ c₂ : Subcube ι} (hle : c₁ ≤ c₂)
    (hfree : c₁.freeSet = c₂.freeSet) : c₁ = c₂ := by
  refine le_antisymm hle fun i b hc₁ ↦ ?_
  cases hc₂ : c₂ i with
  | none =>
    have hi : i ∈ c₁.freeSet := hfree ▸ hc₂
    exact (Option.some_ne_none b (hc₁.symm.trans hi)).elim
  | some b' =>
    exact (hle i b' hc₂).symm.trans hc₁

/-- Given `x ∈ c.verts`, `c` equals `ofVertexFinset x σ` iff `c.freeSet = (σ : Set ι)`. -/
theorem ofVertexFinset_eq_iff_of_mem_verts {c : Subcube ι} {x : ι → Bool} {σ : Finset ι}
    (hx : x ∈ c.verts) : c = ofVertexFinset x σ ↔ c.freeSet = (σ : Set ι) := by
  refine ⟨fun h ↦ h ▸ freeSet_ofVertexFinset x σ, fun h ↦ ?_⟩
  rw [ofVertexFinset_def, ← h, ofVertexSet_eq_self_of_mem_verts hx]

/-- A subcube is finite-dimensional if it has only finitely many free coordinates. -/
def IsFiniteDim (c : Subcube ι) : Prop := c.freeSet.Finite

/-- Definitional expansion of `Subcube.IsFiniteDim`. -/
lemma isFiniteDim_def (c : Subcube ι) : c.IsFiniteDim = c.freeSet.Finite := rfl

/-- Characterization of `Subcube.IsFiniteDim` as finiteness of `c.freeSet`. -/
@[simp, grind =] lemma isFiniteDim_iff {c : Subcube ι} : c.IsFiniteDim ↔ c.freeSet.Finite := Iff.rfl

/-- Faces of a finite-dimensional subcube are finite-dimensional. -/
theorem IsFiniteDim.mono {c₁ c₂ : Subcube ι} (hc₂ : c₂.IsFiniteDim) (hle : c₁ ≤ c₂) :
    c₁.IsFiniteDim := hc₂.subset (freeSet_mono hle)

/-- Every vertex subcube is finite-dimensional. -/
theorem isFiniteDim_vertex (x : ι → Bool) : (vertex x).IsFiniteDim := by simp

/-- Every subcube generated by a `Finset` of free coordinates is finite-dimensional. -/
theorem isFiniteDim_ofVertexFinset (x : ι → Bool) (σ : Finset ι) :
    (ofVertexFinset x σ).IsFiniteDim := by simp

/-- Over a finite coordinate index type `ι`, every subcube is finite-dimensional. -/
theorem isFiniteDim_of_finite [Finite ι] (c : Subcube ι) : c.IsFiniteDim := Set.toFinite c.freeSet

/-- Intersection on the left with a finite-dimensional subcube is finite-dimensional. -/
theorem IsFiniteDim.inter_left {c₁ c₂ : Subcube ι} (hc₁ : c₁.IsFiniteDim) :
    (c₁.inter c₂).IsFiniteDim := by
  rw [isFiniteDim_iff, freeSet_inter]
  exact hc₁.subset Set.inter_subset_left

/-- The `Finset` of free coordinates of a finite-dimensional subcube `c`. -/
noncomputable def IsFiniteDim.freeFinset {c : Subcube ι} (hc : c.IsFiniteDim) : Finset ι :=
  hc.toFinset

/-- Membership characterization for `IsFiniteDim.freeFinset`. -/
@[simp, grind =] theorem mem_freeFinset_iff {c : Subcube ι} (hc : c.IsFiniteDim) {i : ι} :
    i ∈ hc.freeFinset ↔ c i = none := (Set.Finite.mem_toFinset (hs := hc)).trans mem_freeSet_iff

/-- Coercing `hc.freeFinset` to `Set ι` recovers `c.freeSet`. -/
@[simp] theorem coe_freeFinset {c : Subcube ι} (hc : c.IsFiniteDim) :
    (hc.freeFinset : Set ι) = c.freeSet := Set.Finite.coe_toFinset hc

/-- A finite-dimensional subcube is recovered from `c.lowerVertex` and `hc.freeFinset`. -/
theorem ofVertexFinset_lowerVertex_freeFinset {c : Subcube ι} (hc : c.IsFiniteDim) :
    ofVertexFinset c.lowerVertex hc.freeFinset = c := by
  rw [ofVertexFinset_def, coe_freeFinset, ofVertexSet_lowerVertex_freeSet]

/-- A finite-dimensional subcube is recovered from any `x ∈ c.verts` and `hc.freeFinset`. -/
theorem ofVertexFinset_mem_verts_freeFinset {c : Subcube ι} {x : ι → Bool} (hx : x ∈ c.verts)
    (hc : c.IsFiniteDim) : ofVertexFinset x hc.freeFinset = c := by
  rw [ofVertexFinset_def, coe_freeFinset, ofVertexSet_eq_self_of_mem_verts hx]

/-- Combinatorial dimension of a subcube `c`, defined as the natural cardinality `c.freeSet.ncard`
of its free coordinates. -/
noncomputable def dim (c : Subcube ι) : ℕ := c.freeSet.ncard

/-- Definitional expansion of `Subcube.dim`. -/
lemma dim_def (c : Subcube ι) : c.dim = c.freeSet.ncard := rfl

/-- Every vertex subcube has dimension `0`. -/
@[simp] theorem dim_vertex (x : ι → Bool) : (vertex x).dim = 0 := by simp [dim]

/-- The dimension of `ofVertexFinset x σ` equals `σ.card`. -/
@[simp] theorem dim_ofVertexFinset (x : ι → Bool) (σ : Finset ι) :
    (ofVertexFinset x σ).dim = σ.card := by simp [dim]

/-- For a finite-dimensional subcube `c`, `hc.freeFinset.card` equals `c.dim`. -/
theorem IsFiniteDim.card_freeFinset {c : Subcube ι} (hc : c.IsFiniteDim) :
    hc.freeFinset.card = c.dim := by rw [dim, ← coe_freeFinset hc, Set.ncard_coe_finset]

/-- Dimension is monotone along faces of a finite-dimensional subcube. -/
theorem IsFiniteDim.dim_mono {c₁ c₂ : Subcube ι} (hc₂ : c₂.IsFiniteDim) (hle : c₁ ≤ c₂) :
    c₁.dim ≤ c₂.dim := Set.ncard_le_ncard (freeSet_mono hle) hc₂

/-- A subface of a finite-dimensional subcube having the same dimension equals it. -/
theorem IsFiniteDim.eq_of_le_of_dim_eq {c₁ c₂ : Subcube ι} (hc₂ : c₂.IsFiniteDim)
    (hle : c₁ ≤ c₂) (hdim : c₁.dim = c₂.dim) : c₁ = c₂ :=
  eq_of_le_of_freeSet_eq hle (Set.eq_of_subset_of_ncard_le (freeSet_mono hle) hdim.ge hc₂)

/-- Strict face inclusion below a finite-dimensional subcube strictly decreases dimension. -/
theorem IsFiniteDim.dim_lt_of_lt {c₁ c₂ : Subcube ι} (hc₂ : c₂.IsFiniteDim) (hlt : c₁ < c₂) :
    c₁.dim < c₂.dim :=
  lt_of_le_of_ne (hc₂.dim_mono hlt.le) fun hdim ↦ hlt.ne (hc₂.eq_of_le_of_dim_eq hlt.le hdim)

/-- A finite-dimensional subcube has dimension `0` if and only if it is a vertex subcube. -/
theorem IsFiniteDim.dim_eq_zero_iff {c : Subcube ι} (hc : c.IsFiniteDim) :
    c.dim = 0 ↔ ∃ x, c = vertex x := by
  constructor
  · intro h0
    have hempty : c.freeSet = ∅ := (Set.ncard_eq_zero hc).mp h0
    refine ⟨c.lowerVertex, ?_⟩
    calc
      c = ofVertexSet c.lowerVertex c.freeSet := (ofVertexSet_lowerVertex_freeSet c).symm
      _ = ofVertexSet c.lowerVertex ∅ := by rw [hempty]
      _ = vertex c.lowerVertex := ofVertexSet_empty c.lowerVertex
  · rintro ⟨x, rfl⟩
    exact dim_vertex x

/-- Over `[Fintype ι]`, the ambient hypercube `⊤` has dimension `Fintype.card ι`. -/
theorem dim_top [Fintype ι] : (⊤ : Subcube ι).dim = Fintype.card ι := by
  rw [dim, freeSet_top, Set.ncard_univ, Nat.card_eq_fintype_card]

private noncomputable def vertsEquivArrow (c : Subcube ι) : c.verts ≃ (c.freeSet → Bool) where
  toFun x j := x.val j.val
  invFun g :=
    ⟨fun i ↦ @dite _ (i ∈ c.freeSet) (Classical.propDecidable _)
      (fun hi ↦ g ⟨i, hi⟩) (fun _ ↦ c.lowerVertex i), by
      intro i b hci
      have hni : i ∉ c.freeSet := by simp [hci]
      dsimp only
      rw [dite_eq_right hni]
      simp [hci]⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    dsimp only
    split_ifs with hi
    · rfl
    · cases hci : c i with
      | none => exact (hi hci).elim
      | some b =>
        simp [hci, x.property i b hci]
  right_inv g := funext fun ⟨i, hi⟩ ↦ by
    dsimp only
    rw [dite_eq_left hi]

/-- A finite-dimensional subcube `c` has exactly `2 ^ c.dim` vertices. -/
theorem IsFiniteDim.ncard_verts {c : Subcube ι} (hc : c.IsFiniteDim) :
    c.verts.ncard = 2 ^ c.dim := by
  classical
  let _ : Fintype c.freeSet := hc.fintype
  have hcard : c.dim = Fintype.card c.freeSet :=
    (Set.ncard_ofPred (fun i ↦ c i = none)).trans (Nat.card_eq_fintype_card (α := c.freeSet))
  rw [verts_def, Set.ncard_ofPred]
  change Nat.card c.verts = 2 ^ c.dim
  rw [Nat.card_congr (vertsEquivArrow c), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, hcard]

/-- The join of two vertex subcubes is `1`-dimensional (and finite-dimensional) iff `x` and `y`
differ at a unique coordinate. -/
theorem dim_vertex_sup_vertex_eq_one_iff {x y : ι → Bool} :
    ((vertex x ⊔ vertex y).IsFiniteDim ∧ (vertex x ⊔ vertex y).dim = 1) ↔ ∃! i, x i ≠ y i := by
  have hfree : (vertex x ⊔ vertex y).freeSet = {i | x i ≠ y i} := by
    ext i
    simp [sup_apply]
  rw [isFiniteDim_iff, dim_def, hfree]
  constructor
  · rintro ⟨_, hcard⟩
    obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · have : i ∈ ({k | x k ≠ y k} : Set ι) := hi ▸ Set.mem_singleton i
      exact this
    · have : j ∈ ({i} : Set ι) := hi ▸ hj
      exact Set.mem_singleton_iff.mp this
  · rintro ⟨i, hi, huniq⟩
    have hset : ({k | x k ≠ y k} : Set ι) = {i} := by
      ext j
      exact ⟨fun hj ↦ Set.mem_singleton_iff.mpr (huniq j hj),
        fun hj ↦ Set.mem_singleton_iff.mp hj ▸ hi⟩
    rw [hset]
    exact ⟨Set.finite_singleton i, Set.ncard_singleton i⟩

end FreeSetAndDim

section FacetsIntervalsProducts
variable {ι κ : Type*}

/-- The `(i, b)`-facet of `c`, obtained by fixing coordinate `i` to `some b`. -/
noncomputable def facet (c : Subcube ι) (i : ι) (b : Bool) : Subcube ι := by
  classical exact ⟨Function.update c i (some b)⟩

/-- Definitional expansion of `Subcube.facet`. -/
lemma facet_def (c : Subcube ι) (i : ι) (b : Bool) :
    c.facet i b = ⟨@Function.update ι _ (Classical.typeDecidableEq ι) c i (some b)⟩ := rfl

/-- Evaluating `c.facet i b` at coordinate `i` yields `some b`. -/
@[simp, grind =]
theorem facet_apply_self (c : Subcube ι) (i : ι) (b : Bool) : c.facet i b i = some b := by
  rw [facet_def, coe_mk]
  exact @Function.update_self ι _ (Classical.typeDecidableEq ι) i (some b) c

/-- Evaluating `c.facet i b` at `j ≠ i` leaves `c j` unchanged. -/
@[grind =] theorem facet_apply_of_ne {c : Subcube ι} {i j : ι} (hij : j ≠ i) (b : Bool) :
    c.facet i b j = c j := by
  rw [facet_def, coe_mk]
  exact @Function.update_of_ne ι _ (Classical.typeDecidableEq ι) j i hij (some b) c

/-- Taking facets along distinct coordinates commutes. -/
theorem facet_comm {c : Subcube ι} {i j : ι} (hij : i ≠ j) (b₁ b₂ : Bool) :
    (c.facet i b₁).facet j b₂ = (c.facet j b₂).facet i b₁ := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [facet_apply_self, facet_apply_of_ne hij.symm, facet_apply_self]
  · by_cases hki : k = i
    · subst hki
      rw [facet_apply_of_ne hkj, facet_apply_self, facet_apply_self]
    · rw [facet_apply_of_ne hkj, facet_apply_of_ne hki, facet_apply_of_ne hki,
        facet_apply_of_ne hkj]

/-- The free coordinate set of `c.facet i b` is `c.freeSet \ {i}`. -/
@[simp] theorem freeSet_facet (c : Subcube ι) (i : ι) (b : Bool) :
    (c.facet i b).freeSet = c.freeSet \ {i} := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [facet_apply_of_ne hji, hji]

/-- Any facet of a finite-dimensional subcube is finite-dimensional. -/
theorem IsFiniteDim.isFiniteDim_facet {c : Subcube ι} (hc : c.IsFiniteDim) (i : ι) (b : Bool) :
    (c.facet i b).IsFiniteDim := by
  rw [isFiniteDim_iff, freeSet_facet]
  exact hc.sdiff

/-- Fixing a free coordinate `i ∈ c.freeSet` yields a subface of `c`. -/
theorem facet_le_of_mem_freeSet {c : Subcube ι} {i : ι} (hi : i ∈ c.freeSet) (b : Bool) :
    c.facet i b ≤ c := by
  intro j b' hcj
  have hji : j ≠ i := fun h ↦ by
    rw [h, mem_freeSet_iff.mp hi] at hcj
    cases hcj
  rw [facet_apply_of_ne hji]
  exact hcj

/-- Fixing a free coordinate `i ∈ c.freeSet` yields a proper subface of `c`. -/
theorem facet_lt_of_mem_freeSet {c : Subcube ι} {i : ι} (hi : i ∈ c.freeSet) (b : Bool) :
    c.facet i b < c := by
  refine lt_of_le_of_ne (facet_le_of_mem_freeSet hi b) fun h ↦ ?_
  have hi_eq := congrArg (fun d : Subcube ι ↦ d i) h
  rw [facet_apply_self, mem_freeSet_iff.mp hi] at hi_eq
  cases hi_eq

/-- Fixing a free coordinate of a finite-dimensional subcube drops dimension by `1`. -/
theorem IsFiniteDim.dim_facet_of_mem_freeSet {c : Subcube ι} (hc : c.IsFiniteDim)
    {i : ι} (hi : i ∈ c.freeSet) (b : Bool) : (c.facet i b).dim + 1 = c.dim := by
  rw [dim, freeSet_facet, Set.ncard_sdiff_singleton_add_one hi hc, ← dim]

/-- Distinct pairs `(i, b) : c.freeSet × Bool` determine distinct facets of `c`. -/
theorem facet_injOn_freeSet (c : Subcube ι) :
    Function.Injective (fun p : {i // i ∈ c.freeSet} × Bool ↦ c.facet p.1.val p.2) := by
  rintro ⟨⟨i₁, hi₁⟩, b₁⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ h
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have h₁ := congrArg (fun d : Subcube ι ↦ d i₁) h
    rw [facet_apply_self, facet_apply_of_ne hne, mem_freeSet_iff.mp hi₁] at h₁
    cases h₁
  subst hi_eq
  have hb_eq := congrArg (fun d : Subcube ι ↦ d i₁) h
  rw [facet_apply_self, facet_apply_self, Option.some.injEq] at hb_eq
  subst hb_eq
  rfl

/-- Every closed interval `Set.Icc d c` in `Subcube ι` is order-isomorphic to the Boolean lattice
of subsets of `{i : ι // d i ≠ none ∧ c i = none}`. -/
noncomputable def iccOrderIsoSet {d c : Subcube ι} (hdc : d ≤ c) :
    Set.Icc d c ≃o Set {i : ι // d i ≠ none ∧ c i = none} where
  toFun e := {j | (e : Subcube ι) j.val = none}
  invFun S :=
    ⟨ofVertexSet d.lowerVertex (d.freeSet ∪ Subtype.val '' S), by
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← ofVertexSet_lowerVertex_freeSet d]
        exact ofVertexSet_mono Set.subset_union_left
      · have hmem : d.lowerVertex ∈ c.verts :=
          le_iff_verts_subset.mp hdc d.lowerVertex_mem_verts
        conv_rhs => rw [← ofVertexSet_eq_self_of_mem_verts hmem]
        refine ofVertexSet_mono (Set.union_subset (freeSet_mono hdc) ?_)
        rintro _ ⟨j, _, rfl⟩
        exact j.property.2⟩
  left_inv := fun ⟨e, hde, hec⟩ ↦ by
    refine Subtype.ext ?_
    dsimp only
    have hmem : d.lowerVertex ∈ e.verts := le_iff_verts_subset.mp hde d.lowerVertex_mem_verts
    conv_rhs => rw [← ofVertexSet_eq_self_of_mem_verts hmem]
    congr 1
    ext i
    simp only [Set.mem_union, mem_freeSet_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro (hdi | ⟨j, _, hej, rfl⟩)
      · exact freeSet_mono hde hdi
      · exact hej
    · intro hei
      by_cases hdi : d i = none
      · exact Or.inl hdi
      · exact Or.inr ⟨i, ⟨hdi, freeSet_mono hec hei⟩, hei, rfl⟩
  right_inv S := by
    ext j
    change j.val ∈ (ofVertexSet d.lowerVertex (d.freeSet ∪ Subtype.val '' S)).freeSet ↔ j ∈ S
    rw [freeSet_ofVertexSet, Set.mem_union, mem_freeSet_iff]
    exact ⟨fun h ↦ h.elim (fun hdj ↦ (j.property.1 hdj).elim)
      (Subtype.val_injective.mem_set_image.mp), fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
  map_rel_iff' := by
    rintro ⟨e₁, hde₁, he₁c⟩ ⟨e₂, hde₂, _⟩
    change ({j : {i : ι // d i ≠ none ∧ c i = none} | e₁ j.val = none} ⊆
      {j | e₂ j.val = none}) ↔ e₁ ≤ e₂
    constructor
    · intro hsub
      have hm₁ : d.lowerVertex ∈ e₁.verts := le_iff_verts_subset.mp hde₁ d.lowerVertex_mem_verts
      have hm₂ : d.lowerVertex ∈ e₂.verts := le_iff_verts_subset.mp hde₂ d.lowerVertex_mem_verts
      rw [← ofVertexSet_eq_self_of_mem_verts hm₁, ← ofVertexSet_eq_self_of_mem_verts hm₂]
      refine ofVertexSet_mono fun i hi₁ ↦ ?_
      by_cases hdi : d i = none
      · exact freeSet_mono hde₂ hdi
      · have hci : c i = none := freeSet_mono he₁c hi₁
        exact hsub (show (⟨i, hdi, hci⟩ : {i : ι // d i ≠ none ∧ c i = none}) ∈
          {j | e₁ j.val = none} from hi₁)
    · intro h₁₂ j hj
      exact freeSet_mono h₁₂ hj

/-- Forward evaluation of `iccOrderIsoSet` extracts the free coordinates of `e` among coordinates
fixed in `d` and free in `c`. -/
@[simp] lemma iccOrderIsoSet_apply {d c : Subcube ι} (hdc : d ≤ c) (e : Set.Icc d c) :
    iccOrderIsoSet hdc e = {j | (e : Subcube ι) j.val = none} := rfl

/-- Underlying subcube of `(iccOrderIsoSet hdc).symm S`. -/
@[simp] lemma coe_iccOrderIsoSet_symm_apply {d c : Subcube ι} (hdc : d ≤ c)
    (S : Set {i : ι // d i ≠ none ∧ c i = none}) :
    ((iccOrderIsoSet hdc).symm S : Subcube ι) =
      ofVertexSet d.lowerVertex (d.freeSet ∪ Subtype.val '' S) := rfl

/-- Product order isomorphism identifying subcubes on `ι ⊕ κ` with pairs of subcubes on `ι` and
`κ`. -/
def sumEquivProd : Subcube (ι ⊕ κ) ≃o Subcube ι × Subcube κ where
  toFun c := (⟨c ∘ Sum.inl⟩, ⟨c ∘ Sum.inr⟩)
  invFun p := ⟨Sum.elim p.1 p.2⟩
  left_inv c := ext fun x ↦ by cases x <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (ext fun _ ↦ rfl) (ext fun _ ↦ rfl)
  map_rel_iff' := by
    intro c₁ c₂
    simp only [Equiv.coe_fn_mk, Prod.mk_le_mk, le_iff, coe_mk, Function.comp_apply, Sum.forall]

/-- Forward evaluation of `sumEquivProd` restricts coordinates to `Sum.inl` and `Sum.inr`. -/
@[simp] lemma sumEquivProd_apply (c : Subcube (ι ⊕ κ)) :
    sumEquivProd c = (⟨c ∘ Sum.inl⟩, ⟨c ∘ Sum.inr⟩) := rfl

/-- Evaluating `sumEquivProd.symm p` at a left coordinate `Sum.inl i` returns `p.1 i`. -/
@[simp, grind =] lemma sumEquivProd_symm_apply_inl (p : Subcube ι × Subcube κ) (i : ι) :
    sumEquivProd.symm p (Sum.inl i) = p.1 i := rfl

/-- Evaluating `sumEquivProd.symm p` at a right coordinate `Sum.inr j` returns `p.2 j`. -/
@[simp, grind =] lemma sumEquivProd_symm_apply_inr (p : Subcube ι × Subcube κ) (j : κ) :
    sumEquivProd.symm p (Sum.inr j) = p.2 j := rfl

/-- Vertex set of a product subcube `sumEquivProd.symm (c₁, c₂)`. -/
@[simp] theorem verts_sumEquivProd_symm (c₁ : Subcube ι) (c₂ : Subcube κ) :
    (sumEquivProd.symm (c₁, c₂)).verts = {x | x ∘ Sum.inl ∈ c₁.verts ∧ x ∘ Sum.inr ∈ c₂.verts} := by
  ext x
  simp only [mem_verts_iff, Sum.forall, sumEquivProd_symm_apply_inl, sumEquivProd_symm_apply_inr,
    Set.mem_ofPred_eq, Function.comp_apply]

/-- Free coordinate set of a product subcube `sumEquivProd.symm (c₁, c₂)`. -/
@[simp] theorem freeSet_sumEquivProd_symm (c₁ : Subcube ι) (c₂ : Subcube κ) :
    (sumEquivProd.symm (c₁, c₂)).freeSet = Sum.inl '' c₁.freeSet ∪ Sum.inr '' c₂.freeSet := by
  ext x
  cases x <;> simp

/-- A subcube on `ι ⊕ κ` is finite-dimensional iff both of its coordinate projections are
finite-dimensional. -/
theorem isFiniteDim_sumEquivProd_iff {c : Subcube (ι ⊕ κ)} :
    c.IsFiniteDim ↔ (sumEquivProd c).1.IsFiniteDim ∧ (sumEquivProd c).2.IsFiniteDim := by
  conv_lhs => rw [← sumEquivProd.symm_apply_apply c]
  obtain ⟨c₁, c₂⟩ := sumEquivProd c
  simp [isFiniteDim_iff, freeSet_sumEquivProd_symm,
    Set.finite_image_iff Sum.inl_injective.injOn,
    Set.finite_image_iff Sum.inr_injective.injOn]

/-- Dimension is additive across product subcubes `sumEquivProd.symm (c₁, c₂)`. -/
theorem IsFiniteDim.dim_sumEquivProd_symm {c₁ : Subcube ι} {c₂ : Subcube κ}
    (hc₁ : c₁.IsFiniteDim) (hc₂ : c₂.IsFiniteDim) :
    (sumEquivProd.symm (c₁, c₂)).dim = c₁.dim + c₂.dim := by
  have hdisj : Disjoint (Sum.inl '' c₁.freeSet : Set (ι ⊕ κ)) (Sum.inr '' c₂.freeSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    cases h
  rw [dim, freeSet_sumEquivProd_symm,
    Set.ncard_union_eq hdisj (hc₁.image _) (hc₂.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, ← dim, ← dim]

end FacetsIntervalsProducts

section Enumeration
variable {ι : Type*}

/-- The total number of nonempty subcubes of `{false, true} ^ ι` is `3 ^ Fintype.card ι`. -/
theorem card_subcube [Fintype ι] : Fintype.card (Subcube ι) = 3 ^ Fintype.card ι := by
  classical
  rw [Fintype.card_congr equivPiOptionBool, Fintype.card_fun, Fintype.card_option,
    Fintype.card_bool]

private noncomputable def freeFinsetFiberEquiv [Fintype ι] [DecidableEq ι] (σ : Finset ι) :
    {c : Subcube ι // (isFiniteDim_of_finite c).freeFinset = σ} ≃ ({i : ι // i ∉ σ} → Bool) where
  toFun c j := c.val.lowerVertex j.val
  invFun g :=
    ⟨⟨fun i ↦ if hi : i ∈ σ then none else some (g ⟨i, hi⟩)⟩, by
      ext i
      by_cases hi : i ∈ σ <;> simp [hi]⟩
  left_inv c := Subtype.ext <| ext fun i ↦ by
    simp only [coe_mk]
    split_ifs with hi
    · rw [← c.property, mem_freeFinset_iff] at hi
      exact hi.symm
    · rw [← c.property, mem_freeFinset_iff] at hi
      cases hci : c.val i with
      | none => exact (hi hci).elim
      | some b => simp [hci]
  right_inv g := funext fun ⟨i, hi⟩ ↦ by
    simp [hi]

/-- Over `[Fintype ι]`, the number of `k`-dimensional subcubes is
`(Fintype.card ι).choose k * 2 ^ (Fintype.card ι - k)`. -/
theorem card_filter_dim_eq [Fintype ι] (k : ℕ) :
    (Finset.univ.filter (fun c : Subcube ι ↦ c.dim = k)).card =
      (Fintype.card ι).choose k * 2 ^ (Fintype.card ι - k) := by
  classical
  have hpart :
      Finset.univ.filter (fun c : Subcube ι ↦ c.dim = k) =
        (Finset.univ.powersetCard k).biUnion (fun σ ↦
          Finset.univ.filter (fun c : Subcube ι ↦ (isFiniteDim_of_finite c).freeFinset = σ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hk
      exact ⟨(isFiniteDim_of_finite c).freeFinset,
        ((isFiniteDim_of_finite c).card_freeFinset).trans hk, rfl⟩
    · rintro ⟨σ, hcard, hfree⟩
      rw [← (isFiniteDim_of_finite c).card_freeFinset, hfree, hcard]
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ σ ∈ Finset.univ.powersetCard k,
        (Finset.univ.filter (fun c : Subcube ι ↦ (isFiniteDim_of_finite c).freeFinset = σ)).card =
          2 ^ (Fintype.card ι - k) := by
      intro σ hσ
      have hσ_card : σ.card = k := (Finset.mem_powersetCard.mp hσ).2
      rw [← Fintype.card_subtype, Fintype.card_congr (freeFinsetFiberEquiv σ),
        Fintype.card_fun, Fintype.card_bool]
      congr 1
      have hcompl : Fintype.card {i : ι // i ∉ σ} = (Finset.univ \ σ).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext i
        simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hσ_card]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id]
  · intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.symm.trans hc₂)

private noncomputable def iicEquivSubcube {c : Subcube ι} (hc : c.IsFiniteDim) :
    {e : Subcube ι // e ≤ c} ≃ Subcube hc.freeFinset where
  toFun e := ⟨fun j ↦ e.val j.val⟩
  invFun d :=
    ⟨⟨fun i ↦ @dite _ (i ∈ hc.freeFinset) (Classical.propDecidable _)
      (fun hi ↦ d ⟨i, hi⟩) (fun _ ↦ c i)⟩, by
      intro i b hci
      have hni : i ∉ hc.freeFinset := by simp [mem_freeFinset_iff, hci]
      rw [coe_mk, dite_eq_right hni]
      exact hci⟩
  left_inv e := Subtype.ext <| ext fun i ↦ by
    simp only [coe_mk]
    split_ifs with hi
    · rfl
    · cases hci : c i with
      | none => exact (hi ((mem_freeFinset_iff hc).mpr hci)).elim
      | some b => exact (e.property i b hci).symm
  right_inv d := ext fun ⟨i, hi⟩ ↦ by
    simp only [coe_mk, dite_eq_left hi]

private theorem dim_iicEquivSubcube {c : Subcube ι} (hc : c.IsFiniteDim)
    (e : {e : Subcube ι // e ≤ c}) : (iicEquivSubcube hc e).dim = e.val.dim := by
  have himg : Subtype.val '' (iicEquivSubcube hc e).freeSet = e.val.freeSet := by
    ext i
    simp only [Set.mem_image, mem_freeSet_iff, Subtype.exists, mem_freeFinset_iff]
    refine ⟨?_, fun hei ↦ ⟨i, freeSet_mono e.property hei, hei, rfl⟩⟩
    rintro ⟨j, _, hej, rfl⟩
    exact hej
  rw [dim, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ← dim]

/-- Any finite-dimensional subcube `c` has only finitely many subfaces `{e | e ≤ c}`. -/
theorem IsFiniteDim.finite_Iic {c : Subcube ι} (hc : c.IsFiniteDim) :
    {e : Subcube ι | e ≤ c}.Finite := by
  have : Finite {e : Subcube ι // e ≤ c} := Finite.of_equiv _ (iicEquivSubcube hc).symm
  exact Set.toFinite {e : Subcube ι | e ≤ c}

/-- A finite-dimensional subcube `c` has `3 ^ c.dim` nonempty subfaces in total. -/
theorem IsFiniteDim.ncard_Iic {c : Subcube ι} (hc : c.IsFiniteDim) :
    {e : Subcube ι | e ≤ c}.ncard = 3 ^ c.dim := by
  rw [Set.ncard_ofPred, Nat.card_congr (iicEquivSubcube hc), Nat.card_eq_fintype_card,
    card_subcube, Fintype.card_coe, hc.card_freeFinset]

/-- The number of `k`-dimensional subfaces of a finite-dimensional subcube `c` is
`c.dim.choose k * 2 ^ (c.dim - k)`. -/
theorem IsFiniteDim.ncard_Iic_dim_eq {c : Subcube ι} (hc : c.IsFiniteDim) (k : ℕ) :
    {e : Subcube ι | e ≤ c ∧ e.dim = k}.ncard = c.dim.choose k * 2 ^ (c.dim - k) := by
  classical
  let eqv : {e : Subcube ι // e ≤ c ∧ e.dim = k} ≃ {d : Subcube hc.freeFinset // d.dim = k} :=
    { toFun := fun e ↦ ⟨iicEquivSubcube hc ⟨e.val, e.property.1⟩,
        (dim_iicEquivSubcube hc ⟨e.val, e.property.1⟩).trans e.property.2⟩
      invFun := fun d ↦
        let e := (iicEquivSubcube hc).symm d.val
        ⟨e.val, e.property, by
          have := dim_iicEquivSubcube hc e
          rw [Equiv.apply_symm_apply] at this
          exact this.symm.trans d.property⟩
      left_inv := fun e ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val ((iicEquivSubcube hc).symm_apply_apply ⟨e.val, e.property.1⟩))
      right_inv := fun d ↦ Subtype.ext (by
        dsimp only
        exact (iicEquivSubcube hc).apply_symm_apply d.val) }
  rw [Set.ncard_ofPred, Nat.card_congr eqv, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_filter_dim_eq, Fintype.card_coe, hc.card_freeFinset]

/-- Alternating Euler sum of the face counts of an `m`-dimensional cube equals `1`. -/
theorem sum_alternating_cube_face_count (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ↑(m.choose k * 2 ^ (m - k)) = 1 := by
  calc
    ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ↑(m.choose k * 2 ^ (m - k))
        = ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (2 : ℤ) ^ (m - k) * ↑(m.choose k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast
          ring
    _ = ((-1 : ℤ) + 2) ^ m := (add_pow (-1 : ℤ) (2 : ℤ) m).symm
    _ = 1 := by norm_num

end Enumeration

section Witnesses

/-- On `Fin 2`, there exist two incompatible subcubes whose join in `Subcube (Fin 2)` is `⊤`. -/
theorem exists_not_compatible_sup_eq_top_fin_two :
    ∃ c₁ c₂ : Subcube (Fin 2), ¬ c₁.Compatible c₂ ∧ c₁ ⊔ c₂ = ⊤ := by
  refine ⟨vertex (fun _ ↦ false), vertex (fun _ ↦ true), ?_, ?_⟩
  · rw [not_compatible_iff_exists_coord]
    exact ⟨0, false, true, rfl, rfl, Bool.false_ne_true⟩
  · ext i
    simp [sup_apply]

/-- On `Fin 2`, there exist two distinct compatible subcubes. -/
theorem exists_ne_compatible_fin_two :
    ∃ c₁ c₂ : Subcube (Fin 2), c₁ ≠ c₂ ∧ c₁.Compatible c₂ := by
  refine ⟨vertex (fun _ ↦ false), ⊤, ?_, compatible_top_right _⟩
  intro h
  have h0 := congrArg (fun c : Subcube (Fin 2) ↦ c 0) h
  simp at h0

/-- Over an infinite coordinate index type, the ambient hypercube `⊤` is not finite-dimensional. -/
theorem not_isFiniteDim_top_of_infinite {ι : Type*} [Infinite ι] :
    ¬ (⊤ : Subcube ι).IsFiniteDim := by
  rw [isFiniteDim_iff, freeSet_top]
  exact Set.infinite_univ

/-- On `ℕ`, there exists a finite-dimensional subcube (for instance, any vertex subcube). -/
theorem exists_isFiniteDim_nat : ∃ c : Subcube ℕ, c.IsFiniteDim :=
  ⟨vertex (fun _ ↦ false), isFiniteDim_vertex _⟩

/-- On `ℕ`, there exists a subcube that is not finite-dimensional. -/
theorem exists_not_isFiniteDim_nat : ∃ c : Subcube ℕ, ¬ c.IsFiniteDim :=
  ⟨⊤, not_isFiniteDim_top_of_infinite⟩

end Witnesses

end Subcube
