module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map

/-!
# Convex Polygon Diagonals, Triangulation Combinatorics, and Lee's Theorem

Combinatorics and combinatorial topology of diagonals and triangulations of a convex `n`-gon,
culminating in Lee's theorem (1989): the simplicial complex of non-crossing diagonal sets
(`polygonDiagonalComplex n`, dual to the `(n - 3)`-associahedron) is a combinatorial
`(n - 4)`-sphere for every `4 ≤ n`.

## Main declarations

- `PreAbstractSimplicialComplex.mem_stellarSubdivision_simplexBoundary_insert_iff`:
  exact face characterization of starring a facet of a simplex boundary at a fresh vertex.
- `PolygonDiagonal`, `PolygonDiagonal.ofPair`, `PolygonDiagonal.Crosses`,
  `PolygonDiagonal.card_polygonDiagonal`, `PolygonDiagonal.rotate`, `PolygonDiagonal.rotateEquiv`,
  `PolygonDiagonal.reflect`, `PolygonDiagonal.reflectEquiv`, `rotateGraphAut`, `reflectGraphAut`:
  convex `n`-gon diagonals, interior crossing, count `n * (n - 3) / 2`, and dihedral symmetries.
- `polygonDiagonalGraph`, `polygonDiagonalComplex`, `card_le_sub_three_of_isClique`,
  `cliqueFree_polygonDiagonalGraph`, `exists_isNClique_sub_three_of_isClique`,
  `exists_common_complement_triangulation`:
  non-crossing graph, Whitney clique precomplex, triangulation size/extension, and flip lemma.
- `isCombinatorialSphere_polygonDiagonalComplex`:
  Lee's theorem (1989) via exact flag-complex stellar subdivisions, plus concrete witnesses at
  `n = 3, 4, 5, 6, 8`.
-/

public section

namespace PreAbstractSimplicialComplex
section SuspensionSphere

/-- Exact face characterization of starring a facet `W` of `simplexBoundary (insert u W)` at a
fresh vertex `v`: `τ` is a face iff it is nonempty, contained in `{u, v} ∪ W`, and contains
neither `{u, v}` nor `W`. -/
theorem mem_stellarSubdivision_simplexBoundary_insert_iff {ι : Type*} [DecidableEq ι]
    {W τ : Finset ι} {u v : ι} (hu : u ∉ W) (hv : v ∉ W) (huv : u ≠ v) (hW : W.Nonempty) :
    τ ∈ stellarSubdivision (simplexBoundary (insert u W)) W v ↔
      τ.Nonempty ∧ τ ⊆ insert u (insert v W) ∧
        ¬ ({u, v} : Finset ι) ⊆ τ ∧ ¬ W ⊆ τ := by
  by_cases hvτ : v ∈ τ
  · rw [← Finset.insert_erase hvτ, insert_mem_stellarSubdivision_iff (Finset.notMem_erase v τ),
      mem_simplexBoundary, Finset.insert_erase hvτ]
    constructor
    · rintro ⟨hWnot, -, hssub⟩
      have hu_not : u ∉ τ.erase v := fun h ↦ hssub.not_subset
        (Finset.insert_subset (Finset.mem_union_left W h) Finset.subset_union_right)
      have her : τ.erase v ⊆ W := fun x hx ↦
        (Finset.mem_insert.mp (hssub.subset (Finset.mem_union_left W hx))).elim
          (fun h ↦ (hu_not (h ▸ hx)).elim) id
      refine ⟨⟨v, hvτ⟩, fun x hx ↦ ?_,
        fun hp ↦ hu_not (Finset.mem_erase.mpr ⟨huv, hp (Finset.mem_insert_self u {v})⟩),
        fun hWτ ↦ hWnot fun x hxW ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ hxW), hWτ hxW⟩⟩
      by_cases hxv : x = v
      · exact hxv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v W)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (her (Finset.mem_erase.mpr ⟨hxv, hx⟩)))
    · rintro ⟨-, hsub, hnotpair, hWnot⟩
      have huτ : u ∉ τ := fun h ↦
        hnotpair (Finset.insert_subset_iff.mpr ⟨h, Finset.singleton_subset_iff.mpr hvτ⟩)
      have her : τ.erase v ⊆ W := fun x hx ↦ by
        have ⟨hxv, hxτ⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hsub hxτ) with rfl | hx'
        · exact (huτ hxτ).elim
        · exact (Finset.mem_insert.mp hx').elim (fun h ↦ (hxv h).elim) id
      rw [Finset.union_eq_right.mpr her]
      exact ⟨fun h ↦ hWnot (h.trans (Finset.erase_subset v τ)), hW, Finset.ssubset_insert hu⟩
  · rw [mem_stellarSubdivision_iff_of_notMem hvτ, mem_simplexBoundary]
    refine ⟨fun ⟨⟨hne, hssub⟩, hWnot⟩ ↦ ⟨hne,
        hssub.subset.trans (Finset.insert_subset_insert u (Finset.subset_insert v W)),
        fun hp ↦ hvτ (hp (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))),
        hWnot⟩, ?_⟩
    rintro ⟨hne, hsub, -, hWnot⟩
    have hsub' : τ ⊆ insert u W := fun x hx ↦ (Finset.mem_insert.mp (hsub hx)).elim
      (· ▸ Finset.mem_insert_self u W)
      (fun hx' ↦ (Finset.mem_insert.mp hx').elim
        (fun h ↦ (hvτ (h ▸ hx)).elim) Finset.mem_insert_of_mem)
    exact ⟨⟨hne, Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub', fun heq ↦ hWnot (heq ▸ Finset.subset_insert u W)⟩⟩, hWnot⟩

end SuspensionSphere
end PreAbstractSimplicialComplex

end

/-! ### Convex Polygon Diagonals, Crossing Relation, and Dihedral Symmetries -/

@[expose] public section

/-- A diagonal of a convex `n`-gon with vertices `0, 1, ..., n - 1` in cyclic order, canonically
represented by its endpoints `lo < hi` that are neither adjacent in the linear order nor the
wrap-around boundary edge `(0, n - 1)`. -/
@[ext]
structure PolygonDiagonal (n : ℕ) where
  /-- The smaller endpoint of the diagonal. -/
  lo : Fin n
  /-- The larger endpoint of the diagonal. -/
  hi : Fin n
  /-- The endpoints are separated by at least one intermediate vertex. -/
  lo_add_one_lt_hi : lo.val + 1 < hi.val
  /-- The diagonal is not the wrap-around boundary edge `(0, n - 1)`. -/
  not_wrap : ¬ (lo.val = 0 ∧ hi.val + 1 = n)
  deriving DecidableEq

namespace PolygonDiagonal

/-- The smaller endpoint is strictly less than the larger endpoint. -/
theorem lo_lt_hi {n : ℕ} (d : PolygonDiagonal n) : d.lo < d.hi :=
  Fin.lt_def.mpr (by have := d.lo_add_one_lt_hi; omega)

/-- The two endpoints of a diagonal are distinct. -/
theorem lo_ne_hi {n : ℕ} (d : PolygonDiagonal n) : d.lo ≠ d.hi := ne_of_lt d.lo_lt_hi

/-- Any polygon admitting a diagonal has at least `4` vertices. -/
theorem four_le {n : ℕ} (d : PolygonDiagonal n) : 4 ≤ n := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap; omega

/-- Polygons with fewer than `4` vertices have no diagonals. -/
theorem isEmpty_of_lt_four {n : ℕ} (hn : n < 4) : IsEmpty (PolygonDiagonal n) :=
  ⟨fun d ↦ by have := d.four_le; omega⟩

section OfPair
variable {n : ℕ} (a b : Fin n) (hsep : a.val + 1 < b.val ∨ b.val + 1 < a.val)
  (hwrap : ¬ (a.val = 0 ∧ b.val + 1 = n) ∧ ¬ (b.val = 0 ∧ a.val + 1 = n))

/-- Construct a `PolygonDiagonal n` from an unordered pair of cyclically non-adjacent distinct
vertices `a, b : Fin n`. -/
def ofPair : PolygonDiagonal n :=
  if h : a.val + 1 < b.val then ⟨a, b, h, hwrap.1⟩ else ⟨b, a, hsep.resolve_left h, hwrap.2⟩

/-- Definitional equation for `PolygonDiagonal.ofPair`. -/
lemma ofPair_def : ofPair a b hsep hwrap =
    if h : a.val + 1 < b.val then ⟨a, b, h, hwrap.1⟩
    else ⟨b, a, hsep.resolve_left h, hwrap.2⟩ := rfl

@[simp, grind =] lemma ofPair_lo_of_lt (h : a.val + 1 < b.val) :
    (ofPair a b hsep hwrap).lo = a := by simp [ofPair_def, h]

@[simp, grind =] lemma ofPair_hi_of_lt (h : a.val + 1 < b.val) :
    (ofPair a b hsep hwrap).hi = b := by simp [ofPair_def, h]

@[simp, grind =] lemma ofPair_lo_of_gt (h : b.val + 1 < a.val) :
    (ofPair a b hsep hwrap).lo = b := by
  have hnot : ¬ (a.val + 1 < b.val) := by omega
  simp [ofPair_def, hnot]

@[simp, grind =] lemma ofPair_hi_of_gt (h : b.val + 1 < a.val) :
    (ofPair a b hsep hwrap).hi = a := by
  have hnot : ¬ (a.val + 1 < b.val) := by omega
  simp [ofPair_def, hnot]

/-- `ofPair` is symmetric in its two endpoint arguments. -/
theorem ofPair_comm :
    ofPair a b hsep hwrap = ofPair b a hsep.symm ⟨hwrap.2, hwrap.1⟩ := by
  rcases hsep with h | h <;> (ext <;> simp [h])

end OfPair

/-- Equivalence between `PolygonDiagonal n` and the subtype of valid endpoint pairs in
`Fin n × Fin n`. -/
def toPairSubtypeEquiv (n : ℕ) :
    PolygonDiagonal n ≃
      {p : Fin n × Fin n // p.1.val + 1 < p.2.val ∧ ¬ (p.1.val = 0 ∧ p.2.val + 1 = n)} where
  toFun d := ⟨(d.lo, d.hi), ⟨d.lo_add_one_lt_hi, d.not_wrap⟩⟩
  invFun p := ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toPairSubtypeEquiv_apply {n : ℕ} (d : PolygonDiagonal n) :
    (toPairSubtypeEquiv n d).val = (d.lo, d.hi) := rfl

/-- `PolygonDiagonal n` is finite for every `n`. -/
instance instFintype (n : ℕ) : Fintype (PolygonDiagonal n) :=
  Fintype.ofEquiv _ (toPairSubtypeEquiv n).symm

/-- Recursive splitting equivalence `PolygonDiagonal (n + 1) ≃ PolygonDiagonal n ⊕ Fin (n - 1)`
for `3 ≤ n`. -/
def succSplitEquiv {n : ℕ} (hn : 3 ≤ n) :
    PolygonDiagonal (n + 1) ≃ PolygonDiagonal n ⊕ Fin (n - 1) where
  toFun d :=
    if hhi : d.hi.val = n then Sum.inr ⟨d.lo.val, by have := d.lo_add_one_lt_hi; omega⟩
    else if hwrap : d.lo.val = 0 ∧ d.hi.val + 1 = n then Sum.inr ⟨0, by omega⟩
    else Sum.inl ⟨⟨d.lo.val, by have := d.lo_add_one_lt_hi; have := d.hi.isLt; omega⟩,
      ⟨d.hi.val, by have := d.hi.isLt; omega⟩, d.lo_add_one_lt_hi, hwrap⟩
  invFun
    | Sum.inl d => ⟨⟨d.lo.val, by omega⟩, ⟨d.hi.val, by omega⟩, d.lo_add_one_lt_hi,
        by simp; have := d.hi.isLt; omega⟩
    | Sum.inr k =>
      if hk : k.val = 0 then
        ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, by simp; omega, by simp; omega⟩
      else ⟨⟨k.val, by omega⟩, ⟨n, by omega⟩, by simp; omega, by simp; omega⟩
  left_inv d := by
    have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap; dsimp only
    split_ifs <;> dsimp only <;> split_ifs <;> (ext <;> dsimp only <;> omega)
  right_inv x := by
    cases x with
    | inl d =>
      have := d.hi.isLt; have h3 := d.not_wrap; dsimp only
      have hne : d.hi.val ≠ n := by omega
      simp only [hne, ↓reduceDIte, h3]
    | inr k =>
      have hklt := k.isLt; dsimp only
      by_cases hk : k.val = 0
      · have h1 : n - 1 ≠ n := by omega
        have h2 : (0 : ℕ) = 0 ∧ n - 1 + 1 = n := by omega
        simp only [hk, ↓reduceDIte, h1, h2]; exact congrArg Sum.inr (Fin.ext hk.symm)
      · simp only [hk, ↓reduceDIte]

/-- Exact diagonal count: a convex `n`-gon has `n * (n - 3) / 2` diagonals. -/
theorem card_polygonDiagonal (n : ℕ) :
    Fintype.card (PolygonDiagonal n) = n * (n - 3) / 2 := by
  induction n with
  | zero => have := isEmpty_of_lt_four (n := 0) (by omega); simp [Fintype.card_eq_zero]
  | succ m ih =>
    by_cases hm : m < 3
    · have := isEmpty_of_lt_four (n := m + 1) (by omega)
      have h0 : m + 1 - 3 = 0 := by omega
      simp [Fintype.card_eq_zero, h0]
    · push Not at hm
      rw [Fintype.card_congr (succSplitEquiv hm), Fintype.card_sum, Fintype.card_fin, ih]
      have hmul : (m + 1) * (m + 1 - 3) = m * (m - 3) + 2 * (m - 1) := by
        rw [show m + 1 - 3 = m - 2 by omega]
        zify [show 3 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- Two diagonals of a convex `n`-gon cross in the interior iff their endpoints strictly alternate
around the boundary cycle. -/
def Crosses {n : ℕ} (d₁ d₂ : PolygonDiagonal n) : Prop :=
  (d₁.lo.val < d₂.lo.val ∧ d₂.lo.val < d₁.hi.val ∧ d₁.hi.val < d₂.hi.val) ∨
  (d₂.lo.val < d₁.lo.val ∧ d₁.lo.val < d₂.hi.val ∧ d₂.hi.val < d₁.hi.val)

/-- Definitional equation for `PolygonDiagonal.Crosses`. -/
lemma crosses_def {n : ℕ} (d₁ d₂ : PolygonDiagonal n) :
    d₁.Crosses d₂ =
      ((d₁.lo.val < d₂.lo.val ∧ d₂.lo.val < d₁.hi.val ∧ d₁.hi.val < d₂.hi.val) ∨
        (d₂.lo.val < d₁.lo.val ∧ d₁.lo.val < d₂.hi.val ∧ d₂.hi.val < d₁.hi.val)) :=
  rfl

/-- Characterization of interior crossing of two diagonals. -/
lemma crosses_iff {n : ℕ} {d₁ d₂ : PolygonDiagonal n} :
    d₁.Crosses d₂ ↔
      (d₁.lo.val < d₂.lo.val ∧ d₂.lo.val < d₁.hi.val ∧ d₁.hi.val < d₂.hi.val) ∨
        (d₂.lo.val < d₁.lo.val ∧ d₁.lo.val < d₂.hi.val ∧ d₂.hi.val < d₁.hi.val) :=
  Iff.rfl

/-- Decidability of the crossing relation `PolygonDiagonal.Crosses`. -/
instance instDecidableRelCrosses {n : ℕ} : DecidableRel (Crosses (n := n)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Crossing is symmetric. -/
theorem crosses_comm {n : ℕ} {d₁ d₂ : PolygonDiagonal n} :
    d₁.Crosses d₂ ↔ d₂.Crosses d₁ := or_comm

/-- Symmetric implication for `PolygonDiagonal.Crosses`. -/
theorem Crosses.symm {n : ℕ} {d₁ d₂ : PolygonDiagonal n} (h : d₁.Crosses d₂) :
    d₂.Crosses d₁ := crosses_comm.mp h

/-- No diagonal crosses itself. -/
@[simp] theorem not_crosses_self {n : ℕ} (d : PolygonDiagonal n) : ¬ d.Crosses d := by
  rw [crosses_iff]; omega

/-- Crossing diagonals are distinct. -/
theorem Crosses.ne {n : ℕ} {d₁ d₂ : PolygonDiagonal n} (h : d₁.Crosses d₂) :
    d₁ ≠ d₂ := fun heq ↦ not_crosses_self d₁ (heq ▸ h)

/-- Rotate a diagonal by `+1 (mod n)` around the boundary cycle of the convex `n`-gon. -/
def rotate {n : ℕ} (d : PolygonDiagonal n) : PolygonDiagonal n :=
  if h : d.hi.val + 1 < n then
    ⟨⟨d.lo.val + 1, by have := d.lo_add_one_lt_hi; omega⟩, ⟨d.hi.val + 1, h⟩,
      by simp; have := d.lo_add_one_lt_hi; omega, by simp⟩
  else
    ⟨⟨0, by have := d.four_le; omega⟩,
      ⟨d.lo.val + 1, by have := d.lo_add_one_lt_hi; have := d.hi.isLt; omega⟩,
      by simp; have := d.not_wrap; have := d.hi.isLt; omega,
      by simp; have := d.lo_add_one_lt_hi; have := d.hi.isLt; omega⟩

/-- Rotate a diagonal by `-1 (mod n)` around the boundary cycle of the convex `n`-gon. -/
def rotateInv {n : ℕ} (d : PolygonDiagonal n) : PolygonDiagonal n :=
  if h : d.lo.val = 0 then
    ⟨⟨d.hi.val - 1, by have := d.hi.isLt; omega⟩, ⟨n - 1, by have := d.four_le; omega⟩,
      by simp; have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap; omega,
      by simp; have := d.lo_add_one_lt_hi; omega⟩
  else
    ⟨⟨d.lo.val - 1, by have := d.lo.isLt; omega⟩,
      ⟨d.hi.val - 1, by have := d.hi.isLt; omega⟩,
      by simp; have := d.lo_add_one_lt_hi; omega,
      by simp; have := d.lo_add_one_lt_hi; have := d.hi.isLt; omega⟩

@[simp] theorem rotateInv_rotate {n : ℕ} (d : PolygonDiagonal n) : d.rotate.rotateInv = d := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  by_cases h : d.hi.val + 1 < n
  · simp only [rotate, h, ↓reduceDIte, rotateInv, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    ext <;> dsimp only <;> omega
  · simp only [rotate, h, ↓reduceDIte, rotateInv]
    ext <;> dsimp only <;> omega

@[simp] theorem rotate_rotateInv {n : ℕ} (d : PolygonDiagonal n) : d.rotateInv.rotate = d := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  by_cases h : d.lo.val = 0
  · simp only [rotateInv, h, ↓reduceDIte, rotate]
    split_ifs <;> (ext <;> dsimp only <;> omega)
  · simp only [rotateInv, h, ↓reduceDIte, rotate]
    split_ifs <;> (ext <;> dsimp only <;> omega)

/-- Cyclic rotation `+1 (mod n)` as a bijection on `PolygonDiagonal n`. -/
def rotateEquiv (n : ℕ) : PolygonDiagonal n ≃ PolygonDiagonal n :=
  ⟨rotate, rotateInv, rotateInv_rotate, rotate_rotateInv⟩

/-- Definitional equation for `PolygonDiagonal.rotateEquiv`. -/
lemma rotateEquiv_def (n : ℕ) :
    rotateEquiv n = ⟨rotate, rotateInv, rotateInv_rotate, rotate_rotateInv⟩ := rfl

@[simp, grind =] lemma rotateEquiv_apply {n : ℕ} (d : PolygonDiagonal n) :
    rotateEquiv n d = d.rotate := rfl

@[simp, grind =] lemma rotateEquiv_symm_apply {n : ℕ} (d : PolygonDiagonal n) :
    (rotateEquiv n).symm d = d.rotateInv := rfl

/-- Cyclic rotation preserves and reflects diagonal crossing. -/
@[simp] theorem crosses_rotate_iff {n : ℕ} {d₁ d₂ : PolygonDiagonal n} :
    d₁.rotate.Crosses d₂.rotate ↔ d₁.Crosses d₂ := by
  have := d₁.lo_add_one_lt_hi; have := d₁.hi.isLt; have := d₁.not_wrap
  have := d₂.lo_add_one_lt_hi; have := d₂.hi.isLt; have := d₂.not_wrap
  simp only [rotate, crosses_iff]; split_ifs <;> simp <;> omega

/-- Reflect a diagonal across the polygon symmetry axis sending `i ↦ n - 1 - i`. -/
def reflect {n : ℕ} (d : PolygonDiagonal n) : PolygonDiagonal n where
  lo := ⟨n - 1 - d.hi.val, by have := d.four_le; omega⟩
  hi := ⟨n - 1 - d.lo.val, by have := d.four_le; omega⟩
  lo_add_one_lt_hi := by have := d.lo_add_one_lt_hi; have := d.hi.isLt; simp; omega
  not_wrap := by have := d.not_wrap; have := d.hi.isLt; simp; omega

@[simp] theorem reflect_reflect {n : ℕ} (d : PolygonDiagonal n) : d.reflect.reflect = d := by
  have := d.hi.isLt; have := d.lo.isLt; ext <;> simp [reflect] <;> omega

/-- Reflection `i ↦ n - 1 - i` as an involutive bijection on `PolygonDiagonal n`. -/
def reflectEquiv (n : ℕ) : PolygonDiagonal n ≃ PolygonDiagonal n :=
  ⟨reflect, reflect, reflect_reflect, reflect_reflect⟩

/-- Definitional equation for `PolygonDiagonal.reflectEquiv`. -/
lemma reflectEquiv_def (n : ℕ) :
    reflectEquiv n = ⟨reflect, reflect, reflect_reflect, reflect_reflect⟩ := rfl

@[simp, grind =] lemma reflectEquiv_apply {n : ℕ} (d : PolygonDiagonal n) :
    reflectEquiv n d = d.reflect := rfl

@[simp, grind =] lemma reflectEquiv_symm_apply {n : ℕ} (d : PolygonDiagonal n) :
    (reflectEquiv n).symm d = d.reflect := rfl

/-- Reflection preserves and reflects diagonal crossing. -/
@[simp] theorem crosses_reflect_iff {n : ℕ} {d₁ d₂ : PolygonDiagonal n} :
    d₁.reflect.Crosses d₂.reflect ↔ d₁.Crosses d₂ := by
  have := d₁.hi.isLt; have := d₁.lo.isLt; have := d₂.hi.isLt; have := d₂.lo.isLt
  simp only [crosses_iff, reflect]; omega

end PolygonDiagonal

/-! ### Non-Crossing Graph, Diagonal Complex, and Triangulation Combinatorics -/

/-- The non-crossing graph on diagonals of a convex `n`-gon: two diagonals are adjacent iff they
are distinct and do not cross in the interior. -/
def polygonDiagonalGraph (n : ℕ) : SimpleGraph (PolygonDiagonal n) where
  Adj d₁ d₂ := d₁ ≠ d₂ ∧ ¬ d₁.Crosses d₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 hc.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `polygonDiagonalGraph`. -/
lemma polygonDiagonalGraph_def (n : ℕ) :
    polygonDiagonalGraph n =
      { Adj := fun d₁ d₂ ↦ d₁ ≠ d₂ ∧ ¬ d₁.Crosses d₂
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 hc.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `polygonDiagonalGraph`. -/
@[simp, grind =] lemma polygonDiagonalGraph_adj_iff {n : ℕ} {d₁ d₂ : PolygonDiagonal n} :
    (polygonDiagonalGraph n).Adj d₁ d₂ ↔ d₁ ≠ d₂ ∧ ¬ d₁.Crosses d₂ := Iff.rfl

/-- Decidability of adjacency in `polygonDiagonalGraph n`. -/
instance instDecidableRelPolygonDiagonalGraph {n : ℕ} :
    DecidableRel (polygonDiagonalGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The crossing graph on diagonals of a convex `n`-gon: two diagonals are adjacent iff they
strictly cross in the interior. -/
def polygonDiagonalCrossingGraph (n : ℕ) : SimpleGraph (PolygonDiagonal n) where
  Adj d₁ d₂ := d₁.Crosses d₂
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun d ↦ d.not_crosses_self⟩

/-- Definitional equation for `polygonDiagonalCrossingGraph`. -/
lemma polygonDiagonalCrossingGraph_def (n : ℕ) :
    polygonDiagonalCrossingGraph n =
      { Adj := fun d₁ d₂ ↦ d₁.Crosses d₂
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun d ↦ d.not_crosses_self⟩ } := rfl

/-- Adjacency characterization for `polygonDiagonalCrossingGraph`. -/
@[simp, grind =] lemma polygonDiagonalCrossingGraph_adj_iff {n : ℕ}
    {d₁ d₂ : PolygonDiagonal n} :
    (polygonDiagonalCrossingGraph n).Adj d₁ d₂ ↔ d₁.Crosses d₂ := Iff.rfl

/-- Decidability of adjacency in `polygonDiagonalCrossingGraph n`. -/
instance instDecidableRelPolygonDiagonalCrossingGraph {n : ℕ} :
    DecidableRel (polygonDiagonalCrossingGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (PolygonDiagonal.Crosses _ _))

/-- The crossing graph is the graph complement of the non-crossing graph `polygonDiagonalGraph`. -/
theorem polygonDiagonalCrossingGraph_eq_compl (n : ℕ) :
    polygonDiagonalCrossingGraph n = (polygonDiagonalGraph n)ᶜ := by
  ext d₁ d₂
  simp only [polygonDiagonalCrossingGraph_adj_iff, SimpleGraph.compl_adj,
    polygonDiagonalGraph_adj_iff, not_and, not_not]
  exact ⟨fun hc ↦ ⟨hc.ne, fun _ ↦ hc⟩, fun ⟨hne, h⟩ ↦ h hne⟩

/-- Cyclic rotation `+1 (mod n)` as a graph automorphism of `polygonDiagonalGraph n`. -/
def rotateGraphAut (n : ℕ) : polygonDiagonalGraph n ≃g polygonDiagonalGraph n where
  toEquiv := PolygonDiagonal.rotateEquiv n
  map_rel_iff' := by
    intro d₁ d₂
    simp only [polygonDiagonalGraph_adj_iff, PolygonDiagonal.rotateEquiv_apply, ne_eq,
      PolygonDiagonal.crosses_rotate_iff]
    exact and_congr_left fun _ ↦ (PolygonDiagonal.rotateEquiv n).injective.eq_iff.not

/-- Definitional equation for `rotateGraphAut`. -/
lemma rotateGraphAut_def (n : ℕ) :
    (rotateGraphAut n).toEquiv = PolygonDiagonal.rotateEquiv n := rfl

@[simp, grind =] lemma rotateGraphAut_apply {n : ℕ} (d : PolygonDiagonal n) :
    rotateGraphAut n d = d.rotate := rfl

@[simp, grind =] lemma rotateGraphAut_symm_apply {n : ℕ} (d : PolygonDiagonal n) :
    (rotateGraphAut n).symm d = d.rotateInv := rfl

/-- Reflection `i ↦ n - 1 - i` as a graph automorphism of `polygonDiagonalGraph n`. -/
def reflectGraphAut (n : ℕ) : polygonDiagonalGraph n ≃g polygonDiagonalGraph n where
  toEquiv := PolygonDiagonal.reflectEquiv n
  map_rel_iff' := by
    intro d₁ d₂
    simp only [polygonDiagonalGraph_adj_iff, PolygonDiagonal.reflectEquiv_apply, ne_eq,
      PolygonDiagonal.crosses_reflect_iff]
    exact and_congr_left fun _ ↦ (PolygonDiagonal.reflectEquiv n).injective.eq_iff.not

/-- Definitional equation for `reflectGraphAut`. -/
lemma reflectGraphAut_def (n : ℕ) :
    (reflectGraphAut n).toEquiv = PolygonDiagonal.reflectEquiv n := rfl

@[simp, grind =] lemma reflectGraphAut_apply {n : ℕ} (d : PolygonDiagonal n) :
    reflectGraphAut n d = d.reflect := rfl

@[simp, grind =] lemma reflectGraphAut_symm_apply {n : ℕ} (d : PolygonDiagonal n) :
    (reflectGraphAut n).symm d = d.reflect := rfl

/-- The simplicial precomplex of nonempty non-crossing sets of diagonals of a convex `n`-gon
(dual to the `(n - 3)`-dimensional associahedron). -/
def polygonDiagonalComplex (n : ℕ) : PreAbstractSimplicialComplex (PolygonDiagonal n) :=
  (polygonDiagonalGraph n).cliqueComplex.toPreAbstractSimplicialComplex

/-- Definitional equation for `polygonDiagonalComplex`. -/
lemma polygonDiagonalComplex_def (n : ℕ) :
    polygonDiagonalComplex n =
      (polygonDiagonalGraph n).cliqueComplex.toPreAbstractSimplicialComplex := rfl

/-- Membership characterization for `polygonDiagonalComplex n`: a finite set of diagonals is a
face iff it is nonempty and pairwise non-crossing. -/
@[simp, grind =] theorem mem_polygonDiagonalComplex_iff
    {n : ℕ} {σ : Finset (PolygonDiagonal n)} :
    σ ∈ polygonDiagonalComplex n ↔
      σ.Nonempty ∧ (polygonDiagonalGraph n).IsClique (σ : Set (PolygonDiagonal n)) :=
  SimpleGraph.mem_cliqueComplex_iff

end

public section

section TriangulationCombinatorics

private def liftInner {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) : PolygonDiagonal n where
  lo := ⟨e.lo.val + d.lo.val, by
    have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := d.hi.isLt; omega⟩
  hi := ⟨e.hi.val + d.lo.val, by have := e.hi.isLt; have := d.hi.isLt; omega⟩
  lo_add_one_lt_hi := by simp; have := e.lo_add_one_lt_hi; omega
  not_wrap := by
    simp only; rintro ⟨h1, h2⟩; have := d.not_wrap; have := e.hi.isLt; have := d.hi.isLt; omega

private def liftOuter {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) : PolygonDiagonal n where
  lo := ⟨if e.lo.val ≤ d.lo.val then e.lo.val else e.lo.val + (d.hi.val - d.lo.val - 1), by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; have := e.hi.isLt
    have := d.hi.isLt; split_ifs <;> omega⟩
  hi := ⟨if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val + (d.hi.val - d.lo.val - 1), by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; have := e.hi.isLt
    have := d.hi.isLt; split_ifs <;> omega⟩
  lo_add_one_lt_hi := by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; simp only; split_ifs <;> omega
  not_wrap := by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi
    have := e.not_wrap; have := d.not_wrap; have := d.hi.isLt; simp only; split_ifs <;> omega

private lemma liftInner_props {n : ℕ} (d : PolygonDiagonal n) :
    Function.Injective (liftInner d) ∧
    (∀ e₁ e₂, (liftInner d e₁).Crosses (liftInner d e₂) ↔ e₁.Crosses e₂) ∧
    (∀ e, liftInner d e ≠ d ∧ ¬ d.Crosses (liftInner d e)) := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e₁ e₂ ↦ ?_, fun e ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [liftInner] at h1 h2; ext <;> omega
  · simp only [PolygonDiagonal.crosses_iff, liftInner]; omega
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    have := e.not_wrap; have := d.lo_add_one_lt_hi; simp only [liftInner] at h1 h2; omega
  · have := e.hi.isLt; simp only [PolygonDiagonal.crosses_iff, liftInner]; omega

private lemma liftOuter_props {n : ℕ} (d : PolygonDiagonal n) :
    Function.Injective (liftOuter d) ∧
    (∀ e₁ e₂, (liftOuter d e₁).Crosses (liftOuter d e₂) ↔ e₁.Crosses e₂) ∧
    (∀ e, liftOuter d e ≠ d ∧ ¬ d.Crosses (liftOuter d e)) := by
  have := d.lo_add_one_lt_hi
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e₁ e₂ ↦ ?_, fun e ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [liftOuter] at h1 h2; ext <;> split_ifs at h1 h2 <;> omega
  · have := e₁.lo_add_one_lt_hi; have := e₂.lo_add_one_lt_hi
    simp only [PolygonDiagonal.crosses_iff, liftOuter]; split_ifs <;> omega
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    have := e.lo_add_one_lt_hi; simp only [liftOuter] at h1 h2; split_ifs at h1 h2 <;> omega
  · have := e.lo_add_one_lt_hi
    simp only [PolygonDiagonal.crosses_iff, liftOuter]; split_ifs <;> omega

private lemma liftInner_liftOuter_sep {n : ℕ} (d : PolygonDiagonal n)
    (e₁ : PolygonDiagonal (d.hi.val - d.lo.val + 1))
    (e₂ : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) :
    liftInner d e₁ ≠ liftOuter d e₂ ∧ ¬ (liftInner d e₁).Crosses (liftOuter d e₂) := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := e₁.lo_add_one_lt_hi
  have := e₁.hi.isLt; have := e₁.not_wrap; have := e₂.lo_add_one_lt_hi
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [liftInner, liftOuter] at h1 h2; split_ifs at h1 h2 <;> omega
  · simp only [PolygonDiagonal.crosses_iff, liftInner, liftOuter]; split_ifs <;> omega

private lemma exists_liftInner_or_liftOuter {n : ℕ} {d e : PolygonDiagonal n}
    (hne : e ≠ d) (hnc : ¬ d.Crosses e) :
    (∃ e₁, liftInner d e₁ = e) ∨ (∃ e₂, liftOuter d e₂ = e) := by
  rw [PolygonDiagonal.crosses_iff] at hnc
  have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
  have he1 := e.lo_add_one_lt_hi; have he2 := e.hi.isLt; have he3 := e.not_wrap
  have hneq : ¬ (e.lo.val = d.lo.val ∧ e.hi.val = d.hi.val) :=
    fun ⟨h1, h2⟩ ↦ hne (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
  by_cases hin : d.lo.val ≤ e.lo.val ∧ e.hi.val ≤ d.hi.val
  · exact Or.inl ⟨⟨⟨e.lo.val - d.lo.val, by omega⟩, ⟨e.hi.val - d.lo.val, by omega⟩,
      by simp; omega, by simp; omega⟩, by ext <;> simp [liftInner] <;> omega⟩
  · exact Or.inr ⟨⟨⟨if e.lo.val ≤ d.lo.val then e.lo.val
        else e.lo.val - (d.hi.val - d.lo.val - 1), by split_ifs <;> omega⟩,
      ⟨if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val - (d.hi.val - d.lo.val - 1),
        by split_ifs <;> omega⟩,
      by simp only; split_ifs <;> omega, by simp only; split_ifs <;> omega⟩,
      by ext <;> simp only [liftOuter] <;> split_ifs <;> omega⟩

private lemma isClique_pullback_lift {n m : ℕ} {S : Finset (PolygonDiagonal n)}
    (f : PolygonDiagonal m → PolygonDiagonal n)
    (hinj : Function.Injective f) (hcr : ∀ a b, (f a).Crosses (f b) ↔ a.Crosses b)
    (hcl : (polygonDiagonalGraph n).IsClique (S : Set _)) :
    (polygonDiagonalGraph m).IsClique ((Finset.univ.filter (f · ∈ S) : Finset _) : Set _) :=
  fun e₁ he₁ e₂ he₂ hne ↦
    ⟨hne, fun hc ↦ (hcl (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
      (hinj.ne hne)).2 ((hcr e₁ e₂).mpr hc)⟩

/-- Every non-crossing set of diagonals of a convex `n`-gon has cardinality at most `n - 3`. -/
theorem card_le_sub_three_of_isClique {n : ℕ} {P : Finset (PolygonDiagonal n)}
    (hP : (polygonDiagonalGraph n).IsClique (P : Set (PolygonDiagonal n))) :
    P.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hne : P.Nonempty
    · obtain ⟨d, hdP⟩ := hne
      let n₁ := d.hi.val - d.lo.val + 1; let n₂ := n - (d.hi.val - d.lo.val) + 1
      have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
      let P₁ : Finset (PolygonDiagonal n₁) := Finset.univ.filter (liftInner d · ∈ P.erase d)
      let P₂ : Finset (PolygonDiagonal n₂) := Finset.univ.filter (liftOuter d · ∈ P.erase d)
      have hPe := hP.subset (Finset.coe_subset.mpr (Finset.erase_subset d P))
      have hsub : P.erase d ⊆ P₁.image (liftInner d) ∪ P₂.image (liftOuter d) := by
        intro e he
        have ⟨hed, heP⟩ := Finset.mem_erase.mp he
        rcases exists_liftInner_or_liftOuter hed (hP hdP heP hed.symm).2 with
          ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
        · exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
      have hcard_er : (P.erase d).card ≤ P₁.card + P₂.card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (add_le_add Finset.card_image_le Finset.card_image_le))
      have h1 : P₁.card ≤ n₁ - 3 := ih n₁ (by omega)
        (isClique_pullback_lift _ (liftInner_props d).1 (liftInner_props d).2.1 hPe)
      have h2 : P₂.card ≤ n₂ - 3 := ih n₂ (by omega)
        (isClique_pullback_lift _ (liftOuter_props d).1 (liftOuter_props d).2.1 hPe)
      have hcardP : P.card = (P.erase d).card + 1 := (Finset.card_erase_add_one hdP).symm
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- For `3 ≤ n`, the non-crossing graph `polygonDiagonalGraph n` has no `(n - 2)`-clique. -/
theorem cliqueFree_polygonDiagonalGraph {n : ℕ} (hn : 3 ≤ n) :
    (polygonDiagonalGraph n).CliqueFree (n - 2) := fun _ hP ↦ by
  have := card_le_sub_three_of_isClique hP.isClique; have := hP.card_eq; omega

/-- Every non-crossing set `S` of diagonals of a convex `n`-gon extends to a full triangulation
(an `(n - 3)`-clique of `polygonDiagonalGraph n`). -/
theorem exists_isNClique_sub_three_of_isClique {n : ℕ} {S : Finset (PolygonDiagonal n)}
    (hS : (polygonDiagonalGraph n).IsClique (S : Set (PolygonDiagonal n))) :
    ∃ P : Finset (PolygonDiagonal n),
      S ⊆ P ∧ (polygonDiagonalGraph n).IsNClique (n - 3) P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n < 4
    · have := PolygonDiagonal.isEmpty_of_lt_four hn4
      rw [Finset.eq_empty_of_isEmpty S]; exact ⟨∅, Finset.Subset.rfl, by simp, by simp; omega⟩
    · push Not at hn4
      obtain ⟨d, hdcl⟩ : ∃ d : PolygonDiagonal n,
          (polygonDiagonalGraph n).IsClique ((insert d S : Finset _) : Set _) := by
        by_cases hSne : S.Nonempty
        · obtain ⟨d, hdS⟩ := hSne; exact ⟨d, by rwa [Finset.insert_eq_of_mem hdS]⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
          exact ⟨⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp, by simp; omega⟩, by simp⟩
      let S' := insert d S
      let n₁ := d.hi.val - d.lo.val + 1; let n₂ := n - (d.hi.val - d.lo.val) + 1
      have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
      let S₁ : Finset (PolygonDiagonal n₁) := Finset.univ.filter (liftInner d · ∈ S'.erase d)
      let S₂ : Finset (PolygonDiagonal n₂) := Finset.univ.filter (liftOuter d · ∈ S'.erase d)
      have hSe := hdcl.subset (Finset.coe_subset.mpr (Finset.erase_subset d S'))
      have ⟨hinj₁, hcr₁, hself₁⟩ := liftInner_props d
      have ⟨hinj₂, hcr₂, hself₂⟩ := liftOuter_props d
      obtain ⟨P₁, hS₁P₁, hP₁cl⟩ :=
        ih n₁ (by omega) (isClique_pullback_lift _ hinj₁ hcr₁ hSe)
      obtain ⟨P₂, hS₂P₂, hP₂cl⟩ :=
        ih n₂ (by omega) (isClique_pullback_lift _ hinj₂ hcr₂ hSe)
      let P := insert d (P₁.image (liftInner d) ∪ P₂.image (liftOuter d))
      have hdnot : d ∉ P₁.image (liftInner d) ∪ P₂.image (liftOuter d) := by
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨fun e _ ↦ (hself₁ e).1, fun e _ ↦ (hself₂ e).1⟩
      have hdisj : Disjoint (P₁.image (liftInner d)) (P₂.image (liftOuter d)) :=
        Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
          obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hx₂
          exact (liftInner_liftOuter_sep d e₁ e₂).1 heq.symm
      refine ⟨P, fun e heS ↦ ?_, fun x hx y hy hxy ↦ ⟨hxy, ?_⟩, ?_⟩
      · by_cases hed : e = d
        · exact hed ▸ Finset.mem_insert_self d _
        · have heS' : e ∈ S'.erase d :=
            Finset.mem_erase.mpr ⟨hed, Finset.mem_insert_of_mem heS⟩
          have hnc :=
            (hdcl (Finset.mem_insert_self d S) (Finset.mem_insert_of_mem heS) (Ne.symm hed)).2
          refine Finset.mem_insert_of_mem ?_
          rcases exists_liftInner_or_liftOuter hed hnc with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (hS₁P₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS'⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (hS₂P₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS'⟩)))
      · simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          at hx hy
        rcases hx with hxd | ⟨e₁, he₁, hxe⟩ | ⟨e₁, he₁, hxe⟩ <;>
          rcases hy with hyd | ⟨e₂, he₂, hye⟩ | ⟨e₂, he₂, hye⟩
        · exact (hxy (hxd.trans hyd.symm)).elim
        · rw [hxd, ← hye]; exact (hself₁ e₂).2
        · rw [hxd, ← hye]; exact (hself₂ e₂).2
        · rw [hyd, ← hxe]; exact fun hc ↦ (hself₁ e₁).2 hc.symm
        · rw [← hxe, ← hye, hcr₁]
          exact (hP₁cl.isClique he₁ he₂
            fun h ↦ hxy (hxe.symm.trans ((congrArg _ h).trans hye))).2
        · rw [← hxe, ← hye]; exact (liftInner_liftOuter_sep d e₁ e₂).2
        · rw [hyd, ← hxe]; exact fun hc ↦ (hself₂ e₁).2 hc.symm
        · rw [← hxe, ← hye]; exact fun hc ↦ (liftInner_liftOuter_sep d e₂ e₁).2 hc.symm
        · rw [← hxe, ← hye, hcr₂]
          exact (hP₂cl.isClique he₁ he₂
            fun h ↦ hxy (hxe.symm.trans ((congrArg _ h).trans hye))).2
      · rw [Finset.card_insert_of_notMem hdnot, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
          hP₁cl.card_eq, hP₂cl.card_eq]
        omega

private lemma exists_common_complement_triangulation_of_lt {n : ℕ} {d₁ d₂ : PolygonDiagonal n}
    (h : d₁.lo.val < d₂.lo.val ∧ d₂.lo.val < d₁.hi.val ∧ d₁.hi.val < d₂.hi.val) :
    ∃ P₁ P₂ : Finset (PolygonDiagonal n),
      (polygonDiagonalGraph n).IsNClique (n - 3) P₁ ∧
      (polygonDiagonalGraph n).IsNClique (n - 3) P₂ ∧
      d₁ ∈ P₁ ∧ d₂ ∈ P₂ ∧ P₁.erase d₁ = P₂.erase d₂ := by
  let isQ (q : PolygonDiagonal n) : Prop :=
    (q.lo.val = d₁.lo.val ∧ q.hi.val = d₂.lo.val) ∨
    (q.lo.val = d₂.lo.val ∧ q.hi.val = d₁.hi.val) ∨
    (q.lo.val = d₁.hi.val ∧ q.hi.val = d₂.hi.val) ∨
    (q.lo.val = d₁.lo.val ∧ q.hi.val = d₂.hi.val)
  let Q : Finset (PolygonDiagonal n) := Finset.univ.filter isQ
  have hQcl : (polygonDiagonalGraph n).IsClique ((insert d₁ Q : Finset _) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Q, isQ] at hx hy
    refine ⟨hxy, ?_⟩; rw [PolygonDiagonal.crosses_iff]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
  obtain ⟨P₁, hsub, hP₁⟩ := exists_isNClique_sub_three_of_isClique hQcl
  have hd₁P₁ : d₁ ∈ P₁ := hsub (Finset.mem_insert_self d₁ Q)
  have hno_cross_d₂ : ∀ x ∈ P₁.erase d₁, ¬ x.Crosses d₂ := fun x hx hxc ↦ by
    have ⟨hxd₁, hxP₁⟩ := Finset.mem_erase.mp hx
    have hx_nc_d₁ := (hP₁.isClique hxP₁ hd₁P₁ hxd₁).2
    have hq_nc : ∀ (a b : Fin n) (h1 : a.val + 1 < b.val) (h2 : ¬ (a.val = 0 ∧ b.val + 1 = n)),
        isQ ⟨a, b, h1, h2⟩ → ¬ x.Crosses ⟨a, b, h1, h2⟩ := fun a b h1 h2 hq ↦ by
      let q : PolygonDiagonal n := ⟨a, b, h1, h2⟩
      have hqP₁ := hsub (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩))
      exact if hxq : x = q then hxq ▸ PolygonDiagonal.not_crosses_self x
        else (hP₁.isClique hxP₁ hqP₁ hxq).2
    have := x.lo.isLt; have := x.hi.isLt; have := d₂.hi.isLt
    have hneq : ¬ (x.lo.val = d₁.lo.val ∧ x.hi.val = d₁.hi.val) :=
      fun ⟨h1, h2⟩ ↦ hxd₁ (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
    rw [PolygonDiagonal.crosses_iff] at hxc hx_nc_d₁
    by_cases h1 : d₁.lo.val < x.lo.val ∧ x.lo.val < d₂.lo.val ∧ x.hi.val = d₁.hi.val
    · exact hq_nc d₁.lo d₂.lo (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
        (by rw [PolygonDiagonal.crosses_iff]; dsimp only; omega)
    by_cases h2 : x.lo.val < d₂.lo.val ∧ d₂.lo.val < x.hi.val ∧ x.hi.val < d₁.hi.val
    · exact hq_nc d₂.lo d₁.hi (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (by rw [PolygonDiagonal.crosses_iff]; dsimp only; omega)
    by_cases h3 : (d₁.hi.val < x.lo.val ∧ x.lo.val < d₂.hi.val ∧ d₂.hi.val < x.hi.val) ∨
        (x.lo.val = d₁.lo.val ∧ d₁.hi.val < x.hi.val ∧ x.hi.val < d₂.hi.val)
    · exact hq_nc d₁.hi d₂.hi (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (by rw [PolygonDiagonal.crosses_iff]; dsimp only; rcases h3 with h3 | h3 <;> omega)
    · exact hq_nc d₁.lo d₂.hi (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        (by rw [PolygonDiagonal.crosses_iff]; dsimp only; omega)
  have hd₂_not : d₂ ∉ P₁.erase d₁ := fun hm ↦
    (hP₁.isClique hd₁P₁ (Finset.mem_of_mem_erase hm)
      (PolygonDiagonal.Crosses.ne (Or.inl h))).2 (Or.inl h)
  have hcl₂ :
      (polygonDiagonalGraph n).IsClique ((insert d₂ (P₁.erase d₁) : Finset _) : Set _) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hd₂_not]
    exact ⟨hP₁.isClique.subset (Finset.coe_subset.mpr (Finset.erase_subset d₁ P₁)),
      fun x hx ↦ ⟨fun hxd ↦ hd₂_not (hxd ▸ hx),
        fun hc ↦ hno_cross_d₂ x hx hc.symm⟩⟩
  exact ⟨P₁, insert d₂ (P₁.erase d₁), hP₁,
    ⟨hcl₂, by rw [Finset.card_insert_of_notMem hd₂_not, Finset.card_erase_add_one hd₁P₁,
      hP₁.card_eq]⟩,
    hd₁P₁, Finset.mem_insert_self d₂ _, (Finset.erase_insert hd₂_not).symm⟩

/-- Flip lemma for crossing diagonals: whenever `d₁` and `d₂` cross, there exist two
triangulations `P₁` and `P₂` containing `d₁` and `d₂` respectively and sharing the same
`n - 4` remaining diagonals. -/
theorem exists_common_complement_triangulation {n : ℕ} {d₁ d₂ : PolygonDiagonal n}
    (h : d₁.Crosses d₂) :
    ∃ P₁ P₂ : Finset (PolygonDiagonal n),
      (polygonDiagonalGraph n).IsNClique (n - 3) P₁ ∧
      (polygonDiagonalGraph n).IsNClique (n - 3) P₂ ∧
      d₁ ∈ P₁ ∧ d₂ ∈ P₂ ∧ P₁.erase d₁ = P₂.erase d₂ := by
  rcases PolygonDiagonal.crosses_iff.mp h with hlt | hgt
  · exact exists_common_complement_triangulation_of_lt hlt
  · obtain ⟨P₂, P₁, hP₂, hP₁, hd₂, hd₁, heq⟩ :=
      exists_common_complement_triangulation_of_lt hgt
    exact ⟨P₁, P₂, hP₁, hP₂, hd₁, hd₂, heq.symm⟩

end TriangulationCombinatorics

/-! ### Lee's Theorem (1989): `polygonDiagonalComplex n` is a Combinatorial `(n - 4)`-Sphere -/

section LeesTheorem

/-- Base case `n = 4`: the diagonal complex of a quadrilateral is the `0`-sphere on its two
crossing diagonals `(0, 2)` and `(1, 3)`. -/
theorem isCombinatorialSphere_polygonDiagonalComplex_four :
    PreAbstractSimplicialComplex.IsCombinatorialSphere (polygonDiagonalComplex 4) 0 := by
  let d₀ : PolygonDiagonal 4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide⟩
  let d₁ : PolygonDiagonal 4 := ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, by decide⟩
  have hne : d₀ ≠ d₁ := by decide
  have hall : ∀ d : PolygonDiagonal 4, d = d₀ ∨ d = d₁ := fun d ↦ by
    have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
    rcases (by omega : (d.lo.val = 0 ∧ d.hi.val = 2) ∨ (d.lo.val = 1 ∧ d.hi.val = 3)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2)),
      Or.inr (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))]
  have heq : polygonDiagonalComplex 4 =
      PreAbstractSimplicialComplex.simplexBoundary ({d₀, d₁} : Finset (PolygonDiagonal 4)) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_polygonDiagonalComplex_iff, PreAbstractSimplicialComplex.mem_simplexBoundary]
    refine ⟨fun ⟨hσne, hcl⟩ ↦ ⟨hσne, Finset.ssubset_iff_subset_ne.mpr
      ⟨fun d _ ↦ by rcases hall d with rfl | rfl <;> simp, fun hfull ↦
        (hcl (hfull ▸ Finset.mem_insert_self d₀ {d₁})
          (hfull ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₁)) hne).2
          (by decide)⟩⟩,
      fun ⟨hσne, hssub⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show σ.card = 1 by
      have hlt := Finset.card_lt_card hssub
      rw [Finset.card_pair hne] at hlt; have := Finset.card_pos.mpr hσne; omega)
    exact ⟨Finset.singleton_nonempty x, by simp⟩
  rw [heq]
  exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (Finset.card_pair hne)

private def leeD02 (n : ℕ) (hn : 4 ≤ n) : PolygonDiagonal (n + 1) :=
  ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp, by simp; omega⟩

private def leeD0r (n r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ n - 1) : PolygonDiagonal (n + 1) :=
  ⟨⟨0, by omega⟩, ⟨r, by omega⟩, by simp; omega, by simp; omega⟩

private def leeD1r (n r : ℕ) (h1 : 3 ≤ r) (h2 : r ≤ n) : PolygonDiagonal (n + 1) :=
  ⟨⟨1, by omega⟩, ⟨r, by omega⟩, by simp; omega, by simp⟩

private def leeShiftUp {n : ℕ} (d : PolygonDiagonal n) : PolygonDiagonal (n + 1) :=
  ⟨⟨d.lo.val + 1, by omega⟩, ⟨d.hi.val + 1, by omega⟩,
    by simp; have := d.lo_add_one_lt_hi; omega, by simp⟩

private def leeSupport (n r : ℕ) : Set (PolygonDiagonal (n + 1)) :=
  {d | ¬ (d.lo.val = 0 ∧ 3 ≤ d.hi.val ∧ d.hi.val ≤ r)}

private def leeGraph (n : ℕ) (hn : 4 ≤ n) (r : ℕ) :
    SimpleGraph (PolygonDiagonal (n + 1)) where
  Adj x y := x ≠ y ∧
    (¬ x.Crosses y ∨
      (x = leeD02 n hn ∧ y.lo.val = 1 ∧ 3 ≤ y.hi.val ∧ y.hi.val ≤ r) ∨
      (y = leeD02 n hn ∧ x.lo.val = 1 ∧ 3 ≤ x.hi.val ∧ x.hi.val ≤ r))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
    h.elim (fun hnc ↦ Or.inl (fun hc ↦ hnc hc.symm)) (fun h' ↦ Or.inr h'.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def leeComplex (n : ℕ) (hn : 4 ≤ n) (r : ℕ) :
    PreAbstractSimplicialComplex (PolygonDiagonal (n + 1)) :=
  (leeGraph n hn r).supportedCliqueComplex (leeSupport n r)

private lemma leeComplex_two_eq {n : ℕ} (hn : 4 ≤ n) :
    leeComplex n hn 2 = polygonDiagonalComplex (n + 1) := by
  have hsup : leeSupport n 2 = Set.univ := by
    ext d; simp only [leeSupport, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  have hgr : leeGraph n hn 2 = polygonDiagonalGraph (n + 1) := by
    ext x y; simp only [leeGraph, polygonDiagonalGraph_adj_iff]
    refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
    rintro (h | h | h); exacts [h, by omega, by omega]
  refine SetLike.ext fun σ ↦ ?_
  rw [leeComplex, SimpleGraph.mem_supportedCliqueComplex_iff, mem_polygonDiagonalComplex_iff,
    hsup, hgr]
  simp

private lemma leeSupport_sub_iff {n r : ℕ} (hr1 : 3 ≤ r) (hr2 : r ≤ n - 1)
    {ρ : Finset (PolygonDiagonal (n + 1))}
    (hvρ : leeD0r n r (Nat.le_of_succ_le hr1) hr2 ∉ ρ) :
    (ρ : Set _) ⊆ leeSupport n (r - 1) ↔ (ρ : Set _) ⊆ leeSupport n r := by
  set v := leeD0r n r (Nat.le_of_succ_le hr1) hr2
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ by
    have h' := h hx; simp only [leeSupport, Set.mem_ofPred_eq] at h' ⊢; omega⟩
  have h' := h hx; simp only [leeSupport, Set.mem_ofPred_eq] at h' ⊢
  intro hbad
  have hxv : x = v :=
    PolygonDiagonal.ext (Fin.ext hbad.1) (Fin.ext (by simp [v, leeD0r]; omega))
  exact hvρ (hxv ▸ hx)

private lemma lee_vertex_adj_iff {n r : ℕ} (hn : 4 ≤ n) (hr1 : 3 ≤ r) (hr2 : r ≤ n - 1)
    {x : PolygonDiagonal (n + 1)} (hx : x ∈ leeSupport n r) :
    (leeGraph n hn (r - 1)).Adj x (leeD0r n r (Nat.le_of_succ_le hr1) hr2) ↔
      (x = leeD02 n hn ∨ (leeGraph n hn r).Adj x (leeD02 n hn)) ∧
      (x = leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1)) ∨
        (leeGraph n hn r).Adj x (leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1)))) := by
  set a := leeD02 n hn
  set b := leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1))
  set v := leeD0r n r (Nat.le_of_succ_le hr1) hr2
  have hx1 := x.lo_add_one_lt_hi; have hx2 := x.hi.isLt; have hx3 := x.not_wrap
  simp only [leeSupport, Set.mem_ofPred_eq] at hx
  have hne_v : x ≠ v := fun h ↦ hx (h ▸ ⟨rfl, hr1, le_rfl⟩)
  have hv_ne_a : v ≠ a := fun h ↦ by
    have := congrArg (·.hi.val) h; simp [v, a, leeD0r, leeD02] at this; omega
  have hb_ne_a : b ≠ a := fun h ↦ by
    have := congrArg (·.lo.val) h; simp [b, a, leeD1r, leeD02] at this
  have hlhs : (leeGraph n hn (r - 1)).Adj x v ↔
      ¬ (0 < x.lo.val ∧ x.lo.val < r ∧ r < x.hi.val) := by
    refine ⟨?_, fun h ↦ ⟨hne_v, Or.inl (by
      rw [PolygonDiagonal.crosses_iff]; simp only [v, leeD0r]; omega)⟩⟩
    rintro ⟨-, hnc | ⟨-, h1, -⟩ | ⟨h2, -⟩⟩
    · rw [PolygonDiagonal.crosses_iff] at hnc; simp only [v, leeD0r] at hnc; omega
    · simp [v, leeD0r] at h1
    · exact (hv_ne_a h2).elim
  have hrhs1 : (x = a ∨ (leeGraph n hn r).Adj x a) ↔ ¬ (x.lo.val = 1 ∧ r < x.hi.val) := by
    by_cases hxa : x = a
    · rw [hxa]; simp [a, leeD02]
    · simp only [hxa, false_or]
      refine ⟨?_, fun h ↦ ⟨hxa, ?_⟩⟩
      · rintro ⟨-, hnc | ⟨h1, -⟩ | ⟨-, h1, h2, h3⟩⟩
        · rw [PolygonDiagonal.crosses_iff] at hnc; simp only [a, leeD02] at hnc; omega
        · exact (hxa h1).elim
        · omega
      · by_cases h1 : x.lo.val = 1 ∧ 3 ≤ x.hi.val
        · exact Or.inr (Or.inr ⟨rfl, h1.1, h1.2, by omega⟩)
        · exact Or.inl (by rw [PolygonDiagonal.crosses_iff]; simp only [a, leeD02]; omega)
  have hrhs2 : (x = b ∨ (leeGraph n hn r).Adj x b) ↔
      ¬ (1 < x.lo.val ∧ x.lo.val < r ∧ r < x.hi.val) := by
    by_cases hxb : x = b
    · rw [hxb]; simp [b, leeD1r]
    · by_cases hxa : x = a
      · rw [hxa]; exact ⟨fun _ ↦ by simp [a, leeD02],
          fun _ ↦ Or.inr ⟨hb_ne_a.symm, Or.inr (Or.inl ⟨rfl, rfl, hr1, le_rfl⟩)⟩⟩
      · have hx02 : ¬ (x.lo.val = 0 ∧ x.hi.val = 2) :=
          fun ⟨h1, h2⟩ ↦ hxa (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
        simp only [hxb, false_or]
        refine ⟨?_, fun h ↦ ⟨hxb, Or.inl (by
          rw [PolygonDiagonal.crosses_iff]; simp only [b, leeD1r]; omega)⟩⟩
        rintro ⟨-, hnc | ⟨h1, -⟩ | ⟨h2, -⟩⟩
        · rw [PolygonDiagonal.crosses_iff] at hnc; simp only [b, leeD1r] at hnc; omega
        · exact (hxa h1).elim
        · exact (hb_ne_a h2).elim
  rw [hlhs, hrhs1, hrhs2]; omega

private lemma leeGraph_clique_of_notMem {n r : ℕ}
    (hn : 4 ≤ n) (hr1 : 3 ≤ r) (hr2 : r ≤ n - 1)
    {ρ : Finset (PolygonDiagonal (n + 1))}
    (hvρ : leeD0r n r (Nat.le_of_succ_le hr1) hr2 ∉ ρ) :
    ((ρ : Set _) ⊆ leeSupport n (r - 1) ∧ (leeGraph n hn (r - 1)).IsClique (ρ : Set _)) ↔
    ((ρ : Set _) ⊆ leeSupport n r ∧ (leeGraph n hn r).IsClique (ρ : Set _) ∧
      ¬ ({leeD02 n hn,
          leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1))} : Finset _) ⊆ ρ) := by
  set a := leeD02 n hn
  set b := leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1))
  have hne_ab : a ≠ b := fun h ↦ by
    have := congrArg (·.lo.val) h; simp [a, b, leeD02, leeD1r] at this
  have hgr_le : leeGraph n hn (r - 1) ≤ leeGraph n hn r := fun _ _ ⟨hne, h⟩ ↦
    ⟨hne, by rcases h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
             exacts [Or.inl h, Or.inr (Or.inl ⟨h1, h2, h3, by omega⟩),
               Or.inr (Or.inr ⟨h1, h2, h3, by omega⟩)]⟩
  rw [leeSupport_sub_iff hr1 hr2 hvρ]
  refine and_congr_right fun _ ↦ ⟨fun hcl ↦ ⟨hcl.mono hgr_le, fun hpair ↦ ?_⟩, ?_⟩
  · rcases hcl (hpair (Finset.mem_insert_self a {b}))
        (hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hne_ab with
      ⟨-, hnc | ⟨-, -, -, hle⟩ | ⟨heq, -⟩⟩
    · exact hnc (Or.inl (by simp [a, b, leeD02, leeD1r]; omega))
    · simp only [b, leeD1r] at hle; omega
    · exact hne_ab heq.symm
  · rintro ⟨hcl, hnotpair⟩ x hx y hy hxy
    have hlt_r : ∀ (u w : PolygonDiagonal (n + 1)), u ∈ ρ → w ∈ ρ → u = a →
        w.lo.val = 1 → w.hi.val ≤ r → w.hi.val ≤ r - 1 := fun u w hu hw hua hwl hwle ↦
      Nat.le_pred_of_lt (lt_of_le_of_ne hwle fun hr ↦ by
        have hwb : w = b := PolygonDiagonal.ext (Fin.ext hwl) (Fin.ext hr)
        exact hnotpair (Finset.insert_subset_iff.mpr
          ⟨hua ▸ hu, Finset.singleton_subset_iff.mpr (hwb ▸ hw)⟩))
    rcases hcl hx hy hxy with ⟨-, hnc | ⟨hx', hyl, hy1, hy2⟩ | ⟨hy', hxl, hx1, hx2⟩⟩
    exacts [⟨hxy, Or.inl hnc⟩,
      ⟨hxy, Or.inr (Or.inl ⟨hx', hyl, hy1, hlt_r x y hx hy hx' hyl hy2⟩)⟩,
      ⟨hxy, Or.inr (Or.inr ⟨hy', hxl, hx1, hlt_r y x hy hx hy' hxl hx2⟩)⟩]

private theorem stellarSubdivision_leeComplex_eq {n r : ℕ} (hn : 4 ≤ n)
    (hr1 : 3 ≤ r) (hr2 : r ≤ n - 1) :
    PreAbstractSimplicialComplex.stellarSubdivision (leeComplex n hn r)
        ({leeD02 n hn, leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1))} :
          Finset (PolygonDiagonal (n + 1)))
        (leeD0r n r (Nat.le_of_succ_le hr1) hr2) =
      leeComplex n hn (r - 1) := by
  set a := leeD02 n hn
  set b := leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1))
  set v := leeD0r n r (Nat.le_of_succ_le hr1) hr2
  have hadj_ab : (leeGraph n hn r).Adj a b :=
    ⟨fun h ↦ by have := congrArg (·.lo.val) h; simp [a, b, leeD02, leeD1r] at this,
     Or.inr (Or.inl ⟨rfl, rfl, hr1, le_rfl⟩)⟩
  refine SetLike.ext fun τ ↦ ?_
  by_cases hvτ : v ∈ τ
  · have hvρ : v ∉ τ.erase v := Finset.notMem_erase v τ
    rw [← Finset.insert_erase hvτ,
      PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff hvρ,
      leeComplex, leeComplex, SimpleGraph.mem_supportedCliqueComplex_iff,
      SimpleGraph.mem_supportedCliqueComplex_iff]
    set ρ := τ.erase v
    have hsup_ins : ((insert v ρ : Finset _) : Set _) ⊆ leeSupport n (r - 1) ↔
        (ρ : Set _) ⊆ leeSupport n r := by
      rw [Finset.coe_insert, Set.insert_subset_iff, leeSupport_sub_iff hr1 hr2 hvρ]
      exact and_iff_right (by simp only [leeSupport, Set.mem_ofPred_eq, v, leeD0r]; omega)
    have hsup_union : ((ρ ∪ {a, b} : Finset _) : Set _) ⊆ leeSupport n r ↔
        (ρ : Set _) ⊆ leeSupport n r :=
      ⟨fun h x hx ↦ h (Finset.mem_union_left _ hx), fun h x hx ↦ by
        rcases Finset.mem_union.mp hx with hx' | hx'
        · exact h hx'
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · simp [leeSupport, a, leeD02]
          · rw [Finset.mem_singleton.mp hx'']; simp [leeSupport, b, leeD1r]⟩
    have hcl_ins : (leeGraph n hn (r - 1)).IsClique ((insert v ρ : Finset _) : Set _) ↔
        (leeGraph n hn (r - 1)).IsClique (ρ : Set _) ∧
        ∀ x ∈ ρ, (leeGraph n hn (r - 1)).Adj x v := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hvρ]
      exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ SimpleGraph.adj_comm _ _ _
    have hcl_union : (leeGraph n hn r).IsClique ((ρ ∪ {a, b} : Finset _) : Set _) ↔
        (leeGraph n hn r).IsClique (ρ : Set _) ∧
        ∀ x ∈ ρ, (x = a ∨ (leeGraph n hn r).Adj x a) ∧
          (x = b ∨ (leeGraph n hn r).Adj x b) := by
      have hun : ((ρ ∪ {a, b} : Finset _) : Set _) = insert a (insert b (ρ : Set _)) := by
        ext x; simp
      rw [hun, SimpleGraph.isClique_insert, SimpleGraph.isClique_insert]
      constructor
      · rintro ⟨⟨hρ, hb⟩, ha⟩
        refine ⟨hρ, fun x hx ↦
          ⟨(em (x = a)).imp_right (fun h ↦ (ha x (Or.inr hx) (Ne.symm h)).symm),
           (em (x = b)).imp_right (fun h ↦ (hb x hx (Ne.symm h)).symm)⟩⟩
      · rintro ⟨hρ, hab⟩
        refine ⟨⟨hρ, fun x hx hbx ↦ ((hab x hx).2.resolve_left (Ne.symm hbx)).symm⟩,
          fun x hx hax ↦ ?_⟩
        rcases hx with rfl | hx'
        · exact hadj_ab
        · exact ((hab x hx').1.resolve_left (Ne.symm hax)).symm
    have hne_l : (ρ ∪ {a, b}).Nonempty :=
      (Finset.insert_nonempty a {b}).mono Finset.subset_union_right
    have hne_r : (insert v ρ).Nonempty := Finset.insert_nonempty v ρ
    rw [hsup_ins, hsup_union, hcl_ins, hcl_union]
    simp only [hne_l, hne_r, true_and]
    refine ⟨fun ⟨hnotpair, hρsup, hρcl, habx⟩ ↦ ⟨hρsup,
        ((leeGraph_clique_of_notMem hn hr1 hr2 hvρ).mpr ⟨hρsup, hρcl, hnotpair⟩).2,
        fun x hx ↦ (lee_vertex_adj_iff hn hr1 hr2 (hρsup hx)).mpr (habx x hx)⟩,
      fun ⟨hρsup, hρprev, hvx⟩ ↦ ?_⟩
    obtain ⟨-, hρcl, hnotpair⟩ :=
      (leeGraph_clique_of_notMem hn hr1 hr2 hvρ).mp
        ⟨(leeSupport_sub_iff hr1 hr2 hvρ).mpr hρsup, hρprev⟩
    exact ⟨hnotpair, hρsup, hρcl,
      fun x hx ↦ (lee_vertex_adj_iff hn hr1 hr2 (hρsup hx)).mp (hvx x hx)⟩
  · rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hvτ,
      leeComplex, leeComplex, SimpleGraph.mem_supportedCliqueComplex_iff,
      SimpleGraph.mem_supportedCliqueComplex_iff, and_assoc]
    have hsub_iff := leeGraph_clique_of_notMem hn hr1 hr2 hvτ
    tauto

private theorem stellarEquivalent_polygonDiagonalComplex_leeComplex {n : ℕ} (hn : 4 ≤ n) :
    PreAbstractSimplicialComplex.StellarEquivalent
      (polygonDiagonalComplex (n + 1)) (leeComplex n hn (n - 1)) := by
  rw [← leeComplex_two_eq hn]
  suffices ∀ k : ℕ, k + 2 ≤ n - 1 →
      PreAbstractSimplicialComplex.StellarEquivalent
        (leeComplex n hn 2) (leeComplex n hn (k + 2)) by
    have h := this (n - 3) (by omega)
    rwa [show n - 3 + 2 = n - 1 by omega] at h
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ j ih =>
    intro hle
    let r := j + 3
    have hr1 : 3 ≤ r := by omega
    have hr2 : r ≤ n - 1 := by omega
    let a := leeD02 n hn
    let b := leeD1r n r hr1 (Nat.le_trans hr2 (Nat.sub_le n 1))
    let v := leeD0r n r (Nat.le_of_succ_le hr1) hr2
    have hσmem : ({a, b} : Finset _) ∈ leeComplex n hn r := by
      rw [leeComplex, SimpleGraph.mem_supportedCliqueComplex_iff, Finset.coe_pair,
        SimpleGraph.isClique_pair]
      refine ⟨Finset.insert_nonempty _ _, fun x hx ↦ by
        rcases hx with rfl | rfl <;> simp [leeSupport, a, b, leeD02, leeD1r],
        fun hne ↦ ⟨hne, Or.inr (Or.inl ⟨rfl, rfl, hr1, le_rfl⟩)⟩⟩
    have hvnot : ({v} : Finset _) ∉ leeComplex n hn r := fun h ↦ by
      rw [leeComplex, SimpleGraph.mem_supportedCliqueComplex_iff] at h
      have hvmem := h.2.1 (Finset.mem_singleton_self v)
      simp only [leeSupport, Set.mem_ofPred_eq, v, leeD0r] at hvmem
      exact hvmem ⟨trivial, hr1, le_rfl⟩
    have heq := stellarSubdivision_leeComplex_eq hn hr1 hr2
    rw [show r - 1 = j + 2 by omega] at heq
    exact (ih (by omega)).trans
      (heq ▸ PreAbstractSimplicialComplex.stellarEquivalent_stellarSubdivision hσmem hvnot).symm

private def leeJoinFun (n : ℕ) (hn : 4 ≤ n) :
    Bool ⊕ PolygonDiagonal n → PolygonDiagonal (n + 1)
  | Sum.inl false => leeD02 n hn
  | Sum.inl true => leeD1r n n (by omega) le_rfl
  | Sum.inr d => leeShiftUp d

private lemma leeJoinFun_injective {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (leeJoinFun n hn) := by
  have hbad : ∀ (b : Bool) (d : PolygonDiagonal n),
      leeJoinFun n hn (Sum.inl b) ≠ leeJoinFun n hn (Sum.inr d) := fun b d h ↦ by
    have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    cases b <;> simp only [leeJoinFun, leeD02, leeD1r, leeShiftUp] at h1 h2
    · omega
    · exact d.not_wrap ⟨by omega, by omega⟩
  rintro (b₁ | d₁) (b₂ | d₂) h
  · cases b₁ <;> cases b₂
    · rfl
    · have := congrArg (·.lo.val) h; simp [leeJoinFun, leeD02, leeD1r] at this
    · have := congrArg (·.lo.val) h; simp [leeJoinFun, leeD02, leeD1r] at this
    · rfl
  · exact (hbad b₁ d₂ h).elim
  · exact (hbad b₂ d₁ h.symm).elim
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [leeJoinFun, leeShiftUp] at h1 h2
    exact congrArg Sum.inr (PolygonDiagonal.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma leeJoinFun_adj_inl_inr {n : ℕ} (hn : 4 ≤ n) (b : Bool) (d : PolygonDiagonal n) :
    (leeGraph n hn (n - 1)).Adj (leeJoinFun n hn (Sum.inl b)) (leeJoinFun n hn (Sum.inr d)) := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  refine ⟨(leeJoinFun_injective hn).ne (by simp), ?_⟩
  cases b
  · exact if h0 : d.lo.val = 0 then Or.inr (Or.inl ⟨rfl, by simp [leeJoinFun, leeShiftUp, h0],
      by simp [leeJoinFun, leeShiftUp]; omega, by simp [leeJoinFun, leeShiftUp]; omega⟩)
    else Or.inl (by rw [PolygonDiagonal.crosses_iff]; simp only [leeJoinFun, leeD02, leeShiftUp]
                    omega)
  · exact Or.inl (by rw [PolygonDiagonal.crosses_iff]; simp only [leeJoinFun, leeD1r, leeShiftUp]
                     omega)

private lemma leeJoinFun_adj_iff {n : ℕ} (hn : 4 ≤ n) (x y : Bool ⊕ PolygonDiagonal n) :
    (leeGraph n hn (n - 1)).Adj (leeJoinFun n hn x) (leeJoinFun n hn y) ↔
      match x, y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr d₁, Sum.inr d₂ => (polygonDiagonalGraph n).Adj d₁ d₂ := by
  have hinj := leeJoinFun_injective hn
  have hft : ¬ (leeGraph n hn (n - 1)).Adj
      (leeJoinFun n hn (Sum.inl false)) (leeJoinFun n hn (Sum.inl true)) := by
    rintro ⟨-, hnc | ⟨-, -, -, hle⟩ | ⟨heq, -⟩⟩
    · exact hnc (Or.inl (by simp [leeJoinFun, leeD02, leeD1r]; omega))
    · simp [leeJoinFun, leeD1r] at hle; omega
    · have := congrArg (·.lo.val) heq; simp [leeJoinFun, leeD02, leeD1r] at this
  rcases x with b₁ | d₁ <;> rcases y with b₂ | d₂
  · cases b₁ <;> cases b₂
    · simp [leeJoinFun, leeGraph]
    · exact iff_false_intro hft
    · exact iff_false_intro (fun h ↦ hft h.symm)
    · simp [leeJoinFun, leeGraph]
  · exact iff_true_intro (leeJoinFun_adj_inl_inr hn b₁ d₂)
  · exact iff_true_intro (leeJoinFun_adj_inl_inr hn b₂ d₁).symm
  · have hne0 : ∀ d : PolygonDiagonal n, leeShiftUp d ≠ leeD02 n hn := fun d h ↦ by
      have := congrArg (·.lo.val) h; simp [leeShiftUp, leeD02] at this
    have hcr : (leeShiftUp d₁).Crosses (leeShiftUp d₂) ↔ d₁.Crosses d₂ := by
      simp only [PolygonDiagonal.crosses_iff, leeShiftUp]; omega
    simp only [leeJoinFun, leeGraph, polygonDiagonalGraph_adj_iff]
    refine and_congr
      ⟨fun h heq ↦ h (congrArg _ heq), fun h heq ↦ h (Sum.inr.inj (hinj heq))⟩ ?_
    rw [hcr]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, (hne0 d₁ h).elim, (hne0 d₂ h).elim]

private theorem map_join_leeJoinFun_eq {n : ℕ} (hn : 4 ≤ n) :
    (PreAbstractSimplicialComplex.join
        (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset Bool))
        (polygonDiagonalComplex n)).map (leeJoinFun n hn) =
      leeComplex n hn (n - 1) := by
  let f := leeJoinFun n hn
  have hinj : Function.Injective f := leeJoinFun_injective hn
  have hrange : ∀ e : PolygonDiagonal (n + 1),
      e ∈ leeSupport n (n - 1) ↔ e ∈ Set.range f := fun e ↦ by
    have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := e.not_wrap
    refine ⟨fun he ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ by
      rcases x with (_ | _) | d <;> simp [f, leeJoinFun, leeSupport, leeD02, leeD1r, leeShiftUp]⟩
    simp only [leeSupport, Set.mem_ofPred_eq] at he
    by_cases h0 : e.lo.val = 0
    · exact ⟨Sum.inl false, by ext <;> simp [f, leeJoinFun, leeD02] <;> omega⟩
    · by_cases h1n : e.lo.val = 1 ∧ e.hi.val = n
      · exact ⟨Sum.inl true, by ext <;> simp [f, leeJoinFun, leeD1r, h1n.1, h1n.2]⟩
      · exact ⟨Sum.inr ⟨⟨e.lo.val - 1, by omega⟩, ⟨e.hi.val - 1, by omega⟩,
            by simp; omega, by simp; omega⟩,
          by ext <;> simp [f, leeJoinFun, leeShiftUp] <;> omega⟩
  have hcl_iff : ∀ σ : Finset (Bool ⊕ PolygonDiagonal n),
      (leeGraph n hn (n - 1)).IsClique ((σ.image f : Finset _) : Set _) ↔
        (σ.toLeft = ∅ ∨ σ.toLeft ⊂ (Finset.univ : Finset Bool)) ∧
        (polygonDiagonalGraph n).IsClique (σ.toRight : Set _) := fun σ ↦ by
    refine ⟨fun hcl ↦ ⟨?_, fun d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩,
        fun ⟨hL, hR⟩ u hu v hv huv ↦ ?_⟩
    · by_cases hboth : false ∈ σ.toLeft ∧ true ∈ σ.toLeft
      · have hadj := hcl (Finset.mem_image_of_mem f (Finset.mem_toLeft.mp hboth.1))
          (Finset.mem_image_of_mem f (Finset.mem_toLeft.mp hboth.2)) (hinj.ne (by simp))
        exact ((leeJoinFun_adj_iff hn (Sum.inl false) (Sum.inl true)).mp hadj).elim
      · exact Or.inr (Finset.ssubset_univ_iff.mpr fun hall ↦
          hboth ⟨hall ▸ Finset.mem_univ false, hall ▸ Finset.mem_univ true⟩)
    · exact (leeJoinFun_adj_iff hn (Sum.inr d₁) (Sum.inr d₂)).mp
        (hcl (Finset.mem_image_of_mem f (Finset.mem_toRight.mp hd₁))
          (Finset.mem_image_of_mem f (Finset.mem_toRight.mp hd₂))
          (hinj.ne (fun h ↦ hne (Sum.inr.inj h))))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x ≠ y := fun h ↦ huv (congrArg f h)
      rw [leeJoinFun_adj_iff hn x y]
      rcases x with b₁ | d₁ <;> rcases y with b₂ | d₂
      · have hb₁ := Finset.mem_toLeft.mpr hx; have hb₂ := Finset.mem_toLeft.mpr hy
        have hbne : b₁ ≠ b₂ := fun h ↦ hxy (congrArg Sum.inl h)
        rcases hL with hemp | hssub
        · rw [hemp] at hb₁; simp at hb₁
        · exact Finset.ssubset_univ_iff.mp hssub (by
            ext b; simp only [Finset.mem_univ, iff_true]
            cases b <;> cases b₁ <;> cases b₂ <;> simp_all)
      · trivial
      · trivial
      · exact hR (Finset.mem_toRight.mpr hx) (Finset.mem_toRight.mpr hy)
          (fun h ↦ hxy (congrArg Sum.inr h))
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, leeComplex,
    SimpleGraph.mem_supportedCliqueComplex_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
      mem_polygonDiagonalComplex_iff] at hσ
    obtain ⟨hσne, hL, hR⟩ := hσ
    refine ⟨hσne.image f, fun e he ↦ ?_, (hcl_iff σ).mpr ⟨hL.imp_right (·.2),
      hR.elim (fun hemp ↦ by rw [hemp]; simp) (·.2)⟩⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he; exact (hrange (f x)).mpr ⟨x, rfl⟩
  · rintro ⟨hτne, hτsup, hτcl⟩
    let σ : Finset (Bool ⊕ PolygonDiagonal n) := Finset.univ.filter (f · ∈ τ)
    have himg : σ.image f = τ := by
      ext e
      simp only [σ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hx, hfe⟩ ↦ hfe ▸ hx, fun he ↦ by
        obtain ⟨x, rfl⟩ := (hrange e).mp (hτsup he); exact ⟨x, he, rfl⟩⟩
    obtain ⟨hL, hR⟩ := (hcl_iff σ).mp (himg.symm ▸ hτcl)
    refine ⟨σ, ?_, himg⟩
    rw [PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
      mem_polygonDiagonalComplex_iff]
    exact ⟨Finset.image_nonempty.mp (himg.symm ▸ hτne),
      (em (σ.toLeft = ∅)).imp_right (fun he ↦
        ⟨Finset.ne_empty_iff_nonempty.mp he, hL.resolve_left he⟩),
      (em (σ.toRight = ∅)).imp_right (⟨Finset.ne_empty_iff_nonempty.mp ·, hR⟩)⟩

/-- **Lee's Theorem (1989)**: for every `4 ≤ n`, the simplicial complex `polygonDiagonalComplex n`
of non-crossing diagonal sets of a convex `n`-gon is a combinatorial `(n - 4)`-sphere. -/
theorem isCombinatorialSphere_polygonDiagonalComplex {n : ℕ} (hn : 4 ≤ n) :
    PreAbstractSimplicialComplex.IsCombinatorialSphere (polygonDiagonalComplex n) (n - 4) := by
  induction n, hn using Nat.le_induction with
  | base => exact isCombinatorialSphere_polygonDiagonalComplex_four
  | succ m hm ih =>
    have hsusp := (PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary
      (by decide : (Finset.univ : Finset Bool).card = 2)).join ih
    rw [Nat.zero_add] at hsusp
    have hlee : PreAbstractSimplicialComplex.IsCombinatorialSphere
        (leeComplex m hm (m - 1)) (m - 4 + 1) := by
      rw [← map_join_leeJoinFun_eq hm]
      exact hsusp.map (leeJoinFun m hm) (leeJoinFun_injective hm)
    rw [show m + 1 - 4 = m - 4 + 1 by omega]
    exact hlee.of_stellarEquivalentUpToRelabeling
      (stellarEquivalent_polygonDiagonalComplex_leeComplex hm).stellarEquivalentUpToRelabeling

end LeesTheorem

/-! ### Concrete Cardinality, Crossing, and Combinatorial Sphere Witnesses -/

section ConcreteWitnesses

/-- A triangle (`n = 3`) has no diagonals. -/
theorem isEmpty_polygonDiagonal_three : IsEmpty (PolygonDiagonal 3) :=
  PolygonDiagonal.isEmpty_of_lt_four (by omega)

/-- A convex quadrilateral (`n = 4`) has `2` diagonals. -/
theorem card_polygonDiagonal_four : Fintype.card (PolygonDiagonal 4) = 2 :=
  PolygonDiagonal.card_polygonDiagonal 4

/-- A convex pentagon (`n = 5`) has `5` diagonals. -/
theorem card_polygonDiagonal_five : Fintype.card (PolygonDiagonal 5) = 5 :=
  PolygonDiagonal.card_polygonDiagonal 5

/-- A convex hexagon (`n = 6`) has `9` diagonals. -/
theorem card_polygonDiagonal_six : Fintype.card (PolygonDiagonal 6) = 9 :=
  PolygonDiagonal.card_polygonDiagonal 6

/-- A convex octagon (`n = 8`) has `20` diagonals. -/
theorem card_polygonDiagonal_eight : Fintype.card (PolygonDiagonal 8) = 20 :=
  PolygonDiagonal.card_polygonDiagonal 8

/-- Non-vacuity witness: there exist two crossing diagonals in a convex pentagon. -/
theorem exists_crosses_five : ∃ d₁ d₂ : PolygonDiagonal 5, d₁.Crosses d₂ :=
  ⟨⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide⟩,
   ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, by decide⟩, by decide⟩

/-- Non-vacuity witness: there exist two adjacent (non-crossing) diagonals in a convex pentagon. -/
theorem exists_adj_polygonDiagonalGraph_five :
    ∃ d₁ d₂ : PolygonDiagonal 5, (polygonDiagonalGraph 5).Adj d₁ d₂ :=
  ⟨⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide⟩,
   ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by decide, by decide⟩, by decide⟩

/-- The diagonal complex of a convex pentagon (`5`-cycle) is a combinatorial `1`-sphere. -/
theorem isCombinatorialSphere_polygonDiagonalComplex_five :
    PreAbstractSimplicialComplex.IsCombinatorialSphere (polygonDiagonalComplex 5) 1 :=
  isCombinatorialSphere_polygonDiagonalComplex (n := 5) (by omega)

/-- The diagonal complex of a convex hexagon (dual `3`-associahedron) is a combinatorial
`2`-sphere. -/
theorem isCombinatorialSphere_polygonDiagonalComplex_six :
    PreAbstractSimplicialComplex.IsCombinatorialSphere (polygonDiagonalComplex 6) 2 :=
  isCombinatorialSphere_polygonDiagonalComplex (n := 6) (by omega)

end ConcreteWitnesses
