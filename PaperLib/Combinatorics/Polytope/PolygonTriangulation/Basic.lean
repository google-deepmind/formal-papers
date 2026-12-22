module

public import PaperLib.AlgebraicTopology.SimplicialComplex.PolygonDiagonal
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Triangulations of Convex Polygons

Canonical combinatorial theory of triangulations of a convex `n`-gon built directly on
`PolygonDiagonal` and `polygonDiagonalGraph` from
`PaperLib.AlgebraicTopology.SimplicialComplex.PolygonDiagonal`.

## Main definitions

- `PaperLib.PolygonTriangulation`: canonical triangulation carrier (maximum cliques of size
  `n - 3`), together with `PaperLib.PolygonTriangulation.toSubtypeEquiv` and finiteness.
- `PaperLib.PolygonTriangulation.rotate`, `PaperLib.PolygonTriangulation.rotateInv`,
  `PaperLib.PolygonTriangulation.rotateEquiv`, `PaperLib.PolygonTriangulation.reflect`,
  `PaperLib.PolygonTriangulation.reflectEquiv`: dihedral symmetries acting on triangulations.
- `PaperLib.PolygonDiagonal.liftInner`, `PaperLib.PolygonDiagonal.liftOuter`,
  `PaperLib.PolygonTriangulation.splitDiagonalEquiv`: sub-polygon diagonal liftings and bijection
  decomposing triangulations containing a fixed diagonal into pairs of sub-polygon triangulations.
- `PaperLib.PolygonTriangulation.baseTriangleEquiv`: base-edge triangle decomposition of a
  triangulation of a convex `n`-gon (`3 ≤ n`).

## Main results

- `PaperLib.PolygonTriangulation.card_diagonals`, `PaperLib.PolygonTriangulation.isClique`,
  `PaperLib.PolygonTriangulation.not_crosses_of_mem`,
  `PaperLib.PolygonTriangulation.mem_of_not_crosses`,
  `PaperLib.PolygonTriangulation.card_polygonTriangulation_of_le_three`: maximality and uniqueness
  for `n ≤ 3`.
- `PaperLib.PolygonTriangulation.card_polygonTriangulation`,
  `PaperLib.PolygonTriangulation.card_mem_diagonal`: Catalan enumeration `C_{n - 2}` and count of
  triangulations containing a fixed diagonal.
- `PaperLib.PolygonTriangulation.card_polygonTriangulation_three`, `_four`, `_five`, `_six`:
  concrete Catalan enumeration witnesses `1, 2, 5, 14`.

## References

- R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015),
  DOI `10.1017/cbo9781139871495`.
- D. D. Sleator, R. E. Tarjan, and W. P. Thurston, *Rotation distance, triangulations, and
  hyperbolic geometry*, Journal of the American Mathematical Society **1** (1988), 647–681,
  DOI `10.1090/s0894-0347-1988-0928904-4`.
- F. Hurtado and M. Noy, *Graph of triangulations of a convex polygon and tree of triangulations*,
  Computational Geometry **13** (1999), 179–188, DOI `10.1016/s0925-7721(99)00016-4`.
- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*, The Mathematical
  Gazette **57** (1973), 175–183, DOI `10.2307/3615561`.
* Agustín Moreno Cañadas, Isaías David Marín Gaviria, Gabriel Bravo Rios, Pedro Fernando
  Fernández Espinosa, *Coxeter's Frieze Patterns Arising from Dyck Paths*, arXiv:2102.09647
  (2021) (source licensed under CC BY 4.0).
-/

namespace PaperLib

public section

/-! ### Canonical Triangulation Carrier and Basic API -/

/-- A triangulation of a convex `n`-gon, canonically represented by its set of `n - 3` pairwise
non-crossing diagonals. -/
@[ext]
structure PolygonTriangulation (n : ℕ) where
  /-- The set of pairwise non-crossing diagonals forming the triangulation. -/
  diagonals : Finset (PolygonDiagonal n)
  /-- The diagonals form an `(n - 3)`-clique in `polygonDiagonalGraph n`. -/
  isNClique : (polygonDiagonalGraph n).IsNClique (n - 3) diagonals
  deriving DecidableEq

namespace PolygonTriangulation

/-- Decidability of `IsNClique` on `polygonDiagonalGraph n`. -/
instance instDecidableIsNClique (n k : ℕ) :
    DecidablePred (fun T : Finset (PolygonDiagonal n) ↦
      (polygonDiagonalGraph n).IsNClique k T) := fun T ↦
  decidable_of_iff
    ((∀ x ∈ T, ∀ y ∈ T, x ≠ y → (polygonDiagonalGraph n).Adj x y) ∧ T.card = k)
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx y hy hxy ↦ h1 x hx y hy hxy, h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨fun _ hx _ hy hxy ↦ h1 hx hy hxy, h2⟩⟩

/-- Equivalence between `PolygonTriangulation n` and the subtype of `(n - 3)`-cliques of
`polygonDiagonalGraph n`. -/
def toSubtypeEquiv (n : ℕ) :
    PolygonTriangulation n ≃
      { T : Finset (PolygonDiagonal n) // (polygonDiagonalGraph n).IsNClique (n - 3) T } where
  toFun T := ⟨T.diagonals, T.isNClique⟩
  invFun T := ⟨T.val, T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equation for `PolygonTriangulation.toSubtypeEquiv`. -/
lemma toSubtypeEquiv_def (n : ℕ) :
    toSubtypeEquiv n =
      ⟨fun T ↦ ⟨T.diagonals, T.isNClique⟩, fun T ↦ ⟨T.val, T.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

/-- Applying `toSubtypeEquiv` extracts the underlying diagonal set. -/
@[simp, grind =] lemma toSubtypeEquiv_apply {n : ℕ} (T : PolygonTriangulation n) :
    (toSubtypeEquiv n T).val = T.diagonals := by rfl

/-- `PolygonTriangulation n` is finite for every `n`. -/
instance instFintype (n : ℕ) : Fintype (PolygonTriangulation n) :=
  Fintype.ofEquiv _ (toSubtypeEquiv n).symm

/-- Every triangulation of a convex `n`-gon has exactly `n - 3` diagonals. -/
@[simp] theorem card_diagonals {n : ℕ} (T : PolygonTriangulation n) :
    T.diagonals.card = n - 3 := T.isNClique.card_eq

/-- The diagonals of a triangulation form a clique in `polygonDiagonalGraph n`. -/
theorem isClique {n : ℕ} (T : PolygonTriangulation n) :
    (polygonDiagonalGraph n).IsClique (T.diagonals : Set (PolygonDiagonal n)) :=
  T.isNClique.isClique

/-- No two diagonals belonging to the same triangulation cross in the interior. -/
theorem not_crosses_of_mem {n : ℕ} (T : PolygonTriangulation n)
    {d₁ d₂ : PolygonDiagonal n} (h₁ : d₁ ∈ T.diagonals) (h₂ : d₂ ∈ T.diagonals) :
    ¬ d₁.Crosses d₂ := by
  by_cases h : d₁ = d₂
  · exact h ▸ PolygonDiagonal.not_crosses_self d₁
  · exact (T.isClique h₁ h₂ h).2

/-- Maximality of triangulations: any diagonal not crossing any diagonal of `T` already belongs to
`T`. -/
theorem mem_of_not_crosses {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (h : ∀ e ∈ T.diagonals, ¬ d.Crosses e) : d ∈ T.diagonals := by
  by_contra hd
  have hcl : (polygonDiagonalGraph n).IsClique ((insert d T.diagonals : Finset _) : Set _) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hd]
    exact ⟨T.isClique, fun e he ↦ ⟨fun hde ↦ hd (hde ▸ he), h e he⟩⟩
  have hle := card_le_sub_three_of_isClique hcl
  rw [Finset.card_insert_of_notMem hd, T.card_diagonals] at hle; omega

/-- Every polygon with at most `3` vertices has a unique triangulation (with empty diagonal set). -/
theorem card_polygonTriangulation_of_le_three {n : ℕ} (hn : n ≤ 3) :
    Fintype.card (PolygonTriangulation n) = 1 := by
  have := PolygonDiagonal.isEmpty_of_lt_four (n := n) (by omega)
  refine Fintype.card_eq_one_iff.mpr ⟨⟨∅, by simp, by simp; omega⟩, fun T ↦ ?_⟩
  ext d; exact (IsEmpty.false d).elim

/-! ### Dihedral Symmetries on Triangulations -/

/-- Mapping a triangulation's diagonals by a crossing-preserving bijection preserves the
`(n - 3)`-clique property. -/
theorem isNClique_map_equiv {n : ℕ} (T : PolygonTriangulation n)
    (e : PolygonDiagonal n ≃ PolygonDiagonal n)
    (hcr : ∀ a b, (e a).Crosses (e b) ↔ a.Crosses b) :
    (polygonDiagonalGraph n).IsNClique (n - 3) (T.diagonals.map e.toEmbedding) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, T.card_diagonals]⟩
  simp only [Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨hxy, by rw [hcr]; exact T.not_crosses_of_mem ha hb⟩

/-- Rotate a triangulation by `+1 (mod n)` around the boundary cycle. -/
def rotate {n : ℕ} (T : PolygonTriangulation n) : PolygonTriangulation n :=
  ⟨T.diagonals.map (PolygonDiagonal.rotateEquiv n).toEmbedding,
    isNClique_map_equiv T _ fun _ _ ↦ PolygonDiagonal.crosses_rotate_iff⟩

/-- Definitional equation for `PolygonTriangulation.rotate`. -/
lemma rotate_def {n : ℕ} (T : PolygonTriangulation n) :
    T.rotate.diagonals = T.diagonals.map (PolygonDiagonal.rotateEquiv n).toEmbedding := by rfl

/-- Rotate a triangulation by `-1 (mod n)` around the boundary cycle. -/
def rotateInv {n : ℕ} (T : PolygonTriangulation n) : PolygonTriangulation n :=
  ⟨T.diagonals.map (PolygonDiagonal.rotateEquiv n).symm.toEmbedding,
    isNClique_map_equiv T _ fun a b ↦ by
      simpa only [PolygonDiagonal.rotateEquiv_symm_apply, PolygonDiagonal.rotate_rotateInv] using
        (PolygonDiagonal.crosses_rotate_iff (d₁ := a.rotateInv) (d₂ := b.rotateInv)).symm⟩

/-- Definitional equation for `PolygonTriangulation.rotateInv`. -/
lemma rotateInv_def {n : ℕ} (T : PolygonTriangulation n) :
    T.rotateInv.diagonals =
      T.diagonals.map (PolygonDiagonal.rotateEquiv n).symm.toEmbedding := by rfl

/-- Membership in `T.rotate`: `d ∈ T.rotate` iff `d.rotateInv ∈ T`. -/
@[simp] theorem mem_rotate_iff {n : ℕ} {T : PolygonTriangulation n} {d : PolygonDiagonal n} :
    d ∈ T.rotate.diagonals ↔ d.rotateInv ∈ T.diagonals := by
  simp only [rotate_def, Finset.mem_map, Equiv.toEmbedding_apply, PolygonDiagonal.rotateEquiv_apply]
  exact ⟨fun ⟨_, he, h⟩ ↦ by rw [← h, PolygonDiagonal.rotateInv_rotate]; exact he,
    fun h ↦ ⟨d.rotateInv, h, PolygonDiagonal.rotate_rotateInv d⟩⟩

/-- Membership of a rotated diagonal in `T.rotate`. -/
theorem rotate_mem_rotate_iff {n : ℕ} {T : PolygonTriangulation n} {d : PolygonDiagonal n} :
    d.rotate ∈ T.rotate.diagonals ↔ d ∈ T.diagonals := by simp

/-- Membership in `T.rotateInv`: `d ∈ T.rotateInv` iff `d.rotate ∈ T`. -/
@[simp] theorem mem_rotateInv_iff {n : ℕ} {T : PolygonTriangulation n} {d : PolygonDiagonal n} :
    d ∈ T.rotateInv.diagonals ↔ d.rotate ∈ T.diagonals := by
  simp only [rotateInv_def, Finset.mem_map, Equiv.toEmbedding_apply,
    PolygonDiagonal.rotateEquiv_symm_apply]
  exact ⟨fun ⟨_, he, h⟩ ↦ by rw [← h, PolygonDiagonal.rotate_rotateInv]; exact he,
    fun h ↦ ⟨d.rotate, h, PolygonDiagonal.rotateInv_rotate d⟩⟩

/-- Inverse rotation cancels forward rotation on triangulations. -/
@[simp] theorem rotateInv_rotate {n : ℕ} (T : PolygonTriangulation n) :
    T.rotate.rotateInv = T := by ext d; simp

/-- Forward rotation cancels inverse rotation on triangulations. -/
@[simp] theorem rotate_rotateInv {n : ℕ} (T : PolygonTriangulation n) :
    T.rotateInv.rotate = T := by ext d; simp

/-- Cyclic rotation `+1 (mod n)` as a bijection on `PolygonTriangulation n`. -/
def rotateEquiv (n : ℕ) : PolygonTriangulation n ≃ PolygonTriangulation n :=
  ⟨rotate, rotateInv, rotateInv_rotate, rotate_rotateInv⟩

/-- Definitional equation for `PolygonTriangulation.rotateEquiv`. -/
lemma rotateEquiv_def (n : ℕ) :
    rotateEquiv n = ⟨rotate, rotateInv, rotateInv_rotate, rotate_rotateInv⟩ := by rfl

/-- Applying `rotateEquiv` gives `PolygonTriangulation.rotate`. -/
@[simp, grind =] lemma rotateEquiv_apply {n : ℕ} (T : PolygonTriangulation n) :
    rotateEquiv n T = T.rotate := by rfl

/-- Applying `(rotateEquiv n).symm` gives `PolygonTriangulation.rotateInv`. -/
@[simp, grind =] lemma rotateEquiv_symm_apply {n : ℕ} (T : PolygonTriangulation n) :
    (rotateEquiv n).symm T = T.rotateInv := by rfl

/-- Reflect a triangulation across the symmetry axis `i ↦ n - 1 - i`. -/
def reflect {n : ℕ} (T : PolygonTriangulation n) : PolygonTriangulation n :=
  ⟨T.diagonals.map (PolygonDiagonal.reflectEquiv n).toEmbedding,
    isNClique_map_equiv T _ fun _ _ ↦ PolygonDiagonal.crosses_reflect_iff⟩

/-- Definitional equation for `PolygonTriangulation.reflect`. -/
lemma reflect_def {n : ℕ} (T : PolygonTriangulation n) :
    T.reflect.diagonals = T.diagonals.map (PolygonDiagonal.reflectEquiv n).toEmbedding := by rfl

/-- Membership in `T.reflect`: `d ∈ T.reflect` iff `d.reflect ∈ T`. -/
@[simp] theorem mem_reflect_iff {n : ℕ} {T : PolygonTriangulation n} {d : PolygonDiagonal n} :
    d ∈ T.reflect.diagonals ↔ d.reflect ∈ T.diagonals := by
  simp only [reflect_def, Finset.mem_map, Equiv.toEmbedding_apply,
    PolygonDiagonal.reflectEquiv_apply]
  exact ⟨fun ⟨_, he, h⟩ ↦ by rw [← h, PolygonDiagonal.reflect_reflect]; exact he,
    fun h ↦ ⟨d.reflect, h, PolygonDiagonal.reflect_reflect d⟩⟩

/-- Membership of a reflected diagonal in `T.reflect`. -/
theorem reflect_mem_reflect_iff {n : ℕ} {T : PolygonTriangulation n} {d : PolygonDiagonal n} :
    d.reflect ∈ T.reflect.diagonals ↔ d ∈ T.diagonals := by simp

/-- Reflection of triangulations is an involution. -/
@[simp] theorem reflect_reflect {n : ℕ} (T : PolygonTriangulation n) :
    T.reflect.reflect = T := by ext d; simp

/-- Reflection `i ↦ n - 1 - i` as an involutive bijection on `PolygonTriangulation n`. -/
def reflectEquiv (n : ℕ) : PolygonTriangulation n ≃ PolygonTriangulation n :=
  ⟨reflect, reflect, reflect_reflect, reflect_reflect⟩

/-- Definitional equation for `PolygonTriangulation.reflectEquiv`. -/
lemma reflectEquiv_def (n : ℕ) :
    reflectEquiv n = ⟨reflect, reflect, reflect_reflect, reflect_reflect⟩ := by rfl

/-- Applying `reflectEquiv` gives `PolygonTriangulation.reflect`. -/
@[simp, grind =] lemma reflectEquiv_apply {n : ℕ} (T : PolygonTriangulation n) :
    reflectEquiv n T = T.reflect := by rfl

/-- Applying `(reflectEquiv n).symm` gives `PolygonTriangulation.reflect`. -/
@[simp, grind =] lemma reflectEquiv_symm_apply {n : ℕ} (T : PolygonTriangulation n) :
    (reflectEquiv n).symm T = T.reflect := by rfl

end PolygonTriangulation

/-! ### Sub-Polygon Diagonal Liftings and Diagonal Splitting -/

namespace PolygonDiagonal

/-- Embed diagonals of the inner `(d.hi - d.lo + 1)`-gon spanned by vertices `d.lo, ..., d.hi`
into the ambient `n`-gon. -/
def liftInner {n : ℕ} (d : PolygonDiagonal n) :
    PolygonDiagonal (d.hi.val - d.lo.val + 1) ↪ PolygonDiagonal n where
  toFun e :=
    { lo := ⟨e.lo.val + d.lo.val, by
        have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := d.hi.isLt; omega⟩
      hi := ⟨e.hi.val + d.lo.val, by have := e.hi.isLt; have := d.hi.isLt; omega⟩
      lo_add_one_lt_hi := by simp; have := e.lo_add_one_lt_hi; omega
      not_wrap := by
        simp only; rintro ⟨h1, h2⟩
        have := d.not_wrap; have := e.hi.isLt; have := d.hi.isLt; omega }
  inj' e₁ e₂ h := by
    have h1 := congrArg (·.lo.val) h
    have h2 := congrArg (·.hi.val) h
    dsimp only at h1 h2
    ext <;> omega

/-- Definitional equation for the lower endpoint of `PolygonDiagonal.liftInner`. -/
@[simp, grind =] lemma liftInner_lo {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) :
    (liftInner d e).lo.val = e.lo.val + d.lo.val := by rfl

/-- Definitional equation for the upper endpoint of `PolygonDiagonal.liftInner`. -/
@[simp, grind =] lemma liftInner_hi {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) :
    (liftInner d e).hi.val = e.hi.val + d.lo.val := by rfl

/-- Embed diagonals of the outer `(n - (d.hi - d.lo) + 1)`-gon spanned by vertices
`0, ..., d.lo, d.hi, ..., n - 1` into the ambient `n`-gon. -/
def liftOuter {n : ℕ} (d : PolygonDiagonal n) :
    PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1) ↪ PolygonDiagonal n where
  toFun e :=
    { lo := ⟨if e.lo.val ≤ d.lo.val then e.lo.val else e.lo.val + (d.hi.val - d.lo.val - 1), by
        have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; have := e.hi.isLt
        have := d.hi.isLt; split_ifs <;> omega⟩
      hi := ⟨if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val + (d.hi.val - d.lo.val - 1), by
        have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; have := e.hi.isLt
        have := d.hi.isLt; split_ifs <;> omega⟩
      lo_add_one_lt_hi := by
        have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; simp only; split_ifs <;> omega
      not_wrap := by
        have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi
        have := e.not_wrap; have := d.not_wrap; have := d.hi.isLt; simp only; split_ifs <;> omega }
  inj' e₁ e₂ h := by
    have := d.lo_add_one_lt_hi
    have h1 := congrArg (·.lo.val) h
    have h2 := congrArg (·.hi.val) h
    dsimp only at h1 h2
    ext <;> split_ifs at h1 h2 <;> omega

/-- Definitional equation for the lower endpoint of `PolygonDiagonal.liftOuter`. -/
@[simp, grind =] lemma liftOuter_lo {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) :
    (liftOuter d e).lo.val =
      if e.lo.val ≤ d.lo.val then e.lo.val else e.lo.val + (d.hi.val - d.lo.val - 1) := by rfl

/-- Definitional equation for the upper endpoint of `PolygonDiagonal.liftOuter`. -/
@[simp, grind =] lemma liftOuter_hi {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) :
    (liftOuter d e).hi.val =
      if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val + (d.hi.val - d.lo.val - 1) := by rfl

/-- `liftInner` preserves and reflects interior crossing. -/
@[simp] theorem crosses_liftInner_iff {n : ℕ} (d : PolygonDiagonal n)
    {e₁ e₂ : PolygonDiagonal (d.hi.val - d.lo.val + 1)} :
    (liftInner d e₁).Crosses (liftInner d e₂) ↔ e₁.Crosses e₂ := by
  simp only [_root_.PolygonDiagonal.crosses_iff, liftInner_lo, liftInner_hi]; omega

/-- `liftOuter` preserves and reflects interior crossing. -/
@[simp] theorem crosses_liftOuter_iff {n : ℕ} (d : PolygonDiagonal n)
    {e₁ e₂ : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)} :
    (liftOuter d e₁).Crosses (liftOuter d e₂) ↔ e₁.Crosses e₂ := by
  have := d.lo_add_one_lt_hi; have := e₁.lo_add_one_lt_hi; have := e₂.lo_add_one_lt_hi
  simp only [_root_.PolygonDiagonal.crosses_iff, liftOuter_lo, liftOuter_hi]; split_ifs <;> omega

/-- No inner lifted diagonal equals the splitting diagonal `d`. -/
theorem liftInner_ne_self {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) : liftInner d e ≠ d := fun h ↦ by
  have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
  have := e.not_wrap; have := d.lo_add_one_lt_hi
  simp only [liftInner_lo, liftInner_hi] at h1 h2; omega

/-- No inner lifted diagonal crosses the splitting diagonal `d`. -/
theorem not_crosses_liftInner {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) : ¬ d.Crosses (liftInner d e) := by
  have := e.hi.isLt
  simp only [_root_.PolygonDiagonal.crosses_iff, liftInner_lo, liftInner_hi]; omega

/-- No outer lifted diagonal equals the splitting diagonal `d`. -/
theorem liftOuter_ne_self {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) : liftOuter d e ≠ d := fun h ↦ by
  have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
  have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi
  simp only [liftOuter_lo, liftOuter_hi] at h1 h2; split_ifs at h1 h2 <;> omega

/-- No outer lifted diagonal crosses the splitting diagonal `d`. -/
theorem not_crosses_liftOuter {n : ℕ} (d : PolygonDiagonal n)
    (e : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) : ¬ d.Crosses (liftOuter d e) := by
  have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi
  simp only [_root_.PolygonDiagonal.crosses_iff, liftOuter_lo, liftOuter_hi]; split_ifs <;> omega

/-- Inner and outer lifted diagonals are always distinct. -/
theorem liftInner_ne_liftOuter {n : ℕ} (d : PolygonDiagonal n)
    (e₁ : PolygonDiagonal (d.hi.val - d.lo.val + 1))
    (e₂ : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) :
    liftInner d e₁ ≠ liftOuter d e₂ :=
  fun h ↦ by
    have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := e₁.lo_add_one_lt_hi
    have := e₁.hi.isLt; have := e₁.not_wrap; have := e₂.lo_add_one_lt_hi
    have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [liftInner_lo, liftInner_hi, liftOuter_lo, liftOuter_hi] at h1 h2
    split_ifs at h1 h2 <;> omega

/-- No inner lifted diagonal crosses any outer lifted diagonal. -/
theorem not_crosses_liftInner_liftOuter {n : ℕ} (d : PolygonDiagonal n)
    (e₁ : PolygonDiagonal (d.hi.val - d.lo.val + 1))
    (e₂ : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)) :
    ¬ (liftInner d e₁).Crosses (liftOuter d e₂) := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := e₁.lo_add_one_lt_hi
  have := e₁.hi.isLt; have := e₁.not_wrap; have := e₂.lo_add_one_lt_hi
  simp only [_root_.PolygonDiagonal.crosses_iff, liftInner_lo, liftInner_hi, liftOuter_lo,
    liftOuter_hi]
  split_ifs <;> omega

/-- Range characterization of `liftInner d`: `e` lies in the image of `liftInner d` iff `e ≠ d`
and both endpoints of `e` lie in `[d.lo, d.hi]`. -/
theorem exists_liftInner_iff {n : ℕ} {d e : PolygonDiagonal n} :
    (∃ e₁, liftInner d e₁ = e) ↔ e ≠ d ∧ d.lo.val ≤ e.lo.val ∧ e.hi.val ≤ d.hi.val := by
  have hd1 := d.lo_add_one_lt_hi
  constructor
  · rintro ⟨e₁, rfl⟩
    have := e₁.hi.isLt
    exact ⟨liftInner_ne_self d e₁, by simp, by simp; omega⟩
  · rintro ⟨hne, hlo, hhi⟩
    have he1 := e.lo_add_one_lt_hi
    have hneq : ¬ (e.lo.val = d.lo.val ∧ e.hi.val = d.hi.val) :=
      fun ⟨h1, h2⟩ ↦ hne (_root_.PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
    refine ⟨⟨⟨e.lo.val - d.lo.val, by omega⟩, ⟨e.hi.val - d.lo.val, by omega⟩,
      by simp; omega, by simp; omega⟩, ?_⟩
    ext <;> simp only [liftInner_lo, liftInner_hi] <;> omega

/-- Range characterization of `liftOuter d`: `e` lies in the image of `liftOuter d` iff `e ≠ d`
and neither endpoint of `e` lies strictly between `d.lo` and `d.hi`. -/
theorem exists_liftOuter_iff {n : ℕ} {d e : PolygonDiagonal n} :
    (∃ e₂, liftOuter d e₂ = e) ↔
      e ≠ d ∧ (e.lo.val ≤ d.lo.val ∨ d.hi.val ≤ e.lo.val) ∧
        (e.hi.val ≤ d.lo.val ∨ d.hi.val ≤ e.hi.val) := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  have he1 := e.lo_add_one_lt_hi; have := e.hi.isLt; have := e.not_wrap
  constructor
  · rintro ⟨e₂, rfl⟩
    refine ⟨liftOuter_ne_self d e₂, ?_, ?_⟩
    · simp only [liftOuter_lo]; split_ifs <;> omega
    · simp only [liftOuter_hi]; split_ifs <;> omega
  · rintro ⟨hne, hlo, hhi⟩
    have hneq : ¬ (e.lo.val = d.lo.val ∧ e.hi.val = d.hi.val) :=
      fun ⟨h1, h2⟩ ↦ hne (_root_.PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
    refine ⟨⟨⟨if e.lo.val ≤ d.lo.val then e.lo.val
        else e.lo.val - (d.hi.val - d.lo.val - 1), by split_ifs <;> omega⟩,
      ⟨if e.hi.val ≤ d.lo.val then e.hi.val
        else e.hi.val - (d.hi.val - d.lo.val - 1), by split_ifs <;> omega⟩,
      by simp only; split_ifs <;> omega, by simp only; split_ifs <;> omega⟩, ?_⟩
    ext <;> simp only [liftOuter_lo, liftOuter_hi] <;> split_ifs <;> omega

/-- Every diagonal distinct from and not crossing `d` arises from either `liftInner d` or
`liftOuter d`. -/
theorem exists_liftInner_or_liftOuter {n : ℕ} {d e : PolygonDiagonal n}
    (hne : e ≠ d) (hnc : ¬ d.Crosses e) :
    (∃ e₁, liftInner d e₁ = e) ∨ (∃ e₂, liftOuter d e₂ = e) := by
  rw [_root_.PolygonDiagonal.crosses_iff] at hnc
  by_cases hin : d.lo.val ≤ e.lo.val ∧ e.hi.val ≤ d.hi.val
  · exact Or.inl (exists_liftInner_iff.mpr ⟨hne, hin.1, hin.2⟩)
  · refine Or.inr (exists_liftOuter_iff.mpr ⟨hne, ?_, ?_⟩) <;> omega

end PolygonDiagonal

namespace PolygonTriangulation

/-- Pulling back a non-crossing diagonal set along a crossing-preserving embedding yields a
non-crossing diagonal set. -/
theorem isClique_filter_embedding {n m : ℕ} {S : Finset (PolygonDiagonal n)}
    (f : PolygonDiagonal m ↪ PolygonDiagonal n)
    (hcr : ∀ a b, (f a).Crosses (f b) ↔ a.Crosses b)
    (hcl : (polygonDiagonalGraph n).IsClique (S : Set (PolygonDiagonal n))) :
    (polygonDiagonalGraph m).IsClique ((Finset.univ.filter (f · ∈ S) : Finset _) : Set _) :=
  fun e₁ he₁ e₂ he₂ hne ↦
    ⟨hne, fun hc ↦ (hcl (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
      (f.injective.ne hne)).2 ((hcr e₁ e₂).mpr hc)⟩

/-- Diagonal splitting bijection: triangulations of an `n`-gon containing a fixed diagonal `d`
correspond bijectively to pairs of triangulations of the inner `(d.hi - d.lo + 1)`-gon and outer
`(n - (d.hi - d.lo) + 1)`-gon. -/
def splitDiagonalEquiv {n : ℕ} (d : PolygonDiagonal n) :
    { T : PolygonTriangulation n // d ∈ T.diagonals } ≃
      PolygonTriangulation (d.hi.val - d.lo.val + 1) ×
        PolygonTriangulation (n - (d.hi.val - d.lo.val) + 1) where
  toFun Th :=
    let T := Th.val; let hd := Th.property
    let n₁ := d.hi.val - d.lo.val + 1; let n₂ := n - (d.hi.val - d.lo.val) + 1
    let S₁ : Finset (PolygonDiagonal n₁) :=
      Finset.univ.filter (PolygonDiagonal.liftInner d · ∈ T.diagonals)
    let S₂ : Finset (PolygonDiagonal n₂) :=
      Finset.univ.filter (PolygonDiagonal.liftOuter d · ∈ T.diagonals)
    have hcl₁ : (polygonDiagonalGraph n₁).IsClique (S₁ : Set _) :=
      isClique_filter_embedding (PolygonDiagonal.liftInner d)
        (fun _ _ ↦ PolygonDiagonal.crosses_liftInner_iff d) T.isClique
    have hcl₂ : (polygonDiagonalGraph n₂).IsClique (S₂ : Set _) :=
      isClique_filter_embedding (PolygonDiagonal.liftOuter d)
        (fun _ _ ↦ PolygonDiagonal.crosses_liftOuter_iff d) T.isClique
    have hsub : T.diagonals.erase d ⊆
        S₁.map (PolygonDiagonal.liftInner d) ∪ S₂.map (PolygonDiagonal.liftOuter d) :=
      fun e he ↦ by
        have ⟨hed, heT⟩ := Finset.mem_erase.mp he
        rcases PolygonDiagonal.exists_liftInner_or_liftOuter hed (T.not_crosses_of_mem hd heT) with
          ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
        · exact Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT⟩, rfl⟩)
    have hle₁ := card_le_sub_three_of_isClique hcl₁
    have hle₂ := card_le_sub_three_of_isClique hcl₂
    have hsum : (T.diagonals.erase d).card ≤ S₁.card + S₂.card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (by rw [Finset.card_map, Finset.card_map]))
    have her : (T.diagonals.erase d).card + 1 = n - 3 := by
      rw [Finset.card_erase_add_one hd, T.card_diagonals]
    have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
    (⟨S₁, hcl₁, by omega⟩, ⟨S₂, hcl₂, by omega⟩)
  invFun p :=
    let S := insert d
      (p.1.diagonals.map (PolygonDiagonal.liftInner d) ∪
        p.2.diagonals.map (PolygonDiagonal.liftOuter d))
    have hdnot : d ∉
        p.1.diagonals.map (PolygonDiagonal.liftInner d) ∪
          p.2.diagonals.map (PolygonDiagonal.liftOuter d) := by
      simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
      exact ⟨fun e _ ↦ PolygonDiagonal.liftInner_ne_self d e,
        fun e _ ↦ PolygonDiagonal.liftOuter_ne_self d e⟩
    have hdisj : Disjoint (p.1.diagonals.map (PolygonDiagonal.liftInner d))
        (p.2.diagonals.map (PolygonDiagonal.liftOuter d)) :=
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp hx₂
        exact PolygonDiagonal.liftInner_ne_liftOuter d e₁ e₂ heq.symm
    have hcl : (polygonDiagonalGraph n).IsClique (S : Set _) := fun x hx y hy hxy ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_map] at hx hy
      refine ⟨hxy, ?_⟩
      rcases hx with rfl | ⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩ <;>
        rcases hy with rfl | ⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
      · exact _root_.PolygonDiagonal.not_crosses_self _
      · exact PolygonDiagonal.not_crosses_liftInner _ e₂
      · exact PolygonDiagonal.not_crosses_liftOuter _ e₂
      · exact fun hc ↦ PolygonDiagonal.not_crosses_liftInner _ e₁ hc.symm
      · rw [PolygonDiagonal.crosses_liftInner_iff]; exact p.1.not_crosses_of_mem he₁ he₂
      · exact PolygonDiagonal.not_crosses_liftInner_liftOuter _ e₁ e₂
      · exact fun hc ↦ PolygonDiagonal.not_crosses_liftOuter _ e₁ hc.symm
      · exact fun hc ↦ PolygonDiagonal.not_crosses_liftInner_liftOuter _ e₂ e₁ hc.symm
      · rw [PolygonDiagonal.crosses_liftOuter_iff]; exact p.2.not_crosses_of_mem he₁ he₂
    have hcard : S.card = n - 3 := by
      have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
      rw [Finset.card_insert_of_notMem hdnot, Finset.card_union_of_disjoint hdisj,
        Finset.card_map, Finset.card_map, p.1.card_diagonals, p.2.card_diagonals]; omega
    ⟨⟨S, hcl, hcard⟩, Finset.mem_insert_self d _⟩
  left_inv Th := by
    obtain ⟨T, hd⟩ := Th
    refine Subtype.ext (PolygonTriangulation.ext (Finset.ext fun e ↦ ?_))
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ by rcases hx with rfl | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ <;> assumption, fun heT ↦ ?_⟩
    by_cases hed : e = d
    · exact Or.inl hed
    · rcases PolygonDiagonal.exists_liftInner_or_liftOuter hed (T.not_crosses_of_mem hd heT) with
        ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
      · exact Or.inr (Or.inl ⟨e₁, heT, rfl⟩)
      · exact Or.inr (Or.inr ⟨e₂, heT, rfl⟩)
  right_inv p := by
    rcases p with ⟨T₁, T₂⟩
    refine Prod.ext (PolygonTriangulation.ext (Finset.ext fun e ↦ ?_))
      (PolygonTriangulation.ext (Finset.ext fun e ↦ ?_))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
        Finset.mem_map]
      refine ⟨?_, fun he ↦ Or.inr (Or.inl ⟨e, he, rfl⟩)⟩
      rintro (h | ⟨e₁, he₁, h⟩ | ⟨e₂, _, h⟩)
      · exact (PolygonDiagonal.liftInner_ne_self d e h).elim
      · exact (PolygonDiagonal.liftInner d).injective h ▸ he₁
      · exact (PolygonDiagonal.liftInner_ne_liftOuter d e e₂ h.symm).elim
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
        Finset.mem_map]
      refine ⟨?_, fun he ↦ Or.inr (Or.inr ⟨e, he, rfl⟩)⟩
      rintro (h | ⟨e₁, _, h⟩ | ⟨e₂, he₂, h⟩)
      · exact (PolygonDiagonal.liftOuter_ne_self d e h).elim
      · exact (PolygonDiagonal.liftInner_ne_liftOuter d e₁ e h).elim
      · exact (PolygonDiagonal.liftOuter d).injective h ▸ he₂

/-- Membership in the inner triangulation under `splitDiagonalEquiv`. -/
@[simp] theorem mem_splitDiagonalEquiv_fst_iff {n : ℕ} {d : PolygonDiagonal n}
    {T : PolygonTriangulation n} (hd : d ∈ T.diagonals)
    {e : PolygonDiagonal (d.hi.val - d.lo.val + 1)} :
    e ∈ (splitDiagonalEquiv d ⟨T, hd⟩).1.diagonals ↔ PolygonDiagonal.liftInner d e ∈ T.diagonals :=
  by simp [splitDiagonalEquiv]

/-- Membership in the outer triangulation under `splitDiagonalEquiv`. -/
@[simp] theorem mem_splitDiagonalEquiv_snd_iff {n : ℕ} {d : PolygonDiagonal n}
    {T : PolygonTriangulation n} (hd : d ∈ T.diagonals)
    {e : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1)} :
    e ∈ (splitDiagonalEquiv d ⟨T, hd⟩).2.diagonals ↔ PolygonDiagonal.liftOuter d e ∈ T.diagonals :=
  by simp [splitDiagonalEquiv]

/-- Explicit diagonal set reconstructed by `(splitDiagonalEquiv d).symm`. -/
@[simp] theorem splitDiagonalEquiv_symm_diagonals {n : ℕ} {d : PolygonDiagonal n}
    (p : PolygonTriangulation (d.hi.val - d.lo.val + 1) ×
      PolygonTriangulation (n - (d.hi.val - d.lo.val) + 1)) :
    ((splitDiagonalEquiv d).symm p).val.diagonals =
      insert d (p.1.diagonals.map (PolygonDiagonal.liftInner d) ∪
        p.2.diagonals.map (PolygonDiagonal.liftOuter d)) := by rfl

end PolygonTriangulation
end

/-! ### Base-Edge Triangle Decomposition and Catalan Enumeration -/

namespace PolygonTriangulation

private def baseLeftLift {n : ℕ} (k : Fin (n - 2)) :
    PolygonDiagonal (k.val + 2) ↪ PolygonDiagonal n where
  toFun e :=
    { lo := ⟨e.lo.val, by have := e.lo.isLt; have := k.isLt; omega⟩
      hi := ⟨e.hi.val, by have := e.hi.isLt; have := k.isLt; omega⟩
      lo_add_one_lt_hi := e.lo_add_one_lt_hi
      not_wrap := by have := e.hi.isLt; have := k.isLt; simp; omega }
  inj' e₁ e₂ h := by
    have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    dsimp only at h1 h2; ext <;> omega

private def baseRightLift {n : ℕ} (k : Fin (n - 2)) :
    PolygonDiagonal (n - 1 - k.val) ↪ PolygonDiagonal n where
  toFun e :=
    { lo := ⟨e.lo.val + (k.val + 1), by have := e.lo.isLt; have := k.isLt; omega⟩
      hi := ⟨e.hi.val + (k.val + 1), by have := e.hi.isLt; have := k.isLt; omega⟩
      lo_add_one_lt_hi := by simp; have := e.lo_add_one_lt_hi; omega
      not_wrap := by simp }
  inj' e₁ e₂ h := by
    have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    dsimp only at h1 h2; ext <;> omega

private lemma baseLeftLift_lo {n : ℕ} (k : Fin (n - 2)) (e) :
    (baseLeftLift k e).lo.val = e.lo.val := rfl

private lemma baseLeftLift_hi {n : ℕ} (k : Fin (n - 2)) (e) :
    (baseLeftLift k e).hi.val = e.hi.val := rfl

private lemma baseRightLift_lo {n : ℕ} (k : Fin (n - 2)) (e) :
    (baseRightLift k e).lo.val = e.lo.val + (k.val + 1) := rfl

private lemma baseRightLift_hi {n : ℕ} (k : Fin (n - 2)) (e) :
    (baseRightLift k e).hi.val = e.hi.val + (k.val + 1) := rfl

private def baseBoundaryDiags {n : ℕ} (k : Fin (n - 2)) : Finset (PolygonDiagonal n) :=
  (if hL : 1 ≤ k.val then
    {⟨⟨0, by have := k.isLt; omega⟩, ⟨k.val + 1, by have := k.isLt; omega⟩,
      by simp; omega, by have := k.isLt; simp; omega⟩}
  else ∅) ∪
  (if hR : k.val + 3 < n then
    {⟨⟨k.val + 1, by omega⟩, ⟨n - 1, by omega⟩, by simp; omega, by simp⟩}
  else ∅)

private lemma mem_baseBoundaryDiags_iff {n : ℕ} (k : Fin (n - 2)) (e : PolygonDiagonal n) :
    e ∈ baseBoundaryDiags k ↔
      (e.lo.val = 0 ∧ e.hi.val = k.val + 1) ∨ (e.lo.val = k.val + 1 ∧ e.hi.val = n - 1) := by
  have := k.isLt; have he1 := e.lo_add_one_lt_hi; have := e.hi.isLt
  simp only [baseBoundaryDiags, Finset.mem_union]
  split_ifs <;> simp only [Finset.mem_singleton, Finset.notMem_empty, false_or, or_false]
  · exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl ⟨by rw [h], by rw [h]⟩)
        (fun h ↦ Or.inr ⟨by rw [h], by rw [h]⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2)))
        (fun ⟨h1, h2⟩ ↦ Or.inr (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2)))⟩
  · exact ⟨fun h ↦ Or.inl ⟨by rw [h], by rw [h]⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
        (fun ⟨_, _⟩ ↦ by omega)⟩
  · exact ⟨fun h ↦ Or.inr ⟨by rw [h], by rw [h]⟩,
      fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega)
        (fun ⟨h1, h2⟩ ↦ PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))⟩
  · exact ⟨False.elim, fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega) (fun ⟨_, _⟩ ↦ by omega)⟩

private lemma card_baseBoundaryDiags {n : ℕ} (k : Fin (n - 2)) :
    (baseBoundaryDiags k).card =
      (if 1 ≤ k.val then 1 else 0) + (if k.val + 3 < n then 1 else 0) := by
  unfold baseBoundaryDiags
  split_ifs with h1 h2 h3
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr fun h ↦ by
      have := congrArg (·.lo.val) h; dsimp only at this; omega)]
    simp
  all_goals simp

private def baseVertex {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n) : Fin (n - 2) :=
  if h : ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).Nonempty then
    ⟨((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).max' h - 1, by
      have hm := Finset.max'_mem _ h
      simp only [Finset.mem_image, Finset.mem_filter] at hm
      obtain ⟨e, ⟨_, he0⟩, hehi⟩ := hm
      have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := e.not_wrap; omega⟩
  else ⟨0, by omega⟩

private lemma baseVertex_spec {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n) :
    let k := baseVertex hn T
    (∀ e ∈ T.diagonals, ¬ (e.lo.val < k.val + 1 ∧ k.val + 1 < e.hi.val)) ∧
      (∀ d ∈ baseBoundaryDiags k, d ∈ T.diagonals) := by
  dsimp only
  by_cases hS : ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).Nonempty
  · have hkval : (baseVertex hn T).val =
        ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).max' hS - 1 := by
      unfold baseVertex; split_ifs; rfl
    have hm := Finset.max'_mem _ hS
    simp only [Finset.mem_image, Finset.mem_filter] at hm
    obtain ⟨dL, ⟨hdLT, hdL0⟩, hdLhi⟩ := hm
    have := dL.lo_add_one_lt_hi; have := dL.hi.isLt; have := dL.not_wrap
    have hv : (baseVertex hn T).val + 1 = dL.hi.val := by omega
    have hno : ∀ e ∈ T.diagonals,
        ¬ (e.lo.val < (baseVertex hn T).val + 1 ∧ (baseVertex hn T).val + 1 < e.hi.val) := by
      intro e heT ⟨h1, h2⟩
      by_cases he0 : e.lo.val = 0
      · have hle : e.hi.val ≤ ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).max' hS :=
          Finset.le_max' _ e.hi.val
            (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, he0⟩, rfl⟩)
        omega
      · exact T.not_crosses_of_mem hdLT heT
          (PolygonDiagonal.crosses_iff.mpr (Or.inl ⟨by omega, by omega, by omega⟩))
    refine ⟨hno, fun d hd ↦ ?_⟩
    rcases (mem_baseBoundaryDiags_iff _ d).mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (PolygonDiagonal.ext (Fin.ext (by omega)) (Fin.ext (by omega)) : d = dL) ▸ hdLT
    · refine T.mem_of_not_crosses fun e heT hc ↦ ?_
      rcases PolygonDiagonal.crosses_iff.mp hc with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · have := e.hi.isLt; omega
      · exact hno e heT ⟨by omega, by omega⟩
  · have hkval : (baseVertex hn T).val = 0 := by unfold baseVertex; split_ifs; rfl
    have hno0 : ∀ e ∈ T.diagonals, e.lo.val ≠ 0 := fun e heT he0 ↦
      hS ⟨e.hi.val, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, he0⟩, rfl⟩⟩
    refine ⟨fun e heT ⟨_, _⟩ ↦ hno0 e heT (by omega), fun d hd ↦ ?_⟩
    rcases (mem_baseBoundaryDiags_iff _ d).mp hd with ⟨_, _⟩ | ⟨_, _⟩
    · have := d.lo_add_one_lt_hi; omega
    · refine T.mem_of_not_crosses fun e heT hc ↦ ?_
      rcases PolygonDiagonal.crosses_iff.mp hc with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · have := e.hi.isLt; omega
      · exact hno0 e heT (by omega)

private lemma baseTriangle_mem_decomp {n : ℕ} (k : Fin (n - 2)) (e : PolygonDiagonal n)
    (hnc : ¬ (e.lo.val < k.val + 1 ∧ k.val + 1 < e.hi.val)) :
    e ∈ baseBoundaryDiags k ∨ (∃ e₁, baseLeftLift k e₁ = e) ∨ (∃ e₂, baseRightLift k e₂ = e) := by
  have he1 := e.lo_add_one_lt_hi; have := e.hi.isLt; have hk := k.isLt
  by_cases hB : e ∈ baseBoundaryDiags k
  · exact Or.inl hB
  · rw [mem_baseBoundaryDiags_iff] at hB
    by_cases hL : e.hi.val ≤ k.val + 1
    · exact Or.inr (Or.inl ⟨⟨⟨e.lo.val, by omega⟩, ⟨e.hi.val, by omega⟩, he1, by simp; omega⟩,
        by ext <;> simp only [baseLeftLift_lo, baseLeftLift_hi]⟩)
    · exact Or.inr (Or.inr ⟨⟨⟨e.lo.val - (k.val + 1), by omega⟩,
          ⟨e.hi.val - (k.val + 1), by omega⟩, by simp; omega, by simp; omega⟩,
        by ext <;> simp only [baseRightLift_lo, baseRightLift_hi] <;> omega⟩)

private def baseTriangleToFun {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n) :
    Σ k : Fin (n - 2),
      PolygonTriangulation (k.val + 2) × PolygonTriangulation (n - 1 - k.val) :=
  let k := baseVertex hn T
  let S₁ : Finset (PolygonDiagonal (k.val + 2)) :=
    Finset.univ.filter (baseLeftLift k · ∈ T.diagonals)
  let S₂ : Finset (PolygonDiagonal (n - 1 - k.val)) :=
    Finset.univ.filter (baseRightLift k · ∈ T.diagonals)
  have hcl₁ : (polygonDiagonalGraph (k.val + 2)).IsClique (S₁ : Set _) :=
    isClique_filter_embedding (baseLeftLift k)
      (fun _ _ ↦ by simp only [PolygonDiagonal.crosses_iff, baseLeftLift_lo, baseLeftLift_hi])
      T.isClique
  have hcl₂ : (polygonDiagonalGraph (n - 1 - k.val)).IsClique (S₂ : Set _) :=
    isClique_filter_embedding (baseRightLift k) (fun _ _ ↦ by
      simp only [PolygonDiagonal.crosses_iff, baseRightLift_lo, baseRightLift_hi]; omega) T.isClique
  have hsub : T.diagonals ⊆
      baseBoundaryDiags k ∪ S₁.map (baseLeftLift k) ∪ S₂.map (baseRightLift k) := fun e he ↦ by
    rcases baseTriangle_mem_decomp k e ((baseVertex_spec hn T).1 e he) with
      hB | ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  have hle₁ := card_le_sub_three_of_isClique hcl₁; have hle₂ := card_le_sub_three_of_isClique hcl₂
  have hsum : T.diagonals.card ≤ (baseBoundaryDiags k).card + S₁.card + S₂.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (baseBoundaryDiags k ∪ S₁.map (baseLeftLift k))
      (S₂.map (baseRightLift k))
    have h3 := Finset.card_union_le (baseBoundaryDiags k) (S₁.map (baseLeftLift k))
    rw [Finset.card_map] at h2 h3; omega
  have hcardT := T.card_diagonals; have hcardB := card_baseBoundaryDiags k; have hk := k.isLt
  ⟨k, ⟨S₁, hcl₁, by split_ifs at hcardB <;> omega⟩, ⟨S₂, hcl₂, by split_ifs at hcardB <;> omega⟩⟩

private lemma baseLeftLift_notMem_boundary {n : ℕ} (k : Fin (n - 2))
    (e : PolygonDiagonal (k.val + 2)) : baseLeftLift k e ∉ baseBoundaryDiags k := by
  rw [mem_baseBoundaryDiags_iff]; have := e.hi.isLt; have := e.not_wrap; have := k.isLt
  simp only [baseLeftLift_lo, baseLeftLift_hi]; omega

private lemma baseRightLift_notMem_boundary {n : ℕ} (k : Fin (n - 2))
    (e : PolygonDiagonal (n - 1 - k.val)) : baseRightLift k e ∉ baseBoundaryDiags k := by
  rw [mem_baseBoundaryDiags_iff]; have := e.hi.isLt; have := e.not_wrap; have := k.isLt
  simp only [baseRightLift_lo, baseRightLift_hi]; omega

private lemma baseLeftLift_ne_baseRightLift {n : ℕ} (k : Fin (n - 2))
    (e₁ : PolygonDiagonal (k.val + 2)) (e₂ : PolygonDiagonal (n - 1 - k.val)) :
    baseLeftLift k e₁ ≠ baseRightLift k e₂ := fun h ↦ by
  have hlo := congrArg (·.lo.val) h; have hhi := congrArg (·.hi.val) h
  have := e₁.lo_add_one_lt_hi; have := e₁.hi.isLt; have := e₂.lo_add_one_lt_hi
  simp only [baseLeftLift_lo, baseLeftLift_hi, baseRightLift_lo, baseRightLift_hi] at hlo hhi
  omega

private def baseTriangleInvFun {n : ℕ}
    (s : Σ k : Fin (n - 2),
      PolygonTriangulation (k.val + 2) × PolygonTriangulation (n - 1 - k.val)) :
    PolygonTriangulation n :=
  let k := s.1; let B := baseBoundaryDiags k
  let M₁ := s.2.1.diagonals.map (baseLeftLift k); let M₂ := s.2.2.diagonals.map (baseRightLift k)
  have hB₁ : Disjoint B M₁ := Finset.disjoint_left.mpr fun _ hB hM ↦ by
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp hM; exact baseLeftLift_notMem_boundary k e₁ hB
  have hB₂ : Disjoint B M₂ := Finset.disjoint_left.mpr fun _ hB hM ↦ by
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_map.mp hM; exact baseRightLift_notMem_boundary k e₂ hB
  have h₁₂ : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun _ hM₁ hM₂ ↦ by
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp hM₁; obtain ⟨e₂, _, h⟩ := Finset.mem_map.mp hM₂
    exact baseLeftLift_ne_baseRightLift k e₁ e₂ h.symm
  have hcl : (polygonDiagonalGraph n).IsClique ((B ∪ M₁ ∪ M₂ : Finset _) : Set _) :=
    fun x hx y hy hxy ↦ by
      simp only [Finset.mem_coe, Finset.mem_union, M₁, M₂, Finset.mem_map] at hx hy
      refine ⟨hxy, ?_⟩
      rcases hx with (hxB | ⟨e₁, he₁, rfl⟩) | ⟨e₁, he₁, rfl⟩ <;>
        rcases hy with (hyB | ⟨e₂, he₂, rfl⟩) | ⟨e₂, he₂, rfl⟩
      · rw [mem_baseBoundaryDiags_iff] at hxB hyB; rw [PolygonDiagonal.crosses_iff]; omega
      · rw [mem_baseBoundaryDiags_iff] at hxB; have := e₂.hi.isLt
        simp only [PolygonDiagonal.crosses_iff, baseLeftLift_lo, baseLeftLift_hi]; omega
      · rw [mem_baseBoundaryDiags_iff] at hxB; have := e₂.hi.isLt; have := k.isLt
        simp only [PolygonDiagonal.crosses_iff, baseRightLift_lo, baseRightLift_hi]; omega
      · rw [mem_baseBoundaryDiags_iff] at hyB; have := e₁.hi.isLt
        simp only [PolygonDiagonal.crosses_iff, baseLeftLift_lo, baseLeftLift_hi]; omega
      · simpa only [PolygonDiagonal.crosses_iff, baseLeftLift_lo, baseLeftLift_hi] using
          s.2.1.not_crosses_of_mem he₁ he₂
      · have := e₁.hi.isLt; simp only [PolygonDiagonal.crosses_iff, baseLeftLift_lo,
          baseLeftLift_hi, baseRightLift_lo, baseRightLift_hi]; omega
      · rw [mem_baseBoundaryDiags_iff] at hyB; have := e₁.hi.isLt; have := k.isLt
        simp only [PolygonDiagonal.crosses_iff, baseRightLift_lo, baseRightLift_hi]; omega
      · have := e₂.hi.isLt; simp only [PolygonDiagonal.crosses_iff, baseLeftLift_lo,
          baseLeftLift_hi, baseRightLift_lo, baseRightLift_hi]; omega
      · have hnc := s.2.2.not_crosses_of_mem he₁ he₂
        simp only [PolygonDiagonal.crosses_iff, baseRightLift_lo, baseRightLift_hi] at hnc ⊢; omega
  have hcard : (B ∪ M₁ ∪ M₂).card = n - 3 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hB₂, h₁₂⟩),
      Finset.card_union_of_disjoint hB₁, Finset.card_map, Finset.card_map,
      card_baseBoundaryDiags, s.2.1.card_diagonals, s.2.2.card_diagonals]
    have := k.isLt; split_ifs <;> omega
  ⟨B ∪ M₁ ∪ M₂, hcl, hcard⟩

public section

/-- Base-edge triangle decomposition: for `3 ≤ n`, every triangulation of a convex `n`-gon is
uniquely determined by the third vertex `k + 1` (`k : Fin (n - 2)`) of the triangle on base edge
`(0, n - 1)` together with triangulations of the left `(k + 2)`-gon and right `(n - 1 - k)`-gon. -/
def baseTriangleEquiv {n : ℕ} (hn : 3 ≤ n) :
    PolygonTriangulation n ≃
      Σ k : Fin (n - 2),
        PolygonTriangulation (k.val + 2) × PolygonTriangulation (n - 1 - k.val) where
  toFun := baseTriangleToFun hn
  invFun := baseTriangleInvFun
  left_inv T := by
    refine PolygonTriangulation.ext (Finset.ext fun e ↦ ?_)
    have hspec := baseVertex_spec hn T
    simp only [baseTriangleInvFun, baseTriangleToFun, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun heT ↦ ?_⟩
    · rintro ((hB | ⟨_, he, rfl⟩) | ⟨_, he, rfl⟩)
      · exact hspec.2 e hB
      · exact he
      · exact he
    · rcases baseTriangle_mem_decomp (baseVertex hn T) e (hspec.1 e heT) with
        hB | ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
      · exact Or.inl (Or.inl hB)
      · exact Or.inl (Or.inr ⟨e₁, heT, rfl⟩)
      · exact Or.inr ⟨e₂, heT, rfl⟩
  right_inv s := by
    rcases s with ⟨k, T₁, T₂⟩
    set T := baseTriangleInvFun ⟨k, T₁, T₂⟩
    have hTdiag : T.diagonals = baseBoundaryDiags k ∪ T₁.diagonals.map (baseLeftLift k) ∪
        T₂.diagonals.map (baseRightLift k) := rfl
    have hle_k : ∀ e ∈ T.diagonals, e.lo.val = 0 → e.hi.val ≤ k.val + 1 := fun e he he0 ↦ by
      simp only [hTdiag, Finset.mem_union, Finset.mem_map] at he
      rcases he with (hB | ⟨e₁, _, rfl⟩) | ⟨e₂, _, rfl⟩
      · rw [mem_baseBoundaryDiags_iff] at hB; omega
      · have := e₁.hi.isLt; simp only [baseLeftLift_hi]; omega
      · simp only [baseRightLift_lo] at he0; omega
    have hbv : baseVertex hn T = k := by
      by_cases hk0 : k.val = 0
      · have hSe : ¬ ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).Nonempty := by
          rintro ⟨_, hm⟩; simp only [Finset.mem_image, Finset.mem_filter] at hm
          obtain ⟨e, ⟨heT, he0⟩, _⟩ := hm
          have := e.lo_add_one_lt_hi; have := hle_k e heT he0; omega
        ext; unfold baseVertex; split_ifs; dsimp only; omega
      · have hklt := k.isLt
        let dL : PolygonDiagonal n :=
          ⟨⟨0, by omega⟩, ⟨k.val + 1, by omega⟩, by simp; omega, by simp; omega⟩
        have hmem : k.val + 1 ∈ (T.diagonals.filter (·.lo.val = 0)).image (·.hi.val) :=
          Finset.mem_image.mpr ⟨dL, Finset.mem_filter.mpr ⟨by
            rw [hTdiag]; exact Finset.mem_union_left _ (Finset.mem_union_left _
              ((mem_baseBoundaryDiags_iff k dL).mpr (Or.inl ⟨rfl, rfl⟩))), rfl⟩, rfl⟩
        have hSne : ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).Nonempty := ⟨_, hmem⟩
        have hmax : ((T.diagonals.filter (·.lo.val = 0)).image (·.hi.val)).max' hSne =
            k.val + 1 := le_antisymm (Finset.max'_le _ hSne _ fun _ hm ↦ by
          simp only [Finset.mem_image, Finset.mem_filter] at hm
          obtain ⟨e, ⟨heT, he0⟩, rfl⟩ := hm; exact hle_k e heT he0) (Finset.le_max' _ _ hmem)
        ext; unfold baseVertex; split_ifs; dsimp only; omega
    have hpair : ∀ (k' : Fin (n - 2)) (hk' : k' = k) (h1 h2),
        HEq ((⟨Finset.univ.filter (baseLeftLift k' · ∈ T.diagonals), h1⟩,
              ⟨Finset.univ.filter (baseRightLift k' · ∈ T.diagonals), h2⟩) :
              PolygonTriangulation (k'.val + 2) × PolygonTriangulation (n - 1 - k'.val))
            (T₁, T₂) := by
      intro k' hk' h1 h2; subst hk'; rw [heq_eq_eq]
      refine Prod.ext (PolygonTriangulation.ext (Finset.ext fun e ↦ ?_))
        (PolygonTriangulation.ext (Finset.ext fun e ↦ ?_))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hTdiag, Finset.mem_union,
          Finset.mem_map]
        refine ⟨?_, fun he ↦ Or.inl (Or.inr ⟨e, he, rfl⟩)⟩
        rintro ((hB | ⟨e₁, he₁, h⟩) | ⟨e₂, _, h⟩)
        · exact (baseLeftLift_notMem_boundary k' e hB).elim
        · exact (baseLeftLift _).injective h ▸ he₁
        · exact (baseLeftLift_ne_baseRightLift k' e e₂ h.symm).elim
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hTdiag, Finset.mem_union,
          Finset.mem_map]
        refine ⟨?_, fun he ↦ Or.inr ⟨e, he, rfl⟩⟩
        rintro ((hB | ⟨e₁, _, h⟩) | ⟨e₂, he₂, h⟩)
        · exact (baseRightLift_notMem_boundary k' e hB).elim
        · exact (baseLeftLift_ne_baseRightLift k' e₁ e h).elim
        · exact (baseRightLift _).injective h ▸ he₂
    exact Sigma.ext hbv (hpair (baseVertex hn T) hbv _ _)

/-- No diagonal of `T` strictly spans across the apex `k + 1` of the triangle on the base edge
`(0, n - 1)`. -/
theorem baseTriangleEquiv_not_spans {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n)
    {e : PolygonDiagonal n} (he : e ∈ T.diagonals) :
    ¬ (e.lo.val < (baseTriangleEquiv hn T).1.val + 1 ∧
        (baseTriangleEquiv hn T).1.val + 1 < e.hi.val) :=
  (baseVertex_spec hn T).1 e he

/-- When the base-triangle apex `k + 1` satisfies `1 ≤ k`, the left side `(0, k + 1)` belongs to
`T.diagonals`. -/
theorem baseTriangleEquiv_left_mem {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n)
    (hk : 1 ≤ (baseTriangleEquiv hn T).1.val) :
    ⟨⟨0, by omega⟩, ⟨(baseTriangleEquiv hn T).1.val + 1, by
        have := (baseTriangleEquiv hn T).1.isLt; omega⟩,
      by simp; omega, by have := (baseTriangleEquiv hn T).1.isLt; simp; omega⟩ ∈ T.diagonals :=
  (baseVertex_spec hn T).2 _ ((mem_baseBoundaryDiags_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩))

/-- When the base-triangle apex `k + 1` satisfies `k + 3 < n`, the right side `(k + 1, n - 1)`
belongs to `T.diagonals`. -/
theorem baseTriangleEquiv_right_mem {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n)
    (hk : (baseTriangleEquiv hn T).1.val + 3 < n) :
    ⟨⟨(baseTriangleEquiv hn T).1.val + 1, by omega⟩, ⟨n - 1, by omega⟩,
      by simp; omega, by simp⟩ ∈ T.diagonals :=
  (baseVertex_spec hn T).2 _ ((mem_baseBoundaryDiags_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩))

/-- Catalan enumeration of convex polygon triangulations: for every `2 ≤ n`, the number of
triangulations of a convex `n`-gon equals `catalan (n - 2)`. -/
theorem card_polygonTriangulation {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (PolygonTriangulation n) = catalan (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n < 3
    · have : n = 2 := by omega
      subst this; simpa using card_polygonTriangulation_of_le_three (n := 2) (by omega)
    · push Not at hn3
      rw [Fintype.card_congr (baseTriangleEquiv hn3), Fintype.card_sigma,
        show n - 2 = (n - 3) + 1 by omega, catalan_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, ih (k.val + 2) (by have := k.isLt; omega) (by omega),
        ih (n - 1 - k.val) (by omega) (by have := k.isLt; omega)]
      congr 1; congr 1; omega

/-- Number of triangulations containing a fixed diagonal `d`: the product of the Catalan numbers of
the inner and outer sub-polygons. -/
theorem card_mem_diagonal {n : ℕ} (d : PolygonDiagonal n) :
    Fintype.card { T : PolygonTriangulation n // d ∈ T.diagonals } =
      catalan (d.hi.val - d.lo.val - 1) * catalan (n - (d.hi.val - d.lo.val) - 1) := by
  have := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  rw [Fintype.card_congr (splitDiagonalEquiv d), Fintype.card_prod,
    card_polygonTriangulation (by omega), card_polygonTriangulation (by omega)]
  congr 1

/-! ### Concrete Catalan Enumeration Witnesses -/

/-- A triangle has `1` triangulation. -/
theorem card_polygonTriangulation_three : Fintype.card (PolygonTriangulation 3) = 1 := by
  simpa using card_polygonTriangulation (n := 3) (by omega)

/-- A convex quadrilateral has `2` triangulations. -/
theorem card_polygonTriangulation_four : Fintype.card (PolygonTriangulation 4) = 2 := by
  rw [card_polygonTriangulation (by omega)]; exact catalan_two

/-- A convex pentagon has `5` triangulations. -/
theorem card_polygonTriangulation_five : Fintype.card (PolygonTriangulation 5) = 5 := by
  rw [card_polygonTriangulation (by omega)]; exact catalan_three

/-- A convex hexagon has `14` triangulations. -/
theorem card_polygonTriangulation_six : Fintype.card (PolygonTriangulation 6) = 14 := by
  rw [card_polygonTriangulation (by omega)]; change catalan 4 = 14
  rw [catalan_eq_centralBinom_div]; decide

end
end PolygonTriangulation
end PaperLib
