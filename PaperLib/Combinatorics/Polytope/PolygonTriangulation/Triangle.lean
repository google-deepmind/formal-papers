module

public import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Flip
import Mathlib.Data.Fintype.Prod

/-!
# Triangles, Boundary-Edge Quadruples, and Internal Triangles

Triangle faces, incident boundary-edge quadruples, and internal triangles of triangulations of a
convex `n`-gon, built on `PolygonDiagonal`, `PaperLib.PolygonTriangulation`,
`PaperLib.PolygonTriangulation.cutVertexEquiv`, and `PaperLib.PolygonTriangulation.fan`.

## Main definitions

- `PaperLib.PolygonDiagonal.prevEdge`, `PaperLib.PolygonDiagonal.edgeRotate`,
  `PaperLib.PolygonDiagonal.edgeRotateEquiv`, `PaperLib.PolygonDiagonal.edgeReflect`,
  `PaperLib.PolygonDiagonal.edgeReflectEquiv`, `PaperLib.PolygonDiagonal.incidentEdges`:
  boundary-edge dihedral actions and the 4-element set of boundary edges incident to a diagonal.
- `PaperLib.PolygonTriangulation.diagonalQuadruples`:
  the `(n - 3)`-element family of 4-subsets of boundary edges associated to a triangulation.
- `PaperLib.PolygonTriangle`, `PaperLib.PolygonTriangle.rotate`,
  `PaperLib.PolygonTriangle.rotateInv`, `PaperLib.PolygonTriangle.rotateEquiv`,
  `PaperLib.PolygonTriangle.reflect`, `PaperLib.PolygonTriangle.reflectEquiv`,
  `PaperLib.PolygonTriangle.IsSide`, `PaperLib.PolygonTriangle.Mem`,
  `PaperLib.PolygonTriangulation.triangles`:
  triangle faces of a convex `n`-gon triangulation and dihedral symmetries.
- `PaperLib.PolygonTriangle.IsInternal`, `PaperLib.PolygonTriangle.diag01`,
  `PaperLib.PolygonTriangle.diag12`, `PaperLib.PolygonTriangle.diag02`,
  `PaperLib.PolygonTriangulation.internalTriangles`,
  `PaperLib.PolygonTriangulation.internalTriangleCount`:
  internal triangles (with no boundary edges) and their count `I(T)`.

## Main results

- `PaperLib.PolygonDiagonal.card_incidentEdges`,
  `PaperLib.PolygonDiagonal.incidentEdges_injective`,
  `PaperLib.PolygonDiagonal.incidentEdges_rotate`,
  `PaperLib.PolygonDiagonal.incidentEdges_reflect`:
  cardinality `4`, injectivity for `5 ≤ n`, and dihedral equivariance of `incidentEdges`.
- `PaperLib.PolygonTriangulation.injOn_incidentEdges`,
  `PaperLib.PolygonTriangulation.card_diagonalQuadruples`,
  `PaperLib.PolygonTriangulation.card_mem_diagonalQuadruples`,
  `PaperLib.PolygonTriangulation.diagonalQuadruples_rotate`,
  `PaperLib.PolygonTriangulation.diagonalQuadruples_reflect`:
  injectivity on triangulations and properties of `diagonalQuadruples`.
- `PaperLib.PolygonTriangulation.card_triangles`:
  every triangulation of a convex `n`-gon (`3 ≤ n`) consists of `n - 2` triangles.
- `PaperLib.PolygonTriangulation.internalTriangleCount_rotate`,
  `PaperLib.PolygonTriangulation.internalTriangleCount_reflect`,
  `PaperLib.PolygonTriangulation.internalTriangleCount_eq_zero_of_le_five`,
  `PaperLib.PolygonTriangulation.internalTriangleCount_fan`:
  dihedral invariance of internal triangle counts and vanishing for `n ≤ 5` and fan
  triangulations.

## References

- T. Koshy, *Catalan Numbers with Applications*, Oxford University Press (2008),
  DOI `10.1093/acprof:oso/9780195334548.001.0001`.
- F. Hurtado and M. Noy, *Graph of triangulations of a convex polygon and tree of triangulations*,
  Computational Geometry **13** (1999), 179–188, DOI `10.1016/s0925-7721(99)00016-4`.
- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*, The Mathematical
  Gazette **57** (1973), 175–183, DOI `10.2307/3615561`.
- D. D. Sleator, R. E. Tarjan, and W. P. Thurston, *Rotation distance, triangulations, and
  hyperbolic geometry*, Journal of the American Mathematical Society **1** (1988), 647–681,
  DOI `10.1090/s0894-0347-1988-0928904-4`.
* Rob Silversmith, *Cross-ratio degrees and triangulations*, arXiv:2310.07377 (2023) (source
  licensed under CC BY 4.0).
-/

namespace PaperLib

public section

private lemma diag_rot_vals {n : ℕ} (d : PolygonDiagonal n) :
    d.rotate.lo.val = (if d.hi.val + 1 < n then d.lo.val + 1 else 0) ∧
    d.rotate.hi.val = (if d.hi.val + 1 < n then d.hi.val + 1 else d.lo.val + 1) := by
  constructor
  · change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
      PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).lo.val = _
    split_ifs <;> rfl
  · change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
      PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).hi.val = _
    split_ifs <;> rfl

private lemma diag_rotInv_vals {n : ℕ} (d : PolygonDiagonal n) :
    d.rotateInv.lo.val = (if d.lo.val = 0 then d.hi.val - 1 else d.lo.val - 1) ∧
    d.rotateInv.hi.val = (if d.lo.val = 0 then n - 1 else d.hi.val - 1) := by
  constructor
  · change (if h : d.lo.val = 0 then (⟨⟨d.hi.val - 1, _⟩, ⟨n - 1, _⟩, _, _⟩ :
      PolygonDiagonal n) else ⟨⟨d.lo.val - 1, _⟩, ⟨d.hi.val - 1, _⟩, _, _⟩).lo.val = _
    split_ifs <;> rfl
  · change (if h : d.lo.val = 0 then (⟨⟨d.hi.val - 1, _⟩, ⟨n - 1, _⟩, _, _⟩ :
      PolygonDiagonal n) else ⟨⟨d.lo.val - 1, _⟩, ⟨d.hi.val - 1, _⟩, _, _⟩).hi.val = _
    split_ifs <;> rfl

private lemma eq_of_four_sorted {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (ha : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃) (hb : b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃)
    (h : ({a₀, a₁, a₂, a₃} : Finset ℕ) = {b₀, b₁, b₂, b₃}) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hm : ∀ x, (x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃) ↔ (x = b₀ ∨ x = b₁ ∨ x = b₂ ∨ x = b₃) :=
    fun x ↦ by simpa using Finset.ext_iff.mp h x
  have := (hm a₀).mp (Or.inl rfl); have := (hm a₁).mp (Or.inr (Or.inl rfl))
  have := (hm a₂).mp (Or.inr (Or.inr (Or.inl rfl)))
  have := (hm a₃).mp (Or.inr (Or.inr (Or.inr rfl)))
  have := (hm b₀).mpr (Or.inl rfl); have := (hm b₁).mpr (Or.inr (Or.inl rfl))
  have := (hm b₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have := (hm b₃).mpr (Or.inr (Or.inr (Or.inr rfl)))
  omega

/-! ### Boundary Edges and Incident 4-Subsets -/

namespace PolygonDiagonal

/-- The boundary edge immediately preceding vertex `v` in cyclic order on an `n`-gon,
connecting vertex `(v - 1) mod n` to vertex `v`. -/
def prevEdge {n : ℕ} (v : Fin n) : Fin n :=
  ⟨if v.val = 0 then n - 1 else v.val - 1, by have := v.isLt; split_ifs <;> omega⟩

/-- Definitional equation for `PolygonDiagonal.prevEdge`. -/
lemma prevEdge_def {n : ℕ} (v : Fin n) :
    prevEdge v =
      ⟨if v.val = 0 then n - 1 else v.val - 1, by have := v.isLt; split_ifs <;> omega⟩ := by rfl

@[simp, grind =] lemma prevEdge_val {n : ℕ} (v : Fin n) :
    (prevEdge v).val = if v.val = 0 then n - 1 else v.val - 1 := by rfl

/-- Modular arithmetic form of `prevEdge`: `(prevEdge v).val = (v.val + n - 1) % n`. -/
theorem prevEdge_val_eq_mod {n : ℕ} (v : Fin n) : (prevEdge v).val = (v.val + n - 1) % n := by
  have hv := v.isLt; rw [prevEdge_val]; split_ifs with h0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show v.val + n - 1 = (v.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Rotate a boundary edge index by `+1 (mod n)` around the convex `n`-gon. -/
def edgeRotate {n : ℕ} (e : Fin n) : Fin n :=
  ⟨if e.val + 1 < n then e.val + 1 else 0, by have := e.isLt; split_ifs <;> omega⟩

/-- Definitional equation for `PolygonDiagonal.edgeRotate`. -/
lemma edgeRotate_def {n : ℕ} (e : Fin n) :
    edgeRotate e =
      ⟨if e.val + 1 < n then e.val + 1 else 0, by have := e.isLt; split_ifs <;> omega⟩ := by
  rfl

@[simp, grind =] lemma edgeRotate_val {n : ℕ} (e : Fin n) :
    (edgeRotate e).val = if e.val + 1 < n then e.val + 1 else 0 := by rfl

@[simp] theorem prevEdge_edgeRotate {n : ℕ} (e : Fin n) : prevEdge (edgeRotate e) = e := by
  have he : e.val < n := e.isLt; ext; rw [prevEdge_val, edgeRotate_val]
  by_cases h : e.val + 1 < n
  · simp only [h, ↓reduceIte, show e.val + 1 ≠ 0 by omega]; omega
  · simp only [h, ↓reduceIte]; omega

@[simp] theorem edgeRotate_prevEdge {n : ℕ} (e : Fin n) : edgeRotate (prevEdge e) = e := by
  have he : e.val < n := e.isLt; ext; rw [edgeRotate_val, prevEdge_val]
  by_cases h : e.val = 0
  · simp only [h, ↓reduceIte, show ¬ (n - 1 + 1 < n) by omega]
  · simp only [h, ↓reduceIte, show e.val - 1 + 1 < n by omega]; omega

/-- Cyclic rotation `+1 (mod n)` on boundary edges `Fin n`. -/
def edgeRotateEquiv (n : ℕ) : Fin n ≃ Fin n :=
  ⟨edgeRotate, prevEdge, prevEdge_edgeRotate, edgeRotate_prevEdge⟩

@[simp, grind =] lemma edgeRotateEquiv_apply {n : ℕ} (e : Fin n) :
    edgeRotateEquiv n e = edgeRotate e := by rfl

@[simp, grind =] lemma edgeRotateEquiv_symm_apply {n : ℕ} (e : Fin n) :
    (edgeRotateEquiv n).symm e = prevEdge e := by rfl

/-- Reflect a boundary edge across the vertex symmetry axis `v ↦ n - 1 - v`. -/
def edgeReflect {n : ℕ} (e : Fin n) : Fin n :=
  ⟨if e.val + 1 = n then n - 1 else n - 2 - e.val, by have := e.isLt; split_ifs <;> omega⟩

/-- Definitional equation for `PolygonDiagonal.edgeReflect`. -/
lemma edgeReflect_def {n : ℕ} (e : Fin n) :
    edgeReflect e =
      ⟨if e.val + 1 = n then n - 1 else n - 2 - e.val, by have := e.isLt; split_ifs <;> omega⟩ :=
  by rfl

@[simp, grind =] lemma edgeReflect_val {n : ℕ} (e : Fin n) :
    (edgeReflect e).val = if e.val + 1 = n then n - 1 else n - 2 - e.val := by rfl

@[simp] theorem edgeReflect_edgeReflect {n : ℕ} (e : Fin n) : edgeReflect (edgeReflect e) = e := by
  have he : e.val < n := e.isLt; ext; simp only [edgeReflect_val]; split_ifs <;> omega

/-- Reflection of boundary edges as an involutive bijection on `Fin n`. -/
def edgeReflectEquiv (n : ℕ) : Fin n ≃ Fin n :=
  ⟨edgeReflect, edgeReflect, edgeReflect_edgeReflect, edgeReflect_edgeReflect⟩

@[simp, grind =] lemma edgeReflectEquiv_apply {n : ℕ} (e : Fin n) :
    edgeReflectEquiv n e = edgeReflect e := by rfl

@[simp, grind =] lemma edgeReflectEquiv_symm_apply {n : ℕ} (e : Fin n) :
    (edgeReflectEquiv n).symm e = edgeReflect e := by rfl

/-- The 4-element set of boundary edges of the convex `n`-gon touching the two endpoints of `d`,
where boundary edge `e : Fin n` connects vertex `e` to vertex `(e + 1) mod n`. -/
def incidentEdges {n : ℕ} (d : PolygonDiagonal n) : Finset (Fin n) :=
  {prevEdge d.lo, d.lo, prevEdge d.hi, d.hi}

/-- Definitional equation for `PolygonDiagonal.incidentEdges`. -/
lemma incidentEdges_def {n : ℕ} (d : PolygonDiagonal n) :
    incidentEdges d = {prevEdge d.lo, d.lo, prevEdge d.hi, d.hi} := by rfl

@[simp, grind =] theorem mem_incidentEdges_iff {n : ℕ} {d : PolygonDiagonal n} {e : Fin n} :
    e ∈ incidentEdges d ↔ e = prevEdge d.lo ∨ e = d.lo ∨ e = prevEdge d.hi ∨ e = d.hi := by
  simp [incidentEdges_def]

/-- Every diagonal of a convex `n`-gon touches exactly `4` distinct boundary edges. -/
@[simp] theorem card_incidentEdges {n : ℕ} (d : PolygonDiagonal n) :
    (incidentEdges d).card = 4 := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
  have hne : ∀ x y : Fin n, x.val ≠ y.val → x ≠ y := fun _ _ h heq ↦ h (congrArg Fin.val heq)
  rw [incidentEdges_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact hne _ _ (by simp only [prevEdge_val]; split_ifs <;> omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by simp only [prevEdge_val]; split_ifs <;> omega), hne _ _ (by omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by simp only [prevEdge_val]; split_ifs <;> omega),
      hne _ _ (by simp only [prevEdge_val]; split_ifs <;> omega),
      hne _ _ (by simp only [prevEdge_val]; split_ifs <;> omega)⟩

/-- `incidentEdges` is equivariant with respect to cyclic `+1 (mod n)` rotation. -/
theorem incidentEdges_rotate {n : ℕ} (d : PolygonDiagonal n) :
    incidentEdges d.rotate = (incidentEdges d).image edgeRotate := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  have ⟨hlo, hhi⟩ := diag_rot_vals d
  ext e; simp only [mem_incidentEdges_iff, Finset.mem_image]
  refine ⟨fun he ↦ ⟨prevEdge e, ?_, edgeRotate_prevEdge e⟩, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · simp only [Fin.ext_iff, prevEdge_val] at he ⊢
    have := e.isLt; split_ifs at hlo hhi he ⊢ <;> omega
  · subst heq; simp only [Fin.ext_iff, prevEdge_val, edgeRotate_val] at hx ⊢
    have := x.isLt; split_ifs at hlo hhi hx ⊢ <;> omega

/-- `incidentEdges` is equivariant with respect to cyclic `-1 (mod n)` rotation. -/
theorem incidentEdges_rotateInv {n : ℕ} (d : PolygonDiagonal n) :
    incidentEdges d.rotateInv = (incidentEdges d).image prevEdge := by
  have h := incidentEdges_rotate d.rotateInv
  rw [_root_.PolygonDiagonal.rotate_rotateInv] at h
  rw [h, Finset.image_image,
    show prevEdge ∘ edgeRotate = id from funext prevEdge_edgeRotate, Finset.image_id]

/-- `incidentEdges` is equivariant with respect to reflection `v ↦ n - 1 - v`. -/
theorem incidentEdges_reflect {n : ℕ} (d : PolygonDiagonal n) :
    incidentEdges d.reflect = (incidentEdges d).image edgeReflect := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  have hlo : d.reflect.lo.val = n - 1 - d.hi.val := rfl
  have hhi : d.reflect.hi.val = n - 1 - d.lo.val := rfl
  ext e; simp only [mem_incidentEdges_iff, Finset.mem_image]
  refine ⟨fun he ↦ ⟨edgeReflect e, ?_, edgeReflect_edgeReflect e⟩, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · simp only [Fin.ext_iff, prevEdge_val, edgeReflect_val] at he ⊢
    have := e.isLt; split_ifs at he ⊢ <;> omega
  · subst heq; simp only [Fin.ext_iff, prevEdge_val, edgeReflect_val] at hx ⊢
    have := x.isLt; split_ifs at hx ⊢ <;> omega

private lemma incidentEdges_image_val {n : ℕ} (d : PolygonDiagonal n) :
    (incidentEdges d).image Fin.val =
      if d.lo.val = 0 then {0, d.hi.val - 1, d.hi.val, n - 1}
      else {d.lo.val - 1, d.lo.val, d.hi.val - 1, d.hi.val} := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt
  ext k; simp only [Finset.mem_image, mem_incidentEdges_iff]
  split_ifs with h0 <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · refine ⟨fun ⟨e, he, hk⟩ ↦ by
        simp only [Fin.ext_iff, prevEdge_val] at he; split_ifs at he <;> omega, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨d.lo, Or.inr (Or.inl rfl), h0⟩
    · exact ⟨prevEdge d.hi, Or.inr (Or.inr (Or.inl rfl)),
        by rw [prevEdge_val]; split_ifs <;> omega⟩
    · exact ⟨d.hi, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · exact ⟨prevEdge d.lo, Or.inl rfl, by simp [prevEdge_val, h0]⟩
  · refine ⟨fun ⟨e, he, hk⟩ ↦ by
        simp only [Fin.ext_iff, prevEdge_val] at he; split_ifs at he <;> omega, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨prevEdge d.lo, Or.inl rfl, by simp [prevEdge_val, h0]⟩
    · exact ⟨d.lo, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨prevEdge d.hi, Or.inr (Or.inr (Or.inl rfl)),
        by rw [prevEdge_val]; split_ifs <;> omega⟩
    · exact ⟨d.hi, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

/-- For `5 ≤ n`, distinct diagonals of a convex `n`-gon determine distinct incident 4-subsets of
boundary edges. -/
theorem incidentEdges_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (incidentEdges (n := n)) := by
  intro d₁ d₂ h
  have hv := congrArg (Finset.image Fin.val) h
  rw [incidentEdges_image_val, incidentEdges_image_val] at hv
  have := d₁.lo_add_one_lt_hi; have := d₁.hi.isLt; have := d₁.not_wrap
  have := d₂.lo_add_one_lt_hi; have := d₂.hi.isLt; have := d₂.not_wrap
  split_ifs at hv <;> have hs := eq_of_four_sorted (by omega) (by omega) hv
  · ext <;> omega
  · omega
  · omega
  · ext <;> omega

/-- Negative witness at `n = 4`: the two crossing diagonals `(0, 2)` and `(1, 3)` share the same
4-element set of incident boundary edges. -/
theorem incidentEdges_not_injective_four :
    let d₀ : PolygonDiagonal 4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide⟩
    let d₁ : PolygonDiagonal 4 := ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, by decide⟩
    d₀ ≠ d₁ ∧ incidentEdges d₀ = incidentEdges d₁ := by
  intro d₀ d₁
  refine ⟨by decide, ?_⟩
  simp only [incidentEdges_def, prevEdge_def]
  decide

end PolygonDiagonal

namespace PolygonTriangulation

/-- On any triangulation `T` of a convex `n`-gon, `incidentEdges` is injective on `T.diagonals`. -/
theorem injOn_incidentEdges {n : ℕ} (T : PolygonTriangulation n) :
    Set.InjOn PolygonDiagonal.incidentEdges (T.diagonals : Set (PolygonDiagonal n)) := by
  by_cases hn : 5 ≤ n
  · exact (PolygonDiagonal.incidentEdges_injective hn).injOn
  · intro d₁ hd₁ d₂ hd₂ _
    have hcard : T.diagonals.card ≤ 1 := by rw [T.card_diagonals]; omega
    exact Finset.card_le_one.mp hcard d₁ hd₁ d₂ hd₂

/-- The collection of 4-element subsets of boundary edges associated to the diagonals of `T`. -/
def diagonalQuadruples {n : ℕ} (T : PolygonTriangulation n) : Finset (Finset (Fin n)) :=
  T.diagonals.image PolygonDiagonal.incidentEdges

/-- Definitional equation for `PolygonTriangulation.diagonalQuadruples`. -/
lemma diagonalQuadruples_def {n : ℕ} (T : PolygonTriangulation n) :
    T.diagonalQuadruples = T.diagonals.image PolygonDiagonal.incidentEdges := by rfl

@[grind =] theorem mem_diagonalQuadruples_iff {n : ℕ} {T : PolygonTriangulation n}
    {S : Finset (Fin n)} :
    S ∈ T.diagonalQuadruples ↔ ∃ d ∈ T.diagonals, PolygonDiagonal.incidentEdges d = S := by
  simp [diagonalQuadruples_def]

/-- Every triangulation of a convex `n`-gon produces exactly `n - 3` distinct 4-subsets of
boundary edges. -/
@[simp] theorem card_diagonalQuadruples {n : ℕ} (T : PolygonTriangulation n) :
    T.diagonalQuadruples.card = n - 3 := by
  rw [diagonalQuadruples_def, Finset.card_image_of_injOn T.injOn_incidentEdges, T.card_diagonals]

/-- Every subset in `T.diagonalQuadruples` has cardinality `4`. -/
theorem card_mem_diagonalQuadruples {n : ℕ} {T : PolygonTriangulation n} {S : Finset (Fin n)}
    (hS : S ∈ T.diagonalQuadruples) : S.card = 4 := by
  obtain ⟨d, _, rfl⟩ := mem_diagonalQuadruples_iff.mp hS
  exact PolygonDiagonal.card_incidentEdges d

/-- `diagonalQuadruples` is equivariant under `+1 (mod n)` rotation. -/
theorem diagonalQuadruples_rotate {n : ℕ} (T : PolygonTriangulation n) :
    T.rotate.diagonalQuadruples =
      T.diagonalQuadruples.image (Finset.image PolygonDiagonal.edgeRotate) := by
  ext S; simp only [mem_diagonalQuadruples_iff, mem_rotate_iff, Finset.mem_image]
  exact ⟨fun ⟨d, hd, hS⟩ ↦ ⟨PolygonDiagonal.incidentEdges d.rotateInv,
      ⟨d.rotateInv, hd, rfl⟩, by
      rw [← PolygonDiagonal.incidentEdges_rotate, PolygonDiagonal.rotate_rotateInv, hS]⟩,
    fun ⟨_, ⟨d, hd, rfl⟩, hS⟩ ↦ ⟨d.rotate, by simpa using hd,
      by rw [PolygonDiagonal.incidentEdges_rotate, hS]⟩⟩

/-- `diagonalQuadruples` is equivariant under `-1 (mod n)` rotation. -/
theorem diagonalQuadruples_rotateInv {n : ℕ} (T : PolygonTriangulation n) :
    T.rotateInv.diagonalQuadruples =
      T.diagonalQuadruples.image (Finset.image PolygonDiagonal.prevEdge) := by
  ext S; simp only [mem_diagonalQuadruples_iff, mem_rotateInv_iff, Finset.mem_image]
  exact ⟨fun ⟨d, hd, hS⟩ ↦ ⟨PolygonDiagonal.incidentEdges d.rotate,
      ⟨d.rotate, hd, rfl⟩, by
      rw [← PolygonDiagonal.incidentEdges_rotateInv, PolygonDiagonal.rotateInv_rotate, hS]⟩,
    fun ⟨_, ⟨d, hd, rfl⟩, hS⟩ ↦ ⟨d.rotateInv, by simpa using hd,
      by rw [PolygonDiagonal.incidentEdges_rotateInv, hS]⟩⟩

/-- `diagonalQuadruples` is equivariant under reflection `v ↦ n - 1 - v`. -/
theorem diagonalQuadruples_reflect {n : ℕ} (T : PolygonTriangulation n) :
    T.reflect.diagonalQuadruples =
      T.diagonalQuadruples.image (Finset.image PolygonDiagonal.edgeReflect) := by
  ext S; simp only [mem_diagonalQuadruples_iff, mem_reflect_iff, Finset.mem_image]
  exact ⟨fun ⟨d, hd, hS⟩ ↦ ⟨PolygonDiagonal.incidentEdges d.reflect,
      ⟨d.reflect, hd, rfl⟩, by
      rw [← PolygonDiagonal.incidentEdges_reflect, PolygonDiagonal.reflect_reflect, hS]⟩,
    fun ⟨_, ⟨d, hd, rfl⟩, hS⟩ ↦ ⟨d.reflect, by simpa using hd,
      by rw [PolygonDiagonal.incidentEdges_reflect, hS]⟩⟩

end PolygonTriangulation

/-! ### Triangles of a Triangulation and Internal Triangles -/

/-- A triangle spanned by three strictly increasing vertices `v0 < v1 < v2` of a convex `n`-gon. -/
@[ext]
structure PolygonTriangle (n : ℕ) where
  /-- The smallest vertex of the triangle. -/
  v0 : Fin n
  /-- The middle vertex of the triangle. -/
  v1 : Fin n
  /-- The largest vertex of the triangle. -/
  v2 : Fin n
  /-- Strict ordering `v0 < v1`. -/
  v0_lt_v1 : v0 < v1
  /-- Strict ordering `v1 < v2`. -/
  v1_lt_v2 : v1 < v2
  deriving DecidableEq

namespace PolygonTriangle

/-- Equivalence between `PolygonTriangle n` and the subtype of strictly increasing triples in
`Fin n`. -/
def toTripleSubtypeEquiv (n : ℕ) :
    PolygonTriangle n ≃ { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 } where
  toFun Δ := ⟨(Δ.v0, Δ.v1, Δ.v2), ⟨Δ.v0_lt_v1, Δ.v1_lt_v2⟩⟩
  invFun t := ⟨t.val.1, t.val.2.1, t.val.2.2, t.property.1, t.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma toTripleSubtypeEquiv_apply {n : ℕ} (Δ : PolygonTriangle n) :
    (toTripleSubtypeEquiv n Δ).val = (Δ.v0, Δ.v1, Δ.v2) := by rfl

/-- `PolygonTriangle n` is finite for every `n`. -/
instance instFintype (n : ℕ) : Fintype (PolygonTriangle n) :=
  Fintype.ofEquiv _ (toTripleSubtypeEquiv n).symm

/-- Strict ordering `v0 < v2`. -/
theorem v0_lt_v2 {n : ℕ} (Δ : PolygonTriangle n) : Δ.v0 < Δ.v2 :=
  lt_trans Δ.v0_lt_v1 Δ.v1_lt_v2

/-- Any polygon admitting a triangle has at least `3` vertices. -/
theorem three_le {n : ℕ} (Δ : PolygonTriangle n) : 3 ≤ n := by
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt; omega

/-- Rotate a triangle by `+1 (mod n)` around the boundary cycle, preserving sorted vertices. -/
def rotate {n : ℕ} (Δ : PolygonTriangle n) : PolygonTriangle n :=
  if h : Δ.v2.val + 1 < n then
    { v0 := ⟨Δ.v0.val + 1, by have : Δ.v0.val < Δ.v2.val := Δ.v0_lt_v2; omega⟩
      v1 := ⟨Δ.v1.val + 1, by have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; omega⟩
      v2 := ⟨Δ.v2.val + 1, h⟩
      v0_lt_v1 := Fin.lt_def.mpr (by have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; dsimp only; omega)
      v1_lt_v2 := Fin.lt_def.mpr (by have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; dsimp only; omega) }
  else
    { v0 := ⟨0, by have := Δ.three_le; omega⟩
      v1 := ⟨Δ.v0.val + 1, by have : Δ.v0.val < Δ.v2.val := Δ.v0_lt_v2; have := Δ.v2.isLt; omega⟩
      v2 := ⟨Δ.v1.val + 1, by have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt; omega⟩
      v0_lt_v1 := Fin.lt_def.mpr (by dsimp only; omega)
      v1_lt_v2 := Fin.lt_def.mpr (by have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; dsimp only; omega) }

/-- Rotate a triangle by `-1 (mod n)` around the boundary cycle, preserving sorted vertices. -/
def rotateInv {n : ℕ} (Δ : PolygonTriangle n) : PolygonTriangle n :=
  if h : Δ.v0.val = 0 then
    { v0 := ⟨Δ.v1.val - 1, by have := Δ.v1.isLt; omega⟩
      v1 := ⟨Δ.v2.val - 1, by have := Δ.v2.isLt; omega⟩
      v2 := ⟨n - 1, by have := Δ.three_le; omega⟩
      v0_lt_v1 := Fin.lt_def.mpr (by
        have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
        dsimp only; omega)
      v1_lt_v2 := Fin.lt_def.mpr (by
        have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt; dsimp only; omega) }
  else
    { v0 := ⟨Δ.v0.val - 1, by have := Δ.v0.isLt; omega⟩
      v1 := ⟨Δ.v1.val - 1, by have := Δ.v1.isLt; omega⟩
      v2 := ⟨Δ.v2.val - 1, by have := Δ.v2.isLt; omega⟩
      v0_lt_v1 := Fin.lt_def.mpr (by have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; dsimp only; omega)
      v1_lt_v2 := Fin.lt_def.mpr (by
        have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
        dsimp only; omega) }

/-- Vertex coordinates of a triangle rotated by `+1 (mod n)`. -/
theorem rotate_vals {n : ℕ} (Δ : PolygonTriangle n) :
    Δ.rotate.v0.val = (if Δ.v2.val + 1 < n then Δ.v0.val + 1 else 0) ∧
    Δ.rotate.v1.val = (if Δ.v2.val + 1 < n then Δ.v1.val + 1 else Δ.v0.val + 1) ∧
    Δ.rotate.v2.val = (if Δ.v2.val + 1 < n then Δ.v2.val + 1 else Δ.v1.val + 1) := by
  unfold rotate; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private lemma rotateInv_vals {n : ℕ} (Δ : PolygonTriangle n) :
    Δ.rotateInv.v0.val = (if Δ.v0.val = 0 then Δ.v1.val - 1 else Δ.v0.val - 1) ∧
    Δ.rotateInv.v1.val = (if Δ.v0.val = 0 then Δ.v2.val - 1 else Δ.v1.val - 1) ∧
    Δ.rotateInv.v2.val = (if Δ.v0.val = 0 then n - 1 else Δ.v2.val - 1) := by
  unfold rotateInv; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

@[simp] theorem rotateInv_rotate {n : ℕ} (Δ : PolygonTriangle n) : Δ.rotate.rotateInv = Δ := by
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt; have hr := rotate_vals Δ; have hi := rotateInv_vals Δ.rotate
  ext <;> split_ifs at hr hi <;> omega

@[simp] theorem rotate_rotateInv {n : ℕ} (Δ : PolygonTriangle n) : Δ.rotateInv.rotate = Δ := by
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt; have hi := rotateInv_vals Δ; have hr := rotate_vals Δ.rotateInv
  ext <;> split_ifs at hi hr <;> omega

/-- Cyclic rotation `+1 (mod n)` as a bijection on `PolygonTriangle n`. -/
def rotateEquiv (n : ℕ) : PolygonTriangle n ≃ PolygonTriangle n :=
  ⟨rotate, rotateInv, rotateInv_rotate, rotate_rotateInv⟩

@[simp, grind =] lemma rotateEquiv_apply {n : ℕ} (Δ : PolygonTriangle n) :
    rotateEquiv n Δ = Δ.rotate := by rfl

@[simp, grind =] lemma rotateEquiv_symm_apply {n : ℕ} (Δ : PolygonTriangle n) :
    (rotateEquiv n).symm Δ = Δ.rotateInv := by rfl

/-- Reflect a triangle across the symmetry axis `v ↦ n - 1 - v`. -/
def reflect {n : ℕ} (Δ : PolygonTriangle n) : PolygonTriangle n where
  v0 := ⟨n - 1 - Δ.v2.val, by have := Δ.three_le; omega⟩
  v1 := ⟨n - 1 - Δ.v1.val, by have := Δ.three_le; omega⟩
  v2 := ⟨n - 1 - Δ.v0.val, by have := Δ.three_le; omega⟩
  v0_lt_v1 := Fin.lt_def.mpr (by
    have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt; dsimp only; omega)
  v1_lt_v2 := Fin.lt_def.mpr (by
    have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have := Δ.v1.isLt; dsimp only; omega)

@[simp, grind =] lemma reflect_v0_val {n : ℕ} (Δ : PolygonTriangle n) :
    Δ.reflect.v0.val = n - 1 - Δ.v2.val := by rfl

@[simp, grind =] lemma reflect_v1_val {n : ℕ} (Δ : PolygonTriangle n) :
    Δ.reflect.v1.val = n - 1 - Δ.v1.val := by rfl

@[simp, grind =] lemma reflect_v2_val {n : ℕ} (Δ : PolygonTriangle n) :
    Δ.reflect.v2.val = n - 1 - Δ.v0.val := by rfl

@[simp] theorem reflect_reflect {n : ℕ} (Δ : PolygonTriangle n) : Δ.reflect.reflect = Δ := by
  have := Δ.v0.isLt; have := Δ.v1.isLt; have := Δ.v2.isLt
  ext <;> simp only [reflect_v0_val, reflect_v1_val, reflect_v2_val] <;> omega

/-- Reflection `v ↦ n - 1 - v` as an involutive bijection on `PolygonTriangle n`. -/
def reflectEquiv (n : ℕ) : PolygonTriangle n ≃ PolygonTriangle n :=
  ⟨reflect, reflect, reflect_reflect, reflect_reflect⟩

@[simp, grind =] lemma reflectEquiv_apply {n : ℕ} (Δ : PolygonTriangle n) :
    reflectEquiv n Δ = Δ.reflect := by rfl

@[simp, grind =] lemma reflectEquiv_symm_apply {n : ℕ} (Δ : PolygonTriangle n) :
    (reflectEquiv n).symm Δ = Δ.reflect := by rfl

/-- Two vertices `a < b` form a side (boundary edge or triangulation diagonal) of `T`. -/
def IsSide {n : ℕ} (T : PolygonTriangulation n) (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = n) ∨ ∃ d ∈ T.diagonals, d.lo = a ∧ d.hi = b

/-- Definitional equation for `PolygonTriangle.IsSide`. -/
lemma isSide_def {n : ℕ} (T : PolygonTriangulation n) (a b : Fin n) :
    IsSide T a b =
      (a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = n) ∨
        ∃ d ∈ T.diagonals, d.lo = a ∧ d.hi = b) := by rfl

@[grind =] lemma isSide_iff {n : ℕ} {T : PolygonTriangulation n} {a b : Fin n} :
    IsSide T a b ↔
      a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = n) ∨
        ∃ d ∈ T.diagonals, d.lo = a ∧ d.hi = b := by rfl

/-- Decidability of `PolygonTriangle.IsSide`. -/
instance instDecidableIsSide {n : ℕ} (T : PolygonTriangulation n) (a b : Fin n) :
    Decidable (IsSide T a b) :=
  decidable_of_iff
    (a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = n) ∨
      ∃ d ∈ T.diagonals, d.lo = a ∧ d.hi = b)
    isSide_iff.symm

/-- A triangle `Δ` belongs to `T` iff all three pairs `(v0, v1)`, `(v1, v2)`, `(v0, v2)` are sides
of `T`. -/
def Mem {n : ℕ} (T : PolygonTriangulation n) (Δ : PolygonTriangle n) : Prop :=
  IsSide T Δ.v0 Δ.v1 ∧ IsSide T Δ.v1 Δ.v2 ∧ IsSide T Δ.v0 Δ.v2

/-- Definitional equation for `PolygonTriangle.Mem`. -/
lemma mem_def {n : ℕ} (T : PolygonTriangulation n) (Δ : PolygonTriangle n) :
    Δ.Mem T = (IsSide T Δ.v0 Δ.v1 ∧ IsSide T Δ.v1 Δ.v2 ∧ IsSide T Δ.v0 Δ.v2) := by rfl

@[grind =] lemma mem_iff {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n} :
    Δ.Mem T ↔ IsSide T Δ.v0 Δ.v1 ∧ IsSide T Δ.v1 Δ.v2 ∧ IsSide T Δ.v0 Δ.v2 := by rfl

/-- Decidability of `PolygonTriangle.Mem`. -/
instance instDecidableMem {n : ℕ} (T : PolygonTriangulation n) : DecidablePred (Mem T) :=
  fun _ ↦ decidable_of_iff _ mem_iff.symm

private lemma isSide_rotate_iff {n : ℕ} {T : PolygonTriangulation n} {a b : Fin n}
    (hab : a.val < b.val) :
    (if h : b.val + 1 < n then IsSide T.rotate ⟨a.val + 1, by omega⟩ ⟨b.val + 1, h⟩
    else IsSide T.rotate ⟨0, by have := b.isLt; omega⟩ ⟨a.val + 1, by have := b.isLt; omega⟩) ↔
      IsSide T a b := by
  have := a.isLt; have := b.isLt
  split_ifs with h <;> simp only [isSide_iff, PolygonTriangulation.mem_rotate_iff] <;> constructor
  · rintro (h1 | ⟨h1, _⟩ | ⟨d, hd, hlo, hhi⟩)
    · exact Or.inl (by omega)
    · omega
    · have ⟨h1, h2⟩ := diag_rotInv_vals d
      have hlo' : d.lo.val = a.val + 1 := congrArg Fin.val hlo
      have hhi' : d.hi.val = b.val + 1 := congrArg Fin.val hhi
      exact Or.inr (Or.inr ⟨d.rotateInv, hd, Fin.ext (by split_ifs at h1 <;> omega),
        Fin.ext (by split_ifs at h2 <;> omega)⟩)
  · rintro (h1 | ⟨_, _⟩ | ⟨d, hd, hlo, hhi⟩)
    · exact Or.inl (by omega)
    · omega
    · have ⟨h1, h2⟩ := diag_rot_vals d
      have := congrArg Fin.val hlo
      have := congrArg Fin.val hhi
      exact Or.inr (Or.inr ⟨d.rotate, by simpa using hd,
        Fin.ext (by dsimp only; split_ifs at h1 <;> omega),
        Fin.ext (by dsimp only; split_ifs at h2 <;> omega)⟩)
  · rintro (h1 | ⟨_, h2⟩ | ⟨d, hd, hlo, hhi⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inl (by omega)
    · have ⟨h1, h2⟩ := diag_rotInv_vals d
      have hlo' : d.lo.val = 0 := congrArg Fin.val hlo
      have hhi' : d.hi.val = a.val + 1 := congrArg Fin.val hhi
      exact Or.inr (Or.inr ⟨d.rotateInv, hd,
        Fin.ext (by simp only [hlo', ↓reduceIte] at h1; omega),
        Fin.ext (by simp only [hlo', ↓reduceIte] at h2; omega)⟩)
  · rintro (h1 | ⟨h1, _⟩ | ⟨d, hd, hlo, hhi⟩)
    · exact Or.inr (Or.inl ⟨trivial, by omega⟩)
    · exact Or.inl (by omega)
    · have ⟨h1, h2⟩ := diag_rot_vals d
      have := congrArg Fin.val hlo
      have := congrArg Fin.val hhi
      exact Or.inr (Or.inr ⟨d.rotate, by simpa using hd,
        Fin.ext (by dsimp only; split_ifs at h1 <;> omega),
        Fin.ext (by dsimp only; split_ifs at h2 <;> omega)⟩)

theorem mem_rotate_iff {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n} :
    Δ.rotate.Mem T.rotate ↔ Δ.Mem T := by
  have h01 : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1
  have h12 : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have s01 := isSide_rotate_iff (T := T) h01; have s12 := isSide_rotate_iff (T := T) h12
  have s02 := isSide_rotate_iff (T := T) (lt_trans h01 h12)
  have := Δ.v2.isLt; have ⟨r0, r1, r2⟩ := rotate_vals Δ
  by_cases h : Δ.v2.val + 1 < n
  · have h1 : Δ.v1.val + 1 < n := by omega
    simp only [h, h1, ↓reduceDIte] at s01 s12 s02; simp only [h, ↓reduceIte] at r0 r1 r2
    rw [mem_iff, mem_iff, show Δ.rotate.v0 = ⟨Δ.v0.val + 1, by omega⟩ from Fin.ext r0,
      show Δ.rotate.v1 = ⟨Δ.v1.val + 1, by omega⟩ from Fin.ext r1,
      show Δ.rotate.v2 = ⟨Δ.v2.val + 1, h⟩ from Fin.ext r2, s01, s12, s02]
  · have h1 : Δ.v1.val + 1 < n := by omega
    simp only [h, h1, ↓reduceDIte] at s01 s12 s02; simp only [h, ↓reduceIte] at r0 r1 r2
    rw [mem_iff, mem_iff, show Δ.rotate.v0 = ⟨0, by omega⟩ from Fin.ext r0,
      show Δ.rotate.v1 = ⟨Δ.v0.val + 1, by omega⟩ from Fin.ext r1,
      show Δ.rotate.v2 = ⟨Δ.v1.val + 1, by omega⟩ from Fin.ext r2, s01, s12, s02]; tauto

theorem mem_rotateInv_iff {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n} :
    Δ.rotateInv.Mem T.rotateInv ↔ Δ.Mem T := by
  simpa only [rotate_rotateInv, PolygonTriangulation.rotate_rotateInv] using
    (mem_rotate_iff (T := T.rotateInv) (Δ := Δ.rotateInv)).symm

private lemma isSide_reflect_iff {n : ℕ} {T : PolygonTriangulation n} {a b : Fin n}
    (hab : a.val < b.val) :
    IsSide T.reflect ⟨n - 1 - b.val, by have := b.isLt; omega⟩
      ⟨n - 1 - a.val, by have := b.isLt; omega⟩ ↔ IsSide T a b := by
  have := a.isLt; have := b.isLt
  simp only [isSide_iff, PolygonTriangulation.mem_reflect_iff]; constructor
  · rintro (h1 | ⟨h1, h2⟩ | ⟨d, hd, hlo, hhi⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have hlo' : d.lo.val = n - 1 - b.val := congrArg Fin.val hlo
      have hhi' : d.hi.val = n - 1 - a.val := congrArg Fin.val hhi
      have hrlo : d.reflect.lo.val = n - 1 - d.hi.val := rfl
      have hrhi : d.reflect.hi.val = n - 1 - d.lo.val := rfl
      exact Or.inr (Or.inr ⟨d.reflect, hd, Fin.ext (by omega), Fin.ext (by omega)⟩)
  · rintro (h1 | ⟨h1, h2⟩ | ⟨d, hd, hlo, hhi⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have := congrArg Fin.val hlo
      have := congrArg Fin.val hhi
      have hrlo : d.reflect.lo.val = n - 1 - d.hi.val := rfl
      have hrhi : d.reflect.hi.val = n - 1 - d.lo.val := rfl
      exact Or.inr (Or.inr ⟨d.reflect, by simpa using hd,
        Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩)

theorem mem_reflect_iff {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n} :
    Δ.reflect.Mem T.reflect ↔ Δ.Mem T := by
  simp only [mem_iff, reflect, isSide_reflect_iff (Fin.lt_def.mp Δ.v0_lt_v1),
    isSide_reflect_iff (Fin.lt_def.mp Δ.v1_lt_v2),
    isSide_reflect_iff (Fin.lt_def.mp Δ.v0_lt_v2)]; tauto

/-- A triangle of a convex `n`-gon is *internal* if none of its three sides is a boundary edge. -/
def IsInternal {n : ℕ} (Δ : PolygonTriangle n) : Prop :=
  Δ.v0.val + 1 < Δ.v1.val ∧ Δ.v1.val + 1 < Δ.v2.val ∧ ¬ (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n)

/-- Definitional equation for `PolygonTriangle.IsInternal`. -/
lemma isInternal_def {n : ℕ} (Δ : PolygonTriangle n) :
    Δ.IsInternal =
      (Δ.v0.val + 1 < Δ.v1.val ∧ Δ.v1.val + 1 < Δ.v2.val ∧
        ¬ (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n)) := by rfl

@[grind =] lemma isInternal_iff {n : ℕ} {Δ : PolygonTriangle n} :
    Δ.IsInternal ↔
      Δ.v0.val + 1 < Δ.v1.val ∧ Δ.v1.val + 1 < Δ.v2.val ∧ ¬ (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n) := by
  rfl

/-- Decidability of `PolygonTriangle.IsInternal`. -/
instance instDecidableIsInternal {n : ℕ} : DecidablePred (IsInternal (n := n)) :=
  fun _ ↦ decidable_of_iff _ isInternal_iff.symm

/-- Any polygon admitting an internal triangle has at least `6` vertices. -/
theorem six_le_of_isInternal {n : ℕ} {Δ : PolygonTriangle n} (h : Δ.IsInternal) : 6 ≤ n := by
  rw [isInternal_iff] at h; have := Δ.v2.isLt; omega

/-- Side `(v0, v1)` of an internal triangle as a `PolygonDiagonal n`. -/
def diag01 {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) : PolygonDiagonal n :=
  ⟨Δ.v0, Δ.v1, (isInternal_iff.mp h).1,
    by have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt; omega⟩

/-- Side `(v1, v2)` of an internal triangle as a `PolygonDiagonal n`. -/
def diag12 {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) : PolygonDiagonal n :=
  ⟨Δ.v1, Δ.v2, (isInternal_iff.mp h).2.1,
    by have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; omega⟩

/-- Side `(v0, v2)` of an internal triangle as a `PolygonDiagonal n`. -/
def diag02 {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) : PolygonDiagonal n :=
  ⟨Δ.v0, Δ.v2,
    by have := (isInternal_iff.mp h).1; have := (isInternal_iff.mp h).2.1; omega,
    (isInternal_iff.mp h).2.2⟩

@[simp, grind =] lemma diag01_lo {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) :
    (Δ.diag01 h).lo = Δ.v0 := by rfl

@[simp, grind =] lemma diag01_hi {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) :
    (Δ.diag01 h).hi = Δ.v1 := by rfl

@[simp, grind =] lemma diag12_lo {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) :
    (Δ.diag12 h).lo = Δ.v1 := by rfl

@[simp, grind =] lemma diag12_hi {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) :
    (Δ.diag12 h).hi = Δ.v2 := by rfl

@[simp, grind =] lemma diag02_lo {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) :
    (Δ.diag02 h).lo = Δ.v0 := by rfl

@[simp, grind =] lemma diag02_hi {n : ℕ} (Δ : PolygonTriangle n) (h : Δ.IsInternal) :
    (Δ.diag02 h).hi = Δ.v2 := by rfl

/-- The side `(v0, v1)` of an internal triangle in `T` lies in `T.diagonals`. -/
theorem diag01_mem {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n}
    (hT : Δ.Mem T) (hI : Δ.IsInternal) : Δ.diag01 hI ∈ T.diagonals := by
  rcases hT.1 with h1 | ⟨_, _⟩ | ⟨d, hd, hlo, hhi⟩
  · have := hI.1; omega
  · have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt; omega
  · exact (PolygonDiagonal.ext hlo.symm hhi.symm : Δ.diag01 hI = d) ▸ hd

/-- The side `(v1, v2)` of an internal triangle in `T` lies in `T.diagonals`. -/
theorem diag12_mem {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n}
    (hT : Δ.Mem T) (hI : Δ.IsInternal) : Δ.diag12 hI ∈ T.diagonals := by
  rcases hT.2.1 with h1 | ⟨_, _⟩ | ⟨d, hd, hlo, hhi⟩
  · have := hI.2.1; omega
  · have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; omega
  · exact (PolygonDiagonal.ext hlo.symm hhi.symm : Δ.diag12 hI = d) ▸ hd

/-- The side `(v0, v2)` of an internal triangle in `T` lies in `T.diagonals`. -/
theorem diag02_mem {n : ℕ} {T : PolygonTriangulation n} {Δ : PolygonTriangle n}
    (hT : Δ.Mem T) (hI : Δ.IsInternal) : Δ.diag02 hI ∈ T.diagonals := by
  rcases hT.2.2 with h1 | ⟨h1, h2⟩ | ⟨d, hd, hlo, hhi⟩
  · have := hI.1; have := hI.2.1; omega
  · exact (hI.2.2 ⟨h1, h2⟩).elim
  · exact (PolygonDiagonal.ext hlo.symm hhi.symm : Δ.diag02 hI = d) ▸ hd

theorem isInternal_rotate_iff {n : ℕ} {Δ : PolygonTriangle n} :
    Δ.rotate.IsInternal ↔ Δ.IsInternal := by
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt; have ⟨r0, r1, r2⟩ := rotate_vals Δ
  rw [isInternal_iff, isInternal_iff]; split_ifs at r0 r1 r2 <;> omega

theorem isInternal_rotateInv_iff {n : ℕ} {Δ : PolygonTriangle n} :
    Δ.rotateInv.IsInternal ↔ Δ.IsInternal := by
  simpa only [rotate_rotateInv] using (isInternal_rotate_iff (Δ := Δ.rotateInv)).symm

theorem isInternal_reflect_iff {n : ℕ} {Δ : PolygonTriangle n} :
    Δ.reflect.IsInternal ↔ Δ.IsInternal := by
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt; simp only [isInternal_iff, reflect_v0_val, reflect_v1_val, reflect_v2_val]
  omega

/-- Positive and negative witnesses for `PolygonTriangle.IsInternal` on a convex hexagon (`n = 6`):
`(0, 2, 4)` is internal, whereas `(0, 1, 2)` is not internal. -/
theorem isInternal_witnesses_six :
    let Δint : PolygonTriangle 6 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
      by decide, by decide⟩
    let Δext : PolygonTriangle 6 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      by decide, by decide⟩
    Δint.IsInternal ∧ ¬ Δext.IsInternal := by
  simp only [isInternal_iff]; constructor <;> decide

end PolygonTriangle

namespace PolygonTriangulation

/-- The finite set of triangles forming a triangulation `T` of a convex `n`-gon. -/
def triangles {n : ℕ} (T : PolygonTriangulation n) : Finset (PolygonTriangle n) :=
  Finset.univ.filter (PolygonTriangle.Mem T)

/-- Definitional equation for `PolygonTriangulation.triangles`. -/
lemma triangles_def {n : ℕ} (T : PolygonTriangulation n) :
    T.triangles = Finset.univ.filter (PolygonTriangle.Mem T) := by rfl

@[simp, grind =] theorem mem_triangles_iff {n : ℕ} {T : PolygonTriangulation n}
    {Δ : PolygonTriangle n} : Δ ∈ T.triangles ↔ Δ.Mem T := by simp [triangles_def]

/-- `triangles` is equivariant under `+1 (mod n)` rotation. -/
theorem triangles_rotate {n : ℕ} (T : PolygonTriangulation n) :
    T.rotate.triangles = T.triangles.map (PolygonTriangle.rotateEquiv n).toEmbedding := by
  ext Δ; simp only [mem_triangles_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    PolygonTriangle.rotateEquiv_apply]
  exact ⟨fun h ↦ ⟨Δ.rotateInv, by
      simpa only [PolygonTriangle.rotate_rotateInv] using
        (PolygonTriangle.mem_rotate_iff (T := T) (Δ := Δ.rotateInv)).mp
          (by simpa only [PolygonTriangle.rotate_rotateInv] using h),
      PolygonTriangle.rotate_rotateInv Δ⟩,
    fun ⟨_, h', heq⟩ ↦ heq ▸ PolygonTriangle.mem_rotate_iff.mpr h'⟩

/-- `triangles` is equivariant under reflection `v ↦ n - 1 - v`. -/
theorem triangles_reflect {n : ℕ} (T : PolygonTriangulation n) :
    T.reflect.triangles = T.triangles.map (PolygonTriangle.reflectEquiv n).toEmbedding := by
  ext Δ; simp only [mem_triangles_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    PolygonTriangle.reflectEquiv_apply]
  exact ⟨fun h ↦ ⟨Δ.reflect, by
      simpa only [PolygonTriangle.reflect_reflect] using
        (PolygonTriangle.mem_reflect_iff (T := T) (Δ := Δ.reflect)).mp
          (by simpa only [PolygonTriangle.reflect_reflect] using h),
      PolygonTriangle.reflect_reflect Δ⟩,
    fun ⟨_, h', heq⟩ ↦ heq ▸ PolygonTriangle.mem_reflect_iff.mpr h'⟩

private lemma exists_rotate_ear_last {n : ℕ} (hn : 4 ≤ n) (T : PolygonTriangulation n) :
    ∃ r : ℕ, PolygonDiagonal.ear hn ⟨n - 1, by omega⟩ ∈ (rotate^[r] T).diagonals := by
  obtain ⟨d, hd, hEar⟩ := exists_ear_mem hn T
  rw [PolygonDiagonal.isEar_def] at hEar
  obtain ⟨_, i, rfl⟩ := hEar
  suffices ∀ (m : ℕ) (j : Fin n) (T' : PolygonTriangulation n), n - 1 - j.val = m →
      PolygonDiagonal.ear hn j ∈ T'.diagonals →
      ∃ r : ℕ, PolygonDiagonal.ear hn ⟨n - 1, by omega⟩ ∈ (rotate^[r] T').diagonals from
    this (n - 1 - i.val) i T rfl hd
  intro m; induction m with
  | zero =>
    intro j T' hj hmem; have := j.isLt
    exact ⟨0, (show (⟨n - 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)) ▸ hmem⟩
  | succ m ih =>
    intro j T' hj hmem; have := j.isLt
    have hrot : PolygonDiagonal.ear hn ⟨j.val + 1, by omega⟩ ∈ T'.rotate.diagonals := by
      have h := (rotate_mem_rotate_iff (T := T')).mpr hmem
      rw [PolygonDiagonal.rotate_ear] at h
      convert h using 2; ext; exact (Nat.mod_eq_of_lt (by omega)).symm
    obtain ⟨r, hr⟩ := ih ⟨j.val + 1, by omega⟩ T'.rotate (by dsimp only; omega) hrot
    exact ⟨r + 1, by simpa only [Function.iterate_succ_apply] using hr⟩

private lemma card_triangles_rotate_iterate {n : ℕ} (r : ℕ) (T : PolygonTriangulation n) :
    (rotate^[r] T).triangles.card = T.triangles.card := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', triangles_rotate, Finset.card_map, ih]

/-- Every triangulation of a convex `n`-gon (`3 ≤ n`) consists of exactly `n - 2` triangles. -/
@[simp] theorem card_triangles {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n) :
    T.triangles.card = n - 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m < 3
    · have hm2 : m = 2 := by omega
      subst hm2
      let Δ₀ : PolygonTriangle 3 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        Fin.lt_def.mpr Nat.zero_lt_one, Fin.lt_def.mpr Nat.one_lt_two⟩
      have htri : T.triangles = {Δ₀} := by
        ext Δ; simp only [mem_triangles_iff, Finset.mem_singleton]
        refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
        have := Δ.v2.isLt; ext <;> dsimp [Δ₀] <;> omega
      rw [htri, Finset.card_singleton]
    · push Not at hm3
      have hn4 : 4 ≤ m + 1 := by omega
      obtain ⟨r, hear⟩ := exists_rotate_ear_last hn4 T
      rw [← card_triangles_rotate_iterate r T]
      set T₀ := rotate^[r] T
      have hear_eq : PolygonDiagonal.ear hn4 ⟨m, by omega⟩ =
          ⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ := by
        have h := PolygonDiagonal.ear_last hn4
        refine (show PolygonDiagonal.ear hn4 ⟨m, by omega⟩ =
            PolygonDiagonal.ear hn4 ⟨m + 1 - 1, by omega⟩ from rfl).trans (h.trans ?_)
        ext <;> simp
      have hear' : PolygonDiagonal.ear hn4 ⟨m, by omega⟩ ∈ T₀.diagonals := hear
      let T' : PolygonTriangulation m := cutVertexEquiv hn4 ⟨m, by omega⟩ ⟨T₀, hear'⟩
      let emb : PolygonTriangle m ↪ PolygonTriangle (m + 1) :=
        { toFun := fun Δ ↦ ⟨⟨Δ.v0.val, by omega⟩, ⟨Δ.v1.val, by omega⟩, ⟨Δ.v2.val, by omega⟩,
            Δ.v0_lt_v1, Δ.v1_lt_v2⟩
          inj' := fun Δ₁ Δ₂ h ↦ by
            have h0 := congrArg (·.v0.val) h; have h1 := congrArg (·.v1.val) h
            have h2 := congrArg (·.v2.val) h; ext <;> dsimp only at h0 h1 h2 <;> omega }
      let Δe : PolygonTriangle (m + 1) :=
        ⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, ⟨m, by omega⟩,
          Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
      have hside : ∀ (a b : Fin m), a.val < b.val →
          (PolygonTriangle.IsSide T₀ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ↔
            PolygonTriangle.IsSide T' a b) := by
        intro a b _; have := a.isLt; have := b.isLt
        simp only [PolygonTriangle.isSide_iff, T']
        constructor
        · rintro (h1 | ⟨_, h2⟩ | ⟨d, hd, hlo, hhi⟩)
          · exact Or.inl h1
          · omega
          · have hlo' : d.lo.val = a.val := congrArg Fin.val hlo
            have hhi' : d.hi.val = b.val := congrArg Fin.val hhi
            by_cases hed : d = PolygonDiagonal.ear hn4 ⟨m, by omega⟩
            · rw [hed, hear_eq] at hlo' hhi'
              exact Or.inr (Or.inl ⟨hlo'.symm, by dsimp only at hhi'; omega⟩)
            · have hnc := T₀.not_crosses_of_mem hear' hd
              rw [PolygonDiagonal.ear_crosses_iff, not_or] at hnc
              obtain ⟨e, heq⟩ := (PolygonDiagonal.exists_cutVertexLift_iff hn4 ⟨m, by omega⟩).mpr
                ⟨hed, hnc.1, hnc.2⟩
              rw [← heq] at hd hlo' hhi'
              have heT' := (mem_cutVertexEquiv_iff hn4 ⟨m, by omega⟩ hear').mpr hd
              simp only [PolygonDiagonal.cutVertexLift_lo,
                PolygonDiagonal.cutVertexLift_hi] at hlo' hhi'
              have := e.lo.isLt; have := e.hi.isLt
              exact Or.inr (Or.inr ⟨e, heT', Fin.ext (by split_ifs at hlo' <;> omega),
                Fin.ext (by split_ifs at hhi' <;> omega)⟩)
        · rintro (h1 | ⟨h1, h2⟩ | ⟨e, he, hlo, hhi⟩)
          · exact Or.inl h1
          · refine Or.inr (Or.inr ⟨PolygonDiagonal.ear hn4 ⟨m, by omega⟩, hear', ?_, ?_⟩)
            · rw [hear_eq]; ext; exact h1.symm
            · rw [hear_eq]; ext; dsimp only; omega
          · have he₀ := (mem_cutVertexEquiv_iff hn4 ⟨m, by omega⟩ hear').mp he
            refine Or.inr (Or.inr ⟨PolygonDiagonal.cutVertexLift hn4 ⟨m, by omega⟩ e, he₀, ?_, ?_⟩)
            · ext; simp only [PolygonDiagonal.cutVertexLift_lo,
                show e.lo.val < (⟨m, by omega⟩ : Fin (m + 1)).val from e.lo.isLt, ↓reduceIte]
              exact congrArg Fin.val hlo
            · ext; simp only [PolygonDiagonal.cutVertexLift_hi,
                show e.hi.val < (⟨m, by omega⟩ : Fin (m + 1)).val from e.hi.isLt, ↓reduceIte]
              exact congrArg Fin.val hhi
      have htri : T₀.triangles = insert Δe (T'.triangles.map emb) := by
        ext Δ; simp only [mem_triangles_iff, Finset.mem_insert, Finset.mem_map]
        constructor
        · intro hΔ
          have h01 : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1
          have h12 : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt
          by_cases hlast : Δ.v2.val = m
          · left
            have hno_inc : ∀ d ∈ T₀.diagonals, d.hi.val ≠ m := fun d hd hhi ↦
              T₀.not_crosses_of_mem hear' hd
                ((PolygonDiagonal.ear_crosses_iff hn4 ⟨m, by omega⟩ d).mpr (Or.inr (Fin.ext hhi)))
            have hv1 : Δ.v1.val = m - 1 := by
              rcases hΔ.2.1 with h | ⟨_, _⟩ | ⟨d, hd, _, hhi⟩
              · omega
              · omega
              · exact (hno_inc d hd (by rw [congrArg Fin.val hhi, hlast])).elim
            have hv0 : Δ.v0.val = 0 := by
              rcases hΔ.2.2 with h | ⟨h0, _⟩ | ⟨d, hd, _, hhi⟩
              · omega
              · exact h0
              · exact (hno_inc d hd (by rw [congrArg Fin.val hhi, hlast])).elim
            ext <;> dsimp [Δe] <;> omega
          · right
            let Δ' : PolygonTriangle m := ⟨⟨Δ.v0.val, by omega⟩, ⟨Δ.v1.val, by omega⟩,
              ⟨Δ.v2.val, by omega⟩, Fin.lt_def.mpr (by dsimp only; omega),
              Fin.lt_def.mpr (by dsimp only; omega)⟩
            exact ⟨Δ', ⟨(hside _ _ h01).mp hΔ.1, (hside _ _ h12).mp hΔ.2.1,
              (hside _ _ (lt_trans h01 h12)).mp hΔ.2.2⟩, by ext <;> rfl⟩
        · rintro (rfl | ⟨Δ', hΔ', rfl⟩)
          · exact ⟨Or.inr (Or.inr ⟨PolygonDiagonal.ear hn4 ⟨m, by omega⟩, hear',
              by rw [hear_eq], by rw [hear_eq]⟩),
              Or.inl (by dsimp [Δe]; omega), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨(hside _ _ (Fin.lt_def.mp Δ'.v0_lt_v1)).mpr hΔ'.1,
              (hside _ _ (Fin.lt_def.mp Δ'.v1_lt_v2)).mpr hΔ'.2.1,
              (hside _ _ (Fin.lt_def.mp Δ'.v0_lt_v2)).mpr hΔ'.2.2⟩
      have hnot : Δe ∉ T'.triangles.map emb := by
        simp only [Finset.mem_map, not_exists, not_and]; intro Δ' _ h
        have h2 : Δ'.v2.val = m := congrArg (·.v2.val) h; have := Δ'.v2.isLt; omega
      rw [htri, Finset.card_insert_of_notMem hnot, Finset.card_map, ih hm3 T']; omega

/-- The internal triangles of `T` (triangles with no boundary edges of the `n`-gon). -/
def internalTriangles {n : ℕ} (T : PolygonTriangulation n) : Finset (PolygonTriangle n) :=
  T.triangles.filter PolygonTriangle.IsInternal

/-- Definitional equation for `PolygonTriangulation.internalTriangles`. -/
lemma internalTriangles_def {n : ℕ} (T : PolygonTriangulation n) :
    T.internalTriangles = T.triangles.filter PolygonTriangle.IsInternal := by rfl

@[simp, grind =] theorem mem_internalTriangles_iff {n : ℕ} {T : PolygonTriangulation n}
    {Δ : PolygonTriangle n} : Δ ∈ T.internalTriangles ↔ Δ ∈ T.triangles ∧ Δ.IsInternal := by
  simp [internalTriangles_def]

/-- The number `I(T)` of internal triangles in a triangulation `T`. -/
def internalTriangleCount {n : ℕ} (T : PolygonTriangulation n) : ℕ := T.internalTriangles.card

/-- Definitional equation for `PolygonTriangulation.internalTriangleCount`. -/
lemma internalTriangleCount_def {n : ℕ} (T : PolygonTriangulation n) :
    T.internalTriangleCount = T.internalTriangles.card := by rfl

/-- Rotation preserves `internalTriangles` equivariantly. -/
theorem internalTriangles_rotate {n : ℕ} (T : PolygonTriangulation n) :
    T.rotate.internalTriangles =
      T.internalTriangles.map (PolygonTriangle.rotateEquiv n).toEmbedding := by
  ext Δ; simp only [mem_internalTriangles_iff, triangles_rotate, Finset.mem_map,
    Equiv.toEmbedding_apply, PolygonTriangle.rotateEquiv_apply]
  refine ⟨fun ⟨⟨Δ', hΔ', heq⟩, hI⟩ ↦ ⟨Δ', ⟨hΔ', ?_⟩, heq⟩,
    fun ⟨Δ', ⟨hΔ', hI⟩, heq⟩ ↦
      ⟨⟨Δ', hΔ', heq⟩, heq ▸ PolygonTriangle.isInternal_rotate_iff.mpr hI⟩⟩
  rwa [← heq, PolygonTriangle.isInternal_rotate_iff] at hI

/-- Rotation preserves `internalTriangleCount`. -/
@[simp] theorem internalTriangleCount_rotate {n : ℕ} (T : PolygonTriangulation n) :
    T.rotate.internalTriangleCount = T.internalTriangleCount := by
  rw [internalTriangleCount_def, internalTriangles_rotate, Finset.card_map,
    internalTriangleCount_def]

/-- Inverse rotation preserves `internalTriangleCount`. -/
@[simp] theorem internalTriangleCount_rotateInv {n : ℕ} (T : PolygonTriangulation n) :
    T.rotateInv.internalTriangleCount = T.internalTriangleCount := by
  simpa only [rotate_rotateInv] using (internalTriangleCount_rotate T.rotateInv).symm

/-- Iterated rotation preserves `internalTriangleCount`. -/
@[simp] theorem internalTriangleCount_rotate_iterate {n : ℕ} (k : ℕ)
    (T : PolygonTriangulation n) :
    (rotate^[k] T).internalTriangleCount = T.internalTriangleCount := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', internalTriangleCount_rotate, ih]

/-- Iterated inverse rotation preserves `internalTriangleCount`. -/
@[simp] theorem internalTriangleCount_rotateInv_iterate {n : ℕ} (k : ℕ)
    (T : PolygonTriangulation n) :
    (rotateInv^[k] T).internalTriangleCount = T.internalTriangleCount := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', internalTriangleCount_rotateInv, ih]

/-- Reflection preserves `internalTriangles` equivariantly. -/
theorem internalTriangles_reflect {n : ℕ} (T : PolygonTriangulation n) :
    T.reflect.internalTriangles =
      T.internalTriangles.map (PolygonTriangle.reflectEquiv n).toEmbedding := by
  ext Δ; simp only [mem_internalTriangles_iff, triangles_reflect, Finset.mem_map,
    Equiv.toEmbedding_apply, PolygonTriangle.reflectEquiv_apply]
  refine ⟨fun ⟨⟨Δ', hΔ', heq⟩, hI⟩ ↦ ⟨Δ', ⟨hΔ', ?_⟩, heq⟩,
    fun ⟨Δ', ⟨hΔ', hI⟩, heq⟩ ↦
      ⟨⟨Δ', hΔ', heq⟩, heq ▸ PolygonTriangle.isInternal_reflect_iff.mpr hI⟩⟩
  rwa [← heq, PolygonTriangle.isInternal_reflect_iff] at hI

/-- Reflection preserves `internalTriangleCount`. -/
@[simp] theorem internalTriangleCount_reflect {n : ℕ} (T : PolygonTriangulation n) :
    T.reflect.internalTriangleCount = T.internalTriangleCount := by
  rw [internalTriangleCount_def, internalTriangles_reflect, Finset.card_map,
    internalTriangleCount_def]

/-- Every triangulation of a polygon with at most `5` vertices has no internal triangles. -/
theorem internalTriangleCount_eq_zero_of_le_five {n : ℕ} (hn : n ≤ 5)
    (T : PolygonTriangulation n) : T.internalTriangleCount = 0 := by
  rw [internalTriangleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro Δ hΔ
  have := PolygonTriangle.six_le_of_isInternal (mem_internalTriangles_iff.mp hΔ).2; omega

/-- Every fan triangulation has no internal triangles. -/
@[simp] theorem internalTriangleCount_fan (n : ℕ) (v : Fin n) :
    (fan n v).internalTriangleCount = 0 := by
  rw [internalTriangleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro Δ hΔ
  obtain ⟨hT, hI⟩ := mem_internalTriangles_iff.mp hΔ; rw [mem_triangles_iff] at hT
  have h01 := PolygonTriangle.diag01_mem hT hI
  have h12 := PolygonTriangle.diag12_mem hT hI
  have h02 := PolygonTriangle.diag02_mem hT hI
  simp only [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex, Fin.ext_iff,
    PolygonTriangle.diag01_lo, PolygonTriangle.diag01_hi, PolygonTriangle.diag12_lo,
    PolygonTriangle.diag12_hi, PolygonTriangle.diag02_lo, PolygonTriangle.diag02_hi] at h01 h12 h02
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; omega

end PolygonTriangulation

end

end PaperLib
