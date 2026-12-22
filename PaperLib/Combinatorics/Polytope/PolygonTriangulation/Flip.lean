module

public import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Basic

/-!
# Ears, Diagonal Flips, and Fan Triangulations of Convex Polygons

Structural operations on triangulations of a convex `n`-gon: ear diagonals and vertex clipping,
the unique diagonal flip replacing any interior diagonal inside its enclosing quadrilateral, fan
triangulations radiating from a single vertex, and an explicit quadrilateral flip witness.

## Main definitions

- `PaperLib.PolygonDiagonal.ear`: ear diagonal cutting off a single vertex of a convex `n`-gon.
- `PaperLib.PolygonDiagonal.IsEar`: predicate characterizing ear diagonals.
- `PaperLib.PolygonDiagonal.cutVertexLift`: embedding of `(n - 1)`-gon diagonals after vertex
  clipping.
- `PaperLib.PolygonTriangulation.cutVertexEquiv`, `PaperLib.PolygonTriangulation.cutEarEquiv`:
  vertex-clipping and ear-clipping bijections on triangulations.
- `PaperLib.PolygonTriangulation.flipDiagonal`, `PaperLib.PolygonTriangulation.flip`:
  unique diagonal flip inside the enclosing quadrilateral of a diagonal.
- `PaperLib.PolygonDiagonal.chordsFromVertex`, `PaperLib.PolygonTriangulation.fan`:
  chords radiating from a single vertex and the corresponding fan triangulation.

## Main results

- `PaperLib.PolygonDiagonal.ear_injective`, `PaperLib.PolygonDiagonal.ear_crosses_iff`,
  `PaperLib.PolygonDiagonal.ear_crosses_ear_iff`, `PaperLib.PolygonDiagonal.isEar_iff_endpoints`,
  `PaperLib.PolygonTriangulation.card_mem_of_isEar`,
  `PaperLib.PolygonTriangulation.exists_ear_mem`:
  crossing and endpoint characterizations of ears, ear count `C_{n - 3}`, and existence of an ear
  in every triangulation for `4 ≤ n`.
- `PaperLib.PolygonTriangulation.existsUnique_flipDiagonal`,
  `PaperLib.PolygonTriangulation.existsUnique_flipDiagonal_notMem`,
  `PaperLib.PolygonTriangulation.flipDiagonal_flip`, `PaperLib.PolygonTriangulation.flip_flip`,
  `PaperLib.PolygonTriangulation.crosses_of_mem_flip_iff`,
  `PaperLib.PolygonTriangulation.eq_flip_of_erase_subset_ne`:
  existence, uniqueness, involutivity, and crossing characterization of diagonal flips.
- `PaperLib.PolygonDiagonal.card_chordsFromVertex`,
  `PaperLib.PolygonDiagonal.isClique_chordsFromVertex`:
  chord count `n - 3` and pairwise non-crossing property for vertex chords.
- `PaperLib.PolygonTriangulation.flipDiagonal_fan_four`,
  `PaperLib.PolygonTriangulation.flip_fan_four`:
  explicit diagonal flip witness on a convex quadrilateral (`n = 4`).

## References

- R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015),
  DOI `10.1017/cbo9781139871495`.
- D. D. Sleator, R. E. Tarjan, and W. P. Thurston, *Rotation distance, triangulations, and
  hyperbolic geometry*, Journal of the American Mathematical Society **1** (1988), 647–681,
  DOI `10.1090/s0894-0347-1988-0928904-4`.
- F. Hurtado and M. Noy, *Graph of triangulations of a convex polygon and tree of triangulations*,
  Computational Geometry **13** (1999), 179–188, DOI `10.1016/s0925-7721(99)00016-4`.
-/

namespace PaperLib

public section

private lemma rotate_lo_val {n : ℕ} (d : PolygonDiagonal n) :
    d.rotate.lo.val = if d.hi.val + 1 < n then d.lo.val + 1 else 0 := by
  change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).lo.val = _
  split_ifs <;> rfl

private lemma rotate_hi_val {n : ℕ} (d : PolygonDiagonal n) :
    d.rotate.hi.val = if d.hi.val + 1 < n then d.hi.val + 1 else d.lo.val + 1 := by
  change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).hi.val = _
  split_ifs <;> rfl

private lemma rotateInv_lo_val {n : ℕ} (d : PolygonDiagonal n) :
    d.rotateInv.lo.val = if d.lo.val = 0 then d.hi.val - 1 else d.lo.val - 1 := by
  change (if h : d.lo.val = 0 then (⟨⟨d.hi.val - 1, _⟩, ⟨n - 1, _⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨d.lo.val - 1, _⟩, ⟨d.hi.val - 1, _⟩, _, _⟩).lo.val = _
  split_ifs <;> rfl

private lemma rotateInv_hi_val {n : ℕ} (d : PolygonDiagonal n) :
    d.rotateInv.hi.val = if d.lo.val = 0 then n - 1 else d.hi.val - 1 := by
  change (if h : d.lo.val = 0 then (⟨⟨d.hi.val - 1, _⟩, ⟨n - 1, _⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨d.lo.val - 1, _⟩, ⟨d.hi.val - 1, _⟩, _, _⟩).hi.val = _
  split_ifs <;> rfl

private lemma reflect_lo_val {n : ℕ} (d : PolygonDiagonal n) :
    d.reflect.lo.val = n - 1 - d.hi.val := rfl

private lemma reflect_hi_val {n : ℕ} (d : PolygonDiagonal n) :
    d.reflect.hi.val = n - 1 - d.lo.val := rfl

/-! ### Ears of a Convex Polygon and Vertex Clipping -/

namespace PolygonDiagonal

/-- The ear diagonal cutting off vertex `i` of a convex `n`-gon (`4 ≤ n`), connecting its two
cyclic neighbors `(i - 1) mod n` and `(i + 1) mod n`. -/
def ear {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : PolygonDiagonal n :=
  if h0 : i.val = 0 then
    ⟨⟨1, by omega⟩, ⟨n - 1, by omega⟩, by simp; omega, by simp⟩
  else if hlast : i.val + 1 = n then
    ⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by simp; omega, by simp; omega⟩
  else
    ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, by have := i.isLt; omega⟩,
      by simp; omega, by simp; omega⟩

/-- Definitional equation for `PolygonDiagonal.ear`. -/
lemma ear_def {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ear hn i =
      if h0 : i.val = 0 then
        ⟨⟨1, by omega⟩, ⟨n - 1, by omega⟩, by simp; omega, by simp⟩
      else if hlast : i.val + 1 = n then
        ⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by simp; omega, by simp; omega⟩
      else
        ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, by have := i.isLt; omega⟩,
          by simp; omega, by simp; omega⟩ := by rfl

private lemma ear_lo_val {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ear hn i).lo.val = if i.val = 0 then 1 else if i.val + 1 = n then 0 else i.val - 1 := by
  rw [ear_def]; split_ifs <;> rfl

private lemma ear_hi_val {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ear hn i).hi.val = if i.val = 0 then n - 1 else if i.val + 1 = n then n - 2 else i.val + 1 :=
  by rw [ear_def]; split_ifs <;> rfl

/-- The ear at vertex `0` is `(1, n - 1)`. -/
@[simp] lemma ear_zero {n : ℕ} (hn : 4 ≤ n) :
    ear hn ⟨0, by omega⟩ =
      ⟨⟨1, by omega⟩, ⟨n - 1, by omega⟩, by simp; omega, by simp⟩ := by
  simp [ear_def]

/-- The ear at vertex `n - 1` is `(0, n - 2)`. -/
@[simp] lemma ear_last {n : ℕ} (hn : 4 ≤ n) :
    ear hn ⟨n - 1, by omega⟩ =
      ⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by simp; omega, by simp; omega⟩ := by
  have h0 : n - 1 ≠ 0 := by omega
  have hlast : n - 1 + 1 = n := by omega
  simp [ear_def, h0, hlast]

/-- The ear at an interior vertex `0 < i < n - 1` is `(i - 1, i + 1)`. -/
lemma ear_of_pos_of_lt {n : ℕ} (hn : 4 ≤ n) {i : Fin n} (h0 : 0 < i.val) (hlast : i.val + 1 < n) :
    ear hn i =
      ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩, by simp; omega, by simp; omega⟩ := by
  have h1 : i.val ≠ 0 := by omega
  have h2 : i.val + 1 ≠ n := by omega
  simp [ear_def, h1, h2]

/-- Rotating `ear hn i` by `+1 (mod n)` yields the ear at `(i + 1) mod n`. -/
theorem rotate_ear {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ear hn i).rotate = ear hn ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hi := i.isLt
  set j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have h1 := ear_lo_val hn i; have h2 := ear_hi_val hn i
  have h3 := ear_lo_val hn j; have h4 := ear_hi_val hn j
  by_cases hi1 : i.val + 1 < n
  · have hj : j.val = i.val + 1 := Nat.mod_eq_of_lt hi1
    ext <;> simp only [rotate_lo_val, rotate_hi_val] <;> split_ifs at h1 h2 h3 h4 ⊢ <;> omega
  · have hj : j.val = 0 := by dsimp only [j]; rw [show i.val + 1 = n by omega, Nat.mod_self]
    ext <;> simp only [rotate_lo_val, rotate_hi_val] <;> split_ifs at h1 h2 h3 h4 ⊢ <;> omega

/-- Rotating `ear hn i` by `-1 (mod n)` yields the ear at `(i + n - 1) mod n`. -/
theorem rotateInv_ear {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ear hn i).rotateInv = ear hn ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hi := i.isLt
  have hback : (((i.val + n - 1) % n) + 1) % n = i.val := by
    by_cases h0 : i.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega), show n - 1 + 1 = n by omega]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  apply (_root_.PolygonDiagonal.rotateEquiv n).injective
  simp only [_root_.PolygonDiagonal.rotateEquiv_apply, _root_.PolygonDiagonal.rotate_rotateInv,
    rotate_ear]
  exact congrArg (ear hn) (Fin.ext hback.symm)

/-- For `5 ≤ n`, distinct vertices determine distinct ear diagonals. -/
theorem ear_injective {n : ℕ} (hn : 5 ≤ n) : Function.Injective (ear (by omega : 4 ≤ n)) := by
  intro i j h
  have hi := i.isLt; have hj := j.isLt
  have hlo := congrArg (·.lo.val) h; have hhi := congrArg (·.hi.val) h
  simp only [ear_lo_val, ear_hi_val] at hlo hhi
  ext; split_ifs at hlo hhi <;> omega

/-- A diagonal crosses the ear at vertex `i` iff `i` is one of its endpoints. -/
theorem ear_crosses_iff {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (d : PolygonDiagonal n) :
    (ear hn i).Crosses d ↔ d.lo = i ∨ d.hi = i := by
  have hi := i.isLt; have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
  simp only [_root_.PolygonDiagonal.crosses_iff, ear_lo_val, ear_hi_val, Fin.ext_iff]
  split_ifs <;> omega

/-- For `5 ≤ n`, two ears cross iff their vertices are cyclically adjacent along the `n`-gon. -/
theorem ear_crosses_ear_iff {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    (ear (by omega : 4 ≤ n) i).Crosses (ear (by omega : 4 ≤ n) j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  have hi := i.isLt; have hj := j.isLt
  rw [ear_crosses_iff]; simp only [Fin.ext_iff, ear_lo_val, ear_hi_val]; split_ifs <;> omega

/-- A diagonal is an *ear* if it cuts off a single vertex of the convex `n`-gon. -/
def IsEar {n : ℕ} (d : PolygonDiagonal n) : Prop :=
  ∃ (hn : 4 ≤ n) (i : Fin n), d = ear hn i

/-- Definitional equation for `PolygonDiagonal.IsEar`. -/
lemma isEar_def {n : ℕ} (d : PolygonDiagonal n) :
    IsEar d = ∃ (hn : 4 ≤ n) (i : Fin n), d = ear hn i := by rfl

/-- Endpoint characterization of ear diagonals. -/
theorem isEar_iff_endpoints {n : ℕ} {d : PolygonDiagonal n} :
    IsEar d ↔
      d.hi.val = d.lo.val + 2 ∨ (d.lo.val = 1 ∧ d.hi.val + 1 = n) ∨
        (d.lo.val = 0 ∧ d.hi.val + 2 = n) := by
  have hn := d.four_le; have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt
  constructor
  · rintro ⟨_, i, rfl⟩
    have hi := i.isLt; simp only [ear_lo_val, ear_hi_val]; split_ifs <;> omega
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨hn, ⟨d.lo.val + 1, by omega⟩, ?_⟩
      rw [ear_of_pos_of_lt hn (by dsimp only; omega) (by dsimp only; omega)]
      ext <;> dsimp only <;> omega
    · refine ⟨hn, ⟨0, by omega⟩, ?_⟩
      rw [ear_zero]; ext <;> dsimp only <;> omega
    · refine ⟨hn, ⟨n - 1, by omega⟩, ?_⟩
      rw [ear_last]; ext <;> dsimp only <;> omega

/-- Every diagonal produced by `PolygonDiagonal.ear` is an ear. -/
theorem isEar_ear {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : IsEar (ear hn i) := by exact ⟨hn, i, rfl⟩

/-- Rotation preserves the ear property. -/
@[simp] theorem isEar_rotate_iff {n : ℕ} {d : PolygonDiagonal n} :
    IsEar d.rotate ↔ IsEar d := by
  constructor
  · rintro ⟨hn, i, h⟩
    refine ⟨hn, ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [← rotateInv_ear, ← h, _root_.PolygonDiagonal.rotateInv_rotate]
  · rintro ⟨hn, i, rfl⟩
    rw [rotate_ear]; exact isEar_ear hn _

/-- Reflection preserves the ear property. -/
@[simp] theorem isEar_reflect_iff {n : ℕ} {d : PolygonDiagonal n} :
    IsEar d.reflect ↔ IsEar d := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hn := d.four_le
  simp only [isEar_iff_endpoints, reflect_lo_val, reflect_hi_val]; omega

/-- Lift a diagonal of the `(n - 1)`-gon obtained by clipping vertex `i` into the ambient `n`-gon
by shifting every vertex index `≥ i` up by `1`. -/
def cutVertexLift {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    PolygonDiagonal (n - 1) ↪ PolygonDiagonal n where
  toFun e :=
    { lo := ⟨if e.lo.val < i.val then e.lo.val else e.lo.val + 1, by
        have := e.lo.isLt; split_ifs <;> omega⟩
      hi := ⟨if e.hi.val < i.val then e.hi.val else e.hi.val + 1, by
        have := e.hi.isLt; split_ifs <;> omega⟩
      lo_add_one_lt_hi := by
        have := e.lo_add_one_lt_hi; dsimp only; split_ifs <;> omega
      not_wrap := by
        have := e.not_wrap; have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := i.isLt
        rintro ⟨h1, h2⟩; dsimp only at h1 h2; split_ifs at h1 h2 <;> omega }
  inj' e₁ e₂ h := by
    have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    dsimp only at h1 h2; ext <;> split_ifs at h1 h2 <;> omega

/-- Definitional equation for the lower endpoint of `cutVertexLift`. -/
@[simp, grind =] lemma cutVertexLift_lo {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (e : PolygonDiagonal (n - 1)) :
    (cutVertexLift hn i e).lo.val = if e.lo.val < i.val then e.lo.val else e.lo.val + 1 := by rfl

/-- Definitional equation for the upper endpoint of `cutVertexLift`. -/
@[simp, grind =] lemma cutVertexLift_hi {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (e : PolygonDiagonal (n - 1)) :
    (cutVertexLift hn i e).hi.val = if e.hi.val < i.val then e.hi.val else e.hi.val + 1 := by rfl

/-- `cutVertexLift` preserves and reflects diagonal crossing. -/
@[simp] theorem crosses_cutVertexLift_iff {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    {e₁ e₂ : PolygonDiagonal (n - 1)} :
    (cutVertexLift hn i e₁).Crosses (cutVertexLift hn i e₂) ↔ e₁.Crosses e₂ := by
  have := e₁.lo_add_one_lt_hi; have := e₂.lo_add_one_lt_hi
  simp only [_root_.PolygonDiagonal.crosses_iff, cutVertexLift_lo, cutVertexLift_hi]
  split_ifs <;> omega

/-- No diagonal lifted by `cutVertexLift hn i` equals `ear hn i`. -/
theorem cutVertexLift_ne_ear {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (e : PolygonDiagonal (n - 1)) :
    cutVertexLift hn i e ≠ ear hn i := fun h ↦ by
  have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
  have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := e.not_wrap; have := i.isLt
  simp only [cutVertexLift_lo, cutVertexLift_hi, ear_lo_val, ear_hi_val] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- No diagonal lifted by `cutVertexLift hn i` crosses `ear hn i`. -/
theorem not_crosses_ear_cutVertexLift {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (e : PolygonDiagonal (n - 1)) :
    ¬ (ear hn i).Crosses (cutVertexLift hn i e) := by
  rw [ear_crosses_iff]; simp only [Fin.ext_iff, cutVertexLift_lo, cutVertexLift_hi]
  split_ifs <;> omega

/-- Range characterization of `cutVertexLift hn i`: `d` lies in the range iff `d ≠ ear hn i` and
`d` is not incident to vertex `i`. -/
theorem exists_cutVertexLift_iff {n : ℕ} (hn : 4 ≤ n) (i : Fin n) {d : PolygonDiagonal n} :
    (∃ e, cutVertexLift hn i e = d) ↔ d ≠ ear hn i ∧ d.lo ≠ i ∧ d.hi ≠ i := by
  have hi := i.isLt; have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨cutVertexLift_ne_ear hn i e, ?_, ?_⟩ <;>
      · simp only [ne_eq, Fin.ext_iff, cutVertexLift_lo, cutVertexLift_hi]; split_ifs <;> omega
  · rintro ⟨hne, hlo, hhi⟩
    have hlo' : d.lo.val ≠ i.val := fun h ↦ hlo (Fin.ext h)
    have hhi' : d.hi.val ≠ i.val := fun h ↦ hhi (Fin.ext h)
    have hne_ear : ¬ (d.lo.val = (ear hn i).lo.val ∧ d.hi.val = (ear hn i).hi.val) :=
      fun ⟨h1, h2⟩ ↦ hne (_root_.PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
    simp only [ear_lo_val, ear_hi_val] at hne_ear
    refine ⟨⟨⟨if d.lo.val < i.val then d.lo.val else d.lo.val - 1, by split_ifs <;> omega⟩,
      ⟨if d.hi.val < i.val then d.hi.val else d.hi.val - 1, by split_ifs <;> omega⟩,
      by dsimp only; split_ifs at hne_ear ⊢ <;> omega,
      by dsimp only; split_ifs at hne_ear ⊢ <;> omega⟩, ?_⟩
    ext <;> simp only [cutVertexLift_lo, cutVertexLift_hi] <;> split_ifs <;> omega

end PolygonDiagonal

namespace PolygonTriangulation

/-- Vertex-clipping bijection: triangulations of an `n`-gon containing `ear hn i` correspond
bijectively to triangulations of the `(n - 1)`-gon obtained by removing vertex `i`. -/
def cutVertexEquiv {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    { T : PolygonTriangulation n // PolygonDiagonal.ear hn i ∈ T.diagonals } ≃
      PolygonTriangulation (n - 1) where
  toFun Th :=
    let S : Finset (PolygonDiagonal (n - 1)) :=
      Finset.univ.filter (PolygonDiagonal.cutVertexLift hn i · ∈ Th.val.diagonals)
    have hcl : (polygonDiagonalGraph (n - 1)).IsClique (S : Set _) :=
      isClique_filter_embedding (PolygonDiagonal.cutVertexLift hn i)
        (fun _ _ ↦ PolygonDiagonal.crosses_cutVertexLift_iff hn i) Th.val.isClique
    have hmap : S.map (PolygonDiagonal.cutVertexLift hn i) =
        Th.val.diagonals.erase (PolygonDiagonal.ear hn i) := by
      ext d
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨fun ⟨e, heT, h⟩ ↦ h ▸ ⟨PolygonDiagonal.cutVertexLift_ne_ear hn i e, heT⟩,
        fun ⟨hne, hdT⟩ ↦ ?_⟩
      have hnc := Th.val.not_crosses_of_mem Th.property hdT
      rw [PolygonDiagonal.ear_crosses_iff, not_or] at hnc
      obtain ⟨e, rfl⟩ := (PolygonDiagonal.exists_cutVertexLift_iff hn i).mpr ⟨hne, hnc.1, hnc.2⟩
      exact ⟨e, hdT, rfl⟩
    have hcard : S.card = (n - 1) - 3 := by
      have h1 : (S.map (PolygonDiagonal.cutVertexLift hn i)).card = S.card := Finset.card_map _
      rw [hmap] at h1
      have h2 := Finset.card_erase_add_one Th.property
      rw [Th.val.card_diagonals] at h2; omega
    ⟨S, hcl, hcard⟩
  invFun T' :=
    let S := insert (PolygonDiagonal.ear hn i)
      (T'.diagonals.map (PolygonDiagonal.cutVertexLift hn i))
    have hnot : PolygonDiagonal.ear hn i ∉
        T'.diagonals.map (PolygonDiagonal.cutVertexLift hn i) := by
      simp only [Finset.mem_map, not_exists, not_and]
      exact fun e _ ↦ PolygonDiagonal.cutVertexLift_ne_ear hn i e
    have hcl : (polygonDiagonalGraph n).IsClique (S : Set _) := fun x hx y hy hxy ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_map] at hx hy
      refine ⟨hxy, ?_⟩
      rcases hx with rfl | ⟨e₁, he₁, rfl⟩ <;> rcases hy with rfl | ⟨e₂, he₂, rfl⟩
      · exact PolygonDiagonal.not_crosses_self _
      · exact PolygonDiagonal.not_crosses_ear_cutVertexLift hn i e₂
      · exact fun hc ↦ PolygonDiagonal.not_crosses_ear_cutVertexLift hn i e₁ hc.symm
      · rw [PolygonDiagonal.crosses_cutVertexLift_iff]; exact T'.not_crosses_of_mem he₁ he₂
    ⟨⟨S, hcl, by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, T'.card_diagonals]; omega⟩,
      Finset.mem_insert_self _ _⟩
  left_inv Th := by
    obtain ⟨T, h⟩ := Th
    refine Subtype.ext (PolygonTriangulation.ext (Finset.ext fun d ↦ ?_))
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ hx.elim (· ▸ h) (fun ⟨_, he, heq⟩ ↦ heq ▸ he), fun hdT ↦ ?_⟩
    by_cases hed : d = PolygonDiagonal.ear hn i
    · exact Or.inl hed
    · have hnc := T.not_crosses_of_mem h hdT
      rw [PolygonDiagonal.ear_crosses_iff, not_or] at hnc
      obtain ⟨e, rfl⟩ := (PolygonDiagonal.exists_cutVertexLift_iff hn i).mpr ⟨hed, hnc.1, hnc.2⟩
      exact Or.inr ⟨e, hdT, rfl⟩
  right_inv T' := by
    refine PolygonTriangulation.ext (Finset.ext fun e ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    refine ⟨fun hx ↦ hx.elim (fun h ↦ (PolygonDiagonal.cutVertexLift_ne_ear hn i e h).elim)
      (fun ⟨_, he', h⟩ ↦ (PolygonDiagonal.cutVertexLift hn i).injective h ▸ he'),
      fun he ↦ Or.inr ⟨e, he, rfl⟩⟩

/-- Membership characterization for `cutVertexEquiv`. -/
@[simp] theorem mem_cutVertexEquiv_iff {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    {T : PolygonTriangulation n} (h : PolygonDiagonal.ear hn i ∈ T.diagonals)
    {e : PolygonDiagonal (n - 1)} :
    e ∈ (cutVertexEquiv hn i ⟨T, h⟩).diagonals ↔
      PolygonDiagonal.cutVertexLift hn i e ∈ T.diagonals := by
  simp [cutVertexEquiv]

/-- Ear-clipping bijection: for any ear diagonal `d`, triangulations containing `d` correspond
bijectively to triangulations of the `(n - 1)`-gon. -/
def cutEarEquiv {n : ℕ} {d : PolygonDiagonal n} (hd : PolygonDiagonal.IsEar d) :
    { T : PolygonTriangulation n // d ∈ T.diagonals } ≃ PolygonTriangulation (n - 1) :=
  let hn : 4 ≤ n := d.four_le
  have hend := PolygonDiagonal.isEar_iff_endpoints.mp hd
  have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt
  let iv : { i : Fin n // d = PolygonDiagonal.ear hn i } :=
    if h1 : d.hi.val = d.lo.val + 2 then
      ⟨⟨d.lo.val + 1, by omega⟩, by
        rw [PolygonDiagonal.ear_of_pos_of_lt hn (by dsimp only; omega) (by dsimp only; omega)]
        ext <;> dsimp only <;> omega⟩
    else if h2 : d.lo.val = 1 ∧ d.hi.val + 1 = n then
      ⟨⟨0, by omega⟩, by rw [PolygonDiagonal.ear_zero]; ext <;> dsimp only <;> omega⟩
    else
      ⟨⟨n - 1, by omega⟩, by
        have h3 : d.lo.val = 0 ∧ d.hi.val + 2 = n := by tauto
        rw [PolygonDiagonal.ear_last]; ext <;> dsimp only <;> omega⟩
  (Equiv.subtypeEquivRight fun T : PolygonTriangulation n ↦
    Iff.of_eq (congrArg (· ∈ T.diagonals) iv.property)).trans (cutVertexEquiv hn iv.val)

/-- Every ear diagonal of a convex `n`-gon belongs to exactly `catalan (n - 3)` triangulations. -/
theorem card_mem_of_isEar {n : ℕ} {d : PolygonDiagonal n} (hd : PolygonDiagonal.IsEar d) :
    Fintype.card { T : PolygonTriangulation n // d ∈ T.diagonals } = catalan (n - 3) := by
  have hn := d.four_le
  rw [Fintype.card_congr (cutEarEquiv hd), card_polygonTriangulation (by omega)]; congr 1

/-- Every triangulation of a convex `n`-gon with `4 ≤ n` contains at least one ear diagonal. -/
theorem exists_ear_mem {n : ℕ} (hn : 4 ≤ n) (T : PolygonTriangulation n) :
    ∃ d ∈ T.diagonals, PolygonDiagonal.IsEar d := by
  have hne : T.diagonals.Nonempty := Finset.card_pos.mp (by rw [T.card_diagonals]; omega)
  obtain ⟨d, hdT, hmin⟩ := T.diagonals.exists_min_image (fun e ↦ e.hi.val - e.lo.val) hne
  refine ⟨d, hdT, ?_⟩
  have hd1 := d.lo_add_one_lt_hi
  by_cases h2 : d.hi.val = d.lo.val + 2
  · exact PolygonDiagonal.isEar_iff_endpoints.mpr (Or.inl h2)
  · exfalso
    let T₁ := (splitDiagonalEquiv d ⟨T, hdT⟩).1
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < T₁.diagonals.card by
      rw [T₁.card_diagonals]; omega)
    have hle := hmin (PolygonDiagonal.liftInner d e) ((mem_splitDiagonalEquiv_fst_iff hdT).mp he)
    have := e.hi.isLt; have := e.not_wrap
    simp only [PolygonDiagonal.liftInner_lo, PolygonDiagonal.liftInner_hi] at hle; omega

/-! ### Diagonal Flips in Triangulations -/

private lemma isNClique_insert_erase_rotateInv_iff {n : ℕ} (T : PolygonTriangulation n)
    {d d' : PolygonDiagonal n} :
    (polygonDiagonalGraph n).IsNClique (n - 3)
        (insert d'.rotateInv (T.rotateInv.diagonals.erase d.rotateInv)) ↔
      (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d)) := by
  have hmap : insert d'.rotateInv (T.rotateInv.diagonals.erase d.rotateInv) =
      (insert d' (T.diagonals.erase d)).map (PolygonDiagonal.rotateEquiv n).symm.toEmbedding := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_erase, mem_rotateInv_iff, Finset.mem_map,
      Equiv.toEmbedding_apply, PolygonDiagonal.rotateEquiv_symm_apply]
    refine ⟨fun hx ↦ hx.elim (· ▸ ⟨d', Or.inl rfl, rfl⟩) (fun ⟨hne, heT⟩ ↦
        ⟨e.rotate, Or.inr ⟨fun h ↦ hne (by rw [← h, PolygonDiagonal.rotateInv_rotate]), heT⟩,
          PolygonDiagonal.rotateInv_rotate e⟩),
      fun ⟨x, hx, heq⟩ ↦ heq ▸ hx.elim (· ▸ Or.inl rfl) (fun ⟨hne, hxT⟩ ↦
        Or.inr ⟨fun h ↦ hne ((PolygonDiagonal.rotateEquiv n).symm.injective h),
          by simpa only [PolygonDiagonal.rotate_rotateInv] using hxT⟩)⟩
  rw [hmap]
  constructor
  · intro ⟨hcl, hcard⟩
    refine ⟨fun x hx y hy hxy ↦ ⟨hxy, fun hc ↦ ?_⟩, by simpa only [Finset.card_map] using hcard⟩
    have hnc := (hcl (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      ((PolygonDiagonal.rotateEquiv n).symm.injective.ne hxy)).2
    exact hnc (PolygonDiagonal.crosses_rotate_iff.mp (by
      simpa only [Equiv.toEmbedding_apply, PolygonDiagonal.rotateEquiv_symm_apply,
        PolygonDiagonal.rotate_rotateInv] using hc))
  · intro ⟨hcl, hcard⟩
    refine ⟨fun x hx y hy hxy ↦ ⟨hxy, fun hc ↦ ?_⟩, by rw [Finset.card_map, hcard]⟩
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply,
      PolygonDiagonal.rotateEquiv_symm_apply] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact (hcl ha hb (fun h ↦ hxy (h ▸ rfl))).2 (by
      have := PolygonDiagonal.crosses_rotate_iff.mpr hc
      simpa only [PolygonDiagonal.rotate_rotateInv] using this)

private lemma existsUnique_flipDiagonal_of_lo_eq_zero {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) (hd0 : d.lo.val = 0) :
    ∃! d' : PolygonDiagonal n,
      d' ≠ d ∧
        (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d)) := by
  have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
  have hn4 := d.four_le
  set b := d.hi.val
  set T₁ := (splitDiagonalEquiv d ⟨T, hd⟩).1
  set T₂ := (splitDiagonalEquiv d ⟨T, hd⟩).2
  have hn₁ : 3 ≤ d.hi.val - d.lo.val + 1 := by omega
  have hn₂ : 3 ≤ n - (d.hi.val - d.lo.val) + 1 := by omega
  set k₁ := (baseTriangleEquiv hn₁ T₁).1; set u := k₁.val + 1; have hk₁ := k₁.isLt
  set k₂ := (baseTriangleEquiv hn₂ T₂.rotateInv).1
  set w := k₂.val + b + 1; have hk₂ := k₂.isLt
  let d' : PolygonDiagonal n := ⟨⟨u, by omega⟩, ⟨w, by omega⟩, by simp; omega, by simp⟩
  have hd'_ne : d' ≠ d := fun h ↦ by
    have := congrArg (·.lo.val) h; dsimp only [d'] at this; omega
  have hd'_cross : d'.Crosses d :=
    PolygonDiagonal.crosses_iff.mpr (Or.inr ⟨by dsimp [d']; omega, by dsimp [d']; omega,
      by dsimp [d']; omega⟩)
  have hd'_notMem : d' ∉ T.diagonals := fun h ↦ T.not_crosses_of_mem h hd hd'_cross
  have hd'_nc : ∀ e ∈ T.diagonals.erase d, ¬ d'.Crosses e := by
    intro e he
    have ⟨hed, heT⟩ := Finset.mem_erase.mp he
    rcases PolygonDiagonal.exists_liftInner_or_liftOuter hed (T.not_crosses_of_mem hd heT) with
      ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · have hns := baseTriangleEquiv_not_spans hn₁ T₁ ((mem_splitDiagonalEquiv_fst_iff hd).mpr heT)
      have := e₁.hi.isLt
      simp only [PolygonDiagonal.crosses_iff, PolygonDiagonal.liftInner_lo,
        PolygonDiagonal.liftInner_hi, d']; omega
    · have he₂ : e₂ ∈ T₂.diagonals := (mem_splitDiagonalEquiv_snd_iff hd).mpr heT
      have he₂' : e₂.rotateInv ∈ T₂.rotateInv.diagonals := by
        simpa only [mem_rotateInv_iff, PolygonDiagonal.rotate_rotateInv] using he₂
      have hns := baseTriangleEquiv_not_spans hn₂ T₂.rotateInv he₂'
      have hlo := rotateInv_lo_val e₂; have hhi := rotateInv_hi_val e₂
      have := e₂.lo_add_one_lt_hi; have := e₂.hi.isLt
      simp only [PolygonDiagonal.crosses_iff, PolygonDiagonal.liftOuter_lo,
        PolygonDiagonal.liftOuter_hi, d']
      split_ifs at hlo hhi ⊢ <;> omega
  have hd'_cl : (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d)) := by
    have hd'_notEr : d' ∉ T.diagonals.erase d := fun h ↦ hd'_notMem (Finset.mem_of_mem_erase h)
    refine ⟨?_, by
      rw [Finset.card_insert_of_notMem hd'_notEr, Finset.card_erase_of_mem hd, T.card_diagonals]
      omega⟩
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hd'_notEr]
    exact ⟨T.isClique.subset (Finset.coe_subset.mpr (Finset.erase_subset d T.diagonals)),
      fun e he ↦ ⟨fun h ↦ hd'_notEr (h ▸ he), hd'_nc e he⟩⟩
  refine ⟨d', ⟨hd'_ne, hd'_cl⟩, fun d'' ⟨hd''_ne, hd''_cl⟩ ↦ ?_⟩
  have hd''_notEr : d'' ∉ T.diagonals.erase d := fun h ↦ by
    have hcard := hd''_cl.card_eq
    rw [Finset.insert_eq_of_mem h, Finset.card_erase_of_mem hd, T.card_diagonals] at hcard; omega
  have hd''_nc : ∀ e ∈ T.diagonals.erase d, ¬ d''.Crosses e := fun e he ↦
    (hd''_cl.isClique (Finset.mem_insert_self d'' _) (Finset.mem_insert_of_mem he)
      (fun h ↦ hd''_notEr (h ▸ he))).2
  have hd''_cross : d''.Crosses d := by
    by_contra hnc
    exact hd''_notEr (Finset.mem_erase.mpr ⟨hd''_ne, T.mem_of_not_crosses fun e heT ↦
      if hed : e = d then hed ▸ hnc else hd''_nc e (Finset.mem_erase.mpr ⟨hed, heT⟩)⟩)
  have hd''_bounds : 0 < d''.lo.val ∧ d''.lo.val < b ∧ b < d''.hi.val := by
    rw [PolygonDiagonal.crosses_iff] at hd''_cross; omega
  have hlo_ge : u ≤ d''.lo.val := by
    by_cases hk1 : 1 ≤ k₁.val
    · have hnc := hd''_nc _ (Finset.mem_erase.mpr ⟨PolygonDiagonal.liftInner_ne_self d _,
        (mem_splitDiagonalEquiv_fst_iff hd).mp (baseTriangleEquiv_left_mem hn₁ T₁ hk1)⟩)
      simp only [PolygonDiagonal.crosses_iff, PolygonDiagonal.liftInner_lo,
        PolygonDiagonal.liftInner_hi] at hnc; omega
    · omega
  have hlo_le : d''.lo.val ≤ u := by
    by_cases hk1 : k₁.val + 3 < d.hi.val - d.lo.val + 1
    · have hnc := hd''_nc _ (Finset.mem_erase.mpr ⟨PolygonDiagonal.liftInner_ne_self d _,
        (mem_splitDiagonalEquiv_fst_iff hd).mp (baseTriangleEquiv_right_mem hn₁ T₁ hk1)⟩)
      simp only [PolygonDiagonal.crosses_iff, PolygonDiagonal.liftInner_lo,
        PolygonDiagonal.liftInner_hi] at hnc; omega
    · omega
  have hhi_ge : w ≤ d''.hi.val := by
    by_cases hk2 : 1 ≤ k₂.val
    · let eL : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1) :=
        ⟨⟨0, by omega⟩, ⟨k₂.val + 1, by omega⟩, by simp; omega, by simp; omega⟩
      have hL' : eL ∈ T₂.rotateInv.diagonals := baseTriangleEquiv_left_mem hn₂ T₂.rotateInv hk2
      have hnc := hd''_nc _ (Finset.mem_erase.mpr
        ⟨PolygonDiagonal.liftOuter_ne_self d eL.rotate,
          (mem_splitDiagonalEquiv_snd_iff hd).mp ((mem_rotateInv_iff).mp hL')⟩)
      simp only [PolygonDiagonal.crosses_iff, PolygonDiagonal.liftOuter_lo,
        PolygonDiagonal.liftOuter_hi, rotate_lo_val, rotate_hi_val] at hnc
      dsimp only [eL] at hnc; split_ifs at hnc <;> omega
    · omega
  have hhi_le : d''.hi.val ≤ w := by
    by_cases hk2 : k₂.val + 3 < n - (d.hi.val - d.lo.val) + 1
    · let eR : PolygonDiagonal (n - (d.hi.val - d.lo.val) + 1) :=
        ⟨⟨k₂.val + 1, by omega⟩, ⟨n - (d.hi.val - d.lo.val) + 1 - 1, by omega⟩,
          by simp; omega, by simp⟩
      have hR' : eR ∈ T₂.rotateInv.diagonals := baseTriangleEquiv_right_mem hn₂ T₂.rotateInv hk2
      have hnc := hd''_nc _ (Finset.mem_erase.mpr
        ⟨PolygonDiagonal.liftOuter_ne_self d eR.rotate,
          (mem_splitDiagonalEquiv_snd_iff hd).mp ((mem_rotateInv_iff).mp hR')⟩)
      simp only [PolygonDiagonal.crosses_iff, PolygonDiagonal.liftOuter_lo,
        PolygonDiagonal.liftOuter_hi, rotate_lo_val, rotate_hi_val] at hnc
      dsimp only [eR] at hnc; split_ifs at hnc <;> omega
    · have := d''.hi.isLt; omega
  ext <;> dsimp only [d'] <;> omega

/-- Existence and uniqueness of the diagonal flip: for any triangulation `T` and any diagonal
`d ∈ T.diagonals`, there is a unique diagonal `d' ≠ d` such that `insert d' (T.diagonals.erase d)`
is again a triangulation (an `(n - 3)`-clique of `polygonDiagonalGraph n`). -/
theorem existsUnique_flipDiagonal {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    ∃! d' : PolygonDiagonal n,
      d' ≠ d ∧
        (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d)) := by
  suffices ∀ (a : ℕ) (T : PolygonTriangulation n) (d : PolygonDiagonal n),
      d.lo.val = a → d ∈ T.diagonals →
      ∃! d' : PolygonDiagonal n,
        d' ≠ d ∧
          (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d)) from
    this d.lo.val T d rfl hd
  intro a
  induction a with
  | zero => intro T d hd0 hdT; exact existsUnique_flipDiagonal_of_lo_eq_zero T hdT hd0
  | succ a ih =>
    intro T d hda hdT
    have hlo' : d.rotateInv.lo.val = a := by rw [rotateInv_lo_val]; split_ifs <;> omega
    have hdT' : d.rotateInv ∈ T.rotateInv.diagonals := by
      simpa only [mem_rotateInv_iff, PolygonDiagonal.rotate_rotateInv] using hdT
    obtain ⟨e', ⟨he'_ne, he'_cl⟩, he'_uniq⟩ := ih T.rotateInv d.rotateInv hlo' hdT'
    refine ⟨e'.rotate, ⟨fun h ↦ he'_ne (by rw [← h, PolygonDiagonal.rotateInv_rotate]),
      (isNClique_insert_erase_rotateInv_iff T).mp (by
        simpa only [PolygonDiagonal.rotateInv_rotate] using he'_cl)⟩,
      fun d'' ⟨hd''_ne, hd''_cl⟩ ↦ ?_⟩
    have hinv : d''.rotateInv = e' :=
      he'_uniq d''.rotateInv
        ⟨fun h ↦ hd''_ne ((PolygonDiagonal.rotateEquiv n).symm.injective h),
          (isNClique_insert_erase_rotateInv_iff T).mpr hd''_cl⟩
    rw [← hinv, PolygonDiagonal.rotate_rotateInv]

/-- Equivalent form of diagonal-flip uniqueness using `d' ∉ T.diagonals` and `IsClique`. -/
theorem existsUnique_flipDiagonal_notMem {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    ∃! d' : PolygonDiagonal n,
      d' ∉ T.diagonals ∧
        (polygonDiagonalGraph n).IsClique
          ((insert d' (T.diagonals.erase d) : Finset _) : Set (PolygonDiagonal n)) := by
  have hiff : ∀ d' : PolygonDiagonal n,
      (d' ∉ T.diagonals ∧
        (polygonDiagonalGraph n).IsClique
          ((insert d' (T.diagonals.erase d) : Finset _) : Set (PolygonDiagonal n))) ↔
      (d' ≠ d ∧
        (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d))) := by
    intro d'; have hn4 := d.four_le
    refine ⟨fun ⟨hnot, hcl⟩ ↦ ⟨fun h ↦ hnot (h ▸ hd), hcl, by
        rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hd, T.card_diagonals]; omega⟩,
      fun ⟨hne, hcl, hcard⟩ ↦ ⟨fun hmem ↦ by
        rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hne, hmem⟩),
          Finset.card_erase_of_mem hd, T.card_diagonals] at hcard; omega, hcl⟩⟩
  obtain ⟨d', hd', huniq⟩ := existsUnique_flipDiagonal T hd
  exact ⟨d', (hiff d').mpr hd', fun e he ↦ huniq e ((hiff e).mp he)⟩

/-- The unique flip diagonal replacing `d ∈ T.diagonals` inside its enclosing quadrilateral. -/
noncomputable def flipDiagonal {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) : PolygonDiagonal n :=
  Classical.choose (existsUnique_flipDiagonal T hd).exists

/-- Definitional equation for `PolygonTriangulation.flipDiagonal`. -/
lemma flipDiagonal_def {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    T.flipDiagonal hd = Classical.choose (existsUnique_flipDiagonal T hd).exists := by rfl

/-- The flip diagonal is distinct from the diagonal being flipped. -/
theorem flipDiagonal_ne {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) : T.flipDiagonal hd ≠ d :=
  (Classical.choose_spec (existsUnique_flipDiagonal T hd).exists).1

/-- Inserting `T.flipDiagonal hd` into `T.diagonals.erase d` produces an `(n - 3)`-clique. -/
theorem flipDiagonal_isNClique {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    (polygonDiagonalGraph n).IsNClique (n - 3)
      (insert (T.flipDiagonal hd) (T.diagonals.erase d)) :=
  (Classical.choose_spec (existsUnique_flipDiagonal T hd).exists).2

/-- Uniqueness characterization of `flipDiagonal` via `IsNClique`. -/
theorem flipDiagonal_eq_of_isNClique {n : ℕ} (T : PolygonTriangulation n)
    {d d' : PolygonDiagonal n} (hd : d ∈ T.diagonals) (hne : d' ≠ d)
    (hcl : (polygonDiagonalGraph n).IsNClique (n - 3) (insert d' (T.diagonals.erase d))) :
    d' = T.flipDiagonal hd :=
  (existsUnique_flipDiagonal T hd).unique ⟨hne, hcl⟩
    ⟨T.flipDiagonal_ne hd, T.flipDiagonal_isNClique hd⟩

/-- The flip diagonal does not belong to the original triangulation `T`. -/
theorem flipDiagonal_notMem {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    T.flipDiagonal hd ∉ T.diagonals := by
  intro hmem
  have hcard := (T.flipDiagonal_isNClique hd).card_eq
  rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨T.flipDiagonal_ne hd, hmem⟩),
    Finset.card_erase_of_mem hd, T.card_diagonals] at hcard
  have := d.four_le; omega

/-- Uniqueness characterization of `flipDiagonal` via `d' ∉ T.diagonals` and `IsClique`. -/
theorem flipDiagonal_eq_of_notMem {n : ℕ} (T : PolygonTriangulation n)
    {d d' : PolygonDiagonal n} (hd : d ∈ T.diagonals) (hnot : d' ∉ T.diagonals)
    (hcl : (polygonDiagonalGraph n).IsClique
      ((insert d' (T.diagonals.erase d) : Finset _) : Set (PolygonDiagonal n))) :
    d' = T.flipDiagonal hd := by
  refine T.flipDiagonal_eq_of_isNClique hd (fun h ↦ hnot (h ▸ hd)) ⟨hcl, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hd, T.card_diagonals]
  have := d.four_le; omega

/-- The flip diagonal strictly crosses the original diagonal `d`. -/
theorem flipDiagonal_crosses {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) : (T.flipDiagonal hd).Crosses d := by
  by_contra hnc
  refine T.flipDiagonal_notMem hd (T.mem_of_not_crosses fun e heT ↦ ?_)
  by_cases hed : e = d
  · exact hed ▸ hnc
  · exact ((T.flipDiagonal_isNClique hd).isClique (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hed, heT⟩))
      (fun h ↦ T.flipDiagonal_notMem hd (h ▸ heT))).2

/-- The triangulation obtained from `T` by flipping the diagonal `d ∈ T.diagonals`. -/
noncomputable def flip {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) : PolygonTriangulation n where
  diagonals := insert (T.flipDiagonal hd) (T.diagonals.erase d)
  isNClique := T.flipDiagonal_isNClique hd

/-- Definitional equation for `PolygonTriangulation.flip`. -/
lemma flip_def {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    T.flip hd =
      ⟨insert (T.flipDiagonal hd) (T.diagonals.erase d),
        T.flipDiagonal_isNClique hd⟩ := by rfl

/-- Explicit diagonal set of a flipped triangulation. -/
@[simp] theorem flip_diagonals {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    (T.flip hd).diagonals = insert (T.flipDiagonal hd) (T.diagonals.erase d) := by rfl

/-- The flip diagonal belongs to the flipped triangulation. -/
theorem flipDiagonal_mem_flip {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    T.flipDiagonal hd ∈ (T.flip hd).diagonals := Finset.mem_insert_self _ _

/-- The original diagonal does not belong to the flipped triangulation. -/
theorem notMem_flip {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) : d ∉ (T.flip hd).diagonals := by
  simp only [flip_diagonals, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
  exact ⟨(T.flipDiagonal_ne hd).symm, fun h ↦ (h rfl).elim⟩

/-- Erasing the new diagonal from `T.flip hd` recovers `T.diagonals.erase d`. -/
theorem flip_erase_flipDiagonal {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    (T.flip hd).diagonals.erase (T.flipDiagonal hd) = T.diagonals.erase d :=
  Finset.erase_insert (fun h ↦ T.flipDiagonal_notMem hd (Finset.mem_of_mem_erase h))

/-- Flipping back the new diagonal in `T.flip hd` recovers the original diagonal `d`. -/
@[simp] theorem flipDiagonal_flip {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    (T.flip hd).flipDiagonal (T.flipDiagonal_mem_flip hd) = d := by
  symm
  refine (T.flip hd).flipDiagonal_eq_of_isNClique (T.flipDiagonal_mem_flip hd)
    (T.flipDiagonal_ne hd).symm ?_
  rw [T.flip_erase_flipDiagonal hd, Finset.insert_erase hd]; exact T.isNClique

/-- Diagonal flipping is an involution: flipping `d` and then flipping `T.flipDiagonal hd`
recovers `T`. -/
@[simp] theorem flip_flip {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    (T.flip hd).flip (T.flipDiagonal_mem_flip hd) = T := by
  ext e; rw [flip_diagonals, flipDiagonal_flip, flip_erase_flipDiagonal, Finset.insert_erase hd]

/-- Among diagonals of `T.flip hd`, the flip diagonal is the unique one crossing `d`. -/
theorem crosses_of_mem_flip_iff {n : ℕ} (T : PolygonTriangulation n)
    {d e : PolygonDiagonal n} (hd : d ∈ T.diagonals) (he : e ∈ (T.flip hd).diagonals) :
    e.Crosses d ↔ e = T.flipDiagonal hd := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ T.flipDiagonal_crosses hd⟩
  rw [flip_diagonals, Finset.mem_insert] at he
  exact he.elim id fun her ↦ (T.not_crosses_of_mem (Finset.mem_of_mem_erase her) hd hc).elim

/-- Among diagonals of `T`, `d` is the unique one crossing `T.flipDiagonal hd`. -/
theorem crosses_flipDiagonal_of_mem_iff {n : ℕ} (T : PolygonTriangulation n)
    {d e : PolygonDiagonal n} (hd : d ∈ T.diagonals) (he : e ∈ T.diagonals) :
    e.Crosses (T.flipDiagonal hd) ↔ e = d := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ (T.flipDiagonal_crosses hd).symm⟩
  by_contra hed
  exact ((T.flipDiagonal_isNClique hd).isClique
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hed, he⟩)) (Finset.mem_insert_self _ _)
    (fun h ↦ T.flipDiagonal_notMem hd (h ▸ he))).2 hc

/-- Any triangulation `T' ≠ T` containing `T.diagonals.erase d` must be `T.flip hd`. -/
theorem eq_flip_of_erase_subset_ne {n : ℕ} (T : PolygonTriangulation n)
    {d : PolygonDiagonal n} (hd : d ∈ T.diagonals)
    {T' : PolygonTriangulation n} (hsub : T.diagonals.erase d ⊆ T'.diagonals) (hne : T' ≠ T) :
    T' = T.flip hd := by
  have hd_not : d ∉ T'.diagonals := fun hd' ↦ hne (PolygonTriangulation.ext
    (Finset.eq_of_subset_of_card_le
      (fun e he ↦ if hed : e = d then hed ▸ hd' else hsub (Finset.mem_erase.mpr ⟨hed, he⟩))
      (by rw [T.card_diagonals, T'.card_diagonals])).symm)
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp (show (T'.diagonals \ T.diagonals.erase d).card = 1
    by rw [Finset.card_sdiff_of_subset hsub, T'.card_diagonals, Finset.card_erase_of_mem hd,
      T.card_diagonals]; have := d.four_le; omega)
  have ⟨hd'_T', _⟩ := Finset.mem_sdiff.mp (show d' ∈ T'.diagonals \ T.diagonals.erase d by
    rw [hd'_eq]; simp)
  have hT'_eq : T'.diagonals = insert d' (T.diagonals.erase d) := by
    ext e; simp only [Finset.mem_insert]
    refine ⟨fun heT' ↦ if her : e ∈ T.diagonals.erase d then Or.inr her
        else Or.inl (Finset.mem_singleton.mp (hd'_eq ▸ Finset.mem_sdiff.mpr ⟨heT', her⟩)),
      fun hx ↦ hx.elim (· ▸ hd'_T') (fun her ↦ hsub her)⟩
  have hd'_eq_flip : d' = T.flipDiagonal hd :=
    T.flipDiagonal_eq_of_isNClique hd (fun h ↦ hd_not (h ▸ hd'_T')) (hT'_eq ▸ T'.isNClique)
  exact PolygonTriangulation.ext (by rw [hT'_eq, hd'_eq_flip, flip_diagonals])

end PolygonTriangulation

/-! ### Chords from a Single Vertex and Fan Triangulations -/

namespace PolygonDiagonal

/-- The set of all diagonals of a convex `n`-gon incident to a fixed vertex `v`. -/
def chordsFromVertex (n : ℕ) (v : Fin n) : Finset (PolygonDiagonal n) :=
  Finset.univ.filter fun d : PolygonDiagonal n ↦ d.lo = v ∨ d.hi = v

/-- Definitional equation for `PolygonDiagonal.chordsFromVertex`. -/
lemma chordsFromVertex_def (n : ℕ) (v : Fin n) :
    chordsFromVertex n v =
      Finset.univ.filter (fun d : PolygonDiagonal n ↦ d.lo = v ∨ d.hi = v) := by rfl

/-- Membership in `chordsFromVertex n v`: `d` belongs to it iff `v` is one of its endpoints. -/
@[simp] theorem mem_chordsFromVertex {n : ℕ} {v : Fin n} {d : PolygonDiagonal n} :
    d ∈ chordsFromVertex n v ↔ d.lo = v ∨ d.hi = v := by
  simp [chordsFromVertex_def]

/-- All chords radiating from a single vertex `v` are pairwise non-crossing. -/
theorem isClique_chordsFromVertex (n : ℕ) (v : Fin n) :
    (polygonDiagonalGraph n).IsClique
      ((chordsFromVertex n v : Finset _) : Set (PolygonDiagonal n)) := by
  intro d₁ hd₁ d₂ hd₂ hne
  simp only [Finset.mem_coe, mem_chordsFromVertex, Fin.ext_iff] at hd₁ hd₂
  exact ⟨hne, by rw [_root_.PolygonDiagonal.crosses_iff]; omega⟩

private lemma add_mod_eq_ite {n a : ℕ} (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Exactly `n - 3` diagonals of a convex `n`-gon are incident to any vertex `v`. -/
theorem card_chordsFromVertex (n : ℕ) (v : Fin n) :
    (chordsFromVertex n v).card = n - 3 := by
  by_cases hn4 : n < 4
  · have := _root_.PolygonDiagonal.isEmpty_of_lt_four hn4
    rw [Finset.eq_empty_of_isEmpty (chordsFromVertex n v), Finset.card_empty]; omega
  · push Not at hn4
    have hv := v.isLt
    let mkChord (k : Fin (n - 3)) : PolygonDiagonal n :=
      let w : Fin n := ⟨(v.val + k.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      have hk := k.isLt
      have hw : w.val = if v.val + k.val + 2 < n then v.val + k.val + 2
          else v.val + k.val + 2 - n := add_mod_eq_ite (by omega)
      _root_.PolygonDiagonal.ofPair v w
        (by split_ifs at hw <;> omega) (by split_ifs at hw <;> omega)
    have hbij : chordsFromVertex n v = Finset.univ.image mkChord := by
      ext d
      simp only [mem_chordsFromVertex, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hinc
        have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
        let wval := if d.lo = v then d.hi.val else d.lo.val
        have hw_other : (d.lo = v ∧ wval = d.hi.val) ∨ (d.hi = v ∧ wval = d.lo.val) := by
          rcases hinc with rfl | rfl
          · exact Or.inl ⟨rfl, by simp [wval]⟩
          · exact Or.inr ⟨rfl, by simp [wval, d.lo_ne_hi]⟩
        let kval := if v.val < wval then wval - v.val - 2 else wval + n - v.val - 2
        have hklt : kval < n - 3 := by
          rcases hw_other with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> dsimp only [kval] <;> split_ifs <;> omega
        refine ⟨⟨kval, hklt⟩, ?_⟩
        have hmod : (v.val + kval + 2) % n = wval := by
          rw [add_mod_eq_ite (by omega)]
          rcases hw_other with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> dsimp only [kval] <;> split_ifs <;> omega
        dsimp only [mkChord]
        rcases hw_other with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
        · have hlt : d.lo.val + 1 <
              (⟨(d.lo.val + kval + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val := by
            dsimp only; omega
          ext <;> simp only [_root_.PolygonDiagonal.ofPair_lo_of_lt _ _ _ _ hlt,
            _root_.PolygonDiagonal.ofPair_hi_of_lt _ _ _ _ hlt]
          omega
        · have hgt : (⟨(d.hi.val + kval + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val + 1 <
              d.hi.val := by
            dsimp only; omega
          ext <;> simp only [_root_.PolygonDiagonal.ofPair_lo_of_gt _ _ _ _ hgt,
            _root_.PolygonDiagonal.ofPair_hi_of_gt _ _ _ _ hgt]
          omega
      · rintro ⟨k, rfl⟩
        have hk := k.isLt; have hm := add_mod_eq_ite (n := n) (a := v.val + k.val + 2) (by omega)
        dsimp only [mkChord]
        by_cases hlt : v.val + 1 < (⟨(v.val + k.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val
        · exact Or.inl (_root_.PolygonDiagonal.ofPair_lo_of_lt _ _ _ _ hlt)
        · exact Or.inr (_root_.PolygonDiagonal.ofPair_hi_of_gt _ _ _ _
            (by dsimp only at hlt ⊢; split_ifs at hm <;> omega))
    have hinj : Function.Injective mkChord := by
      intro k₁ k₂ h
      have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
      have hlo := congrArg (·.lo.val) h; have hhi := congrArg (·.hi.val) h
      have hm₁ := add_mod_eq_ite (n := n) (a := v.val + k₁.val + 2) (by omega)
      have hm₂ := add_mod_eq_ite (n := n) (a := v.val + k₂.val + 2) (by omega)
      let w₁ : Fin n := ⟨(v.val + k₁.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      let w₂ : Fin n := ⟨(v.val + k₂.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      dsimp only [mkChord] at hlo hhi
      by_cases h1 : v.val + 1 < w₁.val <;> by_cases h2 : v.val + 1 < w₂.val
      · rw [_root_.PolygonDiagonal.ofPair_hi_of_lt _ _ _ _ h1,
          _root_.PolygonDiagonal.ofPair_hi_of_lt _ _ _ _ h2] at hhi
        dsimp only [w₁, w₂] at h1 h2 hhi; ext; split_ifs at hm₁ hm₂ <;> omega
      · have h2' : w₂.val + 1 < v.val := by dsimp only [w₂] at h2 ⊢; split_ifs at hm₂ <;> omega
        rw [_root_.PolygonDiagonal.ofPair_lo_of_lt _ _ _ _ h1,
          _root_.PolygonDiagonal.ofPair_lo_of_gt _ _ _ _ h2'] at hlo
        dsimp only [w₁, w₂] at h1 h2' hlo; split_ifs at hm₁ hm₂ <;> omega
      · have h1' : w₁.val + 1 < v.val := by dsimp only [w₁] at h1 ⊢; split_ifs at hm₁ <;> omega
        rw [_root_.PolygonDiagonal.ofPair_lo_of_gt _ _ _ _ h1',
          _root_.PolygonDiagonal.ofPair_lo_of_lt _ _ _ _ h2] at hlo
        dsimp only [w₁, w₂] at h1' h2 hlo; split_ifs at hm₁ hm₂ <;> omega
      · have h1' : w₁.val + 1 < v.val := by dsimp only [w₁] at h1 ⊢; split_ifs at hm₁ <;> omega
        have h2' : w₂.val + 1 < v.val := by dsimp only [w₂] at h2 ⊢; split_ifs at hm₂ <;> omega
        rw [_root_.PolygonDiagonal.ofPair_lo_of_gt _ _ _ _ h1',
          _root_.PolygonDiagonal.ofPair_lo_of_gt _ _ _ _ h2'] at hlo
        dsimp only [w₁, w₂] at h1' h2' hlo; ext; split_ifs at hm₁ hm₂ <;> omega
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end PolygonDiagonal

namespace PolygonTriangulation

/-- The fan triangulation of a convex `n`-gon radiating from vertex `v`. -/
def fan (n : ℕ) (v : Fin n) : PolygonTriangulation n where
  diagonals := PolygonDiagonal.chordsFromVertex n v
  isNClique := ⟨PolygonDiagonal.isClique_chordsFromVertex n v,
    PolygonDiagonal.card_chordsFromVertex n v⟩

/-- Definitional equation for `PolygonTriangulation.fan`. -/
lemma fan_def (n : ℕ) (v : Fin n) :
    fan n v = ⟨PolygonDiagonal.chordsFromVertex n v,
      ⟨PolygonDiagonal.isClique_chordsFromVertex n v,
        PolygonDiagonal.card_chordsFromVertex n v⟩⟩ := by rfl

/-- The diagonal set of `fan n v` is `PolygonDiagonal.chordsFromVertex n v`. -/
@[simp] theorem fan_diagonals (n : ℕ) (v : Fin n) :
    (fan n v).diagonals = PolygonDiagonal.chordsFromVertex n v := by rfl

/-! ### Explicit Quadrilateral Flip Witness (`n = 4`) -/

/-- Explicit flip diagonal witness on a quadrilateral (`n = 4`): flipping `(0, 2)` in `fan 4 0`
yields `(1, 3)`. -/
theorem flipDiagonal_fan_four :
    let d₀ : PolygonDiagonal 4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide⟩
    let d₁ : PolygonDiagonal 4 := ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, by decide⟩
    (fan 4 ⟨0, by omega⟩).flipDiagonal (d := d₀)
      (by rw [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex]; exact Or.inl rfl) = d₁ := by
  intro d₀ d₁
  symm
  refine (fan 4 ⟨0, by omega⟩).flipDiagonal_eq_of_isNClique
    (by rw [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex]; exact Or.inl rfl) (by decide) ?_
  have her : (fan 4 ⟨0, by omega⟩).diagonals.erase d₀ = ∅ := by
    ext e
    simp only [fan_diagonals, Finset.mem_erase, PolygonDiagonal.mem_chordsFromVertex,
      Finset.notMem_empty, iff_false, not_and, not_or]
    intro hne
    have he1 := e.lo_add_one_lt_hi; have := e.hi.isLt; have he3 := e.not_wrap
    refine ⟨fun hlo ↦ hne (by have := congrArg Fin.val hlo; ext <;> dsimp only [d₀] at * <;> omega),
      fun hhi ↦ by have := congrArg Fin.val hhi; dsimp only at this; omega⟩
  rw [her]; exact ⟨by simp, by simp⟩

/-- Explicit flip witness on a quadrilateral (`n = 4`): flipping `(0, 2)` in `fan 4 0` produces
`fan 4 1`, and the two triangulations are distinct. -/
theorem flip_fan_four :
    let d₀ : PolygonDiagonal 4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, by decide⟩
    (fan 4 ⟨0, by omega⟩).flip (d := d₀)
        (by rw [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex]; exact Or.inl rfl) =
      fan 4 ⟨1, by omega⟩ ∧
      fan 4 ⟨0, by omega⟩ ≠ fan 4 ⟨1, by omega⟩ := by
  intro d₀
  let d₁ : PolygonDiagonal 4 := ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, by decide⟩
  have hd0 : d₀ ∈ (fan 4 ⟨0, by omega⟩).diagonals := by
    rw [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex]; exact Or.inl rfl
  have hflip : (fan 4 ⟨0, by omega⟩).flip hd0 = fan 4 ⟨1, by omega⟩ := by
    ext e
    rw [flip_diagonals, flipDiagonal_fan_four]
    simp only [fan_diagonals, Finset.mem_insert, Finset.mem_erase,
      PolygonDiagonal.mem_chordsFromVertex]
    have he1 := e.lo_add_one_lt_hi; have he2 := e.hi.isLt; have he3 := e.not_wrap
    constructor
    · rintro (rfl | ⟨hne, hlo | hhi⟩)
      · exact Or.inl rfl
      · exfalso; apply hne
        have := congrArg Fin.val hlo; ext <;> dsimp only [d₀] at * <;> omega
      · have := congrArg Fin.val hhi; dsimp only at this; omega
    · rintro (hlo | hhi)
      · left; have := congrArg Fin.val hlo; ext <;> dsimp only [d₁] at * <;> omega
      · have := congrArg Fin.val hhi; dsimp only at this; omega
  refine ⟨hflip, fun h ↦ ?_⟩
  have hmem : d₀ ∈ (fan 4 ⟨1, by omega⟩).diagonals := h ▸ hd0
  simp only [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex, Fin.ext_iff, d₀] at hmem; omega

end PolygonTriangulation

end

end PaperLib
