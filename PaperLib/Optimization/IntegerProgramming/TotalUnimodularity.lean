module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Totally Unimodular Matrices and Hoffman–Kruskal Integrality

This module extends Mathlib's `Matrix.IsTotallyUnimodular` with algebraic closure operations and
proves the Hoffman–Kruskal extreme-point integrality theorem together with integer-hull exactness
for bounded totally unimodular polyhedra:

- **Closure properties of totally unimodular matrices**: row and column sign scalings, matrix
  negation `-A`, zero and identity matrices, row duplication `fromRows A A`, two-sided row
  stacking `fromRows A (-A)`, negative identity row extension `fromRows A (-1)`, signed unit-row
  extension, and full two-sided box-and-row stacking
  `fromRows (fromRows A (-A)) (fromRows 1 (-1))` over any commutative ring.
- **Extreme-point generation of bounded half-space polyhedra**: finiteness of
  `Set.extremePoints ℝ (A.halfspacePolyhedron b)` when `[Finite m] [Fintype n]` and the
  Minkowski–Krein–Milman identity
  `convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b)) = A.halfspacePolyhedron b`
  for bounded half-space polyhedra.
- **Hoffman–Kruskal theorem**: for a totally unimodular integer matrix `A : Matrix m n ℤ` and
  integer vector `b : m → ℤ`, every extreme point of
  `(A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))` belongs to `intPoints n`,
  and similarly for two-sided box and row-bounded polyhedra
  `{x | ℓ ≤ x ∧ x ≤ u ∧ b₁ ≤ A *ᵥ x ∧ A *ᵥ x ≤ b₂}`.
- **Integer-hull exactness and sharpness**: when a totally unimodular integer half-space polyhedron
  `P` is bounded (in particular for any two-sided box-and-row system), `integerHull P = P`;
  dropping total unimodularity on `Fin 2 → ℝ` for `[2I; -I] x ≤ (1, 0)` yields the fractional
  extreme point `(1/2, 1/2) ∉ intPoints (Fin 2)` and strict inclusion `integerHull P ≠ P`.

## Main declarations

- `Matrix.IsTotallyUnimodular.mul_row_sign`, `Matrix.IsTotallyUnimodular.mul_col_sign`,
  `Matrix.IsTotallyUnimodular.neg`, `Matrix.neg_isTotallyUnimodular_iff`: sign-scaling and negation
  invariance of `Matrix.IsTotallyUnimodular`.
- `Matrix.fromRows_self_isTotallyUnimodular_iff`,
  `Matrix.fromRows_neg_self_isTotallyUnimodular_iff`,
  `Matrix.fromRows_neg_one_isTotallyUnimodular_iff`,
  `Matrix.fromRows_twoSided_isTotallyUnimodular_iff`: row-duplication, negated-copy, negative
  identity, and four-block two-sided stacking characterizations for `Matrix.IsTotallyUnimodular`.
- `Matrix.finite_extremePoints_halfspacePolyhedron`,
  `Matrix.convexHull_extremePoints_halfspacePolyhedron`: finiteness of extreme points of finite-row
  half-space polyhedra and `convexHull` recovery under boundedness.
- `Matrix.IsTotallyUnimodular.extremePoints_halfspacePolyhedron_subset_intPoints`,
  `Matrix.IsTotallyUnimodular.extremePoints_box_inter_subset_intPoints`: Hoffman–Kruskal
  integrality of extreme points for half-space and two-sided box-and-row polyhedra.
- `Matrix.IsTotallyUnimodular.integerHull_halfspacePolyhedron_eq`,
  `Matrix.IsTotallyUnimodular.integerHull_box_inter_eq`: equality `integerHull P = P` for bounded
  totally unimodular polyhedra and two-sided box-constrained systems.

## References

* Richard A. Brualdi, Geir Dahl, *Sign-restricted matrices of $0$'s, $1$'s, and $-1$'s*,
  arXiv:2101.04150 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Closure properties of totally unimodular matrices -/

namespace Matrix

section Closure

variable {m n R : Type*} [CommRing R]

/-- Scaling each row `i` of a totally unimodular matrix by a sign `(s i : R)` in `{-1, 0, 1}`
preserves total unimodularity. -/
theorem IsTotallyUnimodular.mul_row_sign {A : Matrix m n R} (hA : A.IsTotallyUnimodular)
    (s : m → SignType) :
    (of fun i j ↦ (s i : R) * A i j).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  have hsub : (of fun i j ↦ (s i : R) * A i j).submatrix f g =
      of fun p q ↦ (s (f p) : R) * A.submatrix f g p q := by
    ext p q
    rfl
  rw [hsub, det_mul_column]
  change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
  exact mul_mem (prod_mem fun p _ ↦ ⟨s (f p), rfl⟩) (hA k f g)

/-- Scaling each column `j` of a totally unimodular matrix by a sign `(s j : R)` in `{-1, 0, 1}`
preserves total unimodularity. -/
theorem IsTotallyUnimodular.mul_col_sign {A : Matrix m n R} (hA : A.IsTotallyUnimodular)
    (s : n → SignType) :
    (of fun i j ↦ A i j * (s j : R)).IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  have htr : (of fun i j ↦ A i j * (s j : R))ᵀ = of fun j i ↦ (s j : R) * Aᵀ j i := by
    ext j i
    simp [mul_comm]
  rw [htr]
  exact hA.transpose.mul_row_sign s

/-- Negating a totally unimodular matrix preserves total unimodularity. -/
theorem IsTotallyUnimodular.neg {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (-A).IsTotallyUnimodular := by
  have heq : -A = of fun i j ↦ ((-1 : SignType) : R) * A i j := by
    ext i j
    simp
  rw [heq]
  exact hA.mul_row_sign (fun _ ↦ -1)

/-- `-A` is totally unimodular if and only if `A` is totally unimodular. -/
@[simp]
theorem neg_isTotallyUnimodular_iff (A : Matrix m n R) :
    (-A).IsTotallyUnimodular ↔ A.IsTotallyUnimodular :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsTotallyUnimodular.neg⟩

/-- The zero matrix of any size over a commutative ring is totally unimodular. -/
@[simp]
theorem zero_isTotallyUnimodular :
    (0 : Matrix m n R).IsTotallyUnimodular := by
  have h0 : (fromRows (0 : Matrix Empty n R) (replicateRow m (0 : n → R))).IsTotallyUnimodular :=
    (fromRows_replicateRow0_isTotallyUnimodular_iff (0 : Matrix Empty n R)).mpr
      (emptyRows_isTotallyUnimodular _)
  exact h0.submatrix Sum.inr id

/-- The identity matrix over any commutative ring is totally unimodular. -/
@[simp]
theorem one_isTotallyUnimodular [DecidableEq n] :
    (1 : Matrix n n R).IsTotallyUnimodular := by
  have h1 : (fromRows (0 : Matrix Empty n R) (1 : Matrix n n R)).IsTotallyUnimodular :=
    (emptyRows_isTotallyUnimodular (0 : Matrix Empty n R)).fromRows_one
  exact h1.submatrix Sum.inr id

/-- Stacking a totally unimodular matrix vertically with itself preserves total unimodularity. -/
theorem IsTotallyUnimodular.fromRows_self {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (fromRows A A).IsTotallyUnimodular := by
  have heq : fromRows A A = A.submatrix (Sum.elim id id) id := by
    ext i j
    cases i <;> rfl
  rw [heq]
  exact hA.submatrix (Sum.elim id id) id

/-- `fromRows A A` is totally unimodular if and only if `A` is totally unimodular. -/
theorem fromRows_self_isTotallyUnimodular_iff (A : Matrix m n R) :
    (fromRows A A).IsTotallyUnimodular ↔ A.IsTotallyUnimodular :=
  ⟨fun h ↦ h.submatrix Sum.inl id, IsTotallyUnimodular.fromRows_self⟩

/-- Stacking a totally unimodular matrix vertically above its negation preserves total
unimodularity. -/
theorem IsTotallyUnimodular.fromRows_neg_self {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (fromRows A (-A)).IsTotallyUnimodular := by
  let s : m ⊕ m → SignType := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have heq : fromRows A (-A) = of fun i j ↦ (s i : R) * fromRows A A i j := by
    ext i j
    cases i <;> simp [s]
  rw [heq]
  exact hA.fromRows_self.mul_row_sign s

/-- `fromRows A (-A)` is totally unimodular if and only if `A` is totally unimodular. -/
theorem fromRows_neg_self_isTotallyUnimodular_iff (A : Matrix m n R) :
    (fromRows A (-A)).IsTotallyUnimodular ↔ A.IsTotallyUnimodular :=
  ⟨fun h ↦ h.submatrix Sum.inl id, IsTotallyUnimodular.fromRows_neg_self⟩

/-- Appending the negated identity matrix `-(1 : Matrix n n R)` below `A` preserves and reflects
total unimodularity. -/
theorem fromRows_neg_one_isTotallyUnimodular_iff [DecidableEq n] (A : Matrix m n R) :
    (fromRows A (-(1 : Matrix n n R))).IsTotallyUnimodular ↔ A.IsTotallyUnimodular :=
  fromRows_isTotallyUnimodular_iff_rows fun _ i ↦
    ⟨i, -1, funext fun j ↦ by by_cases hij : i = j <;> simp [hij]⟩

/-- Appending the negated identity matrix `-(1 : Matrix n n R)` below a totally unimodular matrix
preserves total unimodularity. -/
theorem IsTotallyUnimodular.fromRows_neg_one [DecidableEq n] {A : Matrix m n R}
    (hA : A.IsTotallyUnimodular) :
    (fromRows A (-(1 : Matrix n n R))).IsTotallyUnimodular :=
  (fromRows_neg_one_isTotallyUnimodular_iff A).mpr hA

/-- Appending a single signed coordinate row `Pi.single j (s : R)` below a totally unimodular
matrix preserves total unimodularity. -/
theorem IsTotallyUnimodular.fromRows_single_sign [DecidableEq n] {A : Matrix m n R}
    (hA : A.IsTotallyUnimodular) (j : n) (s : SignType) :
    (fromRows A (replicateRow Unit (Pi.single j (s : R)))).IsTotallyUnimodular :=
  hA.fromRows_unitlike fun _ _ ↦ ⟨j, s, rfl⟩

/-- The four-block two-sided constraint matrix stacking `A`, `-A`, `1`, and `-1` is totally
unimodular if and only if `A` is totally unimodular. -/
theorem fromRows_twoSided_isTotallyUnimodular_iff [DecidableEq n] (A : Matrix m n R) :
    (fromRows (fromRows A (-A))
      (fromRows (1 : Matrix n n R) (-(1 : Matrix n n R)))).IsTotallyUnimodular ↔
      A.IsTotallyUnimodular := by
  have hunit : (fromRows (fromRows A (-A))
      (fromRows (1 : Matrix n n R) (-(1 : Matrix n n R)))).IsTotallyUnimodular ↔
      (fromRows A (-A)).IsTotallyUnimodular :=
    fromRows_isTotallyUnimodular_iff_rows fun _ i ↦ by
      cases i with
      | inl k =>
        exact ⟨k, 1, funext fun j ↦ by by_cases hkj : k = j <;> simp [hkj]⟩
      | inr k =>
        exact ⟨k, -1, funext fun j ↦ by by_cases hkj : k = j <;> simp [hkj]⟩
  exact hunit.trans (fromRows_neg_self_isTotallyUnimodular_iff A)

/-- Stacking `A`, `-A`, `1`, and `-1` for a totally unimodular matrix `A` yields a totally
unimodular matrix. -/
theorem IsTotallyUnimodular.fromRows_twoSided [DecidableEq n] {A : Matrix m n R}
    (hA : A.IsTotallyUnimodular) :
    (fromRows (fromRows A (-A))
      (fromRows (1 : Matrix n n R) (-(1 : Matrix n n R)))).IsTotallyUnimodular :=
  (fromRows_twoSided_isTotallyUnimodular_iff A).mpr hA

end Closure

/-! ### Extreme-point finiteness, Hoffman–Kruskal integrality, and integer-hull exactness -/

section HoffmanKruskal

/-- Every finite-row real half-space polyhedron `A.halfspacePolyhedron b` in `n → ℝ` has finitely
many extreme points, since each extreme point is uniquely determined by its set of active rows. -/
theorem finite_extremePoints_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Finite := by
  let act : Set.extremePoints ℝ (A.halfspacePolyhedron b) → Set m :=
    fun x ↦ {i : m | (A *ᵥ x.val) i = b i}
  have hinj : Function.Injective act := by
    intro x y hxy
    obtain ⟨-, hx_ker⟩ := mem_extremePoints_halfspacePolyhedron_iff.mp x.property
    refine Subtype.ext (sub_eq_zero.mp (hx_ker (x.val - y.val) fun i hi ↦ ?_))
    have hyi : (A *ᵥ y.val) i = b i := by
      have hmem : i ∈ act x := hi
      rwa [hxy] at hmem
    rw [mulVec_sub, Pi.sub_apply, hi, hyi, sub_self]
  have : Finite (Set.extremePoints ℝ (A.halfspacePolyhedron b)) := Finite.of_injective act hinj
  exact Set.toFinite _

/-- Every bounded finite-row real half-space polyhedron `A.halfspacePolyhedron b` in `n → ℝ`
equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b)) = A.halfspacePolyhedron b := by
  have hcomp : IsCompact (A.halfspacePolyhedron b) :=
    Metric.isCompact_of_isClosed_isBounded (A.isClosed_halfspacePolyhedron b) hbdd
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b))) :=
    (A.finite_extremePoints_halfspacePolyhedron b).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints hcomp (A.convex_halfspacePolyhedron b)

/-- **Hoffman–Kruskal extreme-point integrality theorem.** If `A : Matrix m n ℤ` is totally
unimodular over finite index types `m` and `n`, then for every integer vector `b : m → ℤ`, every
extreme point of `{x : n → ℝ | A *ᵥ x ≤ b}` belongs to `intPoints n`. -/
theorem IsTotallyUnimodular.extremePoints_halfspacePolyhedron_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ) :
    Set.extremePoints ℝ ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) ⊆
      intPoints n := by
  intro x hx
  classical
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let b_ℝ : m → ℝ := fun i ↦ (b i : ℝ)
  obtain ⟨-, hker⟩ := mem_extremePoints_halfspacePolyhedron_iff.mp hx
  let I := {i : m // (A_ℝ *ᵥ x) i = b_ℝ i}
  let v : I → (n → ℝ) := fun i ↦ A_ℝ i.val
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let w : n → ℝ := fun j ↦ φ (Pi.single j 1)
    have hdot (u : n → ℝ) : u ⬝ᵥ w = φ u := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hw_zero : w = 0 := hker w fun i hi ↦ by
      change A_ℝ i ⬝ᵥ w = 0
      rw [hdot (A_ℝ i)]
      have hmem : v ⟨i, hi⟩ ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
    refine hφ_ne (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ v
  rw [hspan_v] at hspan_a
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (n → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card n = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ n), Module.finrank_eq_card_basis b_κ]
  let e : n ≃ κ := Fintype.equivOfCardEq hcard
  let b_n : Module.Basis n ℝ (n → ℝ) := b_κ.reindex e.symm
  let f : n → m := fun k ↦ (a (e k)).val
  have hf_act (k : n) : (A_ℝ *ᵥ x) (f k) = (b (f k) : ℝ) := (a (e k)).property
  have hb_n_apply (k : n) : b_n k = A_ℝ (f k) := by
    simp [b_n, b_κ, v, f]
  let B : Matrix n n ℤ := A.submatrix f id
  let B_ℝ : Matrix n n ℝ := B.map (Int.cast : ℤ → ℝ)
  let C : Matrix n n ℝ := of fun r k ↦ b_n.repr (Pi.single r 1) k
  have hCB : C * B_ℝ = 1 := by
    refine Matrix.ext fun r j ↦ ?_
    have hsum := congrFun (b_n.sum_repr (Pi.single r 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_n_apply, A_ℝ, map_apply,
      Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, B_ℝ, B, of_apply, map_apply, submatrix_apply, id_eq, eq_comm] using hsum
  have hdet_ne : B.det ≠ 0 := by
    intro hdet0
    have hdet_real : B_ℝ.det = (B.det : ℝ) := by
      simpa [B_ℝ] using ((Int.castRingHom ℝ).map_det B).symm
    have h1 : (1 : ℝ) = C.det * B_ℝ.det := by
      rw [← det_one (n := n), ← hCB, det_mul]
    rw [hdet_real, hdet0, Int.cast_zero, mul_zero] at h1
    exact one_ne_zero h1
  have hB_tu : B.IsTotallyUnimodular := hA.submatrix f id
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype B).mp hB_tu n id id
  rw [submatrix_id_id] at hs
  have hdet_sq : B.det * B.det = 1 := by
    rw [← hs]
    cases s with
    | zero => exact False.elim (hdet_ne hs.symm)
    | pos => rfl
    | neg => rfl
  let z : n → ℤ := B.det • (B.adjugate *ᵥ fun k ↦ b (f k))
  have hBz : B *ᵥ z = fun k ↦ b (f k) := by
    simp only [z, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      hdet_sq, one_smul]
  have hB_eq : B_ℝ *ᵥ (fun j ↦ (z j : ℝ)) = B_ℝ *ᵥ x := by
    ext k
    have hk := congrFun hBz k
    calc
      (B_ℝ *ᵥ fun j ↦ (z j : ℝ)) k = ((B *ᵥ z) k : ℝ) := by
        simp [B_ℝ, mulVec, dotProduct]
      _ = (b (f k) : ℝ) := by rw [hk]
      _ = (A_ℝ *ᵥ x) (f k) := (hf_act k).symm
      _ = (B_ℝ *ᵥ x) k := by simp [B_ℝ, B, A_ℝ, mulVec, dotProduct]
  have hx_eq : x = fun j ↦ (z j : ℝ) := by
    calc
      x = (1 : Matrix n n ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (C * B_ℝ) *ᵥ x := by rw [hCB]
      _ = C *ᵥ (B_ℝ *ᵥ x) := (mulVec_mulVec x C B_ℝ).symm
      _ = C *ᵥ (B_ℝ *ᵥ fun j ↦ (z j : ℝ)) := by rw [hB_eq]
      _ = (C * B_ℝ) *ᵥ fun j ↦ (z j : ℝ) := mulVec_mulVec _ C B_ℝ
      _ = (1 : Matrix n n ℝ) *ᵥ fun j ↦ (z j : ℝ) := by rw [hCB]
      _ = fun j ↦ (z j : ℝ) := one_mulVec _
  rw [hx_eq]
  exact intCast_mem_intPoints z

/-- Expresses a two-sided box and row-bounded constraint set as the half-space polyhedron of the
four-block stacked matrix `fromRows (fromRows A (-A)) (fromRows 1 (-1))`. -/
private lemma box_inter_eq_twoSided_halfspacePolyhedron
    {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℤ)
    (ℓ u : n → ℤ) (b₁ b₂ : m → ℤ) :
    {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} =
    ((fromRows (fromRows A (-A)) (fromRows (1 : Matrix n n ℤ) (-(1 : Matrix n n ℤ)))).map
      (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun k ↦ ((Sum.elim (Sum.elim b₂ (-b₁)) (Sum.elim u (-ℓ)) k : ℤ) : ℝ)) := by
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  have hstack_mul (x : n → ℝ) (k : (m ⊕ m) ⊕ (n ⊕ n)) :
      (((fromRows (fromRows A (-A)) (fromRows (1 : Matrix n n ℤ) (-(1 : Matrix n n ℤ)))).map
        (Int.cast : ℤ → ℝ)) *ᵥ x) k =
        match k with
        | Sum.inl (Sum.inl i) => (A_ℝ *ᵥ x) i
        | Sum.inl (Sum.inr i) => -(A_ℝ *ᵥ x) i
        | Sum.inr (Sum.inl j) => x j
        | Sum.inr (Sum.inr j) => -x j := by
    rcases k with (i | i) | (j | j)
    · rfl
    · simp [A_ℝ, mulVec, dotProduct]
    · simp [mulVec, dotProduct, Matrix.one_apply, apply_ite]
    · simp [mulVec, dotProduct, Matrix.one_apply, apply_ite]
  ext x
  rw [Set.mem_ofPred_eq, mem_halfspacePolyhedron_iff, Pi.le_def]
  simp only [Pi.le_def, Sum.forall, hstack_mul, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Int.cast_neg, neg_le_neg_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h4, h3⟩, ⟨h2, h1⟩⟩,
    fun ⟨⟨h4, h3⟩, ⟨h2, h1⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Hoffman–Kruskal theorem for two-sided box and row bounds.** If `A : Matrix m n ℤ` is totally
unimodular over finite index types `m` and `n`, then for all integer bound vectors
`ℓ u : n → ℤ` and `b₁ b₂ : m → ℤ`, every extreme point of
`{x : n → ℝ | ℓ ≤ x ∧ x ≤ u ∧ b₁ ≤ A *ᵥ x ∧ A *ᵥ x ≤ b₂}` belongs to `intPoints n`. -/
theorem IsTotallyUnimodular.extremePoints_box_inter_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (ℓ u : n → ℤ) (b₁ b₂ : m → ℤ) :
    Set.extremePoints ℝ {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} ⊆ intPoints n := by
  classical
  rw [box_inter_eq_twoSided_halfspacePolyhedron]
  exact hA.fromRows_twoSided.extremePoints_halfspacePolyhedron_subset_intPoints _

/-- **Integer-hull exactness for bounded totally unimodular polyhedra.** If `A : Matrix m n ℤ` is
totally unimodular, `b : m → ℤ`, and `P := {x : n → ℝ | A *ᵥ x ≤ b}` is bounded, then
`integerHull P = P`. -/
theorem IsTotallyUnimodular.integerHull_halfspacePolyhedron_eq
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))) :
    integerHull ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  refine Set.Subset.antisymm
    (integerHull_subset_of_convex (convex_halfspacePolyhedron _ _)) ?_
  calc
    P = convexHull ℝ (Set.extremePoints ℝ P) :=
      (convexHull_extremePoints_halfspacePolyhedron hbdd).symm
    _ ⊆ convexHull ℝ (P ∩ intPoints n) :=
      convexHull_mono (Set.subset_inter extremePoints_subset
        (hA.extremePoints_halfspacePolyhedron_subset_intPoints b))
    _ = integerHull P := (integerHull_def P).symm

/-- **Integer-hull exactness for two-sided box and row bounds.** If `A : Matrix m n ℤ` is totally
unimodular over finite index types `m` and `n`, then for all integer vectors `ℓ u : n → ℤ` and
`b₁ b₂ : m → ℤ`, the integer hull of `{x : n → ℝ | ℓ ≤ x ∧ x ≤ u ∧ b₁ ≤ A *ᵥ x ∧ A *ᵥ x ≤ b₂}`
coincides with the polyhedron itself. -/
theorem IsTotallyUnimodular.integerHull_box_inter_eq
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (ℓ u : n → ℤ) (b₁ b₂ : m → ℤ) :
    integerHull {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} =
    {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} := by
  classical
  have hsub :
      {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
        (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} ⊆
      Set.pi Set.univ fun i : n ↦ Set.Icc (ℓ i : ℝ) (u i : ℝ) := by
    rintro x ⟨hℓ, hu, -, -⟩ i -
    exact ⟨hℓ i, hu i⟩
  have hbdd : Bornology.IsBounded
      {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
        (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} :=
    (isCompact_univ_pi fun i : n ↦ isCompact_Icc).isBounded.subset hsub
  rw [box_inter_eq_twoSided_halfspacePolyhedron] at hbdd ⊢
  exact hA.fromRows_twoSided.integerHull_halfspacePolyhedron_eq _ hbdd

end HoffmanKruskal

end Matrix

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

open scoped Matrix

/-- Evaluates the stacked system `[c • I; -I] *ᵥ x` on `Fin 2 ⊕ Fin 2`. -/
private lemma mulVec_fromRows_zsmul_one_neg_one (c : ℤ) (x : Fin 2 → ℝ) (k : Fin 2 ⊕ Fin 2) :
    (((Matrix.fromRows (c • (1 : Matrix (Fin 2) (Fin 2) ℤ))
      (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)) *ᵥ x) k =
      match k with
      | Sum.inl i => (c : ℝ) * x i
      | Sum.inr i => -x i := by
  cases k with
  | inl i =>
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.intCast_apply]
  | inr i =>
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Positive witness on `Fin 2`: the `2 × 2` integer identity matrix is totally unimodular. -/
theorem isTotallyUnimodular_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℤ).IsTotallyUnimodular :=
  Matrix.one_isTotallyUnimodular

/-- Positive witness on `Fin 2 → ℝ`: the bounded unit square presented by the totally unimodular
system `[I; -I] x ≤ (1, 0)` equals its integer hull. -/
theorem integerHull_unitBox_fin_two_eq :
    integerHull (((Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℤ)
      (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun k ↦ ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) k : ℤ) : ℝ))) =
    ((Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℤ)
      (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun k ↦ ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) k : ℤ) : ℝ)) := by
  let A₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ :=
    Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℤ) (-(1 : Matrix (Fin 2) (Fin 2) ℤ))
  let b₀ : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have htu : A₀.IsTotallyUnimodular :=
    Matrix.one_isTotallyUnimodular.fromRows_neg_one
  have hA₀ : A₀ = Matrix.fromRows ((1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
      (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    simp [A₀]
  have hsub :
      (A₀.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (b₀ k : ℝ)) ⊆
        Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    rintro x hx i -
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx
    have hhi : x i ≤ 1 := by
      have h := hx (Sum.inl i)
      rw [hA₀, mulVec_fromRows_zsmul_one_neg_one] at h
      simpa [b₀] using h
    have hlo : -x i ≤ 0 := by
      have h := hx (Sum.inr i)
      rw [hA₀, mulVec_fromRows_zsmul_one_neg_one] at h
      simpa [b₀] using h
    exact ⟨neg_nonpos.mp hlo, hhi⟩
  have hbdd :
      Bornology.IsBounded
        ((A₀.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (b₀ k : ℝ))) :=
    (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).isBounded.subset hsub
  exact htu.integerHull_halfspacePolyhedron_eq b₀ hbdd

/-- Negative witness on `Fin 2`: the scaled identity matrix `2 • 1` is not totally unimodular. -/
theorem not_isTotallyUnimodular_two_smul_one_fin_two :
    ¬ ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).IsTotallyUnimodular := by
  intro htu
  obtain ⟨s, hs⟩ := htu.apply 0 0
  have h2 : (s : ℤ) = 2 := by simpa using hs
  cases s <;> revert h2 <;> decide

/-- Negative witness on `Fin 2`: the stacked system matrix `fromRows (2 • 1) (-1)` cutting out
`[0, 1/2]^2` is not totally unimodular. -/
theorem not_isTotallyUnimodular_two_smul_box_fin_two :
    ¬ (Matrix.fromRows ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
      (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).IsTotallyUnimodular := by
  rw [Matrix.fromRows_neg_one_isTotallyUnimodular_iff]
  exact not_isTotallyUnimodular_two_smul_one_fin_two

/-- Sharpness witness on `Fin 2 → ℝ`: for the non-totally-unimodular integer system
`[2I; -I] x ≤ (1, 0)`, the half-integer point `(1/2, 1/2)` is a fractional extreme point outside
`intPoints (Fin 2)`. -/
theorem half_mem_extremePoints_two_smul_box_fin_two :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ
        (((Matrix.fromRows ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
          (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun k ↦ ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) k : ℤ) : ℝ))) \
        intPoints (Fin 2) := by
  refine ⟨Matrix.mem_extremePoints_halfspacePolyhedron_iff.mpr ⟨?_, ?_⟩,
    half_notMem_intPoints_fin_two⟩
  · rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro k
    rw [mulVec_fromRows_zsmul_one_neg_one]
    cases k <;> norm_num
  · intro w hw
    ext i
    have hact :
        (((Matrix.fromRows ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
          (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)) *ᵥ
          fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (Sum.inl i) =
        ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) (Sum.inl i) : ℤ) : ℝ) := by
      rw [mulVec_fromRows_zsmul_one_neg_one]
      norm_num
    have hwi := hw (Sum.inl i) hact
    rw [mulVec_fromRows_zsmul_one_neg_one] at hwi
    rw [Pi.zero_apply]
    norm_num at hwi
    exact hwi

/-- Sharpness witness on `Fin 2 → ℝ`: without total unimodularity, the bounded integer half-space
polyhedron `[2I; -I] x ≤ (1, 0)` has `integerHull P ≠ P` (specifically `integerHull P = {0}` while
`(1/2, 1/2) ∈ P`). -/
theorem integerHull_two_smul_box_fin_two_ne :
    integerHull
      (((Matrix.fromRows ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
        (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun k ↦ ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) k : ℤ) : ℝ))) ≠
    ((Matrix.fromRows ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
      (-(1 : Matrix (Fin 2) (Fin 2) ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun k ↦ ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) k : ℤ) : ℝ)) := by
  let A₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ :=
    Matrix.fromRows ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) (-(1 : Matrix (Fin 2) (Fin 2) ℤ))
  let b₂ : Fin 2 ⊕ Fin 2 → ℝ :=
    fun k ↦ ((Sum.elim (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ 0) k : ℤ) : ℝ)
  let P₂ : Set (Fin 2 → ℝ) := (A₂.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron b₂
  intro heq
  have hsub_zero : P₂ ∩ intPoints (Fin 2) ⊆ {(0 : Fin 2 → ℝ)} := by
    rintro x ⟨hxP, hxZ⟩
    rw [Matrix.mem_halfspacePolyhedron_iff] at hxP
    ext i
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ i
    have hhi : (2 : ℝ) * x i ≤ 1 := by
      have h := hxP (Sum.inl i)
      rw [mulVec_fromRows_zsmul_one_neg_one] at h
      simpa [b₂] using h
    have hlo : -x i ≤ 0 := by
      have h := hxP (Sum.inr i)
      rw [mulVec_fromRows_zsmul_one_neg_one] at h
      simpa [b₂] using h
    rw [← hz] at hhi hlo ⊢
    have hz_hi : 2 * z ≤ 1 := by exact_mod_cast hhi
    have hz_lo : 0 ≤ z := by exact_mod_cast neg_nonpos.mp hlo
    have hz0 : z = 0 := by omega
    simp [hz0]
  have hhull_sub : integerHull P₂ ⊆ {(0 : Fin 2 → ℝ)} := by
    rw [integerHull_def]
    exact convexHull_min hsub_zero (convex_singleton 0)
  have hhalf_mem : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ integerHull P₂ := by
    rw [heq]
    exact extremePoints_subset half_mem_extremePoints_two_smul_box_fin_two.1
  have hhalf_zero : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 0 := hhull_sub hhalf_mem
  have h0 : (1 / 2 : ℝ) = 0 := congrFun hhalf_zero 0
  norm_num at h0

/-- Nontrivial positive and negative separation witness for `Matrix.IsTotallyUnimodular` on
`2 × 2` integer matrices. -/
theorem exists_nontrivial_isTotallyUnimodular_separation :
    ∃ (n : Type) (_ : Fintype n) (A B : Matrix n n ℤ),
      Nontrivial n ∧ Nontrivial (n → ℝ) ∧ A.IsTotallyUnimodular ∧ ¬ B.IsTotallyUnimodular :=
  ⟨Fin 2, inferInstance, 1, (2 : ℤ) • 1, inferInstance, inferInstance,
    isTotallyUnimodular_one_fin_two, not_isTotallyUnimodular_two_smul_one_fin_two⟩

/-- Nontrivial positive and negative separation witness for Hoffman–Kruskal integer-hull exactness
on bounded integer half-space polyhedra in `Fin 2 → ℝ`. -/
theorem exists_nontrivial_tu_integerHull_separation :
    ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (A₁ A₂ : Matrix m n ℤ) (b : m → ℤ),
      Nontrivial (n → ℝ) ∧
        A₁.IsTotallyUnimodular ∧
        integerHull ((A₁.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
          (A₁.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
        ¬ A₂.IsTotallyUnimodular ∧
        (∃ x ∈ Set.extremePoints ℝ
            ((A₂.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))),
          x ∉ intPoints n) ∧
        integerHull ((A₂.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) ≠
          (A₂.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) :=
  ⟨Fin 2 ⊕ Fin 2, Fin 2, inferInstance, inferInstance,
    Matrix.fromRows 1 (-1), Matrix.fromRows ((2 : ℤ) • 1) (-1),
    Sum.elim (fun _ ↦ 1) (fun _ ↦ 0),
    inferInstance,
    Matrix.one_isTotallyUnimodular.fromRows_neg_one,
    integerHull_unitBox_fin_two_eq,
    not_isTotallyUnimodular_two_smul_box_fin_two,
    ⟨fun _ ↦ 1 / 2, half_mem_extremePoints_two_smul_box_fin_two.1,
      half_mem_extremePoints_two_smul_box_fin_two.2⟩,
    integerHull_two_smul_box_fin_two_ne⟩

end Witnesses
