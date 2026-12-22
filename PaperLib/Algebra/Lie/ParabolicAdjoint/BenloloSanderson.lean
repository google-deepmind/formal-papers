module

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Benlolo--Sanderson Invariants for Derived Parabolic Subgroups of `sl_n`

Given a composition `c : Composition n` and a commutative ring `R`, this module defines the
parabolic nilradical `parabolicNilradical c R`, the derived parabolic Lie algebra
`derivedParabolicLie c R`, the derived parabolic subgroup `derivedParabolicSubgroup c R` of
`GL (Fin n) R` with its conjugation action on `MvPolynomial (NilradicalIdx c) R`, and the
Benlolo--Sanderson invariants `benloloSandersonPoly c R hpq_lt hpq_eq` over any commutative ring.

## Main declarations

* `LieAlgebra.SpecialLinear.NilradicalIdx`, `LieAlgebra.SpecialLinear.parabolicNilradical`,
  `LieAlgebra.SpecialLinear.nilradicalToMatrix`, `LieAlgebra.SpecialLinear.nilradicalEquiv`.
* `LieAlgebra.SpecialLinear.derivedParabolicLie`,
  `LieAlgebra.SpecialLinear.derivedParabolicSubgroup`,
  `LieAlgebra.SpecialLinear.derivedParabolicTransvection`,
  `LieAlgebra.SpecialLinear.derivedParabolicDiagCoroot`,
  `LieAlgebra.SpecialLinear.derivedParabolicAlgHom`,
  `LieAlgebra.SpecialLinear.eval_derivedParabolic_smul`.
* `LieAlgebra.SpecialLinear.IsNeighbouringBlock`, `LieAlgebra.SpecialLinear.card_neighbouringBlock`,
  `LieAlgebra.SpecialLinear.BsRowIdx`, `LieAlgebra.SpecialLinear.BsColIdx`,
  `LieAlgebra.SpecialLinear.bsRowColEquiv`, `LieAlgebra.SpecialLinear.bsShiftDeg`,
  `LieAlgebra.SpecialLinear.bsHomogDeg`, `LieAlgebra.SpecialLinear.bsShiftDeg_add_bsHomogDeg`.
* `LieAlgebra.SpecialLinear.bsMatrix`, `LieAlgebra.SpecialLinear.bsUniversalMatrix`,
  `LieAlgebra.SpecialLinear.benloloSandersonPoly`,
  `LieAlgebra.SpecialLinear.coeff_det_bsMatrix_add_X_mul_eq_zero_of_lt`,
  `LieAlgebra.SpecialLinear.coeff_det_bsMatrix_add_X_mul_eq`,
  `LieAlgebra.SpecialLinear.benloloSandersonPoly_mem_fixedPoints`,
  `LieAlgebra.SpecialLinear.isHomogeneous_benloloSandersonPoly`,
  `LieAlgebra.SpecialLinear.constantCoeff_benloloSandersonPoly`.
* `LieAlgebra.SpecialLinear.BsTopIdx`, `LieAlgebra.SpecialLinear.bsTopSubmatrix`,
  `LieAlgebra.SpecialLinear.eval_benloloSandersonPoly_eq_det_topSubmatrix`.
* `LieAlgebra.SpecialLinear.comp121`, `LieAlgebra.SpecialLinear.isNeighbouringBlock_comp121`,
  `LieAlgebra.SpecialLinear.benloloSandersonPoly_comp121_ne_zero`,
  `LieAlgebra.SpecialLinear.not_mem_fixedPoints_X_03_comp121`.

## References

* Yasmine Fittouhi, Anthony Joseph, *The composition tableau and reconstruction of the canonical
  Weierstrass section for parabolic adjoint action in type A*, arXiv:2211.06851 (2022) (source
  licensed under CC0 1.0).
-/

@[expose] public section
namespace LieAlgebra.SpecialLinear

/-! ### Private composition and block-matrix helpers -/

private theorem sum_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) (hf : ∀ x, ¬ P x → f x = 0) :
    ∑ x : α, f x = ∑ x : {x // P x}, f x.val := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter P) (Finset.subset_univ _)
    (fun x _ hx ↦ hf x (by simpa using hx)),
    Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun _ ↦ by simp) f]

private theorem prod_perm_swap {α R : Type*} [Fintype α] [CommMonoid R]
    (σ : Equiv.Perm α) (M : Matrix α α R) : ∏ i, M (σ i) i = ∏ a, M a (σ⁻¹ a) :=
  Fintype.prod_equiv σ _ _ fun i ↦ by simp

private theorem monotone_composition_index {n : ℕ} (c : Composition n) : Monotone c.index := by
  intro i j hij; by_contra hlt; push Not at hlt
  have h1 := c.lt_sizeUpTo_index_succ j
  have h2 := c.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)
  have h3 := c.sizeUpTo_index_le i
  exact absurd (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3) (not_lt.mpr hij)

private def blockEquiv {n : ℕ} (c : Composition n) (b : Fin c.length) :
    Fin (c.blocksFun b) ≃ {i : Fin n // c.index i = b} where
  toFun r := ⟨c.embedding b r, c.index_embedding b r⟩
  invFun i := Fin.cast (congrArg c.blocksFun i.property) (c.invEmbedding i.val)
  left_inv r := Fin.ext (c.invEmbedding_comp b r)
  right_inv i := Subtype.ext <| Fin.ext <| by
    simp only [Composition.coe_embedding, Fin.val_cast, ← congrArg Fin.val i.property]
    exact congrArg Fin.val (c.embedding_comp_inv i.val)

private theorem submatrix_embedding_mul {n : ℕ} (c : Composition n) {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.BlockTriangular c.index)
    (hB : B.BlockTriangular c.index) (b : Fin c.length) :
    (A * B).submatrix (c.embedding b) (c.embedding b) =
      A.submatrix (c.embedding b) (c.embedding b) *
        B.submatrix (c.embedding b) (c.embedding b) := by
  ext r s; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [sum_eq_sum_subtype (fun k ↦ c.index k = b) _ fun k hk ↦ by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [hA (by rw [c.index_embedding]; exact hlt), zero_mul]
    · rw [hB (by rw [c.index_embedding]; exact hgt), mul_zero]]
  symm
  exact Fintype.sum_equiv (blockEquiv c b) _ _ fun _ ↦ rfl

private theorem mul_strictBlockUpper {n : ℕ} (c : Composition n) {R : Type*} [CommRing R]
    {A X : Matrix (Fin n) (Fin n) R} (hA : A.BlockTriangular c.index)
    (hX : ∀ i j, c.index j ≤ c.index i → X i j = 0) {i j : Fin n} (hij : c.index j ≤ c.index i) :
    (A * X) i j = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : c.index k < c.index i
    · rw [hA hk, zero_mul]
    · rw [hX k j (hij.trans (not_lt.mp hk)), mul_zero]

private theorem strictBlockUpper_mul {n : ℕ} (c : Composition n) {R : Type*} [CommRing R]
    {X B : Matrix (Fin n) (Fin n) R} (hX : ∀ i j, c.index j ≤ c.index i → X i j = 0)
    (hB : B.BlockTriangular c.index) {i j : Fin n} (hij : c.index j ≤ c.index i) :
    (X * B) i j = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : c.index k ≤ c.index i
    · rw [hX i k hk, zero_mul]
    · rw [hB (lt_of_le_of_lt hij (not_le.mp hk)), mul_zero]

private theorem det_submatrix_index_pred_eq_one {n : ℕ} (c : Composition n) {R : Type*} [CommRing R]
    {P : Fin c.length → Prop} [DecidablePred P] {G : Matrix (Fin n) (Fin n) R}
    (hGbt : G.BlockTriangular c.index)
    (hGdet : ∀ b, (G.submatrix (c.embedding b) (c.embedding b)).det = 1) :
    (G.submatrix (Subtype.val : {i : Fin n // P (c.index i)} → Fin n) Subtype.val).det = 1 := by
  have hbt : (G.submatrix (Subtype.val : {i : Fin n // P (c.index i)} → Fin n)
      Subtype.val).BlockTriangular (fun a ↦ c.index a.val) := hGbt.submatrix
  rw [hbt.det_fintype]; refine Finset.prod_eq_one fun r _ ↦ ?_
  by_cases hr : P r
  · let e : Fin (c.blocksFun r) ≃ {a : {i : Fin n // P (c.index i)} // c.index a.val = r} :=
      { toFun := fun j ↦ ⟨⟨c.embedding r j, by simpa [c.index_embedding] using hr⟩,
          c.index_embedding r j⟩
        invFun := fun a ↦ (blockEquiv c r).symm ⟨a.val.val, a.property⟩
        left_inv := fun j ↦ Fin.ext (c.invEmbedding_comp r j)
        right_inv := fun a ↦ Subtype.ext <| Subtype.ext <| Fin.ext <| by
          simp only [blockEquiv, Equiv.coe_fn_symm_mk, Composition.coe_embedding, Fin.val_cast,
            ← congrArg Fin.val a.property]
          exact congrArg Fin.val (c.embedding_comp_inv a.val.val) }
    rw [← Matrix.det_reindex_self e.symm]; exact hGdet r
  · have : IsEmpty {a : {i : Fin n // P (c.index i)} // c.index a.val = r} :=
      ⟨fun a ↦ hr (a.property ▸ a.val.property)⟩
    exact Matrix.det_isEmpty

/-! ### Section 1: Parabolic nilradical, derived parabolic Lie algebra, and subgroup -/

section ParabolicDerived
variable {n : ℕ}

/-- Index type of strictly block upper-triangular entries for `c : Composition n`. -/
abbrev NilradicalIdx (c : Composition n) : Type := {p : Fin n × Fin n // c.index p.1 < c.index p.2}

/-- Parabolic nilradical of `sl (Fin n) R`: matrices vanishing whenever `c.index j ≤ c.index i`. -/
def parabolicNilradical (c : Composition n) (R : Type*) [CommRing R] :
    LieSubalgebra R (sl (Fin n) R) where
  carrier := {X : sl (Fin n) R | ∀ i j : Fin n, c.index j ≤ c.index i → X.val i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hX hY i j hij := by simp [hX i j hij, hY i j hij]
  smul_mem' _ _ hX i j hij := by simp [hX i j hij]
  lie_mem' {X Y} hX hY i j hij := by
    rw [sl_bracket, Matrix.sub_apply,
      mul_strictBlockUpper c (fun _ _ h ↦ hX _ _ (le_of_lt h)) hY hij,
      mul_strictBlockUpper c (fun _ _ h ↦ hY _ _ (le_of_lt h)) hX hij, sub_self]
@[simp] theorem mem_parabolicNilradical_iff {c : Composition n} {R : Type*} [CommRing R]
    {X : sl (Fin n) R} :
    X ∈ parabolicNilradical c R ↔ ∀ i j : Fin n, c.index j ≤ c.index i → X.val i j = 0 := Iff.rfl

/-- Linear map embedding `NilradicalIdx c → R` into `Matrix (Fin n) (Fin n) R`. -/
def nilradicalToMatrix (c : Composition n) (R : Type*) [CommRing R] :
    (NilradicalIdx c → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun x := Matrix.of fun i j ↦ if h : c.index i < c.index j then x ⟨(i, j), h⟩ else 0
  map_add' _ _ := Matrix.ext fun _ _ ↦ by
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
@[simp] theorem nilradicalToMatrix_apply (c : Composition n) (R : Type*) [CommRing R]
    (x : NilradicalIdx c → R) (i j : Fin n) :
    nilradicalToMatrix c R x i j = if h : c.index i < c.index j then x ⟨(i, j), h⟩ else 0 := rfl
/-- Strictly block upper-triangular vanishing of `nilradicalToMatrix c R x`. -/
theorem nilradicalToMatrix_apply_of_le (c : Composition n) (R : Type*) [CommRing R]
    (x : NilradicalIdx c → R) {i j : Fin n} (hij : c.index j ≤ c.index i) :
    nilradicalToMatrix c R x i j = 0 := by simp [not_lt.mpr hij]

/-- Linear equivalence between `NilradicalIdx c → R` and `parabolicNilradical c R`. -/
def nilradicalEquiv (c : Composition n) (R : Type*) [CommRing R] :
    (NilradicalIdx c → R) ≃ₗ[R] parabolicNilradical c R where
  toFun x := ⟨⟨nilradicalToMatrix c R x, LinearMap.mem_ker.mpr <| by
      rw [Matrix.traceLinearMap_apply, Matrix.trace]
      exact Finset.sum_eq_zero fun _ _ ↦ nilradicalToMatrix_apply_of_le c R x le_rfl⟩,
    fun _ _ hij ↦ nilradicalToMatrix_apply_of_le c R x hij⟩
  invFun X p := X.val.val p.val.1 p.val.2
  map_add' _ _ := Subtype.ext <| Subtype.ext <| map_add (nilradicalToMatrix c R) _ _
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| map_smul (nilradicalToMatrix c R) _ _
  left_inv x := funext fun p ↦ by simp [p.property]
  right_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    change nilradicalToMatrix c R (fun p ↦ X.val.val p.val.1 p.val.2) i j = X.val.val i j
    rw [nilradicalToMatrix_apply]; split_ifs with h
    · rfl
    · exact (X.property i j (not_lt.mp h)).symm
@[simp] theorem nilradicalEquiv_apply_val (c : Composition n) (R : Type*) [CommRing R]
    (x : NilradicalIdx c → R) : (nilradicalEquiv c R x).val.val = nilradicalToMatrix c R x := rfl
@[simp] theorem nilradicalEquiv_symm_apply (c : Composition n) (R : Type*) [CommRing R]
    (X : parabolicNilradical c R) (p : NilradicalIdx c) :
    (nilradicalEquiv c R).symm X p = X.val.val p.val.1 p.val.2 := rfl

/-- Derived parabolic Lie subalgebra of `sl (Fin n) R`: block upper-triangular matrices with
traceless diagonal blocks. -/
def derivedParabolicLie (c : Composition n) (R : Type*) [CommRing R] :
    LieSubalgebra R (sl (Fin n) R) where
  carrier := {X : sl (Fin n) R | (∀ i j : Fin n, c.index j < c.index i → X.val i j = 0) ∧
    (∀ b : Fin c.length, ∑ r : Fin (c.blocksFun b), X.val (c.embedding b r) (c.embedding b r) = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ ↦ by simp⟩
  add_mem' hX hY := ⟨fun i j hij ↦ by simp [hX.1 i j hij, hY.1 i j hij],
    fun b ↦ by simp [Finset.sum_add_distrib, hX.2 b, hY.2 b]⟩
  smul_mem' _ _ hX := ⟨fun i j hij ↦ by simp [hX.1 i j hij],
    fun b ↦ by simp [← Finset.mul_sum, hX.2 b]⟩
  lie_mem' {X Y} hX hY := by
    have hXbt : X.val.BlockTriangular c.index := fun _ _ h ↦ hX.1 _ _ h
    have hYbt : Y.val.BlockTriangular c.index := fun _ _ h ↦ hY.1 _ _ h
    refine ⟨fun i j hij ↦ by
      rw [sl_bracket, Matrix.sub_apply, hXbt.mul hYbt hij, hYbt.mul hXbt hij, sub_self], fun b ↦ ?_⟩
    simp only [sl_bracket, Matrix.sub_apply, Finset.sum_sub_distrib]
    change ((X.val * Y.val).submatrix (c.embedding b) (c.embedding b)).trace -
      ((Y.val * X.val).submatrix (c.embedding b) (c.embedding b)).trace = 0
    rw [submatrix_embedding_mul c hXbt hYbt b, submatrix_embedding_mul c hYbt hXbt b,
      Matrix.trace_mul_comm, sub_self]
@[simp] theorem mem_derivedParabolicLie_iff {c : Composition n} {R : Type*} [CommRing R]
    {X : sl (Fin n) R} :
    X ∈ derivedParabolicLie c R ↔ (∀ i j : Fin n, c.index j < c.index i → X.val i j = 0) ∧
      (∀ b : Fin c.length,
        ∑ r : Fin (c.blocksFun b), X.val (c.embedding b r) (c.embedding b r) = 0) := Iff.rfl
/-- The parabolic nilradical is contained in the derived parabolic Lie subalgebra. -/
theorem parabolicNilradical_le_derivedParabolicLie (c : Composition n) (R : Type*) [CommRing R] :
    parabolicNilradical c R ≤ derivedParabolicLie c R := fun _ hX ↦
  ⟨fun i j hij ↦ hX i j (le_of_lt hij), fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ hX _ _ le_rfl⟩
/-- The derived parabolic Lie subalgebra is contained in `upperBlockParabolic c.index R`. -/
theorem derivedParabolicLie_le_upperBlockParabolic (c : Composition n) (R : Type*) [CommRing R] :
    derivedParabolicLie c R ≤ upperBlockParabolic c.index R :=
  fun _ hX i j hij ↦ hX.1 i j (lt_of_not_ge hij)
/-- The parabolic nilradical is an ideal in `upperBlockParabolic c.index R`. -/
theorem lie_mem_parabolicNilradical {c : Composition n} {R : Type*} [CommRing R]
    {X Y : sl (Fin n) R} (hX : X ∈ upperBlockParabolic c.index R)
    (hY : Y ∈ parabolicNilradical c R) : ⁅X, Y⁆ ∈ parabolicNilradical c R := by
  have hXbt : X.val.BlockTriangular c.index := fun i j hij ↦ hX i j (not_le.mpr hij)
  intro i j hij
  rw [sl_bracket, Matrix.sub_apply, mul_strictBlockUpper c hXbt hY hij,
    strictBlockUpper_mul c hY hXbt hij, sub_self]

/-- Derived parabolic subgroup of `GL (Fin n) R`: block upper-triangular invertible matrices whose
diagonal blocks each have determinant `1`. -/
def derivedParabolicSubgroup (c : Composition n) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | (∀ i j : Fin n, c.index j < c.index i → (g : Matrix (Fin n) (Fin n) R) i j = 0) ∧
    (∀ b : Fin c.length,
      ((g : Matrix (Fin n) (Fin n) R).submatrix (c.embedding b) (c.embedding b)).det = 1)}
  one_mem' := ⟨fun _ _ hij ↦ Matrix.blockTriangular_one hij, fun b ↦ by
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (c.embedding b) (c.embedding b) = 1 := by
      ext r s; simp [Matrix.one_apply, (c.embedding b).injective.eq_iff]
    rw [Matrix.GeneralLinearGroup.coe_one, h1, Matrix.det_one]⟩
  mul_mem' {g h} hg hh := by
    have hgbt : (g : Matrix (Fin n) (Fin n) R).BlockTriangular c.index := fun _ _ h ↦ hg.1 _ _ h
    have hhbt : (h : Matrix (Fin n) (Fin n) R).BlockTriangular c.index := fun _ _ h ↦ hh.1 _ _ h
    refine ⟨fun _ _ hij ↦ hgbt.mul hhbt hij, fun b ↦ ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_mul, submatrix_embedding_mul c hgbt hhbt b,
      Matrix.det_mul, hg.2 b, hh.2 b, mul_one]
  inv_mem' {g} hg := by
    have hgbt : (g : Matrix (Fin n) (Fin n) R).BlockTriangular c.index := fun _ _ h ↦ hg.1 _ _ h
    have hinv_bt : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R).BlockTriangular c.index := by
      have : Invertible (g : Matrix (Fin n) (Fin n) R) := g.invertible
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hgbt
    refine ⟨fun _ _ hij ↦ hinv_bt hij, fun b ↦ ?_⟩
    have hprod := submatrix_embedding_mul c hinv_bt hgbt b
    have h1 : (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        (g : Matrix (Fin n) (Fin n) R)).submatrix (c.embedding b) (c.embedding b) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
      ext r s; simp [Matrix.one_apply, (c.embedding b).injective.eq_iff]
    have hdet := congrArg Matrix.det (h1.symm.trans hprod)
    rw [Matrix.det_one, Matrix.det_mul, hg.2 b, mul_one] at hdet; exact hdet.symm
@[simp] theorem mem_derivedParabolicSubgroup_iff {c : Composition n} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ derivedParabolicSubgroup c R ↔
      (∀ i j : Fin n, c.index j < c.index i → (g : Matrix (Fin n) (Fin n) R) i j = 0) ∧
      (∀ b : Fin c.length,
        ((g : Matrix (Fin n) (Fin n) R).submatrix (c.embedding b) (c.embedding b)).det = 1) :=
  Iff.rfl

/-- Every element of `derivedParabolicSubgroup c R` has determinant `1`. -/
theorem det_eq_one_of_mem_derivedParabolicSubgroup {c : Composition n} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ derivedParabolicSubgroup c R) :
    (g : Matrix (Fin n) (Fin n) R).det = 1 := by
  have hgbt : (g : Matrix (Fin n) (Fin n) R).BlockTriangular c.index := fun _ _ h ↦ hg.1 _ _ h
  rw [hgbt.det_fintype]
  exact Finset.prod_eq_one fun b _ ↦ by
    rw [← Matrix.det_reindex_self (blockEquiv c b).symm]; exact hg.2 b

/-- A transvection `1 + t • E_{ij}` with `i ≠ j` and `c.index i ≤ c.index j` belongs to
`derivedParabolicSubgroup c R`. -/
theorem transvection_mem_derivedParabolicSubgroup (c : Composition n) {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} {i j : Fin n} (hij : i ≠ j)
    (hle : c.index i ≤ c.index j) (t : R)
    (hg : (g : Matrix (Fin n) (Fin n) R) = 1 + t • Matrix.single i j (1 : R)) :
    g ∈ derivedParabolicSubgroup c R := by
  have htr : (g : Matrix (Fin n) (Fin n) R) = Matrix.transvection i j t := by
    rw [hg, Matrix.transvection, Matrix.smul_single, smul_eq_mul, mul_one]
  refine ⟨fun _ _ hab ↦ by rw [htr]; exact Matrix.blockTriangular_transvection hle t hab,
    fun b ↦ ?_⟩
  rw [htr]
  by_cases hi : c.index i = b
  · by_cases hj : c.index j = b
    · let r₁ := (blockEquiv c b).symm ⟨i, hi⟩; let r₂ := (blockEquiv c b).symm ⟨j, hj⟩
      have hr : r₁ ≠ r₂ := fun h ↦ hij (congrArg Subtype.val ((blockEquiv c b).symm.injective h))
      have hr1 : c.embedding b r₁ = i := congrArg Subtype.val ((blockEquiv c b).apply_symm_apply _)
      have hr2 : c.embedding b r₂ = j := congrArg Subtype.val ((blockEquiv c b).apply_symm_apply _)
      have hsub : (Matrix.transvection i j t).submatrix (c.embedding b) (c.embedding b) =
          Matrix.transvection r₁ r₂ t := by
        ext r s
        simp only [Matrix.submatrix_apply, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, (c.embedding b).injective.eq_iff]
        have he1 : (i = c.embedding b r) ↔ (r₁ = r) := by
          rw [← hr1, (c.embedding b).injective.eq_iff]
        have he2 : (j = c.embedding b s) ↔ (r₂ = s) := by
          rw [← hr2, (c.embedding b).injective.eq_iff]
        simp [he1, he2]
      rw [hsub, Matrix.det_transvection_of_ne r₁ r₂ hr t]
    · have hsub : (Matrix.transvection i j t).submatrix (c.embedding b) (c.embedding b) = 1 := by
        ext r s; have hne : j ≠ c.embedding b s := fun h ↦ hj (by rw [h, c.index_embedding])
        simp [Matrix.transvection, Matrix.one_apply, (c.embedding b).injective.eq_iff, hne]
      rw [hsub, Matrix.det_one]
  · have hsub : (Matrix.transvection i j t).submatrix (c.embedding b) (c.embedding b) = 1 := by
      ext r s; have hne : i ≠ c.embedding b r := fun h ↦ hi (by rw [h, c.index_embedding])
      simp [Matrix.transvection, Matrix.one_apply, (c.embedding b).injective.eq_iff, hne]
    rw [hsub, Matrix.det_one]

/-- The block upper-triangular transvection `1 + t • E_{ij}` in `derivedParabolicSubgroup c R`. -/
def derivedParabolicTransvection (c : Composition n) {R : Type*} [CommRing R]
    (i j : Fin n) (hij : i ≠ j) (hle : c.index i ≤ c.index j) (t : R) :
    derivedParabolicSubgroup c R :=
  ⟨⟨Matrix.transvection i j t, Matrix.transvection i j (-t),
      by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
        Matrix.transvection_zero],
      by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
        Matrix.transvection_zero]⟩,
    transvection_mem_derivedParabolicSubgroup c hij hle t (by
      change Matrix.transvection i j t = 1 + t • Matrix.single i j (1 : R)
      rw [Matrix.transvection, Matrix.smul_single, smul_eq_mul, mul_one])⟩
/-- Underlying matrix of `derivedParabolicTransvection`. -/
theorem derivedParabolicTransvection_val (c : Composition n) {R : Type*} [CommRing R]
    (i j : Fin n) (hij : i ≠ j) (hle : c.index i ≤ c.index j) (t : R) :
    ((derivedParabolicTransvection c i j hij hle t : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Matrix.transvection i j t := rfl
@[simp] theorem derivedParabolicTransvection_apply (c : Composition n) {R : Type*} [CommRing R]
    (i j : Fin n) (hij : i ≠ j) (hle : c.index i ≤ c.index j) (t : R) (a b : Fin n) :
    ((derivedParabolicTransvection c i j hij hle t : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) a b =
      (if a = b then (1 : R) else 0) + if i = a ∧ j = b then t else 0 := by
  simp [derivedParabolicTransvection_val, Matrix.transvection, Matrix.one_apply,
    Matrix.single_apply]
@[simp] theorem derivedParabolicTransvection_inv_apply (c : Composition n) {R : Type*} [CommRing R]
    (i j : Fin n) (hij : i ≠ j) (hle : c.index i ≤ c.index j) (t : R) (a b : Fin n) :
    (((derivedParabolicTransvection c i j hij hle t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) a b =
      (if a = b then (1 : R) else 0) + if i = a ∧ j = b then -t else 0 := by
  change (Matrix.transvection i j (-t)) a b = _
  simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]

/-- A diagonal coroot matrix with entries `u` at `c.embedding b r₁`, `u⁻¹` at `c.embedding b r₂`,
and `1` elsewhere belongs to `derivedParabolicSubgroup c R`. -/
theorem diagCoroot_mem_derivedParabolicSubgroup (c : Composition n) {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} (b : Fin c.length)
    {r₁ r₂ : Fin (c.blocksFun b)} (hne : r₁ ≠ r₂) (u : Rˣ)
    (hg : (g : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun k : Fin n ↦
      if k = c.embedding b r₁ then u.val else if k = c.embedding b r₂ then (u⁻¹).val else 1)) :
    g ∈ derivedParabolicSubgroup c R := by
  let d (k : Fin n) : R :=
    if k = c.embedding b r₁ then u.val else if k = c.embedding b r₂ then (u⁻¹).val else 1
  refine ⟨fun _ _ hij ↦ by rw [hg]; exact Matrix.blockTriangular_diagonal _ hij, fun b' ↦ ?_⟩
  have hsub : (g : Matrix (Fin n) (Fin n) R).submatrix (c.embedding b') (c.embedding b') =
      Matrix.diagonal (fun r : Fin (c.blocksFun b') ↦ d (c.embedding b' r)) := by
    ext r s; simp only [Matrix.submatrix_apply, hg, Matrix.diagonal_apply, d,
      (c.embedding b').injective.eq_iff]
  rw [hsub, Matrix.det_diagonal]
  by_cases hbb' : b' = b
  · subst hbb'
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
      ← Finset.mul_prod_erase (Finset.univ.erase r₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
    have h1 : d (c.embedding b' r₁) = u.val := by simp [d]
    have h2 : d (c.embedding b' r₂) = (u⁻¹).val := by
      simp [d, (c.embedding b').injective.eq_iff, hne.symm]
    have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, d (c.embedding b' r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        have hr2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
        have hr1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [d, (c.embedding b').injective.eq_iff, hr1, hr2]
    rw [h1, h2, hrest, mul_one, Units.mul_inv]
  · refine Finset.prod_eq_one fun r _ ↦ ?_
    have h1 : c.embedding b' r ≠ c.embedding b r₁ :=
      fun h ↦ hbb' (by simpa [c.index_embedding] using congrArg c.index h)
    have h2 : c.embedding b' r ≠ c.embedding b r₂ :=
      fun h ↦ hbb' (by simpa [c.index_embedding] using congrArg c.index h)
    simp [d, h1, h2]

/-- The diagonal coroot matrix in `derivedParabolicSubgroup c R`. -/
def derivedParabolicDiagCoroot (c : Composition n) {R : Type*} [CommRing R]
    (b : Fin c.length) (r₁ r₂ : Fin (c.blocksFun b)) (hne : r₁ ≠ r₂) (u : Rˣ) :
    derivedParabolicSubgroup c R :=
  ⟨⟨Matrix.diagonal (fun k : Fin n ↦
        if k = c.embedding b r₁ then u.val else if k = c.embedding b r₂ then (u⁻¹).val else 1),
      Matrix.diagonal (fun k : Fin n ↦
        if k = c.embedding b r₁ then (u⁻¹).val else if k = c.embedding b r₂ then u.val else 1),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         congr 1; funext k; split_ifs <;> simp,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         congr 1; funext k; split_ifs <;> simp⟩,
    diagCoroot_mem_derivedParabolicSubgroup c b hne u rfl⟩
/-- Underlying matrix of `derivedParabolicDiagCoroot`. -/
theorem derivedParabolicDiagCoroot_val (c : Composition n) {R : Type*} [CommRing R]
    (b : Fin c.length) (r₁ r₂ : Fin (c.blocksFun b)) (hne : r₁ ≠ r₂) (u : Rˣ) :
    ((derivedParabolicDiagCoroot c b r₁ r₂ hne u : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun k : Fin n ↦
        if k = c.embedding b r₁ then u.val else if k = c.embedding b r₂ then (u⁻¹).val else 1) :=
  rfl
@[simp] theorem derivedParabolicDiagCoroot_apply (c : Composition n) {R : Type*} [CommRing R]
    (b : Fin c.length) (r₁ r₂ : Fin (c.blocksFun b)) (hne : r₁ ≠ r₂) (u : Rˣ) (i j : Fin n) :
    ((derivedParabolicDiagCoroot c b r₁ r₂ hne u : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i j =
      if i = j then
        (if i = c.embedding b r₁ then u.val else if i = c.embedding b r₂ then (u⁻¹).val else 1)
      else 0 := by simp [derivedParabolicDiagCoroot_val, Matrix.diagonal_apply]

private theorem nilradicalToMatrix_conj_eq {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) (x : NilradicalIdx c → R) :
    nilradicalToMatrix c R (fun q : NilradicalIdx c ↦
        ((g.val : Matrix (Fin n) (Fin n) R) * nilradicalToMatrix c R x *
          ((g⁻¹).val : Matrix (Fin n) (Fin n) R)) q.val.1 q.val.2) =
      (g.val : Matrix (Fin n) (Fin n) R) * nilradicalToMatrix c R x *
        ((g⁻¹).val : Matrix (Fin n) (Fin n) R) := by
  have hgbt : (g.val : Matrix (Fin n) (Fin n) R).BlockTriangular c.index :=
    fun _ _ h ↦ g.property.1 _ _ h
  have hginv : ((g⁻¹).val : Matrix (Fin n) (Fin n) R).BlockTriangular c.index :=
    fun _ _ h ↦ (g⁻¹).property.1 _ _ h
  ext i j; rw [nilradicalToMatrix_apply]; split_ifs with hij
  · rfl
  · exact (strictBlockUpper_mul c (fun _ _ h ↦ mul_strictBlockUpper c hgbt
      (fun _ _ h' ↦ nilradicalToMatrix_apply_of_le c R x h') h) hginv (not_lt.mp hij)).symm

/-- Left conjugation action of `derivedParabolicSubgroup c R` on `NilradicalIdx c → R`. -/
instance instMulActionDerivedParabolicNilradical {c : Composition n} {R : Type*} [CommRing R] :
    MulAction (derivedParabolicSubgroup c R) (NilradicalIdx c → R) where
  smul g x p := ((g.val : Matrix (Fin n) (Fin n) R) * nilradicalToMatrix c R x *
      ((g⁻¹).val : Matrix (Fin n) (Fin n) R)) p.val.1 p.val.2
  one_smul x := funext fun p ↦ by
    dsimp only [HSMul.hSMul, SMul.smul]
    simp only [inv_one, OneMemClass.coe_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul,
      Matrix.mul_one, nilradicalToMatrix_apply, dite_eq_left p.property]
  mul_smul g h x := funext fun p ↦ by
    dsimp only [HSMul.hSMul, SMul.smul]; rw [nilradicalToMatrix_conj_eq]
    have h1 : ((g * h).val : Matrix (Fin n) (Fin n) R) =
        (g.val : Matrix (Fin n) (Fin n) R) * (h.val : Matrix (Fin n) (Fin n) R) := rfl
    have h2 : (((g * h)⁻¹).val : Matrix (Fin n) (Fin n) R) =
        ((h⁻¹).val : Matrix (Fin n) (Fin n) R) * ((g⁻¹).val : Matrix (Fin n) (Fin n) R) := by
      rw [mul_inv_rev]; rfl
    rw [h1, h2]; simp only [Matrix.mul_assoc]

/-- Entrywise formula for the conjugation action on `NilradicalIdx c → R`. -/
theorem derivedParabolic_smul_apply {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) (x : NilradicalIdx c → R) (p : NilradicalIdx c) :
    (g • x) p = ((g.val : Matrix (Fin n) (Fin n) R) * nilradicalToMatrix c R x *
      ((g⁻¹).val : Matrix (Fin n) (Fin n) R)) p.val.1 p.val.2 := rfl

/-- `nilradicalToMatrix` intertwines the action of `derivedParabolicSubgroup c R` with conjugation.
-/
theorem nilradicalToMatrix_smul {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) (x : NilradicalIdx c → R) :
    nilradicalToMatrix c R (g • x) = (g.val : Matrix (Fin n) (Fin n) R) * nilradicalToMatrix c R x *
      ((g⁻¹).val : Matrix (Fin n) (Fin n) R) := nilradicalToMatrix_conj_eq g x

/-- Algebra endomorphism of `MvPolynomial (NilradicalIdx c) R` induced by `g`. -/
noncomputable def derivedParabolicAlgHom {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) :
    MvPolynomial (NilradicalIdx c) R →ₐ[R] MvPolynomial (NilradicalIdx c) R :=
  MvPolynomial.aeval fun p : NilradicalIdx c ↦ ∑ q : NilradicalIdx c, MvPolynomial.C
    (((g⁻¹).val : Matrix (Fin n) (Fin n) R) p.val.1 q.val.1 *
      (g.val : Matrix (Fin n) (Fin n) R) q.val.2 p.val.2) * MvPolynomial.X q
@[simp] theorem derivedParabolicAlgHom_X {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) (p : NilradicalIdx c) :
    derivedParabolicAlgHom g (MvPolynomial.X p) = ∑ q : NilradicalIdx c, MvPolynomial.C
      (((g⁻¹).val : Matrix (Fin n) (Fin n) R) p.val.1 q.val.1 *
        (g.val : Matrix (Fin n) (Fin n) R) q.val.2 p.val.2) * MvPolynomial.X q := by
  simp [derivedParabolicAlgHom]
theorem derivedParabolicAlgHom_C {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) (r : R) :
    derivedParabolicAlgHom g (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [derivedParabolicAlgHom]

private theorem derivedParabolicAlgHom_one {c : Composition n} {R : Type*} [CommRing R] :
    derivedParabolicAlgHom (1 : derivedParabolicSubgroup c R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext; intro p
  simp only [derivedParabolicAlgHom_X, AlgHom.id_apply, inv_one, OneMemClass.coe_one,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hne : p.val.1 ≠ q.val.1 ∨ q.val.2 ≠ p.val.2 := by
      by_contra h; push Not at h; exact hqp (Subtype.ext (Prod.ext h.1.symm h.2))
    rcases hne with h1 | h1 <;> simp [h1]
  · simp

private theorem derivedParabolicAlgHom_mul {c : Composition n} {R : Type*} [CommRing R]
    (g h : derivedParabolicSubgroup c R) :
    derivedParabolicAlgHom (g * h) =
      (derivedParabolicAlgHom g).comp (derivedParabolicAlgHom h) := by
  apply MvPolynomial.algHom_ext; intro p
  simp only [AlgHom.comp_apply, derivedParabolicAlgHom_X, map_sum, map_mul,
    derivedParabolicAlgHom_C]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; congr 2
  have hgbt : (g.val : Matrix (Fin n) (Fin n) R).BlockTriangular c.index :=
    fun _ _ h ↦ g.property.1 _ _ h
  have hginv : ((g⁻¹).val : Matrix (Fin n) (Fin n) R).BlockTriangular c.index :=
    fun _ _ h ↦ (g⁻¹).property.1 _ _ h
  have hmul_inv : (((g * h)⁻¹).val : Matrix (Fin n) (Fin n) R) =
      ((h⁻¹).val : Matrix (Fin n) (Fin n) R) * ((g⁻¹).val : Matrix (Fin n) (Fin n) R) := by
    rw [mul_inv_rev]; rfl
  have hmul : ((g * h).val : Matrix (Fin n) (Fin n) R) =
      (g.val : Matrix (Fin n) (Fin n) R) * (h.val : Matrix (Fin n) (Fin n) R) := rfl
  rw [hmul_inv, hmul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  rw [sum_eq_sum_subtype (fun ij : Fin n × Fin n ↦ c.index ij.1 < c.index ij.2) _ fun ij hij ↦ by
    have hle : c.index ij.2 ≤ c.index ij.1 := not_lt.mp hij
    by_cases h1 : c.index r.val.1 < c.index ij.1
    · rw [hginv h1]; ring
    · rw [hgbt (lt_of_le_of_lt (hle.trans (not_lt.mp h1)) r.property)]; ring]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contragredient `MulSemiringAction` of `derivedParabolicSubgroup c R` on
`MvPolynomial (NilradicalIdx c) R`. -/
noncomputable instance instMulSemiringActionDerivedParabolicMvPolynomial
    {c : Composition n} {R : Type*} [CommRing R] :
    MulSemiringAction (derivedParabolicSubgroup c R) (MvPolynomial (NilradicalIdx c) R) where
  smul g f := derivedParabolicAlgHom g f
  one_smul f := by change derivedParabolicAlgHom 1 f = f; rw [derivedParabolicAlgHom_one]; rfl
  mul_smul g h f := by
    change derivedParabolicAlgHom (g * h) f = derivedParabolicAlgHom g (derivedParabolicAlgHom h f)
    rw [derivedParabolicAlgHom_mul]; rfl
  smul_zero g := map_zero (derivedParabolicAlgHom g)
  smul_add g f₁ f₂ := map_add (derivedParabolicAlgHom g) f₁ f₂
  smul_one g := map_one (derivedParabolicAlgHom g)
  smul_mul g f₁ f₂ := map_mul (derivedParabolicAlgHom g) f₁ f₂

/-- Scalar commutativity for the `derivedParabolicSubgroup c R`-action on polynomials. -/
instance instSMulCommClassDerivedParabolicMvPolynomial
    {c : Composition n} {R : Type*} [CommRing R] :
    SMulCommClass (derivedParabolicSubgroup c R) R (MvPolynomial (NilradicalIdx c) R) where
  smul_comm g r f := map_smul (derivedParabolicAlgHom g) r f

/-- Evaluating `g • f` at `x : NilradicalIdx c → R` agrees with evaluating `f` at `g⁻¹ • x`. -/
theorem eval_derivedParabolic_smul {c : Composition n} {R : Type*} [CommRing R]
    (g : derivedParabolicSubgroup c R) (x : NilradicalIdx c → R)
    (f : MvPolynomial (NilradicalIdx c) R) :
    MvPolynomial.eval x (g • f) = MvPolynomial.eval (g⁻¹ • x) f := by
  change (MvPolynomial.aeval x).comp (derivedParabolicAlgHom g) f = MvPolynomial.aeval (g⁻¹ • x) f
  congr 1; apply MvPolynomial.algHom_ext; intro p
  simp only [AlgHom.comp_apply, derivedParabolicAlgHom_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [derivedParabolic_smul_apply, inv_inv, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  rw [sum_eq_sum_subtype (fun ij : Fin n × Fin n ↦ c.index ij.1 < c.index ij.2) _ fun ij hij ↦ by
    rw [nilradicalToMatrix_apply_of_le c R x (not_lt.mp hij), zero_mul, mul_zero]]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [nilradicalToMatrix_apply, dite_eq_left q.property]; ring

end ParabolicDerived

/-! ### Section 2: Neighbouring blocks and Benlolo--Sanderson invariants -/

section BenloloSanderson
variable {n : ℕ}

/-- Two block positions `p, q : Fin c.length` are neighbouring blocks if `p < q`,
`c.blocksFun p = c.blocksFun q`, and no intermediate block `r` (`p < r < q`) has that size. -/
def IsNeighbouringBlock (c : Composition n) (p q : Fin c.length) : Prop :=
  p < q ∧ c.blocksFun p = c.blocksFun q ∧
    ∀ r : Fin c.length, p < r → r < q → c.blocksFun r ≠ c.blocksFun p
/-- Decidability of `IsNeighbouringBlock`. -/
instance instDecidableIsNeighbouringBlock (c : Composition n) (p q : Fin c.length) :
    Decidable (IsNeighbouringBlock c p q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ : Fin c.length, _))
/-- Definitional characterization of `IsNeighbouringBlock`. -/
theorem isNeighbouringBlock_def (c : Composition n) (p q : Fin c.length) :
    IsNeighbouringBlock c p q ↔ p < q ∧ c.blocksFun p = c.blocksFun q ∧
      ∀ r : Fin c.length, p < r → r < q → c.blocksFun r ≠ c.blocksFun p := Iff.rfl
/-- The left endpoint of a neighbouring block pair is uniquely determined by the right endpoint. -/
theorem IsNeighbouringBlock.eq_left_of_eq_right {c : Composition n} {p₁ p₂ q : Fin c.length}
    (h₁ : IsNeighbouringBlock c p₁ q) (h₂ : IsNeighbouringBlock c p₂ q) : p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exact absurd (h₂.2.1.trans h₁.2.1.symm) (h₁.2.2 p₂ hlt h₂.1)
  · exact heq
  · exact absurd (h₁.2.1.trans h₂.2.1.symm) (h₂.2.2 p₁ hgt h₁.1)
/-- The right endpoint of a neighbouring block pair is uniquely determined by the left endpoint. -/
theorem IsNeighbouringBlock.eq_right_of_eq_left {c : Composition n} {p q₁ q₂ : Fin c.length}
    (h₁ : IsNeighbouringBlock c p q₁) (h₂ : IsNeighbouringBlock c p q₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact absurd h₁.2.1.symm (h₂.2.2 q₁ h₁.1 hlt)
  · exact heq
  · exact absurd h₂.2.1.symm (h₁.2.2 q₂ h₂.1 hgt)

/-- Untruncated cardinality identity: the number of neighbouring block pairs plus the number of
distinct block sizes equals `c.length`. -/
theorem card_neighbouringBlock (c : Composition n) :
    (Finset.univ.filter fun pq : Fin c.length × Fin c.length ↦
      IsNeighbouringBlock c pq.1 pq.2).card + (Finset.univ.image c.blocksFun).card = c.length := by
  let S := Finset.univ.filter fun pq : Fin c.length × Fin c.length ↦ IsNeighbouringBlock c pq.1 pq.2
  let T := Finset.univ.filter fun q : Fin c.length ↦ ∃ p < q, c.blocksFun p = c.blocksFun q
  let F := Finset.univ.filter fun q : Fin c.length ↦ ∀ p < q, c.blocksFun p ≠ c.blocksFun q
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun pq _ ↦ pq.2)
      (fun pq hpq ↦ let h := (Finset.mem_filter.mp hpq).2;
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pq.1, h.1, h.2.1⟩)
      (fun _ h1 _ h2 heq ↦ Prod.ext
        ((Finset.mem_filter.mp h1).2.eq_left_of_eq_right (heq ▸ (Finset.mem_filter.mp h2).2)) heq)
      (fun q hq ↦ ?_)
    obtain ⟨p₀, hp₀lt, hp₀eq⟩ := (Finset.mem_filter.mp hq).2
    let P := Finset.univ.filter fun p : Fin c.length ↦ p < q ∧ c.blocksFun p = c.blocksFun q
    have hPne : P.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀lt, hp₀eq⟩⟩
    obtain ⟨hplt, hpeq⟩ := (Finset.mem_filter.mp (Finset.max'_mem P hPne)).2
    refine ⟨(P.max' hPne, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hplt, hpeq,
      fun r hpr hrq hr ↦ absurd (Finset.le_max' P r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrq, hr.trans hpeq⟩)) (not_le.mpr hpr)⟩, rfl⟩
  have hFI : F.card = (Finset.univ.image c.blocksFun).card := by
    refine Finset.card_bij (fun q _ ↦ c.blocksFun q)
      (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun q₁ h1 q₂ h2 heq ↦ by
        rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
        · exact absurd heq ((Finset.mem_filter.mp h2).2 q₁ hlt)
        · rfl
        · exact absurd heq.symm ((Finset.mem_filter.mp h1).2 q₂ hgt))
      (fun k hk ↦ ?_)
    obtain ⟨q₀, _, hq₀⟩ := Finset.mem_image.mp hk
    let Q := Finset.univ.filter fun q : Fin c.length ↦ c.blocksFun q = k
    have hQne : Q.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀⟩⟩
    have hqeq : c.blocksFun (Q.min' hQne) = k := (Finset.mem_filter.mp (Finset.min'_mem Q hQne)).2
    refine ⟨Q.min' hQne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp hpeq ↦
      absurd (Finset.min'_le Q p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq.trans hqeq⟩))
        (not_le.mpr hp)⟩, hqeq⟩
  have hF : F = Finset.univ.filter (fun q : Fin c.length ↦
      ¬ ∃ p < q, c.blocksFun p = c.blocksFun q) := by ext q; simp [F]
  rw [hST, ← hFI, hF, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Row index type `{a : Fin n // p ≤ c.index a ∧ c.index a < q}` for block pair `(p, q)`. -/
abbrev BsRowIdx (c : Composition n) (p q : Fin c.length) : Type :=
  {a : Fin n // p ≤ c.index a ∧ c.index a < q}
/-- Column index type `{b : Fin n // p < c.index b ∧ c.index b ≤ q}` for block pair `(p, q)`. -/
abbrev BsColIdx (c : Composition n) (p q : Fin c.length) : Type :=
  {b : Fin n // p < c.index b ∧ c.index b ≤ q}

/-- Canonical bijection `BsRowIdx c p q ≃ BsColIdx c p q` sending block `p` to block `q` and fixing
all intermediate blocks `p < r < q`. -/
def bsRowColEquiv (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    BsRowIdx c p q ≃ BsColIdx c p q where
  toFun a := if h : c.index a.val = p then
    ⟨c.embedding q (Fin.cast hpq_eq (Fin.cast (congrArg c.blocksFun h) (c.invEmbedding a.val))),
      by simp [hpq_lt]⟩
    else ⟨a.val, lt_of_le_of_ne a.property.1 (Ne.symm h), le_of_lt a.property.2⟩
  invFun b := if h : c.index b.val = q then
    ⟨c.embedding p
        (Fin.cast hpq_eq.symm (Fin.cast (congrArg c.blocksFun h) (c.invEmbedding b.val))),
      by simp [hpq_lt]⟩
    else ⟨b.val, le_of_lt b.property.1, lt_of_le_of_ne b.property.2 h⟩
  left_inv a := by
    by_cases h : c.index a.val = p
    · apply Subtype.ext; apply Fin.ext
      dsimp only; rw [dite_eq_left h]
      simp only [c.index_embedding, ↓reduceDIte, c.coe_embedding, Fin.val_cast,
        c.invEmbedding_comp, ← congrArg Fin.val h]
      exact congrArg Fin.val (c.embedding_comp_inv a.val)
    · simp [dite_eq_right h, dite_eq_right (ne_of_lt a.property.2)]
  right_inv b := by
    by_cases h : c.index b.val = q
    · apply Subtype.ext; apply Fin.ext
      dsimp only; rw [dite_eq_left h]
      simp only [c.index_embedding, ↓reduceDIte, c.coe_embedding, Fin.val_cast,
        c.invEmbedding_comp, ← congrArg Fin.val h]
      exact congrArg Fin.val (c.embedding_comp_inv b.val)
    · simp [dite_eq_right h, dite_eq_right (ne_of_gt b.property.1)]
@[simp] theorem index_bsRowColEquiv_of_eq (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {a : BsRowIdx c p q} (ha : c.index a.val = p) :
    c.index (bsRowColEquiv c hpq_lt hpq_eq a).val = q := by simp [bsRowColEquiv, dite_eq_left ha]
@[simp] theorem bsRowColEquiv_apply_of_gt (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {a : BsRowIdx c p q} (ha : p < c.index a.val) :
    (bsRowColEquiv c hpq_lt hpq_eq a).val = a.val := by
  simp [bsRowColEquiv, dite_eq_right (ne_of_gt ha)]
@[simp] theorem bsRowColEquiv_symm_apply_of_lt (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {b : BsColIdx c p q} (hb : c.index b.val < q) :
    ((bsRowColEquiv c hpq_lt hpq_eq).symm b).val = b.val := by
  simp [bsRowColEquiv, dite_eq_right (ne_of_lt hb)]
/-- A row index `a` agrees with `bsRowColEquiv a'` iff `p < c.index a.val` and `a = a'`. -/
theorem eq_bsRowColEquiv_iff (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) (a a' : BsRowIdx c p q) :
    a.val = (bsRowColEquiv c hpq_lt hpq_eq a').val ↔ p < c.index a.val ∧ a = a' := by
  constructor
  · intro heq
    by_cases h' : c.index a'.val = p
    · exact absurd (by rw [heq, index_bsRowColEquiv_of_eq c hpq_lt hpq_eq h'])
        (ne_of_lt a.property.2)
    · have hgt : p < c.index a'.val := lt_of_le_of_ne a'.property.1 (Ne.symm h')
      rw [bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq hgt] at heq
      exact ⟨Subtype.ext heq ▸ hgt, Subtype.ext heq⟩
  · rintro ⟨hgt, rfl⟩; rw [bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq hgt]

/-- Shift degree `∑_{r ∈ (p, q)} (c_r - c_p)` of the Benlolo--Sanderson polynomial. -/
def bsShiftDeg (c : Composition n) (p q : Fin c.length) : ℕ :=
  ∑ r ∈ Finset.Ioo p q, (c.blocksFun r - c.blocksFun p)
/-- Homogeneous degree `∑_{r ∈ [p, q)} min(c_r, c_p)` of the Benlolo--Sanderson polynomial. -/
def bsHomogDeg (c : Composition n) (p q : Fin c.length) : ℕ :=
  ∑ r ∈ Finset.Ico p q, min (c.blocksFun r) (c.blocksFun p)

private def bsRowIdxSigmaEquiv (c : Composition n) (p q : Fin c.length) :
    BsRowIdx c p q ≃ Σ r : Finset.Ico p q, Fin (c.blocksFun r.val) where
  toFun a := ⟨⟨c.index a.val, Finset.mem_Ico.mpr a.property⟩, c.invEmbedding a.val⟩
  invFun x :=
    ⟨c.embedding x.1.val x.2, by simpa [c.index_embedding] using Finset.mem_Ico.mp x.1.property⟩
  left_inv a := Subtype.ext (c.embedding_comp_inv a.val)
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, j⟩
    refine Sigma.ext (Subtype.ext (c.index_embedding r j)) ?_
    exact (Fin.heq_ext_iff (congrArg c.blocksFun (c.index_embedding r j))).mpr
      (c.invEmbedding_comp r j)

/-- The shift degree and homogeneous degree sum to `Fintype.card (BsRowIdx c p q)`. -/
theorem bsShiftDeg_add_bsHomogDeg (c : Composition n) (p q : Fin c.length) :
    bsShiftDeg c p q + bsHomogDeg c p q = Fintype.card (BsRowIdx c p q) := by
  rw [Fintype.card_congr (bsRowIdxSigmaEquiv c p q), Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_coe_sort]
  by_cases hpq : p < q
  · have hIco : Finset.Ico p q = insert p (Finset.Ioo p q) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp_left Eq.symm |>.imp_right (⟨·, h2⟩),
        fun h ↦ h.elim (fun hr ↦ ⟨hr ▸ le_rfl, hr ▸ hpq⟩) (fun ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩)⟩
    have hp : p ∉ Finset.Ioo p q := by simp
    rw [bsShiftDeg, bsHomogDeg, hIco, Finset.sum_insert hp, Finset.sum_insert hp, min_self,
      ← add_assoc, add_comm (∑ r ∈ Finset.Ioo p q, _), add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by omega
  · simp [bsShiftDeg, bsHomogDeg, Finset.Ioo_eq_empty hpq, Finset.Ico_eq_empty hpq]

/-- The Benlolo--Sanderson polynomial matrix attached to `A : Matrix (Fin n) (Fin n) R`. -/
noncomputable def bsMatrix (c : Composition n) {R : Type*} [CommRing R] {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (BsRowIdx c p q) (BsRowIdx c p q) (Polynomial R) :=
  Matrix.of fun a a' ↦
    (if a.val = (bsRowColEquiv c hpq_lt hpq_eq a').val then Polynomial.X else 0) +
      Polynomial.C (A a.val (bsRowColEquiv c hpq_lt hpq_eq a').val)
@[simp] theorem bsMatrix_apply (c : Composition n) {R : Type*} [CommRing R] {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) (A : Matrix (Fin n) (Fin n) R)
    (a a' : BsRowIdx c p q) :
    bsMatrix c hpq_lt hpq_eq A a a' =
      (if a.val = (bsRowColEquiv c hpq_lt hpq_eq a').val then Polynomial.X else 0) +
        Polynomial.C (A a.val (bsRowColEquiv c hpq_lt hpq_eq a').val) := rfl
/-- Mapping `bsMatrix` through `Polynomial.mapRingHom φ` equals `bsMatrix` of `A.map φ`. -/
theorem bsMatrix_map (c : Composition n) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    (A : Matrix (Fin n) (Fin n) R) :
    (bsMatrix c hpq_lt hpq_eq A).map (Polynomial.mapRingHom φ) =
      bsMatrix c hpq_lt hpq_eq (A.map φ) := by
  apply Matrix.ext; intro a a'
  simp only [Matrix.map_apply, bsMatrix_apply, Polynomial.coe_mapRingHom]
  rw [Polynomial.map_add, Polynomial.map_C]
  congr 1; split_ifs <;> simp

/-- Universal Benlolo--Sanderson matrix over `Polynomial (MvPolynomial (NilradicalIdx c) R)`. -/
noncomputable def bsUniversalMatrix (c : Composition n) (R : Type*) [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    Matrix (BsRowIdx c p q) (BsRowIdx c p q) (Polynomial (MvPolynomial (NilradicalIdx c) R)) :=
  bsMatrix c hpq_lt hpq_eq (nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R) MvPolynomial.X)

/-- Benlolo--Sanderson invariant polynomial for an equal-size block pair `(p, q)` with `p < q`. -/
noncomputable def benloloSandersonPoly (c : Composition n) (R : Type*) [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    MvPolynomial (NilradicalIdx c) R :=
  (bsUniversalMatrix c R hpq_lt hpq_eq).det.coeff (bsShiftDeg c p q)
/-- Definitional unfolding of `benloloSandersonPoly`. -/
theorem benloloSandersonPoly_def (c : Composition n) (R : Type*) [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    benloloSandersonPoly c R hpq_lt hpq_eq =
      (bsUniversalMatrix c R hpq_lt hpq_eq).det.coeff (bsShiftDeg c p q) := rfl
/-- Evaluating `benloloSandersonPoly` at `x` computes the `bsShiftDeg`-th coefficient of
`(bsMatrix ... (nilradicalToMatrix c R x)).det`. -/
theorem eval_benloloSandersonPoly (c : Composition n) {R : Type*} [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    (x : NilradicalIdx c → R) :
    MvPolynomial.eval x (benloloSandersonPoly c R hpq_lt hpq_eq) =
      (bsMatrix c hpq_lt hpq_eq (nilradicalToMatrix c R x)).det.coeff
        (bsShiftDeg c p q) := by
  rw [benloloSandersonPoly, bsUniversalMatrix]
  have hmap := RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.eval x))
    (bsMatrix c hpq_lt hpq_eq
      (nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R) MvPolynomial.X))
  rw [RingHom.mapMatrix_apply, bsMatrix_map, Polynomial.coe_mapRingHom] at hmap
  have hmat : (nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R) MvPolynomial.X).map
      (MvPolynomial.eval x) = nilradicalToMatrix c R x := by
    ext i j; simp only [Matrix.map_apply, nilradicalToMatrix_apply]; split_ifs <;> simp
  rw [hmat] at hmap; rw [← Polynomial.coeff_map, hmap]

/-! #### Hall counting, vanishing, and perturbation invariance -/

private def IsGoodBsPerm (c : Composition n) {p q : Fin c.length}
    (σ : Equiv.Perm (BsRowIdx c p q)) : Prop :=
  ∀ a : BsRowIdx c p q, p < c.index a.val → p < c.index (σ a).val →
    c.index a.val ≤ c.index (σ a).val ∧ (c.index (σ a).val = c.index a.val → σ a = a)

private instance instDecidableIsGoodBsPerm (c : Composition n) {p q : Fin c.length}
    (σ : Equiv.Perm (BsRowIdx c p q)) : Decidable (IsGoodBsPerm c σ) :=
  inferInstanceAs (Decidable (∀ _ : BsRowIdx c p q, _))

private theorem card_filter_index_bsRowIdx (c : Composition n) {p q r : Fin c.length}
    (hr1 : p ≤ r) (hr2 : r < q) :
    (Finset.univ.filter fun a : BsRowIdx c p q ↦ c.index a.val = r).card = c.blocksFun r := by
  rw [← Fintype.card_fin (c.blocksFun r), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (a : BsRowIdx c p q) ha ↦ Fin.cast (congrArg c.blocksFun (Finset.mem_filter.mp ha).2)
      (c.invEmbedding a.val))
    (fun _ _ ↦ Finset.mem_univ _) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    (fun j _ ↦ ⟨⟨c.embedding r j, by simpa [c.index_embedding] using And.intro hr1 hr2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.index_embedding r j⟩, Fin.ext (by simp)⟩)
  have h1 : c.index a₁.val = r := (Finset.mem_filter.mp ha₁).2
  have h2 : c.index a₂.val = r := (Finset.mem_filter.mp ha₂).2
  have hval : (c.invEmbedding a₁.val : ℕ) = (c.invEmbedding a₂.val : ℕ) := by
    simpa [Fin.val_cast] using congrArg Fin.val heq
  apply Subtype.ext; apply Fin.ext
  have hc1 := congrArg Fin.val (c.embedding_comp_inv a₁.val)
  have hc2 := congrArg Fin.val (c.embedding_comp_inv a₂.val)
  simp only [c.coe_embedding, h1, h2] at hc1 hc2; omega

private theorem bsShiftDeg_le_card_fixed (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) {σ : Equiv.Perm (BsRowIdx c p q)} (hσ : IsGoodBsPerm c σ) :
    bsShiftDeg c p q ≤
      (Finset.univ.filter fun a : BsRowIdx c p q ↦ p < c.index a.val ∧ σ a = a).card := by
  let F := Finset.univ.filter fun a : BsRowIdx c p q ↦ p < c.index a.val ∧ σ a = a
  have hbi : F = (Finset.Ioo p q).biUnion (fun r ↦
      Finset.univ.filter fun a : BsRowIdx c p q ↦ c.index a.val = r ∧ σ a = a) := by
    ext a; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ioo]
    exact ⟨fun ⟨hgt, hfix⟩ ↦ ⟨c.index a.val, ⟨hgt, a.property.2⟩, rfl, hfix⟩,
      fun ⟨r, ⟨hpr, _⟩, hr, hfix⟩ ↦ ⟨hr ▸ hpr, hfix⟩⟩
  rw [show F.card = _ from congrArg Finset.card hbi, Finset.card_biUnion (fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun a h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)), bsShiftDeg]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  obtain ⟨hpr, hrq⟩ := Finset.mem_Ioo.mp hr
  let B_r := Finset.univ.filter fun a : BsRowIdx c p q ↦ c.index a.val = r
  let F_r := Finset.univ.filter fun a : BsRowIdx c p q ↦ c.index a.val = r ∧ σ a = a
  let U_r := Finset.univ.filter fun a : BsRowIdx c p q ↦ c.index a.val = r ∧ σ a ≠ a
  let R_r := Finset.univ.filter fun a : BsRowIdx c p q ↦ r < c.index a.val
  let B_p := Finset.univ.filter fun a : BsRowIdx c p q ↦ c.index a.val = p
  have hFU : F_r.card + U_r.card = c.blocksFun r := by
    rw [show F_r = B_r.filter (fun a ↦ σ a = a) by ext; simp [F_r, B_r],
      show U_r = B_r.filter (fun a ↦ ¬ σ a = a) by ext; simp [U_r, B_r],
      Finset.card_filter_add_card_filter_not, card_filter_index_bsRowIdx c (le_of_lt hpr) hrq]
  have hBp : B_p.card = c.blocksFun p := card_filter_index_bsRowIdx c le_rfl hpq_lt
  have hdisjUR : Disjoint U_r R_r := Finset.disjoint_left.mpr fun a h1 h2 ↦
    ne_of_lt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1.symm
  have hdisjBpR : Disjoint B_p R_r := Finset.disjoint_left.mpr fun a h1 h2 ↦
    not_lt.mpr (le_of_lt hpr) ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
  have himg : (U_r ∪ R_r).image σ ⊆ B_p ∪ R_r := by
    intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; rw [Finset.mem_union]
    by_cases hσp : c.index (σ a).val = p
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσp⟩)
    · right
      have hσgt : p < c.index (σ a).val := lt_of_le_of_ne (σ a).property.1 (Ne.symm hσp)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp ha with haU | haR
      · obtain ⟨har, hne⟩ := (Finset.mem_filter.mp haU).2
        have hgood := hσ a (har ▸ hpr) hσgt
        exact lt_of_le_of_ne (har ▸ hgood.1) fun heq ↦ hne (hgood.2 (heq.symm.trans har.symm))
      · have har : r < c.index a.val := (Finset.mem_filter.mp haR).2
        exact lt_of_lt_of_le har (hσ a (lt_trans hpr har) hσgt).1
  have hcard_le : U_r.card + R_r.card ≤ B_p.card + R_r.card := by
    rw [← Finset.card_union_of_disjoint hdisjUR, ← Finset.card_union_of_disjoint hdisjBpR,
      ← Finset.card_image_of_injective (U_r ∪ R_r) σ.injective]
    exact Finset.card_le_card himg
  change c.blocksFun r - c.blocksFun p ≤ F_r.card; rw [hBp] at hcard_le; omega

private theorem bsMatrix_add_prod_coeff {R : Type*} [CommRing R] (c : Composition n)
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, c.index j ≤ c.index i → A i j = 0)
    {E : Matrix (BsRowIdx c p q) (BsRowIdx c p q) R}
    (hE : ∀ a a' : BsRowIdx c p q, p < c.index a.val →
      c.index (bsRowColEquiv c hpq_lt hpq_eq a').val < q → E a a' = 0)
    (σ : Equiv.Perm (BsRowIdx c p q)) :
    (∀ d < bsShiftDeg c p q,
      (∏ a, (bsMatrix c hpq_lt hpq_eq A +
        (Polynomial.X : Polynomial R) • E.map Polynomial.C) a (σ a)).coeff d = 0) ∧
      (∏ a, (bsMatrix c hpq_lt hpq_eq A +
        (Polynomial.X : Polynomial R) • E.map Polynomial.C) a (σ a)).coeff (bsShiftDeg c p q) =
        let F := Finset.univ.filter fun a : BsRowIdx c p q ↦ p < c.index a.val ∧ σ a = a
        if IsGoodBsPerm c σ ∧ F.card = bsShiftDeg c p q then
          ∏ a ∈ Fᶜ, A a.val (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val
        else 0 := by
  let M' := bsMatrix c hpq_lt hpq_eq A + (Polynomial.X : Polynomial R) • E.map Polynomial.C
  let F := Finset.univ.filter fun a : BsRowIdx c p q ↦ p < c.index a.val ∧ σ a = a
  change (∀ d < bsShiftDeg c p q, (∏ a, M' a (σ a)).coeff d = 0) ∧
    (∏ a, M' a (σ a)).coeff (bsShiftDeg c p q) =
      if IsGoodBsPerm c σ ∧ F.card = bsShiftDeg c p q then
        ∏ a ∈ Fᶜ, A a.val (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val
      else 0
  by_cases hgood : IsGoodBsPerm c σ
  · have hFge : bsShiftDeg c p q ≤ F.card := bsShiftDeg_le_card_fixed c hpq_lt hgood
    have hprod : ∏ a : BsRowIdx c p q, M' a (σ a) = Polynomial.X ^ F.card *
        ∏ a ∈ Fᶜ, (Polynomial.C (A a.val (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val) +
          Polynomial.X * Polynomial.C (E a (σ a))) := by
      rw [← Finset.prod_mul_prod_compl F]; congr 1
      · calc ∏ a ∈ F, M' a (σ a) = ∏ _a ∈ F, Polynomial.X := Finset.prod_congr rfl fun a ha ↦ by
              obtain ⟨hgt, hfix⟩ := (Finset.mem_filter.mp ha).2
              have hβ : (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val = a.val := by
                rw [hfix, bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq hgt]
              have hE0 : E a (σ a) = 0 := hE a (σ a) hgt (by rw [hβ]; exact a.property.2)
              have hA0 : A a.val a.val = 0 := hA _ _ le_rfl
              simp [M', hβ, hE0, hA0]
          _ = Polynomial.X ^ F.card := Finset.prod_const _
      · refine Finset.prod_congr rfl fun a ha ↦ ?_
        have hnotF : ¬ (p < c.index a.val ∧ σ a = a) := by simpa [F] using ha
        have hne : a.val ≠ (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val := by
          rw [ne_eq, eq_bsRowColEquiv_iff]; exact fun ⟨hgt, heq⟩ ↦ hnotF ⟨hgt, heq.symm⟩
        simp [M', hne]
    refine ⟨fun d hd ↦ ?_, ?_⟩
    · rw [hprod, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr (lt_of_lt_of_le hd hFge))]
    · rw [hprod, Polynomial.coeff_X_pow_mul']
      rcases eq_or_lt_of_le hFge with heq | hlt
      · rw [heq, ite_eq_left le_rfl, Nat.sub_self, ite_eq_left ⟨hgood, rfl⟩,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp
      · rw [ite_eq_right (not_le.mpr hlt), ite_eq_right (fun h ↦ ne_of_gt hlt h.2)]
  · have hgood' := hgood; simp only [IsGoodBsPerm, not_forall] at hgood'
    obtain ⟨a, ha_gt, hσa_gt, hbad⟩ := hgood'
    have hβ : (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val = (σ a).val :=
      bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq hσa_gt
    have hE0 : E a (σ a) = 0 := hE a (σ a) ha_gt (by rw [hβ]; exact (σ a).property.2)
    have hne : a ≠ σ a := fun heq ↦ hbad ⟨by rw [← heq], fun _ ↦ heq.symm⟩
    have hle : c.index (σ a).val ≤ c.index a.val := by
      by_contra hlt; push Not at hlt
      exact hbad ⟨le_of_lt hlt, fun heq ↦ absurd heq (ne_of_gt hlt)⟩
    have hne_val : a.val ≠ (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val := by
      rw [hβ]; exact fun h ↦ hne (Subtype.ext h)
    have hA0 : A a.val (bsRowColEquiv c hpq_lt hpq_eq (σ a)).val = 0 := by rw [hβ]; exact hA _ _ hle
    have hM'0 : M' a (σ a) = 0 := by simp [M', hne_val, hA0, hE0]
    rw [Finset.prod_eq_zero (f := fun b ↦ M' b (σ b)) (Finset.mem_univ a) hM'0]
    exact ⟨fun _ _ ↦ by simp, by simp [hgood]⟩

/-- Hall vanishing theorem: every `Polynomial.X`-coefficient of
`(bsMatrix c hpq_lt hpq_eq A + X • E.map C).det` of degree `< bsShiftDeg c p q` is zero. -/
theorem coeff_det_bsMatrix_add_X_mul_eq_zero_of_lt (c : Composition n) {R : Type*} [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, c.index j ≤ c.index i → A i j = 0)
    {E : Matrix (BsRowIdx c p q) (BsRowIdx c p q) R}
    (hE : ∀ a a' : BsRowIdx c p q, p < c.index a.val →
      c.index (bsRowColEquiv c hpq_lt hpq_eq a').val < q → E a a' = 0)
    {d : ℕ} (hd : d < bsShiftDeg c p q) :
    (bsMatrix c hpq_lt hpq_eq A +
      (Polynomial.X : Polynomial R) • E.map Polynomial.C).det.coeff d = 0 := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [Polynomial.coeff_intCast_mul, prod_perm_swap σ,
    (bsMatrix_add_prod_coeff c hpq_lt hpq_eq hA hE σ⁻¹).1 d hd, mul_zero]

/-- Perturbation invariance theorem: the `bsShiftDeg c p q`-th `Polynomial.X`-coefficient of
`(bsMatrix c hpq_lt hpq_eq A + X • E.map C).det` equals that of `(bsMatrix c hpq_lt hpq_eq A).det`.
-/
theorem coeff_det_bsMatrix_add_X_mul_eq (c : Composition n) {R : Type*} [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, c.index j ≤ c.index i → A i j = 0)
    {E : Matrix (BsRowIdx c p q) (BsRowIdx c p q) R}
    (hE : ∀ a a' : BsRowIdx c p q, p < c.index a.val →
      c.index (bsRowColEquiv c hpq_lt hpq_eq a').val < q → E a a' = 0) :
    (bsMatrix c hpq_lt hpq_eq A +
        (Polynomial.X : Polynomial R) • E.map Polynomial.C).det.coeff (bsShiftDeg c p q) =
      (bsMatrix c hpq_lt hpq_eq A).det.coeff (bsShiftDeg c p q) := by
  rw [Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.coeff_intCast_mul, Polynomial.coeff_intCast_mul, prod_perm_swap σ,
    prod_perm_swap σ]
  have h1 := (bsMatrix_add_prod_coeff c hpq_lt hpq_eq hA hE σ⁻¹).2
  have h0 := (bsMatrix_add_prod_coeff c hpq_lt hpq_eq hA (E := 0) (fun _ _ _ _ ↦ rfl) σ⁻¹).2
  have h0' : bsMatrix c hpq_lt hpq_eq A +
      (Polynomial.X : Polynomial R) • (0 : Matrix _ _ R).map Polynomial.C =
      bsMatrix c hpq_lt hpq_eq A := by
    rw [Matrix.map_zero Polynomial.C (map_zero _), smul_zero, add_zero]
  rw [h0'] at h0
  rw [h1, h0]

/-! #### Invariance under `derivedParabolicSubgroup c R` -/

private theorem bsMatrix_conj_eq_add_X_mul (c : Composition n) {S : Type*} [CommRing S]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    {G Ginv Xmat : Matrix (Fin n) (Fin n) S} (hGGinv : G * Ginv = 1)
    (hGbt : G.BlockTriangular c.index) (hGinv_bt : Ginv.BlockTriangular c.index)
    (hXstrict : ∀ i j, c.index j ≤ c.index i → Xmat i j = 0) :
    let β := bsRowColEquiv c hpq_lt hpq_eq
    let U := G.submatrix (Subtype.val : BsRowIdx c p q → Fin n) Subtype.val
    let Vinv := Ginv.submatrix (fun a : BsRowIdx c p q ↦ (β a).val) (fun a ↦ (β a).val)
    ∃ E : Matrix (BsRowIdx c p q) (BsRowIdx c p q) S,
      (∀ a a' : BsRowIdx c p q, p < c.index a.val → c.index (β a').val < q → E a a' = 0) ∧
      U.map Polynomial.C * bsMatrix c hpq_lt hpq_eq (Ginv * Xmat * G) * Vinv.map Polynomial.C =
        bsMatrix c hpq_lt hpq_eq Xmat + (Polynomial.X : Polynomial S) • E.map Polynomial.C := by
  intro β U Vinv
  let J₀ : Matrix (BsRowIdx c p q) (BsRowIdx c p q) S :=
    Matrix.of fun a a' ↦ if a.val = (β a').val then 1 else 0
  refine ⟨U * J₀ * Vinv - J₀, ?_, ?_⟩
  · intro a a' ha ha'
    have ha'_gt : p < c.index a'.val := lt_of_le_of_ne a'.property.1 fun heq ↦
      ne_of_lt ha' (index_bsRowColEquiv_of_eq c hpq_lt hpq_eq heq.symm)
    have hβa' : (β a').val = a'.val := bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq ha'_gt
    rw [Matrix.sub_apply, sub_eq_zero]
    have hLHS : (U * J₀ * Vinv) a a' =
        ∑ k : BsRowIdx c p q,
          if p < c.index k.val then G a.val k.val * Ginv k.val a'.val else 0 := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : p < c.index k.val
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · have hβk : (β k).val = k.val := bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq hk
          simp [U, Vinv, J₀, hβk, hβa']
        · intro k' _ hk'
          have hne : k.val ≠ (β k').val := by
            simp only [β, ne_eq, eq_bsRowColEquiv_iff]; exact fun ⟨_, h⟩ ↦ hk' h.symm
          simp [J₀, hne]
        · simp
      · rw [ite_eq_right hk]; refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hne : k.val ≠ (β k').val := by
          simp only [β, ne_eq, eq_bsRowColEquiv_iff]; exact fun ⟨h, _⟩ ↦ hk h
        simp [J₀, hne]
    rw [hLHS]
    have h1 : (G * Ginv) a.val a'.val = J₀ a a' := by rw [hGGinv, Matrix.one_apply]; simp [J₀, hβa']
    rw [← h1, Matrix.mul_apply]; symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin n ↦
        p < c.index i ∧ c.index i < q) (Finset.subset_univ _)]
    · rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun i hi ↦ ⟨i, le_of_lt (Finset.mem_filter.mp hi).2.1,
          (Finset.mem_filter.mp hi).2.2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun k hk ↦ ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hk).2, k.property.2⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hi
      rcases hi with hle | hge
      · rw [hGbt (lt_of_le_of_lt hle ha), zero_mul]
      · rw [hGinv_bt (lt_of_lt_of_le a'.property.2 hge), mul_zero]
  · have hXG : ∀ i j, c.index j ≤ c.index i → (Xmat * G) i j = 0 :=
      fun _ _ h ↦ strictBlockUpper_mul c hXstrict hGbt h
    have hGXG : ∀ i j, c.index j ≤ c.index i → (Ginv * Xmat * G) i j = 0 :=
      fun _ _ h ↦ strictBlockUpper_mul c
        (fun _ _ h' ↦ mul_strictBlockUpper c hGinv_bt hXstrict h') hGbt h
    have hY (a a' : BsRowIdx c p q) :
        (U * Matrix.of (fun (k₁ k₂ : BsRowIdx c p q) ↦ (Ginv * Xmat * G) k₁.val (β k₂).val) *
          Vinv) a a' = Xmat a.val (β a').val := by
      have h1 (b : BsColIdx c p q) :
          ∑ k₁ : BsRowIdx c p q, G a.val k₁.val * (Ginv * Xmat * G) k₁.val b.val =
            (Xmat * G) a.val b.val := by
        have hm : (G * (Ginv * Xmat * G)) a.val b.val = (Xmat * G) a.val b.val := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGGinv, Matrix.one_mul]
        rw [← hm, Matrix.mul_apply,
          sum_eq_sum_subtype (fun i : Fin n ↦ p ≤ c.index i ∧ c.index i < q) _ fun i hi ↦ by
            simp only [not_and_or, not_le, not_lt] at hi
            rcases hi with hlt | hge
            · rw [hGbt (lt_of_lt_of_le hlt a.property.1), zero_mul]
            · rw [hGXG i b.val (b.property.2.trans hge), mul_zero]]
      change ∑ k₂ : BsRowIdx c p q,
          (∑ k₁ : BsRowIdx c p q, G a.val k₁.val * (Ginv * Xmat * G) k₁.val (β k₂).val) *
            Ginv (β k₂).val (β a').val = _
      simp_rw [h1]
      rw [Fintype.sum_equiv β _
        (fun b : BsColIdx c p q ↦ (Xmat * G) a.val b.val * Ginv b.val (β a').val)
        (fun _ ↦ rfl)]
      have hm : ((Xmat * G) * Ginv) a.val (β a').val = Xmat a.val (β a').val := by
        rw [Matrix.mul_assoc, hGGinv, Matrix.mul_one]
      rw [← hm, Matrix.mul_apply,
        sum_eq_sum_subtype (fun j : Fin n ↦ p < c.index j ∧ c.index j ≤ q) _ fun j hj ↦ by
          simp only [not_and_or, not_lt, not_le] at hj
          rcases hj with hle | hgt
          · rw [hXG a.val j (hle.trans a.property.1), zero_mul]
          · rw [hGinv_bt (lt_of_le_of_lt (β a').property.2 hgt), mul_zero]]
    have hsplit (A : Matrix (Fin n) (Fin n) S) :
        bsMatrix c hpq_lt hpq_eq A = (Polynomial.X : Polynomial S) • J₀.map Polynomial.C +
          (Matrix.of fun a a' ↦ A a.val (β a').val).map Polynomial.C := by
      apply Matrix.ext; intro a a'
      simp only [bsMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        J₀, Matrix.of_apply, smul_eq_mul, β]
      split_ifs <;> simp
    rw [hsplit (Ginv * Xmat * G), hsplit Xmat, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul]
    apply Matrix.ext; intro a a'
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.sub_apply, map_sub, Matrix.of_apply, hY a a']
    ring

/-- Every Benlolo--Sanderson polynomial is invariant under `derivedParabolicSubgroup c R`. -/
theorem benloloSandersonPoly_mem_fixedPoints (c : Composition n) (R : Type*) [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    benloloSandersonPoly c R hpq_lt hpq_eq ∈
      FixedPoints.subalgebra R (MvPolynomial (NilradicalIdx c) R)
        (derivedParabolicSubgroup c R) := by
  intro g
  let S := MvPolynomial (NilradicalIdx c) R
  let Xmat : Matrix (Fin n) (Fin n) S := nilradicalToMatrix c S MvPolynomial.X
  let G : Matrix (Fin n) (Fin n) S := (g.val : Matrix (Fin n) (Fin n) R).map MvPolynomial.C
  let Ginv : Matrix (Fin n) (Fin n) S := ((g⁻¹).val : Matrix (Fin n) (Fin n) R).map MvPolynomial.C
  have hGbt : G.BlockTriangular c.index :=
    fun i j hij ↦ by change MvPolynomial.C ((g.val : Matrix (Fin n) (Fin n) R) i j) = 0
                     rw [g.property.1 i j hij, map_zero]
  have hGinv_bt : Ginv.BlockTriangular c.index :=
    fun i j hij ↦ by change MvPolynomial.C (((g⁻¹).val : Matrix (Fin n) (Fin n) R) i j) = 0
                     rw [(g⁻¹).property.1 i j hij, map_zero]
  have hGdet (b : Fin c.length) : (G.submatrix (c.embedding b) (c.embedding b)).det = 1 := by
    change (MvPolynomial.C.mapMatrix ((g.val : Matrix (Fin n) (Fin n) R).submatrix
      (c.embedding b) (c.embedding b))).det = 1
    rw [← RingHom.map_det, g.property.2 b, map_one]
  have hGinv_det (b : Fin c.length) : (Ginv.submatrix (c.embedding b) (c.embedding b)).det = 1 := by
    change (MvPolynomial.C.mapMatrix (((g⁻¹).val : Matrix (Fin n) (Fin n) R).submatrix
      (c.embedding b) (c.embedding b))).det = 1
    rw [← RingHom.map_det, (g⁻¹).property.2 b, map_one]
  have hGGinv : G * Ginv = 1 := by
    rw [← Matrix.map_mul, ← Matrix.GeneralLinearGroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.map_one MvPolynomial.C (map_zero _) (map_one _)]
  have hXstrict : ∀ i j : Fin n, c.index j ≤ c.index i → Xmat i j = 0 :=
    fun _ _ hij ↦ nilradicalToMatrix_apply_of_le c S MvPolynomial.X hij
  have hmapX : Xmat.map (derivedParabolicAlgHom g).toRingHom = Ginv * Xmat * G := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hij : c.index i < c.index j
    · simp only [Xmat, nilradicalToMatrix_apply, dite_eq_left hij, derivedParabolicAlgHom_X]
      rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [← Fintype.sum_prod_type',
        sum_eq_sum_subtype (fun uv : Fin n × Fin n ↦ c.index uv.1 < c.index uv.2) _
          fun uv huv ↦ by
            rw [nilradicalToMatrix_apply_of_le c S MvPolynomial.X (not_lt.mp huv), zero_mul,
              mul_zero]]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [nilradicalToMatrix_apply, dite_eq_left q.property, G, Ginv, Matrix.map_apply,
        map_mul]
      ring
    · have hle : c.index j ≤ c.index i := not_lt.mp hij
      rw [hXstrict i j hle, map_zero, strictBlockUpper_mul c
        (fun _ _ h ↦ mul_strictBlockUpper c hGinv_bt hXstrict h) hGbt hle]
  have hsmul : g • benloloSandersonPoly c R hpq_lt hpq_eq =
      (bsMatrix c hpq_lt hpq_eq (Ginv * Xmat * G)).det.coeff (bsShiftDeg c p q) := by
    change (derivedParabolicAlgHom g).toRingHom
        ((bsMatrix c hpq_lt hpq_eq Xmat).det.coeff (bsShiftDeg c p q)) = _
    rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, RingHom.map_det,
      RingHom.mapMatrix_apply, bsMatrix_map, hmapX]
  rw [hsmul]
  obtain ⟨E, hE, hconj⟩ := bsMatrix_conj_eq_add_X_mul c hpq_lt hpq_eq hGGinv hGbt hGinv_bt hXstrict
  let β := bsRowColEquiv c hpq_lt hpq_eq
  have hUdet : ((G.submatrix (Subtype.val : BsRowIdx c p q → Fin n) Subtype.val).map
      Polynomial.C).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
      det_submatrix_index_pred_eq_one c (P := fun r ↦ p ≤ r ∧ r < q) hGbt hGdet, map_one]
  have hVdet : ((Ginv.submatrix (fun a : BsRowIdx c p q ↦ (β a).val) (fun a ↦ (β a).val)).map
      Polynomial.C).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.det_reindex_self β]
    have hre : Matrix.reindex β β (Ginv.submatrix (fun a ↦ (β a).val) (fun a ↦ (β a).val)) =
        Ginv.submatrix (Subtype.val : BsColIdx c p q → Fin n) Subtype.val := by ext; simp
    rw [hre, det_submatrix_index_pred_eq_one c (P := fun r ↦ p < r ∧ r ≤ q) hGinv_bt hGinv_det,
      map_one]
  have hdet : (bsMatrix c hpq_lt hpq_eq (Ginv * Xmat * G)).det =
      (bsMatrix c hpq_lt hpq_eq Xmat + (Polynomial.X : Polynomial S) • E.map Polynomial.C).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, hUdet, hVdet, one_mul, mul_one]
  rw [hdet, coeff_det_bsMatrix_add_X_mul_eq c hpq_lt hpq_eq hXstrict hE]; rfl

/-! #### Homogeneity and constant term -/

/-- `benloloSandersonPoly c R hpq_lt hpq_eq` is homogeneous of degree `bsHomogDeg c p q`. -/
theorem isHomogeneous_benloloSandersonPoly (c : Composition n) (R : Type*) [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    (benloloSandersonPoly c R hpq_lt hpq_eq).IsHomogeneous (bsHomogDeg c p q) := by
  rw [benloloSandersonPoly, bsUniversalMatrix, Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  let Xmat := nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R) MvPolynomial.X
  have hXstrict : ∀ i j : Fin n, c.index j ≤ c.index i → Xmat i j = 0 :=
    fun _ _ hij ↦ nilradicalToMatrix_apply_of_le c _ MvPolynomial.X hij
  rw [Polynomial.coeff_intCast_mul, prod_perm_swap σ]
  have h0 := (bsMatrix_add_prod_coeff c hpq_lt hpq_eq hXstrict (E := 0) (fun _ _ _ _ ↦ rfl) σ⁻¹).2
  have h0' : bsMatrix c hpq_lt hpq_eq Xmat +
      (Polynomial.X : Polynomial (MvPolynomial (NilradicalIdx c) R)) •
        (0 : Matrix _ _ _).map Polynomial.C = bsMatrix c hpq_lt hpq_eq Xmat := by
    rw [Matrix.map_zero Polynomial.C (map_zero _), smul_zero, add_zero]
  rw [h0'] at h0
  change (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (NilradicalIdx c) R) *
    (∏ a, bsMatrix c hpq_lt hpq_eq Xmat a (σ⁻¹ a)).coeff (bsShiftDeg c p q)).IsHomogeneous _
  rw [h0]; dsimp only; split_ifs with hcond
  · let F := Finset.univ.filter fun a : BsRowIdx c p q ↦ p < c.index a.val ∧ σ⁻¹ a = a
    have hcard : Fᶜ.card = bsHomogDeg c p q := by
      have h1 := F.card_compl; have h2 := bsShiftDeg_add_bsHomogDeg c p q
      have h3 : F.card = bsShiftDeg c p q := hcond.2; omega
    have hhom : (∏ a ∈ Fᶜ, Xmat a.val (bsRowColEquiv c hpq_lt hpq_eq (σ⁻¹ a)).val).IsHomogeneous
        (bsHomogDeg c p q) := by
      rw [show bsHomogDeg c p q = ∑ _a ∈ Fᶜ, 1 by simp [hcard]]
      refine MvPolynomial.IsHomogeneous.prod _ _ (fun _ ↦ 1) fun a _ ↦ ?_
      simp only [Xmat, nilradicalToMatrix_apply]; split_ifs
      · exact MvPolynomial.isHomogeneous_X R _
      · exact MvPolynomial.isHomogeneous_zero _ R 1
    rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (NilradicalIdx c) R) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) by simp]
    exact hhom.C_mul _
  · rw [mul_zero]; exact MvPolynomial.isHomogeneous_zero _ R _

/-- Every Benlolo--Sanderson polynomial has zero constant term. -/
theorem constantCoeff_benloloSandersonPoly (c : Composition n) (R : Type*) [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    MvPolynomial.constantCoeff (benloloSandersonPoly c R hpq_lt hpq_eq) = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  refine (isHomogeneous_benloloSandersonPoly c R hpq_lt hpq_eq).coeff_eq_zero ?_
  have hle : min (c.blocksFun p) (c.blocksFun p) ≤ bsHomogDeg c p q :=
    Finset.single_le_sum (f := fun r ↦ min (c.blocksFun r) (c.blocksFun p))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hpq_lt⟩)
  rw [min_self] at hle
  exact (lt_of_lt_of_le (c.one_le_blocksFun p) hle).ne

/-! #### Block evaluation theorem -/

/-- Top-row index subtype `{a : BsRowIdx c p q // (c.invEmbedding a.1 : ℕ) < c.blocksFun p}`. -/
abbrev BsTopIdx (c : Composition n) (p q : Fin c.length) : Type :=
  {a : BsRowIdx c p q // (c.invEmbedding a.val : ℕ) < c.blocksFun p}

/-- The top submatrix of `nilradicalToMatrix c R x` indexed by `BsTopIdx c p q`. -/
def bsTopSubmatrix (c : Composition n) {R : Type*} [CommRing R] {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) (x : NilradicalIdx c → R) :
    Matrix (BsTopIdx c p q) (BsTopIdx c p q) R :=
  Matrix.of fun a a' ↦ nilradicalToMatrix c R x a.val.val (bsRowColEquiv c hpq_lt hpq_eq a'.val).val
@[simp] theorem bsTopSubmatrix_apply (c : Composition n) {R : Type*} [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    (x : NilradicalIdx c → R) (a a' : BsTopIdx c p q) :
    bsTopSubmatrix c hpq_lt hpq_eq x a a' =
      nilradicalToMatrix c R x a.val.val (bsRowColEquiv c hpq_lt hpq_eq a'.val).val := rfl

private theorem index_gt_of_blocksFun_le_invEmbedding (c : Composition n) {p q : Fin c.length}
    {a : BsRowIdx c p q} (hge : c.blocksFun p ≤ (c.invEmbedding a.val : ℕ)) : p < c.index a.val :=
  lt_of_le_of_ne a.property.1 fun heq ↦ by
    have hlt : (c.invEmbedding a.val : ℕ) < c.blocksFun p :=
      congrArg c.blocksFun heq.symm ▸ (c.invEmbedding a.val).isLt
    omega

private def bsBotIdxSigmaEquiv (c : Composition n) (p q : Fin c.length) :
    {a : BsRowIdx c p q // ¬ (c.invEmbedding a.val : ℕ) < c.blocksFun p} ≃
      Σ r : Finset.Ioo p q, Fin (c.blocksFun r.val - c.blocksFun p) where
  toFun a :=
    have hge : c.blocksFun p ≤ (c.invEmbedding a.val.val : ℕ) := not_lt.mp a.property
    ⟨⟨c.index a.val.val,
        Finset.mem_Ioo.mpr ⟨index_gt_of_blocksFun_le_invEmbedding c hge, a.val.property.2⟩⟩,
      ⟨(c.invEmbedding a.val.val : ℕ) - c.blocksFun p,
        Nat.sub_lt_sub_right hge (c.invEmbedding a.val.val).isLt⟩⟩
  invFun x :=
    let j : Fin (c.blocksFun x.1.val) := ⟨c.blocksFun p + x.2.val, by have := x.2.isLt; omega⟩
    have hr := Finset.mem_Ioo.mp x.1.property
    ⟨⟨c.embedding x.1.val j, by simpa [c.index_embedding] using And.intro (le_of_lt hr.1) hr.2⟩,
      by simp only [not_lt]; rw [c.invEmbedding_comp]; exact Nat.le_add_right _ _⟩
  left_inv a := by
    apply Subtype.ext; apply Subtype.ext; apply Fin.ext
    have hge : c.blocksFun p ≤ (c.invEmbedding a.val.val : ℕ) := not_lt.mp a.property
    have hc := congrArg Fin.val (c.embedding_comp_inv a.val.val)
    dsimp only; rw [c.coe_embedding]; dsimp only
    rw [c.coe_embedding] at hc; omega
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, ⟨k, hk⟩⟩
    refine Sigma.ext (Subtype.ext (c.index_embedding r _)) ?_
    dsimp only
    exact (Fin.heq_ext_iff (by rw [c.index_embedding])).mpr (by
      simp only [c.invEmbedding_comp, Nat.add_sub_cancel_left])

/-- Block evaluation theorem: if `nilradicalToMatrix c R x` vanishes on all `(top, bottom)` pairs,
then evaluating `benloloSandersonPoly c R hpq_lt hpq_eq` at `x` equals
`(bsTopSubmatrix c hpq_lt hpq_eq x).det`. -/
theorem eval_benloloSandersonPoly_eq_det_topSubmatrix (c : Composition n) {R : Type*} [CommRing R]
    {p q : Fin c.length} (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q)
    (x : NilradicalIdx c → R)
    (hx : ∀ (a : BsRowIdx c p q), (c.invEmbedding a.val : ℕ) < c.blocksFun p →
      ∀ (b : BsColIdx c p q), c.index b.val < q → c.blocksFun p ≤ (c.invEmbedding b.val : ℕ) →
        nilradicalToMatrix c R x a.val b.val = 0) :
    MvPolynomial.eval x (benloloSandersonPoly c R hpq_lt hpq_eq) =
      (bsTopSubmatrix c hpq_lt hpq_eq x).det := by
  rw [eval_benloloSandersonPoly]
  let M := bsMatrix c hpq_lt hpq_eq (nilradicalToMatrix c R x)
  let P : BsRowIdx c p q → Prop := fun a ↦ (c.invEmbedding a.val : ℕ) < c.blocksFun p
  have hβ_bot (a : BsRowIdx c p q) (ha : ¬ P a) : (bsRowColEquiv c hpq_lt hpq_eq a).val = a.val :=
    bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq
      (index_gt_of_blocksFun_le_invEmbedding c (not_lt.mp ha))
  have hblock : ∀ a, P a → ∀ a', ¬ P a' → M a a' = 0 := fun a ha a' ha' ↦ by
    have hβ := hβ_bot a' ha'
    have hne : a.val ≠ (bsRowColEquiv c hpq_lt hpq_eq a').val := fun h ↦ by
      rw [hβ] at h; exact ha' (show P a' from by simpa [P, ← h] using ha)
    have h0 := hx a ha (bsRowColEquiv c hpq_lt hpq_eq a') (by rw [hβ]; exact a'.property.2)
      (by rw [hβ]; exact not_lt.mp ha')
    simp [M, hne, h0]
  have hbot_ut : (M.toBlock (fun a ↦ ¬ P a) (fun a ↦ ¬ P a)).IsUpperTriangular :=
    fun a a' hlt ↦ by
    have hβ := hβ_bot a'.val a'.property
    have hval_lt : a'.val.val < a.val.val := hlt
    have hne : a.val.val ≠ (bsRowColEquiv c hpq_lt hpq_eq a'.val).val := by
      rw [hβ]; exact ne_of_gt hval_lt
    change M a.val a'.val = 0
    simp only [M, bsMatrix_apply, hne, ↓reduceIte, zero_add]
    rw [hβ, nilradicalToMatrix_apply_of_le c R x (monotone_composition_index c (le_of_lt hval_lt)),
      map_zero]
  have hbot_det :
      (M.toBlock (fun a ↦ ¬ P a) (fun a ↦ ¬ P a)).det = Polynomial.X ^ bsShiftDeg c p q := by
    rw [Matrix.det_of_isUpperTriangular hbot_ut]
    have hdiag (a : {a : BsRowIdx c p q // ¬ P a}) :
        (M.toBlock (fun a ↦ ¬ P a) (fun a ↦ ¬ P a)) a a = Polynomial.X := by
      change M a.val a.val = Polynomial.X
      simp [M, hβ_bot a.val a.property, nilradicalToMatrix_apply_of_le c R x le_rfl]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ]; congr 1
    rw [Fintype.card_congr (bsBotIdxSigmaEquiv c p q), Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (Finset.Ioo p q) (fun r ↦ c.blocksFun r - c.blocksFun p)
  rw [Matrix.twoBlockTriangular_det' M P hblock, hbot_det, Polynomial.coeff_mul_X_pow',
    ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) (M.toBlock P P).det = _
  rw [RingHom.map_det]; congr 1; ext a a'
  change Polynomial.eval 0 (M a.val a'.val) = _
  simp only [M, bsMatrix_apply, Polynomial.eval_add, Polynomial.eval_C, bsTopSubmatrix_apply]
  split_ifs <;> simp

end BenloloSanderson

/-! ### Section 3: Nontrivial witnesses -/

section Witnesses

/-- The composition `(1, 2, 1)` of `4`. -/
def comp121 : Composition 4 where
  blocks := [1, 2, 1]
  blocks_pos := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  blocks_sum := rfl

/-- `comp121` has nonzero length (`3`). -/
instance instNeZeroComp121Length : NeZero comp121.length := ⟨by decide⟩

private theorem c121e (i : Fin 4) :
    match i with
    | 0 => comp121.embedding 0 ⟨0, by decide⟩ = 0
    | 1 => comp121.embedding 1 ⟨0, by decide⟩ = 1
    | 2 => comp121.embedding 1 ⟨1, by decide⟩ = 2
    | 3 => comp121.embedding 2 ⟨0, by decide⟩ = 3 := by fin_cases i <;> exact Fin.ext (by decide)

private theorem comp121_index_0 : comp121.index 0 = 0 := by rw [← c121e 0, comp121.index_embedding]
private theorem comp121_index_1 : comp121.index 1 = 1 := by rw [← c121e 1, comp121.index_embedding]
private theorem comp121_index_2 : comp121.index 2 = 1 := by rw [← c121e 2, comp121.index_embedding]
private theorem comp121_index_3 : comp121.index 3 = 2 := by rw [← c121e 3, comp121.index_embedding]
private theorem comp121_inv_0 : (comp121.invEmbedding 0 : ℕ) = 0 := by
  rw [← c121e 0, comp121.invEmbedding_comp]
private theorem comp121_inv_1 : (comp121.invEmbedding 1 : ℕ) = 0 := by
  rw [← c121e 1, comp121.invEmbedding_comp]
private theorem comp121_inv_2 : (comp121.invEmbedding 2 : ℕ) = 1 := by
  rw [← c121e 2, comp121.invEmbedding_comp]

/-- In `comp121 = (1, 2, 1)`, blocks `0` and `2` form a neighbouring block pair. -/
theorem isNeighbouringBlock_comp121 : IsNeighbouringBlock comp121 0 2 := by
  refine ⟨by decide, by decide, fun r h0 h2 ↦ ?_⟩
  have hr : r = 1 := Fin.ext (by
    have h0' : (0 : ℕ) < r.val := h0; have h2' : r.val < 2 := h2; change r.val = 1; omega)
  subst hr; decide

/-- Negative witness: in `comp121 = (1, 2, 1)`, blocks `0` and `1` are not neighbouring blocks. -/
theorem not_isNeighbouringBlock_comp121_zero_one : ¬ IsNeighbouringBlock comp121 0 1 :=
  fun h ↦ absurd h.2.1 (by decide)

/-- Over any nontrivial commutative ring `R`, the Benlolo--Sanderson polynomial for blocks `(0, 2)`
of `comp121 = (1, 2, 1)` is nonzero. -/
theorem benloloSandersonPoly_comp121_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    benloloSandersonPoly comp121 R (p := 0) (q := 2) (by decide) (by decide) ≠ 0 := by
  let x : NilradicalIdx comp121 → R := fun p ↦
    if (p.val.1 = 0 ∧ p.val.2 = 1) ∨ (p.val.1 = 1 ∧ p.val.2 = 3) then 1 else 0
  have hx : ∀ (a : BsRowIdx comp121 0 2), (comp121.invEmbedding a.val : ℕ) < comp121.blocksFun 0 →
      ∀ (b : BsColIdx comp121 0 2), comp121.index b.val < 2 →
        comp121.blocksFun 0 ≤ (comp121.invEmbedding b.val : ℕ) →
        nilradicalToMatrix comp121 R x a.val b.val = 0 := by
    intro a _ b hb1 hb2; rcases b with ⟨v, hv1, _⟩
    have hv : v = 2 := by
      have hb2' : 1 ≤ (comp121.invEmbedding v : ℕ) := hb2
      fin_cases v
      · exfalso; change 0 < comp121.index 0 at hv1; rw [comp121_index_0] at hv1
        exact absurd hv1 (by decide)
      · exfalso; change 1 ≤ (comp121.invEmbedding 1 : ℕ) at hb2'; rw [comp121_inv_1] at hb2'; omega
      · rfl
      · exfalso; change comp121.index 3 < 2 at hb1; rw [comp121_index_3] at hb1
        exact absurd hb1 (by decide)
    change nilradicalToMatrix comp121 R x a.val v = 0
    rw [hv, nilradicalToMatrix_apply]; split_ifs <;> simp [x]
  have heval := eval_benloloSandersonPoly_eq_det_topSubmatrix comp121 (p := 0) (q := 2)
    (by decide) (by decide) x hx
  have hbf0 : comp121.blocksFun 0 = 1 := rfl
  let a0 : BsTopIdx comp121 0 2 :=
    ⟨⟨0, by rw [comp121_index_0]; decide⟩, by rw [comp121_inv_0, hbf0]; omega⟩
  let a1 : BsTopIdx comp121 0 2 :=
    ⟨⟨1, by rw [comp121_index_1]; decide⟩, by rw [comp121_inv_1, hbf0]; omega⟩
  let e : Fin 2 ≃ BsTopIdx comp121 0 2 :=
    { toFun := fun i ↦ if i = 0 then a0 else a1
      invFun := fun a ↦ if a.val.val = 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun a ↦ by
        apply Subtype.ext; apply Subtype.ext; rcases a with ⟨⟨v, _, hv2⟩, htop⟩
        have htop' : (comp121.invEmbedding v : ℕ) < 1 := htop
        fin_cases v
        · rfl
        · rfl
        · exfalso; change (comp121.invEmbedding 2 : ℕ) < 1 at htop'
          rw [comp121_inv_2] at htop'; omega
        · exfalso; change comp121.index 3 < 2 at hv2; rw [comp121_index_3] at hv2
          exact absurd hv2 (by decide) }
  have hβ0 : (bsRowColEquiv comp121 (p := 0) (q := 2) (by decide) (by decide) a0.val).val = 3 := by
    have hq : comp121.index
        (bsRowColEquiv comp121 (p := 0) (q := 2) (by decide) (by decide) a0.val).val = 2 :=
      index_bsRowColEquiv_of_eq comp121 (by decide) (by decide) comp121_index_0
    generalize hv :
      (bsRowColEquiv comp121 (p := 0) (q := 2) (by decide) (by decide) a0.val).val = v at hq
    fin_cases v
    · exfalso; change comp121.index 0 = 2 at hq; rw [comp121_index_0] at hq
      exact absurd hq (by decide)
    · exfalso; change comp121.index 1 = 2 at hq; rw [comp121_index_1] at hq
      exact absurd hq (by decide)
    · exfalso; change comp121.index 2 = 2 at hq; rw [comp121_index_2] at hq
      exact absurd hq (by decide)
    · rfl
  have hβ1 : (bsRowColEquiv comp121 (p := 0) (q := 2) (by decide) (by decide) a1.val).val = 1 :=
    bsRowColEquiv_apply_of_gt comp121 (p := 0) (q := 2) (by decide) (by decide)
      (by rw [show a1.val.val = 1 from rfl, comp121_index_1]; decide)
  have hdet : (bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x).det = -1 := by
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
    have hre (i j : Fin 2) : Matrix.reindex e.symm e.symm
        (bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x) i j =
        bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x (e i) (e j) := by simp
    rw [hre, hre, hre, hre, show e 0 = a0 from rfl, show e 1 = a1 from rfl]
    have h00 : bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x a0 a0 = 0 := by
      rw [bsTopSubmatrix_apply, hβ0]; change nilradicalToMatrix comp121 R x 0 3 = 0
      rw [nilradicalToMatrix_apply]; split_ifs <;> simp [x]
    have h11 : bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x a1 a1 = 0 := by
      rw [bsTopSubmatrix_apply, hβ1]; exact nilradicalToMatrix_apply_of_le comp121 R x le_rfl
    have h01 : bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x a0 a1 = 1 := by
      have hlt : comp121.index 0 < comp121.index 1 := by
        rw [comp121_index_0, comp121_index_1]; decide
      rw [bsTopSubmatrix_apply, hβ1]; change nilradicalToMatrix comp121 R x 0 1 = 1
      simp [nilradicalToMatrix_apply, hlt, x]
    have h10 : bsTopSubmatrix comp121 (p := 0) (q := 2) (by decide) (by decide) x a1 a0 = 1 := by
      have hlt : comp121.index 1 < comp121.index 3 := by
        rw [comp121_index_1, comp121_index_3]; decide
      rw [bsTopSubmatrix_apply, hβ0]; change nilradicalToMatrix comp121 R x 1 3 = 1
      simp [nilradicalToMatrix_apply, hlt, x]
    rw [h00, h11, h01, h10]; ring
  intro hzero; rw [hzero, map_zero, hdet] at heval; exact one_ne_zero (neg_eq_zero.mp heval.symm)

/-- Negative witness: over any nontrivial commutative ring `R`, the top-right coordinate
`MvPolynomial.X ⟨(0, 3), _⟩` is not fixed by `derivedParabolicSubgroup comp121 R`. -/
theorem not_mem_fixedPoints_X_03_comp121 {R : Type*} [CommRing R] [Nontrivial R] :
    MvPolynomial.X (R := R) (⟨((0 : Fin 4), (3 : Fin 4)), by
        rw [comp121_index_0, comp121_index_3]; decide⟩ : NilradicalIdx comp121) ∉
      FixedPoints.subalgebra R (MvPolynomial (NilradicalIdx comp121) R)
        (derivedParabolicSubgroup comp121 R) := by
  intro hmem
  let p03 : NilradicalIdx comp121 := ⟨(0, 3), by rw [comp121_index_0, comp121_index_3]; decide⟩
  let g : derivedParabolicSubgroup comp121 R := derivedParabolicTransvection comp121 0 1 (by decide)
    (by rw [comp121_index_0, comp121_index_1]; decide) (1 : R)
  let x : NilradicalIdx comp121 → R := fun p ↦ if p.val.1 = 1 ∧ p.val.2 = 3 then 1 else 0
  have hfix : MvPolynomial.eval x (g • MvPolynomial.X p03) =
      MvPolynomial.eval x (MvPolynomial.X p03) := congrArg (MvPolynomial.eval x) (hmem g)
  rw [eval_derivedParabolic_smul, MvPolynomial.eval_X, MvPolynomial.eval_X,
    derivedParabolic_smul_apply, inv_inv] at hfix
  have h13 : comp121.index 1 < comp121.index 3 := by rw [comp121_index_1, comp121_index_3]; decide
  have hleft : (((g⁻¹).val : Matrix (Fin 4) (Fin 4) R) * nilradicalToMatrix comp121 R x *
      (g.val : Matrix (Fin 4) (Fin 4) R)) 0 3 = -1 := by
    have hg1 : ((g⁻¹).val : Matrix (Fin 4) (Fin 4) R) = Matrix.transvection 0 1 (-1 : R) := rfl
    have hg2 : (g.val : Matrix (Fin 4) (Fin 4) R) = Matrix.transvection 0 1 (1 : R) := rfl
    rw [hg1, hg2, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, nilradicalToMatrix_apply]
    simp [Fin.sum_univ_four, x, h13]
  have hright : x p03 = 0 := by simp [x, p03]
  rw [hleft, hright] at hfix; exact one_ne_zero (neg_eq_zero.mp hfix)

end Witnesses

end LieAlgebra.SpecialLinear
