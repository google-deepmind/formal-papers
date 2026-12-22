module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Field.ZMod

/-!
# Group-Algebra Codes, Block-Circulant Matrices, and Bivariate Torus Quotients

Algebraic and matrix theory of group-algebra codes over finite additive abelian groups `G` and
two-dimensional discrete tori `ZMod mx × ZMod my`:

1. Coefficient isomorphism `InformationTheory.groupAlgebraEquivFun`
   (`AddMonoidAlgebra F G ≃ₗ[F] (G → F)`), group-circulant matrices
   `InformationTheory.groupCirculant`, two-block row-circulant matrices
   `InformationTheory.blockCirculantRow`, and the convolution-multiplication identities
   `InformationTheory.vecMul_groupCirculant` and `InformationTheory.vecMul_blockCirculantRow`.
2. Annihilator ideals `InformationTheory.annihilatorPair`, unit invariance
   `InformationTheory.annihilatorPair_eq_of_units`, the linear isomorphism
   `InformationTheory.kerTransposeBlockCirculantRowEquiv`, and the rank formula
   `InformationTheory.rank_blockCirculantRow`.
3. Torus generators `InformationTheory.torusGenU`, `InformationTheory.torusGenV`, units
   `InformationTheory.torusUnitU`, `InformationTheory.torusUnitV`, exponent formulas, and the
   bivariate quotient algebra isomorphism `InformationTheory.bivariateQuotAlgEquiv`.
4. Horizontal-sum element `InformationTheory.horizSumIdemp`, cyclic quotient embedding
   `InformationTheory.embedVAlgHom`, injective horizontal-sum embedding
   `InformationTheory.mulHorizSumLinearMap`, characterization of `{f | f * (1 - torusGenU) = 0}`,
   and exact annihilator-pair dimension
   `InformationTheory.finrank_annihilatorPair_of_mul_horizSumIdemp`.
5. Concrete non-trivial witness over `ZMod 2` on `ZMod 3 × ZMod 3`.

## Main declarations

* `InformationTheory.groupAlgebraEquivFun`, `InformationTheory.groupAlgebraEquivFun_def`,
  `InformationTheory.groupAlgebraEquivFun_apply`,
  `InformationTheory.groupAlgebraEquivFun_symm_apply`,
  `InformationTheory.groupAlgebraEquivFun_single`.
* `InformationTheory.groupCirculant`, `InformationTheory.groupCirculant_def`,
  `InformationTheory.groupCirculant_apply`, `InformationTheory.vecMul_groupCirculant`.
* `InformationTheory.blockCirculantRow`, `InformationTheory.blockCirculantRow_def`,
  `InformationTheory.vecMul_blockCirculantRow`.
* `InformationTheory.annihilatorPair`, `InformationTheory.mem_annihilatorPair_iff`,
  `InformationTheory.annihilatorPair_eq_of_units`.
* `InformationTheory.kerTransposeBlockCirculantRowEquiv`,
  `InformationTheory.mulVec_transpose_blockCirculantRow_eq_zero_iff`,
  `InformationTheory.finrank_ker_transpose_blockCirculantRow`,
  `InformationTheory.rank_blockCirculantRow`.
* `InformationTheory.torusGenU`, `InformationTheory.torusGenV`, `InformationTheory.torusGenU_def`,
  `InformationTheory.torusGenV_def`, `InformationTheory.torusUnitU`,
  `InformationTheory.torusUnitV`, `InformationTheory.coe_torusUnitU`,
  `InformationTheory.coe_torusUnitV`, `InformationTheory.torusGenU_pow_nat`,
  `InformationTheory.torusGenV_pow_nat`, `InformationTheory.torusGenU_pow_mx`,
  `InformationTheory.torusGenV_pow_my`, `InformationTheory.torusUnitU_pow_mx`,
  `InformationTheory.torusUnitV_pow_my`, `InformationTheory.torusUnitU_zpow_mul_torusUnitV_zpow`.
* `InformationTheory.bivariateQuotAlgEquiv`, `InformationTheory.bivariateQuotAlgEquiv_mk_X_zero`,
  `InformationTheory.bivariateQuotAlgEquiv_mk_X_one`,
  `InformationTheory.bivariateQuotAlgEquiv_symm_single`.
* `InformationTheory.horizSumIdemp`, `InformationTheory.horizSumIdemp_def`,
  `InformationTheory.torusUnitU_zpow_mul_horizSumIdemp`,
  `InformationTheory.torusGenU_mul_horizSumIdemp`.
* `InformationTheory.embedVAlgHom`, `InformationTheory.embedVAlgHom_mk`,
  `InformationTheory.mulHorizSumLinearMap`, `InformationTheory.mulHorizSumLinearMap_def`,
  `InformationTheory.mulHorizSumLinearMap_apply`,
  `InformationTheory.mulHorizSumLinearMap_injective`,
  `InformationTheory.mul_one_sub_torusGenU_eq_zero_iff`,
  `InformationTheory.mem_range_mulHorizSumLinearMap_iff`.
* `InformationTheory.finrank_annihilator_cyclicQuot`,
  `InformationTheory.finrank_ker_mulRight_cyclicQuot`,
  `InformationTheory.finrank_annihilatorPair_of_mul_horizSumIdemp`.
* `InformationTheory.annihilatorPair_witness_zmod_two_three_three`,
  `InformationTheory.rank_blockCirculantRow_witness_zmod_two_three_three`.

## References

* Mohammad Rowshan, *Structural Analysis of Directional qLDPC Codes*, arXiv:2602.19057 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial TauCeti

namespace InformationTheory

/-! ### Group-circulant matrices and annihilator-pair rank -/

section AnnihilatorIdeal

variable {F G : Type*} [CommRing F] [AddCommGroup G]

/-- The annihilator ideal `{f | f * h.1 = 0 ∧ f * h.2 = 0}` in `AddMonoidAlgebra F G`. -/
def annihilatorPair (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    Ideal (AddMonoidAlgebra F G) where
  carrier := {f | f * h.1 = 0 ∧ f * h.2 = 0}
  zero_mem' := ⟨zero_mul _, zero_mul _⟩
  add_mem' {a b} ha hb := ⟨by rw [add_mul, ha.1, hb.1, add_zero],
    by rw [add_mul, ha.2, hb.2, add_zero]⟩
  smul_mem' c {x} hx := ⟨by rw [smul_eq_mul, mul_assoc, hx.1, mul_zero],
    by rw [smul_eq_mul, mul_assoc, hx.2, mul_zero]⟩

@[simp, grind =]
theorem mem_annihilatorPair_iff {h : AddMonoidAlgebra F G × AddMonoidAlgebra F G}
    {f : AddMonoidAlgebra F G} :
    f ∈ annihilatorPair h ↔ f * h.1 = 0 ∧ f * h.2 = 0 := Iff.rfl

/-- Scaling the components of `h` by units preserves `annihilatorPair h`. -/
theorem annihilatorPair_eq_of_units (u₁ u₂ : (AddMonoidAlgebra F G)ˣ)
    (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    annihilatorPair ((u₁ : AddMonoidAlgebra F G) * h.1, (u₂ : AddMonoidAlgebra F G) * h.2) =
      annihilatorPair h := by
  ext f
  simp only [mem_annihilatorPair_iff, mul_left_comm f]
  exact and_congr u₁.isUnit.mul_right_eq_zero u₂.isUnit.mul_right_eq_zero

end AnnihilatorIdeal

section GroupAlgebraFun

variable {F G : Type*} [CommRing F] [Fintype G]

/-- The canonical `F`-linear isomorphism `AddMonoidAlgebra F G ≃ₗ[F] (G → F)` sending each
group-algebra element `f` to its coefficient function `fun g ↦ f.coeff g`. -/
def groupAlgebraEquivFun : AddMonoidAlgebra F G ≃ₗ[F] (G → F) :=
  (AddMonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F G)

/-- Defining equation for `groupAlgebraEquivFun`. -/
theorem groupAlgebraEquivFun_def :
    (groupAlgebraEquivFun (F := F) (G := G) : AddMonoidAlgebra F G → (G → F)) =
      fun f g ↦ f.coeff g := (rfl)

@[simp, grind =]
theorem groupAlgebraEquivFun_apply (f : AddMonoidAlgebra F G) (g : G) :
    groupAlgebraEquivFun f g = f.coeff g := (rfl)

@[simp, grind =]
theorem groupAlgebraEquivFun_symm_apply (v : G → F) (g : G) :
    (groupAlgebraEquivFun.symm v).coeff g = v g := (rfl)

@[simp, grind =]
theorem groupAlgebraEquivFun_single [DecidableEq G] (g : G) (r : F) :
    groupAlgebraEquivFun (AddMonoidAlgebra.single g r) = Pi.single g r := by
  ext q
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

end GroupAlgebraFun

section GroupCirculant

variable {F G : Type*} [CommRing F] [AddCommGroup G]

/-- The group-circulant matrix over `G` associated with `h : AddMonoidAlgebra F G`, whose
`(g, q)`-entry is `h.coeff (q - g)`. -/
def groupCirculant (h : AddMonoidAlgebra F G) : Matrix G G F :=
  Matrix.of fun g q ↦ h.coeff (q - g)

/-- Defining equation for `groupCirculant`. -/
theorem groupCirculant_def (h : AddMonoidAlgebra F G) :
    groupCirculant h = Matrix.of fun g q ↦ h.coeff (q - g) := (rfl)

@[simp, grind =]
theorem groupCirculant_apply (h : AddMonoidAlgebra F G) (g q : G) :
    groupCirculant h g q = h.coeff (q - g) := (rfl)

/-- Left multiplication of `groupCirculant h` by the coefficient vector of `f` corresponds to
convolution `f * h` in `AddMonoidAlgebra F G`. -/
theorem vecMul_groupCirculant [Fintype G] (f h : AddMonoidAlgebra F G) :
    (groupAlgebraEquivFun f) ᵥ* groupCirculant h = groupAlgebraEquivFun (f * h) := by
  classical
  ext q
  rw [Matrix.vecMul_apply, groupAlgebraEquivFun_apply]
  have hs : ∀ {p : G × G},
      p ∈ (Finset.univ.image fun g : G ↦ (g, q - g)) ↔ p.1 + p.2 = q := by
    rintro ⟨g, r⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨by rintro ⟨x, rfl, rfl⟩; exact add_sub_cancel _ _,
      fun hgr ↦ ⟨g, rfl, (eq_sub_of_add_eq' hgr).symm⟩⟩
  rw [AddMonoidAlgebra.coeff_mul_antidiag f h q _ hs, Finset.sum_image]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.col_apply, groupAlgebraEquivFun_apply, groupCirculant_apply]
  · intro x _ y _ hxy; exact congrArg Prod.fst hxy

/-- The two-block row-circulant matrix `[C(h₁) | C(h₂)]` over `G` attached to a pair
`h = (h₁, h₂)` in `AddMonoidAlgebra F G`. -/
def blockCirculantRow (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    Matrix G (G ⊕ G) F :=
  Matrix.fromCols (groupCirculant h.1) (groupCirculant h.2)

/-- Defining equation for `blockCirculantRow`. -/
theorem blockCirculantRow_def (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    blockCirculantRow h = Matrix.fromCols (groupCirculant h.1) (groupCirculant h.2) := (rfl)

/-- Left multiplication of `blockCirculantRow h` by `groupAlgebraEquivFun f` concatenates
the coefficient vectors of `f * h.1` and `f * h.2`. -/
theorem vecMul_blockCirculantRow [Fintype G]
    (f : AddMonoidAlgebra F G) (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    (groupAlgebraEquivFun f) ᵥ* blockCirculantRow h =
      Sum.elim (groupAlgebraEquivFun (f * h.1)) (groupAlgebraEquivFun (f * h.2)) := by
  rw [blockCirculantRow_def, Matrix.vecMul_fromCols, vecMul_groupCirculant,
    vecMul_groupCirculant]

/-- Vanishing of `(blockCirculantRow h)ᵀ *ᵥ groupAlgebraEquivFun f` characterizes membership in
`annihilatorPair h`. -/
theorem mulVec_transpose_blockCirculantRow_eq_zero_iff [Fintype G]
    (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) (f : AddMonoidAlgebra F G) :
    (blockCirculantRow h)ᵀ *ᵥ (groupAlgebraEquivFun f) = 0 ↔ f ∈ annihilatorPair h := by
  rw [Matrix.mulVec_transpose, vecMul_blockCirculantRow, mem_annihilatorPair_iff]
  constructor
  · intro hz
    refine ⟨groupAlgebraEquivFun.injective ?_, groupAlgebraEquivFun.injective ?_⟩
    · rw [map_zero]; exact funext fun g ↦ congrFun hz (Sum.inl g)
    · rw [map_zero]; exact funext fun g ↦ congrFun hz (Sum.inr g)
  · rintro ⟨h1, h2⟩
    ext (g | g) <;> simp [h1, h2]

/-- The `F`-linear isomorphism between `LinearMap.ker (blockCirculantRow h)ᵀ.mulVecLin`
and `annihilatorPair h`. -/
def kerTransposeBlockCirculantRowEquiv [Fintype G]
    (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    LinearMap.ker (blockCirculantRow h)ᵀ.mulVecLin ≃ₗ[F] annihilatorPair h where
  toFun x := ⟨groupAlgebraEquivFun.symm x.val,
    (mulVec_transpose_blockCirculantRow_eq_zero_iff h _).mp (by
      rw [groupAlgebraEquivFun.apply_symm_apply]
      exact LinearMap.mem_ker.mp x.property)⟩
  invFun f := ⟨groupAlgebraEquivFun f.val,
    LinearMap.mem_ker.mpr ((mulVec_transpose_blockCirculantRow_eq_zero_iff h f.val).mpr f.property)⟩
  left_inv x := Subtype.ext (groupAlgebraEquivFun.apply_symm_apply x.val)
  right_inv f := Subtype.ext (groupAlgebraEquivFun.symm_apply_apply f.val)
  map_add' x y := Subtype.ext (groupAlgebraEquivFun.symm.map_add x.val y.val)
  map_smul' c x := Subtype.ext (by simp)

end GroupCirculant

section GroupCirculantField

variable {F G : Type*} [Field F] [AddCommGroup G] [Fintype G]

/-- Over a field `F`, the nullity of `(blockCirculantRow h)ᵀ` equals the `F`-dimension of
`annihilatorPair h`. -/
theorem finrank_ker_transpose_blockCirculantRow
    (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    Module.finrank F (LinearMap.ker (blockCirculantRow h)ᵀ.mulVecLin) =
      Module.finrank F (annihilatorPair h) :=
  (kerTransposeBlockCirculantRowEquiv h).finrank_eq

/-- Over a field `F`, the rank of `blockCirculantRow h` equals
`Fintype.card G - Module.finrank F (annihilatorPair h)`. -/
theorem rank_blockCirculantRow
    (h : AddMonoidAlgebra F G × AddMonoidAlgebra F G) :
    (blockCirculantRow h).rank = Fintype.card G - Module.finrank F (annihilatorPair h) := by
  have hcb := Matrix.finrank_checkedBy ((blockCirculantRow h)ᵀ)
  rw [Matrix.checkedBy_def, finrank_ker_transpose_blockCirculantRow,
    Matrix.rank_transpose] at hcb
  have hle : (blockCirculantRow h).rank ≤ Fintype.card G := by
    rw [← Matrix.rank_transpose]
    exact Matrix.rank_le_card_width ((blockCirculantRow h)ᵀ)
  omega

end GroupCirculantField

/-! ### Torus group algebra and bivariate polynomial quotient isomorphism -/

section TorusGroupAlgebra

variable (F : Type*) [CommRing F] (mx my : ℕ)

/-- First torus generator `u = single (1, 0) 1` in `AddMonoidAlgebra F (ZMod mx × ZMod my)`. -/
def torusGenU : AddMonoidAlgebra F (ZMod mx × ZMod my) := AddMonoidAlgebra.single (1, 0) 1

/-- Second torus generator `v = single (0, 1) 1` in `AddMonoidAlgebra F (ZMod mx × ZMod my)`. -/
def torusGenV : AddMonoidAlgebra F (ZMod mx × ZMod my) := AddMonoidAlgebra.single (0, 1) 1

/-- Defining equation for `torusGenU`. -/
theorem torusGenU_def :
    torusGenU F mx my = AddMonoidAlgebra.single ((1 : ZMod mx), (0 : ZMod my)) (1 : F) := (rfl)

/-- Defining equation for `torusGenV`. -/
theorem torusGenV_def :
    torusGenV F mx my = AddMonoidAlgebra.single ((0 : ZMod mx), (1 : ZMod my)) (1 : F) := (rfl)

/-- `torusGenU` as a unit in `AddMonoidAlgebra F (ZMod mx × ZMod my)`. -/
def torusUnitU : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ where
  val := torusGenU F mx my
  inv := AddMonoidAlgebra.single (-1, 0) 1
  val_inv := by
    rw [torusGenU_def, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_neg_cancel,
      add_zero, mul_one, AddMonoidAlgebra.one_def]; rfl
  inv_val := by
    rw [torusGenU_def, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, neg_add_cancel,
      add_zero, mul_one, AddMonoidAlgebra.one_def]; rfl

/-- `torusGenV` as a unit in `AddMonoidAlgebra F (ZMod mx × ZMod my)`. -/
def torusUnitV : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ where
  val := torusGenV F mx my
  inv := AddMonoidAlgebra.single (0, -1) 1
  val_inv := by
    rw [torusGenV_def, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero,
      add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]; rfl
  inv_val := by
    rw [torusGenV_def, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero,
      neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]; rfl

@[simp, grind =]
theorem coe_torusUnitU :
    ((torusUnitU F mx my : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
      AddMonoidAlgebra F (ZMod mx × ZMod my)) = torusGenU F mx my := (rfl)

@[simp, grind =]
theorem coe_torusUnitV :
    ((torusUnitV F mx my : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
      AddMonoidAlgebra F (ZMod mx × ZMod my)) = torusGenV F mx my := (rfl)

/-- Natural-number power formula for `torusGenU`. -/
theorem torusGenU_pow_nat (k : ℕ) :
    torusGenU F mx my ^ k = AddMonoidAlgebra.single ((k : ZMod mx), (0 : ZMod my)) (1 : F) := by
  rw [torusGenU_def, AddMonoidAlgebra.single_pow, one_pow, Prod.smul_mk, nsmul_eq_mul, mul_one,
    smul_zero]

/-- Natural-number power formula for `torusGenV`. -/
theorem torusGenV_pow_nat (k : ℕ) :
    torusGenV F mx my ^ k = AddMonoidAlgebra.single ((0 : ZMod mx), (k : ZMod my)) (1 : F) := by
  rw [torusGenV_def, AddMonoidAlgebra.single_pow, one_pow, Prod.smul_mk, smul_zero, nsmul_eq_mul,
    mul_one]

/-- The `mx`-th power of `torusGenU` equals `1`. -/
@[simp]
theorem torusGenU_pow_mx : torusGenU F mx my ^ mx = 1 := by
  rw [torusGenU_pow_nat, ZMod.natCast_self]; rfl

/-- The `my`-th power of `torusGenV` equals `1`. -/
@[simp]
theorem torusGenV_pow_my : torusGenV F mx my ^ my = 1 := by
  rw [torusGenV_pow_nat, ZMod.natCast_self]; rfl

/-- The `mx`-th power of `torusUnitU` equals `1`. -/
@[simp]
theorem torusUnitU_pow_mx : torusUnitU F mx my ^ mx = 1 := Units.ext (by simp)

/-- The `my`-th power of `torusUnitV` equals `1`. -/
@[simp]
theorem torusUnitV_pow_my : torusUnitV F mx my ^ my = 1 := Units.ext (by simp)

private lemma coe_torusUnitU_zpow (a : ℤ) :
    ((torusUnitU F mx my ^ a : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
      AddMonoidAlgebra F (ZMod mx × ZMod my)) =
      AddMonoidAlgebra.single ((a : ZMod mx), (0 : ZMod my)) (1 : F) := by
  induction a using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, AddMonoidAlgebra.one_def, Int.cast_zero]; rfl
  | succ k ih =>
    rw [zpow_add, Units.val_mul, ih, zpow_one, coe_torusUnitU, torusGenU_def,
      AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, mul_one, Int.cast_add,
      Int.cast_one]
  | pred k ih =>
    rw [zpow_sub, Units.val_mul, ih, zpow_one]
    change AddMonoidAlgebra.single (((-k : ℤ) : ZMod mx), (0 : ZMod my)) (1 : F) *
        AddMonoidAlgebra.single (-1, 0) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, mul_one, Int.cast_sub,
      Int.cast_one, sub_eq_add_neg]

private lemma coe_torusUnitV_zpow (b : ℤ) :
    ((torusUnitV F mx my ^ b : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
      AddMonoidAlgebra F (ZMod mx × ZMod my)) =
      AddMonoidAlgebra.single ((0 : ZMod mx), (b : ZMod my)) (1 : F) := by
  induction b using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, AddMonoidAlgebra.one_def, Int.cast_zero]; rfl
  | succ k ih =>
    rw [zpow_add, Units.val_mul, ih, zpow_one, coe_torusUnitV, torusGenV_def,
      AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, zero_add, mul_one, Int.cast_add,
      Int.cast_one]
  | pred k ih =>
    rw [zpow_sub, Units.val_mul, ih, zpow_one]
    change AddMonoidAlgebra.single ((0 : ZMod mx), ((-k : ℤ) : ZMod my)) (1 : F) *
        AddMonoidAlgebra.single (0, -1) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, zero_add, mul_one, Int.cast_sub,
      Int.cast_one, sub_eq_add_neg]

/-- Integer powers of `torusUnitU` and `torusUnitV` multiply to
`single ((a : ZMod mx), (b : ZMod my)) 1`. -/
theorem torusUnitU_zpow_mul_torusUnitV_zpow (a b : ℤ) :
    ((torusUnitU F mx my ^ a : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
      AddMonoidAlgebra F (ZMod mx × ZMod my)) *
      ((torusUnitV F mx my ^ b : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
        AddMonoidAlgebra F (ZMod mx × ZMod my)) =
      AddMonoidAlgebra.single ((a : ZMod mx), (b : ZMod my)) (1 : F) := by
  rw [coe_torusUnitU_zpow, coe_torusUnitV_zpow, AddMonoidAlgebra.single_mul_single,
    Prod.mk_add_mk, add_zero, zero_add, mul_one]

/-- The canonical `F`-algebra isomorphism between
`MvPolynomial (Fin 2) F ⧸ Ideal.span {X 0 ^ mx - 1, X 1 ^ my - 1}` and
`AddMonoidAlgebra F (ZMod mx × ZMod my)`. -/
def bivariateQuotAlgEquiv [NeZero mx] [NeZero my] :
    (MvPolynomial (Fin 2) F ⧸
      Ideal.span ({MvPolynomial.X 0 ^ mx - 1, MvPolynomial.X 1 ^ my - 1} :
        Set (MvPolynomial (Fin 2) F))) ≃ₐ[F]
      AddMonoidAlgebra F (ZMod mx × ZMod my) := by
  let I : Ideal (MvPolynomial (Fin 2) F) :=
    Ideal.span ({MvPolynomial.X 0 ^ mx - 1, MvPolynomial.X 1 ^ my - 1} :
      Set (MvPolynomial (Fin 2) F))
  let φ : MvPolynomial (Fin 2) F →ₐ[F] AddMonoidAlgebra F (ZMod mx × ZMod my) :=
    MvPolynomial.aeval ![torusGenU F mx my, torusGenV F mx my]
  have hφ : ∀ p ∈ I, φ p = 0 := by
    change I ≤ RingHom.ker φ.toRingHom
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · simp [φ]
    · simp [φ]
  let fwd : (MvPolynomial (Fin 2) F ⧸ I) →ₐ[F] AddMonoidAlgebra F (ZMod mx × ZMod my) :=
    Ideal.Quotient.liftₐ I φ hφ
  let x₀ : MvPolynomial (Fin 2) F ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let x₁ : MvPolynomial (Fin 2) F ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have hx₀ : x₀ ^ mx = 1 := sub_eq_zero.mp (by
    change Ideal.Quotient.mk I (MvPolynomial.X 0 ^ mx - 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have hx₁ : x₁ ^ my = 1 := sub_eq_zero.mp (by
    change Ideal.Quotient.mk I (MvPolynomial.X 1 ^ my - 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have hpow_add : ∀ {n : ℕ} [NeZero n] {x : MvPolynomial (Fin 2) F ⧸ I}
      (_ : x ^ n = 1) (a b : ZMod n), x ^ (a + b).val = x ^ (a.val + b.val) := by
    intro n _ x hx a b
    rw [ZMod.val_add]
    conv_rhs =>
      rw [← Nat.div_add_mod (a.val + b.val) n, pow_add, pow_mul, hx, one_pow, one_mul]
  have hpow_one : ∀ {n : ℕ} [NeZero n] {x : MvPolynomial (Fin 2) F ⧸ I}
      (_ : x ^ n = 1), x ^ (1 : ZMod n).val = x := by
    intro n _ x hx
    rw [← Nat.cast_one, ZMod.val_natCast]
    conv_rhs =>
      rw [← pow_one x, ← Nat.div_add_mod 1 n, pow_add, pow_mul, hx, one_pow, one_mul]
  let ψ : Multiplicative (ZMod mx × ZMod my) →* (MvPolynomial (Fin 2) F ⧸ I) :=
    { toFun := fun g ↦ x₀ ^ g.toAdd.1.val * x₁ ^ g.toAdd.2.val
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, hpow_add hx₀,
          hpow_add hx₁, pow_add]
        ring }
  let bwd : AddMonoidAlgebra F (ZMod mx × ZMod my) →ₐ[F] (MvPolynomial (Fin 2) F ⧸ I) :=
    AddMonoidAlgebra.lift _ _ _ ψ
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    · intro g
      have hbwd : bwd (AddMonoidAlgebra.single g 1) = x₀ ^ g.1.val * x₁ ^ g.2.val := by
        simp [bwd, ψ]
      have hfx₀ : fwd x₀ = torusGenU F mx my := by
        change φ (MvPolynomial.X 0) = _; simp [φ]
      have hfx₁ : fwd x₁ = torusGenV F mx my := by
        change φ (MvPolynomial.X 1) = _; simp [φ]
      change fwd (bwd (AddMonoidAlgebra.single g 1)) = AddMonoidAlgebra.single g 1
      rw [hbwd, map_mul, map_pow, map_pow, hfx₀, hfx₁, torusGenU_pow_nat, torusGenV_pow_nat,
        AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, zero_add, mul_one,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · ext
  · apply Ideal.Quotient.algHom_ext
    ext i
    fin_cases i
    · change bwd (fwd x₀) = x₀
      have hfx : fwd x₀ = torusGenU F mx my := by
        change φ (MvPolynomial.X 0) = _; simp [φ]
      rw [hfx, torusGenU_def]
      simp [bwd, ψ, hpow_one hx₀]
    · change bwd (fwd x₁) = x₁
      have hfx : fwd x₁ = torusGenV F mx my := by
        change φ (MvPolynomial.X 1) = _; simp [φ]
      rw [hfx, torusGenV_def]
      simp [bwd, ψ, hpow_one hx₁]

@[simp, grind =]
theorem bivariateQuotAlgEquiv_mk_X_zero [NeZero mx] [NeZero my] :
    bivariateQuotAlgEquiv F mx my
        (Ideal.Quotient.mk
          (Ideal.span ({MvPolynomial.X 0 ^ mx - 1, MvPolynomial.X 1 ^ my - 1} :
            Set (MvPolynomial (Fin 2) F)))
          (MvPolynomial.X 0)) =
      torusGenU F mx my := by
  change MvPolynomial.aeval ![torusGenU F mx my, torusGenV F mx my] (MvPolynomial.X 0) = _
  simp

@[simp, grind =]
theorem bivariateQuotAlgEquiv_mk_X_one [NeZero mx] [NeZero my] :
    bivariateQuotAlgEquiv F mx my
        (Ideal.Quotient.mk
          (Ideal.span ({MvPolynomial.X 0 ^ mx - 1, MvPolynomial.X 1 ^ my - 1} :
            Set (MvPolynomial (Fin 2) F)))
          (MvPolynomial.X 1)) =
      torusGenV F mx my := by
  change MvPolynomial.aeval ![torusGenU F mx my, torusGenV F mx my] (MvPolynomial.X 1) = _
  simp

@[simp, grind =]
theorem bivariateQuotAlgEquiv_symm_single [NeZero mx] [NeZero my]
    (a : ZMod mx) (b : ZMod my) :
    (bivariateQuotAlgEquiv F mx my).symm (AddMonoidAlgebra.single (a, b) 1) =
      Ideal.Quotient.mk
        (Ideal.span ({MvPolynomial.X 0 ^ mx - 1, MvPolynomial.X 1 ^ my - 1} :
          Set (MvPolynomial (Fin 2) F)))
        (MvPolynomial.X 0 ^ a.val * MvPolynomial.X 1 ^ b.val) := by
  apply (bivariateQuotAlgEquiv F mx my).injective
  simp only [AlgEquiv.apply_symm_apply, map_mul, map_pow, bivariateQuotAlgEquiv_mk_X_zero,
    bivariateQuotAlgEquiv_mk_X_one]
  rw [torusGenU_pow_nat, torusGenV_pow_nat, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk,
    add_zero, zero_add, mul_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end TorusGroupAlgebra

/-! ### Horizontal sum idempotent, 1D cyclic embedding, and annihilator dimension -/

section HorizSumEmbedding

variable (F : Type*) [CommRing F] (mx my : ℕ)

/-- The canonical `F`-algebra homomorphism embedding `F[X] ⧸ Ideal.span {X ^ my - 1}` along
the second torus coordinate `v = torusGenV`. -/
def embedVAlgHom :
    (F[X] ⧸ Ideal.span ({X ^ my - 1} : Set F[X])) →ₐ[F]
      AddMonoidAlgebra F (ZMod mx × ZMod my) :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ my - 1} : Set F[X]))
    (Polynomial.aeval (torusGenV F mx my))
    (fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, torusGenV_pow_my, sub_self,
        zero_mul])

@[simp, grind =]
theorem embedVAlgHom_mk (p : F[X]) :
    embedVAlgHom F mx my (Ideal.Quotient.mk (Ideal.span ({X ^ my - 1} : Set F[X])) p) =
      Polynomial.aeval (torusGenV F mx my) p := (rfl)

/-- The horizontal sum element `∑ t : ZMod mx, single (t, 0) 1` in
`AddMonoidAlgebra F (ZMod mx × ZMod my)`. -/
def horizSumIdemp [NeZero mx] : AddMonoidAlgebra F (ZMod mx × ZMod my) :=
  ∑ t : ZMod mx, AddMonoidAlgebra.single (t, 0) 1

/-- Defining equation for `horizSumIdemp`. -/
theorem horizSumIdemp_def [NeZero mx] :
    horizSumIdemp F mx my =
      ∑ t : ZMod mx, AddMonoidAlgebra.single (t, (0 : ZMod my)) (1 : F) := (rfl)

/-- Multiplying `horizSumIdemp` by any integer power of `torusUnitU` leaves `horizSumIdemp`
invariant. -/
theorem torusUnitU_zpow_mul_horizSumIdemp [NeZero mx] (a : ℤ) :
    ((torusUnitU F mx my ^ a : (AddMonoidAlgebra F (ZMod mx × ZMod my))ˣ) :
      AddMonoidAlgebra F (ZMod mx × ZMod my)) * horizSumIdemp F mx my =
      horizSumIdemp F mx my := by
  rw [coe_torusUnitU_zpow, horizSumIdemp_def, Finset.mul_sum]
  simp only [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, mul_one]
  exact Equiv.sum_comp (Equiv.addLeft (a : ZMod mx))
    (fun t : ZMod mx ↦ AddMonoidAlgebra.single (t, (0 : ZMod my)) (1 : F))

/-- Multiplying `horizSumIdemp` by `torusGenU` leaves `horizSumIdemp` invariant. -/
@[simp]
theorem torusGenU_mul_horizSumIdemp [NeZero mx] :
    torusGenU F mx my * horizSumIdemp F mx my = horizSumIdemp F mx my := by
  simpa using torusUnitU_zpow_mul_horizSumIdemp F mx my 1

/-- The `F`-linear map `q ↦ horizSumIdemp * embedVAlgHom q` embedding the 1D cyclic quotient
algebra into the horizontal-invariant subalgebra of `AddMonoidAlgebra F (ZMod mx × ZMod my)`.
-/
def mulHorizSumLinearMap [NeZero mx] :
    (F[X] ⧸ Ideal.span ({X ^ my - 1} : Set F[X])) →ₗ[F]
      AddMonoidAlgebra F (ZMod mx × ZMod my) where
  toFun q := horizSumIdemp F mx my * embedVAlgHom F mx my q
  map_add' x y := by rw [map_add, mul_add]
  map_smul' c x := by rw [map_smul, Algebra.mul_smul_comm, RingHom.id_apply]

/-- Defining equation for `mulHorizSumLinearMap`. -/
theorem mulHorizSumLinearMap_def [NeZero mx] :
    (mulHorizSumLinearMap F mx my :
      (F[X] ⧸ Ideal.span ({X ^ my - 1} : Set F[X])) →
        AddMonoidAlgebra F (ZMod mx × ZMod my)) =
      fun q ↦ horizSumIdemp F mx my * embedVAlgHom F mx my q := (rfl)

@[simp, grind =]
theorem mulHorizSumLinearMap_apply [NeZero mx]
    (q : F[X] ⧸ Ideal.span ({X ^ my - 1} : Set F[X])) :
    mulHorizSumLinearMap F mx my q = horizSumIdemp F mx my * embedVAlgHom F mx my q := (rfl)

private lemma mulHorizSumLinearMap_cyclicQuotLinearEquiv [NeZero mx] [NeZero my]
    (w : Fin my → F) :
    mulHorizSumLinearMap F mx my (cyclicQuotLinearEquiv F my w) =
      ∑ t : ZMod mx, ∑ j : Fin my,
        AddMonoidAlgebra.single (t, (j : ZMod my)) (w j) := by
  rw [mulHorizSumLinearMap_apply, cyclicQuotLinearEquiv_apply, embedVAlgHom_mk]
  have hcw : codewordToPoly w = ∑ j : Fin my, Polynomial.monomial (j : ℕ) (w j) :=
    congrArg (fun φ ↦ φ w) (codewordToPoly_def my)
  rw [hcw, map_sum, horizSumIdemp_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, torusGenV_pow_nat, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, mul_smul_comm, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero,
    zero_add, mul_one, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma coeff_mulHorizSumLinearMap_cyclicQuotLinearEquiv [NeZero mx] [NeZero my]
    (w : Fin my → F) (u : ZMod mx) (v : ZMod my) :
    (mulHorizSumLinearMap F mx my (cyclicQuotLinearEquiv F my w)).coeff (u, v) =
      w ⟨v.val, v.val_lt⟩ := by
  rw [mulHorizSumLinearMap_cyclicQuotLinearEquiv]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  change FunLike.evalAddMonoidHom ((ZMod mx × ZMod my) →₀ F) (u, v)
    (∑ t : ZMod mx, ∑ j : Fin my, Finsupp.single (t, (j : ZMod my)) (w j)) = _
  simp only [map_sum, FunLike.evalAddMonoidHom_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single ⟨v.val, v.val_lt⟩]
    · rw [ZMod.natCast_zmod_val, Finsupp.single_eq_same]
    · intro j _ hj
      refine Finsupp.single_eq_of_ne (fun h ↦ hj (Fin.ext ?_))
      have hv := congrArg (fun p : ZMod mx × ZMod my ↦ p.2.val) h.symm
      simpa [ZMod.val_natCast_of_lt j.isLt] using hv
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · intro t _ htu
    refine Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (fun h ↦ htu ?_)
    exact congrArg Prod.fst h.symm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- `mulHorizSumLinearMap F mx my` is injective whenever `mx ≠ 0` and `my ≠ 0`. -/
theorem mulHorizSumLinearMap_injective [NeZero mx] [NeZero my] :
    Function.Injective (mulHorizSumLinearMap F mx my) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  set w : Fin my → F := (cyclicQuotLinearEquiv F my).symm q
  have hqw : q = cyclicQuotLinearEquiv F my w :=
    ((cyclicQuotLinearEquiv F my).apply_symm_apply q).symm
  have hw0 : w = 0 := funext fun j ↦ by
    have hc := congrArg (fun x : AddMonoidAlgebra F (ZMod mx × ZMod my) ↦
      x.coeff (0, (j : ZMod my))) (hqw ▸ hq)
    rw [coeff_mulHorizSumLinearMap_cyclicQuotLinearEquiv] at hc
    simpa [ZMod.val_natCast_of_lt j.isLt] using hc
  rw [hqw, hw0, map_zero]

private lemma coeff_mul_torusGenU (f : AddMonoidAlgebra F (ZMod mx × ZMod my))
    (u : ZMod mx) (v : ZMod my) :
    (f * torusGenU F mx my).coeff (u, v) = f.coeff (u - 1, v) := by
  rw [torusGenU_def]
  refine (AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (u - 1, v) ?_).trans (mul_one _)
  rintro ⟨p₁, p₂⟩ _
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_congr_left_iff]
  intro _
  exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩

/-- An element `f : AddMonoidAlgebra F (ZMod mx × ZMod my)` annihilates `1 - torusGenU` if and
only if it lies in the range of `mulHorizSumLinearMap F mx my`. -/
theorem mul_one_sub_torusGenU_eq_zero_iff [NeZero mx] [NeZero my]
    (f : AddMonoidAlgebra F (ZMod mx × ZMod my)) :
    f * (1 - torusGenU F mx my) = 0 ↔ ∃ q, mulHorizSumLinearMap F mx my q = f := by
  constructor
  · intro hf
    have hmul : f * torusGenU F mx my = f := by
      rw [mul_sub, mul_one, sub_eq_zero] at hf
      exact hf.symm
    have hstep : ∀ u v, f.coeff (u - 1, v) = f.coeff (u, v) := fun u v ↦ by
      rw [← coeff_mul_torusGenU, hmul]
    have hnat : ∀ (k : ℕ) (u : ZMod mx) (v : ZMod my),
        f.coeff (u - k, v) = f.coeff (u, v) := fun k ↦ by
      induction k with
      | zero => intro u v; simp
      | succ k ih =>
        intro u v
        rw [Nat.cast_succ, ← sub_sub, hstep, ih]
    have hconst : ∀ (t : ZMod mx) (v : ZMod my), f.coeff (t, v) = f.coeff (0, v) := fun t v ↦ by
      have h := hnat t.val t v
      simpa [ZMod.natCast_zmod_val] using h.symm
    let w : Fin my → F := fun j ↦ f.coeff (0, (j : ZMod my))
    refine ⟨cyclicQuotLinearEquiv F my w, ?_⟩
    ext x
    rcases x with ⟨t, v⟩
    rw [coeff_mulHorizSumLinearMap_cyclicQuotLinearEquiv]
    simp only [w, ZMod.natCast_zmod_val, hconst t v]
  · rintro ⟨q, rfl⟩
    rw [mulHorizSumLinearMap_apply, mul_assoc, mul_comm (embedVAlgHom F mx my q), ← mul_assoc,
      mul_sub, mul_one, mul_comm (horizSumIdemp F mx my) (torusGenU F mx my),
      torusGenU_mul_horizSumIdemp, sub_self, zero_mul]

/-- Characterization of `LinearMap.range (mulHorizSumLinearMap F mx my)` as the annihilator of
`1 - torusGenU`. -/
theorem mem_range_mulHorizSumLinearMap_iff [NeZero mx] [NeZero my]
    (f : AddMonoidAlgebra F (ZMod mx × ZMod my)) :
    f ∈ LinearMap.range (mulHorizSumLinearMap F mx my) ↔ f * (1 - torusGenU F mx my) = 0 :=
  (mul_one_sub_torusGenU_eq_zero_iff F mx my f).symm

end HorizSumEmbedding

section TorusAnnihilatorField

private lemma ideal_annihilator_cyclicQuot_eq_span {F : Type*} [Field F] [DecidableEq F]
    (my : ℕ) [NeZero my] (g : F[X]) :
    let J : Ideal F[X] := Ideal.span ({X ^ my - 1} : Set F[X])
    let d : F[X] := EuclideanDomain.gcd g (X ^ my - 1)
    let h : F[X] := (X ^ my - 1) / d
    (Ideal.span {Ideal.Quotient.mk J g}).annihilator = Ideal.span {Ideal.Quotient.mk J h} := by
  intro J d h
  have hx_ne : (X ^ my - 1 : F[X]) ≠ 0 :=
    (monic_X_pow_sub_C (1 : F) (NeZero.ne my) : (X ^ my - 1 : F[X]).Monic).ne_zero
  have hd_dvd_g : d ∣ g := EuclideanDomain.gcd_dvd_left g (X ^ my - 1)
  have hd_dvd_Xn : d ∣ X ^ my - 1 := EuclideanDomain.gcd_dvd_right g (X ^ my - 1)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hx_ne (by simpa [hd0] using hd_dvd_Xn)
  have hmul : d * h = X ^ my - 1 := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_Xn
  ext f
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hpg
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← hmul] at hpg
    have hbez : p * d = (p * g) * EuclideanDomain.gcdA g (X ^ my - 1) +
        (X ^ my - 1) * (p * EuclideanDomain.gcdB g (X ^ my - 1)) := by
      dsimp [d]
      rw [EuclideanDomain.gcd_eq_gcd_ab g (X ^ my - 1)]
      ring
    have hdvd_pd : d * h ∣ p * d := by
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_left hpg _) (hmul ▸ dvd_mul_right (d * h) _)
    obtain ⟨q, hq⟩ := hdvd_pd
    refine ⟨Ideal.Quotient.mk J q, ?_⟩
    rw [← map_mul]
    exact congrArg (Ideal.Quotient.mk J) (mul_right_cancel₀ hd_ne (by rw [hq]; ring))
  · rintro ⟨q, hq⟩
    obtain ⟨q', rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨g', hg'⟩ := hd_dvd_g
    rw [hq, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨q' * g', by rw [hg', ← hmul]; ring⟩

/-- Over a field `F` (`my ≠ 0`), the annihilator `(Ideal.span {↑g}).annihilator` in
`F[X] ⧸ Ideal.span {X ^ my - 1}` has `F`-dimension `(EuclideanDomain.gcd g (X ^ my - 1)).natDegree`.
-/
theorem finrank_annihilator_cyclicQuot {F : Type*} [Field F] [DecidableEq F]
    (my : ℕ) [NeZero my] (g : F[X]) :
    Module.finrank F
        (Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ my - 1} : Set F[X])) g)}).annihilator =
      (EuclideanDomain.gcd g (X ^ my - 1)).natDegree := by
  let d : F[X] := EuclideanDomain.gcd g (X ^ my - 1)
  let h : F[X] := (X ^ my - 1) / d
  have hx_ne : (X ^ my - 1 : F[X]) ≠ 0 :=
    (monic_X_pow_sub_C (1 : F) (NeZero.ne my) : (X ^ my - 1 : F[X]).Monic).ne_zero
  have hd_dvd_Xn : d ∣ X ^ my - 1 := EuclideanDomain.gcd_dvd_right g (X ^ my - 1)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hx_ne (by simpa [hd0] using hd_dvd_Xn)
  have hmul : d * h = X ^ my - 1 := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_Xn
  have hh_dvd : h ∣ X ^ my - 1 := ⟨d, by rw [mul_comm, hmul]⟩
  have hh_ne : h ≠ 0 := fun hh0 ↦ hx_ne (by simpa [hh0] using hmul.symm)
  rw [ideal_annihilator_cyclicQuot_eq_span my g, finrank_ideal_span_mk_cyclicQuot hh_dvd]
  have hdeg_add : d.natDegree + h.natDegree = my := by
    rw [← Polynomial.natDegree_mul hd_ne hh_ne, hmul, ← C_1, Polynomial.natDegree_X_pow_sub_C]
  change my - h.natDegree = d.natDegree
  omega

/-- Kernel form of `finrank_annihilator_cyclicQuot` for `LinearMap.mulRight F ↑g`. -/
theorem finrank_ker_mulRight_cyclicQuot {F : Type*} [Field F] [DecidableEq F]
    (my : ℕ) [NeZero my] (g : F[X]) :
    Module.finrank F
        (LinearMap.ker (LinearMap.mulRight F
          (Ideal.Quotient.mk (Ideal.span ({X ^ my - 1} : Set F[X])) g))) =
      (EuclideanDomain.gcd g (X ^ my - 1)).natDegree := by
  let J : Ideal F[X] := Ideal.span ({X ^ my - 1} : Set F[X])
  let e : LinearMap.ker (LinearMap.mulRight F (Ideal.Quotient.mk J g)) ≃ₗ[F]
      (Ideal.span {Ideal.Quotient.mk J g}).annihilator :=
    { toFun := fun f ↦ ⟨f.val, (Submodule.mem_annihilator_span_singleton _ _).mpr f.property⟩
      invFun := fun f ↦ ⟨f.val, (Submodule.mem_annihilator_span_singleton _ _).mp f.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq]
  exact finrank_annihilator_cyclicQuot my g

/-- Over a field `F` (`mx ≠ 0`, `my ≠ 0`), if `1 - torusGenU ∈ Ideal.span {h₀, h₁}`,
`horizSumIdemp * h₀ = 0`, and `horizSumIdemp * h₁ = horizSumIdemp * embedVAlgHom ↑g`, then
`annihilatorPair (h₀, h₁)` has `F`-dimension `(EuclideanDomain.gcd g (X ^ my - 1)).natDegree`. -/
theorem finrank_annihilatorPair_of_mul_horizSumIdemp
    {F : Type*} [Field F] [DecidableEq F] {mx my : ℕ} [NeZero mx] [NeZero my]
    (h₀ h₁ : AddMonoidAlgebra F (ZMod mx × ZMod my)) (g : F[X])
    (hspan : 1 - torusGenU F mx my ∈
      Ideal.span ({h₀, h₁} : Set (AddMonoidAlgebra F (ZMod mx × ZMod my))))
    (hh₀ : horizSumIdemp F mx my * h₀ = 0)
    (hh₁ : horizSumIdemp F mx my * h₁ =
      horizSumIdemp F mx my * embedVAlgHom F mx my
        (Ideal.Quotient.mk (Ideal.span ({X ^ my - 1} : Set F[X])) g)) :
    Module.finrank F (annihilatorPair (h₀, h₁)) =
      (EuclideanDomain.gcd g (X ^ my - 1)).natDegree := by
  let J : Ideal F[X] := Ideal.span ({X ^ my - 1} : Set F[X])
  let S := LinearMap.ker (LinearMap.mulRight F (Ideal.Quotient.mk J g))
  have hmul_h₁ : ∀ q : F[X] ⧸ J,
      mulHorizSumLinearMap F mx my q * h₁ =
        mulHorizSumLinearMap F mx my (q * Ideal.Quotient.mk J g) := fun q ↦ by
    rw [mulHorizSumLinearMap_apply, mul_comm (horizSumIdemp F mx my), mul_assoc, hh₁,
      ← mul_assoc, mul_comm (embedVAlgHom F mx my q), mul_assoc, ← map_mul,
      mulHorizSumLinearMap_apply]
  have hmem_ann : ∀ q : F[X] ⧸ J,
      mulHorizSumLinearMap F mx my q ∈ annihilatorPair (h₀, h₁) ↔
        q * Ideal.Quotient.mk J g = 0 := fun q ↦ by
    rw [mem_annihilatorPair_iff]
    constructor
    · rintro ⟨_, hq1⟩
      rw [hmul_h₁] at hq1
      exact mulHorizSumLinearMap_injective F mx my (hq1.trans (map_zero _).symm)
    · intro hqg
      refine ⟨?_, by rw [hmul_h₁, hqg, map_zero]⟩
      rw [mulHorizSumLinearMap_apply, mul_comm (horizSumIdemp F mx my), mul_assoc, hh₀, mul_zero]
  have hsurj : ∀ f ∈ annihilatorPair (h₀, h₁),
      ∃ q : F[X] ⧸ J, mulHorizSumLinearMap F mx my q = f := fun f hf ↦ by
    rw [mem_annihilatorPair_iff] at hf
    rw [← mul_one_sub_torusGenU_eq_zero_iff]
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hspan
    rw [← hab, mul_add, mul_left_comm f a h₀, hf.1, mul_zero, zero_add,
      mul_left_comm f b h₁, hf.2, mul_zero]
  let e : S ≃ₗ[F] annihilatorPair (h₀, h₁) :=
    LinearEquiv.ofBijective
      { toFun := fun q ↦ ⟨mulHorizSumLinearMap F mx my q.val,
          (hmem_ann q.val).mpr (LinearMap.mem_ker.mp q.property)⟩
        map_add' := fun x y ↦ Subtype.ext ((mulHorizSumLinearMap F mx my).map_add x.val y.val)
        map_smul' := fun c x ↦ Subtype.ext (by simp) }
      ⟨fun x y hxy ↦ Subtype.ext
          (mulHorizSumLinearMap_injective F mx my (congrArg Subtype.val hxy)),
        fun f ↦ by
          obtain ⟨q, hq⟩ := hsurj f.val f.property
          exact ⟨⟨q, LinearMap.mem_ker.mpr ((hmem_ann q).mp (hq ▸ f.property))⟩, Subtype.ext hq⟩⟩
  rw [← e.finrank_eq]
  exact finrank_ker_mulRight_cyclicQuot my g

end TorusAnnihilatorField

/-! ### Concrete `[Nontrivial]` witness over `ZMod 2` on `ZMod 3 × ZMod 3` -/

section ConcreteWitnesses

local instance instFactPrimeTwoGroupAlgebraCode : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma gcd_one_add_X_cube_sub_one_natDegree :
    (EuclideanDomain.gcd (1 + X : (ZMod 2)[X]) (X ^ 3 - 1)).natDegree = 1 := by
  have hdvd : (1 + X : (ZMod 2)[X]) ∣ X ^ 3 - 1 := by
    refine ⟨X ^ 2 + X + 1, ?_⟩
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2, show (2 : ZMod 2) = 0 by decide,
        map_zero]
    have hm1 : (-1 : (ZMod 2)[X]) = 1 := by
      rw [← map_one Polynomial.C, ← map_neg Polynomial.C, show (-1 : ZMod 2) = 1 by decide, map_one]
    rw [sub_eq_add_neg, hm1]
    calc X ^ 3 + (1 : (ZMod 2)[X])
        = X ^ 3 + 2 * X ^ 2 + 2 * X + 1 := by rw [h2]; ring
      _ = (1 + X) * (X ^ 2 + X + 1) := by ring
  obtain ⟨u, hu⟩ : Associated (EuclideanDomain.gcd (1 + X : (ZMod 2)[X]) (X ^ 3 - 1)) (1 + X) :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.dvd_gcd dvd_rfl hdvd)
  have h1x_ne : (1 + X : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_one,
      Polynomial.coeff_zero] at hc
    exact absurd hc (by decide)
  have hgcd_ne : EuclideanDomain.gcd (1 + X : (ZMod 2)[X]) (X ^ 3 - 1) ≠ 0 :=
    fun h0 ↦ h1x_ne (by simpa [h0] using hu.symm)
  have hdeg := congrArg Polynomial.natDegree hu
  rw [Polynomial.natDegree_mul hgcd_ne u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit,
    add_zero] at hdeg
  rw [hdeg, add_comm (1 : (ZMod 2)[X]) X, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]

/-- Concrete witness over `ZMod 2` on `ZMod 3 × ZMod 3`: for the nearest-neighbor torus pair
`(1 + torusGenU, torusGenU + torusGenV)`, `annihilatorPair` has `ZMod 2`-dimension `1`. -/
theorem annihilatorPair_witness_zmod_two_three_three :
    Module.finrank (ZMod 2)
        (annihilatorPair
          (1 + torusGenU (ZMod 2) 3 3, torusGenU (ZMod 2) 3 3 + torusGenV (ZMod 2) 3 3)) = 1 := by
  let h₀ := 1 + torusGenU (ZMod 2) 3 3
  let h₁ := torusGenU (ZMod 2) 3 3 + torusGenV (ZMod 2) 3 3
  have h1u : 1 - torusGenU (ZMod 2) 3 3 = h₀ := by
    rw [sub_eq_add_neg, show -torusGenU (ZMod 2) 3 3 = torusGenU (ZMod 2) 3 3 from by
      rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]]
  have hspan : 1 - torusGenU (ZMod 2) 3 3 ∈
      Ideal.span ({h₀, h₁} : Set (AddMonoidAlgebra (ZMod 2) (ZMod 3 × ZMod 3))) :=
    Ideal.subset_span (by simp [h1u])
  have hh₀ : horizSumIdemp (ZMod 2) 3 3 * h₀ = 0 := by
    rw [← h1u, mul_sub, mul_one, mul_comm (horizSumIdemp (ZMod 2) 3 3),
      torusGenU_mul_horizSumIdemp, sub_self]
  have hh₁ : horizSumIdemp (ZMod 2) 3 3 * h₁ =
      horizSumIdemp (ZMod 2) 3 3 * embedVAlgHom (ZMod 2) 3 3
        (Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 2)[X])) (1 + X)) := by
    rw [embedVAlgHom_mk, map_add, map_one, Polynomial.aeval_X]
    calc horizSumIdemp (ZMod 2) 3 3 * (torusGenU (ZMod 2) 3 3 + torusGenV (ZMod 2) 3 3)
        = torusGenU (ZMod 2) 3 3 * horizSumIdemp (ZMod 2) 3 3 +
            horizSumIdemp (ZMod 2) 3 3 * torusGenV (ZMod 2) 3 3 := by ring
      _ = horizSumIdemp (ZMod 2) 3 3 * (1 + torusGenV (ZMod 2) 3 3) := by
          rw [torusGenU_mul_horizSumIdemp]; ring
  rw [finrank_annihilatorPair_of_mul_horizSumIdemp h₀ h₁ (1 + X) hspan hh₀ hh₁,
    gcd_one_add_X_cube_sub_one_natDegree]

/-- Concrete rank witness over `ZMod 2` on `ZMod 3 × ZMod 3`: `blockCirculantRow` of
`(1 + torusGenU, torusGenU + torusGenV)` has rank `8 = 9 - 1`. -/
theorem rank_blockCirculantRow_witness_zmod_two_three_three :
    (blockCirculantRow
        (1 + torusGenU (ZMod 2) 3 3, torusGenU (ZMod 2) 3 3 + torusGenV (ZMod 2) 3 3)).rank =
      8 := by
  rw [rank_blockCirculantRow, annihilatorPair_witness_zmod_two_three_three]
  simp

end ConcreteWitnesses

end InformationTheory
