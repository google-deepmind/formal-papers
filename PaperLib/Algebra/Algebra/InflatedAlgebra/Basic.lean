module

public import PaperLib.Algebra.Algebra.InflatedAlgebra.CommutingMap
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Inflated Algebras of Bilinear Forms and Brown--Munn Sandwich Matrix Algebras

This module develops König--Xi inflated algebras of bilinear forms over commutative rings and
rectangular Brown--Munn sandwich matrix algebras, culminating in the coordinate realization
isomorphism and the rank normal form over fields. Given $\gamma : V \times V \to R$, the *inflated
algebra* (`PaperLib.LinearMap.BilinForm.InflatedAlgebra`) has carrier $V \otimes_R V$ with
$(a \otimes b)(c \otimes d) = \gamma(b, c)(a \otimes d)$. Given $P \in M_{n \times m}(R)$, the
*Brown--Munn sandwich matrix algebra* (`PaperLib.Matrix.MunnAlgebra P`,
`PaperLib.Matrix.InflatedMatrixAlgebra P` for $m = n$) has carrier $M_{m \times n}(R)$ with
$X \cdot_P Y = X P Y$.

## Main definitions

- `PaperLib.LinearMap.BilinForm.InflatedAlgebra`,
  `PaperLib.LinearMap.BilinForm.InflatedAlgebra.tmul`,
  `PaperLib.LinearMap.BilinForm.InflatedAlgebra.toTensorLinearEquiv`,
  `PaperLib.LinearMap.BilinForm.InflatedAlgebra.basis`: inflated algebra of a bilinear form and its
  tensor basis.
- `PaperLib.LinearMap.opConj`: opposite-algebra conjugation of linear endomorphisms.
- `PaperLib.Matrix.MunnAlgebra`, `PaperLib.Matrix.InflatedMatrixAlgebra`,
  `PaperLib.Matrix.MunnAlgebra.toMatrixLinearEquiv`, `PaperLib.Matrix.MunnAlgebra.single`,
  `PaperLib.Matrix.MunnAlgebra.stdBasis`: Brown--Munn sandwich matrix algebra and matrix-unit
  basis.
- `PaperLib.Matrix.MunnAlgebra.oneNonUnitalAlgEquiv`,
  `PaperLib.Matrix.MunnAlgebra.transposeOppositeEquiv`,
  `PaperLib.Matrix.MunnAlgebra.transposeConj`,
  `PaperLib.Matrix.MunnAlgebra.mulEquivOfUnits`,
  `PaperLib.Matrix.MunnAlgebra.mulEquivOfIsUnit`: structural equivalences, transpose duality, and
  invertible sandwich transforms.
- `PaperLib.Matrix.partialOne`: rectangular partial identity matrix.

## Main results

- `PaperLib.LinearMap.isCommutingMap_opConj_iff`,
  `PaperLib.LinearMap.isProperCommutingMap_opConj_iff`,
  `PaperLib.LinearMap.isImproperCommutingMap_opConj_iff`,
  `PaperLib.LinearMap.isStandardCommutingMap_opConj_iff`: preservation of commuting, proper,
  improper, and standard linear maps under opposite-algebra conjugation.
- `PaperLib.Matrix.mem_center_nonUnitalSubalgebra_iff`: center of $M_n(R)$ as a non-unital
  subalgebra consists of scalar matrices.
- `PaperLib.Matrix.MunnAlgebra.transposeConj_eq_conjLinearMap_opConj`,
  `PaperLib.Matrix.MunnAlgebra.isCommutingMap_transposeConj_iff`,
  `PaperLib.Matrix.MunnAlgebra.isProperCommutingMap_transposeConj_iff`,
  `PaperLib.Matrix.MunnAlgebra.isImproperCommutingMap_transposeConj_iff`,
  `PaperLib.Matrix.MunnAlgebra.isStandardCommutingMap_transposeConj_iff`: transpose duality and
  preservation of commuting-map classes.
- `PaperLib.LinearMap.BilinForm.inflatedAlgebraEquivMunn`: König--Xi coordinate isomorphism
  identifying an inflated algebra with a Brown--Munn sandwich matrix algebra.
- `PaperLib.Matrix.exists_isUnit_mul_eq_partialOne_rank`, `PaperLib.Matrix.rank_partialOne`,
  `PaperLib.Matrix.MunnAlgebra.equivPartialOneRank`,
  `PaperLib.LinearMap.BilinForm.inflatedAlgebraEquivPartialOne`: rank normal form over fields.
- `PaperLib.Matrix.MunnAlgebra.partialOne_two_two_one_noncomm_and_no_identity`: nontrivial
  non-commutative non-unital benchmark over any nontrivial commutative ring.

## References

- W. P. Brown, *Generalized matrix algebras*, Canad. J. Math. **7** (1955), 188–190,
  DOI `10.4153/cjm-1955-023-2`.
- W. D. Munn, *On semigroup algebras*, Proc. Cambridge Philos. Soc. **51** (1955), 1–15;
  *Matrix representations of semigroups*, Proc. Cambridge Philos. Soc. **53** (1957), 5–12,
  DOI `10.1017/s0305004100031935`.
- S. König and C. Xi, *Cellular algebras: inflations and Morita equivalences*, J. London Math.
  Soc. (2) **60** (1999), 700–722, DOI `10.1112/s0024610799008212`.
- S. König and C. Xi, *A characteristic free approach to Brauer algebras*, Trans. Amer. Math.
  Soc. **353** (2001), 1489–1505.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999, DOI `10.1007/978-1-4612-0525-8`.
- W. S. Cheung, *Commuting maps of triangular algebras*, J. London Math. Soc. (2) **63** (2001),
  117–127, DOI `10.1112/s0024610700001642`.
* Hongyu Jia, Zhankui Xiao, *Commuting maps of inflated algebras*, arXiv:2605.12849 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix NonUnitalAlgEquiv TensorProduct

namespace PaperLib

/-! ### König--Xi inflated algebra of a bilinear form -/

namespace LinearMap.BilinForm
section Defs
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The König--Xi *inflated algebra* attached to `γ : LinearMap.BilinForm R V`, carried by
`V ⊗[R] V` with product `(a ⊗ₜ b) * (c ⊗ₜ d) = γ b c • (a ⊗ₜ d)`. -/
@[ext]
structure InflatedAlgebra (γ : _root_.LinearMap.BilinForm R V) where
  /-- Construct an element of `InflatedAlgebra γ` from a tensor in `V ⊗[R] V`. -/
  ofTensor ::
  /-- Underlying tensor in `V ⊗[R] V` of an element of `InflatedAlgebra γ`. -/
  toTensor : V ⊗[R] V

namespace InflatedAlgebra
section Algebra
variable {γ : _root_.LinearMap.BilinForm R V}

@[simp, grind =] theorem ofTensor_toTensor (x : InflatedAlgebra γ) :
    ofTensor x.toTensor = x := rfl

@[simp] theorem toTensor_ofTensor (t : V ⊗[R] V) : (ofTensor (γ := γ) t).toTensor = t := rfl

/-- Zero element of `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
instance instZero : Zero (InflatedAlgebra γ) := ⟨⟨0⟩⟩

/-- Addition on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` induced from `V ⊗[R] V`. -/
instance instAdd : Add (InflatedAlgebra γ) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

/-- Negation on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` induced from `V ⊗[R] V`. -/
instance instNeg : Neg (InflatedAlgebra γ) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

/-- Subtraction on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` induced from `V ⊗[R] V`. -/
instance instSub : Sub (InflatedAlgebra γ) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

/-- Scalar multiplication on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` induced from
`V ⊗[R] V`. -/
instance instSMul {S : Type*} [SMul S (V ⊗[R] V)] : SMul S (InflatedAlgebra γ) :=
  ⟨fun r x ↦ ⟨r • x.toTensor⟩⟩

@[simp, grind =] theorem toTensor_zero : (0 : InflatedAlgebra γ).toTensor = 0 := rfl

@[simp, grind =] theorem toTensor_add (x y : InflatedAlgebra γ) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp, grind =] theorem toTensor_neg (x : InflatedAlgebra γ) :
    (-x).toTensor = -x.toTensor := rfl

@[simp, grind =] theorem toTensor_sub (x y : InflatedAlgebra γ) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp, grind =] theorem toTensor_smul {S : Type*} [SMul S (V ⊗[R] V)] (r : S)
    (x : InflatedAlgebra γ) : (r • x).toTensor = r • x.toTensor := rfl

/-- Additive commutative group structure on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
instance instAddCommGroup : AddCommGroup (InflatedAlgebra γ) :=
  Function.Injective.addCommGroup toTensor (fun _ _ ↦ InflatedAlgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
instance instModule : Module R (InflatedAlgebra γ) :=
  Function.Injective.module R ⟨⟨toTensor, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ InflatedAlgebra.ext) (fun _ _ ↦ rfl)

variable (γ) in
/-- Canonical `R`-linear equivalence identifying `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`
with `V ⊗[R] V`. -/
@[expose] def toTensorLinearEquiv : InflatedAlgebra γ ≃ₗ[R] V ⊗[R] V :=
  ⟨⟨⟨toTensor, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, ofTensor, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (γ) in
/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.toTensorLinearEquiv`.
-/
theorem toTensorLinearEquiv_def :
    toTensorLinearEquiv γ = ⟨⟨⟨toTensor, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      ofTensor, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem toTensorLinearEquiv_apply (x : InflatedAlgebra γ) :
    toTensorLinearEquiv γ x = x.toTensor := rfl

@[simp, grind =] theorem toTensorLinearEquiv_symm_apply (t : V ⊗[R] V) :
    (toTensorLinearEquiv γ).symm t = ⟨t⟩ := rfl

variable (γ) in
/-- Pure tensor element `v ⊗ₜ[R] w` inside `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
@[expose] def tmul (v w : V) : InflatedAlgebra γ := ⟨v ⊗ₜ[R] w⟩

variable (γ) in
/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.tmul`. -/
theorem tmul_def (v w : V) : tmul γ v w = ⟨v ⊗ₜ[R] w⟩ := rfl

@[simp, grind =] theorem toTensor_tmul (v w : V) : (tmul γ v w).toTensor = v ⊗ₜ[R] w := rfl

/-- Left additivity of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.tmul`. -/
theorem tmul_add_left (v₁ v₂ w : V) : tmul γ (v₁ + v₂) w = tmul γ v₁ w + tmul γ v₂ w :=
  InflatedAlgebra.ext (TensorProduct.add_tmul v₁ v₂ w)

/-- Right additivity of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.tmul`. -/
theorem tmul_add_right (v w₁ w₂ : V) : tmul γ v (w₁ + w₂) = tmul γ v w₁ + tmul γ v w₂ :=
  InflatedAlgebra.ext (TensorProduct.tmul_add v w₁ w₂)

/-- Left `R`-homogeneity of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.tmul`. -/
theorem tmul_smul_left (r : R) (v w : V) : tmul γ (r • v) w = r • tmul γ v w :=
  InflatedAlgebra.ext (TensorProduct.smul_tmul' r v w)

/-- Right `R`-homogeneity of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.tmul`. -/
theorem tmul_smul_right (r : R) (v w : V) : tmul γ v (r • w) = r • tmul γ v w :=
  InflatedAlgebra.ext (TensorProduct.tmul_smul r v w)

@[simp, grind =] theorem tmul_zero_left (w : V) : tmul γ 0 w = 0 :=
  InflatedAlgebra.ext (TensorProduct.zero_tmul V w)

@[simp, grind =] theorem tmul_zero_right (v : V) : tmul γ v 0 = 0 :=
  InflatedAlgebra.ext (TensorProduct.tmul_zero V v)

variable (γ) in
/-- Bundled `R`-bilinear multiplication on `V ⊗[R] V` sending `a ⊗ₜ b` and `c ⊗ₜ d` to
`γ b c • (a ⊗ₜ d)`. -/
@[expose] def mulBilin : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) →ₗ[R] (V ⊗[R] V) :=
  TensorProduct.lift <| _root_.LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| _root_.LinearMap.mk₂ R (fun c d ↦ γ b c • (a ⊗ₜ[R] d))
      (fun c₁ c₂ d ↦ by rw [map_add, add_smul])
      (fun r c d ↦ by rw [map_smul, smul_eq_mul, mul_smul])
      (fun c d₁ d₂ ↦ by rw [TensorProduct.tmul_add, smul_add])
      (fun r c d ↦ by rw [TensorProduct.tmul_smul, smul_comm]))
    (fun a₁ a₂ b ↦ TensorProduct.ext' fun c d ↦ by
      simp only [TensorProduct.lift.tmul, _root_.LinearMap.mk₂_apply, _root_.LinearMap.add_apply,
        TensorProduct.add_tmul, smul_add])
    (fun r a b ↦ TensorProduct.ext' fun c d ↦ by
      simp only [_root_.LinearMap.smul_apply, TensorProduct.lift.tmul, _root_.LinearMap.mk₂_apply]
      have h : (r • a) ⊗ₜ[R] d = r • (a ⊗ₜ[R] d) := TensorProduct.smul_tmul' r a d
      rw [h, smul_comm])
    (fun a b₁ b₂ ↦ TensorProduct.ext' fun c d ↦ by
      simp only [TensorProduct.lift.tmul, _root_.LinearMap.mk₂_apply, _root_.LinearMap.add_apply,
        map_add, add_smul])
    (fun r a b ↦ TensorProduct.ext' fun c d ↦ by
      simp only [TensorProduct.lift.tmul, _root_.LinearMap.mk₂_apply, _root_.LinearMap.smul_apply,
        map_smul, smul_eq_mul, mul_smul])

@[simp, grind =] theorem mulBilin_tmul (a b c d : V) :
    mulBilin γ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = γ b c • (a ⊗ₜ[R] d) := by simp [mulBilin]

/-- Multiplication on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` lifted from
`(a ⊗ₜ b) * (c ⊗ₜ d) = γ b c • (a ⊗ₜ d)`. -/
instance instMul : Mul (InflatedAlgebra γ) :=
  ⟨fun x y ↦ ⟨mulBilin γ x.toTensor y.toTensor⟩⟩

@[simp, grind =] theorem toTensor_mul (x y : InflatedAlgebra γ) :
    (x * y).toTensor = mulBilin γ x.toTensor y.toTensor := rfl

@[simp, grind =] theorem tmul_mul_tmul (a b c d : V) :
    tmul γ a b * tmul γ c d = γ b c • tmul γ a d := InflatedAlgebra.ext (mulBilin_tmul a b c d)

/-- Non-unital associative ring structure on `PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
instance instNonUnitalRing : NonUnitalRing (InflatedAlgebra γ) where
  toAddCommGroup := instAddCommGroup
  left_distrib x y z := InflatedAlgebra.ext (map_add (mulBilin γ x.toTensor) _ _)
  right_distrib x y z := InflatedAlgebra.ext <| by simp [map_add]
  zero_mul x := InflatedAlgebra.ext <| by simp
  mul_zero x := InflatedAlgebra.ext (map_zero (mulBilin γ x.toTensor))
  mul_assoc x y z := InflatedAlgebra.ext <| by
    simp only [toTensor_mul]
    induction x.toTensor using TensorProduct.inductionOn with
    | add _ _ ih₁ ih₂ => simp only [map_add, _root_.LinearMap.add_apply]; rw [ih₁, ih₂]
    | tmul a b =>
      induction y.toTensor using TensorProduct.inductionOn with
      | add _ _ ih₁ ih₂ => simp only [map_add, _root_.LinearMap.add_apply]; rw [ih₁, ih₂]
      | tmul c d =>
        induction z.toTensor using TensorProduct.inductionOn with
        | add _ _ ih₁ ih₂ => simp only [map_add]; rw [ih₁, ih₂]
        | tmul e f => simp [smul_smul, mul_comm]

/-- Left scalar compatibility `r • (x * y) = (r • x) * y` on
`PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
instance instIsScalarTower :
    IsScalarTower R (InflatedAlgebra γ) (InflatedAlgebra γ) where
  smul_assoc r x y := InflatedAlgebra.ext <| by simp [map_smul]

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on
`PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
instance instSMulCommClass :
    SMulCommClass R (InflatedAlgebra γ) (InflatedAlgebra γ) where
  smul_comm r x y := InflatedAlgebra.ext <| by simp [map_smul]
end Algebra

section Basis
variable {n : Type*} (γ : _root_.LinearMap.BilinForm R V) (b : _root_.Module.Basis n R V)

/-- Induced `(n × n)`-indexed `R`-basis `(b i ⊗ₜ b j)_{(i, j)}` of
`PaperLib.LinearMap.BilinForm.InflatedAlgebra γ`. -/
noncomputable def basis : _root_.Module.Basis (n × n) R (InflatedAlgebra γ) :=
  (b.tensorProduct b).map (toTensorLinearEquiv γ).symm

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.InflatedAlgebra.basis`. -/
theorem basis_def : basis γ b = (b.tensorProduct b).map (toTensorLinearEquiv γ).symm := by rfl

@[simp, grind =] theorem basis_apply (ij : n × n) : basis γ b ij = tmul γ (b ij.1) (b ij.2) := by
  rcases ij with ⟨i, j⟩; simp [basis, tmul]

@[simp, grind =] theorem basis_repr_tmul_apply (v w : V) (ij : n × n) :
    (basis γ b).repr (tmul γ v w) ij = b.repr w ij.2 * b.repr v ij.1 := by
  rcases ij with ⟨i, j⟩; simp [basis, tmul]
end Basis
end InflatedAlgebra
end Defs

end LinearMap.BilinForm

/-! ### Opposite-algebra conjugation of linear maps -/

namespace LinearMap

section OpConjDef
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Opposite-algebra conjugation of `R`-linear endomorphisms, sending `θ : A →ₗ[R] A` to
`u ↦ op (θ (unop u))` on `Aᵐᵒᵖ`. -/
@[expose] def opConj : (A →ₗ[R] A) ≃ₗ[R] (Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ) where
  toFun θ := ⟨⟨fun u ↦ MulOpposite.op (θ (MulOpposite.unop u)),
    fun u v ↦ by simp [map_add]⟩, fun r u ↦ by simp [map_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨⟨fun x ↦ MulOpposite.unop (ψ (MulOpposite.op x)),
    fun x y ↦ by simp [map_add]⟩, fun r x ↦ by simp [map_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.LinearMap.opConj`. -/
theorem opConj_def : (opConj : (A →ₗ[R] A) ≃ₗ[R] (Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ)) =
    ⟨⟨⟨opConj.toFun, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      opConj.invFun, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem opConj_apply (θ : A →ₗ[R] A) (u : Aᵐᵒᵖ) :
    opConj θ u = MulOpposite.op (θ (MulOpposite.unop u)) := rfl

@[simp, grind =] theorem opConj_symm_apply (ψ : Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ) (x : A) :
    opConj.symm ψ x = MulOpposite.unop (ψ (MulOpposite.op x)) := rfl
end OpConjDef

section OpConjCommuting
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

private lemma lie_op_eq_neg_op_lie (x y : A) :
    ⁅MulOpposite.op x, MulOpposite.op y⁆ = -MulOpposite.op ⁅x, y⁆ :=
  MulOpposite.unop_injective <| by
    simp only [Ring.lie_def, MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_neg,
      MulOpposite.unop_op, neg_sub]

/-- Opposite-algebra conjugation `PaperLib.LinearMap.opConj` preserves
`PaperLib.LinearMap.IsCommutingMap`. -/
@[simp, grind =] theorem isCommutingMap_opConj_iff {θ : A →ₗ[R] A} :
    IsCommutingMap (opConj θ) ↔ IsCommutingMap θ := by
  refine ⟨fun h x ↦ by simpa [lie_op_eq_neg_op_lie] using h (MulOpposite.op x), fun h u ↦ ?_⟩
  rw [← MulOpposite.op_unop u, opConj_apply, MulOpposite.unop_op, lie_op_eq_neg_op_lie,
    h u.unop, MulOpposite.op_zero, neg_zero]

variable [IsScalarTower R A A] [SMulCommClass R A A]

private lemma op_mem_center_nonUnitalSubalgebra_iff {a : A} :
    MulOpposite.op a ∈ NonUnitalSubalgebra.center R Aᵐᵒᵖ ↔ a ∈ NonUnitalSubalgebra.center R A := by
  rw [NonUnitalSubalgebra.mem_center_iff, NonUnitalSubalgebra.mem_center_iff]
  exact ⟨fun h b ↦ MulOpposite.op_injective (h (MulOpposite.op b)).symm,
    fun h u ↦ MulOpposite.unop_injective (h u.unop).symm⟩

private lemma unop_mem_center_nonUnitalSubalgebra_iff {u : Aᵐᵒᵖ} :
    MulOpposite.unop u ∈ NonUnitalSubalgebra.center R A ↔
      u ∈ NonUnitalSubalgebra.center R Aᵐᵒᵖ := by
  rw [← op_mem_center_nonUnitalSubalgebra_iff, MulOpposite.op_unop]

/-- Opposite-algebra conjugation `PaperLib.LinearMap.opConj` preserves
`PaperLib.LinearMap.IsProperCommutingMap`. -/
@[simp, grind =] theorem isProperCommutingMap_opConj_iff {θ : A →ₗ[R] A} :
    IsProperCommutingMap (opConj θ) ↔ IsProperCommutingMap θ := by
  constructor
  · rintro ⟨z, hz, μ, hμ, hθ_eq⟩
    have hz' : z.unop ∈ NonUnitalSubalgebra.center R A :=
      unop_mem_center_nonUnitalSubalgebra_iff.mpr hz
    refine ⟨z.unop, hz', opConj.symm μ, fun x ↦
      unop_mem_center_nonUnitalSubalgebra_iff.mpr (hμ (MulOpposite.op x)), fun x ↦ ?_⟩
    simpa [NonUnitalSubalgebra.mem_center_iff.mp hz' x] using
      congrArg MulOpposite.unop (hθ_eq (MulOpposite.op x))
  · rintro ⟨z, hz, μ, hμ, hθ_eq⟩
    refine ⟨MulOpposite.op z, op_mem_center_nonUnitalSubalgebra_iff.mpr hz, opConj μ,
      fun u ↦ op_mem_center_nonUnitalSubalgebra_iff.mpr (hμ u.unop),
      fun u ↦ MulOpposite.unop_injective ?_⟩
    simp [hθ_eq u.unop, NonUnitalSubalgebra.mem_center_iff.mp hz u.unop]

/-- Opposite-algebra conjugation `PaperLib.LinearMap.opConj` preserves
`PaperLib.LinearMap.IsImproperCommutingMap`. -/
@[grind =] theorem isImproperCommutingMap_opConj_iff {θ : A →ₗ[R] A} :
    IsImproperCommutingMap (opConj θ) ↔ IsImproperCommutingMap θ := by
  simp [isImproperCommutingMap_iff]

/-- Opposite-algebra conjugation `PaperLib.LinearMap.opConj` preserves
`PaperLib.LinearMap.IsStandardCommutingMap`. -/
@[simp, grind =] theorem isStandardCommutingMap_opConj_iff {θ : A →ₗ[R] A} :
    IsStandardCommutingMap (opConj θ) ↔ IsStandardCommutingMap θ := by
  constructor
  · rintro ⟨c, z, hz, μ, hμ, hθ_eq⟩
    have hz' : z.unop ∈ NonUnitalSubalgebra.center R A :=
      unop_mem_center_nonUnitalSubalgebra_iff.mpr hz
    refine ⟨c, z.unop, hz', opConj.symm μ, fun x ↦
      unop_mem_center_nonUnitalSubalgebra_iff.mpr (hμ (MulOpposite.op x)), fun x ↦ ?_⟩
    simpa [NonUnitalSubalgebra.mem_center_iff.mp hz' x] using
      congrArg MulOpposite.unop (hθ_eq (MulOpposite.op x))
  · rintro ⟨c, z, hz, μ, hμ, hθ_eq⟩
    refine ⟨c, MulOpposite.op z, op_mem_center_nonUnitalSubalgebra_iff.mpr hz, opConj μ,
      fun u ↦ op_mem_center_nonUnitalSubalgebra_iff.mpr (hμ u.unop),
      fun u ↦ MulOpposite.unop_injective ?_⟩
    simp [hθ_eq u.unop, NonUnitalSubalgebra.mem_center_iff.mp hz u.unop]
end OpConjCommuting
end LinearMap

/-! ### Brown--Munn rectangular sandwich matrix algebra -/

namespace Matrix

open _root_.Matrix

/-- The rectangular *Brown--Munn sandwich matrix algebra* associated to `P : Matrix n m R`, carried
by `Matrix m n R` with product `(X * Y).toMatrix = X.toMatrix * P * Y.toMatrix`. -/
@[ext]
structure MunnAlgebra {m n R : Type*} (P : _root_.Matrix n m R) where
  /-- Construct an element of `PaperLib.Matrix.MunnAlgebra P` from an `m × n` matrix. -/
  ofMatrix ::
  /-- Underlying `m × n` matrix of an element of `PaperLib.Matrix.MunnAlgebra P`. -/
  toMatrix : _root_.Matrix m n R

/-- Square specialization of `PaperLib.Matrix.MunnAlgebra` for `P : Matrix n n R`, realizing
`(M_n(R), P)`. -/
abbrev InflatedMatrixAlgebra {n R : Type*} (P : _root_.Matrix n n R) : Type _ :=
  MunnAlgebra P

namespace MunnAlgebra
section Module
variable {m n R : Type*}

@[simp, grind =] theorem ofMatrix_toMatrix {P : _root_.Matrix n m R} (X : MunnAlgebra P) :
    ofMatrix X.toMatrix = X := rfl

@[simp] theorem toMatrix_ofMatrix {P : _root_.Matrix n m R} (M : _root_.Matrix m n R) :
    (ofMatrix (P := P) M).toMatrix = M := rfl

/-- Nontriviality of `PaperLib.Matrix.MunnAlgebra P` over a nontrivial base with nonempty row and
column types. -/
instance instNontrivial [Nonempty m] [Nonempty n] [Nontrivial R] {P : _root_.Matrix n m R} :
    Nontrivial (MunnAlgebra P) :=
  Function.Injective.nontrivial (f := ofMatrix (P := P)) fun _ _ h ↦ congrArg toMatrix h

/-- Zero element of `PaperLib.Matrix.MunnAlgebra P`. -/
instance instZero [Zero R] {P : _root_.Matrix n m R} : Zero (MunnAlgebra P) := ⟨⟨0⟩⟩

/-- Addition on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instAdd [Add R] {P : _root_.Matrix n m R} : Add (MunnAlgebra P) :=
  ⟨fun X Y ↦ ⟨X.toMatrix + Y.toMatrix⟩⟩

/-- Negation on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instNeg [Neg R] {P : _root_.Matrix n m R} : Neg (MunnAlgebra P) :=
  ⟨fun X ↦ ⟨-X.toMatrix⟩⟩

/-- Subtraction on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instSub [Sub R] {P : _root_.Matrix n m R} : Sub (MunnAlgebra P) :=
  ⟨fun X Y ↦ ⟨X.toMatrix - Y.toMatrix⟩⟩

/-- Scalar multiplication on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instSMul {S : Type*} [SMul S R] {P : _root_.Matrix n m R} :
    SMul S (MunnAlgebra P) :=
  ⟨fun r X ↦ ⟨r • X.toMatrix⟩⟩

@[simp, grind =] theorem toMatrix_zero [Zero R] {P : _root_.Matrix n m R} :
    (0 : MunnAlgebra P).toMatrix = 0 := rfl

@[simp, grind =] theorem toMatrix_add [Add R] {P : _root_.Matrix n m R} (X Y : MunnAlgebra P) :
    (X + Y).toMatrix = X.toMatrix + Y.toMatrix := rfl

@[simp, grind =] theorem toMatrix_neg [Neg R] {P : _root_.Matrix n m R} (X : MunnAlgebra P) :
    (-X).toMatrix = -X.toMatrix := rfl

@[simp, grind =] theorem toMatrix_sub [Sub R] {P : _root_.Matrix n m R} (X Y : MunnAlgebra P) :
    (X - Y).toMatrix = X.toMatrix - Y.toMatrix := rfl

@[simp, grind =] theorem toMatrix_smul {S : Type*} [SMul S R] {P : _root_.Matrix n m R} (r : S)
    (X : MunnAlgebra P) : (r • X).toMatrix = r • X.toMatrix := rfl

/-- Additive commutative group structure on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instAddCommGroup [AddCommGroup R] {P : _root_.Matrix n m R} :
    AddCommGroup (MunnAlgebra P) :=
  Function.Injective.addCommGroup toMatrix (fun _ _ ↦ MunnAlgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instModule [CommRing R] {P : _root_.Matrix n m R} : Module R (MunnAlgebra P) :=
  Function.Injective.module R ⟨⟨toMatrix, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ MunnAlgebra.ext) (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence identifying `PaperLib.Matrix.MunnAlgebra P` with
`Matrix m n R`. -/
@[expose] def toMatrixLinearEquiv [CommRing R] (P : _root_.Matrix n m R) :
    MunnAlgebra P ≃ₗ[R] _root_.Matrix m n R :=
  ⟨⟨⟨toMatrix, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, ofMatrix, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.toMatrixLinearEquiv`. -/
theorem toMatrixLinearEquiv_def [CommRing R] (P : _root_.Matrix n m R) :
    toMatrixLinearEquiv P = ⟨⟨⟨toMatrix, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      ofMatrix, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem toMatrixLinearEquiv_apply [CommRing R] {P : _root_.Matrix n m R}
    (X : MunnAlgebra P) : toMatrixLinearEquiv P X = X.toMatrix := rfl

@[simp, grind =] theorem toMatrixLinearEquiv_symm_apply [CommRing R] {P : _root_.Matrix n m R}
    (M : _root_.Matrix m n R) : (toMatrixLinearEquiv P).symm M = ⟨M⟩ := rfl

@[simp, grind =] theorem toMatrix_sum {ι : Type*} [CommRing R] {P : _root_.Matrix n m R}
    (s : Finset ι) (f : ι → MunnAlgebra P) :
    (∑ i ∈ s, f i).toMatrix = ∑ i ∈ s, (f i).toMatrix :=
  map_sum (toMatrixLinearEquiv P) f s
end Module

section Ring
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {P : _root_.Matrix n m R}

/-- Sandwich multiplication `(X * Y).toMatrix = X.toMatrix * P * Y.toMatrix` on
`PaperLib.Matrix.MunnAlgebra P`. -/
instance instMul : Mul (MunnAlgebra P) := ⟨fun X Y ↦ ⟨X.toMatrix * P * Y.toMatrix⟩⟩

@[simp, grind =] theorem toMatrix_mul (X Y : MunnAlgebra P) :
    (X * Y).toMatrix = X.toMatrix * P * Y.toMatrix := rfl

/-- Non-unital associative ring structure on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instNonUnitalRing : NonUnitalRing (MunnAlgebra P) where
  toAddCommGroup := instAddCommGroup
  left_distrib X Y Z := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_add]
  right_distrib X Y Z := MunnAlgebra.ext <| by simp [_root_.Matrix.add_mul]
  zero_mul X := MunnAlgebra.ext <| by simp
  mul_zero X := MunnAlgebra.ext <| by simp
  mul_assoc X Y Z := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_assoc]

/-- Left scalar compatibility `r • (X * Y) = (r • X) * Y` on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instIsScalarTower : IsScalarTower R (MunnAlgebra P) (MunnAlgebra P) where
  smul_assoc r X Y := MunnAlgebra.ext <| by simp [_root_.Matrix.smul_mul]

/-- Right scalar compatibility `r • (X * Y) = X * (r • Y)` on `PaperLib.Matrix.MunnAlgebra P`. -/
instance instSMulCommClass : SMulCommClass R (MunnAlgebra P) (MunnAlgebra P) where
  smul_comm r X Y := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_smul]

/-- Underlying matrix of the commutator bracket `⁅X, Y⁆ = X * Y - Y * X` in
`PaperLib.Matrix.MunnAlgebra P`. -/
@[simp, grind =] theorem toMatrix_lie (X Y : MunnAlgebra P) :
    ⁅X, Y⁆.toMatrix = X.toMatrix * P * Y.toMatrix - Y.toMatrix * P * X.toMatrix := by
  rw [Ring.lie_def, toMatrix_sub, toMatrix_mul, toMatrix_mul]

/-- Congruence non-unital algebra equivalence `MunnAlgebra P ≃ₙₐ[R] MunnAlgebra Q` for
`h : P = Q`. -/
@[expose] def congr {Q : _root_.Matrix n m R} (h : P = Q) : MunnAlgebra P ≃ₙₐ[R] MunnAlgebra Q :=
  { toFun := fun X ↦ ⟨X.toMatrix⟩, invFun := fun Y ↦ ⟨Y.toMatrix⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun X Y ↦ MunnAlgebra.ext (by simp [h]),
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toMatrix_congr_apply {Q : _root_.Matrix n m R} (h : P = Q)
    (X : MunnAlgebra P) : (congr h X).toMatrix = X.toMatrix := rfl

@[simp, grind =] theorem toMatrix_congr_symm_apply {Q : _root_.Matrix n m R} (h : P = Q)
    (Y : MunnAlgebra Q) : ((congr h).symm Y).toMatrix = Y.toMatrix := rfl

/-- When `P = 0`, multiplication in `PaperLib.Matrix.MunnAlgebra (0 : Matrix n m R)` vanishes
identically. -/
@[simp, grind =] theorem mul_zero_sandwich (X Y : MunnAlgebra (0 : _root_.Matrix n m R)) :
    X * Y = 0 :=
  MunnAlgebra.ext <| by simp

/-- When `P = 0`, the center of `PaperLib.Matrix.MunnAlgebra (0 : Matrix n m R)` is `⊤`. -/
@[simp, grind =] theorem center_zero :
    NonUnitalSubalgebra.center R (MunnAlgebra (0 : _root_.Matrix n m R)) = ⊤ := by
  ext X; simp [NonUnitalSubalgebra.mem_center_iff]
end Ring

section Single
variable {m n R : Type*} [DecidableEq m] [DecidableEq n]

/-- Matrix unit in `PaperLib.Matrix.MunnAlgebra P` with entry `a` at `(i, j)` and `0` elsewhere. -/
@[expose] def single (P : _root_.Matrix n m R) [Zero R] (i : m) (j : n) (a : R) : MunnAlgebra P :=
  ⟨_root_.Matrix.single i j a⟩

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.single`. -/
theorem single_def (P : _root_.Matrix n m R) [Zero R] (i : m) (j : n) (a : R) :
    single P i j a = ⟨_root_.Matrix.single i j a⟩ := rfl

@[simp, grind =] theorem toMatrix_single (P : _root_.Matrix n m R) [Zero R] (i : m) (j : n)
    (a : R) : (single P i j a).toMatrix = _root_.Matrix.single i j a := rfl

@[simp, grind =] theorem single_zero (P : _root_.Matrix n m R) [Zero R] (i : m) (j : n) :
    single P i j 0 = 0 := MunnAlgebra.ext (_root_.Matrix.single_zero i j)

/-- Additivity of `PaperLib.Matrix.MunnAlgebra.single` in the scalar entry. -/
theorem single_add (P : _root_.Matrix n m R) [AddZeroClass R] (i : m) (j : n) (a b : R) :
    single P i j (a + b) = single P i j a + single P i j b :=
  MunnAlgebra.ext (_root_.Matrix.single_add i j a b)

@[simp, grind =] theorem smul_single {S : Type*} (P : _root_.Matrix n m R) [Zero R]
    [SMulZeroClass S R] (r : S) (i : m) (j : n) (a : R) :
    r • single P i j a = single P i j (r • a) :=
  MunnAlgebra.ext (_root_.Matrix.smul_single r i j a)

/-- Multiplication law `single P i j a * single P k l b = single P i l (a * P j k * b)`. -/
@[simp, grind =] theorem single_mul_single (P : _root_.Matrix n m R) [Fintype m] [Fintype n]
    [CommRing R] (i : m) (j : n) (k : m) (l : n) (a b : R) :
    single P i j a * single P k l b = single P i l (a * P j k * b) :=
  MunnAlgebra.ext (_root_.Matrix.single_mul_mul_single i j k l a P b)
end Single

section StdBasis
variable {m n R : Type*} [Fintype m] [CommRing R]

/-- Standard `(m × n)`-indexed `R`-basis `(e_{ij})_{(i, j)}` of `PaperLib.Matrix.MunnAlgebra P`. -/
noncomputable def stdBasis (P : _root_.Matrix n m R) [Finite n] :
    _root_.Module.Basis (m × n) R (MunnAlgebra P) :=
  (_root_.Matrix.stdBasis R m n).map (toMatrixLinearEquiv P).symm

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.stdBasis`. -/
theorem stdBasis_def (P : _root_.Matrix n m R) [Finite n] :
    stdBasis P = (_root_.Matrix.stdBasis R m n).map (toMatrixLinearEquiv P).symm := by rfl

@[simp, grind =] theorem stdBasis_apply (P : _root_.Matrix n m R) [Finite n] [DecidableEq m]
    [DecidableEq n] (ij : m × n) : stdBasis P ij = single P ij.1 ij.2 1 := by
  rcases ij with ⟨i, j⟩
  exact MunnAlgebra.ext (by simpa [stdBasis] using _root_.Matrix.stdBasis_eq_single R i j)

@[simp, grind =] theorem stdBasis_repr_apply (P : _root_.Matrix n m R) [Finite n]
    (X : MunnAlgebra P) (ij : m × n) : (stdBasis P).repr X ij = X.toMatrix ij.1 ij.2 := by
  rcases ij with ⟨i, j⟩; simp [stdBasis, _root_.Matrix.stdBasis]

/-- Expansion of any element `X : PaperLib.Matrix.MunnAlgebra P` in the matrix-unit basis
`single P i j 1`. -/
theorem eq_sum_stdBasis {P : _root_.Matrix n m R} [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : MunnAlgebra P) : X = ∑ i : m, ∑ j : n, X.toMatrix i j • single P i j 1 := by
  apply MunnAlgebra.ext
  conv_lhs => rw [_root_.Matrix.matrix_eq_sum_single X.toMatrix]
  simp [toMatrix_sum]
end StdBasis
end MunnAlgebra

/-! ### Identity sandwich, transpose opposite duality, and invertible equivalence -/

/-- A square matrix `X : Matrix n n R` over a commutative ring `R` lies in
`NonUnitalSubalgebra.center R (Matrix n n R)` if and only if `X ∈ Set.range (Matrix.scalar n)`. -/
theorem mem_center_nonUnitalSubalgebra_iff {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] {X : _root_.Matrix n n R} :
    X ∈ NonUnitalSubalgebra.center R (_root_.Matrix n n R) ↔
      X ∈ Set.range (_root_.Matrix.scalar n) := by
  rw [← SetLike.mem_coe, NonUnitalSubalgebra.coe_center, _root_.Matrix.center_eq_range]

namespace MunnAlgebra
section OneSandwich
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Canonical non-unital `R`-algebra isomorphism
`PaperLib.Matrix.MunnAlgebra (1 : Matrix n n R) ≃ₙₐ[R] Matrix n n R`. -/
@[expose] def oneNonUnitalAlgEquiv :
    MunnAlgebra (1 : _root_.Matrix n n R) ≃ₙₐ[R] _root_.Matrix n n R :=
  { toFun := toMatrix, invFun := ofMatrix, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun X Y ↦ by simp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.oneNonUnitalAlgEquiv`. -/
theorem oneNonUnitalAlgEquiv_def :
    (oneNonUnitalAlgEquiv :
        MunnAlgebra (1 : _root_.Matrix n n R) ≃ₙₐ[R] _root_.Matrix n n R) =
      { toFun := toMatrix, invFun := ofMatrix, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := (oneNonUnitalAlgEquiv (n := n) (R := R)).map_mul',
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem oneNonUnitalAlgEquiv_apply (X : MunnAlgebra (1 : _root_.Matrix n n R)) :
    oneNonUnitalAlgEquiv X = X.toMatrix := rfl

@[simp, grind =] theorem oneNonUnitalAlgEquiv_symm_apply (M : _root_.Matrix n n R) :
    oneNonUnitalAlgEquiv.symm M = ⟨M⟩ := rfl
end OneSandwich

section Transpose
variable {m n R : Type*} [CommRing R]

/-- Linear conjugation of endomorphisms between `PaperLib.Matrix.MunnAlgebra P` and
`PaperLib.Matrix.MunnAlgebra Pᵀ` induced by matrix transposition:
`transposeConj P θ X = ⟨(θ ⟨X.toMatrixᵀ⟩).toMatrixᵀ⟩`. -/
@[expose] def transposeConj (P : _root_.Matrix n m R) :
    (MunnAlgebra P →ₗ[R] MunnAlgebra P) ≃ₗ[R] (MunnAlgebra Pᵀ →ₗ[R] MunnAlgebra Pᵀ) where
  toFun θ :=
    { toFun := fun X ↦ ⟨(θ ⟨X.toMatrixᵀ⟩).toMatrixᵀ⟩
      map_add' := fun X Y ↦ MunnAlgebra.ext <| by
        have h : (⟨X.toMatrixᵀ + Y.toMatrixᵀ⟩ : MunnAlgebra P) = ⟨X.toMatrixᵀ⟩ + ⟨Y.toMatrixᵀ⟩ :=
          rfl
        simp [h, map_add]
      map_smul' := fun r X ↦ MunnAlgebra.ext <| by
        have h : (⟨r • X.toMatrixᵀ⟩ : MunnAlgebra P) = r • ⟨X.toMatrixᵀ⟩ := rfl
        simp [h, map_smul] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ :=
    { toFun := fun X ↦ ⟨(ψ ⟨X.toMatrixᵀ⟩).toMatrixᵀ⟩
      map_add' := fun X Y ↦ MunnAlgebra.ext <| by
        have h : (⟨X.toMatrixᵀ + Y.toMatrixᵀ⟩ : MunnAlgebra Pᵀ) = ⟨X.toMatrixᵀ⟩ + ⟨Y.toMatrixᵀ⟩ :=
          rfl
        simp [h, map_add]
      map_smul' := fun r X ↦ MunnAlgebra.ext <| by
        have h : (⟨r • X.toMatrixᵀ⟩ : MunnAlgebra Pᵀ) = r • ⟨X.toMatrixᵀ⟩ := rfl
        simp [h, map_smul] }
  left_inv θ := _root_.LinearMap.ext fun X ↦ MunnAlgebra.ext <| by simp
  right_inv ψ := _root_.LinearMap.ext fun X ↦ MunnAlgebra.ext <| by simp

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.transposeConj`. -/
theorem transposeConj_def (P : _root_.Matrix n m R) :
    transposeConj P = ⟨⟨⟨(transposeConj P).toFun, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (transposeConj P).invFun, (transposeConj P).left_inv, (transposeConj P).right_inv⟩ := rfl

@[simp, grind =] theorem transposeConj_apply (P : _root_.Matrix n m R)
    (θ : MunnAlgebra P →ₗ[R] MunnAlgebra P) (X : MunnAlgebra Pᵀ) :
    transposeConj P θ X = ⟨(θ ⟨X.toMatrixᵀ⟩).toMatrixᵀ⟩ := rfl

@[simp, grind =] theorem transposeConj_symm_apply (P : _root_.Matrix n m R)
    (ψ : MunnAlgebra Pᵀ →ₗ[R] MunnAlgebra Pᵀ) (X : MunnAlgebra P) :
    (transposeConj P).symm ψ X = ⟨(ψ ⟨X.toMatrixᵀ⟩).toMatrixᵀ⟩ := rfl

variable [Fintype m] [Fintype n]

/-- Non-unital algebra isomorphism `(MunnAlgebra P)ᵐᵒᵖ ≃ₙₐ[R] MunnAlgebra Pᵀ` given by
`MulOpposite.op X ↦ ⟨X.toMatrixᵀ⟩`. -/
@[expose] def transposeOppositeEquiv (P : _root_.Matrix n m R) :
    (MunnAlgebra P)ᵐᵒᵖ ≃ₙₐ[R] MunnAlgebra Pᵀ where
  toFun u := ⟨(MulOpposite.unop u).toMatrixᵀ⟩
  invFun Y := MulOpposite.op ⟨Y.toMatrixᵀ⟩
  left_inv u := MulOpposite.unop_injective <| MunnAlgebra.ext <| by simp
  right_inv Y := MunnAlgebra.ext <| by simp
  map_mul' u v := MunnAlgebra.ext <| by
    simp [MulOpposite.unop_mul, _root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]
  map_add' u v := MunnAlgebra.ext <| by simp
  map_smul' r u := MunnAlgebra.ext <| by simp

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.transposeOppositeEquiv`. -/
theorem transposeOppositeEquiv_def (P : _root_.Matrix n m R) :
    transposeOppositeEquiv P = { (transposeOppositeEquiv P).toRingEquiv with
      map_smul' := (transposeOppositeEquiv P).map_smul' } := rfl

@[simp, grind =] theorem transposeOppositeEquiv_apply (P : _root_.Matrix n m R)
    (u : (MunnAlgebra P)ᵐᵒᵖ) :
    transposeOppositeEquiv P u = ⟨(MulOpposite.unop u).toMatrixᵀ⟩ := rfl

@[simp, grind =] theorem transposeOppositeEquiv_symm_apply (P : _root_.Matrix n m R)
    (Y : MunnAlgebra Pᵀ) :
    (transposeOppositeEquiv P).symm Y = MulOpposite.op ⟨Y.toMatrixᵀ⟩ := rfl

/-- Factorization of `PaperLib.Matrix.MunnAlgebra.transposeConj` via `PaperLib.LinearMap.opConj`
and `PaperLib.Matrix.MunnAlgebra.transposeOppositeEquiv`. -/
theorem transposeConj_eq_conjLinearMap_opConj (P : _root_.Matrix n m R)
    (θ : MunnAlgebra P →ₗ[R] MunnAlgebra P) :
    transposeConj P θ =
      NonUnitalAlgEquiv.conjLinearMap (transposeOppositeEquiv P) (LinearMap.opConj θ) := rfl

/-- Transpose conjugation preserves `PaperLib.LinearMap.IsCommutingMap`. -/
@[simp, grind =] theorem isCommutingMap_transposeConj_iff (P : _root_.Matrix n m R)
    {θ : MunnAlgebra P →ₗ[R] MunnAlgebra P} :
    LinearMap.IsCommutingMap (transposeConj P θ) ↔ LinearMap.IsCommutingMap θ := by
  rw [transposeConj_eq_conjLinearMap_opConj, NonUnitalAlgEquiv.isCommutingMap_conjLinearMap_iff,
    LinearMap.isCommutingMap_opConj_iff]

/-- Transpose conjugation preserves `PaperLib.LinearMap.IsProperCommutingMap`. -/
@[simp, grind =] theorem isProperCommutingMap_transposeConj_iff (P : _root_.Matrix n m R)
    {θ : MunnAlgebra P →ₗ[R] MunnAlgebra P} :
    LinearMap.IsProperCommutingMap (transposeConj P θ) ↔ LinearMap.IsProperCommutingMap θ := by
  rw [transposeConj_eq_conjLinearMap_opConj,
    NonUnitalAlgEquiv.isProperCommutingMap_conjLinearMap_iff,
    LinearMap.isProperCommutingMap_opConj_iff]

/-- Transpose conjugation preserves `PaperLib.LinearMap.IsImproperCommutingMap`. -/
@[grind =] theorem isImproperCommutingMap_transposeConj_iff (P : _root_.Matrix n m R)
    {θ : MunnAlgebra P →ₗ[R] MunnAlgebra P} :
    LinearMap.IsImproperCommutingMap (transposeConj P θ) ↔ LinearMap.IsImproperCommutingMap θ := by
  simp [LinearMap.isImproperCommutingMap_iff]

/-- Transpose conjugation preserves `PaperLib.LinearMap.IsStandardCommutingMap`. -/
@[simp, grind =] theorem isStandardCommutingMap_transposeConj_iff (P : _root_.Matrix n m R)
    {θ : MunnAlgebra P →ₗ[R] MunnAlgebra P} :
    LinearMap.IsStandardCommutingMap (transposeConj P θ) ↔ LinearMap.IsStandardCommutingMap θ := by
  rw [transposeConj_eq_conjLinearMap_opConj,
    NonUnitalAlgEquiv.isStandardCommutingMap_conjLinearMap_iff,
    LinearMap.isStandardCommutingMap_opConj_iff]
end Transpose

section InvertibleEquiv
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- Rectangular sandwich equivalence for `uA : (Matrix n n R)ˣ` and `uB : (Matrix m m R)ˣ`, sending
`X ↦ ⟨(↑uB⁻¹ : Matrix m m R) * X.toMatrix * (↑uA⁻¹ : Matrix n n R)⟩`. -/
@[expose] def mulEquivOfUnits (P : _root_.Matrix n m R) (uA : (_root_.Matrix n n R)ˣ)
    (uB : (_root_.Matrix m m R)ˣ) :
    MunnAlgebra P ≃ₙₐ[R] MunnAlgebra (uA.val * P * uB.val) where
  toFun X := ⟨(↑uB⁻¹ : _root_.Matrix m m R) * X.toMatrix * (↑uA⁻¹ : _root_.Matrix n n R)⟩
  invFun Y := ⟨uB.val * Y.toMatrix * uA.val⟩
  left_inv X := MunnAlgebra.ext <| by
    dsimp only
    rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc, uA.inv_mul, _root_.Matrix.mul_one,
      ← _root_.Matrix.mul_assoc, uB.mul_inv, _root_.Matrix.one_mul]
  right_inv Y := MunnAlgebra.ext <| by
    dsimp only
    rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc, uA.mul_inv, _root_.Matrix.mul_one,
      ← _root_.Matrix.mul_assoc, uB.inv_mul, _root_.Matrix.one_mul]
  map_mul' X Y := MunnAlgebra.ext <| by
    dsimp only [toMatrix_mul]
    simp only [_root_.Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← _root_.Matrix.mul_assoc uB.val, uB.mul_inv, _root_.Matrix.one_mul]
  map_add' X Y := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_add, _root_.Matrix.add_mul]
  map_smul' r X := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul]

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.mulEquivOfUnits`. -/
theorem mulEquivOfUnits_def (P : _root_.Matrix n m R) (uA : (_root_.Matrix n n R)ˣ)
    (uB : (_root_.Matrix m m R)ˣ) :
    mulEquivOfUnits P uA uB = { (mulEquivOfUnits P uA uB).toRingEquiv with
      map_smul' := (mulEquivOfUnits P uA uB).map_smul' } := rfl

@[simp, grind =] theorem toMatrix_mulEquivOfUnits_apply (P : _root_.Matrix n m R)
    (uA : (_root_.Matrix n n R)ˣ) (uB : (_root_.Matrix m m R)ˣ) (X : MunnAlgebra P) :
    (mulEquivOfUnits P uA uB X).toMatrix =
      (↑uB⁻¹ : _root_.Matrix m m R) * X.toMatrix * (↑uA⁻¹ : _root_.Matrix n n R) := rfl

@[simp, grind =] theorem toMatrix_mulEquivOfUnits_symm_apply (P : _root_.Matrix n m R)
    (uA : (_root_.Matrix n n R)ˣ) (uB : (_root_.Matrix m m R)ˣ)
    (Y : MunnAlgebra (uA.val * P * uB.val)) :
    ((mulEquivOfUnits P uA uB).symm Y).toMatrix = uB.val * Y.toMatrix * uA.val := rfl

/-- Rectangular sandwich equivalence for `hA : IsUnit A` and `hB : IsUnit B`, sending
`X ↦ ⟨B⁻¹ * X.toMatrix * A⁻¹⟩` with inverse `Y ↦ ⟨B * Y.toMatrix * A⟩`. -/
noncomputable def mulEquivOfIsUnit (P : _root_.Matrix n m R) {A : _root_.Matrix n n R}
    {B : _root_.Matrix m m R} (hA : IsUnit A) (hB : IsUnit B) :
    MunnAlgebra P ≃ₙₐ[R] MunnAlgebra (A * P * B) where
  toFun X := ⟨B⁻¹ * X.toMatrix * A⁻¹⟩
  invFun Y := ⟨B * Y.toMatrix * A⟩
  left_inv X := MunnAlgebra.ext <| by
    have hAdet := (_root_.Matrix.isUnit_iff_isUnit_det A).mp hA
    have hBdet := (_root_.Matrix.isUnit_iff_isUnit_det B).mp hB
    dsimp only
    rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul A hAdet,
      _root_.Matrix.mul_one, ← _root_.Matrix.mul_assoc, _root_.Matrix.mul_nonsing_inv B hBdet,
      _root_.Matrix.one_mul]
  right_inv Y := MunnAlgebra.ext <| by
    have hAdet := (_root_.Matrix.isUnit_iff_isUnit_det A).mp hA
    have hBdet := (_root_.Matrix.isUnit_iff_isUnit_det B).mp hB
    dsimp only
    rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc, _root_.Matrix.mul_nonsing_inv A hAdet,
      _root_.Matrix.mul_one, ← _root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul B hBdet,
      _root_.Matrix.one_mul]
  map_mul' X Y := MunnAlgebra.ext <| by
    have hAdet := (_root_.Matrix.isUnit_iff_isUnit_det A).mp hA
    have hBdet := (_root_.Matrix.isUnit_iff_isUnit_det B).mp hB
    dsimp only [toMatrix_mul]
    simp only [_root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul_cancel_left A _ hAdet,
      _root_.Matrix.mul_nonsing_inv_cancel_left B _ hBdet]
  map_add' X Y := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_add, _root_.Matrix.add_mul]
  map_smul' r X := MunnAlgebra.ext <| by simp [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul]

/-- Definitional unfolding of `PaperLib.Matrix.MunnAlgebra.mulEquivOfIsUnit`. -/
theorem mulEquivOfIsUnit_def (P : _root_.Matrix n m R) {A : _root_.Matrix n n R}
    {B : _root_.Matrix m m R} (hA : IsUnit A) (hB : IsUnit B) :
    mulEquivOfIsUnit P hA hB = { (mulEquivOfIsUnit P hA hB).toRingEquiv with
      map_smul' := (mulEquivOfIsUnit P hA hB).map_smul' } := by rfl

@[simp, grind =] theorem toMatrix_mulEquivOfIsUnit_apply (P : _root_.Matrix n m R)
    {A : _root_.Matrix n n R} {B : _root_.Matrix m m R} (hA : IsUnit A) (hB : IsUnit B)
    (X : MunnAlgebra P) : (mulEquivOfIsUnit P hA hB X).toMatrix = B⁻¹ * X.toMatrix * A⁻¹ := by rfl

@[simp, grind =] theorem toMatrix_mulEquivOfIsUnit_symm_apply (P : _root_.Matrix n m R)
    {A : _root_.Matrix n n R} {B : _root_.Matrix m m R} (hA : IsUnit A) (hB : IsUnit B)
    (Y : MunnAlgebra (A * P * B)) :
    ((mulEquivOfIsUnit P hA hB).symm Y).toMatrix = B * Y.toMatrix * A := by rfl
end InvertibleEquiv
end MunnAlgebra
end Matrix

/-! ### König--Xi coordinate isomorphism -/

namespace LinearMap.BilinForm

section CoordinateEquiv

variable {R V n : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype n] [DecidableEq n]

/-- König--Xi coordinate non-unital `R`-algebra isomorphism identifying
`PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` with
`PaperLib.Matrix.MunnAlgebra (LinearMap.BilinForm.toMatrix b γ)` along a finite basis `b` of `V`,
sending `tmul γ (b i) (b j)` to the matrix unit `single _ i j 1`. -/
noncomputable def inflatedAlgebraEquivMunn (γ : _root_.LinearMap.BilinForm R V)
    (b : _root_.Module.Basis n R V) :
    InflatedAlgebra γ ≃ₙₐ[R] Matrix.MunnAlgebra (_root_.LinearMap.BilinForm.toMatrix b γ) :=
  let e : InflatedAlgebra γ ≃ₗ[R]
      Matrix.MunnAlgebra (_root_.LinearMap.BilinForm.toMatrix b γ) :=
    (InflatedAlgebra.basis γ b).equiv
      (Matrix.MunnAlgebra.stdBasis (_root_.LinearMap.BilinForm.toMatrix b γ)) (Equiv.refl (n × n))
  { toEquiv := e.toEquiv
    map_mul' := fun x y ↦ by
      have hbasis : ∀ i j : n, e (InflatedAlgebra.tmul γ (b i) (b j)) =
          Matrix.MunnAlgebra.single (_root_.LinearMap.BilinForm.toMatrix b γ) i j 1 := fun i j ↦ by
        have h : InflatedAlgebra.tmul γ (b i) (b j) = InflatedAlgebra.basis γ b (i, j) := by
          rw [InflatedAlgebra.basis_apply]
        rw [h, _root_.Module.Basis.equiv_apply, Equiv.refl_apply,
          Matrix.MunnAlgebra.stdBasis_apply]
      have hL : e.toLinearMap.comp (_root_.LinearMap.mulRight R y) =
          (_root_.LinearMap.mulRight R (e y)).comp e.toLinearMap :=
        (InflatedAlgebra.basis γ b).ext fun ⟨i, j⟩ ↦ by
          have hR : e.toLinearMap.comp
                (_root_.LinearMap.mulLeft R (InflatedAlgebra.tmul γ (b i) (b j))) =
              (_root_.LinearMap.mulLeft R
                (e (InflatedAlgebra.tmul γ (b i) (b j)))).comp e.toLinearMap :=
            (InflatedAlgebra.basis γ b).ext fun ⟨k, l⟩ ↦ by
              simp [hbasis, _root_.LinearMap.BilinForm.toMatrix_apply]
          simpa using _root_.LinearMap.congr_fun hR y
      exact _root_.LinearMap.congr_fun hL x
    map_add' := e.map_add'
    map_smul' := e.map_smul' }

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.inflatedAlgebraEquivMunn`. -/
theorem inflatedAlgebraEquivMunn_def (γ : _root_.LinearMap.BilinForm R V)
    (b : _root_.Module.Basis n R V) :
    inflatedAlgebraEquivMunn γ b =
      { (inflatedAlgebraEquivMunn γ b).toRingEquiv with
        map_smul' := (inflatedAlgebraEquivMunn γ b).map_smul' } := by rfl

@[simp, grind =] theorem inflatedAlgebraEquivMunn_tmul_basis (γ : _root_.LinearMap.BilinForm R V)
    (b : _root_.Module.Basis n R V) (i j : n) :
    inflatedAlgebraEquivMunn γ b (InflatedAlgebra.tmul γ (b i) (b j)) =
      Matrix.MunnAlgebra.single (_root_.LinearMap.BilinForm.toMatrix b γ) i j 1 := by
  change (InflatedAlgebra.basis γ b).equiv
      (Matrix.MunnAlgebra.stdBasis (_root_.LinearMap.BilinForm.toMatrix b γ)) (Equiv.refl (n × n))
      (InflatedAlgebra.tmul γ (b i) (b j)) = _
  have h : InflatedAlgebra.tmul γ (b i) (b j) = InflatedAlgebra.basis γ b (i, j) := by
    rw [InflatedAlgebra.basis_apply]
  rw [h, _root_.Module.Basis.equiv_apply, Equiv.refl_apply, Matrix.MunnAlgebra.stdBasis_apply]

@[simp, grind =] theorem inflatedAlgebraEquivMunn_symm_single (γ : _root_.LinearMap.BilinForm R V)
    (b : _root_.Module.Basis n R V) (i j : n) (a : R) :
    (inflatedAlgebraEquivMunn γ b).symm
        (Matrix.MunnAlgebra.single (_root_.LinearMap.BilinForm.toMatrix b γ) i j a) =
      a • InflatedAlgebra.tmul γ (b i) (b j) := by
  have h : Matrix.MunnAlgebra.single (_root_.LinearMap.BilinForm.toMatrix b γ) i j a =
      a • Matrix.MunnAlgebra.single (_root_.LinearMap.BilinForm.toMatrix b γ) i j 1 := by simp
  rw [h, map_smul, ← inflatedAlgebraEquivMunn_tmul_basis γ b i j,
    _root_.NonUnitalAlgEquiv.symm_apply_apply]

/-- Inverse of `PaperLib.LinearMap.BilinForm.inflatedAlgebraEquivMunn` on a unit matrix basis
element `single _ i j 1`. -/
theorem inflatedAlgebraEquivMunn_symm_single_one (γ : _root_.LinearMap.BilinForm R V)
    (b : _root_.Module.Basis n R V) (i j : n) :
    (inflatedAlgebraEquivMunn γ b).symm
        (Matrix.MunnAlgebra.single (_root_.LinearMap.BilinForm.toMatrix b γ) i j 1) =
      InflatedAlgebra.tmul γ (b i) (b j) := by simp

/-- Coordinate entry formula for `PaperLib.LinearMap.BilinForm.inflatedAlgebraEquivMunn` on any
pure tensor `tmul γ v w`. -/
theorem toMatrix_inflatedAlgebraEquivMunn_tmul (γ : _root_.LinearMap.BilinForm R V)
    (b : _root_.Module.Basis n R V) (v w : V) (i j : n) :
    (inflatedAlgebraEquivMunn γ b (InflatedAlgebra.tmul γ v w)).toMatrix i j =
      b.repr v i * b.repr w j := by
  change ((InflatedAlgebra.basis γ b).equiv
      (Matrix.MunnAlgebra.stdBasis (_root_.LinearMap.BilinForm.toMatrix b γ))
      (Equiv.refl (n × n)) (InflatedAlgebra.tmul γ v w)).toMatrix i j = _
  rw [← Matrix.MunnAlgebra.stdBasis_repr_apply
    (P := _root_.LinearMap.BilinForm.toMatrix b γ) _ (i, j)]
  simp [_root_.Module.Basis.equiv, mul_comm]

end CoordinateEquiv

end LinearMap.BilinForm

/-! ### Partial identity matrix `PaperLib.Matrix.partialOne` and rank normal form over fields -/

namespace Matrix

open _root_.Matrix

section PartialOne
variable (R : Type*) [Zero R] [One R]

/-- Rectangular `n × m` partial identity matrix over `R` with `1` on the first `r` diagonal entries
(`i.1 = j.1 ∧ i.1 < r`) and `0` elsewhere. -/
@[expose] def partialOne (n m r : ℕ) : _root_.Matrix (Fin n) (Fin m) R :=
  _root_.Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then 1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.partialOne`. -/
theorem partialOne_def (n m r : ℕ) :
    partialOne R n m r = _root_.Matrix.of fun i j ↦ if i.val = j.val ∧
        i.val < r then 1 else 0 := rfl

@[simp, grind =] theorem partialOne_apply {n m : ℕ} (r : ℕ) (i : Fin n) (j : Fin m) :
    partialOne R n m r i j = if i.val = j.val ∧ i.val < r then 1 else 0 := rfl

@[simp, grind =] theorem partialOne_zero (n m : ℕ) : partialOne R n m 0 = 0 := by ext; simp

/-- When `n ≤ r`, the square partial identity `PaperLib.Matrix.partialOne R n n r` is the identity
matrix `1`. -/
theorem partialOne_eq_one_of_le {n r : ℕ} (h : n ≤ r) : partialOne R n n r = 1 := by
  ext i j; simp only [partialOne_apply, _root_.Matrix.one_apply, Fin.ext_iff]
  by_cases hij : i.val = j.val <;> simp [hij, j.isLt.trans_le h]

@[simp, grind =] theorem partialOne_self (n : ℕ) : partialOne R n n n = 1 :=
  partialOne_eq_one_of_le R le_rfl

@[simp, grind =] theorem transpose_partialOne (n m r : ℕ) :
    (partialOne R n m r)ᵀ = partialOne R m n r := by
  ext i j; simp only [transpose_apply, partialOne_apply]
  by_cases hij : j.val = i.val
  · simp [hij]
  · simp [hij, Ne.symm hij]
end PartialOne

section RankNormalForm
variable {K : Type*} [Field K]

/-- Over a field `K`, any `n × m` matrix `P` has `P.rank ≤ n` and `P.rank ≤ m`. -/
theorem rank_le_height_and_width {n m : ℕ} (P : _root_.Matrix (Fin n) (Fin m) K) :
    P.rank ≤ n ∧ P.rank ≤ m := ⟨P.rank_le_height, P.rank_le_width⟩

/-- Over a field `K`, every rectangular matrix `P : Matrix (Fin n) (Fin m) K` can be transformed by
invertible matrices `A : Matrix (Fin n) (Fin n) K` and `B : Matrix (Fin m) (Fin m) K` into the
partial identity `PaperLib.Matrix.partialOne K n m P.rank`. -/
theorem exists_isUnit_mul_eq_partialOne_rank {n m : ℕ} (P : _root_.Matrix (Fin n) (Fin m) K) :
    ∃ (A : _root_.Matrix (Fin n) (Fin n) K) (B : _root_.Matrix (Fin m) (Fin m) K),
      IsUnit A ∧ IsUnit B ∧ A * P * B = partialOne K n m P.rank := by
  let f : (Fin m → K) →ₗ[K] (Fin n → K) := _root_.Matrix.toLin' P
  have hrank : P.rank = _root_.Module.finrank K (_root_.LinearMap.range f) :=
    (_root_.Matrix.finrank_range_mulVecLin P).symm
  set r := P.rank
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (_root_.LinearMap.ker f)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (_root_.LinearMap.range f)
  let eCR : C ≃ₗ[K] _root_.LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl (_root_.LinearMap.ker f) C hC).symm.trans
      f.quotKerEquivRange
  have hfinKer : _root_.Module.finrank K (_root_.LinearMap.ker f) = m - r := by
    have hsum := _root_.LinearMap.finrank_range_add_finrank_ker f
    rw [← hrank, _root_.Module.finrank_fin_fun] at hsum; omega
  have hfinW : _root_.Module.finrank K W = n - r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [← hrank, _root_.Module.finrank_fin_fun] at hsum; omega
  let bC : _root_.Module.Basis (Fin r) K C :=
    _root_.Module.finBasisOfFinrankEq K C (eCR.finrank_eq.trans hrank.symm)
  let bK : _root_.Module.Basis (Fin (m - r)) K (_root_.LinearMap.ker f) :=
    _root_.Module.finBasisOfFinrankEq K (_root_.LinearMap.ker f) hfinKer
  let bW : _root_.Module.Basis (Fin (n - r)) K W :=
    _root_.Module.finBasisOfFinrankEq K W hfinW
  let em : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le P.rank_le_width))
  let en : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le P.rank_le_height))
  let bDom : _root_.Module.Basis (Fin m) K (Fin m → K) :=
    ((bC.prod bK).map
      (Submodule.prodEquivOfIsCompl C (_root_.LinearMap.ker f) hC.symm)).reindex em
  let bCod : _root_.Module.Basis (Fin n) K (Fin n → K) :=
    (((bC.map eCR).prod bW).map
      (Submodule.prodEquivOfIsCompl (_root_.LinearMap.range f) W hW)).reindex en
  have hf_inl : ∀ k : Fin r, f (bDom (em (Sum.inl k))) = bCod (en (Sum.inl k)) := fun k ↦ by
    simp [bDom, bCod, eCR]
  have hf_inr : ∀ k : Fin (m - r), f (bDom (em (Sum.inr k))) = 0 := fun k ↦ by simp [bDom]
  have htoMat : _root_.LinearMap.toMatrix bDom bCod f = partialOne K n m r := by
    ext i j; rw [_root_.LinearMap.toMatrix_apply, partialOne_apply]
    obtain ⟨k | k, rfl⟩ := em.surjective j
    · have hjk : (em (Sum.inl k)).val = k.val := by simp [em]
      have hnk : (en (Sum.inl k)).val = k.val := by simp [en]
      rw [hf_inl k, _root_.Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hik : i = en (Sum.inl k)
      · subst hik; simp [hnk, hjk, k.isLt]
      · simp [hik, show i.val ≠ (em (Sum.inl k)).val by
          rw [hjk, ← hnk]; exact fun h ↦ hik (Fin.ext h)]
    · have hjk : (em (Sum.inr k)).val = r + k.val := by simp [em]
      rw [hf_inr k, map_zero, zero_apply]
      rcases (show ¬ i.val < r ∨ i.val ≠ (em (Sum.inr k)).val by rw [hjk]; omega) with h | h <;>
        simp [h]
  let stdM := Pi.basisFun K (Fin m)
  let stdN := Pi.basisFun K (Fin n)
  refine ⟨bCod.toMatrix stdN, stdM.toMatrix bDom,
    isUnit_iff_exists_inv.mpr ⟨stdN.toMatrix bCod, bCod.toMatrix_mul_toMatrix_flip stdN⟩,
    isUnit_iff_exists_inv.mpr ⟨bDom.toMatrix stdM, stdM.toMatrix_mul_toMatrix_flip bDom⟩, ?_⟩
  have hP : _root_.LinearMap.toMatrix stdM stdN f = P := by
    simp [stdM, stdN, f]
  rw [← hP, ← htoMat]
  exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bDom stdM bCod stdN f

/-- Over a field `K`, the rank of `PaperLib.Matrix.partialOne K n m r` is `min r (min n m)`. -/
@[simp, grind =] theorem rank_partialOne (n m r : ℕ) :
    (partialOne K n m r).rank = min r (min n m) := by
  set k := min r (min n m)
  have hkr : k ≤ r := min_le_left _ _
  have hkn : k ≤ n := (min_le_right _ _).trans (min_le_left _ _)
  have hkm : k ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have heq : partialOne K n m r = partialOne K n m k := by
    ext i j; simp only [partialOne_apply]
    have hij : (i.val = j.val ∧ i.val < r) ↔ (i.val = j.val ∧ i.val < k) :=
      ⟨fun ⟨he, hlt⟩ ↦ ⟨he, lt_min hlt (lt_min i.isLt (he ▸ j.isLt))⟩,
        fun ⟨he, hlt⟩ ↦ ⟨he, hlt.trans_le hkr⟩⟩
    simp [hij]
  rw [heq]; apply le_antisymm
  · refine (rank_le_card_of_support_subset _
        (Finset.univ.filter fun i : Fin n ↦ i.val < k) ?_).trans ?_
    · intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      by_contra hge; exact hi (funext fun j ↦ by simp [_root_.Matrix.row_apply, hge])
    · have hcard : (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
          Finset.map ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩ Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
      rw [hcard, Finset.card_map, Finset.card_fin]
  · have hsub : (partialOne K n m k).submatrix (Fin.castLE hkn) (Fin.castLE hkm) = 1 := by
      ext i j; simp only [submatrix_apply, partialOne_apply, Fin.val_castLE,
        _root_.Matrix.one_apply, Fin.ext_iff]
      by_cases hij : i.val = j.val <;> simp [hij, i.isLt]
    have hle := rank_submatrix_le (partialOne K n m k) (Fin.castLE hkn) (Fin.castLE hkm)
    rwa [hsub, rank_one, Fintype.card_fin] at hle

/-- Over a field `K`, every rectangular Brown--Munn sandwich algebra
`PaperLib.Matrix.MunnAlgebra P` is isomorphic as a non-unital `K`-algebra to
`PaperLib.Matrix.MunnAlgebra (PaperLib.Matrix.partialOne K n m P.rank)`. -/
noncomputable def MunnAlgebra.equivPartialOneRank {n m : ℕ} (P : _root_.Matrix (Fin n) (Fin m) K) :
    MunnAlgebra P ≃ₙₐ[K] MunnAlgebra (partialOne K n m P.rank) :=
  let hAB := (exists_isUnit_mul_eq_partialOne_rank P).choose_spec.choose_spec
  (MunnAlgebra.mulEquivOfIsUnit P hAB.1 hAB.2.1).trans (MunnAlgebra.congr hAB.2.2)
end RankNormalForm

/-! ### Concrete `[Nontrivial R]` benchmark for `MunnAlgebra (partialOne R 2 2 1)` -/

namespace MunnAlgebra
/-- Over any nontrivial commutative ring `R`,
`PaperLib.Matrix.MunnAlgebra (PaperLib.Matrix.partialOne R 2 2 1)` is nontrivial, non-commutative
(`e_{00} * e_{01} ≠ e_{01} * e_{00}`), and has no two-sided identity. -/
theorem partialOne_two_two_one_noncomm_and_no_identity {R : Type*} [CommRing R] [Nontrivial R] :
    Nontrivial (MunnAlgebra (partialOne R 2 2 1)) ∧
      single (partialOne R 2 2 1) 0 0 1 * single (partialOne R 2 2 1) 0 1 1 ≠
        single (partialOne R 2 2 1) 0 1 1 * single (partialOne R 2 2 1) 0 0 1 ∧
      ¬ ∃ e : MunnAlgebra (partialOne R 2 2 1), ∀ x, e * x = x ∧ x * e = x := by
  let P := partialOne R 2 2 1
  refine ⟨inferInstance, ?_, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun (congrArg toMatrix hcomm) 0) 1
    simp at h01
  · rintro ⟨e, he⟩
    have h11 := congrFun (congrFun (congrArg toMatrix (he (single P 1 1 1)).1) 1) 1
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_two] at h11
end MunnAlgebra
end Matrix

namespace LinearMap.BilinForm
/-- Over a field `K`, given `γ : LinearMap.BilinForm K V` and `b : Module.Basis (Fin n) K V`,
`PaperLib.LinearMap.BilinForm.InflatedAlgebra γ` is isomorphic as a non-unital `K`-algebra to
`PaperLib.Matrix.MunnAlgebra (PaperLib.Matrix.partialOne K n n
(LinearMap.BilinForm.toMatrix b γ).rank)`. -/
noncomputable def inflatedAlgebraEquivPartialOne {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} (γ : _root_.LinearMap.BilinForm K V)
    (b : _root_.Module.Basis (Fin n) K V) :
    InflatedAlgebra γ ≃ₙₐ[K]
      Matrix.MunnAlgebra
        (Matrix.partialOne K n n (_root_.LinearMap.BilinForm.toMatrix b γ).rank) :=
  (inflatedAlgebraEquivMunn γ b).trans
    (Matrix.MunnAlgebra.equivPartialOneRank (_root_.LinearMap.BilinForm.toMatrix b γ))

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.inflatedAlgebraEquivPartialOne`. -/
theorem inflatedAlgebraEquivPartialOne_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (γ : _root_.LinearMap.BilinForm K V) (b : _root_.Module.Basis (Fin n) K V) :
    inflatedAlgebraEquivPartialOne γ b =
      (inflatedAlgebraEquivMunn γ b).trans
        (Matrix.MunnAlgebra.equivPartialOneRank (_root_.LinearMap.BilinForm.toMatrix b γ)) := by
  rfl
end LinearMap.BilinForm

end PaperLib
