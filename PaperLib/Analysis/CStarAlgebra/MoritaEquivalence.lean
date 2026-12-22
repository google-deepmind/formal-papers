module

public import PaperLib.Analysis.CStarAlgebra.Imprimitivity

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Conjugate Imprimitivity Bimodules and Strong Morita Equivalence

Defines the conjugate imprimitivity bimodule `CStarAlgebra.ConjBimodule E` ($\overline{E}$) of a
Rieffel $B$--$A$ imprimitivity bimodule $E$ and universe-polymorphic strong Morita equivalence
`CStarAlgebra.IsMoritaEquivalent B A` between (possibly non-unital) complex $C^*$-algebras, proving
reflexivity, symmetry, transfer along $*$-isomorphisms across arbitrary universes, and the
`[Nontrivial]` negative witness `¬ IsMoritaEquivalent ℂ (ℂ × ℂ)`.

## Main declarations

- `CStarAlgebra.ConjBimodule`, `CStarAlgebra.ConjBimodule.instImprimitivityBimodule`: conjugate
  Banach space and $A$--$B$ Rieffel imprimitivity bimodule $\overline{E}$.
- `CStarAlgebra.IsMoritaEquivalent`, `CStarAlgebra.IsMoritaEquivalent.of_imprimitivityBimodule`,
  `CStarAlgebra.IsMoritaEquivalent.refl`, `CStarAlgebra.IsMoritaEquivalent.symm`,
  `CStarAlgebra.IsMoritaEquivalent.ofLeftEquiv`, `CStarAlgebra.IsMoritaEquivalent.ofStarAlgEquiv`:
  universe-polymorphic strong Morita equivalence and equivalence-relation / isomorphism properties.
- `CStarAlgebra.not_isMoritaEquivalent_complex_prod`: $\mathbb{C}$ is not strongly Morita
  equivalent to $\mathbb{C} \times \mathbb{C}$.
-/

@[expose] public section

open MulOpposite
open scoped CStarAlgebra ComplexOrder ComplexStarModule InnerProductSpace

namespace CStarAlgebra

/-- Nominal conjugate wrapper $\overline{E}$ of a Banach space / imprimitivity bimodule $E$, with
conjugated complex scalar action $c \cdot \overline{x} = \overline{\bar{c} x}$. -/
structure ConjBimodule (E : Type*) where
  /-- Wrap an element of $E$ in `ConjBimodule E`. -/
  mk ::
  /-- Underlying element of $E$. -/
  val : E

namespace ConjBimodule

variable {B A E : Type*}

@[ext] lemma ext {x y : ConjBimodule E} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

@[simp] lemma mk_val (x : ConjBimodule E) : (⟨x.val⟩ : ConjBimodule E) = x := rfl

section Normed
variable [NormedAddCommGroup E]

/-- Additive group structure on `ConjBimodule E` inherited from `E`. -/
instance instAddCommGroup : AddCommGroup (ConjBimodule E) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)

@[simp] lemma val_zero : (0 : ConjBimodule E).val = 0 := rfl

@[simp] lemma val_add (x y : ConjBimodule E) : (x + y).val = x.val + y.val := rfl

/-- Normed additive group structure on `ConjBimodule E` with `‖⟨x⟩‖ = ‖x‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ConjBimodule E) where
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  edist_dist x y := edist_dist x.val y.val
  dist_eq x y := dist_eq_norm_neg_add x.val y.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)

@[simp] lemma norm_mk (x : E) : ‖(⟨x⟩ : ConjBimodule E)‖ = ‖x‖ := rfl

/-- Conjugated complex scalar multiplication `c • ⟨x⟩ = ⟨star c • x⟩` on `ConjBimodule E`. -/
instance instSMulComplex [NormedSpace ℂ E] : SMul ℂ (ConjBimodule E) :=
  ⟨fun c x ↦ ⟨star c • x.val⟩⟩

/-- Complex module structure on `ConjBimodule E` via conjugated scalars. -/
instance instModuleComplex [NormedSpace ℂ E] : Module ℂ (ConjBimodule E) where
  one_smul x := ext <| by change star (1 : ℂ) • x.val = x.val; rw [star_one, one_smul]
  mul_smul c d x := ext <| by
    change star (c * d) • x.val = star c • (star d • x.val)
    rw [star_mul, mul_comm (star d) (star c), mul_smul]
  smul_zero c := ext (smul_zero (star c))
  smul_add c x y := ext (smul_add (star c) x.val y.val)
  add_smul c d x := ext <| by
    change star (c + d) • x.val = star c • x.val + star d • x.val; rw [star_add, add_smul]
  zero_smul x := ext <| by change star (0 : ℂ) • x.val = 0; rw [star_zero, zero_smul]

/-- Complex normed space structure on `ConjBimodule E`. -/
instance instNormedSpaceComplex [NormedSpace ℂ E] : NormedSpace ℂ (ConjBimodule E) where
  norm_smul_le c x := by
    change ‖star c • x.val‖ ≤ ‖c‖ * ‖x.val‖; rw [← norm_star c]; exact norm_smul_le (star c) x.val

/-- Completeness of `ConjBimodule E` transferred from `E` via the isometric bijection `val`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ConjBimodule E) :=
  (IsometryEquiv.mk ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ _ ↦ rfl).completeSpace_iff.mpr ‹_›

end Normed

section Bimodule
variable [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMul B E] [IsScalarTower ℂ B E] [CStarModule B E]
  [SMul Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- Left $A$-action `a • ⟨x⟩ = ⟨op (star a) • x⟩` on `ConjBimodule E`. -/
instance instSMulLeft : SMul A (ConjBimodule E) := ⟨fun a x ↦ ⟨op (star a) • x.val⟩⟩

/-- Scalar-tower compatibility between $\mathbb{C}$ and $A$ on `ConjBimodule E`. -/
instance instIsScalarTowerLeft : IsScalarTower ℂ A (ConjBimodule E) where
  smul_assoc c a x := ext <| by
    change op (star (c • a)) • x.val = star c • (op (star a) • x.val)
    rw [star_smul, op_smul, smul_assoc]

/-- Left $A$-valued inner product on `ConjBimodule E`
(`leftInner A x y = rightInner A x.val y.val`). -/
instance instInnerLeft : Inner A (ConjBimodule E) := ⟨fun x y ↦ rightInner A y.val x.val⟩

/-- Left Hilbert $A$-module structure on `ConjBimodule E`. -/
instance instCStarModuleLeft : CStarModule A (ConjBimodule E) where
  inner_add_right {_ _ _} := rightInner_add_left _ _ _
  inner_self_nonneg {x} := rightInner_self_nonneg x.val
  inner_self {x} := (rightInner_self_eq_zero_iff x.val).trans ⟨ext, congrArg val⟩
  inner_smul_right {a x y} := by
    change rightInner A (op (star a) • y.val) x.val = a * rightInner A y.val x.val
    rw [rightInner_smul_left, star_star]
  inner_smul_right_complex {c x y} := by
    change rightInner A (star c • y.val) x.val = c • rightInner A y.val x.val
    rw [rightInner_smul_left_complex, star_star]
  star_inner x y := star_rightInner y.val x.val
  norm_eq_sqrt_norm_inner_self {x} := by
    change ‖x.val‖ = √‖rightInner A x.val x.val‖
    rw [rightInner_def, MulOpposite.norm_unop, CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ)]

/-- Right $B$-action `b • ⟨x⟩ = ⟨star (unop b) • x⟩` on `ConjBimodule E`. -/
instance instSMulRight : SMul Bᵐᵒᵖ (ConjBimodule E) := ⟨fun b x ↦ ⟨star (unop b) • x.val⟩⟩

/-- Scalar-tower compatibility between $\mathbb{C}$ and $B^{\mathrm{op}}$ on `ConjBimodule E`. -/
instance instIsScalarTowerRight : IsScalarTower ℂ Bᵐᵒᵖ (ConjBimodule E) where
  smul_assoc c b x := ext <| by
    change star (unop (c • b)) • x.val = star c • (star (unop b) • x.val)
    rw [unop_smul, star_smul, smul_assoc]

/-- Commutativity of left $A$ and right $B^{\mathrm{op}}$ actions on `ConjBimodule E`. -/
instance instSMulCommClass : SMulCommClass A Bᵐᵒᵖ (ConjBimodule E) :=
  ⟨fun a b x ↦ ext (smul_comm (star (unop b)) (op (star a)) x.val).symm⟩

/-- Right $B^{\mathrm{op}}$-valued inner product on `ConjBimodule E`. -/
instance instInnerRight : Inner Bᵐᵒᵖ (ConjBimodule E) := ⟨fun x y ↦ op (leftInner B x.val y.val)⟩

/-- Right Hilbert $B$-module structure on `ConjBimodule E`. -/
instance instCStarModuleRight : CStarModule Bᵐᵒᵖ (ConjBimodule E) where
  inner_add_right {x y₁ y₂} := by
    change op (leftInner B x.val (y₁.val + y₂.val)) =
      op (leftInner B x.val y₁.val) + op (leftInner B x.val y₂.val)
    rw [leftInner_add_right, op_add]
  inner_self_nonneg {x} := op_nonneg.mpr (leftInner_self_nonneg x.val)
  inner_self {x} := (MulOpposite.op_eq_zero_iff (a := leftInner B x.val x.val)).trans <|
    (leftInner_self_eq_zero_iff x.val).trans ⟨ext, congrArg val⟩
  inner_smul_right {b x y} := by
    change op (leftInner B x.val (star (unop b) • y.val)) = b * op (leftInner B x.val y.val)
    rw [leftInner_smul_right, star_star]
    conv_rhs => rw [← op_unop b]
    rw [← op_mul]
  inner_smul_right_complex {c x y} := by
    change op (leftInner B x.val (star c • y.val)) = c • op (leftInner B x.val y.val)
    rw [leftInner_smul_right_complex, star_star, op_smul]
  star_inner x y := by
    change star (op (leftInner B x.val y.val)) = op (leftInner B y.val x.val)
    rw [← op_star, star_leftInner]
  norm_eq_sqrt_norm_inner_self {x} := by
    change ‖x.val‖ = √‖op (leftInner B x.val x.val)‖
    rw [MulOpposite.norm_op, leftInner_def, CStarModule.norm_eq_sqrt_norm_inner_self (A := B)]

/-- The conjugate bimodule $\overline{E}$ of a Rieffel $B$--$A$ imprimitivity bimodule $E$ is a
Rieffel $A$--$B$ imprimitivity bimodule. -/
instance instImprimitivityBimodule [ImprimitivityBimodule B A E] :
    ImprimitivityBimodule A B (ConjBimodule E) where
  assoc x y z := ext <| by
    change op (star (rightInner A x.val y.val)) • z.val = star (leftInner B y.val z.val) • x.val
    rw [star_rightInner, star_leftInner, ImprimitivityBimodule.assoc (B := B) (A := A)]
  full_right := by
    have hset : (Set.range fun p : ConjBimodule E × ConjBimodule E ↦ rightInner B p.1 p.2) =
        Set.range fun p : E × E ↦ leftInner B p.1 p.2 := by
      ext b; exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(x.val, y.val), h⟩, fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(⟨x⟩, ⟨y⟩), h⟩⟩
    rw [hset]; exact ImprimitivityBimodule.full_left (B := B) (A := A) (E := E)
  full_left := by
    have hset : (Set.range fun p : ConjBimodule E × ConjBimodule E ↦ leftInner A p.1 p.2) =
        Set.range fun p : E × E ↦ rightInner A p.1 p.2 := by
      ext a; exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(x.val, y.val), h⟩, fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(⟨x⟩, ⟨y⟩), h⟩⟩
    rw [hset]; exact ImprimitivityBimodule.full_right (B := B) (A := A) (E := E)

end Bimodule
end ConjBimodule

section MoritaEquivalence

universe u v w

/-- Strong Morita equivalence between (possibly non-unital) complex $C^*$-algebras `B : Type u` and
`A : Type v`: there exists a Rieffel $B$--$A$ imprimitivity bimodule in `Type (max u v)`. -/
def IsMoritaEquivalent (B : Type u) (A : Type v)
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
    (_ : SMul B E) (_ : IsScalarTower ℂ B E) (_ : CStarModule B E)
    (_ : SMul Aᵐᵒᵖ E) (_ : IsScalarTower ℂ Aᵐᵒᵖ E) (_ : SMulCommClass B Aᵐᵒᵖ E)
    (_ : CStarModule Aᵐᵒᵖ E),
    ImprimitivityBimodule B A E

/-- Definitional unfolding of `CStarAlgebra.IsMoritaEquivalent`. -/
theorem isMoritaEquivalent_def (B : Type u) (A : Type v)
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsMoritaEquivalent B A ↔
      ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
        (_ : SMul B E) (_ : IsScalarTower ℂ B E) (_ : CStarModule B E)
        (_ : SMul Aᵐᵒᵖ E) (_ : IsScalarTower ℂ Aᵐᵒᵖ E) (_ : SMulCommClass B Aᵐᵒᵖ E)
        (_ : CStarModule Aᵐᵒᵖ E),
        ImprimitivityBimodule B A E := Iff.rfl

/-- Constructor building `IsMoritaEquivalent B A` directly from an imprimitivity bimodule
`E : Type (max u v)`. -/
theorem IsMoritaEquivalent.of_imprimitivityBimodule {B : Type u} {A : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [SMul B E] [IsScalarTower ℂ B E] [CStarModule B E]
    [SMul Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
    [ImprimitivityBimodule B A E] : IsMoritaEquivalent B A :=
  ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

open scoped WithCStarModule in
/-- Strong Morita equivalence is reflexive on every $C^*$-algebra `A`. -/
theorem IsMoritaEquivalent.refl (A : Type u)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : IsMoritaEquivalent A A :=
  IsMoritaEquivalent.of_imprimitivityBimodule A

/-- Strong Morita equivalence is symmetric, witnessed by `ConjBimodule E`. -/
@[symm] theorem IsMoritaEquivalent.symm {B : Type u} {A : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : IsMoritaEquivalent B A) : IsMoritaEquivalent A B := by
  rcases h with ⟨E, _, _, _, _, _, _, _, _, _, _, _⟩
  exact IsMoritaEquivalent.of_imprimitivityBimodule (ConjBimodule E)

/-- Pulls back a $B$--$A$ imprimitivity bimodule `E : Type v` along a $*$-isomorphism
`e : C ≃⋆ₐ[ℂ] B` while universe-lifting to `ULift.{u} E : Type (max v u)`. -/
theorem IsMoritaEquivalent.ofLeftEquiv {C : Type u} {B : Type w} {A : Type v}
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (e : C ≃⋆ₐ[ℂ] B) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [SMul B E] [IsScalarTower ℂ B E] [CStarModule B E]
    [SMul Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass B Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
    [ImprimitivityBimodule B A E] : IsMoritaEquivalent C A := by
  let L := ULift.{u} E
  let smulC : SMul C L := ⟨fun c x ↦ .up (e c • x.down)⟩
  let towerC : @IsScalarTower ℂ C L _ smulC _ := ⟨fun z c x ↦ ULift.ext <| by
    change e (z • c) • x.down = z • (e c • x.down); rw [map_smul, smul_assoc]⟩
  let innerC : Inner C L := ⟨fun x y ↦ e.symm (inner B x.down y.down)⟩
  let modC : @CStarModule C L _ _ _ _ _ _ smulC _ _ :=
    { toInner := innerC
      inner_add_right := fun {x y₁ y₂} ↦ by
        change e.symm (inner B x.down (y₁.down + y₂.down)) =
          e.symm (inner B x.down y₁.down) + e.symm (inner B x.down y₂.down)
        rw [CStarModule.inner_add_right, map_add]
      inner_self_nonneg := fun {x} ↦ by
        change 0 ≤ e.symm.toNonUnitalStarAlgHom (inner B x.down x.down)
        rw [← map_zero e.symm.toNonUnitalStarAlgHom]
        exact OrderHomClass.mono e.symm.toNonUnitalStarAlgHom
          (CStarModule.inner_self_nonneg (x := x.down))
      inner_self := fun {x} ↦ by
        change e.symm (inner B x.down x.down) = 0 ↔ x = 0
        rw [map_eq_zero_iff e.symm e.symm.injective, CStarModule.inner_self]
        exact ⟨ULift.ext, congrArg ULift.down⟩
      inner_smul_right := fun {c x y} ↦ by
        change e.symm (inner B x.down (e c • y.down)) = c * e.symm (inner B x.down y.down)
        rw [CStarModule.inner_smul_right, map_mul, e.symm_apply_apply]
      inner_smul_right_complex := fun {z x y} ↦ by
        change e.symm (inner B x.down (z • y.down)) = z • e.symm (inner B x.down y.down)
        rw [CStarModule.inner_smul_right_complex, map_smul]
      star_inner := fun x y ↦ by
        change star (e.symm (inner B x.down y.down)) = e.symm (inner B y.down x.down)
        rw [← map_star, CStarModule.star_inner]
      norm_eq_sqrt_norm_inner_self := fun {x} ↦ by
        change ‖x.down‖ = √‖e.symm (inner B x.down x.down)‖
        rw [(StarAlgEquiv.isometry e.symm).norm_map_of_map_zero (map_zero _),
          CStarModule.norm_eq_sqrt_norm_inner_self (A := B)] }
  let smulA : SMul Aᵐᵒᵖ L := ⟨fun a x ↦ .up (a • x.down)⟩
  let towerA : @IsScalarTower ℂ Aᵐᵒᵖ L _ smulA _ := ⟨fun z a x ↦ ULift.ext (smul_assoc z a x.down)⟩
  let commCA : @SMulCommClass C Aᵐᵒᵖ L smulC smulA :=
    ⟨fun c a x ↦ ULift.ext (smul_comm (e c) a x.down)⟩
  let innerA : Inner Aᵐᵒᵖ L := ⟨fun x y ↦ inner Aᵐᵒᵖ x.down y.down⟩
  let modA : @CStarModule Aᵐᵒᵖ L _ _ _ _ _ _ smulA _ _ :=
    { toInner := innerA
      inner_add_right := CStarModule.inner_add_right
      inner_self_nonneg := CStarModule.inner_self_nonneg
      inner_self := CStarModule.inner_self.trans ⟨ULift.ext, congrArg ULift.down⟩
      inner_smul_right := CStarModule.inner_smul_right
      inner_smul_right_complex := CStarModule.inner_smul_right_complex
      star_inner := fun x y ↦ CStarModule.star_inner x.down y.down
      norm_eq_sqrt_norm_inner_self := fun {x} ↦
        CStarModule.norm_eq_sqrt_norm_inner_self (x := x.down) }
  refine ⟨L, inferInstance, inferInstance, inferInstance, smulC, towerC, modC, smulA, towerA,
    commCA, modA, @ImprimitivityBimodule.mk C A L _ _ _ _ _ _ _ _ _
      smulC towerC modC smulA towerA commCA modA ?_ ?_ ?_⟩
  · intro x y z; refine ULift.ext ?_
    change e (e.symm (leftInner B x.down y.down)) • z.down =
      op (rightInner A y.down z.down) • x.down
    rw [e.apply_symm_apply, ImprimitivityBimodule.assoc (B := B) (A := A)]
  · have hset : (Set.range fun p : L × L ↦ @rightInner A L innerA p.1 p.2) =
        Set.range fun p : E × E ↦ rightInner A p.1 p.2 := by
      ext a; exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(x.down, y.down), h⟩, fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(.up x, .up y), h⟩⟩
    rw [hset]; exact ImprimitivityBimodule.full_right (B := B) (A := A) (E := E)
  · refine Submodule.dense_iff_topologicalClosure_eq_top.mp ?_
    have hdenseB := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (ImprimitivityBimodule.full_left (B := B) (A := A) (E := E))
    rw [Metric.dense_iff]; intro c ε hε
    obtain ⟨w, hw_dist, hw_mem⟩ := Metric.dense_iff.mp hdenseB (e c) ε hε
    refine ⟨e.symm w, ?_, ?_⟩
    · rw [Metric.mem_ball] at hw_dist ⊢
      rwa [← (StarAlgEquiv.isometry e).dist_eq (e.symm w) c, e.apply_symm_apply]
    · refine Submodule.span_induction (fun _ ⟨⟨x, y⟩, h⟩ ↦ h ▸ Submodule.subset_span
        ⟨(.up x, .up y), rfl⟩) (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hw_mem

open scoped WithCStarModule in
/-- Any $*$-isomorphism `e : B ≃⋆ₐ[ℂ] A` induces strong Morita equivalence across arbitrary
universes. -/
theorem IsMoritaEquivalent.ofStarAlgEquiv {B : Type u} {A : Type v}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (e : B ≃⋆ₐ[ℂ] A) : IsMoritaEquivalent B A :=
  IsMoritaEquivalent.ofLeftEquiv e A

/-- Negative `[Nontrivial]` witness for `IsMoritaEquivalent`: $\mathbb{C}$ is NOT strongly Morita
equivalent to $\mathbb{C} \times \mathbb{C}$. -/
theorem not_isMoritaEquivalent_complex_prod : ¬ IsMoritaEquivalent ℂ (ℂ × ℂ) := by
  intro h; rcases h with ⟨E, _, _, _, _, _, _, _, hTowerR, _, _, _⟩
  have hex : ∀ p : ℂ × ℂ, p ≠ 0 → ∃ x : E, op p • x ≠ 0 := fun p hp ↦ by
    by_contra! hall
    have hsub : (Submodule.span ℂ (Set.range fun q : E × E ↦ rightInner (ℂ × ℂ) q.1 q.2) :
        Set (ℂ × ℂ)) ⊆ {w : ℂ × ℂ | w * p = 0} := fun w hw ↦
      Submodule.span_induction (fun _ ⟨⟨x, y⟩, h⟩ ↦ h ▸ by
        have h0 : rightInner (ℂ × ℂ) x (op p • y) = 0 := by rw [hall y, rightInner_zero_right]
        rwa [rightInner_smul_right] at h0) (zero_mul p)
        (fun u v _ _ hu hv ↦ by change (u + v) * p = 0; rw [add_mul, hu, hv, add_zero])
        (fun c u _ hu ↦ by change (c • u) * p = 0; rw [smul_mul_assoc, hu, smul_zero]) hw
    have hcl := closure_minimal hsub (isClosed_eq (continuous_mul_const p) continuous_const)
    have htop := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (ImprimitivityBimodule.full_right (B := ℂ) (A := ℂ × ℂ) (E := E))
    have h1p : (1 : ℂ × ℂ) * p = 0 := hcl (htop 1)
    exact hp (one_mul p ▸ h1p)
  obtain ⟨x₁, hu₁⟩ := hex (1, 0) (by simp)
  obtain ⟨x₂, hu₂⟩ := hex (0, 1) (by simp)
  let u₁ := op ((1, 0) : ℂ × ℂ) • x₁
  let u₂ := op ((0, 1) : ℂ × ℂ) • x₂
  have horth : rightInner (ℂ × ℂ) u₁ u₂ = 0 := by
    dsimp only [u₁, u₂]; rw [rightInner_smul_left, rightInner_smul_right]; ext <;> simp
  have hassoc := ImprimitivityBimodule.assoc (B := ℂ) (A := ℂ × ℂ) u₁ u₁ u₂
  have hop0 : op (0 : ℂ × ℂ) • u₁ = 0 := by
    have h0 : op (0 : ℂ × ℂ) = (0 : ℂ) • op (1 : ℂ × ℂ) := by simp
    rw [h0, hTowerR.smul_assoc (0 : ℂ) (op (1 : ℂ × ℂ)) u₁, zero_smul]
  rw [horth, hop0] at hassoc
  have hmul : leftInner ℂ u₁ u₁ * leftInner ℂ u₂ u₂ = 0 := by
    rw [← leftInner_smul_left, hassoc, leftInner_zero_left]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hu₁ ((leftInner_self_eq_zero_iff u₁).mp h1)
  · exact hu₂ ((leftInner_self_eq_zero_iff u₂).mp h2)

end MoritaEquivalence
end CStarAlgebra
