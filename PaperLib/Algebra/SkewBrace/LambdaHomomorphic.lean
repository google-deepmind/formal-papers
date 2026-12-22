module

public import PaperLib.Algebra.SkewBrace.Holomorph
public import PaperLib.Algebra.SkewBrace.TwoSided

import Mathlib.Algebra.Group.Ext

/-!
# Graph Subgroups of the Holomorph and $\lambda$-Homomorphic Skew Left Braces

This module formalizes the unquotiented Bachiller bijection between skew left brace structures on a
fixed additive group `(G, +)` and regular subgroups of `Holomorph (Multiplicative G)`, graph
subgroups of the group holomorph $\mathrm{Hol}(G)$, and the theory and generating-set construction
of $\lambda$-homomorphic skew left braces (Bardakov--Neshchadim--Yadav), building directly on
`Holomorph.IsRegularSubgroup`, `SkewLeftBraceOn`, and `SkewLeftBrace.regularSubgroup` from
`PaperLib.Algebra.SkewBrace.Holomorph`.

## Main declarations

- `SkewLeftBraceOn.equivRegularSubgroup`, `SkewLeftBraceOn.equivRegularSubgroup_apply`,
  `SkewLeftBraceOn.equivRegularSubgroup_symm_apply`: canonical unquotiented bijection
  `SkewLeftBraceOn G ≃ Holomorph.RegularSubgroup G` sending `B` to `B.regularSubgroup`.
- `Holomorph.graphSet`, `Holomorph.graphSubgroup`,
  `Holomorph.isRegularSubgroup_of_coe_eq_graphSet`,
  `Holomorph.isRegularSubgroup_graphSubgroup`,
  `Holomorph.exists_subgroup_coe_eq_graphSet_iff`: graph subsets `{(g, φ g) | g : G}` in
  `Holomorph G`, regularity of subgroups with carrier `graphSet φ`, and the generating-set
  criterion `x⁻¹ * φ y x ∈ φ.ker`.
- `SkewLeftBrace.IsLambdaHomomorphic`, `SkewLeftBrace.lambdaAddGroupHom`,
  `SkewLeftBrace.lambdaMulAutAddHom`, `SkewLeftBrace.addGraphSet`,
  `SkewLeftBrace.addGraphSet_lambdaAddGroupHom`,
  `SkewLeftBrace.exists_subgroup_coe_eq_addGraphSet_iff`,
  `SkewLeftBrace.isRegularSubgroup_of_coe_eq_addGraphSet`, `SkewLeftBrace.ofAddGroupHom`,
  `SkewLeftBrace.ofLambdaHomOnGenerators`, `LeftBrace.ofLambdaHomOnGenerators`,
  `SkewLeftBrace.existsUnique_lambdaHom_of_isLambdaHomomorphic`: $\lambda$-homomorphic skew left
  braces, identification of their canonical regular holomorph subgroup `regularSubgroup A` with
  `addGraphSet (lambdaAddGroupHom A)`, and generating-set builders and converse.
- `LeftBrace.IntSign`, `LeftBrace.IntSign.not_isTrivial`,
  `LeftBrace.IntSign.instIsLambdaHomomorphic`, `ZMod4LeftBrace.instIsLambdaHomomorphic`,
  `ZMod8TwoSidedBrace.not_isLambdaHomomorphic`: positive and negative witnesses.

## References

* T. Nasybullov, I. Novikov, *Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$*,
  arXiv:2408.06589 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SkewLeftBraceOn

section RegularSubgroupBijection
variable (G : Type*) [AddGroup G]

/-- **Bachiller bijection** between skew left brace structures on a fixed additive group `(G, +)`
and regular subgroups of `Holomorph (Multiplicative G)`, sending `B` to `B.regularSubgroup`. -/
noncomputable def equivRegularSubgroup :
    SkewLeftBraceOn G ≃ Holomorph.RegularSubgroup G where
  toFun B := ⟨B.regularSubgroup, B.isRegularSubgroup_regularSubgroup⟩
  invFun H :=
    SkewLeftBraceOn.ofAddEquiv
      (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.val) (hH := H.property))
  left_inv B := by
    apply SkewLeftBraceOn.ext
    apply Group.ext
    funext x y
    change (SkewLeftBrace.RegularSubgroupBrace.ofAdd (H := B.regularSubgroup)
        (hH := B.isRegularSubgroup_regularSubgroup) x *
        SkewLeftBrace.RegularSubgroupBrace.ofAdd (H := B.regularSubgroup)
          (hH := B.isRegularSubgroup_regularSubgroup) y).toAdd =
      @HMul.hMul G G G (@instHMul G B.mulGroup.toMul) x y
    rw [SkewLeftBrace.RegularSubgroupBrace.toAdd_mul]
    have hmem : Holomorph.congr B.addEquiv.toMultiplicative
        (SkewLeftBrace.toHolomorphHom B.Carrier (Carrier.ofAdd x)) ∈ B.regularSubgroup :=
      ⟨SkewLeftBrace.toHolomorphHom B.Carrier (Carrier.ofAdd x),
        (SkewLeftBrace.mem_regularSubgroup_iff _).mpr ⟨Carrier.ofAdd x, rfl⟩, rfl⟩
    have hlam := B.isRegularSubgroup_regularSubgroup.lambda_eq_right_of_mem hmem
    have hleft : (Holomorph.congr B.addEquiv.toMultiplicative
        (SkewLeftBrace.toHolomorphHom B.Carrier (Carrier.ofAdd x))).left =
        Multiplicative.ofAdd x := by
      rw [Holomorph.congr_left]; rfl
    rw [← hleft, hlam, Holomorph.congr_right, MulAut.congr_apply]
    change x + (SkewLeftBrace.lambdaFun (Carrier.ofAdd x : B.Carrier)
      (Carrier.ofAdd y : B.Carrier)).toAdd =
      @HMul.hMul G G G (@instHMul G B.mulGroup.toMul) x y
    rw [SkewLeftBrace.lambdaFun_apply]
    change x + (-x + @HMul.hMul G G G (@instHMul G B.mulGroup.toMul) x y) = _
    exact add_neg_cancel_left x _
  right_inv H := by
    apply Subtype.ext
    rcases H with ⟨H, hH⟩
    let eAdd := SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H) (hH := hH)
    let B := SkewLeftBraceOn.ofAddEquiv eAdd
    let eBrace := SkewLeftBraceOn.equivOfAddEquiv eAdd
    change (SkewLeftBrace.regularSubgroup B.Carrier).map
      (Holomorph.congr B.addEquiv.toMultiplicative).toMonoidHom = H
    rw [← SkewLeftBrace.regularSubgroup_map_skewLeftBraceEquiv eBrace, Subgroup.map_map]
    refine Eq.trans ?_
      (SkewLeftBrace.RegularSubgroupBrace.regularSubgroup_map_addEquiv (H := H) (hH := hH))
    congr 1
    apply MonoidHom.ext; intro z
    apply SemidirectProduct.ext
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Holomorph.congr_left]; rfl
    · ext g
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Holomorph.congr_right,
        MulAut.congr_apply]
      rfl

end RegularSubgroupBijection

/-- Evaluating `SkewLeftBraceOn.equivRegularSubgroup` yields `B.regularSubgroup`. -/
@[simp, grind =]
theorem equivRegularSubgroup_apply {G : Type*} [AddGroup G] (B : SkewLeftBraceOn G) :
    (equivRegularSubgroup G B).val = B.regularSubgroup := rfl

/-- Evaluating `(SkewLeftBraceOn.equivRegularSubgroup G).symm` reconstructs `SkewLeftBraceOn` via
`RegularSubgroupBrace.addEquiv`. -/
@[simp, grind =]
theorem equivRegularSubgroup_symm_apply {G : Type*} [AddGroup G] (H : Holomorph.RegularSubgroup G) :
    (equivRegularSubgroup G).symm H =
      SkewLeftBraceOn.ofAddEquiv
        (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.val) (hH := H.property)) := rfl

end SkewLeftBraceOn

namespace Holomorph

section GraphSubgroup
variable {G : Type*} [Group G]

/-- The **graph subset** `{(g, φ g) | g : G}` of `φ : G →* MulAut G` inside `Holomorph G`. -/
def graphSet (φ : G →* MulAut G) : Set (Holomorph G) :=
  {z : Holomorph G | ∃ g : G, z = SemidirectProduct.mk g (φ g)}

/-- Definitional unfolding of `Holomorph.graphSet`. -/
theorem graphSet_def (φ : G →* MulAut G) :
    graphSet φ = {z : Holomorph G | ∃ g : G, z = SemidirectProduct.mk g (φ g)} := rfl

@[simp, grind =] theorem mem_graphSet_iff (φ : G →* MulAut G) (z : Holomorph G) :
    z ∈ graphSet φ ↔ z.right = φ z.left :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hz ↦ ⟨z.left, SemidirectProduct.ext rfl hz⟩⟩

private lemma mem_ker_inv_mul_apply_iff (φ : G →* MulAut G) (x y : G) :
    x⁻¹ * φ y x ∈ φ.ker ↔ φ (φ y x) = φ x := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]

/-- Subgroup of `Holomorph G` with carrier `graphSet φ` when `∀ x y, x⁻¹ * φ y x ∈ φ.ker`. -/
def graphSubgroup (φ : G →* MulAut G) (hφ : ∀ x y : G, x⁻¹ * φ y x ∈ φ.ker) :
    Subgroup (Holomorph G) where
  carrier := graphSet φ
  one_mem' := ⟨1, SemidirectProduct.ext rfl (map_one φ).symm⟩
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢; rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    have hba := (mem_ker_inv_mul_apply_iff φ b a).mp (hφ b a)
    exact ⟨a * φ a b, SemidirectProduct.ext rfl (by simp only [SemidirectProduct.mul_right,
      map_mul, hba])⟩
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢; rcases hu with ⟨a, rfl⟩
    have ha := (mem_ker_inv_mul_apply_iff φ ((φ a)⁻¹ a⁻¹) a).mp (hφ ((φ a)⁻¹ a⁻¹) a)
    rw [MulAut.inv_apply, MulEquiv.apply_symm_apply, map_inv] at ha
    exact ⟨(φ a)⁻¹ a⁻¹, SemidirectProduct.ext rfl ha⟩

@[simp, grind =] theorem coe_graphSubgroup (φ : G →* MulAut G)
    (hφ : ∀ x y : G, x⁻¹ * φ y x ∈ φ.ker) :
    (graphSubgroup φ hφ : Set (Holomorph G)) = graphSet φ := rfl

@[simp, grind =] theorem mem_graphSubgroup_iff (φ : G →* MulAut G)
    (hφ : ∀ x y : G, x⁻¹ * φ y x ∈ φ.ker) (z : Holomorph G) :
    z ∈ graphSubgroup φ hφ ↔ z.right = φ z.left := mem_graphSet_iff φ z

/-- Any subgroup `H` of `Holomorph G` whose underlying set equals `graphSet φ` is regular. -/
theorem isRegularSubgroup_of_coe_eq_graphSet {φ : G →* MulAut G} {H : Subgroup (Holomorph G)}
    (hH : (H : Set (Holomorph G)) = graphSet φ) : IsRegularSubgroup H := by
  rw [isRegularSubgroup_iff_bijective_projLeft]
  refine ⟨fun u v huv ↦ Subtype.ext ?_, fun g ↦
    ⟨⟨SemidirectProduct.mk g (φ g), by rw [← SetLike.mem_coe, hH]; exact ⟨g, rfl⟩⟩, rfl⟩⟩
  have hu := (mem_graphSet_iff φ u.val).mp (hH ▸ u.property)
  have hv := (mem_graphSet_iff φ v.val).mp (hH ▸ v.property)
  exact SemidirectProduct.ext huv (hu.trans ((congrArg φ huv).trans hv.symm))

/-- The subgroup `graphSubgroup φ hφ` is regular in `Holomorph G`. -/
theorem isRegularSubgroup_graphSubgroup (φ : G →* MulAut G)
    (hφ : ∀ x y : G, x⁻¹ * φ y x ∈ φ.ker) :
    IsRegularSubgroup (graphSubgroup φ hφ) := isRegularSubgroup_of_coe_eq_graphSet rfl

/-- Unconditional graph subgroup criterion: `graphSet φ` is the carrier of a subgroup of
`Holomorph G` if and only if `x⁻¹ * φ y x ∈ φ.ker` for all `x, y : G`. -/
theorem exists_subgroup_coe_eq_graphSet_iff_forall (φ : G →* MulAut G) :
    (∃ H : Subgroup (Holomorph G), (H : Set (Holomorph G)) = graphSet φ) ↔
      ∀ x y : G, x⁻¹ * φ y x ∈ φ.ker := by
  refine ⟨fun ⟨H, hH⟩ x y ↦ ?_, fun hφ ↦ ⟨graphSubgroup φ hφ, rfl⟩⟩
  have hy : (SemidirectProduct.mk y (φ y) : Holomorph G) ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact ⟨y, rfl⟩
  have hx : (SemidirectProduct.mk x (φ x) : Holomorph G) ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact ⟨x, rfl⟩
  have hmul : (SemidirectProduct.mk y (φ y) * SemidirectProduct.mk x (φ x) : Holomorph G) ∈
      graphSet φ := hH ▸ H.mul_mem hy hx
  rw [mem_graphSet_iff] at hmul
  simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, MonoidHom.id_apply,
    map_mul] at hmul
  exact (mem_ker_inv_mul_apply_iff φ x y).mpr (mul_left_cancel hmul.symm)

private lemma forall_ker_of_generators {φ : G →* MulAut G} {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hgen : ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * φ y x ∈ φ.ker) :
    ∀ x y : G, x⁻¹ * φ y x ∈ φ.ker := by
  have step1 : ∀ y ∈ S, ∀ x : G, φ (φ y x) = φ x := fun y hy ↦ by
    let Ex : Subgroup G :=
      { carrier := {x : G | φ (φ y x) = φ x}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change φ (φ y (a * b)) = φ (a * b); rw [map_mul, map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha ↦ by
          change φ (φ y a⁻¹) = φ a⁻¹; rw [map_inv, map_inv, map_inv, ha] }
    have hle := (Subgroup.closure_le Ex).mpr fun x hx ↦
      (mem_ker_inv_mul_apply_iff φ x y).mp (hgen x hx y hy)
    exact fun x ↦ hle (hS.symm ▸ Subgroup.mem_top x)
  let Ey : Subgroup G :=
    { carrier := {y : G | ∀ x : G, φ (φ y x) = φ x}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {y₁ y₂} hy₁ hy₂ x ↦ by rw [map_mul, MulAut.mul_apply, hy₁ (φ y₂ x), hy₂ x]
      inv_mem' := fun {y} hy x ↦ by
        rw [map_inv]; have h := hy ((φ y)⁻¹ x)
        rw [MulAut.inv_apply, MulEquiv.apply_symm_apply] at h; exact h.symm }
  have hle := (Subgroup.closure_le Ey).mpr step1
  exact fun x y ↦ (mem_ker_inv_mul_apply_iff φ x y).mpr (hle (hS.symm ▸ Subgroup.mem_top y) x)

/-- **Generating-set graph subgroup criterion**: for a group `G` generated by `S : Set G` and
`φ : G →* MulAut G`, `graphSet φ` is a subgroup of `Holomorph G` iff `x⁻¹ * φ y x ∈ φ.ker` for all
`x, y ∈ S`. -/
theorem exists_subgroup_coe_eq_graphSet_iff {φ : G →* MulAut G} {S : Set G}
    (hS : Subgroup.closure S = ⊤) :
    (∃ H : Subgroup (Holomorph G), (H : Set (Holomorph G)) = graphSet φ) ↔
      ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * φ y x ∈ φ.ker := by
  rw [exists_subgroup_coe_eq_graphSet_iff_forall]
  exact ⟨fun h x _ y _ ↦ h x y, forall_ker_of_generators hS⟩

end GraphSubgroup
end Holomorph

namespace SkewLeftBrace

section IsLambdaHomomorphic

/-- A skew left brace `A` is **$\lambda$-homomorphic** if `SkewLeftBrace.lambda` is also a group
homomorphism on `(A, +)`, i.e., `lambda (a + b) = lambda a * lambda b` for all `a, b : A`. -/
class IsLambdaHomomorphic (A : Type*) [SkewLeftBrace A] : Prop where
  /-- Additivity of `SkewLeftBrace.lambda` with respect to `(A, +)`. -/
  lambda_add : ∀ a b : A, lambda (a + b) = lambda a * lambda b

/-- Unfolding characterization of `SkewLeftBrace.IsLambdaHomomorphic`. -/
@[grind =] theorem isLambdaHomomorphic_iff (A : Type*) [SkewLeftBrace A] :
    IsLambdaHomomorphic A ↔ ∀ a b : A, lambda (a + b) = lambda a * lambda b :=
  ⟨fun h ↦ h.lambda_add, fun h ↦ ⟨h⟩⟩

section BasicIdentities
variable {A : Type*} [SkewLeftBrace A] [IsLambdaHomomorphic A]

/-- In a $\lambda$-homomorphic skew left brace, `lambda (a + b) = lambda a * lambda b`. -/
@[grind =] theorem lambda_add (a b : A) : lambda (a + b) = lambda a * lambda b :=
  IsLambdaHomomorphic.lambda_add a b

variable (A) in
/-- Additive action homomorphism `Multiplicative A →* Multiplicative (AddAut A)` induced by
`SkewLeftBrace.lambda`. -/
def lambdaAddGroupHom : Multiplicative A →* Multiplicative (AddAut A) where
  toFun x := lambda x.toAdd
  map_one' := by change lambda (0 : A) = 1; rw [← one_eq_zero, map_one]
  map_mul' x y := lambda_add x.toAdd y.toAdd

variable (A) in
/-- Definitional unfolding of `SkewLeftBrace.lambdaAddGroupHom`. -/
theorem lambdaAddGroupHom_def (x : Multiplicative A) : lambdaAddGroupHom A x = lambda x.toAdd := rfl

@[simp, grind =] theorem lambdaAddGroupHom_apply (x : Multiplicative A) :
    lambdaAddGroupHom A x = lambda x.toAdd := rfl

variable (A) in
/-- Additive action homomorphism `Multiplicative A →* MulAut (Multiplicative A)` lifting
`lambdaAddGroupHom A` via `MulAutMultiplicative A`. -/
def lambdaMulAutAddHom : Multiplicative A →* MulAut (Multiplicative A) :=
  (MulAutMultiplicative A).symm.toMonoidHom.comp (lambdaAddGroupHom A)

variable (A) in
/-- Definitional unfolding of `SkewLeftBrace.lambdaMulAutAddHom`. -/
theorem lambdaMulAutAddHom_def :
    lambdaMulAutAddHom A =
      (MulAutMultiplicative A).symm.toMonoidHom.comp (lambdaAddGroupHom A) := rfl

@[simp, grind =] theorem lambdaMulAutAddHom_ofAdd (a : A) :
    lambdaMulAutAddHom A (Multiplicative.ofAdd a) = lambdaMulAut A a := rfl

@[simp, grind =] theorem lambdaMulAutAddHom_apply (x y : Multiplicative A) :
    lambdaMulAutAddHom A x y = Multiplicative.ofAdd (lambdaFun x.toAdd y.toAdd) := rfl

/-- In a $\lambda$-homomorphic skew left brace, `lambda (-a) = (lambda a)⁻¹`. -/
@[grind =] theorem lambda_neg (a : A) : lambda (-a) = (lambda a)⁻¹ :=
  map_inv (lambdaAddGroupHom A) (Multiplicative.ofAdd a)

/-- Additive composition law `lambdaFun (a + b) c = lambdaFun a (lambdaFun b c)`. -/
@[grind =] theorem lambdaFun_add_left (a b c : A) :
    lambdaFun (a + b) c = lambdaFun a (lambdaFun b c) :=
  congrArg (fun f : Multiplicative (AddAut A) ↦ f.toAdd c) (lambda_add a b)

/-- In a $\lambda$-homomorphic skew left brace, `lambdaFun (-a) c = lambdaFun a⁻¹ c`. -/
@[grind =] theorem lambdaFun_neg_left (a c : A) : lambdaFun (-a) c = lambdaFun a⁻¹ c :=
  congrArg (fun f : Multiplicative (AddAut A) ↦ f.toAdd c)
    ((lambda_neg a).trans (map_inv lambda a).symm)

/-- In any $\lambda$-homomorphic skew left brace, `lambda (lambdaFun b a) = lambda a`. -/
@[grind =] theorem lambda_lambdaFun (b a : A) : lambda (lambdaFun b a) = lambda a := by
  rw [lambdaFun_apply, lambda_add, lambda_neg, map_mul, inv_mul_cancel_left]

/-- `-a + lambdaFun b a` lies in `(lambdaAddGroupHom A).ker`. -/
theorem mem_ker_lambdaAddGroupHom (a b : A) :
    Multiplicative.ofAdd (-a + lambdaFun b a) ∈ (lambdaAddGroupHom A).ker := by
  rw [MonoidHom.mem_ker, lambdaAddGroupHom_apply, toAdd_ofAdd, lambda_add, lambda_neg,
    lambda_lambdaFun, inv_mul_cancel]
end BasicIdentities

/-- Every trivial skew left brace is $\lambda$-homomorphic. -/
theorem IsTrivial.isLambdaHomomorphic {A : Type*} [SkewLeftBrace A] (h : IsTrivial A) :
    IsLambdaHomomorphic A := by
  refine ⟨fun a b ↦ ?_⟩; have h1 := isTrivial_iff_lambda_eq_one.mp h
  rw [h1 (a + b), h1 a, h1 b, mul_one]
end IsLambdaHomomorphic
end SkewLeftBrace

/-- The trivial skew left brace on any additive group `G` is $\lambda$-homomorphic. -/
instance TrivialSkewLeftBrace.instIsLambdaHomomorphic {G : Type*} [AddGroup G] :
    SkewLeftBrace.IsLambdaHomomorphic (TrivialSkewLeftBrace G) :=
  TrivialSkewLeftBrace.isTrivial.isLambdaHomomorphic

/-- The trivial left brace on any additive commutative group `G` is $\lambda$-homomorphic. -/
instance TrivialLeftBrace.instIsLambdaHomomorphic {G : Type*} [AddCommGroup G] :
    SkewLeftBrace.IsLambdaHomomorphic (TrivialLeftBrace G) :=
  SkewLeftBrace.IsTrivial.isLambdaHomomorphic TrivialLeftBrace.isTrivial

namespace SkewLeftBrace
section AdditiveGraphAndGenerators

private lemma subgroup_closure_ofAdd_image_eq_top {A : Type*} [AddGroup A] {X : Set A}
    (hX : AddSubgroup.closure X = ⊤) : Subgroup.closure (Multiplicative.ofAdd '' X) = ⊤ := by
  rw [eq_top_iff]; intro g _
  have hg : g.toAdd ∈ AddSubgroup.closure X := hX.symm ▸ AddSubgroup.mem_top g.toAdd
  change Multiplicative.ofAdd g.toAdd ∈ Subgroup.closure (Multiplicative.ofAdd '' X)
  refine AddSubgroup.closure_induction
    (p := fun a _ ↦ Multiplicative.ofAdd a ∈ Subgroup.closure (Multiplicative.ofAdd '' X))
    (fun x hx ↦ Subgroup.subset_closure ⟨x, hx, rfl⟩) (Subgroup.one_mem _)
    (fun a b _ _ ha hb ↦ by rw [ofAdd_add]; exact Subgroup.mul_mem _ ha hb)
    (fun a _ ha ↦ by rw [ofAdd_neg]; exact Subgroup.inv_mem _ ha) hg

/-- The **additive graph subset** in `Holomorph (Multiplicative A)` associated to
`φ : Multiplicative A →* Multiplicative (AddAut A)`. -/
def addGraphSet {A : Type*} [AddGroup A] (φ : Multiplicative A →* Multiplicative (AddAut A)) :
    Set (Holomorph (Multiplicative A)) :=
  {z | ∃ a : A, z = SemidirectProduct.mk (Multiplicative.ofAdd a)
    ((MulAutMultiplicative A).symm (φ (Multiplicative.ofAdd a)))}

/-- Definitional unfolding of `SkewLeftBrace.addGraphSet`. -/
theorem addGraphSet_def {A : Type*} [AddGroup A]
    (φ : Multiplicative A →* Multiplicative (AddAut A)) :
    addGraphSet φ = {z | ∃ a : A, z = SemidirectProduct.mk (Multiplicative.ofAdd a)
      ((MulAutMultiplicative A).symm (φ (Multiplicative.ofAdd a)))} := rfl

/-- Identification of `SkewLeftBrace.addGraphSet φ` with `Holomorph.graphSet`. -/
theorem addGraphSet_eq_graphSet {A : Type*} [AddGroup A]
    (φ : Multiplicative A →* Multiplicative (AddAut A)) :
    addGraphSet φ = Holomorph.graphSet ((MulAutMultiplicative A).symm.toMonoidHom.comp φ) := by
  ext z; simp only [addGraphSet_def, Holomorph.graphSet_def, Set.mem_ofPred_eq,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, ha⟩, fun ⟨g, hg⟩ ↦ ⟨g.toAdd, hg⟩⟩

@[simp, grind =] theorem mem_addGraphSet_iff {A : Type*} [AddGroup A]
    (φ : Multiplicative A →* Multiplicative (AddAut A)) (z : Holomorph (Multiplicative A)) :
    z ∈ addGraphSet φ ↔ z.right = (MulAutMultiplicative A).symm (φ z.left) := by
  rw [addGraphSet_eq_graphSet, Holomorph.mem_graphSet_iff]; rfl

/-- For any $\lambda$-homomorphic skew left brace `A`, `addGraphSet (lambdaAddGroupHom A)` equals
the underlying set of the canonical regular subgroup `SkewLeftBrace.regularSubgroup A`. -/
theorem addGraphSet_lambdaAddGroupHom (A : Type*) [SkewLeftBrace A] [IsLambdaHomomorphic A] :
    addGraphSet (lambdaAddGroupHom A) =
      (regularSubgroup A : Set (Holomorph (Multiplicative A))) := by
  ext z
  simp only [mem_addGraphSet_iff, SetLike.mem_coe, mem_regularSubgroup_iff]
  refine ⟨fun hz ↦ ⟨z.left.toAdd, SemidirectProduct.ext rfl hz.symm⟩, ?_⟩
  rintro ⟨a, rfl⟩
  rfl

/-- **Additive graph subgroup criterion** on an additive generating set `X : Set A`. -/
theorem exists_subgroup_coe_eq_addGraphSet_iff {A : Type*} [AddGroup A] {X : Set A}
    (hX : AddSubgroup.closure X = ⊤) (φ : Multiplicative A →* Multiplicative (AddAut A)) :
    (∃ H : Subgroup (Holomorph (Multiplicative A)),
        (H : Set (Holomorph (Multiplicative A))) = addGraphSet φ) ↔
      ∀ x ∈ X, ∀ y ∈ X,
        Multiplicative.ofAdd (-x + (φ (Multiplicative.ofAdd y)).toAdd x) ∈ φ.ker := by
  let ψ : Multiplicative A →* MulAut (Multiplicative A) :=
    (MulAutMultiplicative A).symm.toMonoidHom.comp φ
  have hker : ∀ g : Multiplicative A, g ∈ ψ.ker ↔ g ∈ φ.ker := fun g ↦ by simp [ψ]
  rw [addGraphSet_eq_graphSet,
    Holomorph.exists_subgroup_coe_eq_graphSet_iff (subgroup_closure_ofAdd_image_eq_top hX)]
  refine ⟨fun h x hx y hy ↦ (hker _).mp
      (h (Multiplicative.ofAdd x) ⟨x, hx, rfl⟩ (Multiplicative.ofAdd y) ⟨y, hy, rfl⟩), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hker _).mpr (h x hx y hy)

/-- Any subgroup `H` of `Holomorph (Multiplicative A)` with carrier `addGraphSet φ` is regular. -/
theorem isRegularSubgroup_of_coe_eq_addGraphSet {A : Type*} [AddGroup A]
    {φ : Multiplicative A →* Multiplicative (AddAut A)}
    {H : Subgroup (Holomorph (Multiplicative A))}
    (hH : (H : Set (Holomorph (Multiplicative A))) = addGraphSet φ) :
    Holomorph.IsRegularSubgroup H :=
  Holomorph.isRegularSubgroup_of_coe_eq_graphSet (hH.trans (addGraphSet_eq_graphSet φ))

private lemma apply_ofAdd_eq_of_mem_ker {A : Type*} [AddGroup A]
    (φ : Multiplicative A →* Multiplicative (AddAut A)) {a b : A}
    (h : Multiplicative.ofAdd (-a + (φ (Multiplicative.ofAdd b)).toAdd a) ∈ φ.ker) :
    φ (Multiplicative.ofAdd ((φ (Multiplicative.ofAdd b)).toAdd a)) =
      φ (Multiplicative.ofAdd a) := by
  rw [MonoidHom.mem_ker, ofAdd_add, ofAdd_neg, map_mul, map_inv, inv_mul_eq_one] at h; exact h.symm

/-- Computable construction of a $\lambda$-homomorphic `SkewLeftBrace A` extending
`[inst : AddGroup A]` from `φ : Multiplicative A →* Multiplicative (AddAut A)` satisfying
`-a + (φ (Multiplicative.ofAdd b)).toAdd a ∈ φ.ker` for all `a, b : A`. -/
@[instance_reducible]
def ofAddGroupHom {A : Type*} [inst : AddGroup A]
    (φ : Multiplicative A →* Multiplicative (AddAut A))
    (hφ : ∀ a b : A,
      Multiplicative.ofAdd (-a + (φ (Multiplicative.ofAdd b)).toAdd a) ∈ φ.ker) :
    SkewLeftBrace A where
  toAddGroup := inst; one := 0
  mul a b := a + (φ (Multiplicative.ofAdd a)).toAdd b
  inv a := (φ (Multiplicative.ofAdd (-a))).toAdd (-a)
  mul_assoc a b c := by
    have hab : φ (Multiplicative.ofAdd (a + (φ (Multiplicative.ofAdd a)).toAdd b)) =
        φ (Multiplicative.ofAdd a) * φ (Multiplicative.ofAdd b) := by
      rw [ofAdd_add, map_mul, apply_ofAdd_eq_of_mem_ker φ (hφ b a)]
    change (a + (φ (Multiplicative.ofAdd a)).toAdd b) +
        (φ (Multiplicative.ofAdd (a + (φ (Multiplicative.ofAdd a)).toAdd b))).toAdd c =
      a + (φ (Multiplicative.ofAdd a)).toAdd (b + (φ (Multiplicative.ofAdd b)).toAdd c)
    rw [hab, map_add, add_assoc]; rfl
  one_mul b := by
    change 0 + (φ (Multiplicative.ofAdd 0)).toAdd b = b; rw [ofAdd_zero, map_one, zero_add]; rfl
  mul_one a := by change a + (φ (Multiplicative.ofAdd a)).toAdd 0 = a; rw [map_zero, add_zero]
  inv_mul_cancel a := by
    let u : A := (φ (Multiplicative.ofAdd (-a))).toAdd (-a)
    have hu := apply_ofAdd_eq_of_mem_ker φ (hφ (-a) (-a))
    change u + (φ (Multiplicative.ofAdd u)).toAdd a = 0; rw [hu]
    change (φ (Multiplicative.ofAdd (-a))).toAdd (-a) +
      (φ (Multiplicative.ofAdd (-a))).toAdd a = 0
    rw [← map_add, neg_add_cancel, map_zero]
  mul_add a b c := by
    change a + (φ (Multiplicative.ofAdd a)).toAdd (b + c) =
      (a + (φ (Multiplicative.ofAdd a)).toAdd b) - a + (a + (φ (Multiplicative.ofAdd a)).toAdd c)
    rw [map_add]; simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

section GeneratorBuilder
variable {A : Type*} [inst : AddGroup A] {X : Set A} (hX : AddSubgroup.closure X = ⊤)
  (α : X → AddAut A) (φ : Multiplicative A →* Multiplicative (AddAut A))
  (hφ_ext : ∀ x : X, (φ (Multiplicative.ofAdd x.val)).toAdd = α x)
  (hφ_ker : ∀ x y : X, Multiplicative.ofAdd (-x.val + α y x.val) ∈ φ.ker)

/-- **Bardakov--Neshchadim--Yadav generating-set builder**: constructs a `SkewLeftBrace A`
extending `[inst : AddGroup A]` from generator automorphisms `α : X → AddAut A` and an extending
homomorphism `φ` satisfying `-x.1 + α y x.1 ∈ φ.ker` for all `x, y : X`. -/
@[instance_reducible]
def ofLambdaHomOnGenerators : SkewLeftBrace A :=
  ofAddGroupHom φ fun a b ↦ by
    have hgen : ∀ x ∈ X, ∀ y ∈ X,
        Multiplicative.ofAdd (-x + (φ (Multiplicative.ofAdd y)).toAdd x) ∈ φ.ker :=
      fun x hx y hy ↦ by have h := hφ_ker ⟨x, hx⟩ ⟨y, hy⟩; rwa [← hφ_ext ⟨y, hy⟩] at h
    obtain ⟨H, hH⟩ := (exists_subgroup_coe_eq_addGraphSet_iff hX φ).mpr hgen
    exact (exists_subgroup_coe_eq_addGraphSet_iff AddSubgroup.closure_univ φ).mp ⟨H, hH⟩
      a (Set.mem_univ a) b (Set.mem_univ b)

@[simp] theorem toAddGroup_ofLambdaHomOnGenerators :
    (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker).toAddGroup = inst := rfl

/-- Circle multiplication formula on `ofLambdaHomOnGenerators`. -/
theorem mul_ofLambdaHomOnGenerators (a b : A) :
    @HMul.hMul A A A (@instHMul A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker).toMul) a b =
      a + (φ (Multiplicative.ofAdd a)).toAdd b := rfl

/-- On `ofLambdaHomOnGenerators`, `lambdaAddAut a` equals `(φ (Multiplicative.ofAdd a)).toAdd`. -/
@[simp] theorem lambdaAddAut_ofLambdaHomOnGenerators (a : A) :
    @lambdaAddAut A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker) a =
      (φ (Multiplicative.ofAdd a)).toAdd :=
  AddEquiv.ext fun b ↦ neg_add_cancel_left a ((φ (Multiplicative.ofAdd a)).toAdd b)

/-- On every generator `x : X`, `lambdaAddAut x.1` in `ofLambdaHomOnGenerators` equals `α x`. -/
theorem lambdaAddAut_ofLambdaHomOnGenerators_gen (x : X) :
    @lambdaAddAut A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker) x.val = α x :=
  (lambdaAddAut_ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker x.val).trans (hφ_ext x)

/-- Every skew left brace constructed via `ofLambdaHomOnGenerators` is $\lambda$-homomorphic. -/
theorem isLambdaHomomorphic_ofLambdaHomOnGenerators :
    @IsLambdaHomomorphic A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker) := by
  have hlam : ∀ a : A, @lambda A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker) a =
      φ (Multiplicative.ofAdd a) := fun a ↦
    Multiplicative.toAdd.injective (lambdaAddAut_ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker a)
  refine @IsLambdaHomomorphic.mk A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker) fun a b ↦ ?_
  rw [hlam (a + b), hlam a, hlam b, ofAdd_add, map_mul]

end GeneratorBuilder

/-- Any additive homomorphism `φ : Multiplicative A →* Multiplicative (AddAut A)` agreeing with
`lambdaAddAut` on a generating set `X` of a $\lambda$-homomorphic skew left brace `A` equals
`lambdaAddGroupHom A`. -/
theorem eq_lambdaAddGroupHom_of_generators {A : Type*} [SkewLeftBrace A] [IsLambdaHomomorphic A]
    {X : Set A} (hX : AddSubgroup.closure X = ⊤)
    {φ : Multiplicative A →* Multiplicative (AddAut A)}
    (hφ : ∀ x : X, (φ (Multiplicative.ofAdd x.val)).toAdd = lambdaAddAut x.val) :
    φ = lambdaAddGroupHom A := by
  have hS := subgroup_closure_ofAdd_image_eq_top hX; refine MonoidHom.ext fun g ↦ ?_
  let E : Subgroup (Multiplicative A) := MonoidHom.eqLocus φ (lambdaAddGroupHom A)
  have hle : Subgroup.closure (Multiplicative.ofAdd '' X) ≤ E :=
    (Subgroup.closure_le E).mpr fun _ ⟨x, hx, h⟩ ↦
      h ▸ Multiplicative.toAdd.injective (hφ ⟨x, hx⟩)
  exact hle (hS.symm ▸ Subgroup.mem_top g)

/-- **Converse generating-set theorem for $\lambda$-homomorphic skew left braces**: for any
$\lambda$-homomorphic skew left brace `A` and generating set `X` (`AddSubgroup.closure X = ⊤`),
there exists a unique homomorphism `φ : Multiplicative A →* Multiplicative (AddAut A)` agreeing
with `lambdaAddAut` on `X`, and this `φ` equals `lambdaAddGroupHom A` and satisfies
`Multiplicative.ofAdd (-x.1 + (φ (Multiplicative.ofAdd y.1)).toAdd x.1) ∈ φ.ker` on `X`. -/
theorem existsUnique_lambdaHom_of_isLambdaHomomorphic {A : Type*} [SkewLeftBrace A]
    [IsLambdaHomomorphic A] {X : Set A} (hX : AddSubgroup.closure X = ⊤) :
    (∃! φ : Multiplicative A →* Multiplicative (AddAut A),
        ∀ x : X, (φ (Multiplicative.ofAdd x.val)).toAdd = lambdaAddAut x.val) ∧
      ∀ φ : Multiplicative A →* Multiplicative (AddAut A),
        (∀ x : X, (φ (Multiplicative.ofAdd x.val)).toAdd = lambdaAddAut x.val) →
          φ = lambdaAddGroupHom A ∧
            ∀ x y : X,
              Multiplicative.ofAdd (-x.val +
                  (φ (Multiplicative.ofAdd y.val)).toAdd x.val) ∈ φ.ker := by
  refine ⟨⟨lambdaAddGroupHom A, fun _ ↦ rfl,
    fun φ hφ ↦ eq_lambdaAddGroupHom_of_generators hX hφ⟩, fun φ hφ ↦ ?_⟩
  have heq := eq_lambdaAddGroupHom_of_generators hX hφ
  exact ⟨heq, fun x y ↦ heq ▸ mem_ker_lambdaAddGroupHom x.val y.val⟩

end AdditiveGraphAndGenerators
end SkewLeftBrace

namespace LeftBrace
section GeneratorBuilder
variable {A : Type*} [inst : AddCommGroup A] {X : Set A} (hX : AddSubgroup.closure X = ⊤)
  (α : X → AddAut A) (φ : Multiplicative A →* Multiplicative (AddAut A))
  (hφ_ext : ∀ x : X, (φ (Multiplicative.ofAdd x.val)).toAdd = α x)
  (hφ_ker : ∀ x y : X, Multiplicative.ofAdd (-x.val + α y x.val) ∈ φ.ker)

/-- **Bardakov--Neshchadim--Yadav generating-set builder for left braces**: constructs a
`LeftBrace A` extending `[inst : AddCommGroup A]` from generator automorphisms `α : X → AddAut A`
and an extending homomorphism `φ` satisfying `-x.1 + α y x.1 ∈ φ.ker` on `X`. -/
@[instance_reducible]
def ofLambdaHomOnGenerators : LeftBrace A where
  toAddCommGroup := inst
  toGroup := (SkewLeftBrace.ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker).toGroup
  mul_add_add_self a b c := by
    change (a + (φ (Multiplicative.ofAdd a)).toAdd (b + c)) + a =
      (a + (φ (Multiplicative.ofAdd a)).toAdd b) + (a + (φ (Multiplicative.ofAdd a)).toAdd c)
    rw [map_add]; abel

@[simp] theorem toAddCommGroup_ofLambdaHomOnGenerators :
    (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker).toAddCommGroup = inst := rfl

@[simp] theorem toSkewLeftBrace_ofLambdaHomOnGenerators :
    @LeftBrace.toSkewLeftBrace A (ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker) =
      SkewLeftBrace.ofLambdaHomOnGenerators hX α φ hφ_ext hφ_ker :=
  rfl

end GeneratorBuilder

/-- Carrier type for the infinite nontrivial $\lambda$-homomorphic parity left brace on `ℤ` with
circle operation `a * b = a + (if Even a then b else -b)`. -/
structure IntSign where
  /-- Wrap an integer into `LeftBrace.IntSign`. -/
  mk ::
  /-- Underlying integer value. -/
  val : ℤ
  deriving DecidableEq

namespace IntSign

@[ext] theorem ext {x y : IntSign} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- `LeftBrace.IntSign` has at least two distinct elements. -/
instance instNontrivial : Nontrivial IntSign := ⟨⟨mk 0, mk 1, by decide⟩⟩

/-- Additive commutative group structure on `LeftBrace.IntSign` inherited from `ℤ`. -/
instance instAddCommGroup : AddCommGroup IntSign :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma even_parityMul_iff (a b : ℤ) :
    Even (a + if Even a then b else -b) ↔ (Even a ↔ Even b) := by
  by_cases ha : Even a <;> simp [ha, Int.even_add, even_neg]

/-- Multiplicative group structure on `LeftBrace.IntSign`
(`a * b = a + (if Even a then b else -b)`). -/
instance instGroup : Group IntSign where
  one := mk 0; mul x y := mk (x.val + if Even x.val then y.val else -y.val)
  inv x := mk (if Even x.val then -x.val else x.val)
  mul_assoc x y z := ext <| by
    change (x.val + if Even x.val then y.val else -y.val) +
        (if Even (x.val + if Even x.val then y.val else -y.val) then z.val else -z.val) =
      x.val + if Even x.val then (y.val + if Even y.val then z.val else -z.val)
        else -(y.val + if Even y.val then z.val else -z.val)
    simp only [even_parityMul_iff]
    by_cases hx : Even x.val <;> by_cases hy : Even y.val <;>
      simp only [hx, hy, iff_self, true_iff, false_iff, not_true_eq_false, ↓reduceIte] <;> omega
  one_mul x := ext <| by change (0 : ℤ) + (if Even (0 : ℤ) then x.val else -x.val) = x.val; simp
  mul_one x := ext <| by change x.val + (if Even x.val then (0 : ℤ) else -(0 : ℤ)) = x.val; simp
  inv_mul_cancel x := ext <| by
    change (if Even x.val then -x.val else x.val) +
        (if Even (if Even x.val then -x.val else x.val) then x.val else -x.val) = 0
    by_cases hx : Even x.val <;> simp [hx, even_neg]

/-- Left brace structure on `LeftBrace.IntSign`. -/
instance instLeftBrace : LeftBrace IntSign where
  mul_add_add_self x y z := ext <| by
    change (x.val + if Even x.val then y.val + z.val else -(y.val + z.val)) + x.val =
      (x.val + if Even x.val then y.val else -y.val) +
      (x.val + if Even x.val then z.val else -z.val)
    by_cases hx : Even x.val <;> simp only [hx, ↓reduceIte] <;> omega

@[simp, grind =] theorem val_add (a b : IntSign) : (a + b).val = a.val + b.val := rfl

@[simp, grind =] theorem val_neg (a : IntSign) : (-a).val = -a.val := rfl

@[simp, grind =] theorem val_mul (a b : IntSign) :
    (a * b).val = a.val + if Even a.val then b.val else -b.val := rfl

@[grind =] theorem val_lambdaFun (a b : IntSign) :
    (SkewLeftBrace.lambdaFun a b).val = if Even a.val then b.val else -b.val := by
  change (-a + a * b).val = _; rw [val_add, val_neg, val_mul, neg_add_cancel_left]

/-- `LeftBrace.IntSign` is not a trivial left brace (`mk 1 * mk 1 = mk 0 ≠ mk 2 = mk 1 + mk 1`). -/
theorem not_isTrivial : ¬ LeftBrace.IsTrivial IntSign := by
  intro h; have h1 := congrArg val (h (mk 1) (mk 1))
  simp only [val_mul, val_add, Int.not_even_one, ↓reduceIte] at h1; omega

/-- `LeftBrace.IntSign` is not a trivial skew left brace. -/
theorem not_skewLeftBrace_isTrivial : ¬ SkewLeftBrace.IsTrivial IntSign := not_isTrivial

/-- `LeftBrace.IntSign` is a $\lambda$-homomorphic skew left brace. -/
instance instIsLambdaHomomorphic : SkewLeftBrace.IsLambdaHomomorphic IntSign where
  lambda_add a b := by
    apply Multiplicative.toAdd.injective; ext c
    change (SkewLeftBrace.lambdaFun (a + b) c).val =
      (SkewLeftBrace.lambdaFun a (SkewLeftBrace.lambdaFun b c)).val
    simp only [val_lambdaFun, val_add, Int.even_add]
    by_cases ha : Even a.val <;> by_cases hb : Even b.val <;> simp [ha, hb]

end IntSign

end LeftBrace

/-- The nontrivial left brace of order $4$ on `ZMod 4` (`a * b = a + (1 + 2a)b`) is
$\lambda$-homomorphic because `4ab = 0` in `ZMod 4`. -/
instance ZMod4LeftBrace.instIsLambdaHomomorphic :
    SkewLeftBrace.IsLambdaHomomorphic ZMod4LeftBrace where
  lambda_add a b := by
    have hval : ∀ x y z : ZMod 4,
        (1 + 2 * (x + y)) * z = (1 + 2 * x) * ((1 + 2 * y) * z) := by decide
    apply Multiplicative.toAdd.injective; ext c
    change (-((a + b : ZMod4LeftBrace)) + (a + b) * c).val = (-a + a * (-b + b * c)).val
    simp only [ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_neg, ZMod4LeftBrace.val_mul,
      neg_add_cancel_left]
    exact hval a.val b.val c.val

/-- The two-sided brace `ZMod8TwoSidedBrace` of order $8$ on `ZMod 8` (`a * b = a + b + 2ab`) is
not $\lambda$-homomorphic:
`lambdaFun (ofZMod 1 + ofZMod 1) (ofZMod 1) = ofZMod 5 ≠ ofZMod 1 =
  lambdaFun (ofZMod 1) (lambdaFun (ofZMod 1) (ofZMod 1))`. -/
theorem ZMod8TwoSidedBrace.not_isLambdaHomomorphic :
    ¬ SkewLeftBrace.IsLambdaHomomorphic ZMod8TwoSidedBrace := by
  intro h
  have h1 : (SkewLeftBrace.lambdaFun (ZMod8TwoSidedBrace.ofZMod 1 + ZMod8TwoSidedBrace.ofZMod 1)
      (ZMod8TwoSidedBrace.ofZMod 1)).val =
      (SkewLeftBrace.lambdaFun (ZMod8TwoSidedBrace.ofZMod 1)
        (SkewLeftBrace.lambdaFun (ZMod8TwoSidedBrace.ofZMod 1)
          (ZMod8TwoSidedBrace.ofZMod 1))).val :=
    congrArg ZMod8TwoSidedBrace.val
      (@SkewLeftBrace.lambdaFun_add_left ZMod8TwoSidedBrace _ h
        (ZMod8TwoSidedBrace.ofZMod 1) (ZMod8TwoSidedBrace.ofZMod 1)
        (ZMod8TwoSidedBrace.ofZMod 1))
  simp only [SkewLeftBrace.lambdaFun_apply, ZMod8TwoSidedBrace.val_add,
    ZMod8TwoSidedBrace.val_neg, ZMod8TwoSidedBrace.val_mul] at h1
  revert h1
  decide
