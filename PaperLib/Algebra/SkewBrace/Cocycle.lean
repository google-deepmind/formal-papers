module

public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.GroupTheory.Factorization.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.GroupTheory.Perm.Fin

/-!
# Bijective 1-Cocycles, Trifactorized Constructions, and Opposite Skew Left Braces

This module develops the bijective $1$-cocycle formulation of skew left braces, the construction of
bijective $1$-cocycles from trifactorized semidirect products, and the opposite (almost-trivial)
skew left brace on an arbitrary additive group:

- **Bijective $1$-cocycles** (`SkewLeftBrace.BijectiveCocycle`): pairs consisting of a group
  homomorphism $\lambda : C \to \mathrm{Aut}(B, +)$ and a bijection $\delta : C \xrightarrow{\sim}
  B$ satisfying $\delta(c \cdot d) = \delta(c) + \lambda_c(\delta(d))$, with full evaluation,
  identity, inverse, and extensionality API, together with the canonical bijective $1$-cocycle of
  any skew left brace (`SkewLeftBrace.BijectiveCocycle.ofSkewLeftBrace`).
- **Cocycle skew left braces** (`SkewLeftBrace.CocycleBrace`): the carrier wrapper equipping $B$
  with the skew left brace (and classical left brace when $(B, +)$ is abelian) induced by a
  bijective $1$-cocycle $\delta : C \xrightarrow{\sim} B$, together with additive and
  multiplicative group isomorphisms, $\lambda$-action and star-product formulas, and subgroup
  characterizations of subbraces, left ideals, and ideals.
- **Trifactorized-group construction** (`SkewLeftBrace.BijectiveCocycle.ofTrifactorization`,
  `SkewLeftBrace.BijectiveCocycle.ofTrifactorizationCard`,
  `SkewLeftBrace.BijectiveCocycle.graphSubgroup`): the correspondence between bijective
  $1$-cocycles $C \xrightarrow{\sim} B$ and complementary trifactorizations of
  $(B, +) \rtimes_\varphi C$ via a subgroup $D$ complementing both $K = \mathrm{inl}(B)$ and
  $R = \mathrm{inr}(C)$, plus the finite cardinality criterion deriving factorizations
  automatically.
- **Opposite skew left braces** (`OppositeSkewLeftBrace`): for any additive group $G$, the skew
  left brace on $G$ with multiplication $x \cdot y = y + x$, whose $\lambda$-action is additive
  conjugation and whose left ideals, strong left ideals, and ideals all coincide with the normal
  subgroups of $(G, +)$.
- **Concrete `[Nontrivial]` witnesses**: a nontrivial non-trivial bijective $1$-cocycle and
  trifactorization witness on `ZMod 4` / `ZMod4LeftBrace`, and a nontrivial non-trivial opposite
  skew left brace witness on `Additive (Equiv.Perm (Fin 3))`.

## Main declarations

- `SkewLeftBrace.BijectiveCocycle`, `SkewLeftBrace.BijectiveCocycle.ext`,
  `SkewLeftBrace.BijectiveCocycle.map_mul`, `SkewLeftBrace.BijectiveCocycle.map_one`,
  `SkewLeftBrace.BijectiveCocycle.map_inv`, `SkewLeftBrace.BijectiveCocycle.toEquiv_symm_zero`,
  `SkewLeftBrace.BijectiveCocycle.ofSkewLeftBrace`.
- `SkewLeftBrace.CocycleBrace`, `SkewLeftBrace.CocycleBrace.equiv`,
  `SkewLeftBrace.CocycleBrace.instAddGroup`, `SkewLeftBrace.CocycleBrace.instAddCommGroup`,
  `SkewLeftBrace.CocycleBrace.instGroup`, `SkewLeftBrace.CocycleBrace.instSkewLeftBrace`,
  `SkewLeftBrace.CocycleBrace.instLeftBrace`, `SkewLeftBrace.CocycleBrace.lambdaFun_toAdd`,
  `SkewLeftBrace.CocycleBrace.star_toAdd`, `SkewLeftBrace.CocycleBrace.addEquiv`,
  `SkewLeftBrace.CocycleBrace.mulEquiv`, `SkewLeftBrace.CocycleBrace.ofSkewLeftBraceEquiv`,
  `SkewLeftBrace.CocycleBrace.subbraceOfSubgroup`,
  `SkewLeftBrace.CocycleBrace.isLeftIdeal_iff_action_mem`,
  `SkewLeftBrace.CocycleBrace.isIdeal_iff_action_normal`.
- `SkewLeftBrace.BijectiveCocycle.ofTrifactorization`,
  `SkewLeftBrace.BijectiveCocycle.mem_D_iff`,
  `SkewLeftBrace.BijectiveCocycle.ofTrifactorizationCard`,
  `SkewLeftBrace.BijectiveCocycle.ofTrifactorizationCard_mem_D_iff`,
  `SkewLeftBrace.BijectiveCocycle.semidirectAction`,
  `SkewLeftBrace.BijectiveCocycle.graphSubgroup`,
  `SkewLeftBrace.BijectiveCocycle.ofTrifactorization_graphSubgroup`.
- `SkewLeftBrace.OppositeSkewLeftBrace`, `SkewLeftBrace.OppositeSkewLeftBrace.equiv`,
  `SkewLeftBrace.OppositeSkewLeftBrace.addEquiv`,
  `SkewLeftBrace.OppositeSkewLeftBrace.instAddGroup`,
  `SkewLeftBrace.OppositeSkewLeftBrace.instGroup`,
  `SkewLeftBrace.OppositeSkewLeftBrace.instSkewLeftBrace`,
  `SkewLeftBrace.OppositeSkewLeftBrace.lambdaFun_toAdd`,
  `SkewLeftBrace.OppositeSkewLeftBrace.star_toAdd`,
  `SkewLeftBrace.OppositeSkewLeftBrace.isLeftIdeal_iff_addNormal`,
  `SkewLeftBrace.OppositeSkewLeftBrace.isStrongLeftIdeal_iff_addNormal`,
  `SkewLeftBrace.OppositeSkewLeftBrace.isIdeal_iff_addNormal`,
  `SkewLeftBrace.OppositeSkewLeftBrace.isTrivial_iff_add_comm`.
- `SkewLeftBrace.zmod4BijectiveCocycle`, `SkewLeftBrace.zmod4BijectiveCocycle_witness`,
  `SkewLeftBrace.oppositeSkewLeftBrace_sym3_witness`.

## References

* Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, Marco
  Trombetti, *Central nilpotency of left skew braces and solutions of the Yang–Baxter equation*,
  arXiv:2310.07474 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib

namespace SkewLeftBrace

open PaperLib.SkewLeftBrace

/-! ### 1. Bijective $1$-Cocycles -/

/-- A **bijective $1$-cocycle** from a multiplicative group $C$ to an additive group $B$ consists
of an action homomorphism $\lambda : C \to \mathrm{Aut}(B, +)$ and a bijection
$\delta : C \xrightarrow{\sim} B$ satisfying $\delta(c \cdot d) = \delta(c) + \lambda_c(\delta(d))$
for all $c, d \in C$. -/
structure BijectiveCocycle (B C : Type*) [AddGroup B] [Group C] where
  /-- Action homomorphism $\lambda : C \to \mathrm{Aut}(B, +)$. -/
  action : C →* Multiplicative (AddAut B)
  /-- Underlying bijective map $\delta : C \xrightarrow{\sim} B$. -/
  toEquiv : C ≃ B
  /-- The $1$-cocycle identity $\delta(c \cdot d) = \delta(c) + \lambda_c(\delta(d))$. -/
  map_mul' : ∀ c d : C, toEquiv (c * d) = toEquiv c + (action c).toAdd (toEquiv d)

namespace BijectiveCocycle

section Basic

variable {B C : Type*} [AddGroup B] [Group C]

/-- The $1$-cocycle identity $\delta(c \cdot d) = \delta(c) + \lambda_c(\delta(d))$. -/
theorem map_mul (δ : BijectiveCocycle B C) (c d : C) :
    δ.toEquiv (c * d) = δ.toEquiv c + (δ.action c).toAdd (δ.toEquiv d) :=
  δ.map_mul' c d

/-- The action of $1 \in C$ is the identity automorphism on $B$. -/
@[grind =]
theorem action_one_apply (δ : BijectiveCocycle B C) (b : B) :
    (δ.action 1).toAdd b = b := by
  rw [map_one]
  rfl

/-- Composition law for the cocycle action: $\lambda_{c \cdot d}(b) = \lambda_c(\lambda_d(b))$. -/
theorem action_mul_apply (δ : BijectiveCocycle B C) (c d : C) (b : B) :
    (δ.action (c * d)).toAdd b = (δ.action c).toAdd ((δ.action d).toAdd b) := by
  rw [_root_.map_mul]
  rfl

/-- Inverse law for the cocycle action: $\lambda_{c^{-1}}(b) = \lambda_c^{-1}(b)$. -/
theorem action_inv_apply (δ : BijectiveCocycle B C) (c : C) (b : B) :
    (δ.action c⁻¹).toAdd b = (δ.action c).toAdd.symm b := by
  rw [_root_.map_inv]
  rfl

/-- Recovery of the action from the underlying bijection:
$\lambda_c(b) = -\delta(c) + \delta(c \cdot \delta^{-1}(b))$. -/
theorem action_apply_eq (δ : BijectiveCocycle B C) (c : C) (b : B) :
    (δ.action c).toAdd b = -δ.toEquiv c + δ.toEquiv (c * δ.toEquiv.symm b) := by
  have h := δ.map_mul c (δ.toEquiv.symm b)
  rw [Equiv.apply_symm_apply] at h
  rw [h, neg_add_cancel_left]

/-- Extensionality for bijective $1$-cocycles: a bijective $1$-cocycle is uniquely determined by
its underlying bijection $\delta : C \xrightarrow{\sim} B$. -/
@[ext]
theorem ext {δ₁ δ₂ : BijectiveCocycle B C} (h : ∀ c : C, δ₁.toEquiv c = δ₂.toEquiv c) :
    δ₁ = δ₂ := by
  have he : δ₁.toEquiv = δ₂.toEquiv := Equiv.ext h
  have ha : δ₁.action = δ₂.action := by
    ext c : 1
    apply Multiplicative.toAdd.injective
    ext b
    rw [action_apply_eq, action_apply_eq, he]
  cases δ₁
  cases δ₂
  cases he
  cases ha
  rfl

/-- Every bijective $1$-cocycle maps the identity $1 \in C$ to $0 \in B$. -/
@[simp, grind =]
theorem map_one (δ : BijectiveCocycle B C) : δ.toEquiv 1 = 0 := by
  have h := δ.map_mul 1 1
  rw [mul_one, action_one_apply] at h
  exact add_left_cancel (a := δ.toEquiv 1) (by rw [add_zero]; exact h.symm)

/-- The inverse of a bijective $1$-cocycle maps $0 \in B$ to $1 \in C$. -/
@[simp, grind =]
theorem toEquiv_symm_zero (δ : BijectiveCocycle B C) : δ.toEquiv.symm 0 = 1 :=
  δ.toEquiv.injective (by rw [Equiv.apply_symm_apply, map_one])

/-- Inversion formula for a bijective $1$-cocycle:
$\delta(c^{-1}) = -\lambda_{c^{-1}}(\delta(c))$. -/
theorem map_inv (δ : BijectiveCocycle B C) (c : C) :
    δ.toEquiv c⁻¹ = -(δ.action c⁻¹).toAdd (δ.toEquiv c) := by
  have h := δ.map_mul c⁻¹ c
  rw [inv_mul_cancel, map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end Basic

section OfSkewLeftBrace

/-- The canonical bijective $1$-cocycle $(A, \cdot) \xrightarrow{\mathrm{id}} (A, +)$ associated
to any skew left brace $A$, with action `SkewLeftBrace.lambda`. -/
def ofSkewLeftBrace (A : Type*) [SkewLeftBrace A] : BijectiveCocycle A A where
  action := SkewLeftBrace.lambda
  toEquiv := Equiv.refl A
  map_mul' a b := mul_eq_add_lambdaFun a b

/-- Definitional expansion of `BijectiveCocycle.ofSkewLeftBrace`. -/
theorem ofSkewLeftBrace_def (A : Type*) [SkewLeftBrace A] :
    ofSkewLeftBrace A =
      { action := SkewLeftBrace.lambda
        toEquiv := Equiv.refl A
        map_mul' := fun a b ↦ mul_eq_add_lambdaFun a b } :=
  rfl

@[simp, grind =]
theorem ofSkewLeftBrace_action (A : Type*) [SkewLeftBrace A] :
    (ofSkewLeftBrace A).action = SkewLeftBrace.lambda :=
  rfl

@[simp, grind =]
theorem ofSkewLeftBrace_toEquiv_apply {A : Type*} [SkewLeftBrace A] (a : A) :
    (ofSkewLeftBrace A).toEquiv a = a :=
  rfl

@[simp, grind =]
theorem ofSkewLeftBrace_toEquiv_symm_apply {A : Type*} [SkewLeftBrace A] (a : A) :
    (ofSkewLeftBrace A).toEquiv.symm a = a :=
  rfl

end OfSkewLeftBrace

end BijectiveCocycle

/-! ### 2. Skew Left Brace Induced by a Bijective $1$-Cocycle -/

/-- Carrier wrapper equipping the additive group $B$ with the skew left brace structure induced by
a bijective $1$-cocycle $\delta : C \xrightarrow{\sim} B$, where multiplication is transported
along $\delta$: $a \cdot b = \delta(\delta^{-1}(a) \cdot \delta^{-1}(b))$. -/
structure CocycleBrace {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) where
  /-- Wrap an element of $B$ into `CocycleBrace` $\delta$. -/
  ofAdd ::
  /-- Extract the underlying element of $B$ from `CocycleBrace` $\delta$. -/
  toAdd : B

namespace CocycleBrace

section Core

variable {B C : Type*} [AddGroup B] [Group C] {δ : BijectiveCocycle B C}

/-- Extensionality for `CocycleBrace` $\delta$. -/
@[ext]
theorem ext {a b : CocycleBrace δ} (h : a.toAdd = b.toAdd) : a = b := by
  cases a
  cases b
  cases h
  rfl

variable (δ) in
/-- Underlying bijection `CocycleBrace δ ≃ B`. -/
def equiv : CocycleBrace δ ≃ B :=
  ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (δ) in
/-- Definitional equality for `CocycleBrace.equiv`. -/
theorem equiv_def : equiv δ = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (a : CocycleBrace δ) : equiv δ a = a.toAdd := rfl

@[simp, grind =]
theorem equiv_symm_apply (b : B) : (equiv δ).symm b = ofAdd b := rfl

/-- If $B$ is finite, then `CocycleBrace` $\delta$ is finite. -/
instance instFinite [Finite B] : Finite (CocycleBrace δ) :=
  Finite.of_equiv B (equiv δ).symm

/-- If $B$ carries a `Fintype` structure, then so does `CocycleBrace` $\delta$. -/
instance instFintype [Fintype B] : Fintype (CocycleBrace δ) :=
  Fintype.ofEquiv B (equiv δ).symm

/-- If $B$ is nontrivial, then `CocycleBrace` $\delta$ is nontrivial. -/
instance instNontrivial [Nontrivial B] : Nontrivial (CocycleBrace δ) :=
  (equiv δ).symm.injective.nontrivial

/-- If $B$ has decidable equality, then so does `CocycleBrace` $\delta$. -/
instance instDecidableEq [DecidableEq B] : DecidableEq (CocycleBrace δ) :=
  (equiv δ).decidableEq

/-- Additive group structure on `CocycleBrace` $\delta$ inherited from $(B, +)$. -/
instance instAddGroup : AddGroup (CocycleBrace δ) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)

/-- Multiplicative group structure on `CocycleBrace` $\delta$ transported from $C$ via
$\delta : C \xrightarrow{\sim} B$. -/
instance instGroup : Group (CocycleBrace δ) where
  one := ofAdd 0
  mul a b := ofAdd (δ.toEquiv (δ.toEquiv.symm a.toAdd * δ.toEquiv.symm b.toAdd))
  inv a := ofAdd (δ.toEquiv (δ.toEquiv.symm a.toAdd)⁻¹)
  mul_assoc a b c := ext (by
    change δ.toEquiv (δ.toEquiv.symm (δ.toEquiv (δ.toEquiv.symm a.toAdd * δ.toEquiv.symm b.toAdd)) *
      δ.toEquiv.symm c.toAdd) =
      δ.toEquiv (δ.toEquiv.symm a.toAdd *
        δ.toEquiv.symm (δ.toEquiv (δ.toEquiv.symm b.toAdd * δ.toEquiv.symm c.toAdd)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc])
  one_mul a := ext (by
    change δ.toEquiv (δ.toEquiv.symm 0 * δ.toEquiv.symm a.toAdd) = a.toAdd
    rw [BijectiveCocycle.toEquiv_symm_zero, one_mul, Equiv.apply_symm_apply])
  mul_one a := ext (by
    change δ.toEquiv (δ.toEquiv.symm a.toAdd * δ.toEquiv.symm 0) = a.toAdd
    rw [BijectiveCocycle.toEquiv_symm_zero, mul_one, Equiv.apply_symm_apply])
  inv_mul_cancel a := ext (by
    change δ.toEquiv (δ.toEquiv.symm (δ.toEquiv (δ.toEquiv.symm a.toAdd)⁻¹) *
      δ.toEquiv.symm a.toAdd) = 0
    rw [Equiv.symm_apply_apply, inv_mul_cancel, BijectiveCocycle.map_one])

@[simp, grind =]
theorem toAdd_zero : (0 : CocycleBrace δ).toAdd = 0 := rfl

@[grind =]
theorem toAdd_one : (1 : CocycleBrace δ).toAdd = 0 := rfl

@[simp, grind =]
theorem toAdd_add (a b : CocycleBrace δ) : (a + b).toAdd = a.toAdd + b.toAdd := rfl

@[simp, grind =]
theorem toAdd_neg (a : CocycleBrace δ) : (-a).toAdd = -a.toAdd := rfl

@[simp, grind =]
theorem toAdd_sub (a b : CocycleBrace δ) : (a - b).toAdd = a.toAdd - b.toAdd := rfl

@[simp, grind =]
theorem toAdd_mul (a b : CocycleBrace δ) :
    (a * b).toAdd = δ.toEquiv (δ.toEquiv.symm a.toAdd * δ.toEquiv.symm b.toAdd) :=
  rfl

@[simp, grind =]
theorem toAdd_inv (a : CocycleBrace δ) :
    a⁻¹.toAdd = δ.toEquiv (δ.toEquiv.symm a.toAdd)⁻¹ :=
  rfl

/-- Cocycle expansion of multiplication in `CocycleBrace` $\delta$:
$(a \cdot b).\mathrm{toAdd} = a.\mathrm{toAdd} + \lambda_{\delta^{-1}(a)}(b.\mathrm{toAdd})$. -/
theorem toAdd_mul_eq_add_action (a b : CocycleBrace δ) :
    (a * b).toAdd = a.toAdd + (δ.action (δ.toEquiv.symm a.toAdd)).toAdd b.toAdd := by
  rw [toAdd_mul, δ.map_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Cocycle expansion of multiplicative inversion in `CocycleBrace` $\delta$:
$(a^{-1}).\mathrm{toAdd} = -\lambda_{\delta^{-1}(a)^{-1}}(a.\mathrm{toAdd})$. -/
theorem toAdd_inv_eq_neg_action (a : CocycleBrace δ) :
    a⁻¹.toAdd = -(δ.action (δ.toEquiv.symm a.toAdd)⁻¹).toAdd a.toAdd := by
  rw [toAdd_inv, δ.map_inv, Equiv.apply_symm_apply]

/-- Every bijective $1$-cocycle $\delta : C \xrightarrow{\sim} B$ equips `CocycleBrace` $\delta$
with a `SkewLeftBrace` structure. -/
instance instSkewLeftBrace : SkewLeftBrace (CocycleBrace δ) where
  mul_add a b c := ext (by
    rw [toAdd_mul_eq_add_action, toAdd_add, map_add, toAdd_add, toAdd_sub,
      toAdd_mul_eq_add_action, toAdd_mul_eq_add_action, sub_eq_add_neg, add_assoc, add_assoc,
      neg_add_cancel_left])

/-- Formula for `SkewLeftBrace.lambdaFun` in `CocycleBrace` $\delta$:
$(\lambda_a(b)).\mathrm{toAdd} = \lambda_{\delta^{-1}(a)}(b.\mathrm{toAdd})$. -/
@[grind =]
theorem lambdaFun_toAdd (a b : CocycleBrace δ) :
    (SkewLeftBrace.lambdaFun a b).toAdd = (δ.action (δ.toEquiv.symm a.toAdd)).toAdd b.toAdd := by
  rw [SkewLeftBrace.lambdaFun_apply, toAdd_add, toAdd_neg, toAdd_mul_eq_add_action,
    neg_add_cancel_left]

/-- Formula for `SkewLeftBrace.star` in `CocycleBrace` $\delta$:
$(a \ast b).\mathrm{toAdd} = \lambda_{\delta^{-1}(a)}(b.\mathrm{toAdd}) - b.\mathrm{toAdd}$. -/
@[grind =]
theorem star_toAdd (a b : CocycleBrace δ) :
    (SkewLeftBrace.star a b).toAdd =
      (δ.action (δ.toEquiv.symm a.toAdd)).toAdd b.toAdd - b.toAdd := by
  rw [SkewLeftBrace.star_eq_lambdaFun_sub, toAdd_sub, lambdaFun_toAdd]

variable (δ) in
/-- Canonical additive group isomorphism `CocycleBrace δ ≃+ B`. -/
def addEquiv : CocycleBrace δ ≃+ B where
  toEquiv := equiv δ
  map_add' _ _ := rfl

variable (δ) in
/-- Definitional equality for `CocycleBrace.addEquiv`. -/
theorem addEquiv_def : addEquiv δ = { toEquiv := equiv δ, map_add' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem addEquiv_apply (a : CocycleBrace δ) : addEquiv δ a = a.toAdd := rfl

@[simp, grind =]
theorem addEquiv_symm_apply (b : B) : (addEquiv δ).symm b = ofAdd b := rfl

variable (δ) in
/-- Canonical multiplicative group isomorphism `CocycleBrace δ ≃* C` sending
$a \mapsto \delta^{-1}(a.\mathrm{toAdd})$ and $c \mapsto \mathrm{ofAdd}(\delta(c))$. -/
def mulEquiv : CocycleBrace δ ≃* C where
  toFun a := δ.toEquiv.symm a.toAdd
  invFun c := ofAdd (δ.toEquiv c)
  left_inv a := ext (δ.toEquiv.apply_symm_apply a.toAdd)
  right_inv c := δ.toEquiv.symm_apply_apply c
  map_mul' _ _ := δ.toEquiv.symm_apply_apply _

variable (δ) in
/-- Definitional equality for `CocycleBrace.mulEquiv`. -/
theorem mulEquiv_def :
    mulEquiv δ =
      { toFun := fun a ↦ δ.toEquiv.symm a.toAdd
        invFun := fun c ↦ ofAdd (δ.toEquiv c)
        left_inv := fun a ↦ ext (δ.toEquiv.apply_symm_apply a.toAdd)
        right_inv := fun c ↦ δ.toEquiv.symm_apply_apply c
        map_mul' := fun _ _ ↦ δ.toEquiv.symm_apply_apply _ } :=
  rfl

@[simp, grind =]
theorem mulEquiv_apply (a : CocycleBrace δ) : mulEquiv δ a = δ.toEquiv.symm a.toAdd := rfl

@[simp, grind =]
theorem mulEquiv_symm_apply (c : C) : (mulEquiv δ).symm c = ofAdd (δ.toEquiv c) := rfl

/-- Construct a subbrace of `CocycleBrace` $\delta$ from an additive subgroup $H \le (B, +)$ and
a multiplicative subgroup $K \le C$ matching under $\delta$ ($c \in K \iff \delta(c) \in H$). -/
def subbraceOfSubgroup (δ : BijectiveCocycle B C) (H : AddSubgroup B) (K : Subgroup C)
    (hHK : ∀ c : C, c ∈ K ↔ δ.toEquiv c ∈ H) : Subbrace (CocycleBrace δ) where
  carrier := {a : CocycleBrace δ | a.toAdd ∈ H}
  zero_mem' := H.zero_mem
  add_mem' ha hb := H.add_mem ha hb
  neg_mem' ha := H.neg_mem ha
  mul_mem' {a b} ha hb := by
    change δ.toEquiv (δ.toEquiv.symm a.toAdd * δ.toEquiv.symm b.toAdd) ∈ H
    rw [← hHK]
    refine K.mul_mem ?_ ?_
    · rw [hHK, Equiv.apply_symm_apply]; exact ha
    · rw [hHK, Equiv.apply_symm_apply]; exact hb
  inv_mem' {a} ha := by
    change δ.toEquiv (δ.toEquiv.symm a.toAdd)⁻¹ ∈ H
    rw [← hHK]
    refine K.inv_mem ?_
    rw [hHK, Equiv.apply_symm_apply]
    exact ha

@[simp, grind =]
theorem mem_subbraceOfSubgroup (δ : BijectiveCocycle B C) (H : AddSubgroup B) (K : Subgroup C)
    (hHK : ∀ c : C, c ∈ K ↔ δ.toEquiv c ∈ H) {a : CocycleBrace δ} :
    a ∈ subbraceOfSubgroup δ H K hHK ↔ a.toAdd ∈ H :=
  Iff.rfl

/-- Membership in `subbraceOfSubgroup` expressed on the multiplicative side $K \le C$. -/
theorem mem_subbraceOfSubgroup_iff_mulEquiv (δ : BijectiveCocycle B C) (H : AddSubgroup B)
    (K : Subgroup C) (hHK : ∀ c : C, c ∈ K ↔ δ.toEquiv c ∈ H) {a : CocycleBrace δ} :
    a ∈ subbraceOfSubgroup δ H K hHK ↔ mulEquiv δ a ∈ K := by
  rw [mem_subbraceOfSubgroup, mulEquiv_apply, hHK, Equiv.apply_symm_apply]

/-- A subbrace $S$ of `CocycleBrace` $\delta$ is a left ideal if and only if it is invariant under
the cocycle action $\lambda_c$ for every $c \in C$. -/
theorem isLeftIdeal_iff_action_mem (S : Subbrace (CocycleBrace δ)) :
    S.IsLeftIdeal ↔ ∀ c : C, ∀ x ∈ S, ofAdd ((δ.action c).toAdd x.toAdd) ∈ S := by
  rw [Subbrace.isLeftIdeal_iff]
  refine ⟨fun h c x hx ↦ ?_, fun h a x hx ↦ ?_⟩
  · have hlam : SkewLeftBrace.lambdaFun (ofAdd (δ.toEquiv c)) x =
        ofAdd ((δ.action c).toAdd x.toAdd) :=
      ext (by rw [lambdaFun_toAdd, Equiv.symm_apply_apply])
    exact hlam ▸ h (ofAdd (δ.toEquiv c)) x hx
  · have hlam : SkewLeftBrace.lambdaFun a x =
        ofAdd ((δ.action (δ.toEquiv.symm a.toAdd)).toAdd x.toAdd) :=
      ext (lambdaFun_toAdd a x)
    exact hlam ▸ h (δ.toEquiv.symm a.toAdd) x hx

/-- A subbrace $S$ of `CocycleBrace` $\delta$ is an ideal if and only if it is a strong left ideal
whose image under `mulEquiv δ` is normal in $C$. -/
theorem isIdeal_iff_action_normal (S : Subbrace (CocycleBrace δ)) :
    S.IsIdeal ↔ S.IsStrongLeftIdeal ∧ (S.toSubgroup.map (mulEquiv δ).toMonoidHom).Normal := by
  rw [Subbrace.isIdeal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hN ↦ ?_, fun hN ↦ ?_⟩
  · exact hN.map (mulEquiv δ).toMonoidHom (mulEquiv δ).surjective
  · refine ⟨fun n hn g ↦ ?_⟩
    have hmem : mulEquiv δ (g * n * g⁻¹) ∈ S.toSubgroup.map (mulEquiv δ).toMonoidHom := by
      rw [map_mul, map_mul, map_inv]
      exact hN.conj_mem (mulEquiv δ n) ⟨n, hn, rfl⟩ (mulEquiv δ g)
    obtain ⟨m, hm, hmeq⟩ := hmem
    exact (mulEquiv δ).injective hmeq ▸ hm

end Core

section Commutative

variable {B C : Type*} [AddCommGroup B] [Group C] {δ : BijectiveCocycle B C}

/-- When $(B, +)$ is abelian, `CocycleBrace` $\delta$ carries an `AddCommGroup` structure
definitionally extending `CocycleBrace.instAddGroup`. -/
instance instAddCommGroup : AddCommGroup (CocycleBrace δ) where
  add_comm x y := ext (add_comm x.toAdd y.toAdd)

/-- When $(B, +)$ is abelian, `CocycleBrace` $\delta$ is a classical `LeftBrace`. -/
instance instLeftBrace : LeftBrace (CocycleBrace δ) where
  mul_add_add_self a b c := ext (by
    rw [toAdd_add, toAdd_add, toAdd_mul_eq_add_action, toAdd_mul_eq_add_action,
      toAdd_mul_eq_add_action, toAdd_add, map_add]
    calc
      a.toAdd + ((δ.action (δ.toEquiv.symm a.toAdd)).toAdd b.toAdd +
          (δ.action (δ.toEquiv.symm a.toAdd)).toAdd c.toAdd) + a.toAdd
        = a.toAdd + (δ.action (δ.toEquiv.symm a.toAdd)).toAdd b.toAdd +
            ((δ.action (δ.toEquiv.symm a.toAdd)).toAdd c.toAdd + a.toAdd) := by
          rw [← add_assoc, add_assoc]
      _ = a.toAdd + (δ.action (δ.toEquiv.symm a.toAdd)).toAdd b.toAdd +
            (a.toAdd + (δ.action (δ.toEquiv.symm a.toAdd)).toAdd c.toAdd) := by
          rw [add_comm ((δ.action (δ.toEquiv.symm a.toAdd)).toAdd c.toAdd) a.toAdd])

end Commutative

/-- Every skew left brace $A$ is canonically isomorphic to the `CocycleBrace` of its bijective
$1$-cocycle `BijectiveCocycle.ofSkewLeftBrace A`. -/
def ofSkewLeftBraceEquiv (A : Type*) [SkewLeftBrace A] :
    SkewLeftBraceEquiv (CocycleBrace (BijectiveCocycle.ofSkewLeftBrace A)) A where
  toAddEquiv := addEquiv (BijectiveCocycle.ofSkewLeftBrace A)
  map_mul' _ _ := rfl

/-- Definitional equality for `CocycleBrace.ofSkewLeftBraceEquiv`. -/
theorem ofSkewLeftBraceEquiv_def (A : Type*) [SkewLeftBrace A] :
    ofSkewLeftBraceEquiv A =
      { toAddEquiv := addEquiv (BijectiveCocycle.ofSkewLeftBrace A)
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

@[simp, grind =]
theorem ofSkewLeftBraceEquiv_apply {A : Type*} [SkewLeftBrace A]
    (a : CocycleBrace (BijectiveCocycle.ofSkewLeftBrace A)) :
    ofSkewLeftBraceEquiv A a = a.toAdd :=
  rfl

@[simp, grind =]
theorem ofSkewLeftBraceEquiv_symm_apply {A : Type*} [SkewLeftBrace A] (a : A) :
    (ofSkewLeftBraceEquiv A).symm a = ofAdd a :=
  rfl

end CocycleBrace

/-! ### 3. Bijective $1$-Cocycles from Trifactorized Semidirect Products -/

namespace BijectiveCocycle

section Trifactorization

private theorem mem_range_inl_iff {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    {x : SemidirectProduct N G φ} :
    x ∈ (SemidirectProduct.inl (N := N) (G := G) (φ := φ)).range ↔ x.right = 1 := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    SemidirectProduct.rightHom_eq_right]

private theorem mem_range_inr_iff {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    {x : SemidirectProduct N G φ} :
    x ∈ (SemidirectProduct.inr (N := N) (G := G) (φ := φ)).range ↔ x.left = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro h
    exact ⟨x.right, SemidirectProduct.ext h.symm rfl⟩

/-- Unique left coordinate $b \in B$ such that $(b, c) \in D$ in a factorized semidirect
product. -/
theorem existsUnique_left_mem_D {B C : Type*} [AddGroup B] [Group C]
    {φ : C →* MulAut (Multiplicative B)}
    {D : Subgroup (SemidirectProduct (Multiplicative B) C φ)}
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hKD_fact : SemidirectProduct.inl.range.IsFactorization D)
    (c : C) :
    ∃! b : B, (⟨Multiplicative.ofAdd b, c⟩ : SemidirectProduct (Multiplicative B) C φ) ∈ D := by
  obtain ⟨k, hk, d, hd, hkd⟩ := hKD_fact.exists_mul_eq ⟨1, c⟩
  have hkr : k.right = 1 := mem_range_inl_iff.mp hk
  have hdr : d.right = c := by
    have h := congrArg SemidirectProduct.right hkd
    simpa only [SemidirectProduct.mul_right, hkr, one_mul] using h
  refine ⟨d.left.toAdd, ?_, fun b hb ↦ ?_⟩
  · have hd_eq : (⟨Multiplicative.ofAdd d.left.toAdd, c⟩ :
        SemidirectProduct (Multiplicative B) C φ) = d :=
      SemidirectProduct.ext rfl hdr.symm
    exact hd_eq ▸ hd
  · have hmemD : (⟨Multiplicative.ofAdd b, c⟩ :
        SemidirectProduct (Multiplicative B) C φ) * d⁻¹ ∈ D :=
      D.mul_mem hb (D.inv_mem hd)
    have hmemK : (⟨Multiplicative.ofAdd b, c⟩ :
        SemidirectProduct (Multiplicative B) C φ) * d⁻¹ ∈ SemidirectProduct.inl.range := by
      rw [mem_range_inl_iff, SemidirectProduct.mul_right, SemidirectProduct.inv_right, hdr,
        mul_inv_cancel]
    have hone : (⟨Multiplicative.ofAdd b, c⟩ :
        SemidirectProduct (Multiplicative B) C φ) * d⁻¹ = 1 :=
      Subgroup.disjoint_def.mp hKD_disj hmemK hmemD
    have heq : (⟨Multiplicative.ofAdd b, c⟩ :
        SemidirectProduct (Multiplicative B) C φ) = d :=
      mul_inv_eq_one.mp hone
    exact congrArg (fun x : SemidirectProduct (Multiplicative B) C φ ↦ x.left.toAdd) heq

/-- Finite cardinality criterion for global subgroup factorization: disjoint subgroups whose
cardinalities multiply to $|G|$ globally factor $G$. -/
theorem isFactorization_of_disjoint_of_card_mul_eq {G : Type*} [Group G]
    [Finite G] {A E : Subgroup G} (hdisj : Disjoint A E)
    (hcard : Nat.card A * Nat.card E = Nat.card G) :
    A.IsFactorization E := by
  have hcard' : Nat.card (A × E) = Nat.card G := by rw [Nat.card_prod, hcard]
  obtain ⟨e⟩ := Finite.card_eq.mp hcard'
  let f : A × E → G := fun p ↦ (p.1 : G) * p.2
  have hinj : Function.Injective (e.symm ∘ f) :=
    e.symm.injective.comp (Subgroup.mul_injective_of_disjoint hdisj)
  have hsurj : Function.Surjective f := fun g ↦ by
    obtain ⟨p, hp⟩ := Finite.injective_iff_surjective.mp hinj (e.symm g)
    exact ⟨p, e.symm.injective hp⟩
  rw [Subgroup.isFactorization_iff_exists_mul_eq]
  intro g
  obtain ⟨⟨a, b⟩, rfl⟩ := hsurj g
  exact ⟨a.val, a.property, b.val, b.property, rfl⟩

/-- Construct a `BijectiveCocycle B C` from a trifactorized semidirect product
$G = (B, +) \rtimes_\varphi C$: given a subgroup $D \le G$ complementing both $K = \mathrm{inl}(B)$
and $R = \mathrm{inr}(C)$ (`Disjoint K D`, `Disjoint D R`, `K.IsFactorization D`,
`D.IsFactorization R`), the map sending $c \in C$ to the unique $b \in B$ with $(b, c) \in D$ is a
bijective $1$-cocycle with respect to the action $\varphi$. -/
noncomputable def ofTrifactorization {B C : Type*} [AddGroup B] [Group C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range)
    (hKD_fact : SemidirectProduct.inl.range.IsFactorization D)
    (hDR_fact : D.IsFactorization SemidirectProduct.inr.range) :
    BijectiveCocycle B C :=
  let δFun : C → B := fun c ↦ (existsUnique_left_mem_D hKD_disj hKD_fact c).choose
  have hδ_mem : ∀ c : C,
      (⟨Multiplicative.ofAdd (δFun c), c⟩ : SemidirectProduct (Multiplicative B) C φ) ∈ D :=
    fun c ↦ (existsUnique_left_mem_D hKD_disj hKD_fact c).choose_spec.1
  have hδ_uniq : ∀ {b : B} {c : C},
      (⟨Multiplicative.ofAdd b, c⟩ : SemidirectProduct (Multiplicative B) C φ) ∈ D →
        b = δFun c :=
    fun hb ↦ (existsUnique_left_mem_D hKD_disj hKD_fact _).choose_spec.2 _ hb
  have hδ_bij : Function.Bijective δFun := by
    refine ⟨fun c₁ c₂ hEq ↦ ?_, fun b ↦ ?_⟩
    · let d₁ : SemidirectProduct (Multiplicative B) C φ := ⟨Multiplicative.ofAdd (δFun c₁), c₁⟩
      let d₂ : SemidirectProduct (Multiplicative B) C φ := ⟨Multiplicative.ofAdd (δFun c₂), c₂⟩
      have hmul : d₁ * SemidirectProduct.inr (c₁⁻¹ * c₂) = d₂ := by
        ext
        · change Multiplicative.ofAdd (δFun c₁) * φ c₁ 1 = Multiplicative.ofAdd (δFun c₂)
          rw [_root_.map_one, mul_one, hEq]
        · change c₁ * (c₁⁻¹ * c₂) = c₂
          rw [mul_inv_cancel_left]
      have hinv : d₁⁻¹ * d₂ = SemidirectProduct.inr (c₁⁻¹ * c₂) :=
        inv_mul_eq_iff_eq_mul.mpr hmul.symm
      have hmemD : d₁⁻¹ * d₂ ∈ D := D.mul_mem (D.inv_mem (hδ_mem c₁)) (hδ_mem c₂)
      have hmemR : d₁⁻¹ * d₂ ∈ SemidirectProduct.inr.range := hinv ▸ ⟨c₁⁻¹ * c₂, rfl⟩
      have hone : d₁⁻¹ * d₂ = 1 := Subgroup.disjoint_def.mp hDR_disj hmemD hmemR
      exact congrArg SemidirectProduct.right (inv_mul_eq_one.mp hone)
    · obtain ⟨d, hd, r, hr, hdr⟩ := hDR_fact.exists_mul_eq ⟨Multiplicative.ofAdd b, 1⟩
      have hrl : r.left = 1 := mem_range_inr_iff.mp hr
      have hdl : d.left = Multiplicative.ofAdd b := by
        have h := congrArg SemidirectProduct.left hdr
        simpa only [SemidirectProduct.mul_left, hrl, _root_.map_one, mul_one] using h
      refine ⟨d.right, (hδ_uniq (b := b) (c := d.right) ?_).symm⟩
      have hd_eq : (⟨Multiplicative.ofAdd b, d.right⟩ :
          SemidirectProduct (Multiplicative B) C φ) = d :=
        SemidirectProduct.ext hdl.symm rfl
      exact hd_eq ▸ hd
  { action := (MulAutMultiplicative B).toMonoidHom.comp φ
    toEquiv := Equiv.ofBijective δFun hδ_bij
    map_mul' := fun c d ↦ by
      have hprod : (⟨Multiplicative.ofAdd (δFun c), c⟩ :
          SemidirectProduct (Multiplicative B) C φ) * ⟨Multiplicative.ofAdd (δFun d), d⟩ ∈ D :=
        D.mul_mem (hδ_mem c) (hδ_mem d)
      have hprod_eq : (⟨Multiplicative.ofAdd (δFun c), c⟩ :
            SemidirectProduct (Multiplicative B) C φ) * ⟨Multiplicative.ofAdd (δFun d), d⟩ =
          ⟨Multiplicative.ofAdd (δFun c + (((MulAutMultiplicative B).toMonoidHom.comp φ) c).toAdd
            (δFun d)), c * d⟩ :=
        SemidirectProduct.ext rfl rfl
      exact (hδ_uniq (hprod_eq ▸ hprod)).symm }

@[simp, grind =]
theorem ofTrifactorization_action {B C : Type*} [AddGroup B] [Group C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range)
    (hKD_fact : SemidirectProduct.inl.range.IsFactorization D)
    (hDR_fact : D.IsFactorization SemidirectProduct.inr.range) :
    (ofTrifactorization φ D hKD_disj hDR_disj hKD_fact hDR_fact).action =
      (MulAutMultiplicative B).toMonoidHom.comp φ :=
  rfl

/-- Characterization of membership in $D$ via `BijectiveCocycle.ofTrifactorization`:
$(b, c) \in D \iff \delta(c) = b$. -/
theorem mem_D_iff {B C : Type*} [AddGroup B] [Group C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range)
    (hKD_fact : SemidirectProduct.inl.range.IsFactorization D)
    (hDR_fact : D.IsFactorization SemidirectProduct.inr.range)
    (b : B) (c : C) :
    (⟨Multiplicative.ofAdd b, c⟩ : SemidirectProduct (Multiplicative B) C φ) ∈ D ↔
      (ofTrifactorization φ D hKD_disj hDR_disj hKD_fact hDR_fact).toEquiv c = b := by
  constructor
  · intro hmem
    exact ((existsUnique_left_mem_D hKD_disj hKD_fact c).choose_spec.2 b hmem).symm
  · intro hEq
    rw [← hEq]
    exact (existsUnique_left_mem_D hKD_disj hKD_fact c).choose_spec.1

/-- Finite cardinality criterion for left-factor semidirect product factorization: if
$D \le (B, +) \rtimes_\varphi C$ is disjoint from $K = \mathrm{inl}(B)$ and $|B| = |C| = |D|$, then
$K$ and $D$ globally factor $(B, +) \rtimes_\varphi C$. -/
theorem isFactorization_inl_of_card {B C : Type*} [AddGroup B] [Group C]
    [Finite B] [Finite C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hBC : Nat.card B = Nat.card C) (hDC : Nat.card D = Nat.card C)
    (hKD_disj : Disjoint SemidirectProduct.inl.range D) :
    SemidirectProduct.inl.range.IsFactorization D := by
  have _ : Finite (SemidirectProduct (Multiplicative B) C φ) :=
    Finite.of_equiv (Multiplicative B × C) SemidirectProduct.equivProd.symm
  have hG_card : Nat.card (SemidirectProduct (Multiplicative B) C φ) =
      Nat.card C * Nat.card C := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd (α := B)), hBC]
  have hK_card : Nat.card (SemidirectProduct.inl (N := Multiplicative B) (G := C) (φ := φ)).range =
      Nat.card C := by
    rw [← hBC, ← Nat.card_congr (Multiplicative.toAdd (α := B))]
    exact Nat.card_congr (Equiv.ofBijective SemidirectProduct.inl.rangeRestrict
      ⟨fun _ _ h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        SemidirectProduct.inl.rangeRestrict_surjective⟩).symm
  exact isFactorization_of_disjoint_of_card_mul_eq hKD_disj (by rw [hK_card, hDC, hG_card])

/-- Finite cardinality criterion for right-factor semidirect product factorization: if
$D \le (B, +) \rtimes_\varphi C$ is disjoint from $R = \mathrm{inr}(C)$ and $|B| = |C| = |D|$, then
$D$ and $R$ globally factor $(B, +) \rtimes_\varphi C$. -/
theorem isFactorization_inr_of_card {B C : Type*} [AddGroup B] [Group C]
    [Finite B] [Finite C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hBC : Nat.card B = Nat.card C) (hDC : Nat.card D = Nat.card C)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range) :
    D.IsFactorization SemidirectProduct.inr.range := by
  have _ : Finite (SemidirectProduct (Multiplicative B) C φ) :=
    Finite.of_equiv (Multiplicative B × C) SemidirectProduct.equivProd.symm
  have hG_card : Nat.card (SemidirectProduct (Multiplicative B) C φ) =
      Nat.card C * Nat.card C := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd (α := B)), hBC]
  have hR_card : Nat.card (SemidirectProduct.inr (N := Multiplicative B) (G := C) (φ := φ)).range =
      Nat.card C :=
    Nat.card_congr (Equiv.ofBijective SemidirectProduct.inr.rangeRestrict
      ⟨fun _ _ h ↦ SemidirectProduct.inr_injective (congrArg Subtype.val h),
        SemidirectProduct.inr.rangeRestrict_surjective⟩).symm
  exact isFactorization_of_disjoint_of_card_mul_eq hDR_disj (by rw [hDC, hR_card, hG_card])

/-- Finite cardinality construction of a `BijectiveCocycle B C` from a subgroup
$D \le (B, +) \rtimes_\varphi C$ disjoint from both $K = \mathrm{inl}(B)$ and $R = \mathrm{inr}(C)$
with $|B| = |C| = |D|$: the factorizations $G = K D$ and $G = D R$ are derived automatically. -/
noncomputable def ofTrifactorizationCard {B C : Type*} [AddGroup B] [Group C]
    [Finite B] [Finite C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hBC : Nat.card B = Nat.card C)
    (hDC : Nat.card D = Nat.card C)
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range) :
    BijectiveCocycle B C :=
  ofTrifactorization φ D hKD_disj hDR_disj
    (isFactorization_inl_of_card φ D hBC hDC hKD_disj)
    (isFactorization_inr_of_card φ D hBC hDC hDR_disj)

@[simp, grind =]
theorem ofTrifactorizationCard_action {B C : Type*} [AddGroup B] [Group C]
    [Finite B] [Finite C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hBC : Nat.card B = Nat.card C) (hDC : Nat.card D = Nat.card C)
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range) :
    (ofTrifactorizationCard φ D hBC hDC hKD_disj hDR_disj).action =
      (MulAutMultiplicative B).toMonoidHom.comp φ :=
  rfl

/-- Characterization of membership in $D$ via `BijectiveCocycle.ofTrifactorizationCard`:
$(b, c) \in D \iff \delta(c) = b$. -/
theorem ofTrifactorizationCard_mem_D_iff {B C : Type*} [AddGroup B] [Group C]
    [Finite B] [Finite C]
    (φ : C →* MulAut (Multiplicative B))
    (D : Subgroup (SemidirectProduct (Multiplicative B) C φ))
    (hBC : Nat.card B = Nat.card C) (hDC : Nat.card D = Nat.card C)
    (hKD_disj : Disjoint SemidirectProduct.inl.range D)
    (hDR_disj : Disjoint D SemidirectProduct.inr.range)
    (b : B) (c : C) :
    (⟨Multiplicative.ofAdd b, c⟩ : SemidirectProduct (Multiplicative B) C φ) ∈ D ↔
      (ofTrifactorizationCard φ D hBC hDC hKD_disj hDR_disj).toEquiv c = b :=
  mem_D_iff φ D hKD_disj hDR_disj
    (isFactorization_inl_of_card φ D hBC hDC hKD_disj)
    (isFactorization_inr_of_card φ D hBC hDC hDR_disj) b c

/-- Action homomorphism `C →* MulAut (Multiplicative B)` associated to a `BijectiveCocycle B C`. -/
def semidirectAction {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) :
    C →* MulAut (Multiplicative B) :=
  (MulAutMultiplicative B).symm.toMonoidHom.comp δ.action

/-- Definitional expansion of `BijectiveCocycle.semidirectAction`. -/
theorem semidirectAction_def {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) :
    δ.semidirectAction = (MulAutMultiplicative B).symm.toMonoidHom.comp δ.action :=
  rfl

@[simp, grind =]
theorem semidirectAction_apply {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C)
    (c : C) (m : Multiplicative B) :
    δ.semidirectAction c m = Multiplicative.ofAdd ((δ.action c).toAdd m.toAdd) :=
  rfl

/-- Graph embedding `C →* SemidirectProduct (Multiplicative B) C δ.semidirectAction` sending
$c \mapsto (\delta(c), c)$. -/
def graphHom {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) :
    C →* SemidirectProduct (Multiplicative B) C δ.semidirectAction where
  toFun c := ⟨Multiplicative.ofAdd (δ.toEquiv c), c⟩
  map_one' := SemidirectProduct.ext (by simp) rfl
  map_mul' c d := SemidirectProduct.ext (congrArg Multiplicative.ofAdd (δ.map_mul c d)) rfl

/-- Definitional expansion of `BijectiveCocycle.graphHom`. -/
theorem graphHom_def {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) (c : C) :
    δ.graphHom c = ⟨Multiplicative.ofAdd (δ.toEquiv c), c⟩ :=
  rfl

@[simp, grind =]
theorem left_graphHom {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) (c : C) :
    (δ.graphHom c).left = Multiplicative.ofAdd (δ.toEquiv c) :=
  rfl

@[simp, grind =]
theorem right_graphHom {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) (c : C) :
    (δ.graphHom c).right = c :=
  rfl

/-- `BijectiveCocycle.graphHom` is injective. -/
theorem graphHom_injective {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) :
    Function.Injective δ.graphHom :=
  fun _ _ h ↦ congrArg SemidirectProduct.right h

/-- The graph subgroup $D_\delta = \{(\delta(c), c) \mid c \in C\}$ inside the semidirect product
$(B, +) \rtimes_\lambda C$. -/
def graphSubgroup {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) :
    Subgroup (SemidirectProduct (Multiplicative B) C δ.semidirectAction) :=
  δ.graphHom.range

/-- Definitional expansion of `BijectiveCocycle.graphSubgroup`. -/
theorem graphSubgroup_def {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C) :
    δ.graphSubgroup = δ.graphHom.range :=
  rfl

@[simp, grind =]
theorem mem_graphSubgroup_iff {B C : Type*} [AddGroup B] [Group C] (δ : BijectiveCocycle B C)
    {x : SemidirectProduct (Multiplicative B) C δ.semidirectAction} :
    x ∈ δ.graphSubgroup ↔ x.left = Multiplicative.ofAdd (δ.toEquiv x.right) := by
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro h
    exact ⟨x.right, SemidirectProduct.ext h.symm rfl⟩

/-- The graph subgroup $D_\delta$ is disjoint from $K = \mathrm{inl}(B)$. -/
theorem disjoint_inl_graphSubgroup {B C : Type*} [AddGroup B] [Group C]
    (δ : BijectiveCocycle B C) :
    Disjoint SemidirectProduct.inl.range δ.graphSubgroup := by
  rw [Subgroup.disjoint_def]
  intro x hxK hxD
  have hr : x.right = 1 := mem_range_inl_iff.mp hxK
  have hl : x.left = 1 := by
    rw [δ.mem_graphSubgroup_iff.mp hxD, hr, BijectiveCocycle.map_one]
    rfl
  exact SemidirectProduct.ext hl hr

/-- The graph subgroup $D_\delta$ is disjoint from $R = \mathrm{inr}(C)$. -/
theorem disjoint_graphSubgroup_inr {B C : Type*} [AddGroup B] [Group C]
    (δ : BijectiveCocycle B C) :
    Disjoint δ.graphSubgroup SemidirectProduct.inr.range := by
  rw [Subgroup.disjoint_def]
  intro x hxD hxR
  have hl : x.left = 1 := mem_range_inr_iff.mp hxR
  have hr : x.right = 1 := by
    have h := δ.mem_graphSubgroup_iff.mp hxD
    rw [hl] at h
    exact δ.toEquiv.injective
      (by rw [BijectiveCocycle.map_one]; exact (congrArg Multiplicative.toAdd h).symm)
  exact SemidirectProduct.ext hl hr

/-- $K = \mathrm{inl}(B)$ and the graph subgroup $D_\delta$ globally factor $(B, +) \rtimes_\lambda
C$. -/
theorem isFactorization_inl_graphSubgroup {B C : Type*} [AddGroup B] [Group C]
    (δ : BijectiveCocycle B C) :
    SemidirectProduct.inl.range.IsFactorization δ.graphSubgroup := by
  rw [Subgroup.isFactorization_iff_exists_mul_eq]
  intro x
  refine ⟨SemidirectProduct.inl (x.left * (Multiplicative.ofAdd (δ.toEquiv x.right))⁻¹),
    ⟨_, rfl⟩, δ.graphHom x.right, ⟨x.right, rfl⟩, ?_⟩
  ext
  · change x.left * (Multiplicative.ofAdd (δ.toEquiv x.right))⁻¹ *
        δ.semidirectAction 1 (Multiplicative.ofAdd (δ.toEquiv x.right)) = x.left
    rw [_root_.map_one]
    exact inv_mul_cancel_right x.left _
  · change (1 : C) * x.right = x.right
    exact one_mul x.right

/-- The graph subgroup $D_\delta$ and $R = \mathrm{inr}(C)$ globally factor $(B, +) \rtimes_\lambda
C$. -/
theorem isFactorization_graphSubgroup_inr {B C : Type*} [AddGroup B] [Group C]
    (δ : BijectiveCocycle B C) :
    δ.graphSubgroup.IsFactorization SemidirectProduct.inr.range := by
  rw [Subgroup.isFactorization_iff_exists_mul_eq]
  intro x
  let c₀ : C := δ.toEquiv.symm x.left.toAdd
  refine ⟨δ.graphHom c₀, ⟨c₀, rfl⟩, SemidirectProduct.inr (c₀⁻¹ * x.right), ⟨_, rfl⟩, ?_⟩
  ext
  · change Multiplicative.ofAdd (δ.toEquiv c₀) * δ.semidirectAction c₀ 1 = x.left
    rw [_root_.map_one, mul_one, Equiv.apply_symm_apply]
    rfl
  · change c₀ * (c₀⁻¹ * x.right) = x.right
    exact mul_inv_cancel_left c₀ x.right

/-- Round-trip identity: applying `ofTrifactorization` to the graph subgroup $D_\delta$ of a
bijective $1$-cocycle $\delta$ recovers $\delta$ identically. -/
theorem ofTrifactorization_graphSubgroup {B C : Type*} [AddGroup B] [Group C]
    (δ : BijectiveCocycle B C) :
    ofTrifactorization δ.semidirectAction δ.graphSubgroup
      δ.disjoint_inl_graphSubgroup δ.disjoint_graphSubgroup_inr
      δ.isFactorization_inl_graphSubgroup δ.isFactorization_graphSubgroup_inr = δ := by
  ext c
  exact (mem_D_iff δ.semidirectAction δ.graphSubgroup
    δ.disjoint_inl_graphSubgroup δ.disjoint_graphSubgroup_inr
    δ.isFactorization_inl_graphSubgroup δ.isFactorization_graphSubgroup_inr
    (δ.toEquiv c) c).mp ⟨c, rfl⟩

end Trifactorization

end BijectiveCocycle

/-! ### 4. Opposite (Almost-Trivial) Skew Left Brace -/

/-- Type wrapper equipping an arbitrary additive group $G$ with the **opposite (almost-trivial)
skew left brace** structure in which addition is inherited from $G$ and multiplication is reversed
addition: $x \cdot y = y + x$, $1 = 0$, $x^{-1} = -x$. -/
structure OppositeSkewLeftBrace (G : Type*) where
  /-- Wrap an element of $G$ into `OppositeSkewLeftBrace` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `OppositeSkewLeftBrace` $G$. -/
  toAdd : G

namespace OppositeSkewLeftBrace

section Core

variable {G : Type*}

/-- Extensionality for `OppositeSkewLeftBrace` $G$. -/
@[ext]
theorem ext {x y : OppositeSkewLeftBrace G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (G) in
/-- Equivalence between `OppositeSkewLeftBrace` $G$ and the underlying type $G$. -/
def equiv : OppositeSkewLeftBrace G ≃ G :=
  ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional equality for `OppositeSkewLeftBrace.equiv`. -/
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : OppositeSkewLeftBrace G) : equiv G x = x.toAdd := rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- If $G$ is finite, then `OppositeSkewLeftBrace` $G$ is finite. -/
instance instFinite [Finite G] : Finite (OppositeSkewLeftBrace G) :=
  Finite.of_equiv G (equiv G).symm

/-- If $G$ carries a `Fintype` structure, then so does `OppositeSkewLeftBrace` $G$. -/
instance instFintype [Fintype G] : Fintype (OppositeSkewLeftBrace G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- If $G$ is nontrivial, then `OppositeSkewLeftBrace` $G$ is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (OppositeSkewLeftBrace G) :=
  (equiv G).symm.injective.nontrivial

/-- If $G$ has decidable equality, then so does `OppositeSkewLeftBrace` $G$. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (OppositeSkewLeftBrace G) :=
  (equiv G).decidableEq

end Core

section Algebra

variable {G : Type*} [AddGroup G]

/-- Additive group structure on `OppositeSkewLeftBrace` $G$ inherited from $G$. -/
instance instAddGroup : AddGroup (OppositeSkewLeftBrace G) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)

/-- Multiplicative group structure on `OppositeSkewLeftBrace` $G$ with reversed addition
$x \cdot y = y + x$, $1 = 0$, $x^{-1} = -x$. -/
instance instGroup : Group (OppositeSkewLeftBrace G) where
  one := ofAdd 0
  mul x y := ofAdd (y.toAdd + x.toAdd)
  inv x := ofAdd (-x.toAdd)
  mul_assoc x y z := ext (add_assoc z.toAdd y.toAdd x.toAdd).symm
  one_mul x := ext (add_zero x.toAdd)
  mul_one x := ext (zero_add x.toAdd)
  inv_mul_cancel x := ext (add_neg_cancel x.toAdd)

@[simp, grind =]
theorem toAdd_zero : (0 : OppositeSkewLeftBrace G).toAdd = 0 := rfl

@[grind =]
theorem toAdd_one : (1 : OppositeSkewLeftBrace G).toAdd = 0 := rfl

@[simp, grind =]
theorem toAdd_add (x y : OppositeSkewLeftBrace G) : (x + y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =]
theorem toAdd_neg (x : OppositeSkewLeftBrace G) : (-x).toAdd = -x.toAdd := rfl

@[simp, grind =]
theorem toAdd_sub (x y : OppositeSkewLeftBrace G) : (x - y).toAdd = x.toAdd - y.toAdd := rfl

@[simp, grind =]
theorem toAdd_mul (x y : OppositeSkewLeftBrace G) : (x * y).toAdd = y.toAdd + x.toAdd := rfl

@[simp, grind =]
theorem toAdd_inv (x : OppositeSkewLeftBrace G) : x⁻¹.toAdd = -x.toAdd := rfl

variable (G) in
/-- Canonical additive group isomorphism `OppositeSkewLeftBrace G ≃+ G`. -/
def addEquiv : OppositeSkewLeftBrace G ≃+ G where
  toEquiv := equiv G
  map_add' _ _ := rfl

variable (G) in
/-- Definitional equality for `OppositeSkewLeftBrace.addEquiv`. -/
theorem addEquiv_def : addEquiv G = { toEquiv := equiv G, map_add' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem addEquiv_apply (x : OppositeSkewLeftBrace G) : addEquiv G x = x.toAdd := rfl

@[simp, grind =]
theorem addEquiv_symm_apply (g : G) : (addEquiv G).symm g = ofAdd g := rfl

/-- Any additive group $G$ becomes a skew left brace under opposite multiplication
$x \cdot y = y + x$. -/
instance instSkewLeftBrace : SkewLeftBrace (OppositeSkewLeftBrace G) where
  mul_add a b c := ext (by
    simp only [toAdd_mul, toAdd_add, toAdd_sub, add_sub_cancel_right, add_assoc])

/-- In `OppositeSkewLeftBrace` $G$, the $\lambda$-action is additive conjugation by $-a$:
$(\lambda_a(b)).\mathrm{toAdd} = -a.\mathrm{toAdd} + b.\mathrm{toAdd} + a.\mathrm{toAdd}$. -/
@[grind =]
theorem lambdaFun_toAdd (a b : OppositeSkewLeftBrace G) :
    (lambdaFun a b).toAdd = -a.toAdd + b.toAdd + a.toAdd := by
  rw [lambdaFun_apply, toAdd_add, toAdd_neg, toAdd_mul, add_assoc]

/-- In `OppositeSkewLeftBrace` $G$, the star product is the additive commutator with $-a$:
$(a \ast b).\mathrm{toAdd} = -a.\mathrm{toAdd} + b.\mathrm{toAdd} + a.\mathrm{toAdd} -
b.\mathrm{toAdd}$. -/
@[grind =]
theorem star_toAdd (a b : OppositeSkewLeftBrace G) :
    (star a b).toAdd = -a.toAdd + b.toAdd + a.toAdd - b.toAdd := by
  rw [star_eq_lambdaFun_sub, toAdd_sub, lambdaFun_toAdd]

/-- `OppositeSkewLeftBrace` $G$ is trivial if and only if $(G, +)$ is abelian. -/
theorem isTrivial_iff_add_comm :
    IsTrivial (OppositeSkewLeftBrace G) ↔ ∀ x y : G, x + y = y + x := by
  rw [isTrivial_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ext (h y.toAdd x.toAdd)⟩
  have hxy := congrArg toAdd (h (ofAdd y) (ofAdd x))
  simpa only [toAdd_mul, toAdd_add] using hxy

/-- Every additive subgroup $H \le (G, +)$ is a subbrace of `OppositeSkewLeftBrace` $G$. -/
def subbraceOfAddSubgroup (H : AddSubgroup G) :
    Subbrace (OppositeSkewLeftBrace G) where
  carrier := {x : OppositeSkewLeftBrace G | x.toAdd ∈ H}
  zero_mem' := H.zero_mem
  add_mem' hx hy := H.add_mem hx hy
  neg_mem' hx := H.neg_mem hx
  mul_mem' hx hy := H.add_mem hy hx
  inv_mem' hx := H.neg_mem hx

@[simp, grind =]
theorem mem_subbraceOfAddSubgroup (H : AddSubgroup G) {x : OppositeSkewLeftBrace G} :
    x ∈ subbraceOfAddSubgroup H ↔ x.toAdd ∈ H :=
  Iff.rfl

/-- In `OppositeSkewLeftBrace` $G$, a subbrace $S$ is a left ideal if and only if $S_+$ is normal
in $(G, +)$. -/
theorem isLeftIdeal_iff_addNormal (S : Subbrace (OppositeSkewLeftBrace G)) :
    S.IsLeftIdeal ↔ S.toAddSubgroup.Normal := by
  rw [Subbrace.isLeftIdeal_iff]
  constructor
  · intro hL
    refine ⟨fun n hn g ↦ ?_⟩
    have hconj : g + n + -g = lambdaFun (-g) n :=
      ext (by rw [lambdaFun_toAdd, toAdd_add, toAdd_add, toAdd_neg, neg_neg])
    exact hconj ▸ hL (-g) n hn
  · intro hN a x hx
    have hlam : lambdaFun a x = (-a) + x + -(-a) :=
      ext (by rw [lambdaFun_toAdd, toAdd_add, toAdd_add, toAdd_neg, neg_neg])
    exact hlam ▸ hN.conj_mem x hx (-a)

/-- In `OppositeSkewLeftBrace` $G$, a subbrace $S$ is a strong left ideal if and only if $S_+$ is
normal in $(G, +)$. -/
theorem isStrongLeftIdeal_iff_addNormal (S : Subbrace (OppositeSkewLeftBrace G)) :
    S.IsStrongLeftIdeal ↔ S.toAddSubgroup.Normal := by
  rw [Subbrace.isStrongLeftIdeal_iff, isLeftIdeal_iff_addNormal, and_self]

/-- In `OppositeSkewLeftBrace` $G$, a subbrace $S$ is an ideal if and only if $S_+$ is normal in
$(G, +)$ (so left ideals, strong left ideals, and ideals all coincide). -/
theorem isIdeal_iff_addNormal (S : Subbrace (OppositeSkewLeftBrace G)) :
    S.IsIdeal ↔ S.toAddSubgroup.Normal := by
  rw [Subbrace.isIdeal_iff, isStrongLeftIdeal_iff_addNormal]
  refine ⟨fun h ↦ h.1, fun hN ↦ ⟨hN, ⟨fun n hn g ↦ ?_⟩⟩⟩
  have hconj : g * n * g⁻¹ = (-g) + n + -(-g) :=
    ext (by
      rw [toAdd_mul, toAdd_mul, toAdd_inv, toAdd_add, toAdd_add, toAdd_neg, neg_neg, add_assoc])
  exact hconj ▸ hN.conj_mem n hn (-g)

end Algebra

end OppositeSkewLeftBrace

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

/-- Concrete nontrivial bijective $1$-cocycle from `(ZMod4LeftBrace, ·)` to `(ZMod 4, +)` with
action $\lambda_c(b) = (1 + 2c) b$ and underlying bijection `ZMod4LeftBrace.equiv`. -/
def zmod4BijectiveCocycle : BijectiveCocycle (ZMod 4) ZMod4LeftBrace where
  action :=
    { toFun := fun c ↦ Multiplicative.ofAdd
        { toFun := fun b ↦ (1 + 2 * c.val) * b
          invFun := fun b ↦ (1 + 2 * c.val) * b
          left_inv := fun b ↦ by revert c b; decide
          right_inv := fun b ↦ by revert c b; decide
          map_add' := fun x y ↦ _root_.mul_add _ x y }
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext b
        revert b
        decide
      map_mul' := fun c d ↦ by
        apply Multiplicative.toAdd.injective
        ext b
        revert c d b
        decide }
  toEquiv := ZMod4LeftBrace.equiv
  map_mul' _ _ := rfl

@[simp, grind =]
theorem zmod4BijectiveCocycle_toEquiv_apply (c : ZMod4LeftBrace) :
    zmod4BijectiveCocycle.toEquiv c = c.val :=
  rfl

@[simp, grind =]
theorem zmod4BijectiveCocycle_action_apply (c : ZMod4LeftBrace) (b : ZMod 4) :
    (zmod4BijectiveCocycle.action c).toAdd b = (1 + 2 * c.val) * b :=
  rfl

/-- Concrete nontrivial witness for `BijectiveCocycle`, `CocycleBrace`, and
`BijectiveCocycle.ofTrifactorizationCard`: `CocycleBrace zmod4BijectiveCocycle` is a nontrivial,
non-trivial left brace of order $4$ isomorphic to `ZMod4LeftBrace`, and its graph subgroup
reconstructs `zmod4BijectiveCocycle` via `ofTrifactorizationCard`. -/
theorem zmod4BijectiveCocycle_witness :
    Nontrivial (CocycleBrace zmod4BijectiveCocycle) ∧
      ¬ IsTrivial (CocycleBrace zmod4BijectiveCocycle) ∧
      Nonempty (SkewLeftBraceEquiv (CocycleBrace zmod4BijectiveCocycle) ZMod4LeftBrace) ∧
      (∃ (hBC : Nat.card (ZMod 4) = Nat.card ZMod4LeftBrace)
          (hDC : Nat.card zmod4BijectiveCocycle.graphSubgroup = Nat.card ZMod4LeftBrace),
        BijectiveCocycle.ofTrifactorizationCard
          zmod4BijectiveCocycle.semidirectAction
          zmod4BijectiveCocycle.graphSubgroup
          hBC hDC
          zmod4BijectiveCocycle.disjoint_inl_graphSubgroup
          zmod4BijectiveCocycle.disjoint_graphSubgroup_inr = zmod4BijectiveCocycle) := by
  refine ⟨⟨CocycleBrace.ofAdd 0, CocycleBrace.ofAdd 1, by decide⟩, ?_,
    ⟨{ toAddEquiv := ⟨⟨fun a ↦ ZMod4LeftBrace.mk a.toAdd, fun x ↦ CocycleBrace.ofAdd x.val,
         fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
       map_mul' := fun a b ↦ ZMod4LeftBrace.ext (by
         change (a * b).toAdd = a.toAdd + (1 + 2 * a.toAdd) * b.toAdd
         rw [CocycleBrace.toAdd_mul_eq_add_action, zmod4BijectiveCocycle_action_apply]
         rfl) }⟩, ?_⟩
  · intro htriv
    have h1 := congrArg CocycleBrace.toAdd
      (htriv (CocycleBrace.ofAdd (1 : ZMod 4)) (CocycleBrace.ofAdd (1 : ZMod 4)))
    have hcalc : (1 : ZMod 4) + (1 + 2 * 1) * 1 = 1 + 1 := by
      rw [CocycleBrace.toAdd_mul_eq_add_action, CocycleBrace.toAdd_add,
        zmod4BijectiveCocycle_action_apply] at h1
      exact h1
    revert hcalc
    decide
  · have hBC : Nat.card (ZMod 4) = Nat.card ZMod4LeftBrace :=
      Nat.card_congr ZMod4LeftBrace.equiv.symm
    have hDC : Nat.card zmod4BijectiveCocycle.graphSubgroup = Nat.card ZMod4LeftBrace :=
      Nat.card_congr (Equiv.ofBijective zmod4BijectiveCocycle.graphHom.rangeRestrict
        ⟨fun _ _ h ↦ zmod4BijectiveCocycle.graphHom_injective (congrArg Subtype.val h),
          zmod4BijectiveCocycle.graphHom.rangeRestrict_surjective⟩).symm
    refine ⟨hBC, hDC, ?_⟩
    ext c
    exact (BijectiveCocycle.ofTrifactorizationCard_mem_D_iff _ _ hBC hDC _ _
      (zmod4BijectiveCocycle.toEquiv c) c).mp ⟨c, rfl⟩

/-- Concrete nontrivial witness for `OppositeSkewLeftBrace`: the opposite skew left brace on
`Additive (Equiv.Perm (Fin 3))` is nontrivial and not trivial. -/
theorem oppositeSkewLeftBrace_sym3_witness :
    Nontrivial (OppositeSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) ∧
      ¬ IsTrivial (OppositeSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) := by
  refine ⟨inferInstance, ?_⟩
  rw [OppositeSkewLeftBrace.isTrivial_iff_add_comm]
  intro hcomm
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h := Additive.ofMul.injective (hcomm (Additive.ofMul s1) (Additive.ofMul s2))
  have h0 : (s1 * s2) 0 = (s2 * s1) 0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  revert h0
  decide

end SkewLeftBrace
