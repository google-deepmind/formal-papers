module

public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Segal's Category $\Gamma^{\mathrm{op}}$, $\mathbb{S}$-Modules, and Partial Sums

This module develops Segal's skeletal category $\Gamma^{\mathrm{op}}$ of finite pointed sets
$k_+ = \{0, \dots, k\}$ (pointed at $0$), its canonical pointed morphisms and symmetric monoidal
smash product, the category of $\mathbb{S}$-modules (reduced covariant functors
$\Gamma^{\mathrm{op}} \to \mathsf{Set}_*$), sub-$\mathbb{S}$-modules, the sphere $\mathbb{S}$-module
$\mathbb{S}$ with its pointed Yoneda bijection, and partial addition via coordinate projections and
fold maps.

## Main declarations

- `SegalGammaOp`, `SegalGammaOp.toPointedFunctor`, `SegalGammaOp.foldMap`,
  `SegalGammaOp.coordProj`, `SegalGammaOp.coordIncl`, `SegalGammaOp.smash`,
  `SegalGammaOp.smashMap`: Segal's category $\Gamma^{\mathrm{op}}$, full and faithful embedding into
  `Pointed`, fold and coordinate maps, and smash product with coherence isomorphisms.
- `SModule`, `SModule.Hom`, `SModule.prod`, `SubSModule`, `SModule.Hom.ker`,
  `SModule.Hom.range`: reduced pointed $\Gamma^{\mathrm{op}}$-sets ($\mathbb{S}$-modules),
  morphisms, products, sub-$\mathbb{S}$-modules, kernels, and images.
- `sphereSModule`, `sphereYonedaEquiv`, `SModule.IsPartialSum`: the sphere $\mathbb{S}$-module
  $\mathbb{S}(k_+) = k_+$, the pointed Yoneda bijection $\mathrm{Hom}_{\mathbb{S}}(\mathbb{S}, M)
  \simeq M(1_+)$, and the partial sum relation.
-/

@[expose] public section

open CategoryTheory

/-- Objects of Segal's skeletal category $\Gamma^{\mathrm{op}}$ of finite pointed sets
$k_+ = \{0, \dots, k\}$ pointed at $0$. -/
@[ext] structure SegalGammaOp : Type where
  /-- Number of non-basepoint elements of $k_+$. -/
  arity : ℕ

namespace SegalGammaOp

/-- Decidable equality on objects of $\Gamma^{\mathrm{op}}$, induced by equality of arities. -/
instance instDecidableEq : DecidableEq SegalGammaOp
  | ⟨k⟩, ⟨ℓ⟩ => decidable_of_iff (k = ℓ) ⟨congrArg mk, congrArg arity⟩

/-- Morphisms $k_+ \longrightarrow \ell_+$ in $\Gamma^{\mathrm{op}}$, realized as pointed maps
$\mathrm{Fin}(k + 1) \to \mathrm{Fin}(\ell + 1)$ sending $0 \mapsto 0$. -/
@[ext] structure Hom (X Y : SegalGammaOp) : Type where
  /-- Underlying map $\mathrm{Fin}(X.\mathrm{arity} + 1) \to \mathrm{Fin}(Y.\mathrm{arity} + 1)$. -/
  toFun : Fin (X.arity + 1) → Fin (Y.arity + 1)
  /-- Preservation of the distinguished basepoint $0$. -/
  map_zero' : toFun 0 = 0

/-- Category structure on $\Gamma^{\mathrm{op}}$ under function composition of pointed maps. -/
instance instSmallCategory : SmallCategory SegalGammaOp where
  Hom := Hom; id _ := ⟨_root_.id, rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by simp [f.map_zero', g.map_zero']⟩

/-- Morphisms $X \longrightarrow Y$ in $\Gamma^{\mathrm{op}}$ coerce to pointed maps. -/
instance instFunLikeHom {X Y : SegalGammaOp} :
    FunLike (X ⟶ Y) (Fin (X.arity + 1)) (Fin (Y.arity + 1)) where
  coe f := f.toFun; coe_injective _ _ h := Hom.ext h

/-- Construct a morphism in $\Gamma^{\mathrm{op}}$ from a basepoint-preserving map. -/
def homMk {X Y : SegalGammaOp} (f : Fin (X.arity + 1) → Fin (Y.arity + 1)) (hf : f 0 = 0) : X ⟶ Y :=
  ⟨f, hf⟩

/-- Extensionality for morphisms in $\Gamma^{\mathrm{op}}$ by pointwise evaluation. -/
@[ext] lemma hom_ext {X Y : SegalGammaOp} {f g : X ⟶ Y} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `SegalGammaOp.homMk` at an element of $X$. -/
@[simp, grind =] lemma homMk_apply {X Y : SegalGammaOp} (f : Fin (X.arity + 1) → Fin (Y.arity + 1))
    (hf : f 0 = 0) (i : Fin (X.arity + 1)) : homMk f hf i = f i := rfl

/-- Every morphism in $\Gamma^{\mathrm{op}}$ preserves the basepoint $0$. -/
@[simp, grind =] lemma map_zero {X Y : SegalGammaOp} (f : X ⟶ Y) : f 0 = 0 := f.map_zero'

/-- Pointwise evaluation of the identity morphism in $\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma id_apply (X : SegalGammaOp) (i : Fin (X.arity + 1)) :
    (𝟙 X : X ⟶ X) i = i := rfl

/-- Pointwise evaluation of a composite morphism in $\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma comp_apply {X Y Z : SegalGammaOp} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Fin (X.arity + 1)) : (f ≫ g) i = g (f i) := rfl

/-- Construct an isomorphism in $\Gamma^{\mathrm{op}}$ from a bijection on non-basepoint
coordinates $\mathrm{Fin}\;X.\mathrm{arity} \simeq \mathrm{Fin}\;Y.\mathrm{arity}$. -/
def isoOfNonzeroEquiv {X Y : SegalGammaOp} (e : Fin X.arity ≃ Fin Y.arity) : X ≅ Y where
  hom := homMk (Fin.cases 0 fun i ↦ (e i).succ) Fin.cases_zero
  inv := homMk (Fin.cases 0 fun j ↦ (e.symm j).succ) Fin.cases_zero
  hom_inv_id := hom_ext (Fin.cases rfl fun _ ↦ by simp)
  inv_hom_id := hom_ext (Fin.cases rfl fun _ ↦ by simp)

/-- Forward action of `SegalGammaOp.isoOfNonzeroEquiv` on non-basepoint elements. -/
@[simp, grind =] lemma isoOfNonzeroEquiv_hom_succ {X Y : SegalGammaOp}
    (e : Fin X.arity ≃ Fin Y.arity) (i : Fin X.arity) :
    (isoOfNonzeroEquiv e).hom i.succ = (e i).succ := rfl

/-- Inverse action of `SegalGammaOp.isoOfNonzeroEquiv` on non-basepoint elements. -/
@[simp, grind =] lemma isoOfNonzeroEquiv_inv_succ {X Y : SegalGammaOp}
    (e : Fin X.arity ≃ Fin Y.arity) (j : Fin Y.arity) :
    (isoOfNonzeroEquiv e).inv j.succ = (e.symm j).succ := rfl

/-- Constant basepoint morphism $X \longrightarrow Y$ in $\Gamma^{\mathrm{op}}$. -/
def zeroHom (X Y : SegalGammaOp) : X ⟶ Y := homMk (fun _ ↦ 0) rfl

/-- Definitional unfolding of `SegalGammaOp.zeroHom`. -/
lemma zeroHom_def (X Y : SegalGammaOp) : zeroHom X Y = homMk (fun _ ↦ 0) rfl := rfl

/-- `SegalGammaOp.zeroHom` sends every element to $0$. -/
@[simp, grind =] lemma zeroHom_apply (X Y : SegalGammaOp) (i : Fin (X.arity + 1)) :
    zeroHom X Y i = 0 := rfl

/-- Postcomposing with `SegalGammaOp.zeroHom` yields `SegalGammaOp.zeroHom`. -/
@[simp, grind =] lemma comp_zeroHom {X Y Z : SegalGammaOp} (f : X ⟶ Y) :
    f ≫ zeroHom Y Z = zeroHom X Z := hom_ext fun _ ↦ rfl

/-- Precomposing with `SegalGammaOp.zeroHom` yields `SegalGammaOp.zeroHom`. -/
@[simp, grind =] lemma zeroHom_comp {X Y Z : SegalGammaOp} (f : Y ⟶ Z) :
    zeroHom X Y ≫ f = zeroHom X Z := hom_ext fun _ ↦ map_zero f

/-- Any morphism out of an object of arity $0$ equals `SegalGammaOp.zeroHom`. -/
lemma eq_zeroHom_of_arity_left {X Y : SegalGammaOp} (hX : X.arity = 0) (f : X ⟶ Y) :
    f = zeroHom X Y :=
  hom_ext fun i ↦ by rw [show i = 0 from Fin.ext (by omega)]; exact map_zero f

/-- Any morphism into an object of arity $0$ equals `SegalGammaOp.zeroHom`. -/
lemma eq_zeroHom_of_arity_right {X Y : SegalGammaOp} (hY : Y.arity = 0) (f : X ⟶ Y) :
    f = zeroHom X Y := hom_ext fun i ↦ Fin.ext (by have := (f i).isLt; omega)

/-- The object $0_+ = \{0\}$ is a zero object in $\Gamma^{\mathrm{op}}$. -/
theorem isZero_mk_zero : Limits.IsZero (mk 0) :=
  ⟨fun Y ↦ ⟨⟨⟨zeroHom (mk 0) Y⟩, eq_zeroHom_of_arity_left rfl⟩⟩,
   fun X ↦ ⟨⟨⟨zeroHom X (mk 0)⟩, eq_zeroHom_of_arity_right rfl⟩⟩⟩

/-- Segal's category $\Gamma^{\mathrm{op}}$ has a zero object given by $0_+$. -/
instance instHasZeroObject : Limits.HasZeroObject SegalGammaOp := ⟨⟨mk 0, isZero_mk_zero⟩⟩

/-- Underlying pointed set $\mathrm{Fin}(X.\mathrm{arity} + 1)$ pointed at $0$. -/
def toPointed (X : SegalGammaOp) : Pointed.{0} := Pointed.of (0 : Fin (X.arity + 1))

/-- Canonical embedding functor $\Gamma^{\mathrm{op}} \hookrightarrow \mathsf{Set}_*$. -/
def toPointedFunctor : SegalGammaOp ⥤ Pointed.{0} where obj := toPointed; map f := ⟨f, map_zero f⟩

/-- Bijection between morphisms in $\Gamma^{\mathrm{op}}$ and morphisms of pointed types. -/
def toPointedHomEquiv (X Y : SegalGammaOp) : (X ⟶ Y) ≃ (X.toPointed ⟶ Y.toPointed) :=
  ⟨fun f ↦ ⟨f, map_zero f⟩, fun g ↦ homMk g.toFun g.map_point,
   fun _ ↦ hom_ext fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying function of `SegalGammaOp.toPointedHomEquiv`. -/
@[simp] lemma toPointedHomEquiv_apply {X Y : SegalGammaOp} (f : X ⟶ Y) :
    (toPointedHomEquiv X Y f).toFun = f := rfl

/-- Pointwise evaluation of the inverse of `SegalGammaOp.toPointedHomEquiv`. -/
@[simp] lemma toPointedHomEquiv_symm_apply {X Y : SegalGammaOp} (g : X.toPointed ⟶ Y.toPointed)
    (i : Fin (X.arity + 1)) : (toPointedHomEquiv X Y).symm g i = g.toFun i := rfl

/-- The canonical functor $\Gamma^{\mathrm{op}} \to \mathsf{Set}_*$ is full and faithful. -/
def fullyFaithfulToPointedFunctor : toPointedFunctor.FullyFaithful where
  preimage g := homMk g.toFun g.map_point

/-- Explicit pointed equivalence between $(F, x_0)$ equipped with
$\{x \in F \mid x \neq x_0\} \simeq \mathrm{Fin}\;k$ and $\mathrm{Fin}(k + 1)$ pointed at $0$. -/
noncomputable def pointedEquivFinSucc {F : Type*} (x₀ : F) {k : ℕ}
    (e : {x : F // x ≠ x₀} ≃ Fin k) : F ≃ Fin (k + 1) where
  toFun x := by classical exact if hx : x = x₀ then 0 else (e ⟨x, hx⟩).succ
  invFun i := Fin.cases x₀ (fun j ↦ (e.symm j).val) i
  left_inv x := by classical by_cases hx : x = x₀ <;> simp [hx]
  right_inv i := by classical refine Fin.cases (by simp) (fun j ↦ by simp [(e.symm j).property]) i

/-- `SegalGammaOp.pointedEquivFinSucc` maps the distinguished basepoint $x_0$ to $0$. -/
@[simp] lemma pointedEquivFinSucc_basepoint {F : Type*} (x₀ : F) {k : ℕ}
    (e : {x : F // x ≠ x₀} ≃ Fin k) : pointedEquivFinSucc x₀ e x₀ = 0 := by
  dsimp only [pointedEquivFinSucc]; simp

/-- `SegalGammaOp.pointedEquivFinSucc` maps any $x \neq x_0$ via $e$ to a successor index. -/
@[simp] lemma pointedEquivFinSucc_of_ne {F : Type*} (x₀ : F) {k : ℕ}
    (e : {x : F // x ≠ x₀} ≃ Fin k) {x : F} (hx : x ≠ x₀) :
    pointedEquivFinSucc x₀ e x = (e ⟨x, hx⟩).succ := by
  dsimp only [pointedEquivFinSucc]; simp [hx]

/-- Inverse of `SegalGammaOp.pointedEquivFinSucc` sends $0$ to the basepoint $x_0$. -/
@[simp] lemma pointedEquivFinSucc_symm_zero {F : Type*} (x₀ : F) {k : ℕ}
    (e : {x : F // x ≠ x₀} ≃ Fin k) : (pointedEquivFinSucc x₀ e).symm 0 = x₀ := rfl

/-- Inverse of `SegalGammaOp.pointedEquivFinSucc` on non-basepoint indices. -/
@[simp] lemma pointedEquivFinSucc_symm_succ {F : Type*} (x₀ : F) {k : ℕ}
    (e : {x : F // x ≠ x₀} ≃ Fin k) (j : Fin k) :
    (pointedEquivFinSucc x₀ e).symm j.succ = (e.symm j).val := rfl

/-- Pointed element-selection morphism $1_+ \longrightarrow k_+$ sending $0 \mapsto 0$ and
$1 \mapsto i$ for $i \in k_+$. -/
def elemMap {k : ℕ} (i : Fin (k + 1)) : mk 1 ⟶ mk k := homMk (Fin.cases 0 fun _ ↦ i) Fin.cases_zero

/-- Definitional unfolding of `SegalGammaOp.elemMap`. -/
lemma elemMap_def {k : ℕ} (i : Fin (k + 1)) :
    elemMap i = homMk (Fin.cases 0 fun _ ↦ i) Fin.cases_zero := rfl

/-- `SegalGammaOp.elemMap` evaluates to $i$ at $1 \in 1_+$. -/
@[simp, grind =] lemma elemMap_one {k : ℕ} (i : Fin (k + 1)) : elemMap i 1 = i := rfl

/-- `SegalGammaOp.elemMap` evaluates to $i$ at any non-basepoint element of $1_+$. -/
@[simp, grind =] lemma elemMap_succ {k : ℕ} (i : Fin (k + 1)) (j : Fin 1) :
    elemMap i j.succ = i := rfl

/-- Selecting the basepoint $0$ yields the zero morphism $1_+ \longrightarrow k_+$. -/
@[simp, grind =] lemma elemMap_zero_eq_zeroHom (k : ℕ) :
    elemMap (0 : Fin (k + 1)) = zeroHom (mk 1) (mk k) := hom_ext (Fin.cases rfl fun _ ↦ rfl)

/-- Selecting $1 \in 1_+$ yields the identity morphism on $1_+$. -/
@[simp, grind =] lemma elemMap_one_eq_id : elemMap (1 : Fin 2) = 𝟙 (mk 1) :=
  hom_ext (Fin.cases rfl fun j ↦ by rw [Subsingleton.elim j 0]; rfl)

/-- Postcomposing `SegalGammaOp.elemMap` at $i$ with $f$ yields `SegalGammaOp.elemMap` at $f(i)$. -/
@[simp, grind =] lemma elemMap_comp {k ℓ : ℕ} (i : Fin (k + 1)) (f : mk k ⟶ mk ℓ) :
    elemMap i ≫ f = elemMap (f i) := hom_ext (Fin.cases (map_zero f) fun _ ↦ rfl)

/-- Pointed evaluation bijection $\mathrm{Hom}_{\Gamma^{\mathrm{op}}}(1_+, k_+) \simeq k_+$. -/
@[simps] def elemMapEquiv (k : ℕ) : (mk 1 ⟶ mk k) ≃ Fin (k + 1) :=
  ⟨fun f ↦ f 1, elemMap,
   fun f ↦ hom_ext (Fin.cases (map_zero f).symm fun j ↦ by rw [Subsingleton.elim j 0]; rfl),
   fun _ ↦ rfl⟩

/-- `SegalGammaOp.elemMapEquiv` maps the zero morphism $1_+ \longrightarrow k_+$ to $0$. -/
@[grind =] theorem elemMapEquiv_zeroHom (k : ℕ) :
    elemMapEquiv k (zeroHom (mk 1) (mk k)) = 0 := rfl

/-- Fold (sum) morphism $\Sigma_k : k_+ \longrightarrow 1_+$ in $\Gamma^{\mathrm{op}}$ sending
$0 \mapsto 0$ and $j \mapsto 1$ for $j \neq 0$. -/
def foldMap (k : ℕ) : mk k ⟶ mk 1 := homMk (Fin.cases 0 fun _ ↦ 1) Fin.cases_zero

/-- Definitional unfolding of `SegalGammaOp.foldMap`. -/
lemma foldMap_def (k : ℕ) : foldMap k = homMk (Fin.cases 0 fun _ ↦ 1) Fin.cases_zero := rfl

/-- `SegalGammaOp.foldMap` sends every non-basepoint element to $1$. -/
@[simp, grind =] lemma foldMap_succ (k : ℕ) (j : Fin k) : foldMap k j.succ = 1 := rfl

/-- The fold morphism at arity $0$ is the zero morphism $0_+ \longrightarrow 1_+$. -/
@[simp, grind =] lemma foldMap_zero : foldMap 0 = zeroHom (mk 0) (mk 1) :=
  eq_zeroHom_of_arity_left rfl _

/-- The fold morphism at arity $1$ is the identity on $1_+$. -/
@[simp, grind =] lemma foldMap_one : foldMap 1 = 𝟙 (mk 1) :=
  hom_ext (Fin.cases rfl fun j ↦ by rw [Subsingleton.elim j 0]; rfl)

/-- The $j$-th Segal coordinate projection $\pi_j : k_+ \longrightarrow 1_+$ sending
$j + 1 \mapsto 1$ and every $i \neq j + 1$ to $0$. -/
def coordProj (k : ℕ) (j : Fin k) : mk k ⟶ mk 1 :=
  homMk (Fin.cases 0 fun i ↦ if i = j then 1 else 0) Fin.cases_zero

/-- Definitional unfolding of `SegalGammaOp.coordProj`. -/
lemma coordProj_def (k : ℕ) (j : Fin k) :
    coordProj k j = homMk (Fin.cases 0 fun i ↦ if i = j then 1 else 0) Fin.cases_zero := rfl

/-- `SegalGammaOp.coordProj` sends its own non-basepoint coordinate $j + 1$ to $1$. -/
@[simp, grind =] lemma coordProj_succ_same (k : ℕ) (j : Fin k) : coordProj k j j.succ = 1 := by
  simp [coordProj_def]

/-- `SegalGammaOp.coordProj` sends any other non-basepoint coordinate $j' + 1$ ($j' \neq j$) to
$0$. -/
@[simp, grind =] lemma coordProj_succ_of_ne {k : ℕ} {j j' : Fin k} (h : j' ≠ j) :
    coordProj k j j'.succ = 0 := by simp [coordProj_def, h]

/-- The unique coordinate projection at arity $1$ is the identity on $1_+$. -/
@[simp, grind =] lemma coordProj_one : coordProj 1 0 = 𝟙 (mk 1) :=
  hom_ext (Fin.cases rfl fun j ↦ by rw [Subsingleton.elim j 0]; rfl)

/-- The $j$-th coordinate inclusion $\iota_j : 1_+ \longrightarrow k_+$ sending $0 \mapsto 0$ and
$1 \mapsto j + 1$. -/
def coordIncl (k : ℕ) (j : Fin k) : mk 1 ⟶ mk k := elemMap j.succ

/-- Definitional unfolding of `SegalGammaOp.coordIncl`. -/
lemma coordIncl_def (k : ℕ) (j : Fin k) : coordIncl k j = elemMap j.succ := rfl

/-- Identification of `SegalGammaOp.coordIncl` with `SegalGammaOp.elemMap` at $j + 1$. -/
theorem coordIncl_eq_elemMap (k : ℕ) (j : Fin k) : coordIncl k j = elemMap j.succ := rfl

/-- `SegalGammaOp.coordIncl` evaluates to $j + 1$ at $1 \in 1_+$. -/
@[simp, grind =] lemma coordIncl_one_apply (k : ℕ) (j : Fin k) : coordIncl k j 1 = j.succ := rfl

/-- The unique coordinate inclusion at arity $1$ is the identity on $1_+$. -/
@[simp, grind =] lemma coordIncl_one_zero : coordIncl 1 0 = 𝟙 (mk 1) := elemMap_one_eq_id

/-- Composing the $j$-th coordinate inclusion with the $j$-th coordinate projection is the
identity. -/
@[simp, grind =] lemma coordIncl_comp_coordProj_same (k : ℕ) (j : Fin k) :
    coordIncl k j ≫ coordProj k j = 𝟙 (mk 1) := by
  rw [coordIncl_def, elemMap_comp, coordProj_succ_same, elemMap_one_eq_id]

/-- Composing distinct coordinate inclusions and projections yields the zero morphism. -/
@[simp, grind =] lemma coordIncl_comp_coordProj_of_ne {k : ℕ} {j j' : Fin k} (h : j ≠ j') :
    coordIncl k j ≫ coordProj k j' = zeroHom (mk 1) (mk 1) := by
  rw [coordIncl_def, elemMap_comp, coordProj_succ_of_ne h, elemMap_zero_eq_zeroHom]

/-- Kronecker-delta composition formula for `SegalGammaOp.coordIncl` and
`SegalGammaOp.coordProj`. -/
theorem coordIncl_comp_coordProj (k : ℕ) (j j' : Fin k) :
    coordIncl k j ≫ coordProj k j' = if j = j' then 𝟙 (mk 1) else zeroHom (mk 1) (mk 1) := by
  split_ifs with h; · (subst h; exact coordIncl_comp_coordProj_same k j)
  exact coordIncl_comp_coordProj_of_ne h

/-- Composing any coordinate inclusion with `SegalGammaOp.foldMap` yields the identity on $1_+$. -/
@[simp, grind =] lemma coordIncl_comp_foldMap (k : ℕ) (j : Fin k) :
    coordIncl k j ≫ foldMap k = 𝟙 (mk 1) := by
  rw [coordIncl_def, elemMap_comp, foldMap_succ, elemMap_one_eq_id]

/-- Smash product $X \wedge Y = (X.\mathrm{arity} \cdot Y.\mathrm{arity})_+$ on objects. -/
abbrev smash (X Y : SegalGammaOp) : SegalGammaOp := mk (X.arity * Y.arity)

/-- Non-basepoint coordinate embedding
$(i, j) \mapsto \mathrm{succ}(\mathrm{finProdFinEquiv}(i, j))$ into $(k \cdot \ell)_+$. -/
def smashPair {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) : Fin (k * ℓ + 1) := (finProdFinEquiv (i, j)).succ

/-- Definitional unfolding of `SegalGammaOp.smashPair`. -/
lemma smashPair_def {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    smashPair i j = (finProdFinEquiv (i, j)).succ := rfl

/-- Every element of the form `SegalGammaOp.smashPair` is distinct from the basepoint $0$. -/
@[simp] lemma smashPair_ne_zero {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) : smashPair i j ≠ 0 :=
  Fin.succ_ne_zero _

/-- Injectivity of `SegalGammaOp.smashPair` on $\mathrm{Fin}\;k \times \mathrm{Fin}\;\ell$. -/
theorem smashPair_injective {k ℓ : ℕ} :
    Function.Injective (fun p : Fin k × Fin ℓ ↦ smashPair p.1 p.2) :=
  fun _ _ h ↦ finProdFinEquiv.injective (Fin.succ_inj.mp h)

/-- Equality criterion for `SegalGammaOp.smashPair` by components. -/
@[simp, grind =] lemma smashPair_inj {k ℓ : ℕ} {i₁ i₂ : Fin k} {j₁ j₂ : Fin ℓ} :
    smashPair i₁ j₁ = smashPair i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by simp [smashPair_def, Fin.succ_inj]

/-- Every element of $(k \cdot \ell)_+$ is either $0$ or `SegalGammaOp.smashPair` of a pair. -/
lemma eq_zero_or_exists_smashPair {k ℓ : ℕ} (z : Fin (k * ℓ + 1)) :
    z = 0 ∨ ∃ (i : Fin k) (j : Fin ℓ), z = smashPair i j :=
  Fin.cases (Or.inl rfl) (fun p ↦ Or.inr ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2,
    congrArg Fin.succ (finProdFinEquiv.apply_symm_apply p).symm⟩) z

private lemma hom_ext_smashPair {X Y Z : SegalGammaOp} {f g : smash X Y ⟶ Z}
    (h : ∀ (i : Fin X.arity) (j : Fin Y.arity), f (smashPair i j) = g (smashPair i j)) : f = g :=
  hom_ext fun z ↦ by
    rcases eq_zero_or_exists_smashPair z with rfl | ⟨i, j, rfl⟩ <;> [simp; exact h i j]

/-- Functorial smash product $f \wedge g : (X_1 \wedge X_2) \longrightarrow (Y_1 \wedge Y_2)$ of
morphisms in $\Gamma^{\mathrm{op}}$. -/
def smashMap {X₁ X₂ Y₁ Y₂ : SegalGammaOp} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    smash X₁ X₂ ⟶ smash Y₁ Y₂ :=
  homMk (Fin.cases 0 fun p ↦ Fin.cases 0 (fun i' ↦ Fin.cases 0 (fun j' ↦ smashPair i' j')
    (g (finProdFinEquiv.symm p).2.succ)) (f (finProdFinEquiv.symm p).1.succ)) Fin.cases_zero

/-- Definitional unfolding of `SegalGammaOp.smashMap`. -/
lemma smashMap_def {X₁ X₂ Y₁ Y₂ : SegalGammaOp} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    smashMap f g = homMk (Fin.cases 0 fun p ↦ Fin.cases 0 (fun i' ↦ Fin.cases 0
      (fun j' ↦ smashPair i' j') (g (finProdFinEquiv.symm p).2.succ))
      (f (finProdFinEquiv.symm p).1.succ)) Fin.cases_zero := rfl

/-- Raw case-split evaluation of `SegalGammaOp.smashMap` on `SegalGammaOp.smashPair`. -/
@[grind =] lemma smashMap_smashPair_raw {X₁ X₂ Y₁ Y₂ : SegalGammaOp} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (i : Fin X₁.arity) (j : Fin X₂.arity) :
    smashMap f g (smashPair i j) =
      Fin.cases 0 (fun i' ↦ Fin.cases 0 (fun j' ↦ smashPair i' j') (g j.succ)) (f i.succ) := by
  rw [smashMap_def, homMk_apply, smashPair_def, Fin.cases_succ, finProdFinEquiv.symm_apply_apply]

/-- Action of `SegalGammaOp.smashMap` on `SegalGammaOp.smashPair` when both factors map to
non-basepoint elements. -/
@[grind ←] lemma smashMap_smashPair_of_succ_succ {X₁ X₂ Y₁ Y₂ : SegalGammaOp}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    {i : Fin X₁.arity} {j : Fin X₂.arity} {i' : Fin Y₁.arity} {j' : Fin Y₂.arity}
    (hf : f i.succ = i'.succ) (hg : g j.succ = j'.succ) :
    smashMap f g (smashPair i j) = smashPair i' j' := by rw [smashMap_smashPair_raw, hf, hg]; rfl

/-- `SegalGammaOp.smashMap` sends `SegalGammaOp.smashPair` to $0$ when the left factor maps to
$0$. -/
@[simp] lemma smashMap_smashPair_of_left_zero {X₁ X₂ Y₁ Y₂ : SegalGammaOp}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) {i : Fin X₁.arity} (j : Fin X₂.arity) (hf : f i.succ = 0) :
    smashMap f g (smashPair i j) = 0 := by rw [smashMap_smashPair_raw, hf]; rfl

/-- `SegalGammaOp.smashMap` sends `SegalGammaOp.smashPair` to $0$ when the right factor maps to
$0$. -/
@[simp] lemma smashMap_smashPair_of_right_zero {X₁ X₂ Y₁ Y₂ : SegalGammaOp}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (i : Fin X₁.arity) {j : Fin X₂.arity} (hg : g j.succ = 0) :
    smashMap f g (smashPair i j) = 0 := by
  rw [smashMap_smashPair_raw, hg]
  rcases Fin.eq_zero_or_eq_succ (f i.succ) with h | ⟨i', h⟩ <;> rw [h] <;> rfl

/-- The smash product of identity morphisms in $\Gamma^{\mathrm{op}}$ is the identity morphism. -/
@[simp, grind =] lemma smashMap_id (X Y : SegalGammaOp) :
    smashMap (𝟙 X) (𝟙 Y) = 𝟙 (smash X Y) :=
  hom_ext_smashPair fun _ _ ↦ smashMap_smashPair_of_succ_succ (𝟙 X) (𝟙 Y) rfl rfl

/-- Functoriality of `SegalGammaOp.smashMap` with respect to composition in both arguments. -/
@[simp, grind =] lemma smashMap_comp {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SegalGammaOp}
    (f₁ : X₁ ⟶ Y₁) (f₂ : Y₁ ⟶ Z₁) (g₁ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    smashMap (f₁ ≫ f₂) (g₁ ≫ g₂) = smashMap f₁ g₁ ≫ smashMap f₂ g₂ :=
  hom_ext_smashPair fun i j ↦ by
    simp only [comp_apply]
    rcases Fin.eq_zero_or_eq_succ (f₁ i.succ) with hf₁ | ⟨i', hf₁⟩
    · have hf₁₂ : (f₁ ≫ f₂) i.succ = 0 := by simp [hf₁]
      simp [hf₁, hf₁₂]
    · rcases Fin.eq_zero_or_eq_succ (g₁ j.succ) with hg₁ | ⟨j', hg₁⟩
      · have hg₁₂ : (g₁ ≫ g₂) j.succ = 0 := by simp [hg₁]
        simp [hg₁, hg₁₂]
      · rw [smashMap_smashPair_of_succ_succ f₁ g₁ hf₁ hg₁,
          smashMap_smashPair_raw, smashMap_smashPair_raw]
        simp [hf₁, hg₁]

/-- Left absorption of `SegalGammaOp.zeroHom` by `SegalGammaOp.smashMap`. -/
@[simp, grind =] lemma smashMap_zeroHom_left {X₁ X₂ Y₁ Y₂ : SegalGammaOp} (g : X₂ ⟶ Y₂) :
    smashMap (zeroHom X₁ Y₁) g = zeroHom (smash X₁ X₂) (smash Y₁ Y₂) :=
  hom_ext_smashPair fun _ j ↦ smashMap_smashPair_of_left_zero _ g j rfl

/-- Right absorption of `SegalGammaOp.zeroHom` by `SegalGammaOp.smashMap`. -/
@[simp, grind =] lemma smashMap_zeroHom_right {X₁ X₂ Y₁ Y₂ : SegalGammaOp} (f : X₁ ⟶ Y₁) :
    smashMap f (zeroHom X₂ Y₂) = zeroHom (smash X₁ X₂) (smash Y₁ Y₂) :=
  hom_ext_smashPair fun i _ ↦ smashMap_smashPair_of_right_zero f _ i rfl

/-- Left smash endofunctor $X \wedge - : \Gamma^{\mathrm{op}} \to \Gamma^{\mathrm{op}}$. -/
@[simps] def smashLeft (X : SegalGammaOp) : SegalGammaOp ⥤ SegalGammaOp where
  obj Y := smash X Y; map g := smashMap (𝟙 X) g
  map_id Y := smashMap_id X Y; map_comp _ _ := by rw [← smashMap_comp, Category.id_comp]

/-- Right smash endofunctor $- \wedge Y : \Gamma^{\mathrm{op}} \to \Gamma^{\mathrm{op}}$. -/
@[simps] def smashRight (Y : SegalGammaOp) : SegalGammaOp ⥤ SegalGammaOp where
  obj X := smash X Y; map f := smashMap f (𝟙 Y)
  map_id X := smashMap_id X Y; map_comp _ _ := by rw [← smashMap_comp, Category.id_comp]

/-- Natural transformation $(X_1 \wedge -) \Longrightarrow (X_2 \wedge -)$ induced by
$f : X_1 \longrightarrow X_2$. -/
@[simps] def smashLeftNatTrans {X₁ X₂ : SegalGammaOp} (f : X₁ ⟶ X₂) :
    smashLeft X₁ ⟶ smashLeft X₂ where
  app Y := smashMap f (𝟙 Y)
  naturality _ _ g := by
    change smashMap (𝟙 X₁) g ≫ smashMap f (𝟙 _) = smashMap f (𝟙 _) ≫ smashMap (𝟙 X₂) g
    rw [← smashMap_comp, ← smashMap_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]

/-- `SegalGammaOp.smashLeftNatTrans` sends the identity morphism to the identity transformation. -/
@[simp, grind =] lemma smashLeftNatTrans_id (X : SegalGammaOp) :
    smashLeftNatTrans (𝟙 X) = 𝟙 (smashLeft X) := by ext Y : 2; exact smashMap_id X Y

/-- `SegalGammaOp.smashLeftNatTrans` preserves composition of morphisms in
$\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma smashLeftNatTrans_comp {X₁ X₂ X₃ : SegalGammaOp}
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) :
    smashLeftNatTrans (f ≫ g) = smashLeftNatTrans f ≫ smashLeftNatTrans g := by
  ext Y : 2; change smashMap (f ≫ g) (𝟙 Y) = smashMap f (𝟙 Y) ≫ smashMap g (𝟙 Y)
  rw [← smashMap_comp, Category.id_comp]

/-- Canonical zero-absorption isomorphism $0_+ \wedge Y \cong 0_+$ in $\Gamma^{\mathrm{op}}$. -/
def smashZeroLeftIso (Y : SegalGammaOp) : smash (mk 0) Y ≅ mk 0 where
  hom := zeroHom (smash (mk 0) Y) (mk 0); inv := zeroHom (mk 0) (smash (mk 0) Y)
  hom_inv_id := (comp_zeroHom _).trans (eq_zeroHom_of_arity_left (Nat.zero_mul Y.arity) _).symm
  inv_hom_id := (comp_zeroHom _).trans (eq_zeroHom_of_arity_left rfl _).symm

/-- Canonical zero-absorption isomorphism $X \wedge 0_+ \cong 0_+$ in $\Gamma^{\mathrm{op}}$. -/
def smashZeroRightIso (X : SegalGammaOp) : smash X (mk 0) ≅ mk 0 := Iso.refl (mk (X.arity * 0))

/-- Canonical left unitor isomorphism $1_+ \wedge X \cong X$ in $\Gamma^{\mathrm{op}}$. -/
def smashLeftUnitor (X : SegalGammaOp) : smash (mk 1) X ≅ X :=
  isoOfNonzeroEquiv (finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin X.arity) (Fin 1)))

/-- Forward action of `SegalGammaOp.smashLeftUnitor` on `SegalGammaOp.smashPair`. -/
@[simp, grind =] lemma smashLeftUnitor_hom_smashPair (X : SegalGammaOp) (i : Fin 1)
    (j : Fin X.arity) : (smashLeftUnitor X).hom (smashPair i j) = j.succ := by
  simp [smashLeftUnitor, smashPair_def]

/-- Inverse action of `SegalGammaOp.smashLeftUnitor` on non-basepoint elements. -/
@[simp, grind =] lemma smashLeftUnitor_inv_succ (X : SegalGammaOp) (j : Fin X.arity) :
    (smashLeftUnitor X).inv j.succ = smashPair 0 j := by simp [smashLeftUnitor, smashPair_def]

/-- Naturality of `SegalGammaOp.smashLeftUnitor` with respect to morphisms in
$\Gamma^{\mathrm{op}}$. -/
lemma smashLeftUnitor_naturality {X Y : SegalGammaOp} (f : X ⟶ Y) :
    smashMap (𝟙 (mk 1)) f ≫ (smashLeftUnitor Y).hom = (smashLeftUnitor X).hom ≫ f :=
  hom_ext_smashPair fun i j ↦ by
    rw [Subsingleton.elim i 0]; simp only [comp_apply, smashLeftUnitor_hom_smashPair]
    rcases Fin.eq_zero_or_eq_succ (f j.succ) with hf | ⟨j', hf⟩
    · simp [hf]
    · simp [smashMap_smashPair_of_succ_succ (𝟙 (mk 1)) f rfl hf, hf]

/-- Naturality of the inverse of `SegalGammaOp.smashLeftUnitor` in $\Gamma^{\mathrm{op}}$. -/
lemma smashLeftUnitor_inv_naturality {X Y : SegalGammaOp} (f : X ⟶ Y) :
    (smashLeftUnitor X).inv ≫ smashMap (𝟙 (mk 1)) f = f ≫ (smashLeftUnitor Y).inv :=
  hom_ext <| Fin.cases (by simp) fun j ↦ by
    simp only [comp_apply, smashLeftUnitor_inv_succ]
    rcases Fin.eq_zero_or_eq_succ (f j.succ) with hf | ⟨j', hf⟩
    · simp [hf]
    · simp [smashMap_smashPair_of_succ_succ (𝟙 (mk 1)) f rfl hf, hf]

/-- Canonical right unitor isomorphism $X \wedge 1_+ \cong X$ in $\Gamma^{\mathrm{op}}$. -/
def smashRightUnitor (X : SegalGammaOp) : smash X (mk 1) ≅ X :=
  isoOfNonzeroEquiv (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin X.arity) (Fin 1)))

/-- Forward action of `SegalGammaOp.smashRightUnitor` on `SegalGammaOp.smashPair`. -/
@[simp, grind =] lemma smashRightUnitor_hom_smashPair (X : SegalGammaOp) (i : Fin X.arity)
    (j : Fin 1) : (smashRightUnitor X).hom (smashPair i j) = i.succ := by
  simp [smashRightUnitor, smashPair_def]

/-- Inverse action of `SegalGammaOp.smashRightUnitor` on non-basepoint elements. -/
@[simp, grind =] lemma smashRightUnitor_inv_succ (X : SegalGammaOp) (i : Fin X.arity) :
    (smashRightUnitor X).inv i.succ = smashPair i 0 := by simp [smashRightUnitor, smashPair_def]

/-- Naturality of `SegalGammaOp.smashRightUnitor` in `SegalGammaOp`. -/
theorem smashRightUnitor_naturality {X Y : SegalGammaOp} (f : X ⟶ Y) :
    smashMap f (𝟙 (mk 1)) ≫ (smashRightUnitor Y).hom = (smashRightUnitor X).hom ≫ f :=
  hom_ext_smashPair fun i j ↦ by
    rw [Subsingleton.elim j 0]; simp only [comp_apply, smashRightUnitor_hom_smashPair]
    rcases Fin.eq_zero_or_eq_succ (f i.succ) with hf | ⟨i', hf⟩
    · simp [hf]
    · simp [smashMap_smashPair_of_succ_succ f (𝟙 (mk 1)) hf rfl, hf]

/-- Canonical symmetry (braiding) isomorphism $X \wedge Y \cong Y \wedge X$ in
$\Gamma^{\mathrm{op}}$. -/
def smashBraiding (X Y : SegalGammaOp) : smash X Y ≅ smash Y X :=
  isoOfNonzeroEquiv <|
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin X.arity) (Fin Y.arity)).trans finProdFinEquiv)

/-- `SegalGammaOp.smashBraiding` swaps the two coordinates of `SegalGammaOp.smashPair`. -/
@[simp, grind =] lemma smashBraiding_hom_smashPair (X Y : SegalGammaOp) (i : Fin X.arity)
    (j : Fin Y.arity) : (smashBraiding X Y).hom (smashPair i j) = smashPair j i := by
  simp [smashBraiding, smashPair_def]

/-- The inverse of `SegalGammaOp.smashBraiding` is the opposite braiding. -/
@[simp, grind =] lemma smashBraiding_inv_eq (X Y : SegalGammaOp) :
    (smashBraiding X Y).inv = (smashBraiding Y X).hom :=
  hom_ext_smashPair fun j i ↦ by simp [smashBraiding, smashPair_def]

/-- Bifunctorial naturality of `SegalGammaOp.smashBraiding` in `SegalGammaOp`. -/
theorem smashBraiding_naturality {X₁ X₂ Y₁ Y₂ : SegalGammaOp} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    smashMap f g ≫ (smashBraiding Y₁ Y₂).hom = (smashBraiding X₁ X₂).hom ≫ smashMap g f :=
  hom_ext_smashPair fun i j ↦ by
    simp only [comp_apply, smashBraiding_hom_smashPair]
    rcases Fin.eq_zero_or_eq_succ (f i.succ) with hf | ⟨i', hf⟩
    · simp [hf]
    · rcases Fin.eq_zero_or_eq_succ (g j.succ) with hg | ⟨j', hg⟩
      · simp [hg]
      · simp [smashMap_smashPair_of_succ_succ f g hf hg,
          smashMap_smashPair_of_succ_succ g f hg hf]

/-- Canonical associator isomorphism $(X \wedge Y) \wedge Z \cong X \wedge (Y \wedge Z)$ in
$\Gamma^{\mathrm{op}}$. -/
def smashAssociator (X Y Z : SegalGammaOp) : smash (smash X Y) Z ≅ smash X (smash Y Z) :=
  isoOfNonzeroEquiv <|
    finProdFinEquiv.symm.trans <|
      ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin Z.arity))).trans
        (Equiv.prodAssoc (Fin X.arity) (Fin Y.arity) (Fin Z.arity))).trans <|
        ((Equiv.refl (Fin X.arity)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Forward action of `SegalGammaOp.smashAssociator` on nested `SegalGammaOp.smashPair`s. -/
@[simp, grind =] lemma smashAssociator_hom_smashPair (X Y Z : SegalGammaOp)
    (i : Fin X.arity) (j : Fin Y.arity) (m : Fin Z.arity) :
    (smashAssociator X Y Z).hom (smashPair (finProdFinEquiv (i, j)) m) =
      smashPair i (finProdFinEquiv (j, m)) := by simp [smashAssociator, smashPair_def]

/-- Inverse action of `SegalGammaOp.smashAssociator` on nested `SegalGammaOp.smashPair`s. -/
@[simp, grind =] lemma smashAssociator_inv_smashPair (X Y Z : SegalGammaOp)
    (i : Fin X.arity) (j : Fin Y.arity) (m : Fin Z.arity) :
    (smashAssociator X Y Z).inv (smashPair i (finProdFinEquiv (j, m))) =
      smashPair (finProdFinEquiv (i, j)) m := by simp [smashAssociator, smashPair_def]

/-- Trifunctorial naturality of `SegalGammaOp.smashAssociator` in `SegalGammaOp`. -/
theorem smashAssociator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : SegalGammaOp}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    smashMap (smashMap f g) h ≫ (smashAssociator Y₁ Y₂ Y₃).hom =
      (smashAssociator X₁ X₂ X₃).hom ≫ smashMap f (smashMap g h) :=
  hom_ext_smashPair fun ij m ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
    simp only [comp_apply, smashAssociator_hom_smashPair]
    rcases Fin.eq_zero_or_eq_succ (f i.succ) with hf | ⟨i', hf⟩
    · rw [smashMap_smashPair_of_left_zero _ h m (smashMap_smashPair_of_left_zero f g j hf),
        map_zero, smashMap_smashPair_of_left_zero f _ _ hf]
    · rcases Fin.eq_zero_or_eq_succ (g j.succ) with hg | ⟨j', hg⟩
      · rw [smashMap_smashPair_of_left_zero _ h m (smashMap_smashPair_of_right_zero f g i hg),
          map_zero, smashMap_smashPair_of_right_zero f _ i
            (smashMap_smashPair_of_left_zero g h m hg)]
      · rcases Fin.eq_zero_or_eq_succ (h m.succ) with hh | ⟨m', hh⟩
        · rw [smashMap_smashPair_of_right_zero _ h _ hh, map_zero,
            smashMap_smashPair_of_right_zero f _ i (smashMap_smashPair_of_right_zero g h j hh)]
        · rw [smashMap_smashPair_of_succ_succ _ h (smashMap_smashPair_of_succ_succ f g hf hg) hh,
            smashMap_smashPair_of_succ_succ f _ hf (smashMap_smashPair_of_succ_succ g h hg hh),
            smashAssociator_hom_smashPair]

/-- Compatibility of `SegalGammaOp.smashMap` on coordinate projections with
`SegalGammaOp.coordProj`. -/
@[simp, grind =] lemma smashMap_coordProj (k ℓ : ℕ) (i : Fin k) (j : Fin ℓ) :
    smashMap (coordProj k i) (coordProj ℓ j) ≫ (smashLeftUnitor (mk 1)).hom =
      coordProj (k * ℓ) (finProdFinEquiv (i, j)) :=
  hom_ext_smashPair fun i' j' ↦ by
    simp only [comp_apply]
    by_cases hi : i' = i
    · subst hi
      by_cases hj : j' = j
      · subst hj
        rw [smashMap_smashPair_of_succ_succ (coordProj k i') (coordProj ℓ j') (i' := 0) (j' := 0)
          (coordProj_succ_same k i') (coordProj_succ_same ℓ j'),
          smashLeftUnitor_hom_smashPair (mk 1) 0 0, smashPair_def, coordProj_succ_same]
        rfl
      · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i', j) :=
          fun h ↦ hj (Prod.mk.inj (finProdFinEquiv.injective h)).2
        rw [smashMap_smashPair_of_right_zero _ _ _ (coordProj_succ_of_ne hj),
          map_zero, smashPair_def, coordProj_succ_of_ne hne]
    · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) :=
        fun h ↦ hi (Prod.mk.inj (finProdFinEquiv.injective h)).1
      rw [smashMap_smashPair_of_left_zero _ _ _ (coordProj_succ_of_ne hi),
        map_zero, smashPair_def, coordProj_succ_of_ne hne]

end SegalGammaOp

section SModules

universe u

/-- An $\mathbb{S}$-module (reduced $\Gamma$-set): a covariant functor
$\Gamma^{\mathrm{op}} \to \mathsf{Set}_*$ whose value at $0_+$ is a singleton. -/
structure SModule : Type (u + 1) where
  /-- Carrier type $M(k_+)$ at each arity $k \in \mathbb{N}$. -/
  obj : ℕ → Type u
  /-- Distinguished basepoint $* \in M(k_+)$ at each arity $k \in \mathbb{N}$. -/
  zero : ∀ k : ℕ, obj k
  /-- Reducedness at $0_+$: the carrier $M(0_+)$ has at most one element. -/
  subsingleton_zero : Subsingleton (obj 0)
  /-- Covariant action $M(f) : M(k_+) \to M(\ell_+)$ along morphisms in $\Gamma^{\mathrm{op}}$. -/
  map : ∀ {k ℓ : ℕ}, (SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) → obj k → obj ℓ
  /-- Every induced map preserves the distinguished basepoint. -/
  map_zero : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ), map f (zero k) = zero ℓ
  /-- Identity morphisms in $\Gamma^{\mathrm{op}}$ act as the identity map. -/
  map_id : ∀ (k : ℕ) (x : obj k), map (𝟙 (SegalGammaOp.mk k)) x = x
  /-- Composition in $\Gamma^{\mathrm{op}}$ maps covariantly to function composition. -/
  map_comp : ∀ {k ℓ m : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (g : SegalGammaOp.mk ℓ ⟶ SegalGammaOp.mk m) (x : obj k), map (f ≫ g) x = map g (map f x)

namespace SModule

attribute [simp, grind =] SModule.map_zero SModule.map_id SModule.map_comp
/-- Every element at arity $0$ of an $\mathbb{S}$-module equals the basepoint. -/
lemma eq_zero_of_zero (M : SModule.{u}) (x : M.obj 0) : x = M.zero 0 :=
  @Subsingleton.elim _ M.subsingleton_zero x (M.zero 0)

/-- Every element at any arity equal to $0$ of an $\mathbb{S}$-module equals the basepoint. -/
lemma eq_zero_of_arity_eq_zero (M : SModule.{u}) {k : ℕ} (hk : k = 0) (x : M.obj k) :
    x = M.zero k := by subst hk; exact M.eq_zero_of_zero x

/-- In any $\mathbb{S}$-module, `SegalGammaOp.zeroHom` acts as the constant basepoint map. -/
@[simp, grind =] lemma map_zeroHom (M : SModule.{u}) {k ℓ : ℕ} (x : M.obj k) :
    M.map (SegalGammaOp.zeroHom (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)) x = M.zero ℓ := by
  have h : SegalGammaOp.zeroHom (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ) =
      SegalGammaOp.zeroHom (SegalGammaOp.mk k) (SegalGammaOp.mk 0) ≫
        SegalGammaOp.zeroHom (SegalGammaOp.mk 0) (SegalGammaOp.mk ℓ) :=
    (SegalGammaOp.zeroHom_comp _).symm
  rw [h, M.map_comp, M.eq_zero_of_zero (M.map _ x), M.map_zero]

/-- Morphisms $\phi : M \longrightarrow N$ of $\mathbb{S}$-modules, i.e., natural transformations of
pointed $\Gamma^{\mathrm{op}}$-sets. -/
@[ext] structure Hom (M N : SModule.{u}) : Type u where
  /-- Levelwise component maps $\phi_k : M(k_+) \to N(k_+)$. -/
  app : ∀ k : ℕ, M.obj k → N.obj k
  /-- Preservation of basepoints at every level $k \in \mathbb{N}$. -/
  app_zero' : ∀ k : ℕ, app k (M.zero k) = N.zero k
  /-- Naturality with respect to morphisms in $\Gamma^{\mathrm{op}}$. -/
  naturality' : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : M.obj k),
    app ℓ (M.map f x) = N.map f (app k x)

/-- Category structure on $\mathbb{S}$-modules under levelwise composition of natural
transformations. -/
instance instLargeCategory : LargeCategory SModule.{u} where
  Hom := Hom
  id _ := ⟨fun _ x ↦ x, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  comp φ ψ := ⟨fun k x ↦ ψ.app k (φ.app k x),
    fun k ↦ by rw [φ.app_zero', ψ.app_zero'], fun f x ↦ by rw [φ.naturality', ψ.naturality']⟩

/-- Construct a morphism $M \longrightarrow N$ in `SModule` from levelwise basepoint-preserving
natural maps. -/
def homMk {M N : SModule.{u}} (app : ∀ k : ℕ, M.obj k → N.obj k)
    (app_zero : ∀ k : ℕ, app k (M.zero k) = N.zero k)
    (naturality : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : M.obj k),
      app ℓ (M.map f x) = N.map f (app k x)) : M ⟶ N := ⟨app, app_zero, naturality⟩

/-- Extensionality for $\mathbb{S}$-module morphisms by levelwise evaluation. -/
@[ext] lemma hom_ext {M N : SModule.{u}} {φ ψ : M ⟶ N}
    (h : ∀ (k : ℕ) (x : M.obj k), φ.app k x = ψ.app k x) : φ = ψ :=
  Hom.ext (funext fun k ↦ funext (h k))

/-- Levelwise evaluation of `SModule.homMk`. -/
@[simp, grind =] lemma homMk_app {M N : SModule.{u}} (app : ∀ k : ℕ, M.obj k → N.obj k)
    (app_zero : ∀ k : ℕ, app k (M.zero k) = N.zero k)
    (naturality : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : M.obj k),
      app ℓ (M.map f x) = N.map f (app k x))
    (k : ℕ) (x : M.obj k) : (homMk app app_zero naturality).app k x = app k x := rfl

/-- Every morphism of $\mathbb{S}$-modules preserves the basepoint at each arity $k$. -/
@[simp, grind =] lemma app_zero {M N : SModule.{u}} (φ : M ⟶ N) (k : ℕ) :
    φ.app k (M.zero k) = N.zero k := φ.app_zero' k

/-- Naturality of an $\mathbb{S}$-module morphism with respect to morphisms in
$\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma naturality {M N : SModule.{u}} (φ : M ⟶ N) {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : M.obj k) :
    φ.app ℓ (M.map f x) = N.map f (φ.app k x) := φ.naturality' f x

/-- Levelwise evaluation of the identity morphism in `SModule`. -/
@[simp, grind =] lemma id_app (M : SModule.{u}) (k : ℕ) (x : M.obj k) :
    (𝟙 M : M ⟶ M).app k x = x := rfl

/-- Levelwise evaluation of a composite morphism in `SModule`. -/
@[simp, grind =] lemma comp_app {M N P : SModule.{u}} (φ : M ⟶ N) (ψ : N ⟶ P) (k : ℕ)
    (x : M.obj k) : (φ ≫ ψ).app k x = ψ.app k (φ.app k x) := rfl

/-- The zero $\mathbb{S}$-module with singleton carrier at every arity $k \in \mathbb{N}$. -/
def zeroObj : SModule.{u} where
  obj _ := PUnit.{u + 1}; zero _ := PUnit.unit; subsingleton_zero := inferInstance
  map _ _ := PUnit.unit; map_zero _ := rfl; map_id _ _ := rfl; map_comp _ _ _ := rfl

/-- Zero morphism $M \longrightarrow N$ of $\mathbb{S}$-modules sending every element to zero. -/
def zeroHom (M N : SModule.{u}) : M ⟶ N :=
  homMk (fun k _ ↦ N.zero k) (fun _ ↦ rfl) (fun f _ ↦ (N.map_zero f).symm)

/-- Definitional unfolding of `SModule.zeroHom`. -/
lemma zeroHom_def (M N : SModule.{u}) :
    zeroHom M N = homMk (fun k _ ↦ N.zero k) (fun _ ↦ rfl) (fun f _ ↦ (N.map_zero f).symm) := rfl

/-- `SModule.zeroHom` sends every element to the target basepoint. -/
@[simp, grind =] lemma zeroHom_app (M N : SModule.{u}) (k : ℕ) (x : M.obj k) :
    (zeroHom M N).app k x = N.zero k := rfl

/-- Postcomposing with `SModule.zeroHom` yields `SModule.zeroHom`. -/
@[simp, grind =] lemma comp_zeroHom {M N P : SModule.{u}} (φ : M ⟶ N) :
    φ ≫ zeroHom N P = zeroHom M P := hom_ext fun _ _ ↦ rfl

/-- Precomposing with `SModule.zeroHom` yields `SModule.zeroHom`. -/
@[simp, grind =] lemma zeroHom_comp {M N P : SModule.{u}} (φ : N ⟶ P) :
    zeroHom M N ≫ φ = zeroHom M P := hom_ext fun k _ ↦ app_zero φ k

/-- `SModule.zeroObj` is a zero object (both initial and terminal) in `SModule`. -/
theorem isZero_zeroObj : Limits.IsZero (zeroObj.{u}) :=
  ⟨fun N ↦ ⟨⟨⟨zeroHom zeroObj N⟩, fun φ ↦ hom_ext fun k ⟨⟩ ↦ app_zero φ k⟩⟩,
   fun M ↦ ⟨⟨⟨zeroHom M zeroObj⟩, fun _ ↦ hom_ext fun _ _ ↦ rfl⟩⟩⟩

/-- The category of $\mathbb{S}$-modules has a zero object. -/
instance instHasZeroObject : Limits.HasZeroObject SModule.{u} := ⟨⟨zeroObj, isZero_zeroObj⟩⟩

/-- Binary product $M \times N$ of $\mathbb{S}$-modules with levelwise product carriers. -/
def prod (M N : SModule.{u}) : SModule.{u} where
  obj k := M.obj k × N.obj k; zero k := (M.zero k, N.zero k)
  subsingleton_zero := @instSubsingletonProd _ _ M.subsingleton_zero N.subsingleton_zero
  map f p := (M.map f p.1, N.map f p.2); map_zero f := Prod.ext (M.map_zero f) (N.map_zero f)
  map_id k p := Prod.ext (M.map_id k p.1) (N.map_id k p.2)
  map_comp f g p := Prod.ext (M.map_comp f g p.1) (N.map_comp f g p.2)

/-- Basepoint of a binary product of $\mathbb{S}$-modules is the pair of basepoints. -/
@[simp, grind =] lemma prod_zero (M N : SModule.{u}) (k : ℕ) :
    (prod M N).zero k = (M.zero k, N.zero k) := rfl

/-- Functorial action on a binary product of $\mathbb{S}$-modules is componentwise. -/
@[simp, grind =] lemma prod_map (M N : SModule.{u}) {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (p : M.obj k × N.obj k) :
    (prod M N).map f p = (M.map f p.1, N.map f p.2) := rfl

/-- First projection $M \times N \longrightarrow M$ of $\mathbb{S}$-modules. -/
def fst (M N : SModule.{u}) : prod M N ⟶ M := homMk (fun _ p ↦ p.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Levelwise evaluation of `SModule.fst`. -/
@[simp, grind =] lemma fst_app (M N : SModule.{u}) (k : ℕ) (p : M.obj k × N.obj k) :
    (fst M N).app k p = p.1 := rfl

/-- Second projection $M \times N \longrightarrow N$ of $\mathbb{S}$-modules. -/
def snd (M N : SModule.{u}) : prod M N ⟶ N := homMk (fun _ p ↦ p.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Levelwise evaluation of `SModule.snd`. -/
@[simp, grind =] lemma snd_app (M N : SModule.{u}) (k : ℕ) (p : M.obj k × N.obj k) :
    (snd M N).app k p = p.2 := rfl

/-- Universal lift $\langle \phi, \psi \rangle : P \longrightarrow M \times N$ into a binary product
of $\mathbb{S}$-modules. -/
def prodLift {P M N : SModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) : P ⟶ prod M N :=
  homMk (fun k x ↦ (φ.app k x, ψ.app k x))
    (fun k ↦ Prod.ext (app_zero φ k) (app_zero ψ k))
    (fun f x ↦ Prod.ext (naturality φ f x) (naturality ψ f x))

/-- Levelwise evaluation of `SModule.prodLift`. -/
@[simp, grind =] lemma prodLift_app {P M N : SModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) (k : ℕ)
    (x : P.obj k) : (prodLift φ ψ).app k x = (φ.app k x, ψ.app k x) := rfl

/-- Postcomposing `SModule.prodLift` with `SModule.fst` recovers the first factor. -/
@[simp, grind =] lemma prodLift_fst {P M N : SModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) :
    prodLift φ ψ ≫ fst M N = φ := hom_ext fun _ _ ↦ rfl

/-- Postcomposing `SModule.prodLift` with `SModule.snd` recovers the second factor. -/
@[simp, grind =] lemma prodLift_snd {P M N : SModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) :
    prodLift φ ψ ≫ snd M N = ψ := hom_ext fun _ _ ↦ rfl

/-- Universal property bijection $\mathrm{Hom}_{\mathbb{S}}(P, M \times N) \simeq
\mathrm{Hom}_{\mathbb{S}}(P, M) \times \mathrm{Hom}_{\mathbb{S}}(P, N)$. -/
def prodHomEquiv (P M N : SModule.{u}) : (P ⟶ prod M N) ≃ (P ⟶ M) × (P ⟶ N) :=
  ⟨fun η ↦ (η ≫ fst M N, η ≫ snd M N), fun fg ↦ prodLift fg.1 fg.2,
   fun _ ↦ hom_ext fun _ _ ↦ Prod.ext rfl rfl,
   fun fg ↦ Prod.ext (prodLift_fst fg.1 fg.2) (prodLift_snd fg.1 fg.2)⟩

/-- Underlying functor $\Gamma^{\mathrm{op}} \to \mathsf{Set}_*$ of an $\mathbb{S}$-module. -/
def toPointedFunctor (M : SModule.{u}) : SegalGammaOp ⥤ Pointed.{u} where
  obj X := Pointed.of (M.zero X.arity); map f := ⟨M.map f, M.map_zero f⟩
  map_id X := Pointed.Hom.ext (funext (M.map_id X.arity))
  map_comp f g := Pointed.Hom.ext (funext (M.map_comp f g))

/-- Underlying diagram functor from `SModule` to functors `SegalGammaOp` to `Pointed`. -/
@[simps] def toPointedDiagramFunctor : SModule.{u} ⥤ (SegalGammaOp ⥤ Pointed.{u}) where
  obj := toPointedFunctor
  map φ :=
    { app := fun X ↦ ⟨φ.app X.arity, app_zero φ X.arity⟩
      naturality := fun _ _ f ↦ Pointed.Hom.ext (funext (naturality φ f)) }

/-- Faithfulness of `SModule.toPointedDiagramFunctor`. -/
instance instFaithfulToPointedDiagramFunctor : toPointedDiagramFunctor.{u}.Faithful where
  map_injective h := hom_ext fun k x ↦
    congrFun (congrArg Pointed.Hom.toFun (congrArg (fun η ↦ η.app ⟨k⟩) h)) x

end SModule

/-- A sub-$\mathbb{S}$-module of $M$: a family of subsets $S(k_+) \subseteq M(k_+)$ containing each
basepoint and closed under the action of $\Gamma^{\mathrm{op}}$. -/
@[ext] structure SubSModule (M : SModule.{u}) : Type u where
  /-- Levelwise subset $S(k_+) \subseteq M(k_+)$. -/
  carrier : ∀ k : ℕ, Set (M.obj k)
  /-- Inclusion of the distinguished basepoint at each level $k$. -/
  zero_mem' : ∀ k : ℕ, M.zero k ∈ carrier k
  /-- Closure under all induced maps $M(f)$ for morphisms $f$ in $\Gamma^{\mathrm{op}}$. -/
  map_mem' : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {x : M.obj k},
    x ∈ carrier k → M.map f x ∈ carrier ℓ

namespace SubSModule

variable {M N : SModule.{u}}
/-- Every sub-$\mathbb{S}$-module contains the basepoint at each arity $k$. -/
@[simp] lemma zero_mem (S : SubSModule M) (k : ℕ) : M.zero k ∈ S.carrier k := S.zero_mem' k

/-- Every sub-$\mathbb{S}$-module is closed under the action of morphisms in
$\Gamma^{\mathrm{op}}$. -/
lemma map_mem (S : SubSModule M) {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    {x : M.obj k} (hx : x ∈ S.carrier k) : M.map f x ∈ S.carrier ℓ := S.map_mem' f hx

/-- Partial order on sub-$\mathbb{S}$-modules by levelwise subset inclusion. -/
instance instPartialOrder : PartialOrder (SubSModule M) where
  le S₁ S₂ := ∀ k : ℕ, S₁.carrier k ⊆ S₂.carrier k
  le_refl _ _ _ hx := hx
  le_trans _ _ _ h₁₂ h₂₃ k _ hx := h₂₃ k (h₁₂ k hx)
  le_antisymm _ _ h₁₂ h₂₁ := SubSModule.ext (funext fun k ↦ Set.Subset.antisymm (h₁₂ k) (h₂₁ k))

/-- Characterization of inclusion of sub-$\mathbb{S}$-modules by levelwise carrier subsets. -/
@[simp, grind =] lemma le_iff {S₁ S₂ : SubSModule M} :
    S₁ ≤ S₂ ↔ ∀ k : ℕ, S₁.carrier k ⊆ S₂.carrier k := Iff.rfl

/-- Top sub-$\mathbb{S}$-module consisting of all elements of $M$ at every level. -/
@[simps] def topSub (M : SModule.{u}) : SubSModule M where
  carrier _ := Set.univ; zero_mem' _ := trivial; map_mem' := by intro _ _ _ _ _; trivial

/-- Bottom (zero) sub-$\mathbb{S}$-module consisting solely of the basepoint at every level. -/
@[simps] def botSub (M : SModule.{u}) : SubSModule M where
  carrier k := {M.zero k}; zero_mem' _ := rfl
  map_mem' := by intro _ _ f _ hx; rw [Set.mem_singleton_iff.mp hx]; exact M.map_zero f

/-- Underlying $\mathbb{S}$-module structure on a sub-$\mathbb{S}$-module $S \subseteq M$. -/
def toSModule (S : SubSModule M) : SModule.{u} where
  obj k := S.carrier k; zero k := ⟨M.zero k, S.zero_mem k⟩
  subsingleton_zero := ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ Subtype.ext ((M.eq_zero_of_zero x).trans
    (M.eq_zero_of_zero y).symm)⟩
  map f x := ⟨M.map f x.val, S.map_mem f x.property⟩; map_zero f := Subtype.ext (M.map_zero f)
  map_id k x := Subtype.ext (M.map_id k x.val); map_comp f g x := Subtype.ext (M.map_comp f g x.val)

/-- Coercion of a sub-$\mathbb{S}$-module to an $\mathbb{S}$-module. -/
instance instCoeToSModule : CoeOut (SubSModule M) SModule.{u} := ⟨toSModule⟩

/-- Underlying value of the basepoint in `SubSModule.toSModule`. -/
@[simp, grind =] lemma toSModule_zero_coe (S : SubSModule M) (k : ℕ) :
    (S.toSModule.zero k).val = M.zero k := rfl

/-- Underlying value of the functorial action in `SubSModule.toSModule`. -/
@[simp, grind =] lemma toSModule_map_coe (S : SubSModule M) {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : S.toSModule.obj k) :
    (S.toSModule.map f x).val = M.map f x.val := rfl

/-- Canonical inclusion morphism $S \hookrightarrow M$ of $\mathbb{S}$-modules. -/
def subtype (S : SubSModule M) : S.toSModule ⟶ M :=
  SModule.homMk (fun _ x ↦ x.val) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Levelwise evaluation of `SubSModule.subtype`. -/
@[simp, grind =] lemma subtype_app (S : SubSModule M) (k : ℕ) (x : S.toSModule.obj k) :
    S.subtype.app k x = x.val := rfl

/-- Inclusion morphism $S_1 \longrightarrow S_2$ associated to $S_1 \le S_2$. -/
def inclusion {S₁ S₂ : SubSModule M} (h : S₁ ≤ S₂) : S₁.toSModule ⟶ S₂.toSModule :=
  SModule.homMk (fun k x ↦ ⟨x.val, h k x.property⟩) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Underlying value of `SubSModule.inclusion` at each arity $k$. -/
@[simp, grind =] lemma inclusion_app_coe {S₁ S₂ : SubSModule M} (h : S₁ ≤ S₂) (k : ℕ)
    (x : S₁.toSModule.obj k) : ((inclusion h).app k x).val = x.val := rfl

/-- Composing `SubSModule.inclusion` with `SubSModule.subtype` yields `SubSModule.subtype`. -/
@[simp, grind =] lemma inclusion_subtype {S₁ S₂ : SubSModule M} (h : S₁ ≤ S₂) :
    inclusion h ≫ S₂.subtype = S₁.subtype := SModule.hom_ext fun _ _ ↦ rfl

/-- Canonical inclusion $S \hookrightarrow M$ is a monomorphism of $\mathbb{S}$-modules. -/
instance instMonoSubtype (S : SubSModule M) : Mono S.subtype :=
  ⟨fun _ _ h ↦ SModule.hom_ext fun k x ↦ Subtype.ext (congrArg (fun η ↦ η.app k x) h)⟩

/-- Inclusion $S_1 \hookrightarrow S_2$ ($S_1 \le S_2$) is a monomorphism in `SModule`. -/
instance instMonoInclusion {S₁ S₂ : SubSModule M} (h : S₁ ≤ S₂) : Mono (inclusion h) :=
  ⟨fun _ _ heq ↦ SModule.hom_ext fun k x ↦ Subtype.ext (congrArg (fun η ↦ (η.app k x).val) heq)⟩

/-- Preimage sub-$\mathbb{S}$-module $\phi^{-1}(T) \subseteq M$ along a morphism
$\phi : M \longrightarrow N$. -/
def comap (φ : M ⟶ N) (T : SubSModule N) : SubSModule M where
  carrier k := φ.app k ⁻¹' T.carrier k
  zero_mem' k := by
    change φ.app k (M.zero k) ∈ T.carrier k; rw [SModule.app_zero]; exact T.zero_mem k
  map_mem' := by
    intro _ _ f x hx; change φ.app _ (M.map f x) ∈ T.carrier _
    rw [SModule.naturality]; exact T.map_mem f hx

/-- Membership criterion for `SubSModule.comap`. -/
@[simp, grind =] lemma mem_comap_iff (φ : M ⟶ N) (T : SubSModule N) {k : ℕ} {x : M.obj k} :
    x ∈ (T.comap φ).carrier k ↔ φ.app k x ∈ T.carrier k := Iff.rfl

/-- Image sub-$\mathbb{S}$-module $\phi(S) \subseteq N$ along $\phi : M \longrightarrow N$. -/
def map (φ : M ⟶ N) (S : SubSModule M) : SubSModule N where
  carrier k := φ.app k '' S.carrier k
  zero_mem' k := ⟨M.zero k, S.zero_mem k, SModule.app_zero φ k⟩
  map_mem' := by
    rintro _ _ f _ ⟨x, hx, rfl⟩; exact ⟨M.map f x, S.map_mem f hx, SModule.naturality φ f x⟩

/-- Membership criterion for `SubSModule.map`. -/
@[simp, grind =] lemma mem_map_iff (φ : M ⟶ N) (S : SubSModule M) {k : ℕ} {y : N.obj k} :
    y ∈ (S.map φ).carrier k ↔ ∃ x ∈ S.carrier k, φ.app k x = y := Iff.rfl

/-- Cartesian product $S_1 \times S_2 \subseteq M \times N$ of sub-$\mathbb{S}$-modules. -/
def prod (S₁ : SubSModule M) (S₂ : SubSModule N) : SubSModule (M.prod N) where
  carrier k := S₁.carrier k ×ˢ S₂.carrier k
  zero_mem' k := ⟨S₁.zero_mem k, S₂.zero_mem k⟩
  map_mem' := by intro _ _ f _ hp; exact ⟨S₁.map_mem f hp.1, S₂.map_mem f hp.2⟩

/-- Membership criterion for `SubSModule.prod`. -/
@[simp, grind =] lemma mem_prod_iff (S₁ : SubSModule M) (S₂ : SubSModule N) {k : ℕ}
    {p : M.obj k × N.obj k} :
    p ∈ (S₁.prod S₂).carrier k ↔ p.1 ∈ S₁.carrier k ∧ p.2 ∈ S₂.carrier k := Iff.rfl

end SubSModule

namespace SModule.Hom

variable {M N : SModule.{u}}

/-- Kernel sub-$\mathbb{S}$-module $\ker(\phi) \subseteq M$ of $\phi : M \longrightarrow N$. -/
def ker (φ : M ⟶ N) : SubSModule M := (SubSModule.botSub N).comap φ

/-- Definitional unfolding of `SModule.Hom.ker`. -/
lemma ker_def (φ : M ⟶ N) : ker φ = (SubSModule.botSub N).comap φ := rfl

/-- Pointwise membership characterization of `SModule.Hom.ker`. -/
@[simp, grind =] lemma mem_ker_iff (φ : M ⟶ N) {k : ℕ} {x : M.obj k} :
    x ∈ (ker φ).carrier k ↔ φ.app k x = N.zero k := Iff.rfl

/-- Image (range) sub-$\mathbb{S}$-module $\mathrm{im}(\phi) \subseteq N$ of
$\phi : M \longrightarrow N$. -/
def range (φ : M ⟶ N) : SubSModule N := (SubSModule.topSub M).map φ

/-- Definitional unfolding of `SModule.Hom.range`. -/
lemma range_def (φ : M ⟶ N) : range φ = (SubSModule.topSub M).map φ := rfl

/-- Pointwise membership characterization of `SModule.Hom.range`. -/
@[simp, grind =] lemma mem_range_iff (φ : M ⟶ N) {k : ℕ} {y : N.obj k} :
    y ∈ (range φ).carrier k ↔ ∃ x : M.obj k, φ.app k x = y :=
  ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, trivial, hx⟩⟩

end SModule.Hom

/-- The sphere $\mathbb{S}$-module $\mathbb{S} : \Gamma^{\mathrm{op}} \to \mathsf{Set}_*$ given on
objects by $\mathbb{S}(k_+) = \mathrm{Fin}(k + 1)$ pointed at $0$. -/
@[simps] def sphereSModule : SModule.{0} where
  obj k := Fin (k + 1); zero _ := 0; subsingleton_zero := ⟨fun _ _ ↦ Fin.ext (by omega)⟩
  map f i := f i; map_zero f := SegalGammaOp.map_zero f; map_id _ _ := rfl; map_comp _ _ _ := rfl

/-- On the sphere $\mathbb{S}$-module $\mathbb{S}$, the bottom sub-$\mathbb{S}$-module
$\bot \subseteq \mathbb{S}$ contains $0 \in \mathbb{S}(1_+)$ and excludes
$1 \in \mathbb{S}(1_+)$. -/
theorem SubSModule.zero_mem_and_one_notMem_botSub_sphereSModule :
    (0 : Fin 2) ∈ (SubSModule.botSub sphereSModule).carrier 1 ∧
      (1 : Fin 2) ∉ (SubSModule.botSub sphereSModule).carrier 1 :=
  ⟨(SubSModule.botSub sphereSModule).zero_mem 1, fun h ↦ by
    rw [SubSModule.botSub_carrier] at h
    exact Fin.zero_ne_one.symm (Set.mem_singleton_iff.mp h)⟩

/-- Non-vacuity and non-tautology witness for `SubSModule`: the sphere $\mathbb{S}$-module
$\mathbb{S}$ admits a sub-$\mathbb{S}$-module that is neither empty nor full at level $1_+$. -/
theorem SubSModule.exists_proper_subSModule :
    ∃ (S : SubSModule sphereSModule) (x y : sphereSModule.obj 1),
      x ∈ S.carrier 1 ∧ y ∉ S.carrier 1 :=
  ⟨_, (0 : Fin 2), (1 : Fin 2), SubSModule.zero_mem_and_one_notMem_botSub_sphereSModule⟩

/-- Basepoint preservation for the inverse construction of `sphereYonedaEquiv`. -/
lemma sphereYonedaInv_app_zero (M : SModule.{0}) (x : M.obj 1) (k : ℕ) :
    M.map (SegalGammaOp.elemMap (0 : Fin (k + 1))) x = M.zero k := by
  rw [SegalGammaOp.elemMap_zero_eq_zeroHom, M.map_zeroHom]

/-- Naturality for the inverse construction of `sphereYonedaEquiv`. -/
lemma sphereYonedaInv_naturality (M : SModule.{0}) (x : M.obj 1) {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (i : Fin (k + 1)) :
    M.map (SegalGammaOp.elemMap (sphereSModule.map f i)) x =
      M.map f (M.map (SegalGammaOp.elemMap i) x) := by
  rw [sphereSModule_map, ← M.map_comp, SegalGammaOp.elemMap_comp]

/-- Pointed Yoneda bijection $\mathrm{Hom}_{\mathbb{S}}(\mathbb{S}, M) \simeq M(1_+)$ evaluating a
morphism at the generator $1 \in \mathbb{S}(1_+)$. -/
def sphereYonedaEquiv (M : SModule.{0}) : (sphereSModule ⟶ M) ≃ M.obj 1 where
  toFun φ := φ.app 1 (1 : Fin 2)
  invFun x := SModule.homMk (fun _ i ↦ M.map (SegalGammaOp.elemMap i) x)
    (sphereYonedaInv_app_zero M x) (sphereYonedaInv_naturality M x)
  left_inv φ := SModule.hom_ext fun _ i ↦
    (SModule.naturality φ (SegalGammaOp.elemMap i) (1 : Fin 2)).symm
  right_inv x := by
    change M.map (SegalGammaOp.elemMap (1 : Fin 2)) x = x
    rw [SegalGammaOp.elemMap_one_eq_id, M.map_id]

/-- Forward evaluation of `sphereYonedaEquiv` at the generator $1 \in \mathbb{S}(1_+)$. -/
@[simp, grind =] lemma sphereYonedaEquiv_apply (M : SModule.{0}) (φ : sphereSModule ⟶ M) :
    sphereYonedaEquiv M φ = φ.app 1 (1 : Fin 2) := rfl

/-- Levelwise evaluation of the inverse of `sphereYonedaEquiv`. -/
@[simp, grind =] lemma sphereYonedaEquiv_symm_app (M : SModule.{0}) (x : M.obj 1) (k : ℕ)
    (i : Fin (k + 1)) :
    ((sphereYonedaEquiv M).symm x).app k i = M.map (SegalGammaOp.elemMap i) x := rfl

/-- `sphereYonedaEquiv` sends the zero morphism to the level-$1$ basepoint. -/
@[grind =] theorem sphereYonedaEquiv_zeroHom (M : SModule.{0}) :
    sphereYonedaEquiv M (SModule.zeroHom sphereSModule M) = M.zero 1 := rfl

/-- The inverse of `sphereYonedaEquiv` sends the level-$1$ basepoint to the zero morphism. -/
@[simp, grind =] lemma sphereYonedaEquiv_symm_zero (M : SModule.{0}) :
    (sphereYonedaEquiv M).symm (M.zero 1) = SModule.zeroHom sphereSModule M :=
  SModule.hom_ext fun _ i ↦ M.map_zero (SegalGammaOp.elemMap i)

namespace SModule

/-- Partial sum relation $s = \sum_{j = 0}^{k - 1} x_j$ in an $\mathbb{S}$-module $M$, witnessed by
an element $z \in M(k_+)$ projecting to $x_j$ along `SegalGammaOp.coordProj` and folding to $s$
along `SegalGammaOp.foldMap`. -/
def IsPartialSum (M : SModule.{u}) {k : ℕ} (x : Fin k → M.obj 1) (s : M.obj 1) : Prop :=
  ∃ z : M.obj k, (∀ j : Fin k, M.map (SegalGammaOp.coordProj k j) z = x j) ∧
    M.map (SegalGammaOp.foldMap k) z = s

/-- Definitional unfolding of `SModule.IsPartialSum`. -/
lemma isPartialSum_def (M : SModule.{u}) {k : ℕ} (x : Fin k → M.obj 1) (s : M.obj 1) :
    M.IsPartialSum x s =
      (∃ z : M.obj k, (∀ j : Fin k, M.map (SegalGammaOp.coordProj k j) z = x j) ∧
        M.map (SegalGammaOp.foldMap k) z = s) := rfl

/-- Equivalence unfolding `SModule.IsPartialSum` into existence of a witnessing element in
$M(k_+)$. -/
@[simp, grind =] lemma isPartialSum_iff (M : SModule.{u}) {k : ℕ} (x : Fin k → M.obj 1)
    (s : M.obj 1) :
    M.IsPartialSum x s ↔
      ∃ z : M.obj k, (∀ j : Fin k, M.map (SegalGammaOp.coordProj k j) z = x j) ∧
        M.map (SegalGammaOp.foldMap k) z = s := Iff.rfl

/-- Morphisms of $\mathbb{S}$-modules preserve the partial sum relation. -/
lemma IsPartialSum.map {M N : SModule.{u}} (φ : M ⟶ N) {k : ℕ}
    {x : Fin k → M.obj 1} {s : M.obj 1} (h : M.IsPartialSum x s) :
    N.IsPartialSum (fun j ↦ φ.app 1 (x j)) (φ.app 1 s) := by
  rcases h with ⟨z, hx, hs⟩
  exact ⟨φ.app k z, fun j ↦ by rw [← naturality φ, hx j], by rw [← naturality φ, hs]⟩

/-- Inclusion of a sub-$\mathbb{S}$-module preserves partial sums. -/
theorem IsPartialSum.of_subSModule {M : SModule.{u}} (S : SubSModule M) {k : ℕ}
    {x : Fin k → S.toSModule.obj 1} {s : S.toSModule.obj 1}
    (h : S.toSModule.IsPartialSum x s) :
    M.IsPartialSum (fun j ↦ (x j).val) s.val :=
  h.map S.subtype

/-- Characterization of partial sums in a sub-$\mathbb{S}$-module via ambient witnesses. -/
theorem subSModule_isPartialSum_iff {M : SModule.{u}} (S : SubSModule M) {k : ℕ}
    (x : Fin k → S.toSModule.obj 1) (s : S.toSModule.obj 1) :
    S.toSModule.IsPartialSum x s ↔
      ∃ z ∈ S.carrier k, (∀ j : Fin k, M.map (SegalGammaOp.coordProj k j) z = (x j).val) ∧
        M.map (SegalGammaOp.foldMap k) z = s.val :=
  ⟨fun ⟨⟨z, hz⟩, hx, hs⟩ ↦ ⟨z, hz, fun j ↦ congrArg Subtype.val (hx j), congrArg Subtype.val hs⟩,
   fun ⟨z, hz, hx, hs⟩ ↦ ⟨⟨z, hz⟩, fun j ↦ Subtype.ext (hx j), Subtype.ext hs⟩⟩

/-- Empty partial sums characterize the level-$1$ basepoint. -/
theorem isPartialSum_zero_iff (M : SModule.{u}) (x : Fin 0 → M.obj 1) (s : M.obj 1) :
    M.IsPartialSum x s ↔ s = M.zero 1 :=
  ⟨fun ⟨z, _, hs⟩ ↦ by rw [← hs, SegalGammaOp.foldMap_zero, M.map_zeroHom],
   fun h ↦ ⟨M.zero 0, fun j ↦ Fin.elim0 j, by simp [h]⟩⟩

/-- Unary partial sums characterize equality at coordinate $0$. -/
theorem isPartialSum_one_iff (M : SModule.{u}) (x : Fin 1 → M.obj 1) (s : M.obj 1) :
    M.IsPartialSum x s ↔ s = x 0 := by
  refine ⟨fun ⟨z, hx, hs⟩ ↦ ?_, fun h ↦ ⟨x 0, fun j ↦ ?_, by simp [h]⟩⟩
  · have h0 := hx 0
    rw [SegalGammaOp.coordProj_one, M.map_id] at h0
    rw [SegalGammaOp.foldMap_one, M.map_id] at hs
    exact hs.symm.trans h0
  · rw [Subsingleton.elim j 0, SegalGammaOp.coordProj_one, M.map_id]

/-- In the sphere $\mathbb{S}$-module $\mathbb{S}$, the pair $(1, 0) \in \mathbb{S}(1_+)^2$ admits
$1 \in \mathbb{S}(1_+)$ as a partial sum. -/
theorem isPartialSum_sphereSModule_one_zero :
    sphereSModule.IsPartialSum (Fin.cases (1 : Fin 2) (fun _ : Fin 1 ↦ (0 : Fin 2))) (1 : Fin 2) :=
  ⟨(1 : Fin 3), Fin.cases rfl fun j' ↦ by rw [Subsingleton.elim j' 0]; rfl, rfl⟩

/-- In the sphere $\mathbb{S}$-module $\mathbb{S}$, the pair $(1, 1) \in \mathbb{S}(1_+)^2$ admits
no partial sum $s \in \mathbb{S}(1_+)$. -/
theorem not_isPartialSum_sphereSModule_one_one (s : sphereSModule.obj 1) :
    ¬ sphereSModule.IsPartialSum (fun _ : Fin 2 ↦ (1 : Fin 2)) s := by
  rintro ⟨z, hx, _⟩
  have h0 : SegalGammaOp.coordProj 2 0 z = (1 : Fin 2) := hx 0
  have h1 : SegalGammaOp.coordProj 2 1 z = (1 : Fin 2) := hx 1
  rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨j, rfl⟩
  · exact Fin.zero_ne_one h0
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact Fin.zero_ne_one h1
    · rw [Subsingleton.elim j' 0] at h0
      exact Fin.zero_ne_one h0

/-- Non-vacuity witness: the sphere $\mathbb{S}$-module $\mathbb{S}$ has a nontrivial level-$1$
carrier and admits a pair with distinct coordinates possessing a partial sum. -/
theorem exists_isPartialSum_sphereSModule :
    Nontrivial (sphereSModule.obj 1) ∧
      ∃ (x : Fin 2 → sphereSModule.obj 1) (s : sphereSModule.obj 1),
        x 0 ≠ x 1 ∧ sphereSModule.IsPartialSum x s :=
  ⟨⟨⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one⟩⟩, _, _, Fin.zero_ne_one.symm,
    isPartialSum_sphereSModule_one_zero⟩

/-- Non-tautology witness: the sphere $\mathbb{S}$-module $\mathbb{S}$ has a nontrivial level-$1$
carrier and admits a pair possessing no partial sum. -/
theorem exists_not_isPartialSum_sphereSModule :
    Nontrivial (sphereSModule.obj 1) ∧
      ∃ x : Fin 2 → sphereSModule.obj 1,
        ∀ s : sphereSModule.obj 1, ¬ sphereSModule.IsPartialSum x s :=
  ⟨⟨⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one⟩⟩, _, not_isPartialSum_sphereSModule_one_one⟩

end SModule

end SModules
