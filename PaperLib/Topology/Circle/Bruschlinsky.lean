module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Topology.Circle.Degree

/-!
# Free Homotopy Cohomotopy Groups, Phase Lifts, and Eilenberg's Criterion

For topological spaces `X` and `Y`, free homotopy `ContinuousMap.Homotopic` is an equivalence
relation on `C(X, Y)` whose quotient `ContinuousMap.Homotopic.Quotient X Y` represents `[X, Y]`.
When `G` is a topological group, pointwise operations endow `ContinuousMap.Homotopic.Quotient X G`
with a group (or commutative group) structure contravariantly functorial in `X`, homotopy
equivalences `X ≃ₕ X'` induce group isomorphisms, and `[X, Y]` is a subsingleton whenever `X` is
contractible and `Y` is path-connected.

For the unit circle `Circle` and `Circle.exp : C(ℝ, Circle)`, this module defines
`ContinuousMap.HasPhaseLift`, proves its algebraic closure laws, homotopy invariance, uniqueness up
to `2πℤ` on preconnected spaces, slit-plane and point-avoiding criteria, the global antipodal-free
homotopy theorem (`ContinuousMap.homotopic_circle_of_forall_ne_neg`), Eilenberg's global equivalence
(`ContinuousMap.hasPhaseLift_tfae`), exactness of the exponential sequence
(`Circle.range_expPostcompHom`), vanishing on locally path-connected simply connected spaces, and
explicit `[Nontrivial]` witnesses on `X = Circle`.

## Main declarations

- `ContinuousMap.Homotopy.mul`, `ContinuousMap.Homotopy.inv`, `ContinuousMap.Homotopy.div`,
  `ContinuousMap.Homotopy.pow`, `ContinuousMap.Homotopy.zpow`, `ContinuousMap.Homotopic.mul`,
  `ContinuousMap.Homotopic.inv`, `ContinuousMap.Homotopic.div`, `ContinuousMap.Homotopic.pow`,
  `ContinuousMap.Homotopic.zpow`: pointwise algebraic operations on homotopies and free homotopy.
- `ContinuousMap.Homotopic.setoid`, `ContinuousMap.Homotopic.Quotient`,
  `ContinuousMap.Homotopic.Quotient.mk`, `ContinuousMap.Homotopic.Quotient.compLeft`,
  `ContinuousMap.Homotopic.Quotient.compRight`: free homotopy quotient `[X, Y]` and functoriality.
- `ContinuousMap.HomotopyEquiv.homotopicQuotientEquivLeft`,
  `ContinuousMap.HomotopyEquiv.homotopicQuotientEquivRight`,
  `ContinuousMap.HomotopyEquiv.homotopicQuotientMulEquivLeft`: bijections and group isomorphisms
  induced by homotopy equivalences.
- `ContinuousMap.Homotopic.Quotient.instGroup`, `ContinuousMap.Homotopic.Quotient.instCommGroup`,
  `ContinuousMap.Homotopic.Quotient.mkMulHom`, `ContinuousMap.Homotopic.Quotient.precompMulHom`,
  `ContinuousMap.Homotopic.Quotient.instSubsingletonOfContractibleSpace`: cohomotopy group
  structure, functorial homomorphisms, and contractible-domain vanishing.
- `ContinuousMap.HasPhaseLift`, `ContinuousMap.HasPhaseLift.phaseLift`,
  `ContinuousMap.Homotopic.hasPhaseLift_iff`,
  `ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq`,
  `ContinuousMap.hasPhaseLift_of_mapsTo_slitPlane`, `ContinuousMap.hasPhaseLift_of_forall_ne`,
  `ContinuousMap.homotopic_circle_of_forall_ne_neg`: phase lifts and antipodal-free homotopy.
- `ContinuousMap.hasPhaseLift_iff_nullhomotopic`, `ContinuousMap.hasPhaseLift_iff_homotopic_one`,
  `ContinuousMap.hasPhaseLift_iff_hasContinuousLogOn`, `ContinuousMap.hasPhaseLift_tfae`,
  `Circle.expPostcompHom`, `Circle.range_expPostcompHom`: Eilenberg's criterion and exactness.
- `ContinuousMap.hasPhaseLift_of_simplyConnectedSpace`,
  `ContinuousMap.Homotopic.Quotient.instSubsingletonCircleOfSimplyConnectedSpace`,
  `ContinuousMap.exists_hasPhaseLift_circle`, `ContinuousMap.not_hasPhaseLift_id_circle`,
  `ContinuousMap.exists_not_hasPhaseLift_circle`,
  `ContinuousMap.Homotopic.Quotient.instNontrivialCircle`: simply connected vanishing and
  non-vacuity / non-triviality witnesses on `Circle`.
-/

@[expose] public section

open scoped ContinuousMap unitInterval

namespace ContinuousMap

/-! ### Pointwise algebraic operations on homotopies and free homotopy relations -/

namespace Homotopy

section Algebraic

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- The pointwise product of two homotopies into a space with continuous multiplication. -/
def mul [Mul G] [ContinuousMul G] {f₀ f₁ g₀ g₁ : C(X, G)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) : (f₀ * g₀).Homotopy (f₁ * g₁) where
  toContinuousMap := F.toContinuousMap * F'.toContinuousMap
  map_zero_left x := by simp
  map_one_left x := by simp

theorem mul_def [Mul G] [ContinuousMul G] {f₀ f₁ g₀ g₁ : C(X, G)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) :
    (F.mul F').toContinuousMap = F.toContinuousMap * F'.toContinuousMap := rfl

@[simp, grind =] theorem mul_apply [Mul G] [ContinuousMul G] {f₀ f₁ g₀ g₁ : C(X, G)}
    (F : f₀.Homotopy f₁) (F' : g₀.Homotopy g₁) (p : I × X) : F.mul F' p = F p * F' p := rfl

/-- The pointwise inverse of a homotopy into a space with continuous inversion. -/
def inv [Inv G] [ContinuousInv G] {f₀ f₁ : C(X, G)} (F : f₀.Homotopy f₁) :
    f₀⁻¹.Homotopy f₁⁻¹ where
  toContinuousMap := F.toContinuousMap⁻¹
  map_zero_left x := by simp
  map_one_left x := by simp

theorem inv_def [Inv G] [ContinuousInv G] {f₀ f₁ : C(X, G)} (F : f₀.Homotopy f₁) :
    F.inv.toContinuousMap = F.toContinuousMap⁻¹ := rfl

@[simp, grind =] theorem inv_apply [Inv G] [ContinuousInv G] {f₀ f₁ : C(X, G)}
    (F : f₀.Homotopy f₁) (p : I × X) : F.inv p = (F p)⁻¹ := rfl

/-- The pointwise quotient of two homotopies into a space with continuous division. -/
def div [Div G] [ContinuousDiv G] {f₀ f₁ g₀ g₁ : C(X, G)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) : (f₀ / g₀).Homotopy (f₁ / g₁) where
  toContinuousMap := F.toContinuousMap / F'.toContinuousMap
  map_zero_left x := by simp
  map_one_left x := by simp

theorem div_def [Div G] [ContinuousDiv G] {f₀ f₁ g₀ g₁ : C(X, G)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) :
    (F.div F').toContinuousMap = F.toContinuousMap / F'.toContinuousMap := rfl

@[simp, grind =] theorem div_apply [Div G] [ContinuousDiv G] {f₀ f₁ g₀ g₁ : C(X, G)}
    (F : f₀.Homotopy f₁) (F' : g₀.Homotopy g₁) (p : I × X) : F.div F' p = F p / F' p := rfl

/-- The pointwise natural-number power of a homotopy into a topological monoid. -/
def pow [Monoid G] [ContinuousMul G] {f₀ f₁ : C(X, G)} (F : f₀.Homotopy f₁) (n : ℕ) :
    (f₀ ^ n).Homotopy (f₁ ^ n) where
  toContinuousMap := F.toContinuousMap ^ n
  map_zero_left x := by simp
  map_one_left x := by simp

theorem pow_def [Monoid G] [ContinuousMul G] {f₀ f₁ : C(X, G)} (F : f₀.Homotopy f₁) (n : ℕ) :
    (F.pow n).toContinuousMap = F.toContinuousMap ^ n := rfl

@[simp, grind =] theorem pow_apply [Monoid G] [ContinuousMul G] {f₀ f₁ : C(X, G)}
    (F : f₀.Homotopy f₁) (n : ℕ) (p : I × X) : F.pow n p = F p ^ n := rfl

/-- The pointwise integer power of a homotopy into a topological group. -/
def zpow [Group G] [IsTopologicalGroup G] {f₀ f₁ : C(X, G)} (F : f₀.Homotopy f₁) (z : ℤ) :
    (f₀ ^ z).Homotopy (f₁ ^ z) where
  toContinuousMap := F.toContinuousMap ^ z
  map_zero_left x := by simp
  map_one_left x := by simp

theorem zpow_def [Group G] [IsTopologicalGroup G] {f₀ f₁ : C(X, G)} (F : f₀.Homotopy f₁)
    (z : ℤ) : (F.zpow z).toContinuousMap = F.toContinuousMap ^ z := rfl

@[simp, grind =] theorem zpow_apply [Group G] [IsTopologicalGroup G] {f₀ f₁ : C(X, G)}
    (F : f₀.Homotopy f₁) (z : ℤ) (p : I × X) : F.zpow z p = F p ^ z := rfl

end Algebraic

end Homotopy

namespace Homotopic

section Algebraic

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- Pointwise multiplication of continuous maps into a space with continuous multiplication
preserves free homotopy. -/
theorem mul [Mul G] [ContinuousMul G] {f₀ f₁ g₀ g₁ : C(X, G)} (hf : f₀.Homotopic f₁)
    (hg : g₀.Homotopic g₁) : (f₀ * g₀).Homotopic (f₁ * g₁) :=
  hf.map2 Homotopy.mul hg

/-- Pointwise inversion of continuous maps into a space with continuous inversion preserves free
homotopy. -/
theorem inv [Inv G] [ContinuousInv G] {f₀ f₁ : C(X, G)} (hf : f₀.Homotopic f₁) :
    f₀⁻¹.Homotopic f₁⁻¹ :=
  hf.map Homotopy.inv

/-- Pointwise division of continuous maps into a space with continuous division preserves free
homotopy. -/
theorem div [Div G] [ContinuousDiv G] {f₀ f₁ g₀ g₁ : C(X, G)} (hf : f₀.Homotopic f₁)
    (hg : g₀.Homotopic g₁) : (f₀ / g₀).Homotopic (f₁ / g₁) :=
  hf.map2 Homotopy.div hg

/-- Pointwise natural-number powers of continuous maps into a topological monoid preserve free
homotopy. -/
theorem pow [Monoid G] [ContinuousMul G] {f₀ f₁ : C(X, G)} (hf : f₀.Homotopic f₁) (n : ℕ) :
    (f₀ ^ n).Homotopic (f₁ ^ n) :=
  hf.map fun F ↦ F.pow n

/-- Pointwise integer powers of continuous maps into a topological group preserve free homotopy. -/
theorem zpow [Group G] [IsTopologicalGroup G] {f₀ f₁ : C(X, G)} (hf : f₀.Homotopic f₁) (z : ℤ) :
    (f₀ ^ z).Homotopic (f₁ ^ z) :=
  hf.map fun F ↦ F.zpow z

end Algebraic

/-! ### The free homotopy quotient `[X, Y]` and its functoriality -/

/-- The equivalence relation `ContinuousMap.Homotopic` on `C(X, Y)` packaged as a `Setoid`. -/
@[instance_reducible]
def setoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Setoid C(X, Y) :=
  ⟨Homotopic, equivalence⟩

theorem setoid_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    setoid X Y = ⟨Homotopic, equivalence⟩ := rfl

@[simp, grind =] theorem setoid_r_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} : (setoid X Y).r f g ↔ f.Homotopic g := Iff.rfl

/-- The quotient `[X, Y]` of `C(X, Y)` by free homotopy `ContinuousMap.Homotopic`. -/
def Quotient (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  _root_.Quotient (setoid X Y)

theorem quotient_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Quotient X Y = _root_.Quotient (setoid X Y) := rfl

namespace Quotient

section Basic

variable {X X' X'' Y Y' Y'' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Y'']

/-- The free homotopy class `[f]` of a continuous map `f : C(X, Y)`. -/
def mk (f : C(X, Y)) : Quotient X Y := _root_.Quotient.mk (setoid X Y) f

theorem mk_def (f : C(X, Y)) : mk f = _root_.Quotient.mk (setoid X Y) f := rfl

/-- When `Y` is inhabited, `[X, Y]` is inhabited by the class of the default constant map. -/
instance instInhabited [Inhabited Y] : Inhabited (Quotient X Y) := ⟨mk default⟩

/-- When `Y` is nonempty, `[X, Y]` is nonempty. -/
instance instNonempty [Nonempty Y] : Nonempty (Quotient X Y) :=
  Nonempty.map (fun y ↦ mk (.const X y)) inferInstance

/-- Two continuous maps represent the same class in `[X, Y]` if and only if they are freely
homotopic. -/
@[simp, grind =] theorem eq {f g : C(X, Y)} : mk f = mk g ↔ f.Homotopic g := _root_.Quotient.eq

/-- Two continuous maps with the same class in `[X, Y]` are freely homotopic. -/
theorem exact {f g : C(X, Y)} (h : mk f = mk g) : f.Homotopic g := eq.mp h

/-- Freely homotopic continuous maps represent the same class in `[X, Y]`. -/
theorem sound {f g : C(X, Y)} (h : f.Homotopic g) : mk f = mk g := eq.mpr h

/-- The canonical projection `C(X, Y) → ContinuousMap.Homotopic.Quotient X Y` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (X := X) (Y := Y)) :=
  _root_.Quotient.mk_surjective

/-- Quotient induction principle for `ContinuousMap.Homotopic.Quotient`. -/
@[induction_eliminator]
protected theorem ind {motive : Quotient X Y → Prop} (h : ∀ f : C(X, Y), motive (mk f))
    (q : Quotient X Y) : motive q :=
  _root_.Quotient.ind h q

/-- Two-variable quotient induction principle for `ContinuousMap.Homotopic.Quotient`. -/
@[elab_as_elim]
protected theorem ind₂ {motive : Quotient X Y → Quotient X' Y' → Prop}
    (h : ∀ (f : C(X, Y)) (g : C(X', Y')), motive (mk f) (mk g))
    (q₁ : Quotient X Y) (q₂ : Quotient X' Y') : motive q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

/-- Contravariant precomposition `[X, Y] → [X', Y]` along a continuous map `φ : C(X', X)`. -/
def compLeft (φ : C(X', X)) : Quotient X Y → Quotient X' Y :=
  _root_.Quotient.map (fun f ↦ f.comp φ) fun _ _ h ↦ Homotopic.comp h (.refl φ)

theorem compLeft_def (φ : C(X', X)) :
    compLeft (Y := Y) φ =
      _root_.Quotient.map (fun f ↦ f.comp φ) fun _ _ h ↦ Homotopic.comp h (.refl φ) := rfl

@[simp, grind =] theorem compLeft_mk (φ : C(X', X)) (f : C(X, Y)) :
    compLeft φ (mk f) = mk (f.comp φ) := rfl

@[simp, grind =] theorem compLeft_id (q : Quotient X Y) : compLeft (.id X) q = q := by
  induction q with | h f => simp

/-- Contravariant composition law for `ContinuousMap.Homotopic.Quotient.compLeft`. -/
theorem compLeft_comp (φ : C(X', X)) (φ' : C(X'', X')) (q : Quotient X Y) :
    compLeft (φ.comp φ') q = compLeft φ' (compLeft φ q) := by
  induction q with | h f => rfl

/-- Freely homotopic maps induce the same pullback on `ContinuousMap.Homotopic.Quotient`. -/
theorem compLeft_congr {φ₁ φ₂ : C(X', X)} (h : φ₁.Homotopic φ₂) (q : Quotient X Y) :
    compLeft φ₁ q = compLeft φ₂ q := by
  induction q with | h f => exact sound ((Homotopic.refl f).comp h)

/-- Covariant postcomposition `[X, Y] → [X, Y']` along a continuous map `ψ : C(Y, Y')`. -/
def compRight (ψ : C(Y, Y')) : Quotient X Y → Quotient X Y' :=
  _root_.Quotient.map (fun f ↦ ψ.comp f) fun _ _ h ↦ (Homotopic.refl ψ).comp h

theorem compRight_def (ψ : C(Y, Y')) :
    compRight (X := X) ψ =
      _root_.Quotient.map (fun f ↦ ψ.comp f) fun _ _ h ↦ (Homotopic.refl ψ).comp h := rfl

@[simp, grind =] theorem compRight_mk (ψ : C(Y, Y')) (f : C(X, Y)) :
    compRight ψ (mk f) = mk (ψ.comp f) := rfl

@[simp, grind =] theorem compRight_id (q : Quotient X Y) : compRight (.id Y) q = q := by
  induction q with | h f => simp

/-- Covariant composition law for `ContinuousMap.Homotopic.Quotient.compRight`. -/
theorem compRight_comp (ψ' : C(Y', Y'')) (ψ : C(Y, Y')) (q : Quotient X Y) :
    compRight (ψ'.comp ψ) q = compRight ψ' (compRight ψ q) := by
  induction q with | h f => rfl

/-- Freely homotopic target maps induce the same pushforward on `[X, Y]`. -/
theorem compRight_congr {ψ₁ ψ₂ : C(Y, Y')} (h : ψ₁.Homotopic ψ₂) (q : Quotient X Y) :
    compRight ψ₁ q = compRight ψ₂ q := by
  induction q with | h f => exact sound (h.comp (.refl f))

/-- Precomposition and postcomposition commute on `ContinuousMap.Homotopic.Quotient`. -/
theorem compRight_compLeft (φ : C(X', X)) (ψ : C(Y, Y')) (q : Quotient X Y) :
    compRight ψ (compLeft φ q) = compLeft φ (compRight ψ q) := by
  induction q with | h f => rfl

end Basic

/-! ### Cohomotopy group structure for topological-group targets -/

section Group

variable {X X' X'' G : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Pointwise multiplication, inversion, and powers endow `[X, G]` with a group structure whenever
`G` is a topological group. -/
instance instGroup : Group (Quotient X G) where
  one := mk 1
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ hf _ _ hg ↦ Homotopic.mul hf hg
  inv := _root_.Quotient.map (·⁻¹) fun _ _ hf ↦ Homotopic.inv hf
  div := _root_.Quotient.map₂ (· / ·) fun _ _ hf _ _ hg ↦ Homotopic.div hf hg
  npow n := _root_.Quotient.map (· ^ n) fun _ _ hf ↦ Homotopic.pow hf n
  zpow z := _root_.Quotient.map (· ^ z) fun _ _ hf ↦ Homotopic.zpow hf z
  mul_assoc q₁ q₂ q₃ := by
    induction q₁, q₂ using Quotient.ind₂ with | h f g =>
    induction q₃ with | h k => exact congrArg mk (mul_assoc f g k)
  one_mul q := by induction q with | h f => exact congrArg mk (one_mul f)
  mul_one q := by induction q with | h f => exact congrArg mk (mul_one f)
  inv_mul_cancel q := by induction q with | h f => exact congrArg mk (inv_mul_cancel f)
  div_eq_mul_inv q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with | h f g => exact congrArg mk (div_eq_mul_inv f g)
  npow_zero q := by induction q with | h f => exact congrArg mk (pow_zero f)
  npow_succ n q := by induction q with | h f => exact congrArg mk (pow_succ f n)
  zpow_zero' q := by induction q with | h f => exact congrArg mk (zpow_zero f)
  zpow_succ' n q := by induction q with | h f => exact congrArg mk (DivInvMonoid.zpow_succ' n f)
  zpow_neg' n q := by induction q with | h f => exact congrArg mk (DivInvMonoid.zpow_neg' n f)

@[simp, grind =] theorem mk_one : mk (1 : C(X, G)) = 1 := rfl

@[simp, grind =] theorem mk_mul (f g : C(X, G)) : mk (f * g) = mk f * mk g := rfl

@[simp, grind =] theorem mk_inv (f : C(X, G)) : mk f⁻¹ = (mk f)⁻¹ := rfl

@[simp, grind =] theorem mk_div (f g : C(X, G)) : mk (f / g) = mk f / mk g := rfl

@[simp, grind =] theorem mk_pow (f : C(X, G)) (n : ℕ) : mk (f ^ n) = mk f ^ n := rfl

@[simp, grind =] theorem mk_zpow (f : C(X, G)) (z : ℤ) : mk (f ^ z) = mk f ^ z := rfl

/-- A continuous map into a topological group represents `1` in `[X, G]` if and only if it is
freely homotopic to the constant map `1`. -/
theorem mk_eq_one_iff {f : C(X, G)} : mk f = 1 ↔ f.Homotopic 1 := eq

variable (X G) in
/-- The canonical quotient group homomorphism `C(X, G) →* [X, G]` sending `f` to `[f]`. -/
def mkMulHom : C(X, G) →* Quotient X G where
  toFun := mk
  map_one' := rfl
  map_mul' _ _ := rfl

variable (X G) in
theorem mkMulHom_def : ⇑(mkMulHom X G) = mk := rfl

@[simp, grind =] theorem mkMulHom_apply (f : C(X, G)) : mkMulHom X G f = mk f := rfl

/-- The quotient homomorphism `ContinuousMap.Homotopic.Quotient.mkMulHom X G` is surjective. -/
theorem mkMulHom_surjective : Function.Surjective (mkMulHom X G) := mk_surjective

/-- Contravariant precomposition `[X, G] →* [X', G]` as a group homomorphism when `G` is a
topological group. -/
def precompMulHom (φ : C(X', X)) : Quotient X G →* Quotient X' G where
  toFun := compLeft φ
  map_one' := rfl
  map_mul' q₁ q₂ := by induction q₁, q₂ using Quotient.ind₂ with | h f g => rfl

theorem precompMulHom_def (φ : C(X', X)) : ⇑(precompMulHom (G := G) φ) = compLeft φ := rfl

theorem precompMulHom_apply (φ : C(X', X)) (q : Quotient X G) :
    precompMulHom φ q = compLeft φ q := rfl

@[simp, grind =] theorem precompMulHom_mk (φ : C(X', X)) (f : C(X, G)) :
    precompMulHom φ (mk f) = mk (f.comp φ) := rfl

@[simp, grind =] theorem precompMulHom_id :
    precompMulHom (G := G) (.id X) = MonoidHom.id (Quotient X G) := by
  ext q; exact compLeft_id q

/-- Contravariant functoriality of `ContinuousMap.Homotopic.Quotient.precompMulHom`. -/
theorem precompMulHom_comp (φ : C(X', X)) (φ' : C(X'', X')) :
    precompMulHom (G := G) (φ.comp φ') = (precompMulHom φ').comp (precompMulHom φ) := by
  ext q; exact compLeft_comp φ φ' q

/-- Homotopic domain maps induce equal group homomorphisms on `[X, G]`. -/
theorem precompMulHom_congr {φ₁ φ₂ : C(X', X)} (h : φ₁.Homotopic φ₂) :
    precompMulHom (G := G) φ₁ = precompMulHom φ₂ := by
  ext q; exact compLeft_congr h q

end Group

section CommGroup

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [CommGroup G]
  [IsTopologicalGroup G]

/-- Pointwise multiplication endows `[X, G]` with a commutative group structure whenever `G` is a
commutative topological group. -/
instance instCommGroup : CommGroup (Quotient X G) where
  __ := instGroup
  mul_comm q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with | h f g => exact congrArg mk (mul_comm f g)

end CommGroup

end Quotient

end Homotopic

/-! ### Equivalences on free homotopy quotients induced by homotopy equivalences -/

namespace HomotopyEquiv

section Set

variable {X X' X'' Y Y' Y'' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Y'']

/-- A homotopy equivalence `h : X ≃ₕ X'` induces a bijection `[X', Y] ≃ [X, Y]` by
precomposition. -/
def homotopicQuotientEquivLeft (h : X ≃ₕ X') :
    Homotopic.Quotient X' Y ≃ Homotopic.Quotient X Y where
  toFun := Homotopic.Quotient.compLeft h.toFun
  invFun := Homotopic.Quotient.compLeft h.invFun
  left_inv q := by
    rw [← Homotopic.Quotient.compLeft_comp, Homotopic.Quotient.compLeft_congr h.right_inv,
      Homotopic.Quotient.compLeft_id]
  right_inv q := by
    rw [← Homotopic.Quotient.compLeft_comp, Homotopic.Quotient.compLeft_congr h.left_inv,
      Homotopic.Quotient.compLeft_id]

theorem homotopicQuotientEquivLeft_def (h : X ≃ₕ X') :
    ⇑(h.homotopicQuotientEquivLeft (Y := Y)) = Homotopic.Quotient.compLeft h.toFun := rfl

@[simp, grind =] theorem homotopicQuotientEquivLeft_apply (h : X ≃ₕ X')
    (q : Homotopic.Quotient X' Y) :
    h.homotopicQuotientEquivLeft q = Homotopic.Quotient.compLeft h.toFun q := rfl

@[simp, grind =] theorem homotopicQuotientEquivLeft_symm_apply (h : X ≃ₕ X')
    (q : Homotopic.Quotient X Y) :
    h.homotopicQuotientEquivLeft.symm q = Homotopic.Quotient.compLeft h.invFun q := rfl

/-- The identity homotopy equivalence induces the identity bijection on `[X, Y]`. -/
@[simp] theorem homotopicQuotientEquivLeft_refl :
    (HomotopyEquiv.refl X).homotopicQuotientEquivLeft (Y := Y) = Equiv.refl _ := by
  ext q; exact Homotopic.Quotient.compLeft_id q

/-- Composition of homotopy equivalences corresponds to contravariant composition of bijections on
`[X, Y]`. -/
theorem homotopicQuotientEquivLeft_trans (h₁ : X ≃ₕ X') (h₂ : X' ≃ₕ X'') :
    (h₁.trans h₂).homotopicQuotientEquivLeft (Y := Y) =
      h₂.homotopicQuotientEquivLeft.trans h₁.homotopicQuotientEquivLeft := by
  ext q; exact Homotopic.Quotient.compLeft_comp h₂.toFun h₁.toFun q

/-- A homotopy equivalence `k : Y ≃ₕ Y'` induces a bijection `[X, Y] ≃ [X, Y']` by
postcomposition. -/
def homotopicQuotientEquivRight (k : Y ≃ₕ Y') :
    Homotopic.Quotient X Y ≃ Homotopic.Quotient X Y' where
  toFun := Homotopic.Quotient.compRight k.toFun
  invFun := Homotopic.Quotient.compRight k.invFun
  left_inv q := by
    rw [← Homotopic.Quotient.compRight_comp, Homotopic.Quotient.compRight_congr k.left_inv,
      Homotopic.Quotient.compRight_id]
  right_inv q := by
    rw [← Homotopic.Quotient.compRight_comp, Homotopic.Quotient.compRight_congr k.right_inv,
      Homotopic.Quotient.compRight_id]

theorem homotopicQuotientEquivRight_def (k : Y ≃ₕ Y') :
    ⇑(k.homotopicQuotientEquivRight (X := X)) = Homotopic.Quotient.compRight k.toFun := rfl

@[simp, grind =] theorem homotopicQuotientEquivRight_apply (k : Y ≃ₕ Y')
    (q : Homotopic.Quotient X Y) :
    k.homotopicQuotientEquivRight q = Homotopic.Quotient.compRight k.toFun q := rfl

@[simp, grind =] theorem homotopicQuotientEquivRight_symm_apply (k : Y ≃ₕ Y')
    (q : Homotopic.Quotient X Y') :
    k.homotopicQuotientEquivRight.symm q = Homotopic.Quotient.compRight k.invFun q := rfl

/-- The identity target homotopy equivalence induces the identity bijection on `[X, Y]`. -/
@[simp] theorem homotopicQuotientEquivRight_refl :
    (HomotopyEquiv.refl Y).homotopicQuotientEquivRight (X := X) = Equiv.refl _ := by
  ext q; exact Homotopic.Quotient.compRight_id q

/-- Composition of target homotopy equivalences corresponds to covariant composition of bijections
on `[X, Y]`. -/
theorem homotopicQuotientEquivRight_trans (k₁ : Y ≃ₕ Y') (k₂ : Y' ≃ₕ Y'') :
    (k₁.trans k₂).homotopicQuotientEquivRight (X := X) =
      k₁.homotopicQuotientEquivRight.trans k₂.homotopicQuotientEquivRight := by
  ext q; exact Homotopic.Quotient.compRight_comp k₂.toFun k₁.toFun q

end Set

section Group

variable {X X' X'' G : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- A homotopy equivalence `h : X ≃ₕ X'` induces a group isomorphism `[X', G] ≃* [X, G]` for any
topological group `G`. -/
def homotopicQuotientMulEquivLeft (h : X ≃ₕ X') :
    Homotopic.Quotient X' G ≃* Homotopic.Quotient X G where
  __ := h.homotopicQuotientEquivLeft
  map_mul' q₁ q₂ := (Homotopic.Quotient.precompMulHom h.toFun).map_mul q₁ q₂

theorem homotopicQuotientMulEquivLeft_def (h : X ≃ₕ X') :
    (h.homotopicQuotientMulEquivLeft (G := G)).toEquiv = h.homotopicQuotientEquivLeft := rfl

@[simp, grind =] theorem homotopicQuotientMulEquivLeft_apply (h : X ≃ₕ X')
    (q : Homotopic.Quotient X' G) :
    h.homotopicQuotientMulEquivLeft q = Homotopic.Quotient.precompMulHom h.toFun q := rfl

@[simp, grind =] theorem homotopicQuotientMulEquivLeft_symm_apply (h : X ≃ₕ X')
    (q : Homotopic.Quotient X G) :
    h.homotopicQuotientMulEquivLeft.symm q = Homotopic.Quotient.precompMulHom h.invFun q := rfl

/-- The identity homotopy equivalence induces the identity group isomorphism on `[X, G]`. -/
@[simp] theorem homotopicQuotientMulEquivLeft_refl :
    (HomotopyEquiv.refl X).homotopicQuotientMulEquivLeft (G := G) = MulEquiv.refl _ := by
  ext q; exact Homotopic.Quotient.compLeft_id q

/-- Composition of homotopy equivalences corresponds to contravariant composition of group
isomorphisms on `[X, G]`. -/
theorem homotopicQuotientMulEquivLeft_trans (h₁ : X ≃ₕ X') (h₂ : X' ≃ₕ X'') :
    (h₁.trans h₂).homotopicQuotientMulEquivLeft (G := G) =
      h₂.homotopicQuotientMulEquivLeft.trans h₁.homotopicQuotientMulEquivLeft := by
  ext q; exact Homotopic.Quotient.compLeft_comp h₂.toFun h₁.toFun q

end Group

end HomotopyEquiv

/-! ### Contractible-domain vanishing -/

section Contractible

/-- Any two continuous maps from a contractible space into a path-connected space are freely
homotopic. -/
theorem homotopic_of_contractibleSpace_bruschlinsky {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [PathConnectedSpace Y] (f g : C(X, Y)) :
    f.Homotopic g := by
  obtain ⟨x₀, hx₀⟩ := id_nullhomotopic X
  have hf : f.Homotopic (.const X (f x₀)) := by simpa using (Homotopic.refl f).comp hx₀
  have hg : g.Homotopic (.const X (g x₀)) := by simpa using (Homotopic.refl g).comp hx₀
  let γ := PathConnectedSpace.somePath (f x₀) (g x₀)
  have hconst : (ContinuousMap.const X (f x₀)).Homotopic (.const X (g x₀)) :=
    ⟨{ toFun := fun p ↦ γ p.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ ↦ γ.source
       map_one_left := fun _ ↦ γ.target }⟩
  exact hf.trans (hconst.trans hg.symm)

namespace Homotopic.Quotient

/-- When `X` is contractible and `Y` is path-connected, `[X, Y]` is a subsingleton. -/
instance instSubsingletonOfContractibleSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [PathConnectedSpace Y] :
    Subsingleton (Quotient X Y) where
  allEq q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with | h f g =>
    exact sound (homotopic_of_contractibleSpace_bruschlinsky f g)

/-- When `X` is contractible and `G` is a path-connected topological group, every element of
`[X, G]` equals `1`. -/
theorem eq_one_of_contractibleSpace {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [ContractibleSpace X] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
    (q : Quotient X G) : q = 1 :=
  Subsingleton.elim q 1

end Homotopic.Quotient

end Contractible

/-! ### Continuous real phase lifts along `Circle.exp` -/

section PhaseLift

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- A continuous map `f : C(X, Circle)` admits a continuous real phase lift if
`Circle.exp.comp θ = f` for some `θ : C(X, ℝ)`. -/
def HasPhaseLift (f : C(X, Circle)) : Prop := ∃ θ : C(X, ℝ), Circle.exp.comp θ = f

theorem hasPhaseLift_def (f : C(X, Circle)) :
    f.HasPhaseLift = (∃ θ : C(X, ℝ), Circle.exp.comp θ = f) := rfl

/-- Pointwise characterization of `ContinuousMap.HasPhaseLift`. -/
@[simp, grind =] theorem hasPhaseLift_iff {f : C(X, Circle)} :
    f.HasPhaseLift ↔ ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, fun x ↦ congr($hθ x)⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, ContinuousMap.ext hθ⟩⟩

/-- A chosen continuous real phase lift `θ : C(X, ℝ)` of `f` given `hf : f.HasPhaseLift`. -/
noncomputable def HasPhaseLift.phaseLift {f : C(X, Circle)} (hf : f.HasPhaseLift) : C(X, ℝ) :=
  hf.choose

/-- Postcomposing `hf.phaseLift` with `Circle.exp` recovers `f`. -/
theorem HasPhaseLift.exp_comp_phaseLift {f : C(X, Circle)} (hf : f.HasPhaseLift) :
    Circle.exp.comp hf.phaseLift = f := hf.choose_spec

@[simp, grind =] theorem HasPhaseLift.exp_phaseLift {f : C(X, Circle)} (hf : f.HasPhaseLift)
    (x : X) : Circle.exp (hf.phaseLift x) = f x := congr($(hf.exp_comp_phaseLift) x)

/-- The constant map `1 : C(X, Circle)` admits the constant phase lift `0 : C(X, ℝ)`. -/
theorem HasPhaseLift.one : (1 : C(X, Circle)).HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨0, fun _ ↦ Circle.exp_zero⟩

/-- Every constant map `ContinuousMap.const X c` admits the constant phase lift `Complex.arg c`. -/
theorem HasPhaseLift.const (c : Circle) : (ContinuousMap.const X c).HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨ContinuousMap.const X (Complex.arg c), fun _ ↦ Circle.exp_arg c⟩

/-- Pointwise products preserve `ContinuousMap.HasPhaseLift` by adding phases. -/
theorem HasPhaseLift.mul {f g : C(X, Circle)} (hf : f.HasPhaseLift) (hg : g.HasPhaseLift) :
    (f * g).HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨hf.phaseLift + hg.phaseLift, fun x ↦ by simp⟩

/-- Pointwise inversion preserves `ContinuousMap.HasPhaseLift` by negating phases. -/
theorem HasPhaseLift.inv {f : C(X, Circle)} (hf : f.HasPhaseLift) : f⁻¹.HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨-hf.phaseLift, fun x ↦ by simp⟩

/-- Pointwise division preserves `ContinuousMap.HasPhaseLift` by subtracting phases. -/
theorem HasPhaseLift.div {f g : C(X, Circle)} (hf : f.HasPhaseLift) (hg : g.HasPhaseLift) :
    (f / g).HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨hf.phaseLift - hg.phaseLift, fun x ↦ by simp⟩

/-- Natural-number powers preserve `ContinuousMap.HasPhaseLift`. -/
theorem HasPhaseLift.pow {f : C(X, Circle)} (hf : f.HasPhaseLift) (n : ℕ) :
    (f ^ n).HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨n • hf.phaseLift, fun x ↦ by
    rw [smul_apply, Circle.exp_nsmul, hf.exp_phaseLift, pow_apply]⟩

/-- Integer powers preserve `ContinuousMap.HasPhaseLift`. -/
theorem HasPhaseLift.zpow {f : C(X, Circle)} (hf : f.HasPhaseLift) (z : ℤ) :
    (f ^ z).HasPhaseLift :=
  hasPhaseLift_iff.mpr ⟨z • hf.phaseLift, fun x ↦ by
    rw [smul_apply, Circle.exp_zsmul, hf.exp_phaseLift, pow_apply]⟩

/-- Precomposition by `g : C(X', X)` preserves `ContinuousMap.HasPhaseLift`. -/
theorem HasPhaseLift.comp {f : C(X, Circle)} (hf : f.HasPhaseLift) (g : C(X', X)) :
    (f.comp g).HasPhaseLift :=
  ⟨hf.phaseLift.comp g, by rw [← ContinuousMap.comp_assoc, hf.exp_comp_phaseLift]⟩

/-- Homotopy lifting for phase lifts along `Circle.isCoveringMap_exp`. -/
theorem HasPhaseLift.of_homotopic {f g : C(X, Circle)} (hf : f.HasPhaseLift) (h : f.Homotopic g) :
    g.HasPhaseLift := by
  obtain ⟨H⟩ := h
  have hH0 : ∀ x, H.toContinuousMap (0, x) = Circle.exp (hf.phaseLift x) :=
    fun x ↦ (H.apply_zero x).trans (hf.exp_phaseLift x).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap hf.phaseLift hH0
  refine hasPhaseLift_iff.mpr ⟨Θ.curry 1, fun x ↦ ?_⟩
  exact (congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts
    H.toContinuousMap hf.phaseLift hH0) (1, x)).trans (H.apply_one x)

/-- Free homotopy invariance of `ContinuousMap.HasPhaseLift`. -/
theorem Homotopic.hasPhaseLift_iff {f g : C(X, Circle)} (h : f.Homotopic g) :
    f.HasPhaseLift ↔ g.HasPhaseLift :=
  ⟨fun hf ↦ hf.of_homotopic h, fun hg ↦ hg.of_homotopic h.symm⟩

/-- On a preconnected space `X`, any two continuous real phase lifts of the same circle-valued map
differ pointwise by `2 * Real.pi * m` for an integer `m`. -/
theorem exists_int_forall_eq_add_of_exp_comp_eq [PreconnectedSpace X] {f : C(X, Circle)}
    {θ₁ θ₂ : C(X, ℝ)} (h₁ : Circle.exp.comp θ₁ = f) (h₂ : Circle.exp.comp θ₂ = f) :
    ∃ m : ℤ, ∀ x, θ₁ x = θ₂ x + 2 * Real.pi * m := by
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq θ₁.continuous θ₂.continuous
    fun x ↦ congr($(h₁.trans h₂.symm) x)
  exact ⟨m, fun x ↦ by rw [hm x, mul_comm]⟩

/-- Bundled uniqueness of continuous real phase lifts on a preconnected space up to
`ContinuousMap.const X (2 * Real.pi * m)`. -/
theorem exists_int_eq_add_const_of_exp_comp_eq [PreconnectedSpace X] {f : C(X, Circle)}
    {θ₁ θ₂ : C(X, ℝ)} (h₁ : Circle.exp.comp θ₁ = f) (h₂ : Circle.exp.comp θ₂ = f) :
    ∃ m : ℤ, θ₁ = θ₂ + ContinuousMap.const X (2 * Real.pi * m) := by
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_comp_eq h₁ h₂
  exact ⟨m, ContinuousMap.ext hm⟩

/-- On a nonempty preconnected space `X`, the integer winding shift `m : ℤ` relating two continuous
real phase lifts of `f` is unique. -/
theorem existsUnique_int_eq_add_const_of_exp_comp_eq [PreconnectedSpace X] [Nonempty X]
    {f : C(X, Circle)} {θ₁ θ₂ : C(X, ℝ)} (h₁ : Circle.exp.comp θ₁ = f)
    (h₂ : Circle.exp.comp θ₂ = f) :
    ∃! m : ℤ, θ₁ = θ₂ + ContinuousMap.const X (2 * Real.pi * m) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨m, hm⟩ := exists_int_eq_add_const_of_exp_comp_eq h₁ h₂
  refine ⟨m, hm, fun k hk ↦ ?_⟩
  have hx := congr($hk x₀).symm.trans congr($hm x₀)
  simp only [add_apply, ContinuousMap.const_apply, add_right_inj] at hx
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' hx

/-! ### Slit-plane lifting and the global antipodal-free homotopy theorem -/

/-- Any continuous map `f : C(X, Circle)` landing in `Complex.slitPlane` admits a continuous real
phase lift given by `Complex.arg`. -/
theorem hasPhaseLift_of_mapsTo_slitPlane {f : C(X, Circle)}
    (h : ∀ x, (f x : ℂ) ∈ Complex.slitPlane) : f.HasPhaseLift := by
  refine hasPhaseLift_iff.mpr ⟨⟨fun x ↦ Complex.arg (f x), ?_⟩, fun x ↦ Circle.exp_arg (f x)⟩
  exact continuous_iff_continuousAt.mpr fun x ↦
    ContinuousAt.comp (f := fun y : X ↦ (f y : ℂ)) (Complex.continuousAt_arg (h x)) (by fun_prop)

/-- Any continuous map `f : C(X, Circle)` omitting a point `c : Circle` admits a continuous real
phase lift. -/
theorem hasPhaseLift_of_forall_ne {f : C(X, Circle)} {c : Circle} (h : ∀ x, f x ≠ c) :
    f.HasPhaseLift := by
  let g : C(X, Circle) := f * ContinuousMap.const X (-c⁻¹)
  have hslit : ∀ x, (g x : ℂ) ∈ Complex.slitPlane := by
    intro x
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun hπ ↦ h x ?_, Circle.coe_ne_zero _⟩
    have hg : g x = -1 := by
      rw [← Circle.exp_arg (g x), hπ]
      exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    simpa [g, neg_eq_iff_eq_neg, mul_neg, mul_inv_eq_one] using hg
  have hfg : (g * ContinuousMap.const X (-c)).HasPhaseLift :=
    (hasPhaseLift_of_mapsTo_slitPlane hslit).mul (HasPhaseLift.const (-c))
  have heq : g * ContinuousMap.const X (-c) = f := by ext x; simp [g, mul_assoc]
  rwa [heq] at hfg

/-- **Global Antipodal-Free Homotopy Theorem**: two continuous maps `f, g : C(X, Circle)` on an
arbitrary topological space `X` satisfying `∀ x, f x ≠ -g x` are freely homotopic. -/
theorem homotopic_circle_of_forall_ne_neg {f g : C(X, Circle)} (h : ∀ x, f x ≠ -g x) :
    f.Homotopic g := by
  have hne : ∀ x, (f * g⁻¹) x ≠ -1 := fun x hx ↦ h x (by simpa [mul_inv_eq_iff_eq_mul] using hx)
  have hlift : (f * g⁻¹).HasPhaseLift := hasPhaseLift_of_forall_ne hne
  let θ := hlift.phaseLift
  refine ⟨{
    toFun := fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * θ p.2) * g p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun x ↦ by
      have hx : Circle.exp (θ x) = f x * (g x)⁻¹ := hlift.exp_phaseLift x
      simp [hx]
    map_one_left := fun x ↦ by simp }⟩

/-- Two continuous maps `f, g : C(X, Circle)` with `∀ x, ‖(f x : ℂ) - (g x : ℂ)‖ < 2` are never
antipodal and hence freely homotopic. -/
theorem homotopic_of_norm_sub_lt {f g : C(X, Circle)}
    (h : ∀ x, ‖(f x : ℂ) - (g x : ℂ)‖ < 2) : f.Homotopic g := by
  refine homotopic_circle_of_forall_ne_neg fun x hneg ↦ (h x).ne ?_
  have h2 : -(g x : ℂ) - (g x : ℂ) = (-2 : ℂ) * (g x : ℂ) := by ring
  rw [hneg, Circle.coe_neg, h2, norm_mul, Circle.norm_coe]
  norm_num

/-! ### Eilenberg's criterion: phase lifts, nullhomotopy, and continuous logarithms -/

/-- A circle-valued map with a continuous phase lift is freely homotopic to `1` via linear scaling
of the phase. -/
theorem HasPhaseLift.homotopic_one {f : C(X, Circle)} (hf : f.HasPhaseLift) : f.Homotopic 1 :=
  ⟨{ toFun := fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * hf.phaseLift p.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun x ↦ by simp
     map_one_left := fun x ↦ by simp }⟩

/-- **Eilenberg's Phase-Lift–Nullhomotopy Criterion**: on an arbitrary topological space `X`,
`f : C(X, Circle)` admits a continuous real phase lift if and only if it is nullhomotopic. -/
theorem hasPhaseLift_iff_nullhomotopic {f : C(X, Circle)} :
    f.HasPhaseLift ↔ f.Nullhomotopic :=
  ⟨fun hf ↦ ⟨1, hf.homotopic_one⟩, fun ⟨c, hc⟩ ↦ hc.hasPhaseLift_iff.mpr (HasPhaseLift.const c)⟩

/-- On an arbitrary topological space `X`, `f : C(X, Circle)` admits a continuous real phase lift
if and only if `f` is freely homotopic to `1`. -/
theorem hasPhaseLift_iff_homotopic_one {f : C(X, Circle)} :
    f.HasPhaseLift ↔ f.Homotopic 1 :=
  ⟨HasPhaseLift.homotopic_one, fun h ↦ h.hasPhaseLift_iff.mpr HasPhaseLift.one⟩

/-- A continuous map `f : C(X, Circle)` represents `1` in `[X, Circle]` if and only if it admits a
continuous real phase lift. -/
theorem Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift {f : C(X, Circle)} :
    Homotopic.Quotient.mk f = 1 ↔ f.HasPhaseLift :=
  Homotopic.Quotient.mk_eq_one_iff.trans hasPhaseLift_iff_homotopic_one.symm

/-- **Eilenberg's Phase-Lift–Logarithm Criterion**: on an arbitrary topological space `X`,
`f : C(X, Circle)` admits a continuous real phase lift if and only if `x ↦ (f x : ℂ)` admits a
continuous complex logarithm on `Set.univ`. -/
theorem hasPhaseLift_iff_hasContinuousLogOn {f : C(X, Circle)} :
    f.HasPhaseLift ↔ TauCeti.HasContinuousLogOn (fun x ↦ (f x : ℂ)) Set.univ := by
  rw [TauCeti.hasContinuousLogOn_iff]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · refine ⟨fun x ↦ (hf.phaseLift x : ℂ) * Complex.I, ?_, fun x _ ↦ ?_⟩
    · exact ((Complex.continuous_ofReal.comp hf.phaseLift.continuous).mul
        continuous_const).continuousOn
    · rw [← Circle.coe_exp, hf.exp_phaseLift]
  · rintro ⟨h, hcont, heq⟩
    have hcont' : Continuous h := continuousOn_univ.mp hcont
    refine hasPhaseLift_iff.mpr ⟨⟨fun x ↦ (h x).im, Complex.continuous_im.comp hcont'⟩, fun x ↦ ?_⟩
    have hexp : Complex.exp (h x) = (f x : ℂ) := heq x (Set.mem_univ x)
    have hre : (h x).re = 0 := by
      have hnorm : Real.exp (h x).re = 1 := by
        rw [← Complex.norm_exp, hexp, Circle.norm_coe]
      exact Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    apply Circle.ext
    rw [Circle.coe_exp, ← hexp]
    congr 1
    conv_rhs => rw [← Complex.re_add_im (h x), hre]
    simp

/-- **Eilenberg's Global Criterion (`List.TFAE`)**: for any topological space `X` and
`f : C(X, Circle)`, having a continuous real phase lift, being nullhomotopic, admitting a global
continuous complex logarithm, and representing `1` in `[X, Circle]` are equivalent. -/
theorem hasPhaseLift_tfae (f : C(X, Circle)) :
    List.TFAE
      [f.HasPhaseLift,
       f.Nullhomotopic,
       TauCeti.HasContinuousLogOn (fun x ↦ (f x : ℂ)) Set.univ,
       Homotopic.Quotient.mk f = 1] := by
  tfae_have 1 ↔ 2 := hasPhaseLift_iff_nullhomotopic
  tfae_have 1 ↔ 3 := hasPhaseLift_iff_hasContinuousLogOn
  tfae_have 4 ↔ 1 := Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift
  tfae_finish

end PhaseLift

end ContinuousMap

/-! ### Exactness of the exponential sequence `C(X, ℝ) → C(X, Circle) → [X, Circle] → 1` -/

namespace Circle

/-- Postcomposition with `Circle.exp : C(ℝ, Circle)` as a group homomorphism
`Multiplicative C(X, ℝ) →* C(X, Circle)`. -/
noncomputable def expPostcompHom (X : Type*) [TopologicalSpace X] :
    Multiplicative C(X, ℝ) →* C(X, Circle) where
  toFun θ := Circle.exp.comp θ.toAdd
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

theorem expPostcompHom_def (X : Type*) [TopologicalSpace X] :
    ⇑(expPostcompHom X) = fun θ : Multiplicative C(X, ℝ) ↦ Circle.exp.comp θ.toAdd := rfl

@[simp, grind =] theorem expPostcompHom_apply {X : Type*} [TopologicalSpace X]
    (θ : Multiplicative C(X, ℝ)) : expPostcompHom X θ = Circle.exp.comp θ.toAdd := rfl

/-- A map `f : C(X, Circle)` lies in the range of `Circle.expPostcompHom X` if and only if it
admits a continuous real phase lift. -/
@[grind =] theorem mem_range_expPostcompHom_iff {X : Type*} [TopologicalSpace X]
    {f : C(X, Circle)} : f ∈ (expPostcompHom X).range ↔ f.HasPhaseLift :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ.toAdd, hθ⟩, fun ⟨θ, hθ⟩ ↦ ⟨Multiplicative.ofAdd θ, hθ⟩⟩

/-- **Exactness of the Exponential Sequence**: for any topological space `X`, the range of
`Circle.expPostcompHom X` equals the kernel of
`ContinuousMap.Homotopic.Quotient.mkMulHom X Circle`. -/
theorem range_expPostcompHom (X : Type*) [TopologicalSpace X] :
    (expPostcompHom X).range = (ContinuousMap.Homotopic.Quotient.mkMulHom X Circle).ker := by
  ext f
  rw [mem_range_expPostcompHom_iff, MonoidHom.mem_ker,
    ContinuousMap.Homotopic.Quotient.mkMulHom_apply,
    ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift]

/-- On a preconnected space `X`, the kernel of `Circle.expPostcompHom X` consists precisely of the
constant integer multiples of `2π`. -/
theorem mem_ker_expPostcompHom_iff {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {θ : Multiplicative C(X, ℝ)} :
    θ ∈ (expPostcompHom X).ker ↔ ∃ m : ℤ, ∀ x, θ.toAdd x = 2 * Real.pi * m := by
  rw [MonoidHom.mem_ker, expPostcompHom_apply]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : Circle.exp.comp (0 : C(X, ℝ)) = 1 := by ext x; simp
    obtain ⟨m, hm⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq h h0
    exact ⟨m, fun x ↦ by simpa using hm x⟩
  · rintro ⟨m, hm⟩
    ext x
    rw [ContinuousMap.comp_apply, hm x, Circle.exp_two_pi_mul_int, one_apply]

end Circle

/-! ### Simply connected vanishing and `[Nontrivial]` witnesses on `Circle` -/

namespace ContinuousMap

section SimplyConnected

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]

/-- Every continuous map `f : C(X, Circle)` from a locally path-connected simply connected space
admits a continuous real phase lift. -/
theorem hasPhaseLift_of_simplyConnectedSpace (f : C(X, Circle)) : f.HasPhaseLift := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀
    (Complex.arg (f x₀)) (Circle.exp_arg (f x₀))
  exact ⟨θ, ContinuousMap.ext fun x ↦ congr_fun hθ x⟩

namespace Homotopic.Quotient

/-- For a locally path-connected simply connected space `X`, `[X, Circle]` is a subsingleton. -/
instance instSubsingletonCircleOfSimplyConnectedSpace :
    Subsingleton (Quotient X Circle) where
  allEq q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with | h f g =>
    have hf : mk f = 1 := mk_eq_one_iff_hasPhaseLift.mpr (hasPhaseLift_of_simplyConnectedSpace f)
    have hg : mk g = 1 := mk_eq_one_iff_hasPhaseLift.mpr (hasPhaseLift_of_simplyConnectedSpace g)
    exact hf.trans hg.symm

/-- Every class in `[X, Circle]` over a locally path-connected simply connected space `X` is `1`. -/
theorem eq_one_of_simplyConnectedSpace (q : Quotient X Circle) : q = 1 :=
  Subsingleton.elim q 1

end Homotopic.Quotient

end SimplyConnected

section CircleWitnesses

/-- Non-vacuity positive witness on `Circle`: there exists `f : C(Circle, Circle)` admitting a
continuous real phase lift. -/
theorem exists_hasPhaseLift_circle : ∃ f : C(Circle, Circle), f.HasPhaseLift :=
  ⟨1, HasPhaseLift.one⟩

/-- The identity map `ContinuousMap.id Circle` admits no continuous real phase lift, witnessed by
the unit degree of `Circle.expLoop`. -/
theorem not_hasPhaseLift_id_circle : ¬ (ContinuousMap.id Circle).HasPhaseLift := by
  intro h
  obtain ⟨θ, hθ⟩ := hasPhaseLift_iff.mp h
  have hdeg := Circle.sub_eq_degree_mul Circle.expLoop (θ := fun t ↦ θ (Circle.expLoop t))
    (θ.continuous.comp Circle.expLoop.continuous) fun t ↦ hθ (Circle.expLoop t)
  rw [Circle.expLoop.target, Circle.expLoop.source, sub_self, Circle.degree_expLoop,
    Int.cast_one, one_mul] at hdeg
  exact Real.two_pi_pos.ne hdeg

/-- Non-tautology negative witness on `Circle`: there exists `f : C(Circle, Circle)` admitting no
continuous real phase lift. -/
theorem exists_not_hasPhaseLift_circle : ∃ f : C(Circle, Circle), ¬ f.HasPhaseLift :=
  ⟨.id Circle, not_hasPhaseLift_id_circle⟩

/-- The identity map `ContinuousMap.id Circle` is not nullhomotopic. -/
theorem not_nullhomotopic_id_circle : ¬ (ContinuousMap.id Circle).Nullhomotopic :=
  hasPhaseLift_iff_nullhomotopic.not.mp not_hasPhaseLift_id_circle

/-- The free homotopy class of `ContinuousMap.id Circle` in `[Circle, Circle]` is nontrivial. -/
theorem Homotopic.Quotient.mk_id_circle_ne_one :
    Homotopic.Quotient.mk (ContinuousMap.id Circle) ≠ 1 :=
  Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.not.mpr not_hasPhaseLift_id_circle

/-- The free homotopy group `[Circle, Circle]` is nontrivial, as `[id]` and `1` are distinct. -/
instance Homotopic.Quotient.instNontrivialCircle :
    Nontrivial (Homotopic.Quotient Circle Circle) :=
  ⟨⟨Homotopic.Quotient.mk (.id Circle), 1, Homotopic.Quotient.mk_id_circle_ne_one⟩⟩

end CircleWitnesses

end ContinuousMap
