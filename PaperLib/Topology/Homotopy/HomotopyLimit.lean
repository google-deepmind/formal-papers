module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.MappingCylinder
public import TauCeti.Topology.Homotopy.MappingPath.Fiber

/-!
# Topological Homotopy Pullbacks and Homotopy Pushouts
This module develops canonical point-set models for homotopy pullbacks and homotopy pushouts
(double mapping cylinders) of topological spaces, their universal 2-cone and 2-cocone properties,
symmetry homeomorphisms, bridges to `TauCeti`'s mapping-path spaces, mapping-path fibers, and
mapping cylinders, leg-homotopy invariance, Hurewicz fibration strict-pullback comparison, and the
non-fibrant failure witness on `ℝ`.

## Main declarations
- `HomotopyPullback`, `HomotopyPullback.fst`, `HomotopyPullback.snd`, `HomotopyPullback.path`,
  `HomotopyPullback.commHomotopy`, `HomotopyPullback.fromPullback`, `HomotopyPullback.lift`,
  `HomotopyPullback.universalEquiv`, `HomotopyPullback.symmHomeomorph`,
  `HomotopyPullback.homeomorphMappingPathSpace`, `HomotopyPullback.homeomorphMappingPathFiber`
- `HomotopyPushout`, `HomotopyPushout.mkCyl`, `HomotopyPushout.inl`, `HomotopyPushout.inr`,
  `HomotopyPushout.commHomotopy`, `HomotopyPushout.desc`, `HomotopyPushout.universalEquiv`,
  `HomotopyPushout.symmHomeomorph`, `HomotopyPushout.homeomorphMappingCylinder`
- `HomotopyPullback.congrHomotopyEquiv`, `HomotopyPushout.congrHomotopyEquiv`,
  `HomotopyPullback.pullbackHomotopyEquivOfRight`, `HomotopyPullback.pullbackHomotopyEquivOfLeft`,
  `HomotopyPullback.not_isWeakHomotopyEquivalence_fromPullback_const_zero_one_real`
-/

@[expose] public section
open Set Topology unitInterval
open scoped ContinuousMap
universe u v w w'

/-! ### 1. Topological homotopy pullbacks -/

section HomotopyPullback
variable {W : Type w'} {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
/-- The **topological homotopy pullback** `X ×_Z^h Y` of `f : C(X, Z)` and `g : C(Y, Z)`. -/
abbrev HomotopyPullback (f : C(X, Z)) (g : C(Y, Z)) : Type (max u v w) :=
  {p : X × Y × C(I, Z) // p.2.2 0 = f p.1 ∧ p.2.2 1 = g p.2.1}
namespace HomotopyPullback
variable {f : C(X, Z)} {g : C(Y, Z)}
/-- Extensionality for points of `HomotopyPullback f g`. -/
@[ext]
theorem ext {p q : HomotopyPullback f g} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2.1 = q.val.2.1)
    (h₃ : p.val.2.2 = q.val.2.2) : p = q :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))
variable (f g)
/-- The first projection `HomotopyPullback f g → X`. -/
def fst : C(HomotopyPullback f g, X) := ⟨fun p ↦ p.val.1, continuous_subtypeVal.fst⟩

/-- Evaluation of `fst f g`. -/
@[simp, grind =] theorem fst_apply (p : HomotopyPullback f g) : fst f g p = p.val.1 := rfl

/-- The second projection `HomotopyPullback f g → Y`. -/
def snd : C(HomotopyPullback f g, Y) := ⟨fun p ↦ p.val.2.1, continuous_subtypeVal.snd.fst⟩

/-- Evaluation of `snd f g`. -/
@[simp, grind =] theorem snd_apply (p : HomotopyPullback f g) : snd f g p = p.val.2.1 := rfl

/-- The connecting-path projection `HomotopyPullback f g → C(I, Z)`. -/
def path : C(HomotopyPullback f g, C(I, Z)) := ⟨fun p ↦ p.val.2.2, continuous_subtypeVal.snd.snd⟩

/-- Evaluation of `path f g`. -/
@[simp, grind =] theorem path_apply (p : HomotopyPullback f g) : path f g p = p.val.2.2 := rfl

/-- Left endpoint `path f g p 0` equals `f (fst f g p)`. -/
@[grind =] theorem path_apply_zero (p : HomotopyPullback f g) : path f g p 0 = f (fst f g p) :=
  p.property.1

/-- Right endpoint `path f g p 1` equals `g (snd f g p)`. -/
@[grind =] theorem path_apply_one (p : HomotopyPullback f g) : path f g p 1 = g (snd f g p) :=
  p.property.2

/-- The canonical commuting homotopy `f ∘ fst ≃ g ∘ snd` on `HomotopyPullback f g`. -/
def commHomotopy : (f.comp (fst f g)).Homotopy (g.comp (snd f g)) where
  toFun q := path f g q.2 q.1
  continuous_toFun := ((path f g).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left p := p.property.1
  map_one_left p := p.property.2

/-- Evaluation of `commHomotopy f g (t, p)`. -/
@[simp, grind =] theorem commHomotopy_apply (t : I) (p : HomotopyPullback f g) :
    commHomotopy f g (t, p) = p.val.2.2 t := rfl

/-- The strict pullback comparison `{p : X × Y // f p.1 = g p.2} → HomotopyPullback f g`. -/
def fromPullback : C({p : X × Y // f p.1 = g p.2}, HomotopyPullback f g) :=
  ⟨fun p ↦ ⟨(p.val.1, p.val.2, ContinuousMap.const I (f p.val.1)), rfl, p.property⟩,
    (continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.prodMk
      (ContinuousMap.continuous_const'.comp
        (f.continuous.comp continuous_subtypeVal.fst)))).subtype_mk _⟩

/-- Underlying triple of `fromPullback f g p`. -/
@[simp, grind =] theorem fromPullback_val (p : {p : X × Y // f p.1 = g p.2}) :
    (fromPullback f g p).val = (p.val.1, p.val.2, ContinuousMap.const I (f p.val.1)) := rfl

/-- First projection of `fromPullback f g p`. -/
@[simp, grind =] theorem fst_fromPullback (p : {p : X × Y // f p.1 = g p.2}) :
    fst f g (fromPullback f g p) = p.val.1 := rfl

/-- Second projection of `fromPullback f g p`. -/
@[simp, grind =] theorem snd_fromPullback (p : {p : X × Y // f p.1 = g p.2}) :
    snd f g (fromPullback f g p) = p.val.2 := rfl

/-- Path projection of `fromPullback f g p` is the constant path at `f p.val.1`. -/
@[simp, grind =] theorem path_fromPullback (p : {p : X × Y // f p.1 = g p.2}) :
    path f g (fromPullback f g p) = ContinuousMap.const I (f p.val.1) := rfl

/-- Composition of `fst f g` with `fromPullback f g`. -/
@[simp, grind =] theorem fst_comp_fromPullback :
    (fst f g).comp (fromPullback f g) = ⟨fun p ↦ p.val.1, continuous_subtypeVal.fst⟩ := rfl

/-- Composition of `snd f g` with `fromPullback f g`. -/
@[simp, grind =] theorem snd_comp_fromPullback :
    (snd f g).comp (fromPullback f g) = ⟨fun p ↦ p.val.2, continuous_subtypeVal.snd⟩ := rfl
variable {f g}
/-- **Universal 2-cone lift** `W → HomotopyPullback f g` from `(u, v, H)`. -/
def lift (u : C(W, X)) (v : C(W, Y)) (H : (f.comp u).Homotopy (g.comp v)) :
    C(W, HomotopyPullback f g) :=
  ⟨fun w ↦ ⟨(u w, v w, (H.toContinuousMap.comp ContinuousMap.prodSwap).curry w),
      H.apply_zero w, H.apply_one w⟩,
    (u.continuous.prodMk (v.continuous.prodMk
      (H.toContinuousMap.comp ContinuousMap.prodSwap).curry.continuous)).subtype_mk _⟩

/-- First coordinate of `lift u v H w`. -/
@[grind =] theorem fst_lift_apply (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) (w : W) : fst f g (lift u v H w) = u w := rfl

/-- Second coordinate of `lift u v H w`. -/
@[grind =] theorem snd_lift_apply (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) (w : W) : snd f g (lift u v H w) = v w := rfl

/-- Path coordinate of `lift u v H w` evaluated at `t : I`. -/
@[grind =] theorem path_lift_apply (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) (w : W) (t : I) :
    path f g (lift u v H w) t = H (t, w) := rfl

/-- Left projection cancellation for `lift u v H`. -/
@[simp, grind =] theorem fst_comp_lift (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) : (fst f g).comp (lift u v H) = u := rfl

/-- Right projection cancellation for `lift u v H`. -/
@[simp, grind =] theorem snd_comp_lift (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) : (snd f g).comp (lift u v H) = v := rfl

/-- Induced 2-cone homotopy from `Φ : C(W, HomotopyPullback f g)`. -/
def compCommHomotopy (Φ : C(W, HomotopyPullback f g)) :
    (f.comp ((fst f g).comp Φ)).Homotopy (g.comp ((snd f g).comp Φ)) :=
  (commHomotopy f g).compContinuousMap Φ

/-- Evaluation of `compCommHomotopy Φ (t, w)`. -/
@[simp, grind =] theorem compCommHomotopy_apply (Φ : C(W, HomotopyPullback f g)) (t : I) (w : W) :
    compCommHomotopy Φ (t, w) = path f g (Φ w) t := rfl

/-- Homotopy component cancellation for `compCommHomotopy (lift u v H)`. -/
@[simp, grind =] theorem compCommHomotopy_lift (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) : compCommHomotopy (lift u v H) = H := by ext ⟨t, w⟩; rfl

/-- Extensionality for continuous maps into `HomotopyPullback f g`. -/
theorem hom_ext {Φ Ψ : C(W, HomotopyPullback f g)} (h₁ : (fst f g).comp Φ = (fst f g).comp Ψ)
    (h₂ : (snd f g).comp Φ = (snd f g).comp Ψ)
    (h₃ : ∀ (t : I) (w : W), path f g (Φ w) t = path f g (Ψ w) t) : Φ = Ψ :=
  ContinuousMap.ext fun w ↦ ext (DFunLike.congr_fun h₁ w) (DFunLike.congr_fun h₂ w)
    (ContinuousMap.ext fun t ↦ h₃ t w)

/-- **Uniqueness in the universal 2-cone property of `HomotopyPullback f g`.** -/
theorem lift_unique {u : C(W, X)} {v : C(W, Y)} {H : (f.comp u).Homotopy (g.comp v)}
    {Φ : C(W, HomotopyPullback f g)} (h₁ : (fst f g).comp Φ = u) (h₂ : (snd f g).comp Φ = v)
    (h₃ : ∀ (t : I) (w : W), path f g (Φ w) t = H (t, w)) : Φ = lift u v H :=
  hom_ext h₁ h₂ h₃

/-- Eta law reconstructing `Φ` from its projections and commuting homotopy via `lift`. -/
@[simp, grind =] theorem lift_fst_snd_compCommHomotopy (Φ : C(W, HomotopyPullback f g)) :
    lift ((fst f g).comp Φ) ((snd f g).comp Φ) (compCommHomotopy Φ) = Φ :=
  (lift_unique rfl rfl fun _ _ ↦ rfl).symm
variable (f g)
/-- **Bundled universal 2-cone equivalence for `HomotopyPullback f g`.** -/
def universalEquiv :
    C(W, HomotopyPullback f g) ≃
      (u : C(W, X)) × (v : C(W, Y)) × (f.comp u).Homotopy (g.comp v) where
  toFun Φ := ⟨(fst f g).comp Φ, (snd f g).comp Φ, compCommHomotopy Φ⟩
  invFun T := lift T.1 T.2.1 T.2.2
  left_inv := lift_fst_snd_compCommHomotopy
  right_inv T := Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (compCommHomotopy_lift T.1 T.2.1 T.2.2))))

/-- First map component of `universalEquiv f g Φ`. -/
@[simp, grind =] theorem universalEquiv_apply_fst (Φ : C(W, HomotopyPullback f g)) :
    (universalEquiv f g Φ).1 = (fst f g).comp Φ := rfl

/-- Second map component of `universalEquiv f g Φ`. -/
@[simp, grind =] theorem universalEquiv_apply_snd (Φ : C(W, HomotopyPullback f g)) :
    (universalEquiv f g Φ).2.1 = (snd f g).comp Φ := rfl

/-- Homotopy component of `universalEquiv f g Φ`. -/
@[simp, grind =] theorem universalEquiv_apply_homotopy (Φ : C(W, HomotopyPullback f g)) :
    (universalEquiv f g Φ).2.2 = compCommHomotopy Φ := rfl

/-- Inverse of `universalEquiv f g` is `lift`. -/
@[simp, grind =] theorem universalEquiv_symm_apply
    (T : (u : C(W, X)) × (v : C(W, Y)) × (f.comp u).Homotopy (g.comp v)) :
    (universalEquiv f g).symm T = lift T.1 T.2.1 T.2.2 := rfl

/-- **Symmetry homeomorphism** `HomotopyPullback f g ≃ₜ HomotopyPullback g f`. -/
def symmHomeomorph : HomotopyPullback f g ≃ₜ HomotopyPullback g f where
  toFun p := ⟨(p.val.2.1, p.val.1, p.val.2.2.comp ⟨σ, continuous_symm⟩),
    (congrArg p.val.2.2 symm_zero).trans p.property.2,
    (congrArg p.val.2.2 symm_one).trans p.property.1⟩
  invFun q := ⟨(q.val.2.1, q.val.1, q.val.2.2.comp ⟨σ, continuous_symm⟩),
    (congrArg q.val.2.2 symm_zero).trans q.property.2,
    (congrArg q.val.2.2 symm_one).trans q.property.1⟩
  left_inv p := ext rfl rfl (ContinuousMap.ext fun t ↦ congrArg p.val.2.2 (symm_symm t))
  right_inv q := ext rfl rfl (ContinuousMap.ext fun t ↦ congrArg q.val.2.2 (symm_symm t))
  continuous_toFun := (continuous_subtypeVal.snd.fst.prodMk (continuous_subtypeVal.fst.prodMk
    ((ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
      continuous_subtypeVal.snd.snd))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.snd.fst.prodMk (continuous_subtypeVal.fst.prodMk
    ((ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
      continuous_subtypeVal.snd.snd))).subtype_mk _

/-- Symmetry of `symmHomeomorph f g`. -/
@[simp, grind =] theorem symmHomeomorph_symm : (symmHomeomorph f g).symm = symmHomeomorph g f := rfl

/-- First coordinate of `symmHomeomorph f g p`. -/
@[simp, grind =] theorem symmHomeomorph_val_fst (p : HomotopyPullback f g) :
    (symmHomeomorph f g p).val.1 = p.val.2.1 := rfl

/-- Second coordinate of `symmHomeomorph f g p`. -/
@[simp, grind =] theorem symmHomeomorph_val_snd (p : HomotopyPullback f g) :
    (symmHomeomorph f g p).val.2.1 = p.val.1 := rfl

/-- Path evaluation of `symmHomeomorph f g p`. -/
@[simp, grind =] theorem symmHomeomorph_val_path_apply (p : HomotopyPullback f g) (t : I) :
    (symmHomeomorph f g p).val.2.2 t = p.val.2.2 (σ t) := rfl

/-- Compatibility of `symmHomeomorph` with `fromPullback`. -/
@[simp, grind =] theorem symmHomeomorph_fromPullback (p : {p : X × Y // f p.1 = g p.2}) :
    symmHomeomorph f g (fromPullback f g p) =
      fromPullback g f ⟨(p.val.2, p.val.1), p.property.symm⟩ :=
  ext rfl rfl (ContinuousMap.ext fun _ ↦ p.property)

/-- **Bridge to `TauCeti.MappingPathSpace`:** `HomotopyPullback f (id Z) ≃ₜ MappingPathSpace f`. -/
def homeomorphMappingPathSpace :
    HomotopyPullback f (ContinuousMap.id Z) ≃ₜ TauCeti.MappingPathSpace f where
  toFun p := ⟨(p.val.1, p.val.2.2), p.property.1⟩
  invFun q := ⟨(q.val.1, q.val.2 1, q.val.2), q.property, rfl⟩
  left_inv p := ext rfl p.property.2 rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtypeVal.fst.prodMk continuous_subtypeVal.snd.snd).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.fst.prodMk
    ((continuous_subtypeVal.snd.eval continuous_const).prodMk
      continuous_subtypeVal.snd)).subtype_mk _

/-- Underlying pair of `homeomorphMappingPathSpace f p`. -/
@[simp, grind =] theorem homeomorphMappingPathSpace_val
    (p : HomotopyPullback f (ContinuousMap.id Z)) :
    (homeomorphMappingPathSpace f p).val = (p.val.1, p.val.2.2) := rfl

/-- Underlying triple of `(homeomorphMappingPathSpace f).symm q`. -/
@[simp, grind =] theorem homeomorphMappingPathSpace_symm_val (q : TauCeti.MappingPathSpace f) :
    ((homeomorphMappingPathSpace f).symm q).val = (q.val.1, q.val.2 1, q.val.2) := rfl

/-- **Bridge to `TauCeti.MappingPathFiber`:** `HomotopyPullback f (const PUnit z₀)`. -/
def homeomorphMappingPathFiber (z₀ : Z) :
    HomotopyPullback f (ContinuousMap.const PUnit.{v + 1} z₀) ≃ₜ
      TauCeti.MappingPathFiber f z₀ where
  toFun p := ⟨(p.val.1, p.val.2.2), p.property.1, p.property.2⟩
  invFun q := ⟨(q.val.1, PUnit.unit, q.val.2), q.property.1, q.property.2⟩
  left_inv _ := ext rfl (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtypeVal.fst.prodMk continuous_subtypeVal.snd.snd).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.fst.prodMk
    (continuous_const.prodMk continuous_subtypeVal.snd)).subtype_mk _

/-- Underlying pair of `homeomorphMappingPathFiber f z₀ p`. -/
@[simp, grind =] theorem homeomorphMappingPathFiber_val (z₀ : Z)
    (p : HomotopyPullback f (ContinuousMap.const PUnit.{v + 1} z₀)) :
    (homeomorphMappingPathFiber f z₀ p).val = (p.val.1, p.val.2.2) := rfl

/-- Underlying triple of `(homeomorphMappingPathFiber f z₀).symm q`. -/
@[simp, grind =] theorem homeomorphMappingPathFiber_symm_val (z₀ : Z)
    (q : TauCeti.MappingPathFiber f z₀) :
    ((homeomorphMappingPathFiber.{u, v, w} f z₀).symm q).val = (q.val.1, PUnit.unit, q.val.2) := rfl
end HomotopyPullback
end HomotopyPullback

/-! ### 2. Topological homotopy pushouts (double mapping cylinders) -/

noncomputable section HomotopyPushout
variable {A : Type u} {X : Type v} {Y : Type w} {W : Type w'}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
/-- Normal-form map on `(I × A) ⊕ X ⊕ Y` gluing `(0, a)` to `f a` and `(1, a)` to `g a`. -/
def pushoutNormalize (f : C(A, X)) (g : C(A, Y)) : (I × A) ⊕ X ⊕ Y → (I × A) ⊕ X ⊕ Y
  | .inl p =>
    if p.1 = 0 then .inr (.inl (f p.2)) else if p.1 = 1 then .inr (.inr (g p.2)) else .inl p
  | .inr xy => .inr xy

/-- The **topological homotopy pushout** (double mapping cylinder) `X ⊔_A^h Y` of `(f, g)`. -/
def HomotopyPushout (f : C(A, X)) (g : C(A, Y)) : Type (max u v w) :=
  Quotient (Setoid.ker (pushoutNormalize f g))
namespace HomotopyPushout
variable {f : C(A, X)} {g : C(A, Y)}
/-- Quotient topology on `HomotopyPushout f g` induced from `(I × A) ⊕ X ⊕ Y`. -/
instance instTopologicalSpace : TopologicalSpace (HomotopyPushout f g) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (pushoutNormalize f g))))
variable (f g)
/-- The canonical cylinder map `I × A → HomotopyPushout f g`. -/
def mkCyl : C(I × A, HomotopyPushout f g) :=
  ⟨fun p ↦ Quotient.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

/-- The canonical left structure map `X → HomotopyPushout f g`. -/
def inl : C(X, HomotopyPushout f g) := ⟨fun x ↦ Quotient.mk _ (.inr (.inl x)),
  continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

/-- The canonical right structure map `Y → HomotopyPushout f g`. -/
def inr : C(Y, HomotopyPushout f g) := ⟨fun y ↦ Quotient.mk _ (.inr (.inr y)),
  continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩
variable {f g}
/-- The bottom face `{0} × A` of the cylinder is glued to `X` along `f`. -/
@[simp, grind =] theorem mkCyl_zero (a : A) : mkCyl f g (0, a) = inl f g (f a) :=
  Quotient.eq (r := Setoid.ker (pushoutNormalize f g)) |>.2 (by simp [pushoutNormalize])

/-- The top face `{1} × A` of the cylinder is glued to `Y` along `g`. -/
@[simp, grind =] theorem mkCyl_one (a : A) : mkCyl f g (1, a) = inr f g (g a) :=
  Quotient.eq (r := Setoid.ker (pushoutNormalize f g)) |>.2 (by simp [pushoutNormalize])

/-- Cylinder points equal `inl f g x` iff `s = 0` and `f a = x`. -/
@[simp, grind =] theorem mkCyl_eq_inl_iff {s : I} {a : A} {x : X} :
    mkCyl f g (s, a) = inl f g x ↔ s = 0 ∧ f a = x := by
  refine (Quotient.eq (r := Setoid.ker (pushoutNormalize f g))).trans ?_
  simp only [Setoid.ker_def, pushoutNormalize]; split_ifs <;> simp_all

/-- Cylinder points equal `inr f g y` iff `s = 1` and `g a = y`. -/
@[simp, grind =] theorem mkCyl_eq_inr_iff {s : I} {a : A} {y : Y} :
    mkCyl f g (s, a) = inr f g y ↔ s = 1 ∧ g a = y := by
  refine (Quotient.eq (r := Setoid.ker (pushoutNormalize f g))).trans ?_
  simp only [Setoid.ker_def, pushoutNormalize]; split_ifs <;> simp_all [zero_ne_one]

/-- Injectivity characterization of `inl f g`. -/
@[simp, grind =] theorem inl_inj {x₁ x₂ : X} : inl f g x₁ = inl f g x₂ ↔ x₁ = x₂ := by
  refine (Quotient.eq (r := Setoid.ker (pushoutNormalize f g))).trans ?_
  simp [Setoid.ker_def, pushoutNormalize]

/-- The left structure map `inl f g : X → HomotopyPushout f g` is injective. -/
theorem inl_injective : Function.Injective (inl f g) := fun _ _ h ↦ inl_inj.1 h

/-- Injectivity characterization of `inr f g`. -/
@[simp, grind =] theorem inr_inj {y₁ y₂ : Y} : inr f g y₁ = inr f g y₂ ↔ y₁ = y₂ := by
  refine (Quotient.eq (r := Setoid.ker (pushoutNormalize f g))).trans ?_
  simp [Setoid.ker_def, pushoutNormalize]

/-- The right structure map `inr f g : Y → HomotopyPushout f g` is injective. -/
theorem inr_injective : Function.Injective (inr f g) := fun _ _ h ↦ inr_inj.1 h

/-- The left and right inclusions into `HomotopyPushout f g` have disjoint images. -/
@[simp] theorem inl_ne_inr (x : X) (y : Y) : inl f g x ≠ inr f g y := fun h ↦ by
  have h' := (Quotient.eq (r := Setoid.ker (pushoutNormalize f g))).1 h
  simp [Setoid.ker_def, pushoutNormalize] at h'

/-- Induction principle for points of `HomotopyPushout f g`. -/
@[elab_as_elim]
theorem ind {P : HomotopyPushout f g → Prop} (cyl : ∀ q : I × A, P (mkCyl f g q))
    (left : ∀ x : X, P (inl f g x)) (right : ∀ y : Y, P (inr f g y)) (z : HomotopyPushout f g) :
    P z := by
  induction z using Quotient.ind with
  | _ a => rcases a with q | (x | y); exacts [cyl q, left x, right y]

/-- `HomotopyPushout f g` is a topological quotient of `(I × A) ⊕ X ⊕ Y`. -/
theorem isQuotientMap_sumElim :
    IsQuotientMap (Sum.elim (⇑(mkCyl f g)) (Sum.elim (⇑(inl f g)) (⇑(inr f g)))) := by
  have h : Sum.elim (⇑(mkCyl f g)) (Sum.elim (⇑(inl f g)) (⇑(inr f g))) =
      Quotient.mk (Setoid.ker (pushoutNormalize f g)) := by
    funext a; rcases a with q | (x | y) <;> rfl
  exact h ▸ isQuotientMap_quot_mk
variable (f g)
/-- The canonical commuting homotopy `(inl f g).comp f ≃ (inr f g).comp g`. -/
def commHomotopy : ((inl f g).comp f).Homotopy ((inr f g).comp g) where
  toContinuousMap := mkCyl f g
  map_zero_left := mkCyl_zero
  map_one_left := mkCyl_one

/-- Evaluation of `commHomotopy f g`. -/
@[simp, grind =] theorem commHomotopy_apply (p : I × A) : commHomotopy f g p = mkCyl f g p := rfl
variable {f g}
/-- Triples `(u, v, H)` respecting the gluing equations are invariant under `pushoutNormalize`. -/
lemma sumElim_pushoutNormalize {u : C(X, W)} {v : C(Y, W)} {H : I × A → W}
    (h₀ : ∀ a, H (0, a) = u (f a)) (h₁ : ∀ a, H (1, a) = v (g a)) (z : (I × A) ⊕ X ⊕ Y) :
    Sum.elim H (Sum.elim (⇑u) (⇑v)) (pushoutNormalize f g z) =
      Sum.elim H (Sum.elim (⇑u) (⇑v)) z := by
  rcases z with p | (x | y); swap; · rfl
  swap; · rfl
  simp only [pushoutNormalize, Sum.elim_inl]; split_ifs with hp0 hp1
  · rw [Sum.elim_inr, Sum.elim_inl, ← h₀ p.2, ← hp0]
  · rw [Sum.elim_inr, Sum.elim_inr, ← h₁ p.2, ← hp1]
  · rfl

/-- **Universal 2-cocone descent** `HomotopyPushout f g → W` from `(u, v, H)`. -/
def desc (u : C(X, W)) (v : C(Y, W)) (H : (u.comp f).Homotopy (v.comp g)) :
    C(HomotopyPushout f g, W) :=
  ⟨Quotient.lift (Sum.elim (⇑H) (Sum.elim (⇑u) (⇑v))) fun a b hab ↦ by
      rw [← sumElim_pushoutNormalize H.apply_zero H.apply_one a,
        ← sumElim_pushoutNormalize H.apply_zero H.apply_one b, Setoid.ker_def.1 hab],
    Continuous.quotient_lift (H.continuous.sumElim (u.continuous.sumElim v.continuous)) _⟩

/-- Evaluation of `desc u v H` on the cylinder `mkCyl f g p`. -/
@[simp, grind =] theorem desc_mkCyl (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) (p : I × A) : desc u v H (mkCyl f g p) = H p := rfl

/-- Evaluation of `desc u v H` on the left inclusion `inl f g x`. -/
@[simp, grind =] theorem desc_inl (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) (x : X) : desc u v H (inl f g x) = u x := rfl

/-- Evaluation of `desc u v H` on the right inclusion `inr f g y`. -/
@[simp, grind =] theorem desc_inr (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) (y : Y) : desc u v H (inr f g y) = v y := rfl

/-- Left leg cancellation for `desc u v H`. -/
@[simp, grind =] theorem desc_comp_inl (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) : (desc u v H).comp (inl f g) = u := rfl

/-- Right leg cancellation for `desc u v H`. -/
@[simp, grind =] theorem desc_comp_inr (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) : (desc u v H).comp (inr f g) = v := rfl

/-- Cylinder cancellation for `desc u v H`. -/
@[simp, grind =] theorem desc_comp_mkCyl (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) : (desc u v H).comp (mkCyl f g) = H.toContinuousMap := rfl

/-- Extensionality for continuous maps out of `HomotopyPushout f g`. -/
@[ext]
theorem hom_ext {Φ Ψ : C(HomotopyPushout f g, W)}
    (hcyl : ∀ p : I × A, Φ (mkCyl f g p) = Ψ (mkCyl f g p))
    (hleft : ∀ x : X, Φ (inl f g x) = Ψ (inl f g x))
    (hright : ∀ y : Y, Φ (inr f g y) = Ψ (inr f g y)) : Φ = Ψ :=
  ContinuousMap.ext fun z ↦ ind hcyl hleft hright z

/-- **Uniqueness in the universal 2-cocone property of `HomotopyPushout f g`.** -/
theorem desc_unique {u : C(X, W)} {v : C(Y, W)} {H : (u.comp f).Homotopy (v.comp g)}
    {Φ : C(HomotopyPushout f g, W)} (hleft : Φ.comp (inl f g) = u)
    (hright : Φ.comp (inr f g) = v) (hcyl : ∀ p : I × A, Φ (mkCyl f g p) = H p) :
    Φ = desc u v H :=
  hom_ext hcyl (fun x ↦ DFunLike.congr_fun hleft x) (fun y ↦ DFunLike.congr_fun hright y)

/-- Induced 2-cocone homotopy from `Φ : C(HomotopyPushout f g, W)`. -/
def compCommHomotopy (Φ : C(HomotopyPushout f g, W)) :
    ((Φ.comp (inl f g)).comp f).Homotopy ((Φ.comp (inr f g)).comp g) where
  toContinuousMap := Φ.comp (mkCyl f g)
  map_zero_left a := by simp
  map_one_left a := by simp

/-- Evaluation of `compCommHomotopy Φ p`. -/
@[simp, grind =] theorem compCommHomotopy_apply (Φ : C(HomotopyPushout f g, W)) (p : I × A) :
    compCommHomotopy Φ p = Φ (mkCyl f g p) := rfl

/-- Homotopy component cancellation for `compCommHomotopy (desc u v H)`. -/
@[simp, grind =] theorem compCommHomotopy_desc (u : C(X, W)) (v : C(Y, W))
    (H : (u.comp f).Homotopy (v.comp g)) : compCommHomotopy (desc u v H) = H := by ext p; rfl

/-- Eta law reconstructing `Φ` from its restrictions and commuting homotopy via `desc`. -/
@[simp, grind =] theorem desc_inl_inr_compCommHomotopy (Φ : C(HomotopyPushout f g, W)) :
    desc (Φ.comp (inl f g)) (Φ.comp (inr f g)) (compCommHomotopy Φ) = Φ :=
  (desc_unique rfl rfl fun _ ↦ rfl).symm
variable (f g)
/-- **Bundled universal 2-cocone equivalence for `HomotopyPushout f g`.** -/
def universalEquiv :
    C(HomotopyPushout f g, W) ≃
      (u : C(X, W)) × (v : C(Y, W)) × (u.comp f).Homotopy (v.comp g) where
  toFun Φ := ⟨Φ.comp (inl f g), Φ.comp (inr f g), compCommHomotopy Φ⟩
  invFun T := desc T.1 T.2.1 T.2.2
  left_inv := desc_inl_inr_compCommHomotopy
  right_inv T := Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (compCommHomotopy_desc T.1 T.2.1 T.2.2))))

/-- First map component of `universalEquiv f g Φ`. -/
@[simp, grind =] theorem universalEquiv_apply_fst (Φ : C(HomotopyPushout f g, W)) :
    (universalEquiv f g Φ).1 = Φ.comp (inl f g) := rfl

/-- Second map component of `universalEquiv f g Φ`. -/
@[simp, grind =] theorem universalEquiv_apply_snd (Φ : C(HomotopyPushout f g, W)) :
    (universalEquiv f g Φ).2.1 = Φ.comp (inr f g) := rfl

/-- Homotopy component of `universalEquiv f g Φ`. -/
@[simp, grind =] theorem universalEquiv_apply_homotopy (Φ : C(HomotopyPushout f g, W)) :
    (universalEquiv f g Φ).2.2 = compCommHomotopy Φ := rfl

/-- Inverse of `universalEquiv f g` is `desc`. -/
@[simp, grind =] theorem universalEquiv_symm_apply
    (T : (u : C(X, W)) × (v : C(Y, W)) × (u.comp f).Homotopy (v.comp g)) :
    (universalEquiv f g).symm T = desc T.1 T.2.1 T.2.2 := rfl
variable {f g}
/-- Continuity criterion for maps out of `Z × HomotopyPushout f g` when `Z` is locally compact. -/
theorem continuous_prod_iff {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    {k : Z × HomotopyPushout f g → W} :
    Continuous k ↔
      (Continuous fun q : Z × (I × A) ↦ k (q.1, mkCyl f g q.2)) ∧
      (Continuous fun q : Z × X ↦ k (q.1, inl f g q.2)) ∧
      (Continuous fun q : Z × Y ↦ k (q.1, inr f g q.2)) := by
  refine ⟨fun hk ↦ ⟨hk.comp (by fun_prop), hk.comp (by fun_prop), hk.comp (by fun_prop)⟩,
    fun ⟨hcyl, hleft, hright⟩ ↦ isQuotientMap_sumElim.continuous_lift_prod_right ?_⟩
  rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  refine ⟨hcyl, ?_⟩
  rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  exact ⟨hleft, hright⟩
section Symm
variable (f g)
/-- **Symmetry homeomorphism** `HomotopyPushout f g ≃ₜ HomotopyPushout g f`. -/
def symmHomeomorph : HomotopyPushout f g ≃ₜ HomotopyPushout g f where
  toFun := desc (inr g f) (inl g f) (commHomotopy g f).symm
  invFun := desc (inr f g) (inl f g) (commHomotopy f g).symm
  left_inv := ind (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv := ind (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- Symmetry of `symmHomeomorph f g`. -/
@[simp, grind =] theorem symmHomeomorph_symm : (symmHomeomorph f g).symm = symmHomeomorph g f := rfl

/-- Action of `symmHomeomorph f g` on the cylinder `mkCyl f g p`. -/
@[simp, grind =] theorem symmHomeomorph_mkCyl (p : I × A) :
    symmHomeomorph f g (mkCyl f g p) = mkCyl g f (σ p.1, p.2) := rfl

/-- Action of `symmHomeomorph f g` on `inl f g x`. -/
@[simp, grind =] theorem symmHomeomorph_inl (x : X) :
    symmHomeomorph f g (inl f g x) = inr g f x := rfl

/-- Action of `symmHomeomorph f g` on `inr f g y`. -/
@[simp, grind =] theorem symmHomeomorph_inr (y : Y) :
    symmHomeomorph f g (inr f g y) = inl g f y := rfl
end Symm
/-- **Bridge to `TauCeti.MappingCylinder`:** `HomotopyPushout (id A) g ≃ₜ MappingCylinder g`. -/
def homeomorphMappingCylinder (g : C(A, Y)) :
    HomotopyPushout (ContinuousMap.id A) g ≃ₜ TauCeti.MappingCylinder g where
  toFun := desc (TauCeti.MappingCylinder.incl g) (TauCeti.MappingCylinder.mkBase g)
    { toContinuousMap := TauCeti.MappingCylinder.mkCyl g
      map_zero_left := fun a ↦ (TauCeti.MappingCylinder.incl_apply a).symm
      map_one_left := TauCeti.MappingCylinder.mkCyl_one }
  invFun := TauCeti.MappingCylinder.lift (mkCyl (ContinuousMap.id A) g)
    (inr (ContinuousMap.id A) g) mkCyl_one
  left_inv := ind (TauCeti.MappingCylinder.lift_mkCyl mkCyl_one)
    (fun a ↦ by
      rw [desc_inl, TauCeti.MappingCylinder.incl_apply,
        TauCeti.MappingCylinder.lift_mkCyl mkCyl_one, mkCyl_zero, ContinuousMap.id_apply])
    (TauCeti.MappingCylinder.lift_mkBase mkCyl_one)
  right_inv := TauCeti.MappingCylinder.ind
    (fun q ↦ by rw [TauCeti.MappingCylinder.lift_mkCyl mkCyl_one, desc_mkCyl]; rfl)
    (fun y ↦ by rw [TauCeti.MappingCylinder.lift_mkBase mkCyl_one, desc_inr])
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- Action of `homeomorphMappingCylinder g` on `mkCyl (id A) g p`. -/
@[simp, grind =] theorem homeomorphMappingCylinder_mkCyl (g : C(A, Y)) (p : I × A) :
    homeomorphMappingCylinder g (mkCyl (ContinuousMap.id A) g p) =
      TauCeti.MappingCylinder.mkCyl g p := rfl

/-- Action of `homeomorphMappingCylinder g` on `inl (id A) g a`. -/
@[simp, grind =] theorem homeomorphMappingCylinder_inl (g : C(A, Y)) (a : A) :
    homeomorphMappingCylinder g (inl (ContinuousMap.id A) g a) =
      TauCeti.MappingCylinder.incl g a := rfl

/-- Action of `homeomorphMappingCylinder g` on `inr (id A) g y`. -/
@[simp, grind =] theorem homeomorphMappingCylinder_inr (g : C(A, Y)) (y : Y) :
    homeomorphMappingCylinder g (inr (ContinuousMap.id A) g y) =
      TauCeti.MappingCylinder.mkBase g y := rfl

/-- Action of `(homeomorphMappingCylinder g).symm` on `MappingCylinder.mkCyl g p`. -/
@[simp, grind =] theorem homeomorphMappingCylinder_symm_mkCyl (g : C(A, Y)) (p : I × A) :
    (homeomorphMappingCylinder g).symm (TauCeti.MappingCylinder.mkCyl g p) =
      mkCyl (ContinuousMap.id A) g p :=
  TauCeti.MappingCylinder.lift_mkCyl (f := g) mkCyl_one p

/-- Action of `(homeomorphMappingCylinder g).symm` on `MappingCylinder.mkBase g y`. -/
@[simp, grind =] theorem homeomorphMappingCylinder_symm_mkBase (g : C(A, Y)) (y : Y) :
    (homeomorphMappingCylinder g).symm (TauCeti.MappingCylinder.mkBase g y) =
      inr (ContinuousMap.id A) g y :=
  TauCeti.MappingCylinder.lift_mkBase (f := g) mkCyl_one y
end HomotopyPushout
end HomotopyPushout

/-! ### 3. Leg-homotopy invariance for homotopy pullbacks and homotopy pushouts -/

noncomputable section HomotopyInvarianceHelpers
private def threeFoldReparam (t : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (16 * (t : ℝ) - 5)

private lemma continuous_threeFoldReparam : Continuous threeFoldReparam :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtypeVal).sub continuous_const)

private lemma threeFoldReparam_zero : threeFoldReparam 0 = 0 :=
  Set.projIcc_of_le_left zero_le_one (by norm_num)

private lemma threeFoldReparam_one : threeFoldReparam 1 = 1 :=
  Set.projIcc_of_right_le zero_le_one (by norm_num)

private lemma threeFoldReparam_of_le {t : I} (ht : (t : ℝ) ≤ 5 / 16) : threeFoldReparam t = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

private lemma threeFoldReparam_of_ge {t : I} (ht : 3 / 8 ≤ (t : ℝ)) : threeFoldReparam t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

private lemma threeFoldReparam_mid {t : I} (h1 : 5 / 16 ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ 3 / 8) :
    (threeFoldReparam t : ℝ) = 16 * (t : ℝ) - 5 :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)

private def threeFoldReparamHomotopy :
    (⟨⟨threeFoldReparam, continuous_threeFoldReparam⟩, threeFoldReparam_zero,
      threeFoldReparam_one⟩ : Path (0 : I) (1 : I)).Homotopy ⟨ContinuousMap.id I, rfl, rfl⟩ :=
  (Path.Homotopy.reparam ⟨ContinuousMap.id I, rfl, rfl⟩
    threeFoldReparam continuous_threeFoldReparam threeFoldReparam_zero threeFoldReparam_one).symm

private def shrinkStage {W : Type w'} [TopologicalSpace W] {Z : Type w} [TopologicalSpace Z]
    {a₀ a₁ : C(W, Z)} (A : a₀.Homotopy a₁) (s : I) : a₀.Homotopy (A.curry (σ s)) where
  toFun tx := A (⟨(σ s : ℝ) * (tx.1 : ℝ), unitInterval.mul_mem (σ s).property tx.1.property⟩, tx.2)
  continuous_toFun := A.continuous.comp
    (((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd)
  map_zero_left w := by
    rw [← A.apply_zero w]; exact congrArg A (Prod.ext (Subtype.ext (by simp)) rfl)
  map_one_left _ := congrArg A (Prod.ext (Subtype.ext (by simp)) rfl)

private def shrinkProd {W : Type w'} [TopologicalSpace W] {Z : Type w} [TopologicalSpace Z]
    {a₀ a₁ : C(W, Z)} (A : a₀.Homotopy a₁) :
    (a₀.comp (ContinuousMap.snd (α := I))).Homotopy
      ⟨fun q : I × W ↦ A (σ q.1, q.2),
        A.continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩ where
  toFun q := A (⟨(σ q.2.1 : ℝ) * (q.1 : ℝ), unitInterval.mul_mem (σ q.2.1).property q.1.property⟩,
    q.2.2)
  continuous_toFun := A.continuous.comp
    ((((continuous_subtypeVal.comp (continuous_symm.comp
      (continuous_fst.comp continuous_snd))).mul
        (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_snd))
  map_zero_left q := by
    change A _ = a₀ q.2; rw [← A.apply_zero q.2]
    exact congrArg A (Prod.ext (Subtype.ext (by simp)) rfl)
  map_one_left _ := congrArg A (Prod.ext (Subtype.ext (by simp)) rfl)

private def cancelStage {W : Type w'} [TopologicalSpace W] {Z : Type w} [TopologicalSpace Z]
    {a₀ a₁ b₀ b₁ : C(W, Z)} (A : a₀.Homotopy a₁) (M : a₀.Homotopy b₀) (B : b₀.Homotopy b₁)
    (s : I) : a₀.Homotopy b₀ :=
  ((shrinkStage A s).trans (((shrinkStage A s).symm.trans M).trans (shrinkStage B s))).trans
    (shrinkStage B s).symm

private def cancelHomotopy {W : Type w'} [TopologicalSpace W] {Z : Type w} [TopologicalSpace Z]
    {a₀ a₁ b₀ b₁ : C(W, Z)} (A : a₀.Homotopy a₁) (M : a₀.Homotopy b₀) (B : b₀.Homotopy b₁) :
    (((A.trans ((A.symm.trans M).trans B)).trans B.symm).toContinuousMap).Homotopy
      (M.toContinuousMap.comp
        ((⟨threeFoldReparam, continuous_threeFoldReparam⟩ : C(I, I)).prodMap (.id W))) where
  toFun sq := cancelStage A M B sq.1 sq.2
  continuous_toFun := by
    let H_tot := ((shrinkProd A).trans (((shrinkProd A).symm.trans
      (M.compContinuousMap (ContinuousMap.snd (α := I)))).trans (shrinkProd B))).trans
        (shrinkProd B).symm
    have h_eq : (fun sq : I × (I × W) ↦ cancelStage A M B sq.1 sq.2) =
        fun sq ↦ H_tot (sq.2.1, (sq.1, sq.2.2)) := by
      ext ⟨s, t, w⟩
      simp only [cancelStage, shrinkStage, H_tot, shrinkProd,
        ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply,
        ContinuousMap.Homotopy.compContinuousMap_apply]
      rfl
    rw [h_eq]
    exact H_tot.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  map_zero_left := fun ⟨t, w⟩ ↦ by
    have hA0 (u : I) : shrinkStage A 0 (u, w) = A (u, w) :=
      congrArg A (Prod.ext (Subtype.ext (by simp)) rfl)
    have hB0 (u : I) : shrinkStage B 0 (u, w) = B (u, w) :=
      congrArg B (Prod.ext (Subtype.ext (by simp)) rfl)
    change cancelStage A M B 0 (t, w) = ((A.trans ((A.symm.trans M).trans B)).trans B.symm) (t, w)
    simp only [cancelStage, ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply,
      hA0, hB0]
  map_one_left := fun ⟨t, w⟩ ↦ by
    have hA1 (u : I) : shrinkStage A 1 (u, w) = a₀ w := by
      change A _ = a₀ w; rw [← A.apply_zero w]
      exact congrArg A (Prod.ext (Subtype.ext (by simp)) rfl)
    have hB1 (u : I) : shrinkStage B 1 (u, w) = b₀ w := by
      change B _ = b₀ w; rw [← B.apply_zero w]
      exact congrArg B (Prod.ext (Subtype.ext (by simp)) rfl)
    change cancelStage A M B 1 (t, w) = M (threeFoldReparam t, w)
    simp only [cancelStage, ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply,
      hA1, hB1]
    split_ifs with h1 h2 h3 h4
    · rw [threeFoldReparam_of_le (by linarith), M.apply_zero]
    · rw [threeFoldReparam_of_le (by linarith), M.apply_zero]
    · congr 1; refine Prod.ext (Subtype.ext ?_) rfl
      rw [threeFoldReparam_mid (by linarith [not_le.1 h4]) (by linarith)]; dsimp; ring
    · rw [threeFoldReparam_of_ge (by linarith [not_le.1 h3]), M.apply_one]
    · rw [threeFoldReparam_of_ge (by linarith [not_le.1 h1]), M.apply_one]

private lemma cancelHomotopy_zero_left {W : Type w'} [TopologicalSpace W] {Z : Type w}
    [TopologicalSpace Z] {a₀ a₁ b₀ b₁ : C(W, Z)}
    (A : a₀.Homotopy a₁) (M : a₀.Homotopy b₀) (B : b₀.Homotopy b₁) (s : I) (w : W) :
    cancelHomotopy A M B (s, (0, w)) = a₀ w :=
  (cancelStage A M B s).apply_zero w

private lemma cancelHomotopy_one_left {W : Type w'} [TopologicalSpace W] {Z : Type w}
    [TopologicalSpace Z] {a₀ a₁ b₀ b₁ : C(W, Z)}
    (A : a₀.Homotopy a₁) (M : a₀.Homotopy b₀) (B : b₀.Homotopy b₁) (s : I) (w : W) :
    cancelHomotopy A M B (s, (1, w)) = b₀ w :=
  (cancelStage A M B s).apply_one w
end HomotopyInvarianceHelpers
section HomotopyPullbackInvariance
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
namespace HomotopyPullback
variable {f₀ f₁ : C(X, Z)} {g₀ g₁ : C(Y, Z)}
/-- Map `HomotopyPullback f₀ g₀ → HomotopyPullback f₁ g₁` induced by `F` and `G`. -/
noncomputable def congrMap (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    C(HomotopyPullback f₀ g₀, HomotopyPullback f₁ g₁) :=
  lift (fst f₀ g₀) (snd f₀ g₀)
    (((F.symm.compContinuousMap (fst f₀ g₀)).trans (commHomotopy f₀ g₀)).trans
      (G.compContinuousMap (snd f₀ g₀)))

/-- First projection of `congrMap F G p`. -/
@[grind =] theorem fst_congrMap (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (p : HomotopyPullback f₀ g₀) : fst f₁ g₁ (congrMap F G p) = fst f₀ g₀ p := rfl

/-- Second projection of `congrMap F G p`. -/
@[grind =] theorem snd_congrMap (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (p : HomotopyPullback f₀ g₀) : snd f₁ g₁ (congrMap F G p) = snd f₀ g₀ p := rfl

/-- Left projection compatibility of `congrMap F G`. -/
@[simp, grind =] theorem fst_comp_congrMap (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    (fst f₁ g₁).comp (congrMap F G) = fst f₀ g₀ := rfl

/-- Right projection compatibility of `congrMap F G`. -/
@[simp, grind =] theorem snd_comp_congrMap (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    (snd f₁ g₁).comp (congrMap F G) = snd f₀ g₀ := rfl

/-- `congrMap F.symm G.symm` is a left homotopy inverse to `congrMap F G`. -/
theorem congrMap_symm_comp_congrMap_homotopic (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    ((congrMap F.symm G.symm).comp (congrMap F G)).Homotopic
      (ContinuousMap.id (HomotopyPullback f₀ g₀)) := by
  let P := HomotopyPullback f₀ g₀
  let C := cancelHomotopy (F.compContinuousMap (fst f₀ g₀)) (commHomotopy f₀ g₀)
    (G.compContinuousMap (snd f₀ g₀))
  let m : C(P, P) := lift (fst f₀ g₀) (snd f₀ g₀)
    { toFun := fun q ↦ path f₀ g₀ q.2 (threeFoldReparam q.1)
      continuous_toFun := ((path f₀ g₀).continuous.comp continuous_snd).eval
        (continuous_threeFoldReparam.comp continuous_fst)
      map_zero_left := fun p ↦ (congrArg (path f₀ g₀ p) threeFoldReparam_zero).trans p.property.1
      map_one_left := fun p ↦ (congrArg (path f₀ g₀ p) threeFoldReparam_one).trans p.property.2 }
  have h_shrink : ((congrMap F.symm G.symm).comp (congrMap F G)).Homotopic m := by
    refine ⟨{
      toFun := fun sp ↦
        ⟨(fst f₀ g₀ sp.2, snd f₀ g₀ sp.2,
          ⟨fun t ↦ C (sp.1, (t, sp.2)),
            C.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩),
          cancelHomotopy_zero_left _ _ _ sp.1 sp.2, cancelHomotopy_one_left _ _ _ sp.1 sp.2⟩
      continuous_toFun := ?_
      map_zero_left := fun p ↦ ext rfl rfl (ContinuousMap.ext fun t ↦ by
        change C (0, (t, p)) =
          (((F.symm.symm.compContinuousMap (fst f₁ g₁)).trans (commHomotopy f₁ g₁)).trans
            (G.symm.compContinuousMap (snd f₁ g₁))) (t, congrMap F G p)
        rw [C.apply_zero, F.symm_symm]
        simp only [ContinuousMap.Homotopy.coe_toContinuousMap, ContinuousMap.Homotopy.trans_apply,
          ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.compContinuousMap_apply,
          fst_congrMap, snd_congrMap, commHomotopy_apply]
        by_cases h1 : (t : ℝ) ≤ 1 / 2
        · simp only [dite_eq_left_of_eq_true (eq_true h1)]
          by_cases h2 : 2 * (t : ℝ) ≤ 1 / 2
          · simp only [dite_eq_left_of_eq_true (eq_true h2)]
          · simp only [dite_eq_right_of_eq_false (eq_false h2)]
            change _ = path f₁ g₁ (congrMap F G p) ⟨2 * (2 * (t : ℝ)) - 1, _⟩
            rw [congrMap, path_lift_apply]
            simp only [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply,
              ContinuousMap.Homotopy.compContinuousMap_apply, commHomotopy_apply]
        · simp only [dite_eq_right_of_eq_false (eq_false h1)])
      map_one_left := fun p ↦ ext rfl rfl (ContinuousMap.ext fun t ↦ C.apply_one (t, p)) }⟩
    refine (((fst f₀ g₀).continuous.comp continuous_snd).prodMk
      (((snd f₀ g₀).continuous.comp continuous_snd).prodMk ?_)).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact C.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  let K := threeFoldReparamHomotopy
  refine h_shrink.trans ⟨{
    toFun := fun sp ↦
      ⟨(sp.2.val.1, sp.2.val.2.1,
        sp.2.val.2.2.comp ⟨fun t ↦ K (sp.1, t),
          K.continuous.comp (continuous_const.prodMk continuous_id)⟩),
        (congrArg sp.2.val.2.2 (K.source sp.1)).trans sp.2.property.1,
        (congrArg sp.2.val.2.2 (K.target sp.1)).trans sp.2.property.2⟩
    continuous_toFun := ?_
    map_zero_left := fun p ↦ ext rfl rfl (ContinuousMap.ext fun t ↦ by
      change p.val.2.2 (K (0, t)) = p.val.2.2 (threeFoldReparam t); rw [K.apply_zero]; rfl)
    map_one_left := fun p ↦ ext rfl rfl (ContinuousMap.ext fun t ↦ by
      change p.val.2.2 (K (1, t)) = p.val.2.2 t; rw [K.apply_one]; rfl) }⟩
  refine ((continuous_subtypeVal.comp continuous_snd).fst.prodMk
    (((continuous_subtypeVal.comp continuous_snd).snd.fst).prodMk ?_)).subtype_mk _
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).snd.snd).eval
    (K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

/-- `congrMap F G` is a right homotopy inverse to `congrMap F.symm G.symm`. -/
theorem congrMap_comp_congrMap_symm_homotopic (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    ((congrMap F G).comp (congrMap F.symm G.symm)).Homotopic
      (ContinuousMap.id (HomotopyPullback f₁ g₁)) := by
  have h := congrMap_symm_comp_congrMap_homotopic F.symm G.symm
  rwa [F.symm_symm, G.symm_symm] at h

/-- **Leg-homotopy invariance** `HomotopyPullback f₀ g₀ ≃ₕ HomotopyPullback f₁ g₁`. -/
noncomputable def congrHomotopyEquiv (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    HomotopyPullback f₀ g₀ ≃ₕ HomotopyPullback f₁ g₁ where
  toFun := congrMap F G
  invFun := congrMap F.symm G.symm
  left_inv := congrMap_symm_comp_congrMap_homotopic F G
  right_inv := congrMap_comp_congrMap_symm_homotopic F G

/-- Evaluation of `congrHomotopyEquiv F G` equals `congrMap F G`. -/
@[simp, grind =] theorem congrHomotopyEquiv_apply (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (p : HomotopyPullback f₀ g₀) : congrHomotopyEquiv F G p = congrMap F G p := rfl

/-- Evaluation of `(congrHomotopyEquiv F G).symm` equals `congrMap F.symm G.symm`. -/
@[simp, grind =] theorem congrHomotopyEquiv_symm_apply (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (q : HomotopyPullback f₁ g₁) :
    (congrHomotopyEquiv F G).symm q = congrMap F.symm G.symm q := rfl
end HomotopyPullback
end HomotopyPullbackInvariance
noncomputable section HomotopyPushoutInvariance
variable {A : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
namespace HomotopyPushout
variable {f₀ f₁ : C(A, X)} {g₀ g₁ : C(A, Y)}
/-- Map `HomotopyPushout f₀ g₀ → HomotopyPushout f₁ g₁` induced by `F` and `G`. -/
def congrMap (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    C(HomotopyPushout f₀ g₀, HomotopyPushout f₁ g₁) :=
  desc (inl f₁ g₁) (inr f₁ g₁)
    ((((ContinuousMap.Homotopy.refl (inl f₁ g₁)).comp F).trans (commHomotopy f₁ g₁)).trans
      ((ContinuousMap.Homotopy.refl (inr f₁ g₁)).comp G.symm))

/-- Evaluation of `congrMap F G` on `inl f₀ g₀ x`. -/
@[simp, grind =] theorem congrMap_inl (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) (x : X) :
    congrMap F G (inl f₀ g₀ x) = inl f₁ g₁ x := rfl

/-- Evaluation of `congrMap F G` on `inr f₀ g₀ y`. -/
@[simp, grind =] theorem congrMap_inr (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) (y : Y) :
    congrMap F G (inr f₀ g₀ y) = inr f₁ g₁ y := rfl

/-- Left leg compatibility of `congrMap F G`. -/
@[simp, grind =] theorem congrMap_comp_inl (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    (congrMap F G).comp (inl f₀ g₀) = inl f₁ g₁ := rfl

/-- Right leg compatibility of `congrMap F G`. -/
@[simp, grind =] theorem congrMap_comp_inr (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    (congrMap F G).comp (inr f₀ g₀) = inr f₁ g₁ := rfl

/-- `congrMap F.symm G.symm` is a left homotopy inverse to `congrMap F G`. -/
theorem congrMap_symm_comp_congrMap_homotopic (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    ((congrMap F.symm G.symm).comp (congrMap F G)).Homotopic
      (ContinuousMap.id (HomotopyPushout f₀ g₀)) := by
  let P := HomotopyPushout f₀ g₀
  let C := cancelHomotopy ((ContinuousMap.Homotopy.refl (inl f₀ g₀)).comp F)
    (commHomotopy f₀ g₀) ((ContinuousMap.Homotopy.refl (inr f₀ g₀)).comp G)
  let m : C(P, P) := desc (inl f₀ g₀) (inr f₀ g₀)
    { toFun := fun q ↦ mkCyl f₀ g₀ (threeFoldReparam q.1, q.2)
      continuous_toFun := (mkCyl f₀ g₀).continuous.comp
        ((continuous_threeFoldReparam.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun a ↦ by
        change mkCyl f₀ g₀ (threeFoldReparam 0, a) = inl f₀ g₀ (f₀ a)
        rw [threeFoldReparam_zero, mkCyl_zero]
      map_one_left := fun a ↦ by
        change mkCyl f₀ g₀ (threeFoldReparam 1, a) = inr f₀ g₀ (g₀ a)
        rw [threeFoldReparam_one, mkCyl_one] }
  have h_shrink : ((congrMap F.symm G.symm).comp (congrMap F G)).Homotopic m := ⟨{
    toFun := fun sz ↦ desc (inl f₀ g₀) (inr f₀ g₀)
      { toFun := fun q ↦ C (sz.1, q)
        continuous_toFun := C.continuous.comp (continuous_const.prodMk continuous_id)
        map_zero_left := fun a ↦ cancelHomotopy_zero_left _ _ _ sz.1 a
        map_one_left := fun a ↦ cancelHomotopy_one_left _ _ _ sz.1 a } sz.2
    continuous_toFun := continuous_prod_iff.2
      ⟨C.continuous, (inl f₀ g₀).continuous.comp continuous_snd,
        (inr f₀ g₀).continuous.comp continuous_snd⟩
    map_zero_left := ind
      (fun ⟨t, a⟩ ↦ by
        change C (0, (t, a)) = congrMap F.symm G.symm (congrMap F G (mkCyl f₀ g₀ (t, a)))
        rw [C.apply_zero, show congrMap F G (mkCyl f₀ g₀ (t, a)) =
          ((((ContinuousMap.Homotopy.refl (inl f₁ g₁)).comp F).trans
            (commHomotopy f₁ g₁)).trans
              ((ContinuousMap.Homotopy.refl (inr f₁ g₁)).comp G.symm)) (t, a) from rfl]
        simp only [ContinuousMap.Homotopy.coe_toContinuousMap, ContinuousMap.Homotopy.trans_apply,
          ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.comp_apply,
          ContinuousMap.Homotopy.refl_apply, commHomotopy_apply]
        by_cases h1 : (t : ℝ) ≤ 1 / 2
        · simp only [dite_eq_left_of_eq_true (eq_true h1)]
          by_cases h2 : 2 * (t : ℝ) ≤ 1 / 2
          · simp only [dite_eq_left_of_eq_true (eq_true h2), congrMap_inl]
          · simp only [dite_eq_right_of_eq_false (eq_false h2)]
            change _ = congrMap F.symm G.symm (mkCyl f₁ g₁ (⟨2 * (2 * (t : ℝ)) - 1, _⟩, a))
            rw [congrMap, desc_mkCyl]
            simp only [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply,
              ContinuousMap.Homotopy.comp_apply, ContinuousMap.Homotopy.refl_apply,
              commHomotopy_apply, symm_symm]
        · simp only [dite_eq_right_of_eq_false (eq_false h1), congrMap_inr])
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    map_one_left := ind C.apply_one (fun _ ↦ rfl) (fun _ ↦ rfl) }⟩
  let K := threeFoldReparamHomotopy
  exact h_shrink.trans ⟨{
    toFun := fun sz ↦ desc (inl f₀ g₀) (inr f₀ g₀)
      { toFun := fun q ↦ mkCyl f₀ g₀ (K (sz.1, q.1), q.2)
        continuous_toFun := (mkCyl f₀ g₀).continuous.comp
          ((K.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
        map_zero_left := fun a ↦ by
          change mkCyl f₀ g₀ (K (sz.1, 0), a) = inl f₀ g₀ (f₀ a); rw [K.source, mkCyl_zero]
        map_one_left := fun a ↦ by
          change mkCyl f₀ g₀ (K (sz.1, 1), a) = inr f₀ g₀ (g₀ a); rw [K.target, mkCyl_one] } sz.2
    continuous_toFun := continuous_prod_iff.2
      ⟨(mkCyl f₀ g₀).continuous.comp
        ((K.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)),
        (inl f₀ g₀).continuous.comp continuous_snd, (inr f₀ g₀).continuous.comp continuous_snd⟩
    map_zero_left := ind
      (fun q ↦ by
        change mkCyl f₀ g₀ (K (0, q.1), q.2) = mkCyl f₀ g₀ (threeFoldReparam q.1, q.2)
        rw [K.apply_zero]; rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    map_one_left := ind
      (fun q ↦ by
        change mkCyl f₀ g₀ (K (1, q.1), q.2) = mkCyl f₀ g₀ q
        rw [K.apply_one]; exact congrArg (mkCyl f₀ g₀) (Prod.ext rfl rfl))
      (fun _ ↦ rfl) (fun _ ↦ rfl) }⟩

/-- `congrMap F G` is a right homotopy inverse to `congrMap F.symm G.symm`. -/
theorem congrMap_comp_congrMap_symm_homotopic (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    ((congrMap F G).comp (congrMap F.symm G.symm)).Homotopic
      (ContinuousMap.id (HomotopyPushout f₁ g₁)) := by
  have h := congrMap_symm_comp_congrMap_homotopic F.symm G.symm
  rwa [F.symm_symm, G.symm_symm] at h

/-- **Leg-homotopy invariance** `HomotopyPushout f₀ g₀ ≃ₕ HomotopyPushout f₁ g₁`. -/
def congrHomotopyEquiv (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    HomotopyPushout f₀ g₀ ≃ₕ HomotopyPushout f₁ g₁ where
  toFun := congrMap F G
  invFun := congrMap F.symm G.symm
  left_inv := congrMap_symm_comp_congrMap_homotopic F G
  right_inv := congrMap_comp_congrMap_symm_homotopic F G

/-- Evaluation of `congrHomotopyEquiv F G` equals `congrMap F G`. -/
@[simp, grind =] theorem congrHomotopyEquiv_apply (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (z : HomotopyPushout f₀ g₀) : congrHomotopyEquiv F G z = congrMap F G z := rfl

/-- Evaluation of `(congrHomotopyEquiv F G).symm` equals `congrMap F.symm G.symm`. -/
@[simp, grind =] theorem congrHomotopyEquiv_symm_apply (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (z : HomotopyPushout f₁ g₁) :
    (congrHomotopyEquiv F G).symm z = congrMap F.symm G.symm z := rfl
end HomotopyPushout
end HomotopyPushoutInvariance

/-! ### 4. Hurewicz fibration comparison and non-fibrant witness -/

section FibrationAndWitness
namespace HomotopyPullback
section Fibration
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
/-- **Hurewicz fibration comparison (right leg):** `fromPullback f g` is a homotopy equivalence. -/
noncomputable def pullbackHomotopyEquivOfRight {f : C(X, Z)} {g : C(Y, Z)}
    (hg : TauCeti.IsHurewiczFibration.{max u v w} g) :
    {p : X × Y // f p.1 = g p.2} ≃ₕ HomotopyPullback f g :=
  let hlift : ∃ L : C(I × HomotopyPullback f g, Y),
      (∀ q, g (L q) = path f g q.2 (σ q.1)) ∧ ∀ p, L (0, p) = snd f g p := by
    obtain ⟨L, hL, hL0⟩ := hg.hasHomotopyLiftingProperty (HomotopyPullback f g) (snd f g)
      ⟨fun q ↦ path f g q.2 (σ q.1),
        ((path f g).continuous.comp continuous_snd).eval (continuous_symm.comp continuous_fst)⟩
      fun p ↦ by change path f g p (σ 0) = g (snd f g p); rw [symm_zero]; exact p.property.2
    exact ⟨L, fun q ↦ congrFun hL q, hL0⟩
  { toFun := fromPullback f g
    invFun :=
      let L := hlift.choose
      let hL := hlift.choose_spec.1
      have hρ : ∀ p : HomotopyPullback f g, f (fst f g p) = g (L (1, p)) := fun p ↦ by
        rw [hL (1, p), symm_one]; exact p.property.1.symm
      ⟨fun p ↦ ⟨(fst f g p, L (1, p)), hρ p⟩,
        ((fst f g).continuous.prodMk
          (L.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk hρ⟩
    left_inv := by
      let L := hlift.choose
      have hL := hlift.choose_spec.1
      have hL0 := hlift.choose_spec.2
      have hleft : ∀ sq : I × {p : X × Y // f p.1 = g p.2},
          f sq.2.val.1 = g (L (sq.1, fromPullback f g sq.2)) := fun sq ↦ by
        rw [hL (sq.1, fromPullback f g sq.2), path_fromPullback, ContinuousMap.const_apply]
      exact ContinuousMap.Homotopic.symm ⟨{
        toFun := fun sq ↦ ⟨(sq.2.val.1, L (sq.1, fromPullback f g sq.2)), hleft sq⟩
        continuous_toFun := ((continuous_subtypeVal.comp continuous_snd).fst.prodMk
          (L.continuous.comp (continuous_fst.prodMk
            ((fromPullback f g).continuous.comp continuous_snd)))).subtype_mk hleft
        map_zero_left := fun q ↦ Subtype.ext (Prod.ext rfl (hL0 (fromPullback f g q)))
        map_one_left := fun _ ↦ rfl }⟩
    right_inv := by
      let L := hlift.choose
      have hL := hlift.choose_spec.1
      have hL0 := hlift.choose_spec.2
      have hright : ∀ sp : I × HomotopyPullback f g,
          path f g sp.2 ⟨(σ sp.1 : ℝ) * ((0 : I) : ℝ),
            unitInterval.mul_mem (σ sp.1).property (0 : I).property⟩ =
            f (fst f g sp.2) ∧
          path f g sp.2 ⟨(σ sp.1 : ℝ) * ((1 : I) : ℝ),
            unitInterval.mul_mem (σ sp.1).property (1 : I).property⟩ =
            g (L sp) := fun sp ↦
        ⟨by rw [← path_apply_zero f g sp.2]; exact congrArg (path f g sp.2) (Subtype.ext (by simp)),
         by rw [hL sp]; exact congrArg (path f g sp.2) (Subtype.ext (by simp))⟩
      refine ContinuousMap.Homotopic.symm ⟨{
        toFun := fun sp ↦
          ⟨(fst f g sp.2, L sp,
            ⟨fun t ↦ path f g sp.2 ⟨(σ sp.1 : ℝ) * (t : ℝ),
              unitInterval.mul_mem (σ sp.1).property t.property⟩,
              (path f g sp.2).continuous.comp
                ((continuous_const.mul continuous_subtypeVal).subtype_mk _)⟩),
            hright sp⟩
        continuous_toFun := ?_
        map_zero_left := fun p ↦ ext rfl (hL0 p)
          (ContinuousMap.ext fun _ ↦ congrArg (path f g p) (Subtype.ext (by simp)))
        map_one_left := fun p ↦ ext rfl rfl (ContinuousMap.ext fun t ↦ by
          change path f g p ⟨(σ (1 : I) : ℝ) * (t : ℝ), _⟩ = f (fst f g p)
          rw [← path_apply_zero f g p]; exact congrArg (path f g p) (Subtype.ext (by simp))) }⟩
      refine (((fst f g).continuous.comp continuous_snd).prodMk
        (L.continuous.prodMk ?_)).subtype_mk hright
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact ((path f g).continuous.comp (continuous_snd.comp continuous_fst)).eval
        ((((continuous_subtypeVal.comp (continuous_symm.comp
          (continuous_fst.comp continuous_fst))).mul
            (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)) }

/-- Forward map of `pullbackHomotopyEquivOfRight hg` is `fromPullback f g`. -/
@[simp, grind =] theorem pullbackHomotopyEquivOfRight_toFun {f : C(X, Z)} {g : C(Y, Z)}
    (hg : TauCeti.IsHurewiczFibration.{max u v w} g) :
    (pullbackHomotopyEquivOfRight (f := f) hg).toFun = fromPullback f g := rfl

/-- Evaluation of `pullbackHomotopyEquivOfRight hg` equals `fromPullback f g`. -/
@[grind =] theorem pullbackHomotopyEquivOfRight_apply {f : C(X, Z)} {g : C(Y, Z)}
    (hg : TauCeti.IsHurewiczFibration.{max u v w} g) (p : {p : X × Y // f p.1 = g p.2}) :
    pullbackHomotopyEquivOfRight (f := f) hg p = fromPullback f g p := rfl

/-- When `g` is a Hurewicz fibration, `fromPullback f g` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fromPullback_of_right {f : C(X, Z)} {g : C(Y, Z)}
    (hg : TauCeti.IsHurewiczFibration.{max u v w} g) :
    (fromPullback f g).IsWeakHomotopyEquivalence :=
  pullbackHomotopyEquivOfRight_toFun (f := f) hg ▸
    (pullbackHomotopyEquivOfRight (f := f) hg).isWeakHomotopyEquivalence

/-- Symmetry homeomorphism on strict topological pullbacks. -/
def strictPullbackSymmHomeomorph (f : C(X, Z)) (g : C(Y, Z)) :
    {p : X × Y // f p.1 = g p.2} ≃ₜ {q : Y × X // g q.1 = f q.2} where
  toFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  invFun q := ⟨(q.val.2, q.val.1), q.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.snd.prodMk continuous_subtypeVal.fst).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.snd.prodMk continuous_subtypeVal.fst).subtype_mk _

/-- Underlying pair of `strictPullbackSymmHomeomorph f g p`. -/
@[simp, grind =] theorem strictPullbackSymmHomeomorph_val {f : C(X, Z)} {g : C(Y, Z)}
    (p : {p : X × Y // f p.1 = g p.2}) :
    (strictPullbackSymmHomeomorph f g p).val = (p.val.2, p.val.1) := rfl

/-- **Hurewicz fibration comparison (left leg):** `fromPullback f g` is a homotopy equivalence. -/
noncomputable def pullbackHomotopyEquivOfLeft {f : C(X, Z)} {g : C(Y, Z)}
    (hf : TauCeti.IsHurewiczFibration.{max v u w} f) :
    {p : X × Y // f p.1 = g p.2} ≃ₕ HomotopyPullback f g :=
  let e : {p : X × Y // f p.1 = g p.2} ≃ₕ HomotopyPullback f g :=
    ((strictPullbackSymmHomeomorph f g).toHomotopyEquiv.trans
      (pullbackHomotopyEquivOfRight (f := g) hf)).trans (symmHomeomorph g f).toHomotopyEquiv
  have he : e.toFun = fromPullback f g := ContinuousMap.ext fun p ↦ by
    change symmHomeomorph g f
      (pullbackHomotopyEquivOfRight (f := g) hf (strictPullbackSymmHomeomorph f g p)) =
        fromPullback f g p
    rw [pullbackHomotopyEquivOfRight_apply, symmHomeomorph_fromPullback]; rfl
  { toFun := fromPullback f g
    invFun := e.invFun
    left_inv := he ▸ e.left_inv
    right_inv := he ▸ e.right_inv }

/-- Forward map of `pullbackHomotopyEquivOfLeft hf` is `fromPullback f g`. -/
@[simp, grind =] theorem pullbackHomotopyEquivOfLeft_toFun {f : C(X, Z)} {g : C(Y, Z)}
    (hf : TauCeti.IsHurewiczFibration.{max v u w} f) :
    (pullbackHomotopyEquivOfLeft (g := g) hf).toFun = fromPullback f g := rfl

/-- Evaluation of `pullbackHomotopyEquivOfLeft hf` equals `fromPullback f g`. -/
@[grind =] theorem pullbackHomotopyEquivOfLeft_apply {f : C(X, Z)} {g : C(Y, Z)}
    (hf : TauCeti.IsHurewiczFibration.{max v u w} f) (p : {p : X × Y // f p.1 = g p.2}) :
    pullbackHomotopyEquivOfLeft (g := g) hf p = fromPullback f g p := rfl

/-- When `f` is a Hurewicz fibration, `fromPullback f g` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fromPullback_of_left {f : C(X, Z)} {g : C(Y, Z)}
    (hf : TauCeti.IsHurewiczFibration.{max v u w} f) :
    (fromPullback f g).IsWeakHomotopyEquivalence :=
  pullbackHomotopyEquivOfLeft_toFun (g := g) hf ▸
    (pullbackHomotopyEquivOfLeft (g := g) hf).isWeakHomotopyEquivalence
end Fibration
section RealWitness
/-- On `[Nontrivial] ℝ`, the strict pullback of `const Unit 0` and `const Unit 1` is empty. -/
instance instIsEmptyStrictPullbackConstZeroOneReal :
    IsEmpty {p : Unit × Unit //
      ContinuousMap.const Unit (0 : ℝ) p.1 = ContinuousMap.const Unit (1 : ℝ) p.2} :=
  ⟨fun p ↦ zero_ne_one p.property⟩

/-- On `[Nontrivial] ℝ`, `HomotopyPullback (const Unit 0) (const Unit 1)` is nonempty. -/
instance instNonemptyHomotopyPullbackConstZeroOneReal :
    Nonempty (HomotopyPullback (ContinuousMap.const Unit (0 : ℝ))
      (ContinuousMap.const Unit (1 : ℝ))) :=
  ⟨⟨((), (), ⟨Subtype.val, continuous_subtypeVal⟩), rfl, rfl⟩⟩

/-- On `[Nontrivial] ℝ`, `HomotopyPullback (const Unit 0) (const Unit 1)` is contractible. -/
instance instContractibleSpaceHomotopyPullbackConstZeroOneReal :
    ContractibleSpace (HomotopyPullback (ContinuousMap.const Unit (0 : ℝ))
      (ContinuousMap.const Unit (1 : ℝ))) := by
  let P := HomotopyPullback (ContinuousMap.const Unit (0 : ℝ))
    (ContinuousMap.const Unit (1 : ℝ))
  let p₀ : P := ⟨((), (), ⟨Subtype.val, continuous_subtypeVal⟩), rfl, rfl⟩
  refine (contractible_iff_id_nullhomotopic P).2 ⟨p₀, ⟨{
    toFun := fun sq ↦
      ⟨((), (), ⟨fun t ↦ (1 - (sq.1 : ℝ)) * sq.2.val.2.2 t + (sq.1 : ℝ) * (t : ℝ), by fun_prop⟩),
        by dsimp; rw [sq.2.property.1]; simp,
        by dsimp; rw [sq.2.property.2]; simp⟩
    continuous_toFun := by
      refine (continuous_const.prodMk (continuous_const.prodMk ?_)).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (((continuous_const.sub
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).mul
          (((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).snd.snd).eval
            continuous_snd)).add
              ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).mul
                (continuous_subtypeVal.comp continuous_snd)))
    map_zero_left := fun _ ↦
      ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        (ContinuousMap.ext fun _ ↦ by dsimp; ring)
    map_one_left := fun _ ↦
      ext rfl rfl (ContinuousMap.ext fun t ↦ by
        change (1 - (1 : ℝ)) * _ + (1 : ℝ) * (t : ℝ) = (t : ℝ); ring) }⟩⟩

/-- **Non-fibrant failure witness on `[Nontrivial] ℝ`:** `fromPullback` is not a weak homotopy
equivalence for `const Unit (0 : ℝ)` and `const Unit (1 : ℝ)`. -/
theorem not_isWeakHomotopyEquivalence_fromPullback_const_zero_one_real :
    ¬ (fromPullback (ContinuousMap.const Unit (0 : ℝ))
        (ContinuousMap.const Unit (1 : ℝ))).IsWeakHomotopyEquivalence := by
  intro h
  obtain ⟨q, -⟩ := h.exists_joined
    (⟨((), (), ⟨Subtype.val, continuous_subtypeVal⟩), rfl, rfl⟩ :
      HomotopyPullback (ContinuousMap.const Unit (0 : ℝ)) (ContinuousMap.const Unit (1 : ℝ)))
  exact isEmptyElim q
end RealWitness
end HomotopyPullback
end FibrationAndWitness
end
