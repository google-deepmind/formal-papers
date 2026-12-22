module

public import PaperLib.AlgebraicTopology.FundamentalGroup.Suspension
public import PaperLib.Topology.Homotopy.HomotopyLimit
public import TauCeti.Topology.Homotopy.Extension.Pushout

import TauCeti.Topology.Homotopy.Extension.DeformationRetract

/-!
# Cofiber Homotopy Invariance and Gluing for Homotopy Pushouts

This module establishes the homotopy-invariance and gluing theorems for topological homotopy
pushouts (double mapping cylinders `HomotopyPushout`), unreduced mapping cones
(`TauCeti.MappingCone`), unreduced suspensions (`TauCeti.TopSuspension`), and strict pushouts along
cofibrations in `TopCat`.

## Main declarations

- **Homotopy pushout functoriality and full square homotopy invariance**:
  - `HomotopyPushout.map`, `HomotopyPushout.map_def`, `HomotopyPushout.map_id`,
    `HomotopyPushout.map_comp`
  - `HomotopyPushout.homotopyEquivLeft`, `HomotopyPushout.homotopyEquivRight`,
    `HomotopyPushout.homotopyEquivMid`
  - `HomotopyPushout.homotopyEquivOfEquiv`: Brown's gluing lemma for double mapping cylinders
    under a homotopy-commutative cube of homotopy equivalences, strictly compatible with `inl`
    and `inr`
- **Homotopy pushout ↔ mapping cone bridge**:
  - `HomotopyPushout.homeomorphMappingCone`: homeomorphism
    `HomotopyPushout f (const A PUnit.unit) ≃ₜ TauCeti.MappingCone f` compatible with `inl` and
    `MappingCone.mkBase`
  - `HomotopyPushout.homotopyEquivMappingConeOfContractible`:
    `HomotopyPushout f g ≃ₕ TauCeti.MappingCone f` for any contractible right leg
    `[ContractibleSpace Y]`
- **Cofiber homotopy invariance**:
  - `TauCeti.MappingCone.homotopyEquivOfHomotopySquare`: homotopy equivalence
    `TauCeti.MappingCone f ≃ₕ TauCeti.MappingCone f'` induced by a homotopy-commutative square of
    homotopy equivalences, compatible with `MappingCone.mkBase`
  - `TauCeti.MappingCone.homotopyEquivOfHomotopy`: homotopic maps have homotopy equivalent mapping
    cones under the codomain
- **Gluing lemmas for homotopy pushouts and cofibration pushouts**:
  - `HomotopyPushout.homotopyEquivLeftOfRightEquiv`,
    `HomotopyPushout.homotopyEquivRightOfLeftEquiv`
  - `CategoryTheory.IsPushout.exists_homotopyEquiv_inl_of_isEmbedding_inl`,
    `CategoryTheory.IsPushout.exists_homotopyEquiv_inl_of_isEmbedding_inr`: strict pushouts along
    a cofibration preserve homotopy equivalences on the opposite or cofibration leg
  - `HomotopyPushout.toPushout`, `HomotopyPushout.fromMappingCylinderRight`,
    `HomotopyPushout.isPushout_mappingCylinderRight`,
    `HomotopyPushout.homotopyEquivPushoutOfLeft`, `HomotopyPushout.homotopyEquivPushoutOfRight`:
    comparison `HomotopyPushout f.hom g.hom ≃ₕ P` for strict pushouts in `TopCat` when either leg
    is an embedding with the homotopy extension property
- **Suspension bridge and nontrivial witnesses**:
  - `TauCeti.MappingCone.homotopyEquivTopSuspensionOfContractible`:
    `TauCeti.MappingCone f ≃ₕ TauCeti.TopSuspension A` when `[ContractibleSpace X]`
  - Concrete `[Nontrivial]` witnesses on `Circle`, `Bool`, `ℝ`, and `PUnit`:
    `TauCeti.MappingCone.simplyConnectedSpace_const_circle_real`,
    `TauCeti.MappingCone.homotopyEquivCircleConstBoolReal`,
    `TauCeti.MappingCone.not_simplyConnectedSpace_const_bool_real`,
    `HomotopyPushout.contractibleSpace_const_circle_id`,
    `HomotopyPushout.homotopyEquivCircleConstBoolPUnit`,
    `HomotopyPushout.not_simplyConnectedSpace_const_bool_punit`

## References

* Oren Ben-Bassat, *On a Conjecture of Fiedorowicz*, arXiv:2610.38760 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology unitInterval CategoryTheory
open scoped ContinuousMap

universe u v w u' v' w'

/-! ### 1. Strict functoriality and homotopy pushout ↔ mapping cone homeomorphism -/

namespace HomotopyPushout

section Map

variable {A : Type u} {X : Type v} {Y : Type w}
  {A' : Type u'} {X' : Type v'} {Y' : Type w'}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A'] [TopologicalSpace X'] [TopologicalSpace Y']

/-- Functorial map `HomotopyPushout f g → HomotopyPushout f' g'` induced by a strictly
commutative diagram `(u, v, w)` with `v ∘ f = f' ∘ u` and `w ∘ g = g' ∘ u`. -/
def map {f : C(A, X)} {g : C(A, Y)} {f' : C(A', X')} {g' : C(A', Y')}
    (u : C(A, A')) (v : C(X, X')) (w : C(Y, Y'))
    (hf : v.comp f = f'.comp u) (hg : w.comp g = g'.comp u) :
    C(HomotopyPushout f g, HomotopyPushout f' g') :=
  desc ((inl f' g').comp v) ((inr f' g').comp w)
    { toContinuousMap := (mkCyl f' g').comp ((ContinuousMap.id I).prodMap u)
      map_zero_left := fun a ↦ by
        change mkCyl f' g' (0, u a) = inl f' g' (v (f a))
        rw [mkCyl_zero]; exact congrArg (inl f' g') (DFunLike.congr_fun hf a).symm
      map_one_left := fun a ↦ by
        change mkCyl f' g' (1, u a) = inr f' g' (w (g a))
        rw [mkCyl_one]; exact congrArg (inr f' g') (DFunLike.congr_fun hg a).symm }

section MapAPI

variable {f : C(A, X)} {g : C(A, Y)} {f' : C(A', X')} {g' : C(A', Y')}
  (u : C(A, A')) (v : C(X, X')) (w : C(Y, Y'))
  (hf : v.comp f = f'.comp u) (hg : w.comp g = g'.comp u)

/-- Definitional expansion of `HomotopyPushout.map`. -/
theorem map_def :
    map u v w hf hg =
      desc ((inl f' g').comp v) ((inr f' g').comp w)
        { toContinuousMap := (mkCyl f' g').comp ((ContinuousMap.id I).prodMap u)
          map_zero_left := fun a ↦ by
            change mkCyl f' g' (0, u a) = inl f' g' (v (f a))
            rw [mkCyl_zero]; exact congrArg (inl f' g') (DFunLike.congr_fun hf a).symm
          map_one_left := fun a ↦ by
            change mkCyl f' g' (1, u a) = inr f' g' (w (g a))
            rw [mkCyl_one]; exact congrArg (inr f' g') (DFunLike.congr_fun hg a).symm } := (rfl)

@[simp, grind =]
theorem map_inl (x : X) : map u v w hf hg (inl f g x) = inl f' g' (v x) := (rfl)

@[simp, grind =]
theorem map_inr (y : Y) : map u v w hf hg (inr f g y) = inr f' g' (w y) := (rfl)

@[simp, grind =]
theorem map_mkCyl (p : I × A) : map u v w hf hg (mkCyl f g p) = mkCyl f' g' (p.1, u p.2) := (rfl)

@[simp, grind =]
theorem map_comp_inl : (map u v w hf hg).comp (inl f g) = (inl f' g').comp v := (rfl)

@[simp, grind =]
theorem map_comp_inr : (map u v w hf hg).comp (inr f g) = (inr f' g').comp w := (rfl)

end MapAPI

@[simp, grind =]
theorem map_id (f : C(A, X)) (g : C(A, Y)) :
    map (ContinuousMap.id A) (ContinuousMap.id X) (ContinuousMap.id Y) (by simp) (by simp) =
      ContinuousMap.id (HomotopyPushout f g) :=
  hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem map_comp {A'' X'' Y'' : Type*} [TopologicalSpace A''] [TopologicalSpace X'']
    [TopologicalSpace Y''] {f : C(A, X)} {g : C(A, Y)} {f' : C(A', X')} {g' : C(A', Y')}
    {f'' : C(A'', X'')} {g'' : C(A'', Y'')}
    (u : C(A, A')) (v : C(X, X')) (w : C(Y, Y'))
    (hf : v.comp f = f'.comp u) (hg : w.comp g = g'.comp u)
    (u' : C(A', A'')) (v' : C(X', X'')) (w' : C(Y', Y''))
    (hf' : v'.comp f' = f''.comp u') (hg' : w'.comp g' = g''.comp u') :
    (map u' v' w' hf' hg').comp (map u v w hf hg) =
      map (u'.comp u) (v'.comp v) (w'.comp w)
        (by rw [ContinuousMap.comp_assoc, hf, ← ContinuousMap.comp_assoc, hf',
          ContinuousMap.comp_assoc])
        (by rw [ContinuousMap.comp_assoc, hg, ← ContinuousMap.comp_assoc, hg',
          ContinuousMap.comp_assoc]) :=
  hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

end Map

section MappingConeBridge

variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

private def mappingConeReverseHomotopy (f : C(A, X)) :
    ((TauCeti.MappingCone.mkBase f).comp f).Homotopy
      ((ContinuousMap.const PUnit.{w + 1} (TauCeti.MappingCone.apex f)).comp
        (ContinuousMap.const A PUnit.unit)) where
  toFun p := TauCeti.MappingCone.mkCyl f (σ p.1, p.2)
  continuous_toFun := (TauCeti.MappingCone.mkCyl f).continuous.comp
    ((continuous_symm.comp continuous_fst).prodMk continuous_snd)
  map_zero_left a := by simp
  map_one_left a := by simp

/-- **Homotopy pushout ↔ mapping cone homeomorphism:**
`HomotopyPushout f (const A PUnit.unit) ≃ₜ TauCeti.MappingCone f`, reversing the cylinder
coordinate and identifying `inl f _` with `TauCeti.MappingCone.mkBase f` and `inr f _ ()` with
`TauCeti.MappingCone.apex f`. -/
def homeomorphMappingCone (f : C(A, X)) :
    HomotopyPushout f (ContinuousMap.const A (PUnit.unit : PUnit.{w + 1})) ≃ₜ
      TauCeti.MappingCone f where
  toFun := desc (TauCeti.MappingCone.mkBase f)
    (ContinuousMap.const PUnit.{w + 1} (TauCeti.MappingCone.apex f)) (mappingConeReverseHomotopy f)
  invFun := TauCeti.MappingCone.lift
    (inr f (ContinuousMap.const A (PUnit.unit : PUnit.{w + 1})) PUnit.unit)
    ⟨fun p ↦ mkCyl f (ContinuousMap.const A (PUnit.unit : PUnit.{w + 1})) (σ p.1, p.2),
      (mkCyl f _).continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    (inl f (ContinuousMap.const A (PUnit.unit : PUnit.{w + 1})))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  left_inv := ind
    (fun ⟨t, a⟩ ↦ by
      rw [desc_mkCyl]
      change TauCeti.MappingCone.lift _ _ _ _ _ (TauCeti.MappingCone.mkCyl f (σ t, a)) = _
      rw [TauCeti.MappingCone.lift_mkCyl]
      change mkCyl f (ContinuousMap.const A (PUnit.unit : PUnit.{w + 1})) (σ (σ t), a) = _
      rw [symm_symm])
    (fun x ↦ by rw [desc_inl, TauCeti.MappingCone.lift_mkBase])
    (fun ⟨⟩ ↦ by rw [desc_inr, ContinuousMap.const_apply, TauCeti.MappingCone.lift_apex])
  right_inv := TauCeti.MappingCone.ind
    (by rw [TauCeti.MappingCone.lift_apex, desc_inr, ContinuousMap.const_apply])
    (fun ⟨t, a⟩ ↦ by
      rw [TauCeti.MappingCone.lift_mkCyl]
      change desc _ _ _ (mkCyl f (ContinuousMap.const A (PUnit.unit : PUnit.{w + 1})) (σ t, a)) = _
      rw [desc_mkCyl]; change TauCeti.MappingCone.mkCyl f (σ (σ t), a) = _; rw [symm_symm])
    (fun x ↦ by rw [TauCeti.MappingCone.lift_mkBase, desc_inl])
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

@[simp, grind =]
theorem homeomorphMappingCone_inl (f : C(A, X)) (x : X) :
    homeomorphMappingCone.{u, v, w} f (inl f (ContinuousMap.const A PUnit.unit) x) =
      TauCeti.MappingCone.mkBase f x :=
  desc_inl _ _ (mappingConeReverseHomotopy.{u, v, w} f) x

@[simp, grind =]
theorem homeomorphMappingCone_inr (f : C(A, X)) (u : PUnit.{w + 1}) :
    homeomorphMappingCone.{u, v, w} f (inr f (ContinuousMap.const A PUnit.unit) u) =
      TauCeti.MappingCone.apex f :=
  (desc_inr _ _ (mappingConeReverseHomotopy.{u, v, w} f) u).trans (ContinuousMap.const_apply _ u)

@[simp, grind =]
theorem homeomorphMappingCone_mkCyl (f : C(A, X)) (p : I × A) :
    homeomorphMappingCone.{u, v, w} f (mkCyl f (ContinuousMap.const A PUnit.unit) p) =
      TauCeti.MappingCone.mkCyl f (σ p.1, p.2) :=
  desc_mkCyl _ _ (mappingConeReverseHomotopy.{u, v, w} f) p

@[simp, grind =]
theorem homeomorphMappingCone_symm_mkBase (f : C(A, X)) (x : X) :
    (homeomorphMappingCone.{u, v, w} f).symm (TauCeti.MappingCone.mkBase f x) =
      inl f (ContinuousMap.const A PUnit.unit) x := TauCeti.MappingCone.lift_mkBase _ _ x

@[simp, grind =]
theorem homeomorphMappingCone_symm_apex (f : C(A, X)) :
    (homeomorphMappingCone.{u, v, w} f).symm (TauCeti.MappingCone.apex f) =
      inr f (ContinuousMap.const A PUnit.unit) PUnit.unit := TauCeti.MappingCone.lift_apex _ _

@[simp, grind =]
theorem homeomorphMappingCone_symm_mkCyl (f : C(A, X)) (p : I × A) :
    (homeomorphMappingCone.{u, v, w} f).symm (TauCeti.MappingCone.mkCyl f p) =
      mkCyl f (ContinuousMap.const A PUnit.unit) (σ p.1, p.2) :=
  TauCeti.MappingCone.lift_mkCyl _ _ p

@[simp, grind =]
theorem homeomorphMappingCone_comp_inl (f : C(A, X)) :
    (homeomorphMappingCone.{u, v, w} f).toContinuousMap.comp
        (inl f (ContinuousMap.const A PUnit.unit)) = TauCeti.MappingCone.mkBase f :=
  ContinuousMap.ext (homeomorphMappingCone_inl f)

end MappingConeBridge

/-! ### 2. Full square homotopy invariance for `HomotopyPushout` -/

section FullInvariance

variable {A : Type u} {X : Type v} {Y : Type w}
  {A' : Type u'} {X' : Type v'} {Y' : Type w'}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A'] [TopologicalSpace X'] [TopologicalSpace Y']

private def quarterReparam (t : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (t : ℝ) - 1)

private lemma continuous_quarterReparam : Continuous quarterReparam :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtypeVal).sub continuous_const)

private lemma quarterReparam_zero : quarterReparam 0 = 0 :=
  Set.projIcc_of_le_left zero_le_one (by norm_num)

private lemma quarterReparam_one : quarterReparam 1 = 1 :=
  Set.projIcc_of_right_le zero_le_one (by norm_num)

private lemma quarterReparam_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 4) : quarterReparam t = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

private lemma quarterReparam_of_ge {t : I} (ht : 1 / 2 ≤ (t : ℝ)) : quarterReparam t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

private lemma quarterReparam_mid {t : I} (h1 : 1 / 4 ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ 1 / 2) :
    (quarterReparam t : ℝ) = 4 * (t : ℝ) - 1 :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)

private def quarterReparamMap (f : C(A, X)) (g : C(A, Y)) :
    C(HomotopyPushout f g, HomotopyPushout f g) :=
  desc (inl f g) (inr f g)
    { toFun := fun q ↦ mkCyl f g (quarterReparam q.1, q.2)
      continuous_toFun := (mkCyl f g).continuous.comp
        ((continuous_quarterReparam.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun a ↦ by
        change mkCyl f g (quarterReparam 0, a) = inl f g (f a)
        rw [quarterReparam_zero, mkCyl_zero]
      map_one_left := fun a ↦ by
        change mkCyl f g (quarterReparam 1, a) = inr f g (g a)
        rw [quarterReparam_one, mkCyl_one] }

private lemma quarterReparamMap_homotopic_id (f : C(A, X)) (g : C(A, Y)) :
    (quarterReparamMap f g).Homotopic (ContinuousMap.id (HomotopyPushout f g)) := by
  let R : I × I → I := fun p ↦
    ⟨(1 - (p.1 : ℝ)) * (quarterReparam p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ), by
      have ⟨_, _⟩ := p.1.property; have ⟨_, _⟩ := (quarterReparam p.2).property; have ⟨_, _⟩ :=
          p.2.property
      exact ⟨by nlinarith, by nlinarith⟩⟩
  have hR_cont : Continuous R :=
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_subtypeVal.comp (continuous_quarterReparam.comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  refine ⟨{
    toFun := fun sz ↦ desc (inl f g) (inr f g)
      { toFun := fun q ↦ mkCyl f g (R (sz.1, q.1), q.2)
        continuous_toFun := (mkCyl f g).continuous.comp
          ((hR_cont.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
        map_zero_left := fun a ↦ by
          change mkCyl f g (R (sz.1, 0), a) = inl f g (f a)
          rw [show R (sz.1, 0) = 0 from Subtype.ext (by simp [R, quarterReparam_zero]), mkCyl_zero]
        map_one_left := fun a ↦ by
          change mkCyl f g (R (sz.1, 1), a) = inr f g (g a)
          rw [show R (sz.1, 1) = 1 from Subtype.ext (by simp [R, quarterReparam_one]), mkCyl_one] }
      sz.2
    continuous_toFun := continuous_prod_iff.2
      ⟨(mkCyl f g).continuous.comp
        ((hR_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)),
        (inl f g).continuous.comp continuous_snd, (inr f g).continuous.comp continuous_snd⟩
    map_zero_left := ind
      (fun ⟨_, _⟩ ↦ congrArg (mkCyl f g) (Prod.ext (Subtype.ext (by simp [R])) rfl))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    map_one_left := ind
      (fun ⟨_, _⟩ ↦ congrArg (mkCyl f g) (Prod.ext (Subtype.ext (by simp [R])) rfl))
      (fun _ ↦ rfl) (fun _ ↦ rfl) }⟩

private def tailHomotopyProd {Z : Type*} [TopologicalSpace Z] {φ : C(Z, Z)}
    (K : φ.Homotopy (ContinuousMap.id Z)) :
    K.toContinuousMap.Homotopy (ContinuousMap.snd (α := I) (β := Z)) where
  toFun q := K (⟨(q.2.1 : ℝ) + (1 - (q.2.1 : ℝ)) * (q.1 : ℝ), by
    have ⟨_, _⟩ := q.2.1.property; have ⟨_, _⟩ :=
        q.1.property; exact ⟨by nlinarith, by nlinarith⟩⟩, q.2.2)
  continuous_toFun := K.continuous.comp
    ((((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).add
      ((continuous_const.sub (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_snd))).mul
          (continuous_subtypeVal.comp continuous_fst))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_snd))
  map_zero_left q := congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)
  map_one_left q := Eq.trans (b := K (1, q.2))
    (congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)) (K.apply_one q.2)

private def tailHomotopy {Z : Type*} [TopologicalSpace Z] {φ : C(Z, Z)}
    (K : φ.Homotopy (ContinuousMap.id Z)) (s : I) : (K.curry s).Homotopy (ContinuousMap.id Z) :=
  ((tailHomotopyProd K).compContinuousMap
    ((ContinuousMap.const Z s).prodMk (ContinuousMap.id Z))).cast
      (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

private def headHomotopyProd {Z : Type*} [TopologicalSpace Z] {φ : C(Z, Z)}
    (K : φ.Homotopy (ContinuousMap.id Z)) :
    (ContinuousMap.snd (α := I) (β := Z)).Homotopy K.toContinuousMap where
  toFun q := K (⟨1 - (1 - (q.2.1 : ℝ)) * (q.1 : ℝ), by
    have ⟨_, _⟩ := q.2.1.property; have ⟨_, _⟩ :=
        q.1.property; exact ⟨by nlinarith, by nlinarith⟩⟩, q.2.2)
  continuous_toFun := K.continuous.comp
    (((continuous_const.sub
      ((continuous_const.sub (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_snd))).mul
          (continuous_subtypeVal.comp continuous_fst))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_snd))
  map_zero_left q := Eq.trans (b := K (1, q.2))
    (congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)) (K.apply_one q.2)
  map_one_left q := congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)

private def headHomotopy {Z : Type*} [TopologicalSpace Z] {φ : C(Z, Z)}
    (K : φ.Homotopy (ContinuousMap.id Z)) (s : I) : (ContinuousMap.id Z).Homotopy (K.curry s) :=
  ((headHomotopyProd K).compContinuousMap
    ((ContinuousMap.const Z s).prodMk (ContinuousMap.id Z))).cast
      (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

private theorem homotopyTransEq {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {p₀ p₁ p₂ : C(α, γ)} {q₀ q₁ q₂ : C(β, γ)}
    (F₁ : p₀.Homotopy p₁) (F₂ : p₁.Homotopy p₂) (G₁ : q₀.Homotopy q₁) (G₂ : q₁.Homotopy q₂)
    (x : α) (y : β) (h₁ : ∀ u : I, F₁ (u, x) = G₁ (u, y)) (h₂ : ∀ u : I, F₂ (u, x) = G₂ (u, y))
    (u : I) : (F₁.trans F₂) (u, x) = (G₁.trans G₂) (u, y) := by
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

private theorem trans_quarterReparam {f : C(A, X)} {g : C(A, Y)}
    {p₀ p₁ p₂ p₃ : C(A, HomotopyPushout f g)}
    (F₁ : p₀.Homotopy p₁) (F₂ : p₁.Homotopy p₂) (F₃ : p₂.Homotopy p₃) (t : I) (a : A)
    (h1 : ∀ u : I, F₁ (u, a) = inl f g (f a)) (h2 : ∀ u : I, F₂ (u, a) = mkCyl f g (u, a))
    (h3 : ∀ u : I, F₃ (u, a) = inr f g (g a)) :
    ((F₁.trans F₂).trans F₃) (t, a) = mkCyl f g (quarterReparam t, a) := by
  by_cases ht1 : (t : ℝ) ≤ 1 / 2
  · rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left ht1]
    by_cases ht2 : 2 * (t : ℝ) ≤ 1 / 2
    · rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left ht2, h1,
        quarterReparam_of_le (by linarith), mkCyl_zero]
    · rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right ht2, h2]
      congr 1; refine Prod.ext (Subtype.ext ?_) rfl
      rw [quarterReparam_mid (by linarith [not_le.1 ht2]) (by linarith)]; dsimp; ring
  · rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right ht1, h3,
      quarterReparam_of_ge (by linarith [not_le.1 ht1]), mkCyl_one]

private lemma left_comp_congr_homotopic_id (f : C(A, X)) (g : C(A, Y)) (v : C(X, X'))
    (v' : C(X', X)) (K : (v'.comp v).Homotopy (ContinuousMap.id X)) :
    let F := map (ContinuousMap.id A) v (ContinuousMap.id Y) (by simp) (by simp)
      (f := f) (g := g) (f' := v.comp f) (g' := g)
    let F' := map (ContinuousMap.id A) v' (ContinuousMap.id Y) (by simp) (by simp)
      (f := v.comp f) (g := g) (f' := (v'.comp v).comp f) (g' := g)
    let E := congrMap ((K.compContinuousMap f).cast rfl (ContinuousMap.id_comp f))
      (ContinuousMap.Homotopy.refl g)
    (E.comp (F'.comp F)).Homotopic (ContinuousMap.id (HomotopyPushout f g)) := by
  intro F F' E
  have h_to_reparam : (E.comp (F'.comp F)).Homotopic (quarterReparamMap f g) := by
    let stage (s : I) :
        (((inl f g).comp (K.curry s)).comp f).Homotopy ((inr f g).comp g) :=
      ((((ContinuousMap.Homotopy.refl (inl f g)).comp
          (((tailHomotopy K s).compContinuousMap f).cast rfl
            (ContinuousMap.id_comp f))).trans (commHomotopy f g)).trans
        ((ContinuousMap.Homotopy.refl (inr f g)).comp (ContinuousMap.Homotopy.refl g).symm))
    let H_tot : C(I × (I × A), HomotopyPushout f g) :=
      ((((ContinuousMap.Homotopy.refl (inl f g)).comp
          (((tailHomotopyProd K).compContinuousMap ((ContinuousMap.id I).prodMap f)).cast rfl
            (ContinuousMap.ext fun _ ↦ rfl))).trans
        ((commHomotopy f g).compContinuousMap (ContinuousMap.snd (α := I)))).trans
        ((ContinuousMap.Homotopy.refl (inr f g)).comp
          ((ContinuousMap.Homotopy.refl g).symm.compContinuousMap
            (ContinuousMap.snd (α := I))))).toContinuousMap
    refine ⟨{
      toFun := fun sz ↦ desc ((inl f g).comp (K.curry sz.1)) (inr f g) (stage sz.1) sz.2
      continuous_toFun := continuous_prod_iff.2
        ⟨by
          have heq : (fun q : I × (I × A) ↦ stage q.1 q.2) =
              fun q ↦ H_tot (q.2.1, (q.1, q.2.2)) := by
            ext ⟨s, t, a⟩
            exact homotopyTransEq _ _ _ _ a (s, a)
              (fun u ↦ homotopyTransEq _ _ _ _ a (s, a) (fun _ ↦ rfl) (fun _ ↦ rfl) u)
              (fun _ ↦ rfl) t
          change Continuous (fun q : I × (I × A) ↦ stage q.1 q.2); rw [heq]
          exact H_tot.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))),
          (inl f g).continuous.comp K.continuous, (inr f g).continuous.comp continuous_snd⟩
      map_zero_left := ind
        (fun ⟨t, a⟩ ↦ by
          change stage 0 (t, a) =
            ((((ContinuousMap.Homotopy.refl (inl f g)).comp
                ((K.compContinuousMap f).cast rfl (ContinuousMap.id_comp f))).trans
              (commHomotopy f g)).trans
              ((ContinuousMap.Homotopy.refl (inr f g)).comp
                (ContinuousMap.Homotopy.refl g).symm)) (t, a)
          have h0 (u : I) : tailHomotopy K 0 (u, f a) = K (u, f a) :=
            congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)
          exact homotopyTransEq _ _ _ _ a a
            (fun u ↦ homotopyTransEq _ _ _ _ a a (fun r ↦ congrArg (inl f g) (h0 r))
              (fun _ ↦ rfl) u) (fun _ ↦ rfl) t)
        (fun x ↦ congrArg (inl f g) (K.apply_zero x)) (fun _ ↦ rfl)
      map_one_left := ind
        (fun ⟨t, a⟩ ↦ trans_quarterReparam _ _ _ t a
          (fun _ ↦ congrArg (inl f g) (Eq.trans (b := K (1, f a))
            (congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)) (K.apply_one (f a))))
          (fun _ ↦ rfl) (fun _ ↦ rfl))
        (fun x ↦ congrArg (inl f g) (K.apply_one x)) (fun _ ↦ rfl) }⟩
  exact h_to_reparam.trans (quarterReparamMap_homotopic_id f g)

/-- **Left-vertex homotopy invariance** for `HomotopyPushout`: postcomposing the left leg `f` with
a homotopy equivalence `v : X ≃ₕ X'` induces a homotopy equivalence on homotopy pushouts. -/
def homotopyEquivLeft (f : C(A, X)) (g : C(A, Y)) (v : X ≃ₕ X') :
    HomotopyPushout f g ≃ₕ HomotopyPushout (v.toFun.comp f) g :=
  let F := map (ContinuousMap.id A) v.toFun (ContinuousMap.id Y) (by simp) (by simp)
    (f := f) (g := g) (f' := v.toFun.comp f) (g' := g)
  let F' := map (ContinuousMap.id A) v.invFun (ContinuousMap.id Y) (by simp) (by simp)
    (f := v.toFun.comp f) (g := g) (f' := (v.invFun.comp v.toFun).comp f) (g' := g)
  let K : (v.invFun.comp v.toFun).Homotopy (ContinuousMap.id X) := Classical.choice v.left_inv
  let E := congrHomotopyEquiv ((K.compContinuousMap f).cast rfl (ContinuousMap.id_comp f))
    (ContinuousMap.Homotopy.refl g)
  have hFE : ((E.toFun.comp F').comp F).Homotopic (ContinuousMap.id (HomotopyPushout f g)) :=
    (ContinuousMap.comp_assoc E.toFun F' F).symm ▸
      left_comp_congr_homotopic_id f g v.toFun v.invFun K
  have hF' : ∃ L : C(HomotopyPushout ((v.invFun.comp v.toFun).comp f) g,
      HomotopyPushout (v.toFun.comp f) g),
      (L.comp F').Homotopic (ContinuousMap.id (HomotopyPushout (v.toFun.comp f) g)) := by
    let F'' := map (ContinuousMap.id A) v.toFun (ContinuousMap.id Y) (by simp) (by simp)
      (f := (v.invFun.comp v.toFun).comp f) (g := g)
      (f' := (v.toFun.comp v.invFun).comp (v.toFun.comp f)) (g' := g)
    let K' : (v.toFun.comp v.invFun).Homotopy (ContinuousMap.id X') :=
      Classical.choice v.right_inv
    let E' := congrMap ((K'.compContinuousMap (v.toFun.comp f)).cast rfl
      (ContinuousMap.id_comp _)) (ContinuousMap.Homotopy.refl g)
    exact ⟨E'.comp F'', (ContinuousMap.comp_assoc E' F'' F').symm ▸
      left_comp_congr_homotopic_id (v.toFun.comp f) g v.invFun v.toFun K'⟩
  have hright : (F.comp (E.toFun.comp F')).Homotopic
      (ContinuousMap.id (HomotopyPushout (v.toFun.comp f) g)) := by
    obtain ⟨L, hL⟩ := hF'
    have hEinv := E.comp_toFun_homotopic_id_iff_toFun_comp_homotopic_id.mpr
      (ContinuousMap.comp_assoc E.toFun F' F ▸ hFE)
    have hEF : L.Homotopic (F.comp E.toFun) :=
      ContinuousMap.Homotopic.homotopic_of_comp_homotopic_id (f := F') hL
        (ContinuousMap.comp_assoc F' F E.toFun ▸ hEinv)
    exact ContinuousMap.comp_assoc F E.toFun F' ▸
      ((hEF.symm.comp (ContinuousMap.Homotopic.refl F')).trans hL)
  { toFun := F, invFun := E.toFun.comp F', left_inv := hFE, right_inv := hright }

@[simp, grind =]
theorem homotopyEquivLeft_inl (f : C(A, X)) (g : C(A, Y)) (v : X ≃ₕ X') (x : X) :
    homotopyEquivLeft f g v (inl f g x) = inl (v.toFun.comp f) g (v x) := (rfl)

@[simp, grind =]
theorem homotopyEquivLeft_inr (f : C(A, X)) (g : C(A, Y)) (v : X ≃ₕ X') (y : Y) :
    homotopyEquivLeft f g v (inr f g y) = inr (v.toFun.comp f) g y := (rfl)

@[simp, grind =]
theorem homotopyEquivLeft_mkCyl (f : C(A, X)) (g : C(A, Y)) (v : X ≃ₕ X') (p : I × A) :
    homotopyEquivLeft f g v (mkCyl f g p) = mkCyl (v.toFun.comp f) g p := (rfl)

/-- **Right-vertex homotopy invariance** for `HomotopyPushout`: postcomposing the right leg `g`
with a homotopy equivalence `w : Y ≃ₕ Y'` induces a homotopy equivalence on homotopy pushouts. -/
def homotopyEquivRight (f : C(A, X)) (g : C(A, Y)) (w : Y ≃ₕ Y') :
    HomotopyPushout f g ≃ₕ HomotopyPushout f (w.toFun.comp g) :=
  ((symmHomeomorph f g).toHomotopyEquiv.trans (homotopyEquivLeft g f w)).trans
    (symmHomeomorph (w.toFun.comp g) f).toHomotopyEquiv

@[simp, grind =]
theorem homotopyEquivRight_inl (f : C(A, X)) (g : C(A, Y)) (w : Y ≃ₕ Y') (x : X) :
    homotopyEquivRight f g w (inl f g x) = inl f (w.toFun.comp g) x := (rfl)

@[simp, grind =]
theorem homotopyEquivRight_inr (f : C(A, X)) (g : C(A, Y)) (w : Y ≃ₕ Y') (y : Y) :
    homotopyEquivRight f g w (inr f g y) = inr f (w.toFun.comp g) (w y) := (rfl)

private lemma mid_comp_congr_homotopic_id (f' : C(A', X')) (g' : C(A', Y')) (u : C(A, A'))
    (u' : C(A', A)) (K : (u.comp u').Homotopy (ContinuousMap.id A')) :
    let F := map u (ContinuousMap.id X') (ContinuousMap.id Y') (by simp) (by simp)
      (f := f'.comp u) (g := g'.comp u) (f' := f') (g' := g')
    let F' := map u' (ContinuousMap.id X') (ContinuousMap.id Y') (by simp) (by simp)
      (f := f'.comp (u.comp u')) (g := g'.comp (u.comp u')) (f' := f'.comp u) (g' := g'.comp u)
    let E := congrMap
      (((ContinuousMap.Homotopy.refl f').comp K.symm).cast (ContinuousMap.comp_id f') rfl)
      (((ContinuousMap.Homotopy.refl g').comp K.symm).cast (ContinuousMap.comp_id g') rfl)
    ((F.comp F').comp E).Homotopic (ContinuousMap.id (HomotopyPushout f' g')) := by
  intro F F' E
  have h_to_reparam : ((F.comp F').comp E).Homotopic (quarterReparamMap f' g') := by
    let stage (s : I) : ((inl f' g').comp f').Homotopy ((inr f' g').comp g') :=
      ((((ContinuousMap.Homotopy.refl (inl f' g')).comp
          (((ContinuousMap.Homotopy.refl f').comp (headHomotopy K s)).cast
            (ContinuousMap.comp_id f') rfl)).trans
        ((commHomotopy f' g').compContinuousMap (K.curry s))).trans
        ((ContinuousMap.Homotopy.refl (inr f' g')).comp
          (((ContinuousMap.Homotopy.refl g').comp (headHomotopy K s).symm).cast
            rfl (ContinuousMap.comp_id g'))))
    let H_tot : C(I × (I × A'), HomotopyPushout f' g') :=
      ((((ContinuousMap.Homotopy.refl (inl f' g')).comp
          (((ContinuousMap.Homotopy.refl f').comp (headHomotopyProd K)).cast rfl rfl)).trans
        ((commHomotopy f' g').compContinuousMap K.toContinuousMap)).trans
        ((ContinuousMap.Homotopy.refl (inr f' g')).comp
          (((ContinuousMap.Homotopy.refl g').comp (headHomotopyProd K).symm).cast rfl
            rfl))).toContinuousMap
    refine ⟨{
      toFun := fun sz ↦ desc (inl f' g') (inr f' g') (stage sz.1) sz.2
      continuous_toFun := continuous_prod_iff.2
        ⟨by
          have heq : (fun q : I × (I × A') ↦ stage q.1 q.2) =
              fun q ↦ H_tot (q.2.1, (q.1, q.2.2)) := by
            ext ⟨s, t, a'⟩
            exact homotopyTransEq _ _ _ _ a' (s, a')
              (fun u ↦ homotopyTransEq _ _ _ _ a' (s, a') (fun _ ↦ rfl) (fun _ ↦ rfl) u)
              (fun _ ↦ rfl) t
          change Continuous (fun q : I × (I × A') ↦ stage q.1 q.2); rw [heq]
          exact H_tot.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))),
          (inl f' g').continuous.comp continuous_snd, (inr f' g').continuous.comp continuous_snd⟩
      map_zero_left := ind
        (fun ⟨t, a'⟩ ↦ by
          change stage 0 (t, a') =
            (F.comp F') (((((ContinuousMap.Homotopy.refl
                (inl (f'.comp (u.comp u')) (g'.comp (u.comp u')))).comp
                (((ContinuousMap.Homotopy.refl f').comp K.symm).cast
                  (ContinuousMap.comp_id f') rfl)).trans
              (commHomotopy (f'.comp (u.comp u')) (g'.comp (u.comp u')))).trans
              ((ContinuousMap.Homotopy.refl
                (inr (f'.comp (u.comp u')) (g'.comp (u.comp u')))).comp
                (((ContinuousMap.Homotopy.refl g').comp K.symm).cast
                  (ContinuousMap.comp_id g') rfl).symm)) (t, a'))
          have h0 (r : I) : headHomotopy K 0 (r, a') = K (σ r, a') :=
            congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)
          have h0s (r : I) : (headHomotopy K 0).symm (r, a') = K (r, a') :=
            congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)
          have hcomp (p₀ p₁ p₂ : C(A', HomotopyPushout (f'.comp (u.comp u')) (g'.comp (u.comp u'))))
              (G₁ : p₀.Homotopy p₁) (G₂ : p₁.Homotopy p₂) (q : I) :
              (F.comp F') ((G₁.trans G₂) (q, a')) =
                (((ContinuousMap.Homotopy.refl (F.comp F')).comp G₁).trans
                  ((ContinuousMap.Homotopy.refl (F.comp F')).comp G₂)) (q, a') := by
            rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
            split_ifs <;> rfl
          rw [hcomp]
          exact homotopyTransEq _ _ _ _ a' a'
            (fun r ↦ by
              rw [ContinuousMap.Homotopy.comp_apply, ContinuousMap.Homotopy.refl_apply, hcomp]
              exact homotopyTransEq _ _ _ _ a' a'
                (fun q ↦ congrArg (fun z ↦ inl f' g' (f' z)) (h0 q))
                (fun q ↦ congrArg (fun z ↦ mkCyl f' g' (q, z)) (K.apply_zero a')) r)
            (fun q ↦ congrArg (fun z ↦ inr f' g' (g' z))
              ((h0s q).trans (congrArg (fun s ↦ K (s, a')) (symm_symm q).symm))) t)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
      map_one_left := ind
        (fun ⟨t, a'⟩ ↦ by
          have h1 (r : I) : headHomotopy K 1 (r, a') = a' := Eq.trans (b := K (1, a'))
            (congrArg K (Prod.ext (Subtype.ext (by simp)) rfl)) (K.apply_one a')
          exact trans_quarterReparam _ _ _ t a'
            (fun r ↦ congrArg (fun z ↦ inl f' g' (f' z)) (h1 r))
            (fun r ↦ congrArg (fun z ↦ mkCyl f' g' (r, z)) (K.apply_one a'))
            (fun r ↦ congrArg (fun z ↦ inr f' g' (g' z)) (h1 (σ r))))
        (fun _ ↦ rfl) (fun _ ↦ rfl) }⟩
  exact h_to_reparam.trans (quarterReparamMap_homotopic_id f' g')

/-- **Middle-vertex homotopy invariance** for `HomotopyPushout`: precomposing both legs `(f', g')`
with a homotopy equivalence `u : A ≃ₕ A'` induces a homotopy equivalence on homotopy pushouts. -/
def homotopyEquivMid (f' : C(A', X')) (g' : C(A', Y')) (u : A ≃ₕ A') :
    HomotopyPushout (f'.comp u.toFun) (g'.comp u.toFun) ≃ₕ HomotopyPushout f' g' :=
  let F := map u.toFun (ContinuousMap.id X') (ContinuousMap.id Y') (by simp) (by simp)
    (f := f'.comp u.toFun) (g := g'.comp u.toFun) (f' := f') (g' := g')
  let F' := map u.invFun (ContinuousMap.id X') (ContinuousMap.id Y') (by simp) (by simp)
    (f := f'.comp (u.toFun.comp u.invFun)) (g := g'.comp (u.toFun.comp u.invFun))
    (f' := f'.comp u.toFun) (g' := g'.comp u.toFun)
  let K : (u.toFun.comp u.invFun).Homotopy (ContinuousMap.id A') := Classical.choice u.right_inv
  let E := congrHomotopyEquiv
    (((ContinuousMap.Homotopy.refl f').comp K.symm).cast (ContinuousMap.comp_id f') rfl)
    (((ContinuousMap.Homotopy.refl g').comp K.symm).cast (ContinuousMap.comp_id g') rfl)
  have hright : (F.comp (F'.comp E.toFun)).Homotopic (ContinuousMap.id (HomotopyPushout f' g')) :=
    ContinuousMap.comp_assoc F F' E.toFun ▸ mid_comp_congr_homotopic_id f' g' u.toFun u.invFun K
  have hF'right : ∃ R' : C(HomotopyPushout (f'.comp u.toFun) (g'.comp u.toFun),
      HomotopyPushout (f'.comp (u.toFun.comp u.invFun)) (g'.comp (u.toFun.comp u.invFun))),
      (F'.comp R').Homotopic
        (ContinuousMap.id (HomotopyPushout (f'.comp u.toFun) (g'.comp u.toFun))) := by
    let F'' := map u.toFun (ContinuousMap.id X') (ContinuousMap.id Y') (by simp) (by simp)
      (f := (f'.comp u.toFun).comp (u.invFun.comp u.toFun))
      (g := (g'.comp u.toFun).comp (u.invFun.comp u.toFun))
      (f' := f'.comp (u.toFun.comp u.invFun)) (g' := g'.comp (u.toFun.comp u.invFun))
    let K' : (u.invFun.comp u.toFun).Homotopy (ContinuousMap.id A) := Classical.choice u.left_inv
    let E' := congrMap
      (((ContinuousMap.Homotopy.refl (f'.comp u.toFun)).comp K'.symm).cast
        (ContinuousMap.comp_id _) rfl)
      (((ContinuousMap.Homotopy.refl (g'.comp u.toFun)).comp K'.symm).cast
        (ContinuousMap.comp_id _) rfl)
    exact ⟨F''.comp E', ContinuousMap.comp_assoc F' F'' E' ▸
      mid_comp_congr_homotopic_id (f'.comp u.toFun) (g'.comp u.toFun) u.invFun u.toFun K'⟩
  have hleft : ((F'.comp E.toFun).comp F).Homotopic
      (ContinuousMap.id (HomotopyPushout (f'.comp u.toFun) (g'.comp u.toFun))) := by
    obtain ⟨R', hR'⟩ := hF'right
    have hEF_left := (ContinuousMap.comp_assoc E.toFun F F').symm ▸
      E.comp_toFun_homotopic_id_iff_toFun_comp_homotopic_id.mp
        ((ContinuousMap.comp_assoc F F' E.toFun).symm ▸ hright)
    have hEF_eq : (E.toFun.comp F).Homotopic R' :=
      ContinuousMap.Homotopic.homotopic_of_comp_homotopic_id (f := F') hEF_left hR'
    exact (ContinuousMap.comp_assoc F' E.toFun F).symm ▸
      (((ContinuousMap.Homotopic.refl F').comp hEF_eq).trans hR')
  { toFun := F, invFun := F'.comp E.toFun, left_inv := hleft, right_inv := hright }

@[simp, grind =]
theorem homotopyEquivMid_inl (f' : C(A', X')) (g' : C(A', Y')) (u : A ≃ₕ A') (x : X') :
    homotopyEquivMid f' g' u (inl (f'.comp u.toFun) (g'.comp u.toFun) x) = inl f' g' x := (rfl)

@[simp, grind =]
theorem homotopyEquivMid_inr (f' : C(A', X')) (g' : C(A', Y')) (u : A ≃ₕ A') (y : Y') :
    homotopyEquivMid f' g' u (inr (f'.comp u.toFun) (g'.comp u.toFun) y) = inr f' g' y := (rfl)

@[simp, grind =]
theorem homotopyEquivMid_mkCyl (f' : C(A', X')) (g' : C(A', Y')) (u : A ≃ₕ A') (p : I × A) :
    homotopyEquivMid f' g' u (mkCyl (f'.comp u.toFun) (g'.comp u.toFun) p) =
      mkCyl f' g' (p.1, u p.2) := (rfl)

section SquareEquiv

variable {f : C(A, X)} {g : C(A, Y)} {f' : C(A', X')} {g' : C(A', Y')}
  (u : A ≃ₕ A') (v : X ≃ₕ X') (w : Y ≃ₕ Y')
  (H₁ : (v.toFun.comp f).Homotopy (f'.comp u.toFun))
  (H₂ : (w.toFun.comp g).Homotopy (g'.comp u.toFun))

/-- **Full square homotopy invariance (Brown's gluing lemma for double mapping cylinders):**
given homotopy equivalences `u : A ≃ₕ A'`, `v : X ≃ₕ X'`, `w : Y ≃ₕ Y'` and homotopies
`H₁ : v ∘ f ≃ f' ∘ u` and `H₂ : w ∘ g ≃ g' ∘ u`, there is an explicit homotopy equivalence
`HomotopyPushout f g ≃ₕ HomotopyPushout f' g'` strictly intertwining `inl` with `v` and `inr`
with `w`. -/
def homotopyEquivOfEquiv : HomotopyPushout f g ≃ₕ HomotopyPushout f' g' :=
  (((homotopyEquivLeft f g v).trans (homotopyEquivRight (v.toFun.comp f) g w)).trans
    (congrHomotopyEquiv H₁ H₂)).trans (homotopyEquivMid f' g' u)

@[simp, grind =]
theorem homotopyEquivOfEquiv_inl (x : X) :
    homotopyEquivOfEquiv u v w H₁ H₂ (inl f g x) = inl f' g' (v x) := (rfl)

@[simp, grind =]
theorem homotopyEquivOfEquiv_inr (y : Y) :
    homotopyEquivOfEquiv u v w H₁ H₂ (inr f g y) = inr f' g' (w y) := (rfl)

@[simp, grind =]
theorem homotopyEquivOfEquiv_comp_inl :
    (homotopyEquivOfEquiv u v w H₁ H₂).toFun.comp (inl f g) = (inl f' g').comp v.toFun := (rfl)

@[simp, grind =]
theorem homotopyEquivOfEquiv_comp_inr :
    (homotopyEquivOfEquiv u v w H₁ H₂).toFun.comp (inr f g) = (inr f' g').comp w.toFun := (rfl)

end SquareEquiv

/-- **Homotopy pushout with contractible right leg is homotopy equivalent to the mapping cone:**
for any `f : C(A, X)`, `g : C(A, Y)` with `[ContractibleSpace Y]`, there is a homotopy equivalence
`HomotopyPushout f g ≃ₕ TauCeti.MappingCone f` sending `inl f g` strictly to
`TauCeti.MappingCone.mkBase f`. -/
def homotopyEquivMappingConeOfContractible (f : C(A, X)) (g : C(A, Y)) [ContractibleSpace Y] :
    HomotopyPushout f g ≃ₕ TauCeti.MappingCone f :=
  let w : Y ≃ₕ Unit := Classical.choice (ContractibleSpace.hequiv_unit Y)
  have hw : w.toFun.comp g = ContinuousMap.const A () := ContinuousMap.ext fun _ ↦ rfl
  ((homotopyEquivRight f g w).trans
    (congrHomotopyEquiv (ContinuousMap.Homotopy.refl f)
      ((ContinuousMap.Homotopy.refl _).cast rfl hw))).trans
    (homeomorphMappingCone.{u, v, 0} f).toHomotopyEquiv

@[simp, grind =]
theorem homotopyEquivMappingConeOfContractible_inl (f : C(A, X)) (g : C(A, Y))
    [ContractibleSpace Y] (x : X) :
    homotopyEquivMappingConeOfContractible f g (inl f g x) = TauCeti.MappingCone.mkBase f x :=
  homeomorphMappingCone_inl.{u, v, 0} f x

@[simp, grind =]
theorem homotopyEquivMappingConeOfContractible_comp_inl (f : C(A, X)) (g : C(A, Y))
    [ContractibleSpace Y] :
    (homotopyEquivMappingConeOfContractible f g).toFun.comp (inl f g) =
      TauCeti.MappingCone.mkBase f :=
  ContinuousMap.ext (homotopyEquivMappingConeOfContractible_inl f g)

end FullInvariance

end HomotopyPushout

/-! ### 3. Cofiber homotopy invariance for `TauCeti.MappingCone` -/

namespace TauCeti.MappingCone

section HomotopyInvariance

variable {A : Type u} {X : Type v} {A' : Type u'} {X' : Type v'}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace A'] [TopologicalSpace X']

/-- **Cofiber homotopy invariance:** given homotopy equivalences `u : A ≃ₕ A'`, `v : X ≃ₕ X'` and
a homotopy `H : v ∘ f ≃ f' ∘ u`, there is an explicit homotopy equivalence
`TauCeti.MappingCone f ≃ₕ TauCeti.MappingCone f'` strictly intertwining `mkBase f` with
`mkBase f' ∘ v`. -/
def homotopyEquivOfHomotopySquare {f : C(A, X)} {f' : C(A', X')}
    (u : A ≃ₕ A') (v : X ≃ₕ X') (H : (v.toFun.comp f).Homotopy (f'.comp u.toFun)) :
    MappingCone f ≃ₕ MappingCone f' :=
  ((HomotopyPushout.homeomorphMappingCone.{u, v, 0} f).symm.toHomotopyEquiv.trans
    (HomotopyPushout.homotopyEquivOfEquiv u v (ContinuousMap.HomotopyEquiv.refl Unit)
      H (ContinuousMap.Homotopy.refl (ContinuousMap.const A ())))).trans
    (HomotopyPushout.homeomorphMappingCone.{u', v', 0} f').toHomotopyEquiv

@[simp, grind =]
theorem homotopyEquivOfHomotopySquare_mkBase {f : C(A, X)} {f' : C(A', X')}
    (u : A ≃ₕ A') (v : X ≃ₕ X') (H : (v.toFun.comp f).Homotopy (f'.comp u.toFun)) (x : X) :
    homotopyEquivOfHomotopySquare u v H (mkBase f x) = mkBase f' (v x) := by
  change HomotopyPushout.homeomorphMappingCone.{u', v', 0} f'
    (HomotopyPushout.homotopyEquivOfEquiv u v (ContinuousMap.HomotopyEquiv.refl Unit)
      H (ContinuousMap.Homotopy.refl (ContinuousMap.const A ()))
      ((HomotopyPushout.homeomorphMappingCone.{u, v, 0} f).symm (mkBase f x))) = mkBase f' (v x)
  rw [HomotopyPushout.homeomorphMappingCone_symm_mkBase,
    HomotopyPushout.homotopyEquivOfEquiv_inl, HomotopyPushout.homeomorphMappingCone_inl]

@[simp, grind =]
theorem homotopyEquivOfHomotopySquare_comp_mkBase {f : C(A, X)} {f' : C(A', X')}
    (u : A ≃ₕ A') (v : X ≃ₕ X') (H : (v.toFun.comp f).Homotopy (f'.comp u.toFun)) :
    (homotopyEquivOfHomotopySquare u v H).toFun.comp (mkBase f) = (mkBase f').comp v.toFun :=
  ContinuousMap.ext (homotopyEquivOfHomotopySquare_mkBase u v H)

/-- **Homotopic maps have homotopy equivalent mapping cones under the codomain:** a homotopy
`H : f₀ ≃ f₁` induces `MappingCone f₀ ≃ₕ MappingCone f₁` fixing `X` via `mkBase`. -/
def homotopyEquivOfHomotopy {f₀ f₁ : C(A, X)} (H : f₀.Homotopy f₁) :
    MappingCone f₀ ≃ₕ MappingCone f₁ :=
  ((HomotopyPushout.homeomorphMappingCone.{u, v, 0} f₀).symm.toHomotopyEquiv.trans
    (HomotopyPushout.congrHomotopyEquiv H
      (ContinuousMap.Homotopy.refl (ContinuousMap.const A ())))).trans
    (HomotopyPushout.homeomorphMappingCone.{u, v, 0} f₁).toHomotopyEquiv

@[simp, grind =]
theorem homotopyEquivOfHomotopy_mkBase {f₀ f₁ : C(A, X)} (H : f₀.Homotopy f₁) (x : X) :
    homotopyEquivOfHomotopy H (mkBase f₀ x) = mkBase f₁ x := by
  change HomotopyPushout.homeomorphMappingCone.{u, v, 0} f₁
    (HomotopyPushout.congrHomotopyEquiv H (ContinuousMap.Homotopy.refl (ContinuousMap.const A ()))
      ((HomotopyPushout.homeomorphMappingCone.{u, v, 0} f₀).symm (mkBase f₀ x))) = mkBase f₁ x
  rw [HomotopyPushout.homeomorphMappingCone_symm_mkBase, HomotopyPushout.congrHomotopyEquiv_apply,
    HomotopyPushout.congrMap_inl, HomotopyPushout.homeomorphMappingCone_inl]

@[simp, grind =]
theorem homotopyEquivOfHomotopy_comp_mkBase {f₀ f₁ : C(A, X)} (H : f₀.Homotopy f₁) :
    (homotopyEquivOfHomotopy H).toFun.comp (mkBase f₀) = mkBase f₁ :=
  ContinuousMap.ext (homotopyEquivOfHomotopy_mkBase H)

end HomotopyInvariance
end TauCeti.MappingCone

/-! ### 4. Gluing lemmas for homotopy pushouts and cofibration pushouts -/

namespace HomotopyPushout

section OneLegEquiv

variable {A : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- **Gluing lemma for homotopy pushouts (right leg an equivalence):** if `g : A ≃ₕ Y`, then
`inl f g.toFun : X → HomotopyPushout f g.toFun` is a homotopy equivalence. -/
def homotopyEquivLeftOfRightEquiv (f : C(A, X)) (g : A ≃ₕ Y) : X ≃ₕ HomotopyPushout f g.toFun :=
  let e : X ≃ₕ HomotopyPushout f g.toFun :=
    (((TauCeti.MappingCylinder.homotopyEquiv f).symm.trans
      (homeomorphMappingCylinder f).symm.toHomotopyEquiv).trans
      (symmHomeomorph (ContinuousMap.id A) f).toHomotopyEquiv).trans
      ((homotopyEquivRight f (ContinuousMap.id A) g).trans
        (congrHomotopyEquiv (ContinuousMap.Homotopy.refl f)
          ((ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.comp_id g.toFun))))
  have he : e.toFun = inl f g.toFun := ContinuousMap.ext fun x ↦ by
    change congrHomotopyEquiv _ _ (homotopyEquivRight f (ContinuousMap.id A) g
      (symmHomeomorph (ContinuousMap.id A) f
        ((homeomorphMappingCylinder f).symm ((TauCeti.MappingCylinder.homotopyEquiv f).symm x)))) =
      inl f g.toFun x
    rw [TauCeti.MappingCylinder.homotopyEquiv_symm_apply, homeomorphMappingCylinder_symm_mkBase,
      symmHomeomorph_inr, homotopyEquivRight_inl, congrHomotopyEquiv_apply, congrMap_inl]
  { toFun := inl f g.toFun, invFun := e.invFun, left_inv := he ▸ e.left_inv,
    right_inv := he ▸ e.right_inv }

@[simp, grind =]
theorem homotopyEquivLeftOfRightEquiv_toFun (f : C(A, X)) (g : A ≃ₕ Y) :
    (homotopyEquivLeftOfRightEquiv f g).toFun = inl f g.toFun := (rfl)

@[grind =]
theorem homotopyEquivLeftOfRightEquiv_apply (f : C(A, X)) (g : A ≃ₕ Y) (x : X) :
    homotopyEquivLeftOfRightEquiv f g x = inl f g.toFun x := (rfl)

/-- **Gluing lemma for homotopy pushouts (left leg an equivalence):** if `f : A ≃ₕ X`, then
`inr f.toFun g : Y → HomotopyPushout f.toFun g` is a homotopy equivalence. -/
def homotopyEquivRightOfLeftEquiv (f : A ≃ₕ X) (g : C(A, Y)) : Y ≃ₕ HomotopyPushout f.toFun g :=
  let e : Y ≃ₕ HomotopyPushout f.toFun g :=
    (homotopyEquivLeftOfRightEquiv g f).trans (symmHomeomorph g f.toFun).toHomotopyEquiv
  have he : e.toFun = inr f.toFun g := ContinuousMap.ext fun y ↦ by
    change symmHomeomorph g f.toFun (homotopyEquivLeftOfRightEquiv g f y) = inr f.toFun g y
    rw [homotopyEquivLeftOfRightEquiv_apply, symmHomeomorph_inl]
  { toFun := inr f.toFun g, invFun := e.invFun, left_inv := he ▸ e.left_inv,
    right_inv := he ▸ e.right_inv }

@[simp, grind =]
theorem homotopyEquivRightOfLeftEquiv_toFun (f : A ≃ₕ X) (g : C(A, Y)) :
    (homotopyEquivRightOfLeftEquiv f g).toFun = inr f.toFun g := (rfl)

@[grind =]
theorem homotopyEquivRightOfLeftEquiv_apply (f : A ≃ₕ X) (g : C(A, Y)) (y : Y) :
    homotopyEquivRightOfLeftEquiv f g y = inr f.toFun g y := (rfl)

end OneLegEquiv
end HomotopyPushout

namespace CategoryTheory.IsPushout
section StrictGluing
variable {A X B P : TopCat.{u}} {i : A ⟶ X} {g : A ⟶ B} {j : X ⟶ P} {k : B ⟶ P}

/-- **Gluing lemma for strict pushouts (case 1: attaching along a cofibration `i`):**
if `IsPushout i g j k` in `TopCat`, `i` is an embedding whose range has the homotopy extension
property, and `g` is a homotopy equivalence, then `j : X → P` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_inl_of_isEmbedding_inl (h : IsPushout i g j k)
    (hi : IsEmbedding i) (hiA : TauCeti.HasHomotopyExtensionProperty (range i))
    (e : A ≃ₕ B) (hg : e.toFun = g.hom) : ∃ e' : X ≃ₕ P, e'.toFun = j.hom := by
  have h₀ : IsPushout i (𝟙 A) (𝟙 X) i := IsPushout.of_id_snd
  let gInv : B ⟶ A := TopCat.ofHom e.invFun
  have hfg : (g ≫ gInv).hom.Homotopic (ContinuousMap.id A) := by
    rw [TopCat.hom_comp, ← hg]; exact e.left_inv
  have hgf : (gInv ≫ g).hom.Homotopic (ContinuousMap.id B) := by
    rw [TopCat.hom_comp, ← hg]; exact e.right_inv
  obtain ⟨G, -, hG₁, hG₂⟩ := h₀.exists_homotopic_id_of_homotopic_id h hi hiA (f := g) (g := gInv)
    (Category.id_comp g) hfg hgf (F := j) (Category.id_comp j) h.w
  rw [TopCat.hom_comp] at hG₁ hG₂
  exact ⟨{ toFun := j.hom, invFun := G.hom, left_inv := hG₁, right_inv := hG₂ }, rfl⟩

/-- **Gluing lemma for strict pushouts (case 2: cofibration homotopy equivalence `g`):**
if `IsPushout i g j k` in `TopCat`, `g` is an embedding whose range has the homotopy extension
property, and `g` is a homotopy equivalence, then `j : X → P` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_inl_of_isEmbedding_inr (h : IsPushout i g j k)
    (hg_emb : IsEmbedding g) (hgA : TauCeti.HasHomotopyExtensionProperty (range g))
    (e : A ≃ₕ B) (hg : e.toFun = g.hom) : ∃ e' : X ≃ₕ P, e'.toFun = j.hom := by
  let eR : A ≃ₜ range g := hg_emb.toHomeomorph
  let r₀ : C(B, range g) := eR.toContinuousMap.comp e.invFun
  have hr₀_left : (r₀.comp (ContinuousMap.subtypeVal (range g))).Homotopic
      (ContinuousMap.id (range g)) := by
    have h1 := ((ContinuousMap.Homotopic.refl eR.toContinuousMap).comp
      (e.left_inv.comp (ContinuousMap.Homotopic.refl eR.symm.toContinuousMap)))
    have h_lhs : eR.toContinuousMap.comp
        ((e.invFun.comp e.toFun).comp eR.symm.toContinuousMap) =
        r₀.comp (ContinuousMap.subtypeVal (range g)) := by ext ⟨_, a, rfl⟩; simp [r₀, eR, hg]
    have h_rhs : eR.toContinuousMap.comp
        ((ContinuousMap.id A).comp eR.symm.toContinuousMap) = ContinuousMap.id (range g) := by
      ext b; simp
    rwa [h_lhs, h_rhs] at h1
  have hr₀_right : ((ContinuousMap.subtypeVal (range g)).comp r₀).Homotopic
      (ContinuousMap.id B) := by
    rw [show (ContinuousMap.subtypeVal (range g)).comp r₀ = e.toFun.comp e.invFun by
      ext b; simp [r₀, eR, hg]]
    exact e.right_inv
  obtain ⟨r, hr, ⟨H⟩⟩ := hgA.exists_strong_deformation_retraction r₀ hr₀_left hr₀_right
  let ρ : B ⟶ A := TopCat.ofHom (eR.symm.toContinuousMap.comp r)
  have hgρ : g ≫ ρ = 𝟙 A := by
    ext a; change eR.symm (r (g a)) = a
    rw [show (g a : B) = (eR a : B) from rfl, hr (eR a)]; exact eR.symm_apply_apply a
  let R : P ⟶ X := h.desc (𝟙 X) (ρ ≫ i)
    (by rw [Category.comp_id, ← Category.assoc, hgρ, Category.id_comp])
  have hjR : j ≫ R = 𝟙 X := h.inl_desc _ _ _
  have hkR : k ≫ R = ρ ≫ i := h.inr_desc _ _ _
  have hleft : (R.hom.comp j.hom).Homotopic (ContinuousMap.id X) := by
    rw [← TopCat.hom_comp, hjR]; exact ContinuousMap.Homotopic.refl _
  have hright : (j.hom.comp R.hom).Homotopic (ContinuousMap.id P) := by
    have hX_eq : (j.hom.comp R.hom).comp j.hom = j.hom := by
      rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Category.assoc, hjR, Category.id_comp]
    have hB_eq : (j.hom.comp R.hom).comp k.hom =
        k.hom.comp ((ContinuousMap.subtypeVal (range g)).comp r) := by
      ext b; change j (R (k b)) = k (r b)
      have h1 : R (k b) = i (ρ b) := by simpa using ConcreteCategory.congr_hom hkR b
      have h2 : g (ρ b) = (r b : B) := congrArg Subtype.val (eR.apply_symm_apply (r b))
      rw [h1, h.w_apply, h2]
    refine ContinuousMap.Homotopic.symm ⟨h.homotopyDesc
      ((ContinuousMap.Homotopy.refl j.hom).cast (ContinuousMap.id_comp j.hom).symm hX_eq.symm)
      (((ContinuousMap.Homotopy.refl k.hom).comp H.toHomotopy).cast (by simp) hB_eq.symm)
      fun t a ↦ ?_⟩
    simp only [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.refl_apply,
      ContinuousMap.Homotopy.comp_apply]
    have hHa : H.toHomotopy (t, g a) = g a := H.eq_fst t (mem_range_self a)
    rw [hHa, h.w_apply]
  exact ⟨{ toFun := j.hom, invFun := R.hom, left_inv := hleft, right_inv := hright }, rfl⟩

end StrictGluing
end CategoryTheory.IsPushout

namespace HomotopyPushout
section StrictComparison

section FromCyl
variable {A : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- The canonical map `MappingCylinder g → HomotopyPushout f g` sending the cylinder `I × A` to
`mkCyl f g` and the base `Y` to `inr f g`. -/
def fromMappingCylinderRight (f : C(A, X)) (g : C(A, Y)) :
    C(TauCeti.MappingCylinder g, HomotopyPushout f g) :=
  TauCeti.MappingCylinder.lift (mkCyl f g) (inr f g) mkCyl_one

@[simp, grind =]
theorem fromMappingCylinderRight_mkCyl (f : C(A, X)) (g : C(A, Y)) (p : I × A) :
    fromMappingCylinderRight f g (TauCeti.MappingCylinder.mkCyl g p) = mkCyl f g p :=
  TauCeti.MappingCylinder.lift_mkCyl mkCyl_one p

@[simp, grind =]
theorem fromMappingCylinderRight_mkBase (f : C(A, X)) (g : C(A, Y)) (y : Y) :
    fromMappingCylinderRight f g (TauCeti.MappingCylinder.mkBase g y) = inr f g y :=
  TauCeti.MappingCylinder.lift_mkBase mkCyl_one y

@[grind =]
theorem fromMappingCylinderRight_incl (f : C(A, X)) (g : C(A, Y)) (a : A) :
    fromMappingCylinderRight f g (TauCeti.MappingCylinder.incl g a) = inl f g (f a) := by
  rw [TauCeti.MappingCylinder.incl_apply, fromMappingCylinderRight_mkCyl, mkCyl_zero]
end FromCyl

/-- `HomotopyPushout f.hom g.hom` is the pushout in `TopCat` of `f : A ⟶ X` and the mapping
cylinder inclusion `MappingCylinder.incl g.hom : A ⟶ MappingCylinder g.hom`. -/
theorem isPushout_mappingCylinderRight {A X Y : TopCat.{u}} (f : A ⟶ X) (g : A ⟶ Y) :
    IsPushout f (TopCat.ofHom (TauCeti.MappingCylinder.incl g.hom))
      (TopCat.ofHom (inl f.hom g.hom))
      (TopCat.ofHom (fromMappingCylinderRight f.hom g.hom)) := by
  have hw : f ≫ TopCat.ofHom (inl f.hom g.hom) =
      TopCat.ofHom (TauCeti.MappingCylinder.incl g.hom) ≫
        TopCat.ofHom (fromMappingCylinderRight f.hom g.hom) := by
    ext a; exact (fromMappingCylinderRight_incl f.hom g.hom a).symm
  refine IsPushout.of_isColimit' ⟨hw⟩ (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom (desc s.inl.hom (s.inr.hom.comp (TauCeti.MappingCylinder.mkBase g.hom))
      { toContinuousMap := s.inr.hom.comp (TauCeti.MappingCylinder.mkCyl g.hom)
        map_zero_left := fun a ↦ by
          change s.inr (TauCeti.MappingCylinder.mkCyl g.hom (0, a)) = s.inl (f a)
          rw [← TauCeti.MappingCylinder.incl_apply]
          exact (ConcreteCategory.congr_hom s.condition a).symm
        map_one_left := fun a ↦ by
          change s.inr (TauCeti.MappingCylinder.mkCyl g.hom (1, a)) =
            s.inr (TauCeti.MappingCylinder.mkBase g.hom (g a))
          rw [TauCeti.MappingCylinder.mkCyl_one] }))
    (fun _ ↦ by ext x; rfl)
    (fun s ↦ TopCat.hom_ext (TauCeti.MappingCylinder.hom_ext
      (fun p ↦ by
        change desc _ _ _ (fromMappingCylinderRight f.hom g.hom
          (TauCeti.MappingCylinder.mkCyl g.hom p)) = _
        rw [fromMappingCylinderRight_mkCyl, desc_mkCyl]; rfl)
      (fun y ↦ by
        change desc _ _ _ (fromMappingCylinderRight f.hom g.hom
          (TauCeti.MappingCylinder.mkBase g.hom y)) = _
        rw [fromMappingCylinderRight_mkBase, desc_inr]; rfl)))
    (fun s d h1 h2 ↦ TopCat.hom_ext (hom_ext
      (fun p ↦ by
        have hp := ConcreteCategory.congr_hom h2 (TauCeti.MappingCylinder.mkCyl g.hom p)
        change d (fromMappingCylinderRight f.hom g.hom (TauCeti.MappingCylinder.mkCyl g.hom p)) =
          s.inr (TauCeti.MappingCylinder.mkCyl g.hom p) at hp
        rwa [fromMappingCylinderRight_mkCyl] at hp)
      (fun x ↦ ConcreteCategory.congr_hom h1 x)
      (fun y ↦ by
        have hy := ConcreteCategory.congr_hom h2 (TauCeti.MappingCylinder.mkBase g.hom y)
        change d (fromMappingCylinderRight f.hom g.hom (TauCeti.MappingCylinder.mkBase g.hom y)) =
          s.inr (TauCeti.MappingCylinder.mkBase g.hom y) at hy
        rwa [fromMappingCylinderRight_mkBase] at hy))))

variable {A X Y P : TopCat.{u}} {f : A ⟶ X} {g : A ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}

/-- Canonical comparison map `HomotopyPushout f.hom g.hom → P` to a strict pushout in `TopCat`,
collapsing the cylinder fibers to the glued image in `P`. -/
def toPushout (h : IsPushout f g j k) : C(HomotopyPushout f.hom g.hom, P) :=
  desc j.hom k.hom ((ContinuousMap.Homotopy.refl (j.hom.comp f.hom)).cast rfl
    (by rw [← TopCat.hom_comp, ← TopCat.hom_comp, h.w]))

@[simp, grind =]
theorem toPushout_inl (h : IsPushout f g j k) (x : X) :
    toPushout h (inl f.hom g.hom x) = j x := (rfl)

@[simp, grind =]
theorem toPushout_inr (h : IsPushout f g j k) (y : Y) :
    toPushout h (inr f.hom g.hom y) = k y := (rfl)

@[simp, grind =]
theorem toPushout_mkCyl (h : IsPushout f g j k) (p : I × A) :
    toPushout h (mkCyl f.hom g.hom p) = j (f p.2) := (rfl)

@[simp, grind =]
theorem toPushout_comp_inl (h : IsPushout f g j k) :
    (toPushout h).comp (inl f.hom g.hom) = j.hom := (rfl)

@[simp, grind =]
theorem toPushout_comp_inr (h : IsPushout f g j k) :
    (toPushout h).comp (inr f.hom g.hom) = k.hom := (rfl)

/-- **Strict pushout along a left cofibration is homotopy equivalent to the homotopy pushout:**
if `IsPushout f g j k` in `TopCat` and `f` is an embedding whose range has the homotopy extension
property, then `toPushout h : HomotopyPushout f.hom g.hom → P` is a homotopy equivalence. -/
def homotopyEquivPushoutOfLeft (h : IsPushout f g j k) (hf : IsEmbedding f)
    (hfA : TauCeti.HasHomotopyExtensionProperty (range f)) : HomotopyPushout f.hom g.hom ≃ₕ P :=
  let p : TopCat.of (TauCeti.MappingCylinder g.hom) ⟶ Y :=
    TopCat.ofHom (TauCeti.MappingCylinder.proj g.hom)
  let b : Y ⟶ TopCat.of (TauCeti.MappingCylinder g.hom) :=
    TopCat.ofHom (TauCeti.MappingCylinder.mkBase g.hom)
  have hpb : (p ≫ b).hom.Homotopic (ContinuousMap.id (TauCeti.MappingCylinder g.hom)) := by
    rw [show (p ≫ b).hom = (TauCeti.MappingCylinder.homotopyEquiv g.hom).invFun.comp
      (TauCeti.MappingCylinder.homotopyEquiv g.hom).toFun from ContinuousMap.ext fun m ↦ by
        simp [p, b, TauCeti.MappingCylinder.homotopyEquiv_apply,
          TauCeti.MappingCylinder.homotopyEquiv_symm_apply]]
    exact (TauCeti.MappingCylinder.homotopyEquiv g.hom).left_inv
  have hbp : (b ≫ p).hom.Homotopic (ContinuousMap.id Y) := by
    rw [show (b ≫ p).hom = ContinuousMap.id Y from TauCeti.MappingCylinder.proj_comp_mkBase]
  have hkF : TopCat.ofHom (fromMappingCylinderRight f.hom g.hom) ≫ TopCat.ofHom (toPushout h) =
      p ≫ k :=
    TopCat.hom_ext (TauCeti.MappingCylinder.hom_ext
      (fun q ↦ by
        change toPushout h (fromMappingCylinderRight f.hom g.hom
          (TauCeti.MappingCylinder.mkCyl g.hom q)) = k (TauCeti.MappingCylinder.proj g.hom
            (TauCeti.MappingCylinder.mkCyl g.hom q))
        rw [fromMappingCylinderRight_mkCyl, toPushout_mkCyl, TauCeti.MappingCylinder.proj_mkCyl]
        exact h.w_apply q.2)
      (fun y ↦ by
        change toPushout h (fromMappingCylinderRight f.hom g.hom
          (TauCeti.MappingCylinder.mkBase g.hom y)) = k (TauCeti.MappingCylinder.proj g.hom
            (TauCeti.MappingCylinder.mkBase g.hom y))
        rw [fromMappingCylinderRight_mkBase, toPushout_inr, TauCeti.MappingCylinder.proj_mkBase]))
  have hex := (isPushout_mappingCylinderRight f g).exists_homotopic_id_of_homotopic_id h hf hfA
    (TopCat.hom_ext TauCeti.MappingCylinder.proj_comp_incl) hpb hbp rfl hkF
  { toFun := toPushout h, invFun := hex.choose.hom,
    left_inv := by have h1 := hex.choose_spec.2.1; rwa [TopCat.hom_comp] at h1,
    right_inv := by have h2 := hex.choose_spec.2.2; rwa [TopCat.hom_comp] at h2 }

@[simp, grind =]
theorem homotopyEquivPushoutOfLeft_toFun (h : IsPushout f g j k) (hf : IsEmbedding f)
    (hfA : TauCeti.HasHomotopyExtensionProperty (range f)) :
    (homotopyEquivPushoutOfLeft h hf hfA).toFun = toPushout h := (rfl)

@[grind =]
theorem homotopyEquivPushoutOfLeft_comp_inl (h : IsPushout f g j k) (hf : IsEmbedding f)
    (hfA : TauCeti.HasHomotopyExtensionProperty (range f)) :
    (homotopyEquivPushoutOfLeft h hf hfA).toFun.comp (inl f.hom g.hom) = j.hom := (rfl)

@[grind =]
theorem homotopyEquivPushoutOfLeft_comp_inr (h : IsPushout f g j k) (hf : IsEmbedding f)
    (hfA : TauCeti.HasHomotopyExtensionProperty (range f)) :
    (homotopyEquivPushoutOfLeft h hf hfA).toFun.comp (inr f.hom g.hom) = k.hom := (rfl)

/-- **Strict pushout along a right cofibration is homotopy equivalent to the homotopy pushout:**
if `IsPushout f g j k` in `TopCat` and `g` is an embedding whose range has the homotopy extension
property, then `toPushout h : HomotopyPushout f.hom g.hom → P` is a homotopy equivalence. -/
def homotopyEquivPushoutOfRight (h : IsPushout f g j k) (hg : IsEmbedding g)
    (hgA : TauCeti.HasHomotopyExtensionProperty (range g)) : HomotopyPushout f.hom g.hom ≃ₕ P :=
  let e : HomotopyPushout f.hom g.hom ≃ₕ P :=
    (symmHomeomorph f.hom g.hom).toHomotopyEquiv.trans (homotopyEquivPushoutOfLeft h.flip hg hgA)
  have he : e.toFun = toPushout h := hom_ext
    (fun q ↦ by
      change (homotopyEquivPushoutOfLeft h.flip hg hgA).toFun
        (symmHomeomorph f.hom g.hom (mkCyl f.hom g.hom q)) = toPushout h (mkCyl f.hom g.hom q)
      rw [symmHomeomorph_mkCyl, homotopyEquivPushoutOfLeft_toFun, toPushout_mkCyl, toPushout_mkCyl]
      exact (h.w_apply q.2).symm)
    (fun x ↦ by
      change (homotopyEquivPushoutOfLeft h.flip hg hgA).toFun
        (symmHomeomorph f.hom g.hom (inl f.hom g.hom x)) = toPushout h (inl f.hom g.hom x)
      rw [symmHomeomorph_inl, homotopyEquivPushoutOfLeft_toFun, toPushout_inr, toPushout_inl])
    (fun y ↦ by
      change (homotopyEquivPushoutOfLeft h.flip hg hgA).toFun
        (symmHomeomorph f.hom g.hom (inr f.hom g.hom y)) = toPushout h (inr f.hom g.hom y)
      rw [symmHomeomorph_inr, homotopyEquivPushoutOfLeft_toFun, toPushout_inl, toPushout_inr])
  { toFun := toPushout h, invFun := e.invFun, left_inv := he ▸ e.left_inv,
    right_inv := he ▸ e.right_inv }

@[simp, grind =]
theorem homotopyEquivPushoutOfRight_toFun (h : IsPushout f g j k) (hg : IsEmbedding g)
    (hgA : TauCeti.HasHomotopyExtensionProperty (range g)) :
    (homotopyEquivPushoutOfRight h hg hgA).toFun = toPushout h := (rfl)

@[grind =]
theorem homotopyEquivPushoutOfRight_comp_inl (h : IsPushout f g j k) (hg : IsEmbedding g)
    (hgA : TauCeti.HasHomotopyExtensionProperty (range g)) :
    (homotopyEquivPushoutOfRight h hg hgA).toFun.comp (inl f.hom g.hom) = j.hom := (rfl)

@[grind =]
theorem homotopyEquivPushoutOfRight_comp_inr (h : IsPushout f g j k) (hg : IsEmbedding g)
    (hgA : TauCeti.HasHomotopyExtensionProperty (range g)) :
    (homotopyEquivPushoutOfRight h hg hgA).toFun.comp (inr f.hom g.hom) = k.hom := (rfl)

end StrictComparison
end HomotopyPushout

/-! ### 5. Suspension ↔ mapping cone of a map to a contractible space and nontrivial witnesses -/

namespace TauCeti.MappingCone
section SuspensionBridge
variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

/-- **Mapping cone of a map into a contractible space is homotopy equivalent to the unreduced
suspension:** for any `f : C(A, X)` with `[ContractibleSpace X]`,
`TauCeti.MappingCone f ≃ₕ TauCeti.TopSuspension A`, sending the base `mkBase f x` to
`TauCeti.TopSuspension.south A`. -/
def homotopyEquivTopSuspensionOfContractible (f : C(A, X)) [ContractibleSpace X] :
    MappingCone f ≃ₕ TopSuspension A :=
  let v : X ≃ₕ Unit := Classical.choice (ContractibleSpace.hequiv_unit X)
  have hv : v.toFun.comp f = (ContinuousMap.const A ()).comp (ContinuousMap.id A) :=
    ContinuousMap.ext fun _ ↦ rfl
  (homotopyEquivOfHomotopySquare (ContinuousMap.HomotopyEquiv.refl A) v
    ((ContinuousMap.Homotopy.refl _).cast rfl hv)).trans
    (TopSuspension.homeomorphMappingConeConst (X := A)).symm.toHomotopyEquiv

@[simp, grind =]
theorem homotopyEquivTopSuspensionOfContractible_mkBase (f : C(A, X)) [ContractibleSpace X]
    (x : X) : homotopyEquivTopSuspensionOfContractible f (mkBase f x) = TopSuspension.south A := by
  let v : X ≃ₕ Unit := Classical.choice (ContractibleSpace.hequiv_unit X)
  change (TopSuspension.homeomorphMappingConeConst (X := A)).symm
    (homotopyEquivOfHomotopySquare (ContinuousMap.HomotopyEquiv.refl A) v _ (mkBase f x)) = _
  rw [homotopyEquivOfHomotopySquare_mkBase, TopSuspension.homeomorphMappingConeConst_symm_mkBase]
end SuspensionBridge

section Witnesses
/-- Positive `[Nontrivial]` witness: for the constant map `Circle → ℝ` into the contractible space
`ℝ`, the mapping cone is homotopy equivalent to `TopSuspension Circle` and hence simply
connected. -/
theorem simplyConnectedSpace_const_circle_real :
    SimplyConnectedSpace (MappingCone (ContinuousMap.const Circle (0 : ℝ))) :=
  (homotopyEquivTopSuspensionOfContractible
    (ContinuousMap.const Circle (0 : ℝ))).simplyConnectedSpace

/-- Concrete `[Nontrivial]` witness: the mapping cone of `const Bool (0 : ℝ)` is homotopy
equivalent to `Circle`. -/
def homotopyEquivCircleConstBoolReal :
    MappingCone (ContinuousMap.const Bool (0 : ℝ)) ≃ₕ Circle :=
  (homotopyEquivTopSuspensionOfContractible (ContinuousMap.const Bool (0 : ℝ))).trans
    topSuspensionBoolHomeomorphCircle.toHomotopyEquiv

/-- Sharpness witness: the mapping cone of `const Bool (0 : ℝ)` is not simply connected (and hence
not contractible), showing that path-connectedness of the domain is essential in
`simplyConnectedSpace_const_circle_real`. -/
theorem not_simplyConnectedSpace_const_bool_real :
    ¬ SimplyConnectedSpace (MappingCone (ContinuousMap.const Bool (0 : ℝ))) :=
  fun _ ↦ not_simplyConnectedSpace_topSuspension_bool
    (homotopyEquivTopSuspensionOfContractible
      (ContinuousMap.const Bool (0 : ℝ))).symm.simplyConnectedSpace
end Witnesses
end TauCeti.MappingCone

namespace HomotopyPushout
section Witnesses
/-- Positive witness for `homotopyEquivLeftOfRightEquiv`: `HomotopyPushout (const Circle ()) id`
is homotopy equivalent to `PUnit` and hence contractible. -/
theorem contractibleSpace_const_circle_id :
    ContractibleSpace
      (HomotopyPushout (ContinuousMap.const Circle PUnit.unit) (ContinuousMap.id Circle)) :=
  (homotopyEquivLeftOfRightEquiv (ContinuousMap.const Circle PUnit.unit)
    (ContinuousMap.HomotopyEquiv.refl Circle)).symm.contractibleSpace

/-- Concrete `[Nontrivial]` witness: `HomotopyPushout (const Bool ()) (const Bool ())` is
homotopy equivalent to `Circle`. -/
def homotopyEquivCircleConstBoolPUnit :
    HomotopyPushout (ContinuousMap.const Bool PUnit.unit) (ContinuousMap.const Bool PUnit.unit) ≃ₕ
      Circle :=
  ((homotopyEquivMappingConeOfContractible
    (ContinuousMap.const Bool PUnit.unit) (ContinuousMap.const Bool PUnit.unit)).trans
    (TauCeti.MappingCone.homotopyEquivTopSuspensionOfContractible
      (ContinuousMap.const Bool PUnit.unit))).trans
    TauCeti.topSuspensionBoolHomeomorphCircle.toHomotopyEquiv

/-- Non-tautology witness: `HomotopyPushout (const Bool ()) (const Bool ())` is not simply
connected (contrasting with `contractibleSpace_const_circle_id`). -/
theorem not_simplyConnectedSpace_const_bool_punit :
    ¬ SimplyConnectedSpace
      (HomotopyPushout (ContinuousMap.const Bool PUnit.unit)
        (ContinuousMap.const Bool PUnit.unit)) :=
  fun _ ↦ TauCeti.not_simplyConnectedSpace_topSuspension_bool
    ((homotopyEquivMappingConeOfContractible
      (ContinuousMap.const Bool PUnit.unit) (ContinuousMap.const Bool PUnit.unit)).trans
      (TauCeti.MappingCone.homotopyEquivTopSuspensionOfContractible
        (ContinuousMap.const Bool PUnit.unit))).symm.simplyConnectedSpace
end Witnesses
end HomotopyPushout

end
