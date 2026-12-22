module

public import PaperLib.GroupTheory.Semigroup.NormalDual

/-!
# Nambooripad's Cross-Connection Functors $\Gamma$ and $\Delta$

Canonical cross-connection functors for a regular semigroup $S$ connecting the principal ideal
categories $\mathbb{L}(S)$ and $\mathbb{R}(S)$ with their normal duals $N^*\mathbb{R}(S)$ and
$N^*\mathbb{L}(S)$:

1. **Cross-connection functors** (`Semigroup.gammaFunctor`, `Semigroup.deltaFunctor`):
   - $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$ is the composite
     $\mathbb{R}(S) \xrightarrow{\mathbb{R}(\bar{\rho})} \mathbb{R}(\widehat{\mathbb{L}(S)})
     \xrightarrow{(N^* \mathbb{L}(S) \cong \mathbb{R}(\widehat{\mathbb{L}(S)}))^{-1}}
     N^*\mathbb{L}(S)$, sending $e S \mapsto H(r^e; -)$ and morphisms $l(e, u, f)$ to left
     multiplication by $r^u$.
   - $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$ is the dual composite
     $\mathbb{L}(S) \xrightarrow{\mathbb{L}(\bar{\lambda})}
     \mathbb{L}(\widehat{\mathbb{R}(S)}^{\mathrm{op}})
     \xrightarrow{\sim} \mathbb{R}(\widehat{\mathbb{R}(S)})
     \xrightarrow{\sim} N^*\mathbb{R}(S)$, sending $S e \mapsto H(\lambda^e; -)$ and morphisms
     $r(e, u, f)$ to left multiplication by $\lambda^u$.
   Both functors are inclusion-preserving (`IsInclusionPreserving`).
2. **Isomorphism criterion for $\Gamma$ and $\Delta$**
   (`Semigroup.gammaNormalCatIsoOfBijective`, `Semigroup.deltaNormalCatIsoOfBijective`):
   whenever $\bar{\rho} : S \to_{\mathrm{n}*} \widehat{\mathbb{L}(S)}$ is bijective, $\Gamma$ is
   the forward functor of a normal-category isomorphism
   $\mathbb{R}(S) \cong N^*\mathbb{L}(S)$; whenever
   $\bar{\lambda} : S \to_{\mathrm{n}*} \widehat{\mathbb{R}(S)}^{\mathrm{op}}$ is bijective,
   $\Delta$ is the forward functor of a normal-category isomorphism
   $\mathbb{L}(S) \cong N^*\mathbb{R}(S)$.
3. **Concrete examples and non-examples**: `Equiv.Perm (Fin 3)` (a nontrivial regular monoid)
   satisfies bijectivity of both $\bar{\rho}$ and $\bar{\lambda}$ and admits nontrivial
   cross-connection normal-category isomorphisms via $\Gamma$ and $\Delta$, while
   `LeftZeroSemigroup Bool` fails left reductivity and therefore fails bijectivity of $\bar{\rho}$.

## Main declarations

- `Semigroup.gammaFunctor`, `Semigroup.gammaFunctor_obj_mkObj`,
  `Semigroup.gammaFunctor_obj_idealObj_of_greenR`,
  `Semigroup.gammaFunctor_map_lMor`, `Semigroup.instIsInclusionPreservingGammaFunctor`.
- `Semigroup.deltaFunctor`, `Semigroup.deltaFunctor_obj_mkObj`,
  `Semigroup.deltaFunctor_obj_idealObj_of_greenL`,
  `Semigroup.deltaFunctor_map_rMor`, `Semigroup.instIsInclusionPreservingDeltaFunctor`.
- `Semigroup.gammaNormalCatIsoOfBijective`,
  `Semigroup.gammaNormalCatIsoOfBijective_functor`,
  `Semigroup.deltaNormalCatIsoOfBijective`,
  `Semigroup.deltaNormalCatIsoOfBijective_functor`.
- `Semigroup.crossConnection_perm_fin3_witness`,
  `Semigroup.not_bijective_principalConeHom_leftZeroSemigroup_bool`.

## References

* P. A. Azeef Muhammed, C. S. Preenu, *Cross-connections in Clifford semigroups*,
  arXiv:2208.00143 (2022) (source licensed under CC BY 4.0).
-/

namespace Semigroup

open CategoryTheory

universe u u₁ u₂

section AuxiliaryHelpers

private lemma functor_map_eqToHom'' {C : Type u₁} {D : Type u₂} [Category C] [Category D]
    (F : C ⥤ D) {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h; simp

variable {S : Type u} [Semigroup S] [IsRegularSemigroup S]

/-- Every idempotent $e \in S$ induces an idempotent dual principal cone $\lambda^e$. -/
public theorem isIdempotentElem_principalRightCone {e : S} (he : IsIdempotentElem e) :
    IsIdempotentElem (principalRightCone e) := by
  change principalRightCone e * principalRightCone e = principalRightCone e
  rw [← principalRightCone_mul e e, he.eq]

private lemma leftIdealCatOp_functor_obj_principalRightCone {e : S} (he : IsIdempotentElem e) :
    (leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.obj
        (LeftIdealCat.mkObj (he.map (principalRightConeHom (S := S)))) =
      RightIdealCat.mkObj (isIdempotentElem_principalRightCone he) := by
  apply RightIdealCat.ext
  ext γ
  have hmem : γ ∈ ((leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.obj
      (LeftIdealCat.mkObj (he.map (principalRightConeHom (S := S))))).carrier ↔
      MulOpposite.op γ ∈ (LeftIdealCat.mkObj (he.map (principalRightConeHom (S := S)))).carrier :=
    Iff.rfl
  rw [hmem, LeftIdealCat.mkObj_carrier, RightIdealCat.mkObj_carrier,
    mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff, principalRightConeHom_apply,
    greenLLE_op_iff_greenRLE]

end AuxiliaryHelpers

/-! ### 1. Cross-Connection Functor $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$ -/

section GammaFunctor

variable (S : Type u) [Semigroup S] [IsRegularSemigroup S]

/-- Nambooripad's cross-connection functor $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$,
defined as the composite
$\mathbb{R}(S) \xrightarrow{\mathbb{R}(\bar{\rho})} \mathbb{R}(\widehat{\mathbb{L}(S)})
\xrightarrow{\sim} N^*\mathbb{L}(S)$. -/
@[expose]
public noncomputable def gammaFunctor : RightIdealCat S ⥤ NormalDual (LeftIdealCat S) :=
  RightIdealCat.mapFunctor (principalConeHom (S := S)) ⋙
    (normalDualRightIdealCatNormalCatIso (LeftIdealCat S)).inverse

/-- Inclusion preservation for `gammaFunctor S`. -/
@[expose]
public noncomputable instance instIsInclusionPreservingGammaFunctor :
    IsInclusionPreserving (gammaFunctor S) := by
  dsimp only [gammaFunctor]
  infer_instance

/-- Object action of `gammaFunctor S` on `RightIdealCat.mkObj he`:
$\Gamma(e S) = H(r^e; -)$. -/
@[simp]
public theorem gammaFunctor_obj_mkObj {e : S} (he : IsIdempotentElem e) :
    (gammaFunctor S).obj (RightIdealCat.mkObj he) =
      NormalDual.mkObj (isIdempotentElem_principalCone he) := by
  change (normalDualRightIdealCatNormalCatIso (LeftIdealCat S)).inverse.obj
    ((RightIdealCat.mapFunctor (principalConeHom (S := S))).obj (RightIdealCat.mkObj he)) = _
  rw [RightIdealCat.mapFunctor_obj_mkObj, normalDualRightIdealCatNormalCatIso_inverse_obj_mkObj]
  rfl

/-- Object action of `gammaFunctor S` on `RightIdealCat.idealObj a`:
$\Gamma(a S) = H(r^e; -)$ whenever $a \mathrel{\mathcal{R}} e$ with $e^2 = e$. -/
public theorem gammaFunctor_obj_idealObj_of_greenR {a e : S} (he : IsIdempotentElem e)
    (hR : GreenR a e) :
    (gammaFunctor S).obj (RightIdealCat.idealObj a) =
      NormalDual.mkObj (isIdempotentElem_principalCone he) := by
  rw [RightIdealCat.idealObj_eq_mkObj_of_greenR he hR, gammaFunctor_obj_mkObj]

private lemma normalDual_inverse_map_eq_mul {C : Type u} [Category C] [NormalCategory C]
    {e f : Cone C} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (u : Cone C)
    (hu : f * u * e = u) (c : C)
    (x : ((normalDualRightIdealCatNormalCatIso C).inverse.obj (RightIdealCat.mkObj he)).carrier c) :
    (((normalDualRightIdealCatNormalCatIso C).inverse.map (RightIdealCat.lMor he hf u hu)).app c
      x).val = u * x.val := by
  let I₀ := RightIdealCat.mkObj he
  let J₀ := RightIdealCat.mkObj hf
  have hJ_gen : GreenR J₀.gen f :=
    (RightIdealCat.mkObj_eq_mkObj_iff J₀.isIdempotentElem_gen hf).mp J₀.mkObj_gen
  have hJu : J₀.gen * u = u := by
    have hfu : f * u = u := by
      calc f * u = f * (f * u * e) := by rw [hu]
        _ = (f * f) * (u * e) := by simp only [mul_assoc]
        _ = u := by rw [hf.eq, ← mul_assoc, hu]
    calc J₀.gen * u = J₀.gen * (f * u) := by rw [hfu]
      _ = (J₀.gen * f) * u := by rw [mul_assoc]
      _ = f * u := by rw [J₀.isIdempotentElem_gen.mul_eq_right_of_greenRLE hJ_gen.2]
      _ = u := hfu
  have hid : eqToHom I₀.mkObj_gen ≫ RightIdealCat.lMor he hf u hu ≫ eqToHom J₀.mkObj_gen.symm =
      RightIdealCat.lMor I₀.isIdempotentElem_gen J₀.isIdempotentElem_gen (u * I₀.gen)
        (by
          calc J₀.gen * (u * I₀.gen) * I₀.gen = (J₀.gen * u) * (I₀.gen * I₀.gen) := by
                simp only [mul_assoc]
            _ = u * I₀.gen := by rw [hJu, I₀.isIdempotentElem_gen.eq]) := by
    apply RightIdealCat.Hom.ext_val
    intro y
    simp only [RightIdealCat.comp_toFun, RightIdealCat.eqToHom_toFun_coe,
      RightIdealCat.lMor_toFun_coe]
    rw [mul_assoc, I₀.isIdempotentElem_gen.mul_eq_right_of_greenRLE
      (mem_rightPrincipalIdeal_iff.mp y.property)]
  have hval : RightIdealCat.homVal I₀.isIdempotentElem_gen J₀.isIdempotentElem_gen
      (eqToHom I₀.mkObj_gen ≫ RightIdealCat.lMor he hf u hu ≫ eqToHom J₀.mkObj_gen.symm) =
      u * I₀.gen := by
    rw [hid, RightIdealCat.homVal_lMor]
  change (RightIdealCat.homVal I₀.isIdempotentElem_gen J₀.isIdempotentElem_gen _ * x.val) = _
  rw [hval, mul_assoc]
  have hgenI : GreenR (NormalDual.mkObj I₀.isIdempotentElem_gen).gen I₀.gen :=
    (NormalDual.mkObj_eq_mkObj_iff (NormalDual.mkObj I₀.isIdempotentElem_gen).isIdempotentElem_gen
      I₀.isIdempotentElem_gen).mp (NormalDual.mkObj_gen _)
  have hxI : I₀.gen * x.val = x.val := I₀.isIdempotentElem_gen.mul_eq_right_of_greenRLE
    (((NormalDual.mem_carrier_iff _).mp x.property).1.trans hgenI.1)
  rw [hxI]

/-- Action of `gammaFunctor S` on a morphism $l(e, u, f)$: left multiplication by $r^u$. -/
public theorem gammaFunctor_map_lMor {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (u : S) (hu : f * u * e = u) (c : LeftIdealCat S)
    (x : ((gammaFunctor S).obj (RightIdealCat.mkObj he)).carrier c) :
    (((gammaFunctor S).map (RightIdealCat.lMor he hf u hu)).app c x).val =
      principalCone u * x.val := by
  have hobj_e := RightIdealCat.mapFunctor_obj_mkObj (principalConeHom (S := S)) he
  have hobj_f := RightIdealCat.mapFunctor_obj_mkObj (principalConeHom (S := S)) hf
  have hmap := RightIdealCat.mapFunctor_map_lMor (principalConeHom (S := S)) he hf u hu
  let I₀ := RightIdealCat.mkObj (he.map (principalConeHom (S := S)))
  let J₀ := RightIdealCat.mkObj (hf.map (principalConeHom (S := S)))
  let hu' : principalCone f * principalCone u * principalCone e = principalCone u := by
    rw [← principalConeHom_apply e, ← principalConeHom_apply f, ← principalConeHom_apply u,
      ← map_mul, ← map_mul, hu]
  let l₀ : I₀ ⟶ J₀ := RightIdealCat.lMor (he.map (principalConeHom (S := S)))
    (hf.map (principalConeHom (S := S))) (principalCone u) hu'
  let Φ := (normalDualRightIdealCatNormalCatIso (LeftIdealCat S)).inverse
  have heq : ((gammaFunctor S).map (RightIdealCat.lMor he hf u hu) :
      Φ.obj ((RightIdealCat.mapFunctor (principalConeHom (S := S))).obj (RightIdealCat.mkObj he)) ⟶
        Φ.obj ((RightIdealCat.mapFunctor (principalConeHom (S := S))).obj
          (RightIdealCat.mkObj hf))) =
      eqToHom (congrArg Φ.obj hobj_e) ≫ Φ.map l₀ ≫ eqToHom (congrArg Φ.obj hobj_f).symm := by
    change Φ.map ((RightIdealCat.mapFunctor (principalConeHom (S := S))).map
      (RightIdealCat.lMor he hf u hu)) = _
    rw [hmap, Functor.map_comp, Functor.map_comp, functor_map_eqToHom'', functor_map_eqToHom'']
    rfl
  change (((((gammaFunctor S).map (RightIdealCat.lMor he hf u hu)) :
      (gammaFunctor S).obj (RightIdealCat.mkObj he) ⟶
        (gammaFunctor S).obj (RightIdealCat.mkObj hf)).app c) x).val = principalCone u * x.val
  rw [heq]
  erw [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe
    (congrArg Φ.obj hobj_e) (congrArg Φ.obj hobj_f).symm]
  have hx2 : x.val ∈ (Φ.obj I₀).carrier c := by
    have hx0 : x.val ∈ (Φ.obj ((RightIdealCat.mapFunctor (principalConeHom (S := S))).obj
        (RightIdealCat.mkObj he))).carrier c := x.property
    rwa [hobj_e] at hx0
  exact normalDual_inverse_map_eq_mul (he.map (principalConeHom (S := S)))
    (hf.map (principalConeHom (S := S))) (principalCone u) hu' c ⟨x.val, hx2⟩

end GammaFunctor

/-! ### 2. Dual Cross-Connection Functor $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$ -/

section DeltaFunctor

variable (S : Type u) [Semigroup S] [IsRegularSemigroup S]

/-- Nambooripad's cross-connection functor $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$,
defined as the composite
$\mathbb{L}(S) \xrightarrow{\mathbb{L}(\bar{\lambda})}
\mathbb{L}(\widehat{\mathbb{R}(S)}^{\mathrm{op}})
\xrightarrow{\sim} \mathbb{R}(\widehat{\mathbb{R}(S)})
\xrightarrow{\sim} N^*\mathbb{R}(S)$. -/
@[expose]
public noncomputable def deltaFunctor : LeftIdealCat S ⥤ NormalDual (RightIdealCat S) :=
  LeftIdealCat.mapFunctor (principalRightConeHom (S := S)) ⋙
    (leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor ⋙
    (normalDualRightIdealCatNormalCatIso (RightIdealCat S)).inverse

/-- Inclusion preservation for `deltaFunctor S`. -/
@[expose]
public noncomputable instance instIsInclusionPreservingDeltaFunctor :
    IsInclusionPreserving (deltaFunctor S) := by
  dsimp only [deltaFunctor]
  infer_instance

/-- Object action of `deltaFunctor S` on `LeftIdealCat.mkObj he`:
$\Delta(S e) = H(\lambda^e; -)$. -/
@[simp]
public theorem deltaFunctor_obj_mkObj {e : S} (he : IsIdempotentElem e) :
    (deltaFunctor S).obj (LeftIdealCat.mkObj he) =
      NormalDual.mkObj (isIdempotentElem_principalRightCone he) := by
  change (normalDualRightIdealCatNormalCatIso (RightIdealCat S)).inverse.obj
    ((leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.obj
      ((LeftIdealCat.mapFunctor (principalRightConeHom (S := S))).obj
        (LeftIdealCat.mkObj he))) = _
  rw [LeftIdealCat.mapFunctor_obj_mkObj,
    leftIdealCatOp_functor_obj_principalRightCone (S := S) he,
    normalDualRightIdealCatNormalCatIso_inverse_obj_mkObj]

/-- Object action of `deltaFunctor S` on `LeftIdealCat.idealObj a`:
$\Delta(S a) = H(\lambda^e; -)$ whenever $a \mathrel{\mathcal{L}} e$ with $e^2 = e$. -/
public theorem deltaFunctor_obj_idealObj_of_greenL {a e : S} (he : IsIdempotentElem e)
    (hL : GreenL a e) :
    (deltaFunctor S).obj (LeftIdealCat.idealObj a) =
      NormalDual.mkObj (isIdempotentElem_principalRightCone he) := by
  rw [LeftIdealCat.idealObj_eq_mkObj_of_greenL he hL, deltaFunctor_obj_mkObj]

/-- Action of `deltaFunctor S` on a morphism $r(e, u, f)$: left multiplication by $\lambda^u$. -/
public theorem deltaFunctor_map_rMor {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (u : S) (hu : e * u * f = u) (c : RightIdealCat S)
    (x : ((deltaFunctor S).obj (LeftIdealCat.mkObj he)).carrier c) :
    (((deltaFunctor S).map (LeftIdealCat.rMor he hf u hu)).app c x).val =
      principalRightCone u * x.val := by
  have hobj_e := LeftIdealCat.mapFunctor_obj_mkObj (principalRightConeHom (S := S)) he
  have hobj_f := LeftIdealCat.mapFunctor_obj_mkObj (principalRightConeHom (S := S)) hf
  have hmap := LeftIdealCat.mapFunctor_map_rMor (principalRightConeHom (S := S)) he hf u hu
  let pe := he.map (principalRightConeHom (S := S))
  let pf := hf.map (principalRightConeHom (S := S))
  let hu' : principalRightConeHom e * principalRightConeHom u * principalRightConeHom f =
      principalRightConeHom u := by
    rw [← map_mul, ← map_mul, hu]
  let m₁ : LeftIdealCat.mkObj pe ⟶ LeftIdealCat.mkObj pf :=
    LeftIdealCat.rMor pe pf (principalRightConeHom u) hu'
  let K : LeftIdealCat (Cone (RightIdealCat S))ᵐᵒᵖ ⥤ NormalDual (RightIdealCat S) :=
    (leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor ⋙
      (normalDualRightIdealCatNormalCatIso (RightIdealCat S)).inverse
  have heq₁ : ((deltaFunctor S).map (LeftIdealCat.rMor he hf u hu) :
      K.obj ((LeftIdealCat.mapFunctor (principalRightConeHom (S := S))).obj
        (LeftIdealCat.mkObj he)) ⟶
      K.obj ((LeftIdealCat.mapFunctor (principalRightConeHom (S := S))).obj
        (LeftIdealCat.mkObj hf))) =
      eqToHom (congrArg K.obj hobj_e) ≫ K.map m₁ ≫ eqToHom (congrArg K.obj hobj_f).symm := by
    change K.map ((LeftIdealCat.mapFunctor (principalRightConeHom (S := S))).map
      (LeftIdealCat.rMor he hf u hu)) = _
    rw [hmap, Functor.map_comp, Functor.map_comp, functor_map_eqToHom'', functor_map_eqToHom'']
  change ((((deltaFunctor S).map (LeftIdealCat.rMor he hf u hu) :
      (deltaFunctor S).obj (LeftIdealCat.mkObj he) ⟶
        (deltaFunctor S).obj (LeftIdealCat.mkObj hf)).app c) x).val =
      principalRightCone u * x.val
  rw [heq₁]
  erw [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe
    (congrArg K.obj hobj_e) (congrArg K.obj hobj_f).symm]
  let I₀ := RightIdealCat.mkObj (isIdempotentElem_principalRightCone (S := S) he)
  let J₀ := RightIdealCat.mkObj (isIdempotentElem_principalRightCone (S := S) hf)
  have hIso_e : (leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.obj
      (LeftIdealCat.mkObj pe) = I₀ :=
    leftIdealCatOp_functor_obj_principalRightCone (S := S) he
  have hIso_f : (leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.obj
      (LeftIdealCat.mkObj pf) = J₀ :=
    leftIdealCatOp_functor_obj_principalRightCone (S := S) hf
  have huf_cone : principalRightCone f * principalRightCone u * principalRightCone e =
      principalRightCone u := by
    rw [← principalRightCone_mul u f, ← principalRightCone_mul e (u * f), ← mul_assoc, hu]
  let m₂ : I₀ ⟶ J₀ := RightIdealCat.lMor (isIdempotentElem_principalRightCone he)
    (isIdempotentElem_principalRightCone hf) (principalRightCone u) huf_cone
  have hm₂ : (leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.map m₁ =
      eqToHom hIso_e ≫ m₂ ≫ eqToHom hIso_f.symm := by
    apply RightIdealCat.Hom.ext_val
    intro y
    simp only [RightIdealCat.comp_toFun, RightIdealCat.eqToHom_toFun_coe, m₂,
      RightIdealCat.lMor_toFun_coe]
    have hL : (((leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.map
        m₁).toFun y).val =
        (m₁.toFun ⟨MulOpposite.op y.val, y.property⟩).val.unop := rfl
    rw [hL, LeftIdealCat.rMor_toFun_coe]
    change (MulOpposite.op y.val * MulOpposite.op (principalRightCone u)).unop =
      principalRightCone u * y.val
    rw [← MulOpposite.op_mul, MulOpposite.unop_op]
  let Ψ := (normalDualRightIdealCatNormalCatIso (RightIdealCat S)).inverse
  have heq₂ : K.map m₁ =
      eqToHom (congrArg Ψ.obj hIso_e) ≫ Ψ.map m₂ ≫ eqToHom (congrArg Ψ.obj hIso_f).symm := by
    change Ψ.map ((leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.map m₁) = _
    rw [hm₂, Functor.map_comp, Functor.map_comp, functor_map_eqToHom'', functor_map_eqToHom'']
  rw [heq₂]
  erw [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe
    (congrArg Ψ.obj hIso_e) (congrArg Ψ.obj hIso_f).symm]
  have hx2 : x.val ∈ (Ψ.obj I₀).carrier c := by
    have hx0 : x.val ∈ (Ψ.obj ((leftIdealCatOpNormalCatIsoRight (Cone
        (RightIdealCat S))).functor.obj
        ((LeftIdealCat.mapFunctor (principalRightConeHom (S := S))).obj
          (LeftIdealCat.mkObj he)))).carrier c := x.property
    rw [hobj_e] at hx0
    change x.val ∈ (Ψ.obj ((leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).functor.obj
        (LeftIdealCat.mkObj pe))).carrier c at hx0
    rwa [hIso_e] at hx0
  exact normalDual_inverse_map_eq_mul (isIdempotentElem_principalRightCone he)
    (isIdempotentElem_principalRightCone hf) (principalRightCone u) huf_cone c ⟨x.val, hx2⟩

end DeltaFunctor

/-! ### 3. Cross-Connection Isomorphism Criterion -/

section CrossConnectionIso

variable (S : Type u) [Semigroup S] [IsRegularSemigroup S]

/-- When $\bar{\rho} : S \to_{\mathrm{n}*} \widehat{\mathbb{L}(S)}$ is bijective,
`gammaFunctor S` is the forward functor of a normal-category isomorphism
$\mathbb{R}(S) \cong N^*\mathbb{L}(S)$. -/
@[expose]
public noncomputable def gammaNormalCatIsoOfBijective
    (hbij : Function.Bijective (principalConeHom (S := S))) :
    NormalCatIso (RightIdealCat S) (NormalDual (LeftIdealCat S)) :=
  (RightIdealCat.mapNormalCatIso (MulEquiv.ofBijective (principalConeHom (S := S)) hbij)).trans
    (normalDualRightIdealCatNormalCatIso (LeftIdealCat S)).symm

@[simp]
public theorem gammaNormalCatIsoOfBijective_functor
    (hbij : Function.Bijective (principalConeHom (S := S))) :
    (gammaNormalCatIsoOfBijective S hbij).functor = gammaFunctor S := rfl

/-- When $\bar{\lambda} : S \to_{\mathrm{n}*} \widehat{\mathbb{R}(S)}^{\mathrm{op}}$ is
bijective, `deltaFunctor S` is the forward functor of a normal-category isomorphism
$\mathbb{L}(S) \cong N^*\mathbb{R}(S)$. -/
@[expose]
public noncomputable def deltaNormalCatIsoOfBijective
    (hbij : Function.Bijective (principalRightConeHom (S := S))) :
    NormalCatIso (LeftIdealCat S) (NormalDual (RightIdealCat S)) :=
  (LeftIdealCat.mapNormalCatIso
    (MulEquiv.ofBijective (principalRightConeHom (S := S)) hbij)).trans
    ((leftIdealCatOpNormalCatIsoRight (Cone (RightIdealCat S))).trans
      (normalDualRightIdealCatNormalCatIso (RightIdealCat S)).symm)

@[simp]
public theorem deltaNormalCatIsoOfBijective_functor
    (hbij : Function.Bijective (principalRightConeHom (S := S))) :
    (deltaNormalCatIsoOfBijective S hbij).functor = deltaFunctor S := rfl

end CrossConnectionIso

/-! ### 4. Concrete Examples and Non-Examples -/

section Examples

/-- On `Equiv.Perm (Fin 3)` (a non-commutative regular monoid), both $\bar{\rho}$ and
$\bar{\lambda}$ are bijective, yielding nontrivial normal-category isomorphisms via $\Gamma$ and
$\Delta$. -/
public theorem crossConnection_perm_fin3_witness :
    Function.Bijective (principalConeHom (S := Equiv.Perm (Fin 3))) ∧
      Function.Bijective (principalRightConeHom (S := Equiv.Perm (Fin 3))) ∧
      Nonempty (NormalCatIso (RightIdealCat (Equiv.Perm (Fin 3)))
        (NormalDual (LeftIdealCat (Equiv.Perm (Fin 3))))) ∧
      Nonempty (NormalCatIso (LeftIdealCat (Equiv.Perm (Fin 3)))
        (NormalDual (RightIdealCat (Equiv.Perm (Fin 3))))) ∧
      Nontrivial (Equiv.Perm (Fin 3)) :=
  ⟨(principalConeMulEquiv (Equiv.Perm (Fin 3))).bijective,
   (principalRightConeMulEquiv (Equiv.Perm (Fin 3))).bijective,
   ⟨gammaNormalCatIsoOfBijective _ (principalConeMulEquiv _).bijective⟩,
   ⟨deltaNormalCatIsoOfBijective _ (principalRightConeMulEquiv _).bijective⟩,
   inferInstance⟩

/-- On `LeftZeroSemigroup Bool`, the principal cone homomorphism $\bar{\rho}$ is not bijective
(its injectivity fails because `LeftZeroSemigroup Bool` is not left reductive). -/
public theorem not_bijective_principalConeHom_leftZeroSemigroup_bool :
    ¬ Function.Bijective (principalConeHom (S := LeftZeroSemigroup Bool)) :=
  fun hbij ↦ not_injective_principalConeHom_leftZeroSemigroup_bool hbij.1

end Examples

end Semigroup
