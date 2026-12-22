module

public import PaperLib.Algebra.MonoidalHomHopf.CovariantBimodule
public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule
public import PaperLib.Algebra.MonoidalHomHopf.Hopf

/-!
# Right-Right Hom-Yetter–Drinfeld Compatibility on Left Coinvariants

Proof that the submodule of left coinvariants `leftCoinvariants R H M` of a bicovariant
`(H, γ)`-Hom-bimodule `M` over a monoidal Hom-Hopf algebra `(H, γ, S)` satisfies the right-right
Hom-Yetter–Drinfeld compatibility condition with respect to the induced right `H`-Hom-action
and induced right `H`-Hom-coaction.

## Main declarations

- `MonoidalHom.yetterDrinfeld_leftCoinvariants`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

private def ydM (R H M : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M] (z w₁ : H) : M →ₗ[R] M where
  toFun m :=
    hsmulLeft R (twist (R := R) (antipode (R := R) z)) (hsmulRight R (twistInv (R := R) m) w₁)
  map_add' _ _ := by simp [add_hsmulRight, hsmulLeft_add]
  map_smul' _ _ := by simp [smul_hsmulRight, hsmulLeft_smul]

private lemma ydM_apply {R H M : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M] (z w₁ : H) (m : M) :
    ydM R H M z w₁ m =
      hsmulLeft R (twist (R := R) (antipode (R := R) z))
        (hsmulRight R (twistInv (R := R) m) w₁) := rfl

private def ydH (R H : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] (k w₂ : H) : H →ₗ[R] H where
  toFun u₁ := hmul R (twist (R := R) k) (hmul R u₁ (twist (R := R) w₂))
  map_add' _ _ := by simp [add_hmul, hmul_add]
  map_smul' _ _ := by simp [smul_hmul, hmul_smul]

private lemma ydH_apply {R H : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] (k w₂ u₁ : H) :
    ydH R H k w₂ u₁ = hmul R (twist (R := R) k) (hmul R u₁ (twist (R := R) w₂)) := rfl

private def ydRightArg (R H M : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M] (k z : H) :
    H ⊗[R] H →ₗ[R] (M ⊗[R] H) →ₗ[R] M ⊗[R] H :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun (w₁ w₂ : H) ↦ TensorProduct.map (ydM R H M z w₁) (ydH R H k w₂))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydM_apply, hsmulRight_add, hsmulLeft_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydM_apply, hsmulRight_smul, hsmulLeft_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydH_apply, hmul_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydH_apply, hmul_smul, TensorProduct.tmul_smul])

private def ydOp (R H M : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M] :
    H ⊗[R] H →ₗ[R] H ⊗[R] H →ₗ[R] (M ⊗[R] H) →ₗ[R] M ⊗[R] H :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun (k z : H) ↦ ydRightArg R H M k z)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydRightArg, ydH_apply, add_hmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydRightArg, ydH_apply, smul_hmul, TensorProduct.tmul_smul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydRightArg, ydM_apply, add_hsmulLeft, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [ydRightArg, ydM_apply, smul_hsmulLeft, TensorProduct.smul_tmul'])

private def ydOpComul (R H M : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M] :
    (H ⊗[R] H) ⊗[R] H →ₗ[R] (M ⊗[R] H) →ₗ[R] M ⊗[R] H :=
  (TensorProduct.lift (ydOp R H M)).comp (TensorProduct.map .id (comul (R := R)))

private lemma ydOpComul_tmul {R H M : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M]
    (k z w : H) (x : M ⊗[R] H) :
    ydOpComul R H M ((k ⊗ₜ[R] z) ⊗ₜ[R] w) x =
      ydOp R H M (k ⊗ₜ[R] z) (comul (R := R) w) x := rfl

private lemma ydOp_tmul {R H M : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R H H M]
    (k z w₁ w₂ : H) (m₀ : M) (u₁ : H) :
    ydOp R H M (k ⊗ₜ[R] z) (w₁ ⊗ₜ[R] w₂) (m₀ ⊗ₜ[R] u₁) =
      hsmulLeft R (twist (R := R) (antipode (R := R) z))
          (hsmulRight R (twistInv (R := R) m₀) w₁) ⊗ₜ[R]
        hmul R (twist (R := R) k) (hmul R u₁ (twist (R := R) w₂)) := rfl

private def tensorLeftComm (R A B C : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] :
    A ⊗[R] (B ⊗[R] C) ≃ₗ[R] B ⊗[R] (A ⊗[R] C) :=
  (TensorProduct.assoc R A B C).symm.trans
    ((TensorProduct.congr (TensorProduct.comm R A B) (.refl R C)).trans
      (TensorProduct.assoc R B A C))

@[simp] private lemma tensorLeftComm_tmul {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (a : A) (b : B) (c : C) :
    tensorLeftComm R A B C (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = b ⊗ₜ[R] (a ⊗ₜ[R] c) := rfl

private def ydCoalgLHS (R H : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomCoalgebra R H] :
    H →ₗ[R] ((H ⊗[R] H) ⊗[R] H) ⊗[R] H :=
  (TensorProduct.map (TensorProduct.assoc R H H H).symm.toLinearMap .id).comp
    ((TensorProduct.assoc R H (H ⊗[R] H) H).symm.toLinearMap.comp
      ((TensorProduct.map .id (TensorProduct.map (comul (R := R)) .id)).comp
        ((TensorProduct.map
          ((twistInv (R := R) (M := H)).toLinearMap.comp
            (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R))).comp
          (comul (R := R)))))

private def ydCoalgRHS (R H : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomCoalgebra R H] :
    H →ₗ[R] ((H ⊗[R] H) ⊗[R] H) ⊗[R] H :=
  (TensorProduct.map
      (TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := H)).toLinearMap) .id).comp
    ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := H)).toLinearMap).comp
      (comul (R := R)))

private lemma ydCoalgLHS_eq_rhs {R H : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomCoalgebra R H] (c : H) :
    ydCoalgLHS R H c = ydCoalgRHS R H c := by
  have h1 := congrArg
    ((TensorProduct.map (TensorProduct.assoc R H H H).symm.toLinearMap .id).comp
      ((TensorProduct.assoc R H (H ⊗[R] H) H).symm.toLinearMap.comp
        (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
          (TensorProduct.map (comul (R := R)) .id))))
    (hom_coassoc_apply (R := R) (C := H) c)
  have hL :
      (TensorProduct.map (TensorProduct.assoc R H H H).symm.toLinearMap .id)
        ((TensorProduct.assoc R H (H ⊗[R] H) H).symm
          ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
              (TensorProduct.map (comul (R := R)) .id))
            ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R)))
              (comul (R := R) c)))) = ydCoalgLHS R H c := by
    simp only [ydCoalgLHS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      induction comul (R := R) c₂ using TensorProduct.inductionOn with
      | tmul c₂₁ c₂₂ => rfl
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hR1 :
      (TensorProduct.map (TensorProduct.assoc R H H H).symm.toLinearMap .id)
        ((TensorProduct.assoc R H (H ⊗[R] H) H).symm
          ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
              (TensorProduct.map (comul (R := R)) .id))
            ((TensorProduct.assoc R H H H)
              ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := H)).toLinearMap)
                (comul (R := R) c))))) =
      (TensorProduct.map
          ((TensorProduct.assoc R H H H).symm.toLinearMap.comp
            (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R))))
          (twistInv (R := R) (M := H)).toLinearMap)
        ((TensorProduct.map (comul (R := R)) .id) (comul (R := R) c)) := by
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.id_apply]
      induction comul (R := R) c₁ using TensorProduct.inductionOn with
      | tmul c₁₁ c₁₂ => rfl
      | add _ _ hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hR2 :
      (TensorProduct.map
          ((TensorProduct.assoc R H H H).symm.toLinearMap.comp
            (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R))))
          (twistInv (R := R) (M := H)).toLinearMap)
        ((TensorProduct.map (comul (R := R)) .id) (comul (R := R) c)) =
      ydCoalgRHS R H c := by
    simp only [ydCoalgRHS, LinearMap.comp_apply]
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply]
      rw [← LinearMap.comp_apply (g := comul (R := R)), hom_coassoc_apply (R := R) (C := H) c₁]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
  rw [hL, hR1, hR2] at h1
  exact h1

private def ydCollapseMap (R H : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] :
    ((H ⊗[R] H) ⊗[R] H) ⊗[R] H →ₗ[R] (H ⊗[R] H) ⊗[R] H :=
  TensorProduct.map
    (TensorProduct.map
      ((mul (R := R)).comp (TensorProduct.map .id (antipode (R := R)))) .id)
    .id

private lemma conv_id_antipode_apply {R H : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] (h : H) :
    (mul (R := R)) ((TensorProduct.map .id (antipode (R := R))) (comul (R := R) h)) =
      counit (R := R) h • one (R := R) := by
  simpa only [convMul_apply, convOne_apply] using
    DFunLike.congr_fun (convMul_id_antipode (R := R) (H := H)) h

private lemma ydCollapseMap_ydCoalgLHS {R H : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H] (c : H) :
    ydCollapseMap R H (ydCoalgLHS R H c) =
      (TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
        ((TensorProduct.map ((twistInv (R := R) (M := H)).toLinearMap.comp
            (twistInv (R := R) (M := H)).toLinearMap) (twistInv (R := R) (M := H)).toLinearMap)
          (comul (R := R) c)) := by
  rw [ydCoalgLHS_eq_rhs]
  simp only [ydCollapseMap, ydCoalgRHS, LinearMap.comp_apply]
  induction comul (R := R) c using TensorProduct.inductionOn with
  | tmul c₁ c₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
    have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) c₁
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hl
    have hstep :
        (TensorProduct.map
            ((mul (R := R)).comp (TensorProduct.map .id (antipode (R := R)))) .id)
          ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) c₁)) =
        one (R := R) ⊗ₜ[R] twistInv (R := R) (twistInv (R := R) c₁) := by
      rw [← hl]
      induction comul (R := R) c₁ using TensorProduct.inductionOn with
      | tmul c₁₁ c₁₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          LinearEquiv.coe_toLinearMap, conv_id_antipode_apply, TensorProduct.lid_tmul, map_smul,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      | add _ _ hx hy =>
        simp only [map_add, TensorProduct.tmul_add, hx, hy]
    rw [hstep]
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]

section YetterDrinfeld

variable {R H M : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [BicovariantBimodule R H M]

private lemma projLeftVal_coe_hsmulRight (u : leftCoinvariants R H M) (g : H) :
    ((hsmulRight R u g : leftCoinvariants R H M) : M) =
      (hlact (R := R))
        ((TensorProduct.map ((twist (R := R)).toLinearMap.comp (antipode (R := R)))
          ((hract (R := R)).comp (TensorProduct.mk R M H (twistInv (R := R) (u : M)))))
          (comul (R := R) g)) := by
  rw [coe_hsmulRight_leftCoinvariants, projLeftVal_def, coactLeft_hsmulRight,
    (mem_leftCoinvariants (u : M)).mp u.property]
  induction comul (R := R) g using TensorProduct.inductionOn with
  | tmul g₁ g₂ =>
    simp [hsmulRight_tmul, hsmulRight_self, antipode_twist_apply]
  | add _ _ hx hy =>
    simp only [hsmulRight_add, map_add, hx, hy]

private lemma ydOpComul_ydCollapseMap_ydCoalgLHS (u : leftCoinvariants R H M) (c : H) :
    ydOpComul R H M (ydCollapseMap R H (ydCoalgLHS R H c))
        (coactRight (R := R) (C := H) (u : M)) =
      (TensorProduct.map .id (mul (R := R)))
        ((tensorLeftComm R H M H)
          ((TensorProduct.map .id
              ((coactRight (R := R) (C := H)).comp
                ((leftCoinvariants R H M).subtype.comp
                  ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H M) H u)))))
            (comul (R := R) c))) := by
  simp only [ydCollapseMap, ydCoalgLHS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  induction comul (R := R) c using TensorProduct.inductionOn with
  | tmul c₁ c₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.id_apply, TensorProduct.mk_apply, hract_tmul, Submodule.subtype_apply]
    rw [projLeftVal_coe_hsmulRight]
    induction comul (R := R) c₂ using TensorProduct.inductionOn with
    | tmul c₂₁ c₂₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.id_apply, TensorProduct.mk_apply, hract_tmul, hlact_tmul,
        coactRight_hsmulLeft, coactRight_hsmulRight, coactRight_twistInv_apply,
        (isHomMap_comul (R := R) (C := H)).map_twist, comul_antipode]
      induction comul (R := R) c₂₁ using TensorProduct.inductionOn with
      | tmul c₂₁₁ c₂₁₂ =>
        simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
          LinearEquiv.coe_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply,
          TensorProduct.comm_tmul, twist_tmul, ydOpComul_tmul]
        induction comul (R := R) c₂₂ using TensorProduct.inductionOn with
        | tmul c₂₂₁ c₂₂₂ =>
          induction coactRight (R := R) (C := H) (u : M) using TensorProduct.inductionOn with
          | tmul u₀ u₁ =>
            simp only [ydOp_tmul, twistInv_tmul, hsmulRight_tmul, hsmulRight_self,
              hsmulLeft_tmul, hsmulLeft_self, TensorProduct.map_tmul, LinearMap.id_apply,
              tensorLeftComm_tmul, ← hmul_def]
            rw [← hmul_twist, twist_twistInv]
            refine congrArg (_ ⊗ₜ[R] ·) ?_
            rw [hom_assoc_left, twist_twistInv, ← hmul_twistInv, twistInv_twist]
          | add _ _ hx hy =>
            simp only [map_add, add_hsmulRight, hsmulLeft_add, TensorProduct.tmul_add, hx, hy]
        | add _ _ hx hy =>
          simp only [map_add, LinearMap.add_apply, hsmulRight_add, hsmulLeft_add,
            TensorProduct.tmul_add, hx, hy]
      | add _ _ hx hy =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.add_apply,
          add_hsmulLeft, hx, hy]
    | add _ _ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy]
  | add _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma ydOpComul_collapsed_rhs (u : leftCoinvariants R H M) (c : H) :
    ydOpComul R H M
        ((TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
          ((TensorProduct.map ((twistInv (R := R) (M := H)).toLinearMap.comp
              (twistInv (R := R) (M := H)).toLinearMap) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) c)))
        (coactRight (R := R) (C := H) (u : M)) =
      (TensorProduct.map (leftCoinvariants R H M).subtype .id)
        ((TensorProduct.map (hract (R := R)) (mul (R := R)))
          ((TensorProduct.tensorTensorTensorComm R (leftCoinvariants R H M) H H H)
            ((TensorProduct.map .id (twist (R := R) (M := H)).toLinearMap)
                (coactRightCoinvariants R H M u) ⊗ₜ[R]
              (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap .id)
                (comul (R := R) c)))) := by
  have h1 := congrArg
    (TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
    (hom_coassoc_apply (R := R) (C := H) (twistInv (R := R) c))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
  have htwC : comul (R := R) (twistInv (R := R) c) =
      (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
        (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) c) :=
    (isHomMap_comul (R := R) (C := H)).map_twistInv c
  have hL :
      (TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
        ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R)))
          (comul (R := R) (twistInv (R := R) c))) =
      (TensorProduct.map .id (comul (R := R)))
        ((TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
          ((TensorProduct.map ((twistInv (R := R) (M := H)).toLinearMap.comp
              (twistInv (R := R) (M := H)).toLinearMap) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) c))) := by
    rw [htwC]
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ c₂ => rfl
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hR :
      (TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
        ((TensorProduct.assoc R H H H)
          ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) (twistInv (R := R) c)))) =
      (TensorProduct.map (TensorProduct.mk R H H (one (R := R))) .id)
        ((TensorProduct.assoc R H H H)
          ((TensorProduct.map
              ((comul (R := R)).comp (twistInv (R := R) (M := H)).toLinearMap)
              ((twistInv (R := R) (M := H)).toLinearMap.comp
                (twistInv (R := R) (M := H)).toLinearMap))
            (comul (R := R) c))) := by
    rw [htwC]
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [hL, hR] at h1
  have h2 := congrArg
    (fun x ↦ TensorProduct.lift (ydOp R H M) x (coactRight (R := R) (C := H) (u : M))) h1
  simp only [ydOpComul, LinearMap.comp_apply]
  change TensorProduct.lift (ydOp R H M) _ (coactRight (R := R) (C := H) (u : M)) = _
  rw [h2]
  have hu := map_subtype_coactRightCoinvariants (u := u)
  rw [← hu]
  induction coactRightCoinvariants R H M u using TensorProduct.inductionOn with
  | tmul u₀ u₁ =>
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.comp_apply, TensorProduct.tensorTensorTensorComm_tmul, hract_tmul, ← hmul_def,
        Submodule.subtype_apply, projLeftVal_coe_hsmulRight]
      have htwC₁ : comul (R := R) (twistInv (R := R) c₁) =
          (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
            (twistInv (R := R) (M := H)).toLinearMap) (comul (R := R) c₁) :=
        (isHomMap_comul (R := R) (C := H)).map_twistInv c₁
      rw [htwC₁]
      induction comul (R := R) c₁ using TensorProduct.inductionOn with
      | tmul c₁₁ c₁₂ =>
        simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, TensorProduct.mk_apply,
          LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lift.tmul, ydOp_tmul,
          LinearMap.comp_apply, antipode_twistInv_apply, twist_twistInv, twist_one, one_hmul,
          hract_tmul, hlact_tmul]
        rw [← hmul_twist, twist_twistInv]
      | add _ _ hx hy =>
        simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy]
  | add _ _ hx hy =>
    simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- Right-right Hom-Yetter–Drinfeld compatibility on `leftCoinvariants R H M`:
`∑ (u ◁ c₂)_{(0)} ⊗ (c₁ * (u ◁ c₂)_{(1)}) = ∑ (u_{(0)} ◁ twistInv c₁) ⊗ (twist u_{(1)} * c₂)`. -/
theorem yetterDrinfeld_leftCoinvariants (u : leftCoinvariants R H M) (c : H) :
    (TensorProduct.map .id (mul (R := R)))
        (((TensorProduct.assoc R H (leftCoinvariants R H M) H).symm.trans
            ((TensorProduct.congr (TensorProduct.comm R H (leftCoinvariants R H M))
                (.refl R H)).trans
              (TensorProduct.assoc R (leftCoinvariants R H M) H H)))
          ((TensorProduct.map .id
              ((coactRightCoinvariants R H M).comp
                ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H M) H u))))
            (comul (R := R) c))) =
      (TensorProduct.map (hract (R := R)) (mul (R := R)))
        ((TensorProduct.tensorTensorTensorComm R (leftCoinvariants R H M) H H H)
          ((TensorProduct.map .id (twist (R := R) (M := H)).toLinearMap)
              (coactRightCoinvariants R H M u) ⊗ₜ[R]
            (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap .id)
              (comul (R := R) c))) := by
  have hinj : Function.Injective
      (TensorProduct.map (leftCoinvariants R H M).subtype (.id : H →ₗ[R] H)) :=
    Function.LeftInverse.injective
      (g := TensorProduct.map (projLeft R H M) (.id : H →ₗ[R] H))
      fun x ↦ DFunLike.congr_fun
        (show (TensorProduct.map (projLeft R H M) (.id : H →ₗ[R] H)).comp
            (TensorProduct.map (leftCoinvariants R H M).subtype (.id : H →ₗ[R] H)) =
            LinearMap.id by
          rw [← TensorProduct.map_comp, LinearMap.id_comp]
          convert TensorProduct.map_id
          exact LinearMap.ext fun v ↦ projLeft_coe v) x
  apply hinj
  have hL_inj :
      (TensorProduct.map (leftCoinvariants R H M).subtype (.id : H →ₗ[R] H))
        ((TensorProduct.map .id (mul (R := R)))
          ((tensorLeftComm R H (leftCoinvariants R H M) H)
            ((TensorProduct.map .id
                ((coactRightCoinvariants R H M).comp
                  ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H M) H u))))
              (comul (R := R) c)))) =
      (TensorProduct.map .id (mul (R := R)))
        ((tensorLeftComm R H M H)
          ((TensorProduct.map .id
              ((coactRight (R := R) (C := H)).comp
                ((leftCoinvariants R H M).subtype.comp
                  ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H M) H u)))))
            (comul (R := R) c))) := by
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, hract_tmul, Submodule.subtype_apply]
      have hsub := map_subtype_coactRightCoinvariants (u := hsmulRight R u c₂)
      rw [← hsub]
      induction coactRightCoinvariants R H M (hsmulRight R u c₂)
          using TensorProduct.inductionOn with
      | tmul w₁ w₂ => rfl
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  change (TensorProduct.map (leftCoinvariants R H M).subtype (.id : H →ₗ[R] H))
      ((TensorProduct.map .id (mul (R := R)))
        ((tensorLeftComm R H (leftCoinvariants R H M) H) _)) = _
  rw [hL_inj, ← ydOpComul_ydCollapseMap_ydCoalgLHS, ydCollapseMap_ydCoalgLHS,
    ydOpComul_collapsed_rhs]

end YetterDrinfeld

end MonoidalHom
