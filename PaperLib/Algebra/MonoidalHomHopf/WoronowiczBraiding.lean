module

public import PaperLib.Algebra.MonoidalHomHopf.BalancedCovariantBimodule
public import PaperLib.Algebra.MonoidalHomHopf.BalancedTensor
public import PaperLib.Algebra.MonoidalHomHopf.CovariantBimodule
public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule
public import PaperLib.Algebra.MonoidalHomHopf.Hopf
import PaperLib.Algebra.MonoidalHomHopf.BicovariantYetterDrinfeld

/-!
# Woronowicz Braiding on Bicovariant Balanced Tensor Products

Construction and equivariance properties of the Woronowicz braiding
`σ_{M,N} : M ⊗_H N →ₗ[R] N ⊗_H M` for bicovariant `(H, γ)`-Hom-bimodules `M` and `N` over a
monoidal Hom-Hopf algebra `(H, γ, S)` over a commutative ring `R`:

1. **Braiding on left coinvariants**: `woronowiczBraidingCoinv` on
   `leftCoinvariants R H M ⊗[R] leftCoinvariants R H N` and its transport
   `woronowiczBraidingLeftCoinvariants` along `leftCoinvariantsBalancedTensorEquiv`.
2. **Woronowicz braiding on `M ⊗_H N`**: `woronowiczBraiding` and its explicit formulas on
   coinvariant pure tensors (`woronowiczBraiding_tmul_coinv`, `woronowiczBraiding_tmul`,
   `woronowiczBraiding_hsmulLeft_tmul`).
3. **Equivariance**: `(H, H)`-Hom-bilinearity (`isHomBilinear_woronowiczBraiding`), left
   `H`-Hom-colinearity (`isHomLeftColinear_woronowiczBraiding`), and right `H`-Hom-colinearity
   (`isHomRightColinear_woronowiczBraiding`).

## Main declarations

- `MonoidalHom.woronowiczBraidingCoinv`, `MonoidalHom.woronowiczBraidingLeftCoinvariants`,
  `MonoidalHom.woronowiczBraiding`.
- `MonoidalHom.woronowiczBraiding_tmul_coinv`, `MonoidalHom.woronowiczBraiding_tmul`,
  `MonoidalHom.woronowiczBraiding_hsmulLeft_tmul`.
- `MonoidalHom.isHomMap_woronowiczBraiding`, `MonoidalHom.isHomLeftLinear_woronowiczBraiding`,
  `MonoidalHom.isHomRightLinear_woronowiczBraiding`, `MonoidalHom.isHomBilinear_woronowiczBraiding`,
  `MonoidalHom.isHomLeftColinear_woronowiczBraiding`,
  `MonoidalHom.isHomRightColinear_woronowiczBraiding`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Woronowicz braiding on balanced tensor products -/

section WoronowiczBraiding

variable (R H M N : Type*) [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [BicovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [BicovariantBimodule R H N]

/-- Woronowicz braiding on the left coinvariants `M^{co} ⊗ N^{co} → N^{co} ⊗ M^{co}`,
given by `u ⊗ v ↦ twist v_{(0)} ⊗ (twistInv u ◁ v_{(1)})`. -/
def woronowiczBraidingCoinv :
    leftCoinvariants R H M ⊗[R] leftCoinvariants R H N →ₗ[R]
      leftCoinvariants R H N ⊗[R] leftCoinvariants R H M :=
  (TensorProduct.map (twist (R := R)).toLinearMap
      ((hract (R := R)).comp (TensorProduct.comm R H (leftCoinvariants R H M)).toLinearMap)).comp
    ((TensorProduct.assoc R (leftCoinvariants R H N) H (leftCoinvariants R H M)).toLinearMap.comp
      ((TensorProduct.map (coactRightCoinvariants R H N)
          (twistInv (R := R)).toLinearMap).comp
        (TensorProduct.comm R (leftCoinvariants R H M) (leftCoinvariants R H N)).toLinearMap))

@[simp] theorem woronowiczBraidingCoinv_tmul
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v) =
      (TensorProduct.map (twist (R := R)).toLinearMap
          ((hract (R := R)).comp
            ((TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)).comp
              LinearMap.id)))
        (coactRightCoinvariants R H N v) := by
  simp only [woronowiczBraidingCoinv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, TensorProduct.map_tmul]
  generalize coactRightCoinvariants R H N v = w
  induction w using TensorProduct.inductionOn with
  | tmul v₀ v₁ => rfl
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

theorem isHomMap_woronowiczBraidingCoinv :
    IsHomMap (woronowiczBraidingCoinv R H M N) := by
  rw [isHomMap_def]
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twist_tmul,
    woronowiczBraidingCoinv_tmul]
  have htw : coactRightCoinvariants R H N (twist (R := R) v) =
      (TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap)
        (coactRightCoinvariants R H N v) :=
    coactRight_twist_apply (R := R) (C := H) (M := leftCoinvariants R H N) v
  rw [htw, twistInv_twist]
  generalize coactRightCoinvariants R H N v = w
  induction w using TensorProduct.inductionOn with
  | tmul v₀ v₁ =>
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
      LinearMap.id_apply, TensorProduct.mk_apply, hract_tmul, twist_tmul]
    rw [← twist_twistInv (R := R) u, twist_hsmulRight, twist_twistInv]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Induced Woronowicz braiding on the left coinvariants of `BalancedTensor R H M N`. -/
def woronowiczBraidingLeftCoinvariants :
    leftCoinvariants R H (BalancedTensor R H M N) →ₗ[R]
      leftCoinvariants R H (BalancedTensor R H N M) :=
  (leftCoinvariantsBalancedTensorEquiv R H N M).symm.toLinearMap.comp
    ((woronowiczBraidingCoinv R H M N).comp
      (leftCoinvariantsBalancedTensorEquiv R H M N).toLinearMap)

@[simp] theorem woronowiczBraidingLeftCoinvariants_apply
    (c : leftCoinvariants R H (BalancedTensor R H M N)) :
    woronowiczBraidingLeftCoinvariants R H M N c =
      (leftCoinvariantsBalancedTensorEquiv R H N M).symm
        (woronowiczBraidingCoinv R H M N
          (leftCoinvariantsBalancedTensorEquiv R H M N c)) := by rfl

theorem isHomMap_woronowiczBraidingLeftCoinvariants :
    IsHomMap (woronowiczBraidingLeftCoinvariants R H M N) :=
  isHomMap_leftCoinvariantsBalancedTensorEquiv_symm.comp
    ((isHomMap_woronowiczBraidingCoinv R H M N).comp
      isHomMap_leftCoinvariantsBalancedTensorEquiv)

/-- The Woronowicz braiding `σ_{M,N} : M ⊗_H N →ₗ[R] N ⊗_H M` for bicovariant Hom-bimodules
over a monoidal Hom-Hopf algebra `(H, γ, S)`. -/
def woronowiczBraiding :
    BalancedTensor R H M N →ₗ[R] BalancedTensor R H N M :=
  (equivLeftCoinvariants R H (BalancedTensor R H N M)).toLinearMap.comp
    ((TensorProduct.map .id (woronowiczBraidingLeftCoinvariants R H M N)).comp
      (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm.toLinearMap)

theorem woronowiczBraiding_def :
    woronowiczBraiding R H M N =
      (equivLeftCoinvariants R H (BalancedTensor R H N M)).toLinearMap.comp
        ((TensorProduct.map .id (woronowiczBraidingLeftCoinvariants R H M N)).comp
          (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm.toLinearMap) := by rfl

end WoronowiczBraiding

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

section WoronowiczBraidingAPI

variable {R H M N : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [BicovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [BicovariantBimodule R H N]

private lemma isHomLeftLinear_id_tensorMap {M' N' : Type*}
    [AddCommGroup M'] [Module R M'] [LeftCovariantBimodule R H M']
    [AddCommGroup N'] [Module R N'] [LeftCovariantBimodule R H N']
    {f : leftCoinvariants R H M' →ₗ[R] leftCoinvariants R H N'} (hf : IsHomMap f) :
    IsHomLeftLinear R H
      (TensorProduct.map (LinearMap.id (R := R) (M := H)) f :
        H ⊗[R] leftCoinvariants R H M' →ₗ[R] H ⊗[R] leftCoinvariants R H N') :=
  (isHomLeftLinear_iff _).mpr
    ⟨isHomMap_id.tensorMap hf, fun h z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul k u =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply,
          hsmulLeft_tensor_leftCoinvariants_tmul, hf.map_twist]
      | add _ _ hx hy => simp only [hsmulLeft_add, map_add, hx, hy]⟩

theorem isHomMap_woronowiczBraiding :
    IsHomMap (woronowiczBraiding R H M N) :=
  (isHomMap_equivLeftCoinvariants).comp
    ((isHomMap_id.tensorMap (isHomMap_woronowiczBraidingLeftCoinvariants R H M N)).comp
      isHomMap_equivLeftCoinvariants_symm)

theorem isHomLeftLinear_woronowiczBraiding :
    IsHomLeftLinear R H (woronowiczBraiding R H M N) :=
  (isHomLeftLinear_equivLeftCoinvariants).comp
    ((isHomLeftLinear_id_tensorMap (isHomMap_woronowiczBraidingLeftCoinvariants R H M N)).comp
      isHomLeftLinear_equivLeftCoinvariants_symm)

theorem woronowiczBraiding_hsmulLeft (h : H) (z : BalancedTensor R H M N) :
    woronowiczBraiding R H M N (hsmulLeft R h z) =
      hsmulLeft R h (woronowiczBraiding R H M N z) :=
  (isHomLeftLinear_woronowiczBraiding).map_hsmulLeft h z

@[simp] theorem woronowiczBraiding_tmul_coinv
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    woronowiczBraiding R H M N (BalancedTensor.tmul R H (u : M) (v : N)) =
      ((leftCoinvariantsBalancedTensorEquiv R H N M).symm
        (woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v)) : BalancedTensor R H N M) := by
  let z : leftCoinvariants R H (BalancedTensor R H M N) :=
    ⟨BalancedTensor.tmul R H (u : M) (v : N),
      tmul_mem_leftCoinvariants_balancedTensor u.property v.property⟩
  have hz :
      (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm (z : BalancedTensor R H M N) =
      one (R := R) ⊗ₜ[R] twistInv (R := R) z := by
    rw [equivLeftCoinvariants_symm_apply,
      (mem_leftCoinvariants (z : BalancedTensor R H M N)).mp z.property]
    simp
  change (equivLeftCoinvariants R H (BalancedTensor R H N M))
    ((TensorProduct.map .id (woronowiczBraidingLeftCoinvariants R H M N))
      ((equivLeftCoinvariants R H (BalancedTensor R H M N)).symm (z : BalancedTensor R H M N))) = _
  rw [hz, TensorProduct.map_tmul, LinearMap.id_apply,
    (isHomMap_woronowiczBraidingLeftCoinvariants R H M N).map_twistInv,
    equivLeftCoinvariants_tmul, twistInv_coe_subtype, one_hsmulLeft_twistInv]
  simp [woronowiczBraidingLeftCoinvariants, z]

theorem woronowiczBraiding_tmul
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    woronowiczBraiding R H M N (BalancedTensor.tmul R H (u : M) (v : N)) =
      (TensorProduct.lift <| LinearMap.mk₂ R
        (fun (v₀ : leftCoinvariants R H N) (v₁ : H) ↦
          BalancedTensor.tmul R H (twist (R := R) (v₀ : N))
            ((hsmulRight R (twistInv (R := R) u) v₁ : leftCoinvariants R H M) : M))
        (fun _ _ _ ↦ by simp [map_add, BalancedTensor.add_tmul])
        (fun _ _ _ ↦ by simp [map_smul, BalancedTensor.smul_tmul])
        (fun _ _ _ ↦ by simp [hsmulRight_add, BalancedTensor.tmul_add])
        (fun _ _ _ ↦ by simp [hsmulRight_smul, BalancedTensor.tmul_smul]))
        (coactRightCoinvariants R H N v) := by
  rw [woronowiczBraiding_tmul_coinv, woronowiczBraidingCoinv_tmul]
  induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
  | tmul v₀ v₁ =>
    simp [twist_coe_subtype]
  | add _ _ hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

theorem woronowiczBraiding_hsmulLeft_tmul (h : H)
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    woronowiczBraiding R H M N (hsmulLeft R h (BalancedTensor.tmul R H (u : M) (v : N))) =
      hsmulLeft R h
        ((leftCoinvariantsBalancedTensorEquiv R H N M).symm
          (woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v)) : BalancedTensor R H N M) := by
  rw [woronowiczBraiding_hsmulLeft, woronowiczBraiding_tmul_coinv]

private lemma woronowiczBraidingCoinv_hsmulRight
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) (k : H) :
    woronowiczBraidingCoinv R H M N
        ((TensorProduct.map
            ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H M) H u))
            ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H N) H v)))
          (comul (R := R) k)) =
      (TensorProduct.map (hract (R := R)) (hract (R := R)))
        ((TensorProduct.tensorTensorTensorComm R
            (leftCoinvariants R H N) (leftCoinvariants R H M) H H)
          (woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v) ⊗ₜ[R] comul (R := R) k)) := by
  have hyd := yetterDrinfeld_leftCoinvariants (R := R) (H := H) (M := N) v k
  change (TensorProduct.map .id (mul (R := R)))
      ((tensorLeftComm R H (leftCoinvariants R H N) H)
        ((TensorProduct.map .id
            ((coactRightCoinvariants R H N).comp
              ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H N) H v))))
          (comul (R := R) k))) = _ at hyd
  have hG :
      (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
          ((hract (R := R)).comp
            ((TensorProduct.mk R (leftCoinvariants R H M) H u).comp
              (twistInv (R := R) (M := H)).toLinearMap))).comp
        ((TensorProduct.map .id (mul (R := R))).comp
          ((tensorLeftComm R H (leftCoinvariants R H N) H).toLinearMap.comp
            (TensorProduct.map .id
              ((coactRightCoinvariants R H N).comp
                ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H N) H v))))))
          (comul (R := R) k) =
      woronowiczBraidingCoinv R H M N
        ((TensorProduct.map
            ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H M) H u))
            ((hract (R := R)).comp (TensorProduct.mk R (leftCoinvariants R H N) H v)))
          (comul (R := R) k)) := by
    induction comul (R := R) k using TensorProduct.inductionOn with
    | tmul k₁ k₂ =>
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.mk_apply, hract_tmul, woronowiczBraidingCoinv_tmul]
      induction coactRightCoinvariants R H N (hsmulRight R v k₂) using
          TensorProduct.inductionOn with
      | tmul w₀ w₁ =>
        simp only [LinearEquiv.coe_toLinearMap, tensorLeftComm_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, TensorProduct.mk_apply, LinearMap.comp_apply, hract_tmul,
          ← hmul_def]
        conv_lhs =>
          rw [← twist_twistInv (R := R) u, ← hmul_twistInv, twist_hsmulRight_hmul,
            twistInv_hsmulRight, twist_twistInv]
      | add _ _ hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hG
  rw [← hG, hyd, woronowiczBraidingCoinv_tmul]
  induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
  | tmul v₀ v₁ =>
    induction comul (R := R) k using TensorProduct.inductionOn with
    | tmul k₁ k₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
        TensorProduct.tensorTensorTensorComm_tmul, hract_tmul, LinearMap.comp_apply,
        TensorProduct.mk_apply, ← hmul_def]
      rw [← twist_hsmulRight, twist_twistInv]
      exact congrArg (_ ⊗ₜ[R] ·) <| by
        rw [← twist_twistInv (R := R) u, ← hmul_twistInv, twist_hsmulRight_hmul]
        simp only [twistInv_twist, twist_twistInv]
    | add _ _ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add _ _ hx hy =>
    simp only [TensorProduct.add_tmul, map_add, hx, hy]

private lemma projLeftVal_tmul_hsmulRight_coinv
    (u : leftCoinvariants R H M) (w : leftCoinvariants R H N) (a : H) :
    projLeftVal R H (BalancedTensor R H M N)
        (BalancedTensor.tmul R H (hsmulRight R (u : M) a) (w : N)) =
      BalancedTensor.tmul R H ((hsmulRight R u a : leftCoinvariants R H M) : M) (w : N) := by
  rw [coe_leftCoinvariants_hsmulRight]
  have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hl
  have hsum :
      projLeftVal R H (BalancedTensor R H M N)
          (BalancedTensor.tmul R H
            ((hlact (R := R)) ((TensorProduct.map (twist (R := R)).toLinearMap
                ((leftCoinvariants R H M).subtype.comp
                  ((hract (R := R)).comp
                    (TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)))))
              (comul (R := R) a))) (w : N)) =
        BalancedTensor.tmul R H
          ((hsmulRight R u (twist (R := R) ((TensorProduct.lid R H)
            ((TensorProduct.map (counit (R := R) (C := H)) .id) (comul (R := R) a)))) :
              leftCoinvariants R H M) : M) (w : N) := by
    induction comul (R := R) a using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        TensorProduct.mk_apply, hract_tmul, hlact_tmul, Submodule.subtype_apply]
      have hpull :
          BalancedTensor.tmul R H
              (hsmulLeft R (twist (R := R) a₁)
                ((hsmulRight R (twistInv (R := R) u) a₂ : _) : M))
              (w : N) =
            hsmulLeft R (twist (R := R) (twist (R := R) a₁))
              (BalancedTensor.tmul R H
                ((hsmulRight R (twistInv (R := R) u) a₂ : _) : M) (twistInv (R := R) (w : N))) := by
        rw [BalancedTensor.hsmulLeft_tmul, twistInv_twist, twist_twistInv]
      rw [hpull, projLeftVal_hsmulLeft, ← twistInv_coe_subtype,
        projLeftVal_eq_self (tmul_mem_leftCoinvariants_balancedTensor
          (hsmulRight R (twistInv (R := R) u) a₂).property (twistInv (R := R) w).property),
        counit_twist_apply, counit_twist_apply, BalancedTensor.twist_tmul,
        ← twist_coe_subtype, ← twist_coe_subtype, ← twist_hsmulRight, twist_twistInv,
        twist_twistInv, TensorProduct.lid_tmul, map_smul, LinearMap.id_apply, hsmulRight_smul,
        Submodule.coe_smul, BalancedTensor.smul_tmul]
    | add _ _ hx hy =>
      simp only [map_add, BalancedTensor.add_tmul, hsmulRight_add, Submodule.coe_add, hx, hy]
  rw [hsum, hl, twist_twistInv]

private lemma woronowiczBraiding_coe_leftCoinvariant
    (c : leftCoinvariants R H (BalancedTensor R H M N)) :
    woronowiczBraiding R H M N (c : BalancedTensor R H M N) =
      ((woronowiczBraidingLeftCoinvariants R H M N c :
          leftCoinvariants R H (BalancedTensor R H N M)) : BalancedTensor R H N M) := by
  have hc : (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm
      (c : BalancedTensor R H M N) = one (R := R) ⊗ₜ[R] twistInv (R := R) c := by
    rw [equivLeftCoinvariants_symm_apply,
      (mem_leftCoinvariants (c : BalancedTensor R H M N)).mp c.property]
    simp
  change (equivLeftCoinvariants R H (BalancedTensor R H N M))
    ((TensorProduct.map .id (woronowiczBraidingLeftCoinvariants R H M N))
      ((equivLeftCoinvariants R H (BalancedTensor R H M N)).symm
        (c : BalancedTensor R H M N))) = _
  rw [hc, TensorProduct.map_tmul, LinearMap.id_apply,
    (isHomMap_woronowiczBraidingLeftCoinvariants R H M N).map_twistInv,
    equivLeftCoinvariants_tmul, twistInv_coe_subtype, one_hsmulLeft_twistInv]

private lemma balancedTensor_hsmulRight_coinv_decomp
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) (k : H) :
    hsmulRight R (BalancedTensor.tmul R H (u : M) (v : N)) k =
      (equivLeftCoinvariants R H (BalancedTensor R H M N))
        ((TensorProduct.map (twist (R := R)).toLinearMap
            ((leftCoinvariantsBalancedTensorEquiv R H M N).symm.toLinearMap.comp
              (TensorProduct.map
                ((hract (R := R)).comp
                  (TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)))
                ((hract (R := R)).comp
                  (TensorProduct.mk R (leftCoinvariants R H N) H (twistInv (R := R) v))))))
          ((TensorProduct.map .id (comul (R := R))) (comul (R := R) k))) := by
  conv_lhs => rw [← reconstruct_left (R := R) (H := H)
    (hsmulRight R (BalancedTensor.tmul R H (u : M) (v : N)) k)]
  rw [coactLeft_hsmulRight, (mem_leftCoinvariants _).mp (tmul_mem_leftCoinvariants_balancedTensor
    u.property v.property)]
  induction comul (R := R) k using TensorProduct.inductionOn with
  | tmul k₁ k₂ =>
    simp only [hsmulRight_tmul, hsmulRight_self, one_hmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      BalancedTensor.twistInv_tmul, ← twistInv_coe_subtype, equivLeftCoinvariants_tmul, hlact_tmul]
    change hsmulLeft R (twist (R := R) k₁) (projLeftVal R H (BalancedTensor R H M N)
      (hsmulRight R (BalancedTensor.tmul R H ((twistInv (R := R) u : _) : M)
        ((twistInv (R := R) v : _) : N)) k₂)) = _
    rw [BalancedTensor.hsmulRight_tmul, coe_leftCoinvariants_hsmulRight]
    have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) k₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw
    rw [htw]
    induction comul (R := R) k₂ using TensorProduct.inductionOn with
    | tmul k₂₁ k₂₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply, hract_tmul, hlact_tmul]
      change hsmulLeft R (twist (R := R) k₁) (projLeftVal R H (BalancedTensor R H M N)
        (BalancedTensor.tmul R H (twist (R := R) ((twistInv (R := R) u : _) : M))
          (hsmulLeft R (twist (R := R) (twistInv (R := R) k₂₁))
            ((hsmulRight R (twistInv (R := R) (twistInv (R := R) v))
              (twistInv (R := R) k₂₂) : _) : N)))) = _
      rw [twist_twistInv, ← twist_coe_subtype, twist_twistInv, BalancedTensor.tmul_hsmulLeft,
        ← twistInv_coe_subtype, ← twist_coe_subtype, ← twist_hsmulRight, twist_twistInv,
        twist_twistInv, projLeftVal_tmul_hsmulRight_coinv]
      rw [leftCoinvariantsBalancedTensorEquiv_symm_tmul]
    | add _ _ hx hy =>
      simp only [map_add, BalancedTensor.tmul_add, hsmulLeft_add, Submodule.coe_add, hx, hy]
  | add _ _ hx hy =>
    simp only [hsmulRight_add, map_add, hx, hy]

private lemma woronowiczBraiding_hsmulRight_aux
    (uv' : leftCoinvariants R H N ⊗[R] leftCoinvariants R H M) (k : H) :
    (equivLeftCoinvariants R H (BalancedTensor R H N M))
        ((TensorProduct.map (twist (R := R)).toLinearMap
            ((leftCoinvariantsBalancedTensorEquiv R H N M).symm.toLinearMap.comp
              ((TensorProduct.map (hract (R := R)) (hract (R := R))).comp
                ((TensorProduct.tensorTensorTensorComm R
                    (leftCoinvariants R H N) (leftCoinvariants R H M) H H).toLinearMap.comp
                  (TensorProduct.mk R _ _ (twistInv (R := R) uv'))))))
          ((TensorProduct.map .id (comul (R := R))) (comul (R := R) k))) =
      hsmulRight R ((leftCoinvariantsBalancedTensorEquiv R H N M).symm uv' :
        BalancedTensor R H N M) k := by
  induction uv' using TensorProduct.inductionOn with
  | tmul v' u' =>
    rw [leftCoinvariantsBalancedTensorEquiv_symm_tmul, balancedTensor_hsmulRight_coinv_decomp]
    induction comul (R := R) k using TensorProduct.inductionOn with
    | tmul k₁ k₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply, twistInv_tmul]
      induction comul (R := R) k₂ using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        simp only [TensorProduct.map_tmul, TensorProduct.tensorTensorTensorComm_tmul, hract_tmul,
          LinearMap.comp_apply, TensorProduct.mk_apply]
      | add _ _ hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
  | add x y hx hy =>
    simp only [map_add, LinearMap.comp_add, TensorProduct.map_add_right, LinearMap.add_apply,
      Submodule.coe_add, add_hsmulRight, hx, hy]

private lemma woronowiczBraiding_hsmulRight_tmul
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) (k : H) :
    woronowiczBraiding R H M N (hsmulRight R (BalancedTensor.tmul R H (u : M) (v : N)) k) =
      hsmulRight R (woronowiczBraiding R H M N (BalancedTensor.tmul R H (u : M) (v : N))) k := by
  rw [balancedTensor_hsmulRight_coinv_decomp, woronowiczBraiding_tmul_coinv]
  have hL :
      woronowiczBraiding R H M N
          ((equivLeftCoinvariants R H (BalancedTensor R H M N))
            ((TensorProduct.map (twist (R := R)).toLinearMap
                ((leftCoinvariantsBalancedTensorEquiv R H M N).symm.toLinearMap.comp
                  (TensorProduct.map
                    ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) u)))
                    ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) v))))))
              ((TensorProduct.map .id (comul (R := R))) (comul (R := R) k)))) =
        (equivLeftCoinvariants R H (BalancedTensor R H N M))
          ((TensorProduct.map (twist (R := R)).toLinearMap
              ((leftCoinvariantsBalancedTensorEquiv R H N M).symm.toLinearMap.comp
                (woronowiczBraidingCoinv R H M N)))
            ((TensorProduct.map .id
                (TensorProduct.map
                  ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) u)))
                  ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) v)))))
              ((TensorProduct.map .id (comul (R := R))) (comul (R := R) k)))) := by
    induction comul (R := R) k using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, equivLeftCoinvariants_tmul]
      induction comul (R := R) b using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
          hract_tmul, leftCoinvariantsBalancedTensorEquiv_symm_tmul,
          woronowiczBraiding_hsmulLeft_tmul]
      | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hsmulLeft_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [hL]
  have htw' :
      woronowiczBraidingCoinv R H M N (twistInv (R := R) u ⊗ₜ[R] twistInv (R := R) v) =
        twistInv (R := R) (woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v)) := by
    simpa [← twistInv_tmul] using
      (isHomMap_woronowiczBraidingCoinv R H M N).map_twistInv (u ⊗ₜ[R] v)
  have hcoinv :
      (TensorProduct.map (twist (R := R)).toLinearMap
          ((leftCoinvariantsBalancedTensorEquiv R H N M).symm.toLinearMap.comp
            (woronowiczBraidingCoinv R H M N)))
        ((TensorProduct.map .id
            (TensorProduct.map
              ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) u)))
              ((hract (R := R)).comp (TensorProduct.mk R _ H (twistInv (R := R) v)))))
          ((TensorProduct.map .id (comul (R := R))) (comul (R := R) k))) =
      (TensorProduct.map (twist (R := R)).toLinearMap
          ((leftCoinvariantsBalancedTensorEquiv R H N M).symm.toLinearMap.comp
            ((TensorProduct.map (hract (R := R)) (hract (R := R))).comp
              ((TensorProduct.tensorTensorTensorComm R
                  (leftCoinvariants R H N) (leftCoinvariants R H M) H H).toLinearMap.comp
                (TensorProduct.mk R _ _
                  (twistInv (R := R) (woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v))))))))
        ((TensorProduct.map .id (comul (R := R))) (comul (R := R) k)) := by
    induction comul (R := R) k using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
      rw [woronowiczBraidingCoinv_hsmulRight, htw']
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
  rw [hcoinv]
  exact woronowiczBraiding_hsmulRight_aux (woronowiczBraidingCoinv R H M N (u ⊗ₜ[R] v)) k

theorem isHomRightLinear_woronowiczBraiding :
    IsHomRightLinear R H (woronowiczBraiding R H M N) := by
  refine (isHomRightLinear_iff _).mpr ⟨isHomMap_woronowiczBraiding, fun z k ↦ ?_⟩
  have hz_eq := (equivLeftCoinvariants R H (BalancedTensor R H M N)).apply_symm_apply z
  rw [← hz_eq]
  generalize (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm z = w
  induction w using TensorProduct.inductionOn with
  | tmul h c =>
    have hc_eq := (leftCoinvariantsBalancedTensorEquiv R H M N).symm_apply_apply c
    rw [← hc_eq]
    generalize leftCoinvariantsBalancedTensorEquiv R H M N c = uv
    induction uv using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [equivLeftCoinvariants_tmul, leftCoinvariantsBalancedTensorEquiv_symm_tmul,
        hsmulRight_hsmulLeft, woronowiczBraiding_hsmulLeft,
        woronowiczBraiding_hsmulRight_tmul]
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.tmul_add, add_hsmulRight, hx, hy]
  | add _ _ hx hy =>
    simp only [add_hsmulRight, map_add, hx, hy]

theorem woronowiczBraiding_hsmulRight (z : BalancedTensor R H M N) (h : H) :
    woronowiczBraiding R H M N (hsmulRight R z h) =
      hsmulRight R (woronowiczBraiding R H M N z) h :=
  (isHomRightLinear_woronowiczBraiding).map_hsmulRight z h

/-- The Woronowicz braiding `σ_{M,N} : M ⊗_H N →ₗ[R] N ⊗_H M` is `(H, H)`-Hom-bilinear. -/
theorem isHomBilinear_woronowiczBraiding :
    IsHomBilinear R H H (woronowiczBraiding R H M N) :=
  (isHomBilinear_iff_left_and_right _).mpr
    ⟨isHomLeftLinear_woronowiczBraiding, isHomRightLinear_woronowiczBraiding⟩

/-- The Woronowicz braiding `σ_{M,N} : M ⊗_H N →ₗ[R] N ⊗_H M` is left `H`-Hom-colinear. -/
theorem isHomLeftColinear_woronowiczBraiding :
    IsHomLeftColinear R H (woronowiczBraiding R H M N) := by
  refine (isHomLeftColinear_iff _).mpr ⟨isHomMap_woronowiczBraiding, LinearMap.ext fun z ↦ ?_⟩
  have hz_eq := (equivLeftCoinvariants R H (BalancedTensor R H M N)).apply_symm_apply z
  rw [← hz_eq]
  generalize (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm z = w
  induction w using TensorProduct.inductionOn with
  | tmul h c =>
    simp only [LinearMap.comp_apply, equivLeftCoinvariants_tmul, woronowiczBraiding_hsmulLeft,
      coactLeft_hsmulLeft, woronowiczBraiding_coe_leftCoinvariant,
      (mem_leftCoinvariants (c : BalancedTensor R H M N)).mp c.property,
      (mem_leftCoinvariants
        ((woronowiczBraidingLeftCoinvariants R H M N c : _) : BalancedTensor R H N M)).mp
        (woronowiczBraidingLeftCoinvariants R H M N c).property]
    induction comul (R := R) h using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [hsmulLeft_tmul, hsmulLeft_self, TensorProduct.map_tmul, LinearMap.id_apply,
        hmul_one, woronowiczBraiding_hsmulLeft, ← woronowiczBraiding_coe_leftCoinvariant]
      rw [(isHomMap_woronowiczBraiding (R := R) (H := H) (M := M) (N := N)).map_twistInv]
    | add _ _ hx hy =>
      simp only [add_hsmulLeft, map_add, hx, hy]
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]

private lemma woronowiczBraiding_coactRight_tmul
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    (TensorProduct.map (woronowiczBraiding R H M N) .id)
        (coactRight (R := R) (C := H) (BalancedTensor.tmul R H (u : M) (v : N))) =
      coactRight (R := R) (C := H)
        (woronowiczBraiding R H M N (BalancedTensor.tmul R H (u : M) (v : N))) := by
  have hco := hom_coassoc_right_apply (R := R) (C := H) (M := leftCoinvariants R H N) v
  change (TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
      ((TensorProduct.map (coactRightCoinvariants R H N)
          (twistInv (R := R) (M := H)).toLinearMap)
        (coactRightCoinvariants R H N v)) =
    (TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
        (comul (R := R)))
      (coactRightCoinvariants R H N v) at hco
  have hco1 := congrArg
    (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
      (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
        (twist (R := R) (M := H)).toLinearMap)) hco
  have hco2 := congrArg
    (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
      (TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap)) hco
  have hco1L :
      (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
          (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
            (twist (R := R) (M := H)).toLinearMap))
        ((TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
          ((TensorProduct.map (coactRightCoinvariants R H N)
              (twistInv (R := R) (M := H)).toLinearMap)
            (coactRightCoinvariants R H N v))) =
      (TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
        ((TensorProduct.map
            ((TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap).comp
              (coactRightCoinvariants R H N))
            LinearMap.id)
          (coactRightCoinvariants R H N v)) := by
    induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.id_apply]
      induction coactRightCoinvariants R H N v₀ using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hco1R :
      (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
          (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
            (twist (R := R) (M := H)).toLinearMap))
        ((TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
            (comul (R := R)))
          (coactRightCoinvariants R H N v)) =
      (TensorProduct.map LinearMap.id
          ((comul (R := R)).comp (twist (R := R) (M := H)).toLinearMap))
        (coactRightCoinvariants R H N v) := by
    induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, twist_twistInv,
        LinearMap.comp_apply, LinearMap.id_apply, (isHomMap_comul (R := R) (C := H)).map_twist]
      induction comul (R := R) v₁ using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hco2L :
      (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
          (TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap))
        ((TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
          ((TensorProduct.map (coactRightCoinvariants R H N)
              (twistInv (R := R) (M := H)).toLinearMap)
            (coactRightCoinvariants R H N v))) =
      (TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
        ((TensorProduct.map
            ((TensorProduct.map (twist (R := R)).toLinearMap LinearMap.id).comp
              (coactRightCoinvariants R H N))
            LinearMap.id)
          (coactRightCoinvariants R H N v)) := by
    induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.id_apply]
      induction coactRightCoinvariants R H N v₀ using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hco2R :
      (TensorProduct.map (twist (R := R) (M := leftCoinvariants R H N)).toLinearMap
          (TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap))
        ((TensorProduct.map (twistInv (R := R) (M := leftCoinvariants R H N)).toLinearMap
            (comul (R := R)))
          (coactRightCoinvariants R H N v)) =
      (TensorProduct.map LinearMap.id
          ((TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap).comp
            (comul (R := R))))
        (coactRightCoinvariants R H N v) := by
    induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.id_apply, twist_twistInv]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  simp only [LinearEquiv.coe_toLinearMap] at hco1 hco2 hco1L hco2L
  rw [hco1L, hco1R] at hco1
  rw [hco2L, hco2R] at hco2
  let tmulBal : leftCoinvariants R H N →ₗ[R] leftCoinvariants R H M →ₗ[R]
      BalancedTensor R H N M :=
    LinearMap.mk₂ R (fun a b ↦ BalancedTensor.tmul R H (a : N) (b : M))
      (fun _ _ _ ↦ by simp [BalancedTensor.add_tmul])
      (fun _ _ _ ↦ by simp [BalancedTensor.smul_tmul])
      (fun _ _ _ ↦ by simp [BalancedTensor.tmul_add])
      (fun _ _ _ ↦ by simp [BalancedTensor.tmul_smul])
  let tmulBalHom :
      leftCoinvariants R H N ⊗[R] leftCoinvariants R H M →ₗ[R] BalancedTensor R H N M :=
    TensorProduct.lift tmulBal
  let F : leftCoinvariants R H N ⊗[R] (H ⊗[R] H) →ₗ[R] BalancedTensor R H N M ⊗[R] H :=
    (TensorProduct.map tmulBalHom (LinearMap.id (R := R) (M := H))).comp
      ((TensorProduct.assoc R (leftCoinvariants R H N)
          (leftCoinvariants R H M) H).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id
          ((TensorProduct.map LinearMap.id (mul (R := R))).comp
            ((tensorLeftComm R H (leftCoinvariants R H M) H).toLinearMap.comp
              (TensorProduct.map LinearMap.id
                ((coactRightCoinvariants R H M).comp
                  ((hract (R := R)).comp
                    (TensorProduct.mk R (leftCoinvariants R H M) H
                      (twistInv (R := R) u)))))))))
  let uCoact : leftCoinvariants R H M ⊗[R] H :=
    (TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap)
      (coactRightCoinvariants R H M (twistInv (R := R) u))
  let G : leftCoinvariants R H N ⊗[R] (H ⊗[R] H) →ₗ[R] BalancedTensor R H N M ⊗[R] H :=
    (TensorProduct.map tmulBalHom (LinearMap.id (R := R) (M := H))).comp
      ((TensorProduct.assoc R (leftCoinvariants R H N)
          (leftCoinvariants R H M) H).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id
          ((TensorProduct.map (hract (R := R)) (mul (R := R))).comp
            ((TensorProduct.tensorTensorTensorComm R
                (leftCoinvariants R H M) H H H).toLinearMap.comp
              (TensorProduct.mk R (leftCoinvariants R H M ⊗[R] H) (H ⊗[R] H) uCoact)))))
  have hRHS_eq :
      coactRight (R := R) (C := H)
          (woronowiczBraiding R H M N (BalancedTensor.tmul R H (u : M) (v : N))) =
        F ((TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
            ((TensorProduct.map
                ((TensorProduct.map (twist (R := R)).toLinearMap
                    (twist (R := R)).toLinearMap).comp
                  (coactRightCoinvariants R H N))
                LinearMap.id)
              (coactRightCoinvariants R H N v))) := by
    rw [woronowiczBraiding_tmul]
    induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, coactRight_balancedTensor_tmul,
        TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap]
      have hv₀ : coactRight (R := R) (C := H) (twist (R := R) (v₀ : N)) =
          (TensorProduct.map (leftCoinvariants R H N).subtype .id)
            ((TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap)
              (coactRightCoinvariants R H N v₀)) := by
        rw [coactRight_twist_apply, ← map_subtype_coactRightCoinvariants]
        induction coactRightCoinvariants R H N v₀ using TensorProduct.inductionOn with
        | tmul _ _ => simp [twist_coe_subtype]
        | add _ _ hx hy => simp only [map_add, hx, hy]
      rw [hv₀, ← map_subtype_coactRightCoinvariants]
      induction coactRightCoinvariants R H N v₀ using TensorProduct.inductionOn with
      | tmul v₀₀ v₀₁ =>
        simp only [F, tmulBalHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
          TensorProduct.mk_apply, hract_tmul]
        induction coactRightCoinvariants R H M (hsmulRight R (twistInv (R := R) u) v₁) using
            TensorProduct.inductionOn with
        | tmul w₀ w₁ =>
          simp [tmulBal, twist_coe_subtype, ← hmul_def]
        | add _ _ hx hy =>
          simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]
  have hYD :
      F ((TensorProduct.map LinearMap.id
            ((comul (R := R)).comp (twist (R := R) (M := H)).toLinearMap))
          (coactRightCoinvariants R H N v)) =
        G ((TensorProduct.map LinearMap.id
              ((TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap).comp
                (comul (R := R))))
            (coactRightCoinvariants R H N v)) := by
    induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
    | tmul v₀ v₁ =>
      dsimp only [F, G, uCoact]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
      have hyd := yetterDrinfeld_leftCoinvariants (R := R) (H := H) (M := M)
        (twistInv (R := R) u) (twist (R := R) v₁)
      change (TensorProduct.map .id (mul (R := R)))
          ((tensorLeftComm R H (leftCoinvariants R H M) H)
            ((TensorProduct.map .id
                ((coactRightCoinvariants R H M).comp
                  ((hract (R := R)).comp
                    (TensorProduct.mk R (leftCoinvariants R H M) H (twistInv (R := R) u)))))
              (comul (R := R) (twist (R := R) v₁)))) = _ at hyd
      rw [hyd, (isHomMap_comul (R := R) (C := H)).map_twist v₁]
      have hcom :
          (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap LinearMap.id)
              (twist (R := R) (comul (R := R) v₁)) =
            (TensorProduct.map LinearMap.id (twist (R := R) (M := H)).toLinearMap)
              (comul (R := R) v₁) := by
        induction comul (R := R) v₁ using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ hx hy => simp only [map_add, hx, hy]
      rw [hcom]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hLHS_eq :
      G ((TensorProduct.assoc R (leftCoinvariants R H N) H H).toLinearMap
            ((TensorProduct.map
                ((TensorProduct.map (twist (R := R)).toLinearMap LinearMap.id).comp
                  (coactRightCoinvariants R H N))
                LinearMap.id)
              (coactRightCoinvariants R H N v))) =
        (TensorProduct.map (woronowiczBraiding R H M N) .id)
          (coactRight (R := R) (C := H) (BalancedTensor.tmul R H (u : M) (v : N))) := by
    rw [coactRight_balancedTensor_tmul, ← map_subtype_coactRightCoinvariants u,
      ← map_subtype_coactRightCoinvariants v]
    dsimp only [G, uCoact]
    have hu_tw : coactRightCoinvariants R H M (twistInv (R := R) u) =
        (TensorProduct.map (twistInv (R := R)).toLinearMap
          (twistInv (R := R)).toLinearMap) (coactRightCoinvariants R H M u) :=
      coactRight_twistInv_apply (R := R) (C := H) (M := leftCoinvariants R H M) u
    rw [hu_tw]
    induction coactRightCoinvariants R H M u using TensorProduct.inductionOn with
    | tmul u₀ u₁ =>
      induction coactRightCoinvariants R H N v using TensorProduct.inductionOn with
      | tmul v₀ v₁ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
          TensorProduct.tensorTensorTensorComm_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, TensorProduct.lift.tmul, BalancedTensor.mkBilin_apply,
          woronowiczBraiding_tmul]
        induction coactRightCoinvariants R H N v₀ using TensorProduct.inductionOn with
        | tmul v₀₀ v₀₁ =>
          simp [tmulBalHom, tmulBal, ← hmul_def]
        | add _ _ hx hy =>
          simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.map_add_right, LinearMap.comp_add, LinearMap.add_apply,
        TensorProduct.add_tmul, hx, hy]
  simp only [LinearEquiv.coe_toLinearMap] at hRHS_eq hLHS_eq
  rw [hRHS_eq, hco1, hYD, ← hco2, hLHS_eq]

private lemma tensorMap_woronowiczBraiding_hsmulLeft
    (z : H ⊗[R] H) (w : BalancedTensor R H M N ⊗[R] H) :
    (TensorProduct.map (woronowiczBraiding R H M N) (LinearMap.id (R := R) (M := H)))
        (hsmulLeft R z w) =
      hsmulLeft R z
        ((TensorProduct.map (woronowiczBraiding R H M N) (LinearMap.id (R := R) (M := H))) w) := by
  induction z using TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    induction w using TensorProduct.inductionOn with
    | tmul m k =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, hsmulLeft_tmul,
        woronowiczBraiding_hsmulLeft]
    | add _ _ hx hy => simp only [hsmulLeft_add, map_add, hx, hy]
  | add _ _ hx hy => simp only [add_hsmulLeft, map_add, hx, hy]

/-- The Woronowicz braiding `σ_{M,N} : M ⊗_H N →ₗ[R] N ⊗_H M` is right `H`-Hom-colinear. -/
theorem isHomRightColinear_woronowiczBraiding :
    IsHomRightColinear R H (woronowiczBraiding R H M N) := by
  refine (isHomRightColinear_iff _).mpr ⟨isHomMap_woronowiczBraiding, LinearMap.ext fun z ↦ ?_⟩
  have hz_eq := (equivLeftCoinvariants R H (BalancedTensor R H M N)).apply_symm_apply z
  rw [← hz_eq]
  generalize (equivLeftCoinvariants R H (BalancedTensor R H M N)).symm z = w
  induction w using TensorProduct.inductionOn with
  | tmul h c =>
    have hc_eq := (leftCoinvariantsBalancedTensorEquiv R H M N).symm_apply_apply c
    rw [← hc_eq]
    generalize leftCoinvariantsBalancedTensorEquiv R H M N c = uv
    induction uv using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.comp_apply, equivLeftCoinvariants_tmul,
        leftCoinvariantsBalancedTensorEquiv_symm_tmul, woronowiczBraiding_hsmulLeft,
        coactRight_hsmulLeft, ← woronowiczBraiding_coactRight_tmul,
        tensorMap_woronowiczBraiding_hsmulLeft]
    | add _ _ hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]

end WoronowiczBraidingAPI

end MonoidalHom
