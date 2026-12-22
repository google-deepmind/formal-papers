module

public import PaperLib.Algebra.MonoidalHomHopf.BalancedTensor
public import PaperLib.Algebra.MonoidalHomHopf.CovariantBimodule
public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule

/-!
# Covariant and Bicovariant Structures on Balanced Tensor Products

Covariant and bicovariant Hom-bimodule structures on `BalancedTensor R H M N` (`M ⊗_H N`) over a
monoidal Hom-bialgebra `(H, γ)` over a commutative ring `R`, and left coinvariants of
`BalancedTensor R H M N` over a monoidal Hom-Hopf algebra `(H, γ, S)`:

1. **Covariant and bicovariant balanced tensor products**: `coactLeftBalancedTensor` and
   `coactRightBalancedTensor` descend `m ⊗ n ↦ (m_{(-1)} n_{(-1)}) ⊗ (m_{(0)} ⊗_H n_{(0)})` and
   `m ⊗ n ↦ (m_{(0)} ⊗_H n_{(0)}) ⊗ (m_{(1)} n_{(1)})` to `BalancedTensor R H M N`, yielding
   `instLeftCovariantBimoduleBalancedTensor`, `instRightCovariantBimoduleBalancedTensor`, and
   `instBicovariantBimoduleBalancedTensor` without instance diamonds.
2. **Coinvariants of a balanced tensor product**: canonical Hom-linear isomorphism
   `leftCoinvariants R H (BalancedTensor R H M N) ≃ₗ[R] leftCoinvariants R H M ⊗[R]
   leftCoinvariants R H N` over a monoidal Hom-Hopf algebra.

## Main declarations

- `MonoidalHom.coactLeftBalancedTensor`, `MonoidalHom.instLeftCovariantBimoduleBalancedTensor`,
  `MonoidalHom.coactLeft_balancedTensor_tmul`.
- `MonoidalHom.coactRightBalancedTensor`, `MonoidalHom.instRightCovariantBimoduleBalancedTensor`,
  `MonoidalHom.coactRight_balancedTensor_tmul`, `MonoidalHom.instBicovariantBimoduleBalancedTensor`.
- `MonoidalHom.tmul_mem_leftCoinvariants_balancedTensor`,
  `MonoidalHom.projLeftVal_balancedTensor_tmul_coe`,
  `MonoidalHom.leftCoinvariantsBalancedTensorEquiv`,
  `MonoidalHom.leftCoinvariantsBalancedTensorEquiv_symm_tmul`,
  `MonoidalHom.leftCoinvariantsBalancedTensorEquiv_apply_tmul`,
  `MonoidalHom.isHomMap_leftCoinvariantsBalancedTensorEquiv`,
  `MonoidalHom.isHomMap_leftCoinvariantsBalancedTensorEquiv_symm`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Covariant and bicovariant Hom-bimodule structures on `BalancedTensor` -/

section BalancedLeftCovariant

variable (R H M N : Type*) [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N]

private def mulBalancedLeft :
    (H ⊗[R] M) ⊗[R] (H ⊗[R] N) →ₗ[R] H ⊗[R] BalancedTensor R H M N :=
  (TensorProduct.map (mul (R := R)) (TensorProduct.lift (BalancedTensor.mkBilin R H M N))).comp
    (TensorProduct.tensorTensorTensorComm R H M H N).toLinearMap

private lemma mulBalancedLeft_tmul (h₁ h₂ : H) (m : M) (n : N) :
    mulBalancedLeft R H M N ((h₁ ⊗ₜ[R] m) ⊗ₜ[R] (h₂ ⊗ₜ[R] n)) =
      hmul R h₁ h₂ ⊗ₜ[R] BalancedTensor.tmul R H m n := by
  simp [mulBalancedLeft, hmul_def]

/-- Left `H`-Hom-coaction on `BalancedTensor R H M N`, descending
`m ⊗ n ↦ (m_{(-1)} n_{(-1)}) ⊗ (m_{(0)} ⊗_H n_{(0)})`. -/
def coactLeftBalancedTensor :
    BalancedTensor R H M N →ₗ[R] H ⊗[R] BalancedTensor R H M N :=
  BalancedTensor.lift
    (TensorProduct.curry <|
      (mulBalancedLeft R H M N).comp
        (TensorProduct.map (coactLeft (R := R) (C := H)) (coactLeft (R := R) (C := H))))
    fun m h n ↦ by
      simp only [TensorProduct.curry_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
        coactLeft_hsmulRight, coactLeft_twist_apply, coactLeft_hsmulLeft, coactLeft_twistInv_apply]
      induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul k₁ m' =>
        induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
        | tmul k₂ n' =>
          induction comul (R := R) h using TensorProduct.inductionOn with
          | tmul h₁ h₂ =>
            simp only [hsmulRight_tmul, hsmulRight_self, twist_tmul, twistInv_tmul,
              hsmulLeft_tmul, hsmulLeft_self, mulBalancedLeft_tmul, hom_assoc_left,
              BalancedTensor.tmul_hsmulRight]
          | add _ _ hx hy =>
            simp only [hsmulRight_add, add_hsmulLeft, TensorProduct.add_tmul,
              TensorProduct.tmul_add, map_add, hx, hy]
        | add _ _ hx hy =>
          simp only [TensorProduct.tmul_add, map_add, hsmulLeft_add, hx, hy]
      | add _ _ hx hy =>
        simp only [add_hsmulRight, TensorProduct.add_tmul, map_add, hx, hy]

private lemma coactLeftBalancedTensor_tmul_eq (m : M) (n : N) :
    coactLeftBalancedTensor R H M N (BalancedTensor.tmul R H m n) =
      mulBalancedLeft R H M N
        (coactLeft (R := R) (C := H) m ⊗ₜ[R] coactLeft (R := R) (C := H) n) := by
  rw [coactLeftBalancedTensor, BalancedTensor.lift_tmul]; rfl

private def coassocLeftBalancedAux :
    (H ⊗[R] (H ⊗[R] M)) ⊗[R] (H ⊗[R] (H ⊗[R] N)) →ₗ[R]
      H ⊗[R] (H ⊗[R] BalancedTensor R H M N) :=
  (TensorProduct.map (mul (R := R)) (mulBalancedLeft R H M N)).comp
    (TensorProduct.tensorTensorTensorComm R H (H ⊗[R] M) H (H ⊗[R] N)).toLinearMap

private lemma coassocLeftBalancedAux_tmul (a₁ b₁ : H) (m : M) (a₂ b₂ : H) (n : N) :
    coassocLeftBalancedAux R H M N ((a₁ ⊗ₜ[R] (b₁ ⊗ₜ[R] m)) ⊗ₜ[R] (a₂ ⊗ₜ[R] (b₂ ⊗ₜ[R] n))) =
      hmul R a₁ a₂ ⊗ₜ[R] (hmul R b₁ b₂ ⊗ₜ[R] BalancedTensor.tmul R H m n) := by
  simp [coassocLeftBalancedAux, mulBalancedLeft_tmul, hmul_def]

/-- Induced left covariant Hom-bimodule structure on `BalancedTensor R H M N`. -/
instance instLeftCovariantBimoduleBalancedTensor :
    LeftCovariantBimodule R H (BalancedTensor R H M N) where
  toHomLeftComodule :=
    { toHomModule := instHomModuleBalancedTensor
      coactLeft := coactLeftBalancedTensor R H M N
      coactLeft_twist := BalancedTensor.ext fun m n ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, BalancedTensor.twist_tmul,
          coactLeftBalancedTensor_tmul_eq, coactLeft_twist_apply]
        induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
        | tmul k₁ m' =>
          induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
          | tmul k₂ n' =>
            simp [mulBalancedLeft_tmul, hmul_twist, BalancedTensor.twist_tmul]
          | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      hom_coassoc_left := BalancedTensor.ext fun m n ↦ by
        simp only [LinearMap.comp_apply, coactLeftBalancedTensor_tmul_eq]
        have hLHS :
            (TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap
                (coactLeftBalancedTensor R H M N))
              (mulBalancedLeft R H M N
                (coactLeft (R := R) (C := H) m ⊗ₜ[R] coactLeft (R := R) (C := H) n)) =
            coassocLeftBalancedAux R H M N
              ((TensorProduct.map (twistInv (R := R)).toLinearMap (coactLeft (R := R) (C := H)))
                  (coactLeft (R := R) (C := H) m) ⊗ₜ[R]
                (TensorProduct.map (twistInv (R := R)).toLinearMap (coactLeft (R := R) (C := H)))
                  (coactLeft (R := R) (C := H) n)) := by
          induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
          | tmul k₁ m' =>
            induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
            | tmul k₂ n' =>
              simp only [mulBalancedLeft_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
                coactLeftBalancedTensor_tmul_eq, ← hmul_twistInv]
              induction coactLeft (R := R) (C := H) m' using TensorProduct.inductionOn with
              | tmul a₁ m'' =>
                induction coactLeft (R := R) (C := H) n' using TensorProduct.inductionOn with
                | tmul a₂ n'' =>
                  simp [mulBalancedLeft_tmul, coassocLeftBalancedAux_tmul]
                | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
              | add _ _ hx hy =>
                simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy]
            | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
          | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        have hRHS :
            (TensorProduct.assoc R H H (BalancedTensor R H M N)).toLinearMap
              ((TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap)
                (mulBalancedLeft R H M N
                  (coactLeft (R := R) (C := H) m ⊗ₜ[R] coactLeft (R := R) (C := H) n))) =
            coassocLeftBalancedAux R H M N
              ((TensorProduct.assoc R H H M).toLinearMap
                  ((TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap)
                    (coactLeft (R := R) (C := H) m)) ⊗ₜ[R]
                (TensorProduct.assoc R H H N).toLinearMap
                  ((TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap)
                    (coactLeft (R := R) (C := H) n))) := by
          induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
          | tmul k₁ m' =>
            induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
            | tmul k₂ n' =>
              simp only [mulBalancedLeft_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
                comul_hmul, BalancedTensor.twistInv_tmul]
              induction comul (R := R) k₁ using TensorProduct.inductionOn with
              | tmul a₁ b₁ =>
                induction comul (R := R) k₂ using TensorProduct.inductionOn with
                | tmul a₂ b₂ =>
                  simp [hmul_tmul, coassocLeftBalancedAux_tmul]
                | add _ _ hx hy =>
                  simp only [hmul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
                    hx, hy]
              | add _ _ hx hy =>
                simp only [add_hmul, TensorProduct.add_tmul, map_add, hx, hy]
            | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
          | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        rw [hLHS, hRHS, hom_coassoc_left_apply (R := R) (C := H) m,
          hom_coassoc_left_apply (R := R) (C := H) n]
      counit_coactLeft := BalancedTensor.ext fun m n ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          coactLeftBalancedTensor_tmul_eq, BalancedTensor.twistInv_tmul]
        rw [← counit_coactLeft_apply (R := R) (C := H) m,
          ← counit_coactLeft_apply (R := R) (C := H) n]
        induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
        | tmul k₁ m' =>
          induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
          | tmul k₂ n' =>
            simp only [mulBalancedLeft_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
              TensorProduct.lid_tmul, BalancedTensor.tmul_smul, BalancedTensor.smul_tmul,
              counit_hmul_apply, mul_smul]
            exact smul_comm _ _ _
          | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, BalancedTensor.tmul_add,
              hx, hy]
        | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, BalancedTensor.add_tmul,
            hx, hy] }
  toHomBimodule := instHomBimoduleBalancedTensor
  coactLeft_hsmulLeft h z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change coactLeftBalancedTensor R H M N (hsmulLeft R h (BalancedTensor.tmul R H m n)) =
        hsmulLeft R (comul (R := R) h)
          (coactLeftBalancedTensor R H M N (BalancedTensor.tmul R H m n))
      rw [BalancedTensor.hsmulLeft_tmul, coactLeftBalancedTensor_tmul_eq,
        coactLeftBalancedTensor_tmul_eq, coactLeft_hsmulLeft, coactLeft_twist_apply]
      have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw
      rw [htw]
      induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul k₁ m' =>
        induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
        | tmul k₂ n' =>
          induction comul (R := R) h using TensorProduct.inductionOn with
          | tmul h₁ h₂ =>
            simp [hsmulLeft_tmul, hsmulLeft_self, mulBalancedLeft_tmul, hom_assoc_right]
          | add _ _ hx hy =>
            simp only [map_add, add_hsmulLeft, TensorProduct.add_tmul, hx, hy]
        | add _ _ hx hy =>
          simp only [map_add, TensorProduct.tmul_add, hsmulLeft_add, hx, hy]
      | add _ _ hx hy =>
        simp only [hsmulLeft_add, TensorProduct.add_tmul, map_add, hx, hy]
    | add x y hx hy => rw [hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]
  coactLeft_hsmulRight z h := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change coactLeftBalancedTensor R H M N (hsmulRight R (BalancedTensor.tmul R H m n) h) =
        hsmulRight R (coactLeftBalancedTensor R H M N (BalancedTensor.tmul R H m n))
          (comul (R := R) h)
      rw [BalancedTensor.hsmulRight_tmul, coactLeftBalancedTensor_tmul_eq,
        coactLeftBalancedTensor_tmul_eq, coactLeft_twist_apply, coactLeft_hsmulRight]
      have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw
      rw [htw]
      induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul k₁ m' =>
        induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
        | tmul k₂ n' =>
          induction comul (R := R) h using TensorProduct.inductionOn with
          | tmul h₁ h₂ =>
            simp [hsmulRight_tmul, hsmulRight_self, mulBalancedLeft_tmul, hom_assoc_left]
          | add _ _ hx hy =>
            simp only [map_add, hsmulRight_add, TensorProduct.tmul_add, hx, hy]
        | add _ _ hx hy =>
          simp only [add_hsmulRight, TensorProduct.tmul_add, map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [map_add, TensorProduct.add_tmul, add_hsmulRight, hx, hy]
    | add x y hx hy => rw [add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]

end BalancedLeftCovariant

@[simp] theorem coactLeft_balancedTensor_tmul {R H M N : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
    [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N] (m : M) (n : N) :
    coactLeft (R := R) (C := H) (BalancedTensor.tmul R H m n) =
      TensorProduct.map (mul (R := R)) (TensorProduct.lift (BalancedTensor.mkBilin R H M N))
        ((TensorProduct.tensorTensorTensorComm R H M H N)
          (coactLeft (R := R) (C := H) m ⊗ₜ[R] coactLeft (R := R) (C := H) n)) := by
  exact coactLeftBalancedTensor_tmul_eq R H M N m n

section BalancedRightCovariant

variable (R H M N : Type*) [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [RightCovariantBimodule R H N]

private def mulBalancedRight :
    (M ⊗[R] H) ⊗[R] (N ⊗[R] H) →ₗ[R] BalancedTensor R H M N ⊗[R] H :=
  (TensorProduct.map (TensorProduct.lift (BalancedTensor.mkBilin R H M N)) (mul (R := R))).comp
    (TensorProduct.tensorTensorTensorComm R M H N H).toLinearMap

private lemma mulBalancedRight_tmul (m : M) (h₁ : H) (n : N) (h₂ : H) :
    mulBalancedRight R H M N ((m ⊗ₜ[R] h₁) ⊗ₜ[R] (n ⊗ₜ[R] h₂)) =
      BalancedTensor.tmul R H m n ⊗ₜ[R] hmul R h₁ h₂ := by
  simp [mulBalancedRight, hmul_def]

/-- Right `H`-Hom-coaction on `BalancedTensor R H M N`, descending
`m ⊗ n ↦ (m_{(0)} ⊗_H n_{(0)}) ⊗ (m_{(1)} n_{(1)})`. -/
def coactRightBalancedTensor :
    BalancedTensor R H M N →ₗ[R] BalancedTensor R H M N ⊗[R] H :=
  BalancedTensor.lift
    (TensorProduct.curry <|
      (mulBalancedRight R H M N).comp
        (TensorProduct.map (coactRight (R := R) (C := H)) (coactRight (R := R) (C := H))))
    fun m h n ↦ by
      simp only [TensorProduct.curry_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
        coactRight_hsmulRight, coactRight_twist_apply, coactRight_hsmulLeft,
        coactRight_twistInv_apply]
      induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul m' k₁ =>
        induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
        | tmul n' k₂ =>
          induction comul (R := R) h using TensorProduct.inductionOn with
          | tmul h₁ h₂ =>
            simp only [hsmulRight_tmul, hsmulRight_self, twist_tmul, twistInv_tmul,
              hsmulLeft_tmul, hsmulLeft_self, mulBalancedRight_tmul, hom_assoc_left,
              BalancedTensor.tmul_hsmulRight]
          | add _ _ hx hy =>
            simp only [hsmulRight_add, add_hsmulLeft, TensorProduct.add_tmul,
              TensorProduct.tmul_add, map_add, hx, hy]
        | add _ _ hx hy =>
          simp only [TensorProduct.tmul_add, map_add, hsmulLeft_add, hx, hy]
      | add _ _ hx hy =>
        simp only [add_hsmulRight, TensorProduct.add_tmul, map_add, hx, hy]

private lemma coactRightBalancedTensor_tmul_eq (m : M) (n : N) :
    coactRightBalancedTensor R H M N (BalancedTensor.tmul R H m n) =
      mulBalancedRight R H M N
        (coactRight (R := R) (C := H) m ⊗ₜ[R] coactRight (R := R) (C := H) n) := by
  rw [coactRightBalancedTensor, BalancedTensor.lift_tmul]; rfl

private def coassocRightBalancedAux :
    (M ⊗[R] (H ⊗[R] H)) ⊗[R] (N ⊗[R] (H ⊗[R] H)) →ₗ[R]
      BalancedTensor R H M N ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.map (TensorProduct.lift (BalancedTensor.mkBilin R H M N))
      ((TensorProduct.map (mul (R := R)) (mul (R := R))).comp
        (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap)).comp
    (TensorProduct.tensorTensorTensorComm R M (H ⊗[R] H) N (H ⊗[R] H)).toLinearMap

private lemma coassocRightBalancedAux_tmul (m : M) (a₁ b₁ : H) (n : N) (a₂ b₂ : H) :
    coassocRightBalancedAux R H M N ((m ⊗ₜ[R] (a₁ ⊗ₜ[R] b₁)) ⊗ₜ[R] (n ⊗ₜ[R] (a₂ ⊗ₜ[R] b₂))) =
      BalancedTensor.tmul R H m n ⊗ₜ[R] (hmul R a₁ a₂ ⊗ₜ[R] hmul R b₁ b₂) := by
  simp [coassocRightBalancedAux, hmul_def]

/-- Induced right covariant Hom-bimodule structure on `BalancedTensor R H M N`. -/
instance instRightCovariantBimoduleBalancedTensor :
    RightCovariantBimodule R H (BalancedTensor R H M N) where
  toHomRightComodule :=
    { toHomModule := instHomModuleBalancedTensor
      coactRight := coactRightBalancedTensor R H M N
      coactRight_twist := BalancedTensor.ext fun m n ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, BalancedTensor.twist_tmul,
          coactRightBalancedTensor_tmul_eq, coactRight_twist_apply]
        induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
        | tmul m' k₁ =>
          induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
          | tmul n' k₂ =>
            simp [mulBalancedRight_tmul, hmul_twist, BalancedTensor.twist_tmul]
          | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      hom_coassoc_right := BalancedTensor.ext fun m n ↦ by
        simp only [LinearMap.comp_apply, coactRightBalancedTensor_tmul_eq]
        have hLHS :
            (TensorProduct.assoc R (BalancedTensor R H M N) H H).toLinearMap
              ((TensorProduct.map (coactRightBalancedTensor R H M N)
                  (twistInv (R := R) (M := H)).toLinearMap)
                (mulBalancedRight R H M N
                  (coactRight (R := R) (C := H) m ⊗ₜ[R] coactRight (R := R) (C := H) n))) =
            coassocRightBalancedAux R H M N
              ((TensorProduct.assoc R M H H).toLinearMap
                  ((TensorProduct.map (coactRight (R := R) (C := H))
                      (twistInv (R := R)).toLinearMap)
                    (coactRight (R := R) (C := H) m)) ⊗ₜ[R]
                (TensorProduct.assoc R N H H).toLinearMap
                  ((TensorProduct.map (coactRight (R := R) (C := H))
                      (twistInv (R := R)).toLinearMap)
                    (coactRight (R := R) (C := H) n))) := by
          induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
          | tmul m' k₁ =>
            induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
            | tmul n' k₂ =>
              simp only [mulBalancedRight_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
                coactRightBalancedTensor_tmul_eq, ← hmul_twistInv]
              induction coactRight (R := R) (C := H) m' using TensorProduct.inductionOn with
              | tmul m'' a₁ =>
                induction coactRight (R := R) (C := H) n' using TensorProduct.inductionOn with
                | tmul n'' a₂ =>
                  simp [mulBalancedRight_tmul, coassocRightBalancedAux_tmul]
                | add _ _ hx hy =>
                  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy]
              | add _ _ hx hy =>
                simp only [TensorProduct.add_tmul, map_add, hx, hy]
            | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
          | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        have hRHS :
            (TensorProduct.map (twistInv (R := R)).toLinearMap (comul (R := R)))
              (mulBalancedRight R H M N
                (coactRight (R := R) (C := H) m ⊗ₜ[R] coactRight (R := R) (C := H) n)) =
            coassocRightBalancedAux R H M N
              ((TensorProduct.map (twistInv (R := R)).toLinearMap (comul (R := R)))
                  (coactRight (R := R) (C := H) m) ⊗ₜ[R]
                (TensorProduct.map (twistInv (R := R)).toLinearMap (comul (R := R)))
                  (coactRight (R := R) (C := H) n)) := by
          induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
          | tmul m' k₁ =>
            induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
            | tmul n' k₂ =>
              simp only [mulBalancedRight_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
                comul_hmul, BalancedTensor.twistInv_tmul]
              induction comul (R := R) k₁ using TensorProduct.inductionOn with
              | tmul a₁ b₁ =>
                induction comul (R := R) k₂ using TensorProduct.inductionOn with
                | tmul a₂ b₂ =>
                  simp [hmul_tmul, coassocRightBalancedAux_tmul]
                | add _ _ hx hy =>
                  simp only [hmul_add, TensorProduct.tmul_add, map_add, hx, hy]
              | add _ _ hx hy =>
                simp only [add_hmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
                  hx, hy]
            | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
          | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        rw [hLHS, hRHS, hom_coassoc_right_apply (R := R) (C := H) m,
          hom_coassoc_right_apply (R := R) (C := H) n]
      counit_coactRight := BalancedTensor.ext fun m n ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          coactRightBalancedTensor_tmul_eq, BalancedTensor.twistInv_tmul]
        rw [← counit_coactRight_apply (R := R) (C := H) m,
          ← counit_coactRight_apply (R := R) (C := H) n]
        induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
        | tmul m' k₁ =>
          induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
          | tmul n' k₂ =>
            simp only [mulBalancedRight_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
              TensorProduct.rid_tmul, BalancedTensor.tmul_smul, BalancedTensor.smul_tmul,
              counit_hmul_apply, mul_smul]
            exact smul_comm _ _ _
          | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, BalancedTensor.tmul_add,
              hx, hy]
        | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, BalancedTensor.add_tmul,
            hx, hy] }
  toHomBimodule := instHomBimoduleBalancedTensor
  coactRight_hsmulLeft h z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change coactRightBalancedTensor R H M N (hsmulLeft R h (BalancedTensor.tmul R H m n)) =
        hsmulLeft R (comul (R := R) h)
          (coactRightBalancedTensor R H M N (BalancedTensor.tmul R H m n))
      rw [BalancedTensor.hsmulLeft_tmul, coactRightBalancedTensor_tmul_eq,
        coactRightBalancedTensor_tmul_eq, coactRight_hsmulLeft, coactRight_twist_apply]
      have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw
      rw [htw]
      induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul m' k₁ =>
        induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
        | tmul n' k₂ =>
          induction comul (R := R) h using TensorProduct.inductionOn with
          | tmul h₁ h₂ =>
            simp [hsmulLeft_tmul, hsmulLeft_self, mulBalancedRight_tmul, hom_assoc_right]
          | add _ _ hx hy =>
            simp only [map_add, add_hsmulLeft, TensorProduct.add_tmul, hx, hy]
        | add _ _ hx hy =>
          simp only [map_add, TensorProduct.tmul_add, hsmulLeft_add, hx, hy]
      | add _ _ hx hy =>
        simp only [hsmulLeft_add, TensorProduct.add_tmul, map_add, hx, hy]
    | add x y hx hy => rw [hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]
  coactRight_hsmulRight z h := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change coactRightBalancedTensor R H M N (hsmulRight R (BalancedTensor.tmul R H m n) h) =
        hsmulRight R (coactRightBalancedTensor R H M N (BalancedTensor.tmul R H m n))
          (comul (R := R) h)
      rw [BalancedTensor.hsmulRight_tmul, coactRightBalancedTensor_tmul_eq,
        coactRightBalancedTensor_tmul_eq, coactRight_twist_apply, coactRight_hsmulRight]
      have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw
      rw [htw]
      induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
      | tmul m' k₁ =>
        induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
        | tmul n' k₂ =>
          induction comul (R := R) h using TensorProduct.inductionOn with
          | tmul h₁ h₂ =>
            simp [hsmulRight_tmul, hsmulRight_self, mulBalancedRight_tmul, hom_assoc_left]
          | add _ _ hx hy =>
            simp only [map_add, hsmulRight_add, TensorProduct.tmul_add, hx, hy]
        | add _ _ hx hy =>
          simp only [add_hsmulRight, TensorProduct.tmul_add, map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [map_add, TensorProduct.add_tmul, add_hsmulRight, hx, hy]
    | add x y hx hy => rw [add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]

end BalancedRightCovariant

@[simp] theorem coactRight_balancedTensor_tmul {R H M N : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M]
    [AddCommGroup N] [Module R N] [RightCovariantBimodule R H N] (m : M) (n : N) :
    coactRight (R := R) (C := H) (BalancedTensor.tmul R H m n) =
      TensorProduct.map (TensorProduct.lift (BalancedTensor.mkBilin R H M N)) (mul (R := R))
        ((TensorProduct.tensorTensorTensorComm R M H N H)
          (coactRight (R := R) (C := H) m ⊗ₜ[R] coactRight (R := R) (C := H) n)) := by
  exact coactRightBalancedTensor_tmul_eq R H M N m n

section BalancedBicovariant

variable (R H M N : Type*) [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup M] [Module R M] [BicovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [BicovariantBimodule R H N]

private def bicomoduleBalancedAux :
    (H ⊗[R] (M ⊗[R] H)) ⊗[R] (H ⊗[R] (N ⊗[R] H)) →ₗ[R]
      H ⊗[R] (BalancedTensor R H M N ⊗[R] H) :=
  (TensorProduct.map (mul (R := R)) (mulBalancedRight R H M N)).comp
    (TensorProduct.tensorTensorTensorComm R H (M ⊗[R] H) H (N ⊗[R] H)).toLinearMap

private lemma bicomoduleBalancedAux_tmul (a₁ : H) (m : M) (b₁ a₂ : H) (n : N) (b₂ : H) :
    bicomoduleBalancedAux R H M N ((a₁ ⊗ₜ[R] (m ⊗ₜ[R] b₁)) ⊗ₜ[R] (a₂ ⊗ₜ[R] (n ⊗ₜ[R] b₂))) =
      hmul R a₁ a₂ ⊗ₜ[R] (BalancedTensor.tmul R H m n ⊗ₜ[R] hmul R b₁ b₂) := by
  simp [bicomoduleBalancedAux, mulBalancedRight_tmul, hmul_def]

/-- Induced bicovariant Hom-bimodule structure on `BalancedTensor R H M N`. -/
instance instBicovariantBimoduleBalancedTensor :
    BicovariantBimodule R H (BalancedTensor R H M N) where
  toLeftCovariantBimodule := instLeftCovariantBimoduleBalancedTensor R H M N
  coactRight := coactRightBalancedTensor R H M N
  coactRight_twist :=
    (instRightCovariantBimoduleBalancedTensor R H M N).toHomRightComodule.coactRight_twist
  hom_coassoc_right :=
    (instRightCovariantBimoduleBalancedTensor R H M N).toHomRightComodule.hom_coassoc_right
  counit_coactRight :=
    (instRightCovariantBimoduleBalancedTensor R H M N).toHomRightComodule.counit_coactRight
  coactRight_hsmulLeft :=
    (instRightCovariantBimoduleBalancedTensor R H M N).coactRight_hsmulLeft
  coactRight_hsmulRight :=
    (instRightCovariantBimoduleBalancedTensor R H M N).coactRight_hsmulRight
  coactLeft_coactRight z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change (TensorProduct.map .id (coactRightBalancedTensor R H M N))
          (coactLeftBalancedTensor R H M N (BalancedTensor.tmul R H m n)) =
        (assoc R H (BalancedTensor R H M N) H)
          ((TensorProduct.map (coactLeftBalancedTensor R H M N) .id)
            (coactRightBalancedTensor R H M N (BalancedTensor.tmul R H m n)))
      rw [coactLeftBalancedTensor_tmul_eq, coactRightBalancedTensor_tmul_eq]
      have hLHS :
          (TensorProduct.map .id (coactRightBalancedTensor R H M N))
            (mulBalancedLeft R H M N
              (coactLeft (R := R) (C := H) m ⊗ₜ[R] coactLeft (R := R) (C := H) n)) =
          bicomoduleBalancedAux R H M N
            ((TensorProduct.map .id (coactRight (R := R) (C := H)))
                (coactLeft (R := R) (C := H) m) ⊗ₜ[R]
              (TensorProduct.map .id (coactRight (R := R) (C := H)))
                (coactLeft (R := R) (C := H) n)) := by
        induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
        | tmul a₁ m' =>
          induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
          | tmul a₂ n' =>
            simp only [mulBalancedLeft_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
              coactRightBalancedTensor_tmul_eq]
            induction coactRight (R := R) (C := H) m' using TensorProduct.inductionOn with
            | tmul m'' b₁ =>
              induction coactRight (R := R) (C := H) n' using TensorProduct.inductionOn with
              | tmul n'' b₂ =>
                simp [mulBalancedRight_tmul, bicomoduleBalancedAux_tmul]
              | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
            | add _ _ hx hy =>
              simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy]
          | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      have hRHS :
          (assoc R H (BalancedTensor R H M N) H)
            ((TensorProduct.map (coactLeftBalancedTensor R H M N) .id)
              (mulBalancedRight R H M N
                (coactRight (R := R) (C := H) m ⊗ₜ[R] coactRight (R := R) (C := H) n))) =
          bicomoduleBalancedAux R H M N
            ((assoc R H M H)
                ((TensorProduct.map (coactLeft (R := R) (C := H)) .id)
                  (coactRight (R := R) (C := H) m)) ⊗ₜ[R]
              (assoc R H N H)
                ((TensorProduct.map (coactLeft (R := R) (C := H)) .id)
                  (coactRight (R := R) (C := H) n))) := by
        induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
        | tmul m' b₁ =>
          induction coactRight (R := R) (C := H) n using TensorProduct.inductionOn with
          | tmul n' b₂ =>
            simp only [mulBalancedRight_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
              coactLeftBalancedTensor_tmul_eq]
            induction coactLeft (R := R) (C := H) m' using TensorProduct.inductionOn with
            | tmul a₁ m'' =>
              induction coactLeft (R := R) (C := H) n' using TensorProduct.inductionOn with
              | tmul a₂ n'' =>
                simp [mulBalancedLeft_tmul, assoc_tmul, ← twistInv_def, hmul_twist, hmul_twistInv,
                  bicomoduleBalancedAux_tmul]
              | add _ _ hx hy =>
                simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
            | add _ _ hx hy =>
              simp only [TensorProduct.add_tmul, map_add, hx, hy]
          | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      rw [hLHS, hRHS, coactLeft_coactRight_apply (R := R) (H := H) m,
        coactLeft_coactRight_apply (R := R) (H := H) n]
    | add x y hx hy => simp only [map_add, hx, hy]

end BalancedBicovariant

/-! ### 2. Left coinvariants of `BalancedTensor` -/

section BalancedLeftCoinvariants

variable {R H M N : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N]

/-- The balanced tensor product of two left coinvariants is a left coinvariant. -/
theorem tmul_mem_leftCoinvariants_balancedTensor {u : M} {v : N}
    (hu : u ∈ leftCoinvariants R H M) (hv : v ∈ leftCoinvariants R H N) :
    BalancedTensor.tmul R H u v ∈ leftCoinvariants R H (BalancedTensor R H M N) := by
  rw [mem_leftCoinvariants] at hu hv ⊢
  simp [coactLeft_balancedTensor_tmul, hu, hv, ← hmul_def]

end BalancedLeftCoinvariants

section BalancedLeftCoinvariantsHopf

variable {R H M N : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N]

/-- On `m ⊗_H v` with `v` left-coinvariant, `projLeftVal` acts only on the left factor. -/
@[simp] theorem projLeftVal_balancedTensor_tmul_coe (m : M) (v : leftCoinvariants R H N) :
    projLeftVal R H (BalancedTensor R H M N) (BalancedTensor.tmul R H m (v : N)) =
      BalancedTensor.tmul R H (projLeftVal R H M m) (v : N) := by
  rw [projLeftVal_def, coactLeft_balancedTensor_tmul,
    (mem_leftCoinvariants (v : N)).mp v.property, projLeftVal_def]
  induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul k m' =>
    simp [← hmul_def, antipode_twist_apply]
  | add _ _ hx hy =>
    simp only [TensorProduct.add_tmul, map_add, BalancedTensor.add_tmul, hx, hy]

end BalancedLeftCoinvariantsHopf

private def leftCoinvBalancedBwd (R H M N : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
    [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
    [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N] :
    leftCoinvariants R H M ⊗[R] leftCoinvariants R H N →ₗ[R]
      leftCoinvariants R H (BalancedTensor R H M N) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) ↦
      ⟨BalancedTensor.tmul R H (u : M) (v : N),
        tmul_mem_leftCoinvariants_balancedTensor u.property v.property⟩)
    (fun _ _ _ ↦ Subtype.ext <| BalancedTensor.add_tmul _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| BalancedTensor.smul_tmul _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| BalancedTensor.tmul_add _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| BalancedTensor.tmul_smul _ _ _)

/-- Canonical `R`-linear isomorphism identifying left coinvariants of `BalancedTensor R H M N`
with `leftCoinvariants R H M ⊗[R] leftCoinvariants R H N`. -/
def leftCoinvariantsBalancedTensorEquiv (R H M N : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
    [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N] :
    leftCoinvariants R H (BalancedTensor R H M N) ≃ₗ[R]
      leftCoinvariants R H M ⊗[R] leftCoinvariants R H N :=
  LinearEquiv.ofLinearMap
    (((TensorProduct.map (projLeft R H M) .id).comp
        (balancedEquivLeftCoinvariants R H M N).toLinearMap).comp
      (leftCoinvariants R H (BalancedTensor R H M N)).subtype)
    (leftCoinvBalancedBwd R H M N)
    (TensorProduct.ext' fun u v ↦ by
      simp [leftCoinvBalancedBwd])
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      have hstep (w : M ⊗[R] leftCoinvariants R H N) :
          ((leftCoinvBalancedBwd R H M N
              (TensorProduct.map (projLeft R H M) .id w) :
              leftCoinvariants R H (BalancedTensor R H M N)) : BalancedTensor R H M N) =
            projLeftVal R H (BalancedTensor R H M N)
              ((balancedEquivLeftCoinvariants R H M N).symm w) := by
        induction w using TensorProduct.inductionOn with
        | tmul m v =>
          simp [leftCoinvBalancedBwd]
        | add _ _ hx hy =>
          simp only [map_add, Submodule.coe_add, hx, hy]
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        LinearMap.id_apply, LinearEquiv.symm_apply_apply, projLeftVal_eq_self z.property] using
        hstep (balancedEquivLeftCoinvariants R H M N (z : BalancedTensor R H M N)))

section BalancedLeftCoinvariantsHopfAPI

variable {R H M N : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
  [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N]

@[simp] theorem leftCoinvariantsBalancedTensorEquiv_symm_tmul
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    ((leftCoinvariantsBalancedTensorEquiv R H M N).symm (u ⊗ₜ[R] v) :
        BalancedTensor R H M N) =
      BalancedTensor.tmul R H (u : M) (v : N) := by
  rfl

@[simp] theorem leftCoinvariantsBalancedTensorEquiv_apply_tmul
    (u : leftCoinvariants R H M) (v : leftCoinvariants R H N) :
    leftCoinvariantsBalancedTensorEquiv R H M N
        ⟨BalancedTensor.tmul R H (u : M) (v : N),
          tmul_mem_leftCoinvariants_balancedTensor u.property v.property⟩ =
      u ⊗ₜ[R] v := by
  simp [leftCoinvariantsBalancedTensorEquiv]

theorem leftCoinvariantsBalancedTensorEquiv_apply
    (z : leftCoinvariants R H (BalancedTensor R H M N)) :
    leftCoinvariantsBalancedTensorEquiv R H M N z =
      TensorProduct.map (projLeft R H M) .id
        (balancedEquivLeftCoinvariants R H M N (z : BalancedTensor R H M N)) := by
  rfl

/-- `leftCoinvariantsBalancedTensorEquiv` is a Hom-linear map. -/
theorem isHomMap_leftCoinvariantsBalancedTensorEquiv :
    IsHomMap (leftCoinvariantsBalancedTensorEquiv R H M N).toLinearMap :=
  (((isHomMap_projLeft (R := R)).tensorMap isHomMap_id).comp
    isHomMap_balancedEquivLeftCoinvariants).comp (isHomMap_subtype _)

/-- `(leftCoinvariantsBalancedTensorEquiv).symm` is a Hom-linear map. -/
theorem isHomMap_leftCoinvariantsBalancedTensorEquiv_symm :
    IsHomMap (leftCoinvariantsBalancedTensorEquiv R H M N).symm.toLinearMap :=
  (isHomMap_def _).mpr <| TensorProduct.ext' fun u v ↦ Subtype.ext <| by
    simp [twist_coe_subtype]

end BalancedLeftCoinvariantsHopfAPI

end MonoidalHom
