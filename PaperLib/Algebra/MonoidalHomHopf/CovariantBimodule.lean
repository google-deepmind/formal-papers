module

public import PaperLib.Algebra.MonoidalHomHopf.BalancedTensor
public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule

/-!
# Covariant and Bicovariant Hom-Bimodules over Monoidal Hom-Hopf Algebras

Theory of left covariant, right covariant, and bicovariant Hom-bimodules over monoidal
Hom-bialgebras and structure theorems over monoidal Hom-Hopf algebras (Caenepeel–Goyvaerts 2011).

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Three-term equivariance and covariant Hom-bimodules -/

section ThreeTermEquivariance
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup M] [Module R M] [HomModule R M]
/-- Three-term equivariance equivalence for `ϕ : M →ₗ[R] H ⊗[R] M` over `A`. -/
theorem coactLeft_bimodule_compat_iff {A : Type*} [AddCommGroup A] [Module R A]
    [LeftHomComoduleAlgebra R H A] [HomBimodule R A A M] {ϕ : M →ₗ[R] H ⊗[R] M} (hϕ : IsHomMap ϕ) :
    (∀ (a b : A) (m : M), ϕ (hsmulLeft R (twist (R := R) a) (hsmulRight R m b)) = hsmulLeft R
      (coactLeft (R := R) (C := H) (twist (R := R) a)) (hsmulRight R (ϕ m) (coactLeft (R := R)
        (C := H) b))) ↔ (∀ (a : A) (m : M), ϕ (hsmulLeft R a m) = hsmulLeft R (coactLeft
          (R := R) (C := H) a) (ϕ m)) ∧ ∀ (m : M) (b : A), ϕ (hsmulRight R m b) = hsmulRight R
      (ϕ m) (coactLeft (R := R) (C := H) b) := by
  refine ⟨fun h3 ↦ ⟨fun a m ↦ ?_, fun m b ↦ ?_⟩, fun ⟨hL, hR⟩ _ _ _ ↦ by rw [hL, hR]⟩
  · simpa only [twist_twistInv, twistInv_hsmulRight_one, hϕ.map_twistInv, coactLeft_one,
      ← one_tensorProduct, hsmulRight_one] using
      h3 (twistInv (R := R) a) (one (R := R) (A := A)) (twistInv (R := R) m)
  · simpa only [twist_one, one_hsmulLeft, twistInv_hsmulRight, twist_twistInv, hϕ.map_twistInv,
      coactLeft_twistInv_apply, coactLeft_one, ← one_tensorProduct] using
      h3 (one (R := R) (A := A)) (twistInv (R := R) b) (twistInv (R := R) m)

/-- Three-term equivariance equivalence for `ϕ : M →ₗ[R] H ⊗[R] M` over `H`. -/
theorem comul_bimodule_compat_left_iff [HomBimodule R H H M] {ϕ : M →ₗ[R] H ⊗[R] M}
    (hϕ : IsHomMap ϕ) :
    (∀ (a b : H) (m : M), ϕ (hsmulLeft R (twist (R := R) a) (hsmulRight R m b)) =
        hsmulLeft R (comul (R := R) (twist (R := R) a)) (hsmulRight R (ϕ m) (comul (R := R) b))) ↔
      (∀ (h : H) (m : M), ϕ (hsmulLeft R h m) = hsmulLeft R (comul (R := R) h) (ϕ m)) ∧
        ∀ (m : M) (h : H), ϕ (hsmulRight R m h) = hsmulRight R (ϕ m) (comul (R := R) h) := by
  simpa only [coactLeft_self] using coactLeft_bimodule_compat_iff (R := R) (H := H) (A := H) hϕ

/-- Three-term equivariance equivalence for `ψ : M →ₗ[R] M ⊗[R] H` over `A`. -/
theorem coactRight_bimodule_compat_iff {A : Type*} [AddCommGroup A] [Module R A]
    [RightHomComoduleAlgebra R H A] [HomBimodule R A A M] {ψ : M →ₗ[R] M ⊗[R] H} (hψ : IsHomMap ψ) :
    (∀ (a b : A) (m : M), ψ (hsmulLeft R (twist (R := R) a) (hsmulRight R m b)) = hsmulLeft R
      (coactRight (R := R) (C := H) (twist (R := R) a)) (hsmulRight R (ψ m) (coactRight (R := R)
        (C := H) b))) ↔ (∀ (a : A) (m : M), ψ (hsmulLeft R a m) = hsmulLeft R (coactRight
          (R := R) (C := H) a) (ψ m)) ∧ ∀ (m : M) (b : A), ψ (hsmulRight R m b) = hsmulRight R
      (ψ m) (coactRight (R := R) (C := H) b) := by
  refine ⟨fun h3 ↦ ⟨fun a m ↦ ?_, fun m b ↦ ?_⟩, fun ⟨hL, hR⟩ _ _ _ ↦ by rw [hL, hR]⟩
  · simpa only [twist_twistInv, twistInv_hsmulRight_one, hψ.map_twistInv, coactRight_one,
      ← one_tensorProduct, hsmulRight_one] using
      h3 (twistInv (R := R) a) (one (R := R) (A := A)) (twistInv (R := R) m)
  · simpa only [twist_one, one_hsmulLeft, twistInv_hsmulRight, twist_twistInv, hψ.map_twistInv,
      coactRight_twistInv_apply, coactRight_one, ← one_tensorProduct] using
      h3 (one (R := R) (A := A)) (twistInv (R := R) b) (twistInv (R := R) m)

/-- Three-term equivariance equivalence for `ψ : M →ₗ[R] M ⊗[R] H` over `H`. -/
theorem comul_bimodule_compat_right_iff [HomBimodule R H H M] {ψ : M →ₗ[R] M ⊗[R] H}
    (hψ : IsHomMap ψ) :
    (∀ (a b : H) (m : M), ψ (hsmulLeft R (twist (R := R) a) (hsmulRight R m b)) =
        hsmulLeft R (comul (R := R) (twist (R := R) a)) (hsmulRight R (ψ m) (comul (R := R) b))) ↔
      (∀ (h : H) (m : M), ψ (hsmulLeft R h m) = hsmulLeft R (comul (R := R) h) (ψ m)) ∧
        ∀ (m : M) (h : H), ψ (hsmulRight R m h) = hsmulRight R (ψ m) (comul (R := R) h) := by
  simpa only [coactRight_self] using coactRight_bimodule_compat_iff (R := R) (H := H) (A := H) hψ
end ThreeTermEquivariance

/-- A left covariant Hom-bimodule over a monoidal Hom-bialgebra `H`. -/
class LeftCovariantBimodule (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup M] [Module R M] where
  /-- Underlying left `H`-Hom-comodule structure. -/
  toHomLeftComodule : HomLeftComodule R H M
  /-- Underlying `(H, H)`-Hom-bimodule structure sharing the `HomModule` twist. -/
  toHomBimodule : @HomBimodule R H H M _ _ _ _ _ _ _ _ _ toHomLeftComodule.toHomModule
  coactLeft_hsmulLeft : let _ := toHomLeftComodule; let _ := toHomBimodule
    ∀ (h : H) (m : M), coactLeft (R := R) (C := H) (hsmulLeft R h m) =
      hsmulLeft R (comul (R := R) h) (coactLeft (R := R) (C := H) m)
  coactLeft_hsmulRight : let _ := toHomLeftComodule; let _ := toHomBimodule
    ∀ (m : M) (h : H), coactLeft (R := R) (C := H) (hsmulRight R m h) =
      hsmulRight R (coactLeft (R := R) (C := H) m) (comul (R := R) h)

/-- A right covariant Hom-bimodule over a monoidal Hom-bialgebra `H`. -/
class RightCovariantBimodule (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup M] [Module R M] where
  /-- Underlying right `H`-Hom-comodule structure. -/
  toHomRightComodule : HomRightComodule R H M
  /-- Underlying `(H, H)`-Hom-bimodule structure sharing the `HomModule` twist. -/
  toHomBimodule : @HomBimodule R H H M _ _ _ _ _ _ _ _ _ toHomRightComodule.toHomModule
  coactRight_hsmulLeft : let _ := toHomRightComodule; let _ := toHomBimodule
    ∀ (h : H) (m : M), coactRight (R := R) (C := H) (hsmulLeft R h m) =
      hsmulLeft R (comul (R := R) h) (coactRight (R := R) (C := H) m)
  coactRight_hsmulRight : let _ := toHomRightComodule; let _ := toHomBimodule
    ∀ (m : M) (h : H), coactRight (R := R) (C := H) (hsmulRight R m h) =
      hsmulRight R (coactRight (R := R) (C := H) m) (comul (R := R) h)

/-- A bicovariant Hom-bimodule over a monoidal Hom-bialgebra `H`. -/
class BicovariantBimodule (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] [AddCommGroup M] [Module R M] where
  /-- Underlying left-covariant Hom-bimodule structure. -/
  toLeftCovariantBimodule : LeftCovariantBimodule R H M
  /-- Right `H`-Hom-coaction map `M →ₗ[R] M ⊗[R] H`. -/
  coactRight : M →ₗ[R] M ⊗[R] H
  coactRight_twist : let _ := toLeftCovariantBimodule.toHomLeftComodule
    coactRight.comp (twist (R := R) (M := M)).toLinearMap = (TensorProduct.map (twist (R := R)
      (M := M)).toLinearMap (twist (R := R) (M := H)).toLinearMap).comp coactRight
  hom_coassoc_right : let _ := toLeftCovariantBimodule.toHomLeftComodule
    (TensorProduct.assoc R M H H).toLinearMap.comp
        ((TensorProduct.map coactRight (twistInv (R := R) (M := H)).toLinearMap).comp coactRight) =
      (TensorProduct.map (twistInv (R := R) (M := M)).toLinearMap (comul (R := R))).comp coactRight
  counit_coactRight : let _ := toLeftCovariantBimodule.toHomLeftComodule
    (TensorProduct.rid R M).toLinearMap.comp ((TensorProduct.map .id
      (counit (R := R) (C := H))).comp coactRight) = (twistInv (R := R) (M := M)).toLinearMap
  coactRight_hsmulLeft : let _ := toLeftCovariantBimodule.toHomLeftComodule
    let _ := toLeftCovariantBimodule.toHomBimodule; ∀ (h : H) (m : M), coactRight
      (hsmulLeft R h m) = hsmulLeft R (comul (R := R) h) (coactRight m)
  coactRight_hsmulRight : let _ := toLeftCovariantBimodule.toHomLeftComodule
    let _ := toLeftCovariantBimodule.toHomBimodule; ∀ (m : M) (h : H), coactRight
      (hsmulRight R m h) = hsmulRight R (coactRight m) (comul (R := R) h)
  coactLeft_coactRight : let _ := toLeftCovariantBimodule.toHomLeftComodule
    ∀ (m : M), (TensorProduct.map .id coactRight) (coactLeft (R := R) (C := H) m) =
      (assoc R H M H) ((TensorProduct.map (coactLeft (R := R) (C := H)) .id) (coactRight m))

section CoercionInstances
variable {R H M : Type*} {_ : CommRing R} {_ : AddCommGroup H} {_ : Module R H}
  {_ : MonoidalHomBialgebra R H} {_ : AddCommGroup M} {_ : Module R M}
instance instHomLeftComoduleOfLeftCovariant [h : LeftCovariantBimodule R H M] :
    HomLeftComodule R H M := h.toHomLeftComodule

instance instHomBimoduleOfLeftCovariant [h : LeftCovariantBimodule R H M] :
    @HomBimodule R H H M _ _ _ _ _ _ _ _ _ h.toHomLeftComodule.toHomModule := h.toHomBimodule

instance instHomRightComoduleOfRightCovariant [h : RightCovariantBimodule R H M] :
    HomRightComodule R H M := h.toHomRightComodule

instance instHomBimoduleOfRightCovariant [h : RightCovariantBimodule R H M] :
    @HomBimodule R H H M _ _ _ _ _ _ _ _ _ h.toHomRightComodule.toHomModule := h.toHomBimodule

instance instLeftCovariantBimoduleOfBicovariant [h : BicovariantBimodule R H M] :
    LeftCovariantBimodule R H M := h.toLeftCovariantBimodule

instance instRightCovariantBimoduleOfBicovariant [h : BicovariantBimodule R H M] :
    RightCovariantBimodule R H M where
  toHomRightComodule :=
    { toHomModule := h.toLeftCovariantBimodule.toHomLeftComodule.toHomModule
      coactRight := h.coactRight, coactRight_twist := h.coactRight_twist
      hom_coassoc_right := h.hom_coassoc_right, counit_coactRight := h.counit_coactRight }
  toHomBimodule := h.toLeftCovariantBimodule.toHomBimodule
  coactRight_hsmulLeft := h.coactRight_hsmulLeft; coactRight_hsmulRight := h.coactRight_hsmulRight
end CoercionInstances

section CovariantBimoduleBasic
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
  [AddCommGroup M] [Module R M]
@[simp] theorem coactLeft_hsmulLeft [LeftCovariantBimodule R H M] (h : H) (m : M) :
    coactLeft (R := R) (C := H) (hsmulLeft R h m) = hsmulLeft R (comul (R := R) h)
      (coactLeft (R := R) (C := H) m) := LeftCovariantBimodule.coactLeft_hsmulLeft h m

@[simp] theorem coactLeft_hsmulRight [LeftCovariantBimodule R H M] (m : M) (h : H) :
    coactLeft (R := R) (C := H) (hsmulRight R m h) = hsmulRight R (coactLeft (R := R) (C := H) m)
      (comul (R := R) h) := LeftCovariantBimodule.coactLeft_hsmulRight m h

@[simp] theorem coactRight_hsmulLeft [RightCovariantBimodule R H M] (h : H) (m : M) :
    coactRight (R := R) (C := H) (hsmulLeft R h m) = hsmulLeft R (comul (R := R) h)
      (coactRight (R := R) (C := H) m) := RightCovariantBimodule.coactRight_hsmulLeft h m

@[simp] theorem coactRight_hsmulRight [RightCovariantBimodule R H M] (m : M) (h : H) :
    coactRight (R := R) (C := H) (hsmulRight R m h) = hsmulRight R (coactRight (R := R) (C := H) m)
      (comul (R := R) h) := RightCovariantBimodule.coactRight_hsmulRight m h

/-- Elementwise Hom-bicomodule compatibility in a `BicovariantBimodule`. -/
theorem coactLeft_coactRight_apply [BicovariantBimodule R H M] (m : M) :
    (TensorProduct.map .id (coactRight (R := R) (C := H))) (coactLeft (R := R) (C := H) m) =
      (assoc R H M H) ((TensorProduct.map (coactLeft (R := R) (C := H)) .id)
        (coactRight (R := R) (C := H) m)) := BicovariantBimodule.coactLeft_coactRight m

theorem coactLeft_coactRight_comp [BicovariantBimodule R H M] :
    (TensorProduct.map .id (coactRight (R := R) (C := H) (M := M))).comp (coactLeft (R := R)
      (C := H)) = (assoc R H M H).toLinearMap.comp ((TensorProduct.map (coactLeft (R := R)
      (C := H)) .id).comp (coactRight (R := R))) := LinearMap.ext coactLeft_coactRight_apply

theorem coactLeft_map_coactRight_of_mem_leftCoinvariants [BicovariantBimodule R H M] {m : M}
    (hm : m ∈ leftCoinvariants R H M) : (TensorProduct.map (coactLeft (R := R) (C := H)) .id)
      (coactRight (R := R) (C := H) m) = (assoc R H M H).symm (one (R := R) ⊗ₜ[R]
        coactRight (R := R) (C := H) (twistInv (R := R) m)) := (assoc R H M H).injective <| by
  rw [LinearEquiv.apply_symm_apply, ← coactLeft_coactRight_apply, (mem_leftCoinvariants m).mp hm,
    TensorProduct.map_tmul, LinearMap.id_apply]

theorem coactRight_map_coactLeft_of_mem_rightCoinvariants [BicovariantBimodule R H M] {m : M}
    (hm : m ∈ rightCoinvariants R H M) : (TensorProduct.map .id (coactRight (R := R) (C := H)))
      (coactLeft (R := R) (C := H) m) = (assoc R H M H) (coactLeft (R := R) (C := H)
        (twistInv (R := R) m) ⊗ₜ[R] one (R := R)) := by
  rw [coactLeft_coactRight_apply, (mem_rightCoinvariants m).mp hm,
    TensorProduct.map_tmul, LinearMap.id_apply]

instance instLeftCovariantBimoduleSelf : LeftCovariantBimodule R H H where
  toHomLeftComodule := instHomLeftComoduleSelf; toHomBimodule := instHomBimoduleSelf
  coactLeft_hsmulLeft _ _ := by simp [coactLeft_self, hsmulLeft_self]
  coactLeft_hsmulRight _ _ := by simp [coactLeft_self, hsmulRight_self]

instance instRightCovariantBimoduleSelf : RightCovariantBimodule R H H where
  toHomRightComodule := instHomRightComoduleSelf; toHomBimodule := instHomBimoduleSelf
  coactRight_hsmulLeft _ _ := by simp [coactRight_self, hsmulLeft_self]
  coactRight_hsmulRight _ _ := by simp [coactRight_self, hsmulRight_self]

/-- Every monoidal Hom-bialgebra `H` is a bicovariant Hom-bimodule over itself. -/
instance instBicovariantBimoduleSelf : BicovariantBimodule R H H where
  toLeftCovariantBimodule := instLeftCovariantBimoduleSelf; coactRight := comul (R := R) (C := H)
  coactRight_twist := MonoidalHomCoalgebra.comul_twist (R := R) (C := H)
  hom_coassoc_right := (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := H)).symm
  counit_coactRight := MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)
  coactRight_hsmulLeft _ _ := by simp [hsmulLeft_self]
  coactRight_hsmulRight _ _ := by simp [hsmulRight_self]
  coactLeft_coactRight h := by
    simpa only [coactLeft_self, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      DFunLike.congr_fun (hom_coassoc_left_assoc (R := R) (C := H)) h
end CovariantBimoduleBasic

/-! ### 2. Left covariant Hom-bimodules over a monoidal Hom-Hopf algebra -/

/-- The `M`-valued left coinvariant projection `hlact ∘ (antipode ⊗ id) ∘ coactLeft`. -/
def projLeftVal (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M] :
    M →ₗ[R] M := (hlact (R := R) (A := H)).comp
  ((TensorProduct.map (antipode (R := R)) .id).comp (coactLeft (R := R) (C := H)))

section LeftCovariantHopf
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
theorem projLeftVal_def (m : M) : projLeftVal R H M m = (hlact (R := R))
    ((TensorProduct.map (antipode (R := R)) .id) (coactLeft (R := R) (C := H) m)) := by rfl

theorem isHomMap_projLeftVal : IsHomMap (projLeftVal R H M) := (isHomMap_hlact (R := R)).comp
  (((isHomMap_antipode (R := R)).tensorMap isHomMap_id).comp (isHomMap_coactLeft (R := R)))

@[simp] theorem projLeftVal_twist (m : M) : projLeftVal R H M (twist (R := R) m) =
    twist (R := R) (projLeftVal R H M m) := isHomMap_projLeftVal.map_twist m

@[simp] theorem projLeftVal_twistInv (m : M) : projLeftVal R H M (twistInv (R := R) m) =
    twistInv (R := R) (projLeftVal R H M m) := isHomMap_projLeftVal.map_twistInv m

theorem projLeftVal_eq_self {m : M} (hm : m ∈ leftCoinvariants R H M) : projLeftVal R H M m = m :=
  by rw [projLeftVal_def, (mem_leftCoinvariants m).mp hm]; simp

private lemma conv_antipode_id_apply (h : H) : (mul (R := R)) ((TensorProduct.map
    (antipode (R := R)) .id) (comul (R := R) h)) = counit (R := R) h • one (R := R) :=
  by simpa only [convMul_apply, convOne_apply] using DFunLike.congr_fun
      (convMul_antipode_id (R := R) (H := H)) h

private lemma conv_id_antipode_apply (h : H) : (mul (R := R)) ((TensorProduct.map .id
    (antipode (R := R))) (comul (R := R) h)) = counit (R := R) h • one (R := R) :=
  by simpa only [convMul_apply, convOne_apply] using DFunLike.congr_fun
      (convMul_id_antipode (R := R) (H := H)) h

@[simp] theorem projLeftVal_hsmulLeft (h : H) (m : M) : projLeftVal R H M (hsmulLeft R h m) =
    counit (R := R) h • twist (R := R) (projLeftVal R H M m) := by
  rw [projLeftVal_def, coactLeft_hsmulLeft, projLeftVal_def]
  have hstep (k : H) (z : M) (ch : H ⊗[R] H) : (hlact (R := R)) ((TensorProduct.map
      (antipode (R := R)) .id) (hsmulLeft R ch (k ⊗ₜ[R] z))) = hsmulLeft R
      (twist (R := R) (antipode (R := R) k)) (hsmulLeft R (twistInv (R := R)
        ((mul (R := R)) ((TensorProduct.map (antipode (R := R)) .id) ch))) z) := by
    induction ch using TensorProduct.inductionOn with
    | tmul h₁ _ => simp only [hsmulLeft_tmul, hsmulLeft_self, TensorProduct.map_tmul,
        LinearMap.id_apply, hlact_tmul, antipode_hmul, ← hmul_def]; rw [hmul_hsmulLeft,
        ← twistInv_hsmulLeft, hsmulLeft_hsmulLeft (antipode (R := R) h₁), hmul_twistInv,
        twist_twistInv] | add _ _ hx hy => simp only [add_hsmulLeft, map_add, hx, hy, hsmulLeft_add]
  induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul k z => simp [hstep k z (comul (R := R) h), conv_antipode_id_apply h, map_smul,
      smul_hsmulLeft, hsmulLeft_smul, twist_hsmulLeft]
  | add _ _ hx hy => simp only [hsmulLeft_add, map_add, smul_add, hx, hy]

/-- Left reconstruction formula: `m_{(-1)} · projLeftVal m_{(0)} = m`. -/
@[simp] theorem reconstruct_left (m : M) : (hlact (R := R))
    ((TensorProduct.map .id (projLeftVal R H M)) (coactLeft (R := R) (C := H) m)) = m := by
  let T : H ⊗[R] (H ⊗[R] M) →ₗ[R] M := (hlact (R := R)).comp
    (TensorProduct.map .id ((hlact (R := R)).comp (TensorProduct.map (antipode (R := R)) .id)))
  have hL : (hlact (R := R)).comp (TensorProduct.map .id (projLeftVal R H M)) =
      T.comp (TensorProduct.map .id (coactLeft (R := R) (C := H))) :=
    TensorProduct.ext' fun _ _ ↦ by simp [T, projLeftVal_def]
  have hT : T.comp (assoc R H H M).toLinearMap = (hlact (R := R)).comp (TensorProduct.map
      ((mul (R := R)).comp (TensorProduct.map .id (antipode (R := R)))) .id) :=
    TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp [T, assoc_tmul, ← twistInv_def, ← hmul_def, hmul_hsmulLeft]
  have hm : ((hlact (R := R)).comp (TensorProduct.map ((mul (R := R)).comp (TensorProduct.map .id
      (antipode (R := R)))) .id)).comp (TensorProduct.map (comul (R := R) (C := H)) .id) =
      (HomModule.lid R M).toLinearMap.comp (TensorProduct.map (counit (R := R) (C := H)) .id) :=
    TensorProduct.ext' fun _ _ ↦ by simp [conv_id_antipode_apply, hlact_tmul]
  exact DFunLike.congr_fun (by rw [hL, LinearMap.comp_assoc, hom_coassoc_left_assoc,
    ← LinearMap.comp_assoc, hT, ← LinearMap.comp_assoc, hm, LinearMap.comp_assoc,
    lid_counit_coactLeft] : ((hlact (R := R)).comp (TensorProduct.map .id
      (projLeftVal R H M))).comp (coactLeft (R := R) (C := H)) = .id) m

private noncomputable def leftCoinvAux (z : M) : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] M :=
  let γ := (twist (R := R) (M := H)).toLinearMap
  (TensorProduct.map (γ.comp ((mul (R := R)).comp (TensorProduct.map (antipode (R := R)) .id)))
    ((hlact (R := R)).comp (((TensorProduct.mk R H M).flip (twistInv (R := R) z)).comp
      ((antipode (R := R)).comp γ)))).comp (TensorProduct.comm R H (H ⊗[R] H)).toLinearMap

private lemma leftCoinvAux_assoc {z : M} (ch : H ⊗[R] H) : ((hlact (R := R)).comp
    (TensorProduct.map ((comul (R := R)).comp (antipode (R := R))) .id)) ((assoc R H H M)
      (ch ⊗ₜ[R] z)) = leftCoinvAux (R := R) z ((TensorProduct.assoc R H H H) ((TensorProduct.map
        (comul (R := R)) (twistInv (R := R)).toLinearMap) ch)) := by
  induction ch using TensorProduct.inductionOn with
  | tmul k₁ _ =>
    have htw := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H))
      (antipode (R := R) k₁)
    simp only [assoc_tmul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      antipode_twist_apply, ← twistInv_def, hlact_tmul, LinearEquiv.coe_toLinearMap] at htw ⊢
    rw [htw, comul_antipode]; induction comul (R := R) k₁ using TensorProduct.inductionOn with
    | tmul _ _ => simp [leftCoinvAux, hsmulLeft_tmul, hsmulLeft_self, ← hmul_def, ← hmul_twist,
        antipode_twist_apply]
    | add _ _ hx hy => simp only [map_add, add_hsmulLeft, TensorProduct.add_tmul, hx, hy]
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- Every value `projLeftVal R H M m` lies in `leftCoinvariants R H M`. -/
theorem projLeftVal_mem_leftCoinvariants (m : M) : projLeftVal R H M m ∈ leftCoinvariants R H M :=
  (mem_leftCoinvariants _).mpr <| by
  have hLHS : coactLeft (R := R) (C := H) (projLeftVal R H M m) = ((hlact (R := R)).comp
      (TensorProduct.map ((comul (R := R)).comp (antipode (R := R))) .id)) ((TensorProduct.map .id
        (coactLeft (R := R))) (coactLeft (R := R) (C := H) m)) := by
    rw [projLeftVal_def]
    induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
    | tmul _ _ => simp [coactLeft_hsmulLeft] | add _ _ hx hy => simp only [map_add, hx, hy]
  have hco := DFunLike.congr_fun (hom_coassoc_left_assoc (R := R) (C := H) (M := M)) m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco
  rw [hLHS, hco, projLeftVal_def]
  induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul k z =>
    have hF (x : H ⊗[R] H) : leftCoinvAux z ((TensorProduct.map (twistInv (R := R)).toLinearMap
        (comul (R := R))) x) = one (R := R) ⊗ₜ[R] hsmulLeft R (antipode (R := R)
          ((TensorProduct.rid R H) ((TensorProduct.map .id (counit (R := R))) x)))
          (twistInv (R := R) z) := by induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp [leftCoinvAux, conv_antipode_id_apply, map_smul, TensorProduct.smul_tmul',
          smul_hsmulLeft]
      | add _ _ hx hy => simp only [map_add, add_hsmulLeft, TensorProduct.tmul_add, hx, hy]
    have hcok := congrArg (leftCoinvAux (R := R) z) (hom_coassoc_apply (R := R) (C := H) k)
    have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      LinearMap.id_apply, hlact_tmul] at hcok hr hF ⊢
    exact (leftCoinvAux_assoc (comul (R := R) k)).trans <| hcok.symm.trans <|
      (hF (comul (R := R) k)).trans (by rw [hr, antipode_twistInv_apply, twistInv_hsmulLeft])
  | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
end LeftCovariantHopf

/-- The `R`-linear left coinvariant retraction `M →ₗ[R] leftCoinvariants R H M`. -/
def projLeft (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M] :
    M →ₗ[R] leftCoinvariants R H M :=
  (projLeftVal R H M).codRestrict (leftCoinvariants R H M) projLeftVal_mem_leftCoinvariants

section LeftCovariantProjAPI
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M]
@[simp] theorem coe_projLeft (m : M) :
    ((projLeft R H M m : leftCoinvariants R H M) : M) = projLeftVal R H M m := by rfl

@[simp] theorem projLeft_coe (u : leftCoinvariants R H M) : projLeft R H M (u : M) = u :=
  Subtype.ext (projLeftVal_eq_self u.property)

theorem isHomMap_projLeft : IsHomMap (projLeft R H M) :=
  (isHomMap_iff _).mpr fun m ↦ Subtype.ext (projLeftVal_twist m)

@[simp] theorem projLeft_twist (m : M) : projLeft R H M (twist (R := R) m) =
    twist (R := R) (projLeft R H M m) := isHomMap_projLeft.map_twist m

@[simp] theorem projLeft_twistInv (m : M) : projLeft R H M (twistInv (R := R) m) =
    twistInv (R := R) (projLeft R H M m) := isHomMap_projLeft.map_twistInv m

@[simp] theorem projLeft_hsmulLeft (h : H) (m : M) : projLeft R H M (hsmulLeft R h m) =
    counit (R := R) h • twist (R := R) (projLeft R H M m) := Subtype.ext (projLeftVal_hsmulLeft h m)

@[simp] theorem projLeftVal_projLeftVal_hsmulRight (m : M) (h : H) :
    projLeftVal R H M (hsmulRight R (projLeftVal R H M m) h) =
      projLeftVal R H M (hsmulRight R m h) := by
  have hlid := DFunLike.congr_fun (lid_counit_coactLeft (R := R) (C := H) (M := M)) m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at hlid
  have h1 := congrArg (fun x : M ↦ projLeftVal R H M (hsmulRight R (projLeftVal R H M x) h)) hlid
  have h2 := congrArg (fun x : M ↦ projLeftVal R H M (hsmulRight R x h))
    (reconstruct_left (R := R) (H := H) m)
  rw [← h1, ← h2]; induction coactLeft (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.map_tmul, LinearMap.id_apply, HomModule.lid_tmul,
      hlact_tmul, hsmulRight_hsmulLeft, projLeftVal_hsmulLeft, map_smul, smul_hsmulRight,
      counit_twist_apply]; exact congrArg (_ • ·) ((congrArg (fun z ↦ projLeftVal R H M
      (hsmulRight R z h)) (projLeftVal_twist _)).trans ((congrArg (projLeftVal R H M) ((congrArg
        (hsmulRight R _) (twist_twistInv (R := R) h).symm).trans (twist_hsmulRight _ _))).trans
          (projLeftVal_twist _))) | add _ _ hx hy => simp only [map_add, add_hsmulRight, hx, hy]

/-- Induced right `H`-Hom-module structure (`u ◁ h = projLeft (u · h)`) on
`leftCoinvariants R H M`. -/
instance instHomRightModuleLeftCoinvariants : HomRightModule R H (leftCoinvariants R H M) where
  hract := (projLeft R H M).comp ((hract (R := R)).comp
    (TensorProduct.map (leftCoinvariants R H M).subtype .id))
  hract_twist _ _ := Subtype.ext <| by simp [hract_tmul, twist_coe_subtype]
  hom_hract_mul _ _ _ := Subtype.ext <| by
    simp [hract_tmul, twist_coe_subtype, twist_hsmulRight_hmul]
  hract_one _ := Subtype.ext <| by simp [hract_tmul, twist_coe_subtype]

@[simp] theorem coe_hsmulRight_leftCoinvariants (u : leftCoinvariants R H M) (h : H) :
    ((hsmulRight R u h : leftCoinvariants R H M) : M) =
      projLeftVal R H M (hsmulRight R (u : M) h) := by
  rw [hsmulRight_def]; change ((projLeft R H M (hract (R := R) ((u : M) ⊗ₜ[R] h)) : _) : M) = _
  rw [coe_projLeft, hract_tmul]

/-- Right `H`-action on `u : leftCoinvariants R H M`: `u · g = ∑ twist g₁ · (twistInv u ◁ g₂)`. -/
theorem coe_leftCoinvariants_hsmulRight (u : leftCoinvariants R H M) (g : H) :
    hsmulRight R (u : M) g = (hlact (R := R)) ((TensorProduct.map (twist (R := R)).toLinearMap
        ((leftCoinvariants R H M).subtype.comp ((hract (R := R)).comp (TensorProduct.mk R _ H
          (twistInv (R := R) u))))) (comul (R := R) g)) := by
  conv_lhs => rw [← reconstruct_left (R := R) (H := H) (hsmulRight R (u : M) g)]
  rw [coactLeft_hsmulRight, (mem_leftCoinvariants (u : M)).mp u.property]
  induction comul (R := R) g using TensorProduct.inductionOn with
  | tmul _ _ => simp [hsmulRight_tmul, hsmulRight_self, hract_tmul, twistInv_coe_subtype]
  | add _ _ hx hy => simp only [hsmulRight_add, map_add, hx, hy]

/-- Bimodule right `H`-action on `g' · u` for `u : leftCoinvariants R H M`. -/
theorem hsmulRight_hsmulLeft_coe_leftCoinvariants (g' : H) (u : leftCoinvariants R H M) (g : H) :
    hsmulRight R (hsmulLeft R g' (u : M)) g = (hlact (R := R)) ((TensorProduct.map
      ((mul (R := R)).comp (TensorProduct.mk R H H g')) ((leftCoinvariants R H M).subtype.comp
        ((hract (R := R)).comp (TensorProduct.mk R _ H u)))) (comul (R := R) g)) := by
  rw [hsmulRight_hsmulLeft, coe_leftCoinvariants_hsmulRight]
  have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw; rw [htw]
  induction comul (R := R) g using TensorProduct.inductionOn with
  | tmul _ _ => simp [hract_tmul, ← hmul_def, hlact_tmul, twistInv_hsmulRight,
      twistInv_coe_subtype, hmul_hsmulLeft]
  | add _ _ hx hy => simp only [map_add, hsmulLeft_add, hx, hy]

/-- Canonical free left `H`-Hom-module structure on `H ⊗[R] leftCoinvariants R H M`. -/
instance instHomLeftModuleTensorLeftCoinvariants :
    HomLeftModule R H (H ⊗[R] leftCoinvariants R H M) where
  hlact := (TensorProduct.map (mul (R := R)) .id).comp (assoc R H H _).symm.toLinearMap
  hlact_twist h z := (((isHomMap_mul (R := R)).tensorMap isHomMap_id).comp
    isHomMap_assoc_symm).map_twist (h ⊗ₜ[R] z)
  hom_mul_hlact _ _ z := by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [twist_tmul, assoc_symm_tmul, ← twistInv_def, ← hmul_def, ← hmul_twistInv,
        ← hom_assoc] | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  one_hlact z := by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [assoc_symm_tmul, ← twistInv_def, ← hmul_def]
    | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

@[simp] theorem hsmulLeft_tensor_leftCoinvariants_tmul (h k : H) (u : leftCoinvariants R H M) :
    hsmulLeft R h (k ⊗ₜ[R] u) = hmul R (twistInv (R := R) h) k ⊗ₜ[R] twist (R := R) u := by
  rw [hsmulLeft_def, hmul_def]; rfl
end LeftCovariantProjAPI

/-- Fundamental structure isomorphism `H ⊗[R] leftCoinvariants R H M ≃ₗ[R] M`. -/
def equivLeftCoinvariants (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [LeftCovariantBimodule R H M] :
    H ⊗[R] leftCoinvariants R H M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap
    ((hlact (R := R)).comp (TensorProduct.map .id (leftCoinvariants R H M).subtype))
    ((TensorProduct.map .id (projLeft R H M)).comp (coactLeft (R := R) (C := H)))
    (LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← LinearMap.comp_apply (TensorProduct.map .id _), ← TensorProduct.map_comp,
        LinearMap.id_comp, (LinearMap.ext coe_projLeft : (leftCoinvariants R H M).subtype.comp
          (projLeft R H M) = projLeftVal R H M)]; exact reconstruct_left m)
    (TensorProduct.ext' fun h u ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Submodule.subtype_apply, hlact_tmul, coactLeft_hsmulLeft,
        (mem_leftCoinvariants _).mp u.property]
      have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hr
      conv_rhs => rw [← twist_twistInv (R := R) h, ← hr]
      induction comul (R := R) h using TensorProduct.inductionOn with
      | tmul _ _ => simp [hsmulLeft_tmul, hsmulLeft_self, ← twistInv_coe_subtype,
          ← TensorProduct.smul_tmul', map_smul]
      | add _ _ hx hy => simp only [add_hsmulLeft, map_add, TensorProduct.add_tmul, hx, hy])

section LeftCovariantEquivAPI
variable {R H M N : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M]
@[simp] theorem equivLeftCoinvariants_tmul [LeftCovariantBimodule R H M] (h : H)
    (u : leftCoinvariants R H M) :
    equivLeftCoinvariants R H M (h ⊗ₜ[R] u) = hsmulLeft R h (u : M) := by rw [← hlact_tmul]; rfl

@[simp] theorem equivLeftCoinvariants_symm_apply [LeftCovariantBimodule R H M] (m : M) :
    (equivLeftCoinvariants R H M).symm m =
      (TensorProduct.map .id (projLeft R H M)) (coactLeft (R := R) (C := H) m) := by rfl

theorem isHomMap_equivLeftCoinvariants [LeftCovariantBimodule R H M] :
    IsHomMap (equivLeftCoinvariants R H M).toLinearMap :=
  (isHomMap_hlact (R := R)).comp (isHomMap_id.tensorMap (isHomMap_subtype _))

theorem isHomMap_equivLeftCoinvariants_symm [LeftCovariantBimodule R H M] :
    IsHomMap (equivLeftCoinvariants R H M).symm.toLinearMap :=
  (isHomMap_id.tensorMap (isHomMap_projLeft (R := R))).comp (isHomMap_coactLeft (R := R))

/-- `equivLeftCoinvariants` is left `H`-Hom-linear. -/
theorem isHomLeftLinear_equivLeftCoinvariants [LeftCovariantBimodule R H M] :
    IsHomLeftLinear R H (equivLeftCoinvariants R H M).toLinearMap :=
  (isHomLeftLinear_iff _).mpr ⟨isHomMap_equivLeftCoinvariants, fun _ z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [hsmulLeft_tensor_leftCoinvariants_tmul, twist_coe_subtype,
        hsmulLeft_hsmulLeft] | add _ _ hx hy => simp only [hsmulLeft_add, map_add, hx, hy]⟩

theorem isHomLeftLinear_equivLeftCoinvariants_symm [LeftCovariantBimodule R H M] :
    IsHomLeftLinear R H (equivLeftCoinvariants R H M).symm.toLinearMap :=
  (isHomLeftLinear_iff _).mpr ⟨isHomMap_equivLeftCoinvariants_symm, fun h m ↦
    (equivLeftCoinvariants R H M).injective <| by simpa only [LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using (isHomLeftLinear_equivLeftCoinvariants.map_hsmulLeft h
        ((equivLeftCoinvariants R H M).symm m)).symm⟩

private def balancedFreeLeftFwd [HomModule R M] [HomRightModule R H M] [AddCommGroup N]
    [Module R N] [LeftCovariantBimodule R H N] : M →ₗ[R] (H ⊗[R] leftCoinvariants R H N) →ₗ[R]
    M ⊗[R] leftCoinvariants R H N := TensorProduct.curry ((TensorProduct.map (hract (R := R))
      .id).comp (assoc R M H (leftCoinvariants R H N)).symm.toLinearMap)

private def balancedTensorFreeRight [HomModule R M] [HomRightModule R H M]
    [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N] :
    BalancedTensor R H M (H ⊗[R] leftCoinvariants R H N) ≃ₗ[R] M ⊗[R] leftCoinvariants R H N :=
  LinearEquiv.ofLinearMap
    (BalancedTensor.lift (balancedFreeLeftFwd (R := R) (H := H) (M := M) (N := N)) fun _ _ z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [balancedFreeLeftFwd, twistInv_tmul, assoc_symm_tmul, ← twistInv_def,
          hsmulLeft_tensor_leftCoinvariants_tmul, hract_tmul, ← twistInv_hsmulRight,
          hsmulRight_hsmulRight] | add _ _ hx hy => simp only [map_add, hsmulLeft_add, hx, hy])
    (TensorProduct.lift <| LinearMap.mk₂ R (fun (m : M) (u : leftCoinvariants R H N) ↦
        BalancedTensor.tmul R H m (one (R := R) ⊗ₜ[R] twistInv (R := R) u))
      (fun _ _ _ ↦ BalancedTensor.add_tmul _ _ _) (fun _ _ _ ↦ BalancedTensor.smul_tmul _ _ _)
      (fun _ _ _ ↦ by simp only [map_add, TensorProduct.tmul_add, BalancedTensor.tmul_add])
      (fun _ _ _ ↦ by simp only [map_smul, TensorProduct.tmul_smul, BalancedTensor.tmul_smul]))
    (TensorProduct.ext' fun _ _ ↦ by simp [balancedFreeLeftFwd, assoc_symm_tmul, ← twistInv_def,
      hract_tmul])
    (BalancedTensor.ext fun m z ↦ by induction z using TensorProduct.inductionOn with
      | tmul k u => simpa [balancedFreeLeftFwd, LinearEquiv.coe_toLinearMap, assoc_symm_tmul,
          ← twistInv_def, hract_tmul, twist_tmul, hsmulLeft_tensor_leftCoinvariants_tmul] using
          (BalancedTensor.tmul_hsmulLeft (R := R) (A := H) m k
            (one (R := R) ⊗ₜ[R] twistInv (R := R) u : H ⊗[R] leftCoinvariants R H N)).symm
      | add _ _ hx hy => simp only [map_add, BalancedTensor.tmul_add, hx, hy])

private def balancedEquivFreeLeft [HomModule R M] [HomRightModule R H M] [AddCommGroup N]
    [Module R N] [LeftCovariantBimodule R H N] : BalancedTensor R H M N ≃ₗ[R] BalancedTensor R H
    M (H ⊗[R] leftCoinvariants R H N) := LinearEquiv.ofLinearMap
  (BalancedTensor.map (R := R) (A := H) .id (equivLeftCoinvariants R H N).symm.toLinearMap
    isHomRightLinear_id isHomLeftLinear_equivLeftCoinvariants_symm)
  (BalancedTensor.map (R := R) (A := H) .id (equivLeftCoinvariants R H N).toLinearMap
    isHomRightLinear_id isHomLeftLinear_equivLeftCoinvariants)
  (BalancedTensor.ext fun _ _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    BalancedTensor.map_tmul, LinearMap.id_apply, LinearEquiv.symm_apply_apply])
  (BalancedTensor.ext fun _ _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    BalancedTensor.map_tmul, LinearMap.id_apply, LinearEquiv.apply_symm_apply])
end LeftCovariantEquivAPI

/-- Balanced tensor reduction `BalancedTensor R H M N ≃ₗ[R] M ⊗[R] leftCoinvariants R H N`. -/
def balancedEquivLeftCoinvariants (R H M N : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R H M]
    [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N] :
    BalancedTensor R H M N ≃ₗ[R] M ⊗[R] leftCoinvariants R H N :=
  (balancedEquivFreeLeft (R := R) (H := H) (M := M) (N := N)).trans
    (balancedTensorFreeRight (R := R) (H := H) (M := M) (N := N))

section BalancedLeftAPI
variable {R H M N : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R H M]
  [AddCommGroup N] [Module R N] [LeftCovariantBimodule R H N]
theorem balancedEquivLeftCoinvariants_tmul (m : M) (n : N) :
    balancedEquivLeftCoinvariants R H M N (BalancedTensor.tmul R H m n) =
      (TensorProduct.map (hract (R := R)) (projLeft R H N))
        ((assoc R M H N).symm (m ⊗ₜ[R] coactLeft (R := R) (C := H) n)) := by
  change (balancedTensorFreeRight (R := R) (H := H) (M := M) (N := N)) (BalancedTensor.map .id
    (equivLeftCoinvariants R H N).symm.toLinearMap _ _ (BalancedTensor.tmul R H m n)) = _
  rw [BalancedTensor.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
    equivLeftCoinvariants_symm_apply]
  induction coactLeft (R := R) (C := H) n using TensorProduct.inductionOn with
  | tmul _ _ => simp [balancedTensorFreeRight, balancedFreeLeftFwd, assoc_symm_tmul, ← twistInv_def]
  | add _ _ hx hy => simp only [BalancedTensor.tmul_add, map_add, TensorProduct.tmul_add, hx, hy]

@[simp] theorem balancedEquivLeftCoinvariants_symm_tmul (m : M) (u : leftCoinvariants R H N) :
    (balancedEquivLeftCoinvariants R H M N).symm (m ⊗ₜ[R] u) =
      BalancedTensor.tmul R H m (u : N) := by
  change BalancedTensor.map .id (equivLeftCoinvariants R H N).toLinearMap _ _
    ((balancedTensorFreeRight (R := R) (H := H) (M := M) (N := N)).symm (m ⊗ₜ[R] u)) = _
  simp [balancedTensorFreeRight, BalancedTensor.map_tmul]

@[simp] theorem balancedEquivLeftCoinvariants_tmul_coe (m : M) (u : leftCoinvariants R H N) :
    balancedEquivLeftCoinvariants R H M N (BalancedTensor.tmul R H m (u : N)) = m ⊗ₜ[R] u := by
  rw [← balancedEquivLeftCoinvariants_symm_tmul, LinearEquiv.apply_symm_apply]

theorem isHomMap_balancedEquivLeftCoinvariants :
    IsHomMap (balancedEquivLeftCoinvariants R H M N).toLinearMap :=
  (BalancedTensor.isHomMap_lift _ _ fun _ z ↦ by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [balancedFreeLeftFwd, twist_tmul, assoc_symm_tmul, ← twistInv_def,
        hract_tmul, ← twist_hsmulRight]
    | add _ _ hx hy => simp only [map_add, hx, hy]).comp (BalancedTensor.isHomMap_map _ _ _ _)

theorem isHomMap_balancedEquivLeftCoinvariants_symm : IsHomMap
    (balancedEquivLeftCoinvariants R H M N).symm.toLinearMap := (isHomMap_def _).mpr <|
  TensorProduct.ext' fun _ _ ↦ by simp [twist_tmul, twist_coe_subtype, BalancedTensor.twist_tmul]
end BalancedLeftAPI

/-! ### 3. Right covariant Hom-bimodules over a monoidal Hom-Hopf algebra -/

/-- The `M`-valued right coinvariant projection `hract ∘ (id ⊗ antipode) ∘ coactRight`. -/
def projRightVal (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M] :
    M →ₗ[R] M := (hract (R := R) (A := H)).comp
  ((TensorProduct.map .id (antipode (R := R))).comp (coactRight (R := R) (C := H)))

section RightCovariantHopf
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M]
theorem projRightVal_def (m : M) : projRightVal R H M m = (hract (R := R))
    ((TensorProduct.map .id (antipode (R := R))) (coactRight (R := R) (C := H) m)) := by rfl

theorem isHomMap_projRightVal : IsHomMap (projRightVal R H M) := (isHomMap_hract (R := R)).comp
  ((isHomMap_id.tensorMap (isHomMap_antipode (R := R))).comp (isHomMap_coactRight (R := R)))

@[simp] theorem projRightVal_twist (m : M) : projRightVal R H M (twist (R := R) m) =
    twist (R := R) (projRightVal R H M m) := isHomMap_projRightVal.map_twist m

@[simp] theorem projRightVal_twistInv (m : M) : projRightVal R H M (twistInv (R := R) m) =
    twistInv (R := R) (projRightVal R H M m) := isHomMap_projRightVal.map_twistInv m

theorem projRightVal_eq_self {m : M} (hm : m ∈ rightCoinvariants R H M) :
    projRightVal R H M m = m := by rw [projRightVal_def, (mem_rightCoinvariants m).mp hm]; simp

@[simp] theorem projRightVal_hsmulRight (m : M) (h : H) : projRightVal R H M (hsmulRight R m h) =
    counit (R := R) h • twist (R := R) (projRightVal R H M m) := by
  rw [projRightVal_def, coactRight_hsmulRight, projRightVal_def]
  have hstep (z : M) (k : H) (ch : H ⊗[R] H) : (hract (R := R)) ((TensorProduct.map .id
      (antipode (R := R))) (hsmulRight R (z ⊗ₜ[R] k) ch)) = hsmulRight R (hsmulRight R z
        (twistInv (R := R) ((mul (R := R)) ((TensorProduct.map .id (antipode (R := R))) ch))))
      (twist (R := R) (antipode (R := R) k)) := by
    induction ch using TensorProduct.inductionOn with
    | tmul _ _ => simp only [hsmulRight_tmul, hsmulRight_self, TensorProduct.map_tmul,
        LinearMap.id_apply, hract_tmul, antipode_hmul, ← hmul_def]; rw [hsmulRight_hmul,
        ← twistInv_hsmulRight, hsmulRight_hsmulRight (twistInv (R := R) z), twist_twistInv,
        hmul_twistInv]
    | add _ _ hx hy => simp only [hsmulRight_add, map_add, hx, hy, add_hsmulRight]
  induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul z k => simp [hstep z k (comul (R := R) h), conv_id_antipode_apply h, map_smul,
      hsmulRight_smul, smul_hsmulRight, twist_hsmulRight]
  | add _ _ hx hy => simp only [add_hsmulRight, map_add, smul_add, hx, hy]

/-- Right reconstruction formula: `projRightVal m_{(0)} · m_{(1)} = m`. -/
@[simp] theorem reconstruct_right (m : M) : (hract (R := R))
    ((TensorProduct.map (projRightVal R H M) .id) (coactRight (R := R) (C := H) m)) = m := by
  let T : (M ⊗[R] H) ⊗[R] H →ₗ[R] M := (hract (R := R)).comp
    (TensorProduct.map ((hract (R := R)).comp (TensorProduct.map .id (antipode (R := R)))) .id)
  have hR : (hract (R := R)).comp (TensorProduct.map (projRightVal R H M) .id) =
      T.comp (TensorProduct.map (coactRight (R := R) (C := H)) .id) :=
    TensorProduct.ext' fun _ _ ↦ by simp [T, projRightVal_def]
  have hT : T.comp (assoc R M H H).symm.toLinearMap = (hract (R := R)).comp (TensorProduct.map .id
      ((mul (R := R)).comp (TensorProduct.map (antipode (R := R)) .id))) :=
    TensorProduct.ext' fun _ ch ↦ by induction ch using TensorProduct.inductionOn with
      | tmul _ _ => simpa [T, assoc_symm_tmul, ← twistInv_def, hract_tmul, ← hmul_def] using
          (hsmulRight_hmul _ _ _).symm
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  have hco : (TensorProduct.map (coactRight (R := R) (C := H)) .id).comp (coactRight (R := R)) =
      (assoc R M H H).symm.toLinearMap.comp ((TensorProduct.map .id (comul (R := R))).comp
        (coactRight (R := R) (C := H))) := by rw [hom_coassoc_right_assoc, ← LinearMap.comp_assoc,
      (LinearMap.ext (assoc R M H H).symm_apply_apply : (assoc R M H H).symm.toLinearMap.comp
        (assoc R M H H).toLinearMap = .id), LinearMap.id_comp]
  have hm : ((hract (R := R)).comp (TensorProduct.map .id ((mul (R := R)).comp (TensorProduct.map
      (antipode (R := R)) .id)))).comp (TensorProduct.map .id (comul (R := R) (C := H))) =
      (HomModule.rid R M).toLinearMap.comp (TensorProduct.map .id (counit (R := R) (C := H))) :=
    TensorProduct.ext' fun _ _ ↦ by simp [conv_antipode_id_apply, hract_tmul]
  exact DFunLike.congr_fun (by rw [hR, LinearMap.comp_assoc, hco, ← LinearMap.comp_assoc, hT,
    ← LinearMap.comp_assoc, hm, LinearMap.comp_assoc, rid_coactRight_counit] : ((hract
      (R := R)).comp (TensorProduct.map (projRightVal R H M) .id)).comp
        (coactRight (R := R) (C := H)) = .id) m

private noncomputable def rightCoinvAux (z : M) : (H ⊗[R] H) ⊗[R] H →ₗ[R] M ⊗[R] H :=
  let γ := (twist (R := R) (M := H)).toLinearMap; (TensorProduct.comm R H M).toLinearMap.comp
    (TensorProduct.map (γ.comp ((mul (R := R)).comp (TensorProduct.map .id (antipode (R := R)))))
      ((hract (R := R)).comp ((TensorProduct.mk R M H (twistInv (R := R) z)).comp
        ((antipode (R := R)).comp γ))))

private lemma rightCoinvAux_assoc {z : M} (ch : H ⊗[R] H) : ((hract (R := R)).comp
    (TensorProduct.map .id ((comul (R := R)).comp (antipode (R := R))))) ((assoc R M H H).symm
      (z ⊗ₜ[R] ch)) = rightCoinvAux (R := R) (H := H) z ((TensorProduct.assoc R H H H).symm
        ((TensorProduct.map (twistInv (R := R)).toLinearMap (comul (R := R))) ch)) := by
  induction ch using TensorProduct.inductionOn with
  | tmul _ k₂ =>
    have htw := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H))
      (antipode (R := R) k₂)
    simp only [assoc_symm_tmul, ← twistInv_def, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, antipode_twist_apply, hract_tmul, LinearEquiv.coe_toLinearMap] at htw ⊢
    rw [htw, comul_antipode]; induction comul (R := R) k₂ using TensorProduct.inductionOn with
    | tmul _ _ => simp [rightCoinvAux, hsmulRight_tmul, hsmulRight_self, ← hmul_def, ← hmul_twist,
        antipode_twist_apply]
    | add _ _ hx hy => simp only [map_add, hsmulRight_add, TensorProduct.tmul_add, hx, hy]
  | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- Every value `projRightVal R H M m` lies in `rightCoinvariants R H M`. -/
theorem projRightVal_mem_rightCoinvariants (m : M) :
    projRightVal R H M m ∈ rightCoinvariants R H M := (mem_rightCoinvariants _).mpr <| by
  have hLHS : coactRight (R := R) (C := H) (projRightVal R H M m) = ((hract (R := R)).comp
      (TensorProduct.map .id ((comul (R := R)).comp (antipode (R := R))))) ((TensorProduct.map
        (coactRight (R := R)) .id) (coactRight (R := R) (C := H) m)) := by
    rw [projRightVal_def]
    induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
    | tmul _ _ => simp [coactRight_hsmulRight] | add _ _ hx hy => simp only [map_add, hx, hy]
  have hco := congrArg (assoc R M H H).symm (DFunLike.congr_fun
    (hom_coassoc_right_assoc (R := R) (C := H) (M := M)) m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hco
  rw [hLHS, ← hco, projRightVal_def]
  induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul z k =>
    have hF (x : H ⊗[R] H) : rightCoinvAux (R := R) z ((TensorProduct.map (comul (R := R))
        (twistInv (R := R)).toLinearMap) x) = hsmulRight R (twistInv (R := R) z) (antipode (R := R)
          ((TensorProduct.lid R H) ((TensorProduct.map (counit (R := R)) .id) x))) ⊗ₜ[R]
          one (R := R) := by induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp [rightCoinvAux, conv_id_antipode_apply, map_smul,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | add _ _ hx hy => simp only [map_add, hsmulRight_add, TensorProduct.add_tmul, hx, hy]
    have hcok := congrArg ((rightCoinvAux (R := R) (H := H) z).comp
      (TensorProduct.assoc R H H H).symm.toLinearMap) (hom_coassoc_apply (R := R) (C := H) k)
    have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, hract_tmul] at hcok hl hF ⊢
    exact (rightCoinvAux_assoc (comul (R := R) k)).trans <| hcok.trans <|
      (hF (comul (R := R) k)).trans (by rw [hl, antipode_twistInv_apply, twistInv_hsmulRight])
  | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
end RightCovariantHopf

/-- The `R`-linear right coinvariant retraction `M →ₗ[R] rightCoinvariants R H M`. -/
def projRight (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M] :
    M →ₗ[R] rightCoinvariants R H M :=
  (projRightVal R H M).codRestrict (rightCoinvariants R H M) projRightVal_mem_rightCoinvariants

section RightCovariantProjAPI
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M]
@[simp] theorem coe_projRight (m : M) :
    ((projRight R H M m : rightCoinvariants R H M) : M) = projRightVal R H M m := by rfl

@[simp] theorem projRight_coe (v : rightCoinvariants R H M) : projRight R H M (v : M) = v :=
  Subtype.ext (projRightVal_eq_self v.property)

theorem isHomMap_projRight : IsHomMap (projRight R H M) :=
  (isHomMap_iff _).mpr fun m ↦ Subtype.ext (projRightVal_twist m)

@[simp] theorem projRight_twist (m : M) : projRight R H M (twist (R := R) m) =
    twist (R := R) (projRight R H M m) := isHomMap_projRight.map_twist m

@[simp] theorem projRight_twistInv (m : M) : projRight R H M (twistInv (R := R) m) =
    twistInv (R := R) (projRight R H M m) := isHomMap_projRight.map_twistInv m

@[simp] theorem projRight_hsmulRight (m : M) (h : H) : projRight R H M (hsmulRight R m h) =
    counit (R := R) h • twist (R := R) (projRight R H M m) :=
  Subtype.ext (projRightVal_hsmulRight m h)

@[simp] theorem projRightVal_hsmulLeft_projRightVal (h : H) (m : M) :
    projRightVal R H M (hsmulLeft R h (projRightVal R H M m)) =
      projRightVal R H M (hsmulLeft R h m) := by
  have hrid := DFunLike.congr_fun (rid_coactRight_counit (R := R) (C := H) (M := M)) m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at hrid
  have h1 := congrArg (fun x : M ↦ projRightVal R H M (hsmulLeft R h (projRightVal R H M x))) hrid
  have h2 := congrArg (fun x : M ↦ projRightVal R H M (hsmulLeft R h x))
    (reconstruct_right (R := R) (H := H) m)
  rw [← h1, ← h2]; induction coactRight (R := R) (C := H) m using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.map_tmul, LinearMap.id_apply, HomModule.rid_tmul,
      hract_tmul, hsmulLeft_hsmulRight, projRightVal_hsmulRight, map_smul, hsmulLeft_smul,
      counit_twist_apply]; exact congrArg (_ • ·) ((congrArg (fun z ↦ projRightVal R H M
      (hsmulLeft R h z)) (projRightVal_twist _)).trans ((congrArg (projRightVal R H M) ((congrArg
        (fun a ↦ hsmulLeft R a (twist (R := R) (projRightVal R H M _)))
        (twist_twistInv (R := R) h).symm).trans (twist_hsmulLeft _ _))).trans
          (projRightVal_twist _))) | add _ _ hx hy => simp only [map_add, hsmulLeft_add, hx, hy]

/-- Induced left `H`-Hom-module structure (`h ▷ v = projRight (h · v)`) on
`rightCoinvariants R H M`. -/
instance instHomLeftModuleRightCoinvariants : HomLeftModule R H (rightCoinvariants R H M) where
  hlact := (projRight R H M).comp ((hlact (R := R)).comp
    (TensorProduct.map .id (rightCoinvariants R H M).subtype))
  hlact_twist _ _ := Subtype.ext <| by simp [hlact_tmul, twist_coe_subtype]
  hom_mul_hlact _ _ _ :=
    Subtype.ext <| by simp [hlact_tmul, twist_coe_subtype, hmul_hsmulLeft_twist]
  one_hlact _ := Subtype.ext <| by simp [hlact_tmul, twist_coe_subtype]

@[simp] theorem coe_hsmulLeft_rightCoinvariants (h : H) (v : rightCoinvariants R H M) :
    ((hsmulLeft R h v : rightCoinvariants R H M) : M) =
      projRightVal R H M (hsmulLeft R h (v : M)) := by
  rw [hsmulLeft_def]; change ((projRight R H M (hlact (R := R) (h ⊗ₜ[R] (v : M))) : _) : M) = _
  rw [coe_projRight, hlact_tmul]

/-- Left `H`-action on `v : rightCoinvariants R H M`: `g · v = ∑ (g₁ ▷ twistInv v) · twist g₂`. -/
theorem hsmulLeft_coe_rightCoinvariants (g : H) (v : rightCoinvariants R H M) :
    hsmulLeft R g (v : M) = (hract (R := R)) ((TensorProduct.map
      ((rightCoinvariants R H M).subtype.comp ((hlact (R := R)).comp ((TensorProduct.mk R H
        _).flip (twistInv (R := R) v)))) (twist (R := R)).toLinearMap) (comul (R := R) g)) := by
  conv_lhs => rw [← reconstruct_right (R := R) (H := H) (hsmulLeft R g (v : M))]
  rw [coactRight_hsmulLeft, (mem_rightCoinvariants (v : M)).mp v.property]
  induction comul (R := R) g using TensorProduct.inductionOn with
  | tmul _ _ => simp [hsmulLeft_tmul, hsmulLeft_self, hlact_tmul, twistInv_coe_subtype]
  | add _ _ hx hy => simp only [add_hsmulLeft, map_add, hx, hy]

/-- Bimodule left `H`-action on `v · g'` for `v : rightCoinvariants R H M`. -/
theorem hsmulLeft_hsmulRight_coe_rightCoinvariants (g : H) (v : rightCoinvariants R H M) (g' : H) :
    hsmulLeft R g (hsmulRight R (v : M) g') = (hract (R := R)) ((TensorProduct.map
      ((rightCoinvariants R H M).subtype.comp ((hlact (R := R)).comp ((TensorProduct.mk R H _).flip
        v))) ((mul (R := R)).comp ((TensorProduct.mk R H H).flip g'))) (comul (R := R) g)) := by
  rw [hsmulLeft_hsmulRight, hsmulLeft_coe_rightCoinvariants]
  have htw := DFunLike.congr_fun (comul_twistInv (R := R) (C := H)) g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at htw; rw [htw]
  induction comul (R := R) g using TensorProduct.inductionOn with
  | tmul _ _ => simp [hlact_tmul, ← hmul_def, hract_tmul, twistInv_hsmulLeft,
      twistInv_coe_subtype, hsmulRight_hsmulRight]
  | add _ _ hx hy => simp only [map_add, add_hsmulRight, hx, hy]

/-- Canonical free right `H`-Hom-module structure on `rightCoinvariants R H M ⊗[R] H`. -/
instance instHomRightModuleTensorRightCoinvariants :
    HomRightModule R H (rightCoinvariants R H M ⊗[R] H) where
  hract := (TensorProduct.map .id (mul (R := R))).comp (assoc R _ H H).toLinearMap
  hract_twist z h :=
    ((isHomMap_id.tensorMap (isHomMap_mul (R := R))).comp isHomMap_assoc).map_twist (z ⊗ₜ[R] h)
  hom_hract_mul z _ _ := by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [twist_tmul, assoc_tmul, ← twistInv_def, ← hmul_def, ← hmul_twistInv,
        hom_assoc] | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  hract_one z := by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [assoc_tmul, ← twistInv_def, ← hmul_def]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

@[simp] theorem hsmulRight_tensor_rightCoinvariants_tmul (v : rightCoinvariants R H M) (k h : H) :
    hsmulRight R (v ⊗ₜ[R] k) h = twist (R := R) v ⊗ₜ[R] hmul R k (twistInv (R := R) h) := by
  rw [hsmulRight_def, hmul_def]; rfl
end RightCovariantProjAPI

/-- Fundamental structure isomorphism `rightCoinvariants R H M ⊗[R] H ≃ₗ[R] M`. -/
def equivRightCoinvariants (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M] :
    rightCoinvariants R H M ⊗[R] H ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap
    ((hract (R := R)).comp (TensorProduct.map (rightCoinvariants R H M).subtype .id))
    ((TensorProduct.map (projRight R H M) .id).comp (coactRight (R := R) (C := H)))
    (LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← LinearMap.comp_apply (TensorProduct.map _ .id), ← TensorProduct.map_comp,
        LinearMap.id_comp, (LinearMap.ext coe_projRight : (rightCoinvariants R H M).subtype.comp
          (projRight R H M) = projRightVal R H M)]; exact reconstruct_right m)
    (TensorProduct.ext' fun v h ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Submodule.subtype_apply, hract_tmul, coactRight_hsmulRight,
        (mem_rightCoinvariants _).mp v.property]
      have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hl
      conv_rhs => rw [← twist_twistInv (R := R) h, ← hl]
      induction comul (R := R) h using TensorProduct.inductionOn with
      | tmul _ _ => simp [hsmulRight_tmul, hsmulRight_self, ← twistInv_coe_subtype,
          TensorProduct.smul_tmul', map_smul]
      | add _ _ hx hy => simp only [hsmulRight_add, map_add, TensorProduct.tmul_add, hx, hy])

section RightCovariantEquivAPI
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [RightCovariantBimodule R H M]
@[simp] theorem equivRightCoinvariants_tmul (v : rightCoinvariants R H M) (h : H) :
    equivRightCoinvariants R H M (v ⊗ₜ[R] h) = hsmulRight R (v : M) h := by rw [← hract_tmul]; rfl

@[simp] theorem equivRightCoinvariants_symm_apply (m : M) :
    (equivRightCoinvariants R H M).symm m =
      (TensorProduct.map (projRight R H M) .id) (coactRight (R := R) (C := H) m) := by rfl

theorem isHomMap_equivRightCoinvariants : IsHomMap (equivRightCoinvariants R H M).toLinearMap :=
  (isHomMap_hract (R := R)).comp ((isHomMap_subtype _).tensorMap isHomMap_id)

theorem isHomMap_equivRightCoinvariants_symm :
    IsHomMap (equivRightCoinvariants R H M).symm.toLinearMap :=
  ((isHomMap_projRight (R := R)).tensorMap isHomMap_id).comp (isHomMap_coactRight (R := R))

/-- `equivRightCoinvariants` is right `H`-Hom-linear. -/
theorem isHomRightLinear_equivRightCoinvariants :
    IsHomRightLinear R H (equivRightCoinvariants R H M).toLinearMap :=
  (isHomRightLinear_iff _).mpr ⟨isHomMap_equivRightCoinvariants, fun z _ ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [hsmulRight_tensor_rightCoinvariants_tmul, twist_coe_subtype,
        hsmulRight_hsmulRight] | add _ _ hx hy => simp only [add_hsmulRight, map_add, hx, hy]⟩

theorem isHomRightLinear_equivRightCoinvariants_symm :
    IsHomRightLinear R H (equivRightCoinvariants R H M).symm.toLinearMap :=
  (isHomRightLinear_iff _).mpr ⟨isHomMap_equivRightCoinvariants_symm, fun m h ↦
    (equivRightCoinvariants R H M).injective <| by simpa only [LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using (isHomRightLinear_equivRightCoinvariants.map_hsmulRight
        ((equivRightCoinvariants R H M).symm m) h).symm⟩
end RightCovariantEquivAPI

/-! ### 4. Bicovariant coinvariant comodule structures -/

/-- Restricted right `H`-Hom-coaction on `leftCoinvariants R H M`. -/
def coactRightCoinvariants (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [BicovariantBimodule R H M] :
    leftCoinvariants R H M →ₗ[R] leftCoinvariants R H M ⊗[R] H :=
  (TensorProduct.map (projLeft R H M) .id).comp
    ((coactRight (R := R) (C := H)).comp (leftCoinvariants R H M).subtype)

/-- Restricted left `H`-Hom-coaction on `rightCoinvariants R H M`. -/
def coactLeftCoinvariants (R H M : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup M] [Module R M] [BicovariantBimodule R H M] :
    rightCoinvariants R H M →ₗ[R] H ⊗[R] rightCoinvariants R H M :=
  (TensorProduct.map .id (projRight R H M)).comp
    ((coactLeft (R := R) (C := H)).comp (rightCoinvariants R H M).subtype)

section BicovariantCoinvariants
variable {R H M : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup M] [Module R M] [BicovariantBimodule R H M]
private lemma twist_tensor_eq {A B : Type*} [AddCommGroup A] [Module R A] [HomModule R A]
    [AddCommGroup B] [Module R B] [HomModule R B] :
    (twist (R := R) (M := A ⊗[R] B)).toLinearMap =
      TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap :=
  TensorProduct.ext' twist_tmul

@[simp] theorem map_subtype_coactRightCoinvariants (u : leftCoinvariants R H M) :
    (TensorProduct.map (leftCoinvariants R H M).subtype .id) (coactRightCoinvariants R H M u) =
      coactRight (R := R) (C := H) (u : M) := by
  have hsub : (leftCoinvariants R H M).subtype.comp (projLeft R H M) = ((hlact (R := R)).comp
      (TensorProduct.map (antipode (R := R)) .id)).comp (coactLeft (R := R) (C := H)) :=
    LinearMap.ext fun _ ↦ rfl
  change ((TensorProduct.map (leftCoinvariants R H M).subtype .id).comp (TensorProduct.map
    (projLeft R H M) .id)) (coactRight (R := R) (C := H) (u : M)) = _
  rw [← TensorProduct.map_comp, LinearMap.id_comp, hsub, ← LinearMap.id_comp (.id : H →ₗ[R] H),
    TensorProduct.map_comp, LinearMap.comp_apply,
    coactLeft_map_coactRight_of_mem_leftCoinvariants u.property, coactRight_twistInv_apply]
  induction coactRight (R := R) (C := H) (u : M) using TensorProduct.inductionOn with
  | tmul _ _ => simp [assoc_symm_tmul, ← twistInv_def]
  | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

instance instIsHomRightSubcomoduleLeftCoinvariants :
    IsHomRightSubcomodule R H (leftCoinvariants R H M) :=
  isHomRightSubcomodule_of_coactRight_mem_range _ fun m hm ↦
    ⟨coactRightCoinvariants R H M ⟨m, hm⟩, map_subtype_coactRightCoinvariants ⟨m, hm⟩⟩

/-- Induced right `H`-Hom-comodule structure on `leftCoinvariants R H M`. -/
instance instHomRightComoduleLeftCoinvariants : HomRightComodule R H (leftCoinvariants R H M) where
  toHomModule := inferInstance; coactRight := coactRightCoinvariants R H M
  coactRight_twist := by
    rw [← twist_tensor_eq, ← isHomMap_def]; exact ((isHomMap_projLeft (R := R)).tensorMap
      isHomMap_id).comp ((isHomMap_coactRight (R := R)).comp (isHomMap_subtype _))
  hom_coassoc_right := LinearMap.ext fun u ↦ by
    have hco := congrArg (TensorProduct.map (projLeft R H M) (.id : H ⊗[R] H →ₗ[R] H ⊗[R] H))
      (hom_coassoc_right_apply (R := R) (C := H) (u : M))
    rw [← map_subtype_coactRightCoinvariants u] at hco
    have hL (z : leftCoinvariants R H M ⊗[R] H) : TensorProduct.map (projLeft R H M) .id
        ((TensorProduct.assoc R M H H).toLinearMap ((TensorProduct.map (coactRight (R := R)
          (C := H)) (twistInv (R := R)).toLinearMap) ((TensorProduct.map
            (leftCoinvariants R H M).subtype .id) z))) = (TensorProduct.assoc R _ H H).toLinearMap
          (TensorProduct.map (coactRightCoinvariants R H M) (twistInv (R := R)).toLinearMap z) := by
      induction z using TensorProduct.inductionOn with
      | tmul v _ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
          Submodule.subtype_apply, coactRightCoinvariants]
        induction coactRight (R := R) (C := H) (v : M) using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | add _ _ hx hy => simp only [map_add, hx, hy]
    have hR (z : leftCoinvariants R H M ⊗[R] H) : TensorProduct.map (projLeft R H M) .id
        ((TensorProduct.map (twistInv (R := R)).toLinearMap (comul (R := R))) ((TensorProduct.map
          (leftCoinvariants R H M).subtype .id) z)) = (TensorProduct.map
            (twistInv (R := R)).toLinearMap (comul (R := R))) z := by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ hx hy => simp only [map_add, hx, hy]
    rw [hL, hR] at hco; simpa only [LinearMap.comp_apply] using hco
  counit_coactRight := LinearMap.ext fun u ↦ Subtype.val_injective <| by
    have h := counit_coactRight_apply (R := R) (C := H) (u : M)
    rw [← map_subtype_coactRightCoinvariants u] at h; simp only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] at h ⊢; rw [twistInv_coe_subtype]; refine Eq.trans ?_ h
    induction coactRightCoinvariants R H M u using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

theorem isHomRightColinear_subtype_leftCoinvariants :
    IsHomRightColinear R H (leftCoinvariants R H M).subtype := (isHomRightColinear_iff _).mpr
  ⟨isHomMap_subtype _, LinearMap.ext fun u ↦ (map_subtype_coactRightCoinvariants u).symm⟩

@[simp] theorem map_subtype_coactLeftCoinvariants (v : rightCoinvariants R H M) :
    (TensorProduct.map .id (rightCoinvariants R H M).subtype) (coactLeftCoinvariants R H M v) =
      coactLeft (R := R) (C := H) (v : M) := by
  have hsub : (rightCoinvariants R H M).subtype.comp (projRight R H M) = ((hract (R := R)).comp
      (TensorProduct.map .id (antipode (R := R)))).comp (coactRight (R := R) (C := H)) :=
    LinearMap.ext fun _ ↦ rfl
  change ((TensorProduct.map .id (rightCoinvariants R H M).subtype).comp (TensorProduct.map .id
    (projRight R H M))) (coactLeft (R := R) (C := H) (v : M)) = _
  rw [← TensorProduct.map_comp, LinearMap.id_comp, hsub, ← LinearMap.id_comp (.id : H →ₗ[R] H),
    TensorProduct.map_comp, LinearMap.comp_apply,
    coactRight_map_coactLeft_of_mem_rightCoinvariants v.property, coactLeft_twistInv_apply]
  induction coactLeft (R := R) (C := H) (v : M) using TensorProduct.inductionOn with
  | tmul _ _ => simp [assoc_tmul, ← twistInv_def]
  | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

instance instIsHomLeftSubcomoduleRightCoinvariants :
    IsHomLeftSubcomodule R H (rightCoinvariants R H M) :=
  isHomLeftSubcomodule_of_coactLeft_mem_range _ fun m hm ↦
    ⟨coactLeftCoinvariants R H M ⟨m, hm⟩, map_subtype_coactLeftCoinvariants ⟨m, hm⟩⟩

/-- Induced left `H`-Hom-comodule structure on `rightCoinvariants R H M`. -/
instance instHomLeftComoduleRightCoinvariants : HomLeftComodule R H (rightCoinvariants R H M) where
  toHomModule := inferInstance; coactLeft := coactLeftCoinvariants R H M
  coactLeft_twist := by
    rw [← twist_tensor_eq, ← isHomMap_def]; exact (isHomMap_id.tensorMap (isHomMap_projRight
      (R := R))).comp ((isHomMap_coactLeft (R := R)).comp (isHomMap_subtype _))
  hom_coassoc_left := LinearMap.ext fun v ↦ by
    have hco := congrArg (TensorProduct.map (.id : H →ₗ[R] H)
      (TensorProduct.map (.id : H →ₗ[R] H) (projRight R H M)))
      (hom_coassoc_left_apply (R := R) (C := H) (v : M))
    rw [← map_subtype_coactLeftCoinvariants v] at hco
    have hL (z : H ⊗[R] rightCoinvariants R H M) : TensorProduct.map .id (TensorProduct.map .id
        (projRight R H M)) ((TensorProduct.map (twistInv (R := R)).toLinearMap (coactLeft
          (R := R) (C := H))) ((TensorProduct.map .id (rightCoinvariants R H M).subtype) z)) =
        (TensorProduct.map (twistInv (R := R)).toLinearMap (coactLeftCoinvariants R H M)) z := by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [coactLeftCoinvariants] | add _ _ hx hy => simp only [map_add, hx, hy]
    have hR (z : H ⊗[R] rightCoinvariants R H M) : TensorProduct.map .id (TensorProduct.map .id
        (projRight R H M)) ((TensorProduct.assoc R H H M).toLinearMap ((TensorProduct.map
          (comul (R := R)) (twistInv (R := R)).toLinearMap) ((TensorProduct.map .id
            (rightCoinvariants R H M).subtype) z))) = (TensorProduct.assoc R H H _).toLinearMap
          (TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap z) := by
      induction z using TensorProduct.inductionOn with
      | tmul h _ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
        induction comul (R := R) h using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | add _ _ hx hy => simp only [map_add, hx, hy]
    rw [hL, hR] at hco; simpa only [LinearMap.comp_apply] using hco
  counit_coactLeft := LinearMap.ext fun v ↦ Subtype.val_injective <| by
    have h := counit_coactLeft_apply (R := R) (C := H) (v : M)
    rw [← map_subtype_coactLeftCoinvariants v] at h; simp only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] at h ⊢; rw [twistInv_coe_subtype]; refine Eq.trans ?_ h
    induction coactLeftCoinvariants R H M v using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

theorem isHomLeftColinear_subtype_rightCoinvariants :
    IsHomLeftColinear R H (rightCoinvariants R H M).subtype := (isHomLeftColinear_iff _).mpr
  ⟨isHomMap_subtype _, LinearMap.ext fun v ↦ (map_subtype_coactLeftCoinvariants v).symm⟩
end BicovariantCoinvariants

end MonoidalHom
