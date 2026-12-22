module

public import PaperLib.Algebra.MonoidalHomHopf.HomComodule
public import PaperLib.Algebra.MonoidalHomHopf.HomModule
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Right Adjoint Hom-Action, Linear Duals, and the Finite Dual of Monoidal Hom-Hopf Algebras

Dual algebraic structures and adjoint/hit actions for monoidal Hom-Hopf algebras, following
Caenepeel–Goyvaerts (2011), Sweedler (1969), and Montgomery (1993).

## Main declarations
- `MonoidalHom.adRightStep`, `MonoidalHom.adRightMap`, `MonoidalHom.adRight`,
  `MonoidalHom.twist_adRight_hmul`, `MonoidalHom.adRight_hmul`, `MonoidalHom.adRight_adRight`.
- `MonoidalHom.HomDual`, `MonoidalHom.bullet`, `MonoidalHom.bulletMap`,
  `MonoidalHom.instMonoidalHomAlgebraHomDual`, `MonoidalHom.instHomLeftModuleHomDual`.
- `MonoidalHom.dualTensorMap`, `MonoidalHom.FiniteDual`, `MonoidalHom.FiniteDual.comul_eq_iff`,
  `MonoidalHom.instMonoidalHomCoalgebraFiniteDual`,
  `MonoidalHom.instMonoidalHomBialgebraFiniteDual`,
  `MonoidalHom.instMonoidalHomHopfAlgebraFiniteDual`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/
public section
open scoped TensorProduct
namespace MonoidalHom
private lemma comul_twist_apply {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [MonoidalHomCoalgebra R C] (c : C) : comul (R := R) (twist (R := R) c) =
      (TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap)
        (comul (R := R) c) := by
  simpa using DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := C)) c

/-! ### 1. Right adjoint Hom-action on a monoidal Hom-Hopf algebra -/
/-- Contraction `H ⊗[R] H →ₗ[R] H` sending `h₁ ⊗ₜ h₂` to `(S(h₁) α⁻¹(x)) α(h₂)`. -/
def adRightStep (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (x : H) : H ⊗[R] H →ₗ[R] H := TensorProduct.lift <| LinearMap.mk₂ R
  (fun h₁ h₂ ↦ hmul R (hmul R (antipode (R := R) h₁) (twistInv (R := R) x)) (twist (R := R) h₂))
  (fun _ _ _ ↦ by simp [map_add, add_hmul]) (fun _ _ _ ↦ by simp [map_smul, smul_hmul])
  (fun _ _ _ ↦ by simp [map_add, hmul_add]) (fun _ _ _ ↦ by simp [map_smul, hmul_smul])

/-- Elementwise right adjoint Hom-action `adRight R x h` on a monoidal Hom-Hopf algebra `H`. -/
def adRight (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (x h : H) : H := adRightStep R x (comul (R := R) h)

/-- Bundled right adjoint Hom-action `adRightMap R H : H ⊗[R] H →ₗ[R] H`. -/
def adRightMap (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H ⊗[R] H →ₗ[R] H :=
  TensorProduct.lift <| LinearMap.mk₂ R (adRight R)
    (fun _ _ h ↦ by
      simp only [adRight]; induction comul (R := R) h using TensorProduct.inductionOn with
      | tmul _ _ => simp [adRightStep, map_add, hmul_add, add_hmul]
      | add _ _ hu hv => simp only [map_add, hu, hv]; abel)
    (fun _ _ h ↦ by
      simp only [adRight]; induction comul (R := R) h using TensorProduct.inductionOn with
      | tmul _ _ => simp [adRightStep, map_smul, hmul_smul, smul_hmul]
      | add _ _ hu hv => simp only [map_add, smul_add, hu, hv])
    (fun _ _ _ ↦ by simp only [adRight, map_add]) (fun _ _ _ ↦ by simp only [adRight, map_smul])
section AdRight
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
@[simp] theorem adRightStep_tmul (x h₁ h₂ : H) : adRightStep R x (h₁ ⊗ₜ[R] h₂) =
    hmul R (hmul R (antipode (R := R) h₁) (twistInv (R := R) x)) (twist (R := R) h₂) := by rfl

/-- Definitional unfolding of `adRight` via `adRightStep R x` applied to `comul h`. -/
theorem adRight_def (x h : H) : adRight R x h = adRightStep R x (comul (R := R) h) := by rfl

@[simp] theorem adRightMap_tmul (x h : H) : adRightMap R H (x ⊗ₜ[R] h) = adRight R x h := by rfl

@[simp] theorem adRight_zero (x : H) : adRight R x (0 : H) = 0 := by simp [adRight_def]

@[simp] theorem zero_adRight (h : H) : adRight R (0 : H) h = 0 := by simp [← adRightMap_tmul]

@[simp] theorem adRight_add (x a b : H) : adRight R x (a + b) = adRight R x a + adRight R x b := by
  rw [← adRightMap_tmul, TensorProduct.tmul_add, map_add]; rfl

@[simp] theorem add_adRight (a b h : H) : adRight R (a + b) h = adRight R a h + adRight R b h := by
  rw [← adRightMap_tmul, TensorProduct.add_tmul, map_add]; rfl

@[simp] theorem adRight_smul (r : R) (x h : H) : adRight R x (r • h) = r • adRight R x h := by
  rw [← adRightMap_tmul, TensorProduct.tmul_smul, map_smul]; rfl

@[simp] theorem smul_adRight (r : R) (x h : H) : adRight R (r • x) h = r • adRight R x h := by
  rw [← adRightMap_tmul, TensorProduct.smul_tmul, adRightMap_tmul, adRight_smul]

@[simp] theorem adRight_twist (x h : H) :
    adRight R (twist (R := R) x) (twist (R := R) h) = twist (R := R) (adRight R x h) := by
  rw [adRight_def, adRight_def, comul_twist_apply]
  induction comul (R := R) h using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, adRightStep_tmul,
      antipode_twist_apply, twistInv_twist, ← hmul_twist, twist_twistInv]
  | add _ _ hu hv => simp only [map_add, hu, hv]

@[simp] theorem adRight_twistInv (x h : H) :
    adRight R (twistInv (R := R) x) (twistInv (R := R) h) = twistInv (R := R) (adRight R x h) := by
  apply (twist (R := R) (M := H)).injective; rw [← adRight_twist]; simp

/-- The right adjoint Hom-action map `adRightMap R H` is Hom-linear. -/
theorem isHomMap_adRightMap : IsHomMap (adRightMap R H) := by
  rw [isHomMap_def]; apply TensorProduct.ext'; intro x h; simp

@[simp] theorem adRight_one (x : H) : adRight R x (one (R := R)) = twist (R := R) x := by
  rw [adRight_def, comul_one_apply]; simp

/-- Right adjoint Hom-action of `one` on `twistInv x` fixes `x`. -/
theorem twistInv_adRight_one (x : H) : adRight R (twistInv (R := R) x) (one (R := R)) = x := by simp

@[simp] theorem one_adRight (h : H) :
    adRight R (one (R := R)) h = counit (R := R) h • one (R := R) := by
  have hs := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) h
  simp only [convMul_apply, convOne_apply] at hs
  have h_eq : adRightStep R (one (R := R)) (comul (R := R) h) = twist (R := R)
      ((mul (R := R)) ((TensorProduct.map (antipode (R := R)) .id) (comul (R := R) h))) := by
    induction comul (R := R) h using TensorProduct.inductionOn with
    | tmul _ _ => simp [← hmul_def] | add _ _ hu hv => simp only [map_add, hu, hv]
  rw [adRight_def, h_eq, hs, map_smul, twist_one]

@[simp] theorem counit_adRight (x h : H) :
    counit (R := R) (adRight R x h) = counit (R := R) x * counit (R := R) h := by
  have hc := congrArg (counit (R := R))
    (DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, counit_twistInv_apply] at hc
  rw [adRight_def, ← hc]; induction comul (R := R) h using TensorProduct.inductionOn with
  | tmul _ _ => simp [smul_eq_mul]; ring
  | add _ _ hu hv => simp only [map_add, mul_add, hu, hv]

/-- Twisted right-action associativity of `adRight`. -/
theorem twist_adRight_hmul (x h g : H) :
    adRight R (twist (R := R) x) (hmul R h g) = adRight R (adRight R x h) (twist (R := R) g) := by
  have h_in : ∀ ch : H ⊗[R] H, adRightStep R (twist (R := R) x) (hmul R ch (comul (R := R) g)) =
      adRight R (adRightStep R x ch) (twist (R := R) g) := fun ch ↦ by
    induction ch using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [adRight_def, comul_twist_apply]
      induction comul (R := R) g using TensorProduct.inductionOn with
      | tmul g₁ g₂ =>
        simp only [hmul_tmul, adRightStep_tmul, antipode_hmul, twistInv_twist,
          TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, antipode_twist_apply, ←
              hmul_twistInv,
          ← hmul_twist]; rw [hom_assoc_right (R := R) _ (twist (R := R) h₂) (twist (R := R) g₂)]
        simp only [← hmul_twistInv]; rw [hom_assoc_left (R := R) _ _ (twistInv (R := R) x),
          twist_twistInv, ← hom_assoc (R := R) (antipode (R := R) g₁) _ h₂]
      | add _ _ hu hv => simp only [hmul_add, map_add, hu, hv]
    | add _ _ hu hv => simp only [add_hmul, map_add, add_adRight, hu, hv]
  rw [adRight_def, comul_hmul, adRight_def x h]; exact h_in (comul (R := R) h)

/-- Left-shifted associativity of `adRight`. -/
theorem adRight_hmul (x h g : H) :
    adRight R x (hmul R h g) = adRight R (adRight R (twistInv (R := R) x) h) (twist (R := R) g) :=
  by simpa using twist_adRight_hmul (R := R) (twistInv (R := R) x) h g

/-- Right-shifted associativity of `adRight`. -/
theorem adRight_adRight (x h g : H) :
    adRight R (adRight R x h) g = adRight R (twist (R := R) x) (hmul R h (twistInv (R := R) g)) :=
  by simpa using (twist_adRight_hmul (R := R) x h (twistInv (R := R) g)).symm
end AdRight

/-! ### 2. Full linear dual `HomDual`, convolution Hom-algebra, and hit action `bullet` -/

/-- Dedicated linear dual carrier wrapping `M →ₗ[R] R` inside `MonoidalHom`. -/
structure HomDual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The underlying `R`-linear functional `M →ₗ[R] R`. -/
  toLinearMap : M →ₗ[R] R

section HomDualInsts
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Function coercion evaluating `f : HomDual R M` on `M`. -/
instance instFunLikeHomDual : FunLike (HomDual R M) M R where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `R`-linear map class structure on `HomDual R M`. -/
instance instLinearMapClassHomDual : LinearMapClass (HomDual R M) R M R where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul

@[ext] theorem HomDual.ext {f g : HomDual R M} (h : ∀ m : M, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- Pointwise additive group structure on `HomDual R M`. -/
instance instAddCommGroupHomDual : AddCommGroup (HomDual R M) where
  zero := ⟨0⟩; add f g := ⟨f.toLinearMap + g.toLinearMap⟩; neg f := ⟨-f.toLinearMap⟩; sub f g :=
      ⟨f.toLinearMap - g.toLinearMap⟩
  nsmul n f := ⟨n • f.toLinearMap⟩; zsmul n f := ⟨n • f.toLinearMap⟩; add_assoc _ _ _ :=
      (by ext; exact add_assoc _ _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  nsmul_zero _ := (by ext; exact zero_smul ℕ _); nsmul_succ _ _ := (by ext; exact succ_nsmul _ _)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _); add_comm _ _ := (by ext; exact add_comm _ _)
  zsmul_zero' _ := (by ext; exact zero_zsmul _)
  zsmul_succ' _ _ := (by ext; exact SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := (by ext; exact SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := (by ext; exact sub_eq_add_neg _ _)

/-- Pointwise `R`-module structure on `HomDual R M`. -/
instance instModuleHomDual : Module R (HomDual R M) where
  smul r f := ⟨r • f.toLinearMap⟩
  one_smul _ := (by ext; exact one_smul R _); mul_smul r s _ := (by ext; exact mul_smul r s _)
  smul_zero r := (by ext; exact smul_zero r); smul_add r _ _ := (by ext; exact smul_add r _ _)
  add_smul r s _ := (by ext; exact add_smul r s _); zero_smul _ := (by ext; exact zero_smul R _)
end HomDualInsts

/-- Canonical `R`-linear equivalence `HomDual R M ≃ₗ[R] (M →ₗ[R] R)`. -/
def HomDual.linearEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    HomDual R M ≃ₗ[R] (M →ₗ[R] R) where
  toFun := HomDual.toLinearMap; invFun := HomDual.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

section HomDualAPI
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
@[simp] theorem HomDual.toLinearMap_apply (f : HomDual R M) (m) : f.toLinearMap m = f m := by rfl

@[simp] theorem HomDual.mk_apply (f : M →ₗ[R] R) (m : M) : (HomDual.mk f) m = f m := by rfl

@[simp] theorem HomDual.zero_apply (m : M) : (0 : HomDual R M) m = 0 := by rfl

@[simp] theorem HomDual.add_apply (f g : HomDual R M) (m : M) : (f + g) m = f m + g m := by rfl

@[simp] theorem HomDual.neg_apply (f : HomDual R M) (m : M) : (-f) m = -f m := by rfl

@[simp] theorem HomDual.sub_apply (f g : HomDual R M) (m : M) : (f - g) m = f m - g m := by rfl

@[simp] theorem HomDual.smul_apply (r : R) (f : HomDual R M) (m : M) : (r • f) m = r * f m := by rfl

@[simp] theorem HomDual.toLinearMap_add (f g : HomDual R M) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by rfl

@[simp] theorem HomDual.toLinearMap_smul (r : R) (f : HomDual R M) :
    (r • f).toLinearMap = r • f.toLinearMap := by rfl

@[simp] theorem HomDual.linearEquiv_apply (f : HomDual R M) :
    HomDual.linearEquiv R M f = f.toLinearMap := by rfl

@[simp] theorem HomDual.linearEquiv_symm_apply (g : M →ₗ[R] R) :
    (HomDual.linearEquiv R M).symm g = ⟨g⟩ := by rfl

@[simp] theorem HomDual.sum_apply {ι : Type*} (s : Finset ι) (f : ι → HomDual R M) (m : M) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m :=
  map_sum ((LinearMap.applyₗ m).comp (HomDual.linearEquiv R M).toLinearMap) f s
variable [HomModule R M]
/-- Contravariant Hom-module structure on `HomDual R M`, with `(twist f)(m) = f(twistInv m)`. -/
instance instHomModuleHomDual : HomModule R (HomDual R M) where
  twist := { toFun := fun f ↦ ⟨f.toLinearMap.comp (twistInv (R := R) (M := M)).toLinearMap⟩,
             invFun := fun f ↦ ⟨f.toLinearMap.comp (twist (R := R) (M := M)).toLinearMap⟩,
             left_inv := fun _ ↦ by ext m; simp, right_inv := fun _ ↦ by ext m; simp,
             map_add' := fun _ _ ↦ by ext m; rfl, map_smul' := fun _ _ ↦ by ext m; rfl }

@[simp] theorem HomDual.twist_apply (f : HomDual R M) (m : M) :
    (twist (R := R) f) m = f (twistInv (R := R) m) := by rfl

@[simp] theorem HomDual.twistInv_apply (f : HomDual R M) (m : M) :
    (twistInv (R := R) f) m = f (twist (R := R) m) := by rfl
end HomDualAPI

/-- Elementwise left hit action `bullet R X c = ∑ X(twist c₂) • twist (twist c₁)`. -/
def bullet (R : Type*) {C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [MonoidalHomCoalgebra R C] (X : HomDual R C) (c : C) : C :=
  (TensorProduct.rid R C) ((TensorProduct.map
    ((twist (R := R) (M := C)).toLinearMap.comp (twist (R := R) (M := C)).toLinearMap)
    (X.toLinearMap.comp (twist (R := R) (M := C)).toLinearMap)) (comul (R := R) c))

/-- Bundled `R`-linear left hit action map `bulletMap R C : HomDual R C ⊗[R] C →ₗ[R] C`. -/
def bulletMap (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [MonoidalHomCoalgebra R C] : HomDual R C ⊗[R] C →ₗ[R] C :=
  TensorProduct.lift <| LinearMap.mk₂ R (bullet R)
    (fun _ _ _ ↦ by simp only [bullet, HomDual.toLinearMap_add, LinearMap.add_comp,
      TensorProduct.map_add_right, LinearMap.add_apply, map_add])
    (fun _ _ _ ↦ by simp only [bullet, HomDual.toLinearMap_smul, LinearMap.smul_comp,
      TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul])
    (fun _ _ _ ↦ by simp only [bullet, map_add]) (fun _ _ _ ↦ by simp only [bullet, map_smul])

section HomDualCoalgebra
variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
private lemma convOne_eq_counit : convOne R C R = counit (R := R) (C := C) := by
  ext c; simp [convOne_apply]

private lemma convTwist_eq_twist (f : HomDual R C) :
    convTwist R f.toLinearMap = (twist (R := R) f).toLinearMap := by ext c; simp [convTwist_apply]

/-- Convolution monoidal Hom-algebra structure on `HomDual R C` for a monoidal Hom-coalgebra `C`. -/
instance instMonoidalHomAlgebraHomDual : MonoidalHomAlgebra R (HomDual R C) where
  mul := TensorProduct.lift <| LinearMap.mk₂ R (fun f g ↦ ⟨convMul R f.toLinearMap g.toLinearMap⟩)
    (fun _ _ _ ↦ by ext c; simp [convMul_apply, TensorProduct.map_add_left])
    (fun _ _ _ ↦ by ext c; simp [convMul_apply, TensorProduct.map_smul_left])
    (fun _ _ _ ↦ by ext c; simp [convMul_apply, TensorProduct.map_add_right])
    (fun _ _ _ ↦ by ext c; simp [convMul_apply, TensorProduct.map_smul_right])
  one := ⟨counit (R := R)⟩
  mul_twist f g := by
    ext c; have hc := DFunLike.congr_fun (comul_twistInv (R := R) (C := C)) c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
    simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, HomDual.mk_apply,
      HomDual.twist_apply, convMul_apply, hc]
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hx hy => simp only [map_add, hx, hy]
  twist_one := (by ext c; simp); hom_assoc f g h := (by
    ext c; simpa only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, HomDual.mk_apply,
      convTwist_eq_twist] using DFunLike.congr_fun (convMul_assoc_hom (R :=
          R) f.toLinearMap g.toLinearMap h.toLinearMap) c)
  one_mul f := by
    ext c; have hl := DFunLike.congr_fun (convMul_convOne_left (R := R) (C := C) f.toLinearMap) c
    rw [convOne_eq_counit] at hl; exact hl
  mul_one f := by
    ext c; have hr := DFunLike.congr_fun (convMul_convOne_right (R := R) (C := C) f.toLinearMap) c
    rw [convOne_eq_counit] at hr; exact hr

/-- Underlying linear map of `hmul R f g` on `HomDual R C` as `convMul`. -/
theorem HomDual.hmul_def (f g : HomDual R C) :
    (hmul R f g).toLinearMap = convMul R f.toLinearMap g.toLinearMap := by rfl

@[simp] theorem HomDual.hmul_apply (f g : HomDual R C) (c : C) : (hmul R f g) c =
    (TensorProduct.lid R R) ((TensorProduct.map f.toLinearMap g.toLinearMap) (comul (R := R) c)) :=
  by rfl

/-- Definitional unfolding of the Hom-unit on `HomDual R C` as `⟨counit⟩`. -/
theorem HomDual.one_def : (one (R := R) : HomDual R C) = ⟨counit (R := R)⟩ := by rfl

@[simp] theorem HomDual.one_apply (c) : (one (R := R) : HomDual R C) c = counit (R := R) c := by rfl

@[simp] theorem HomDual.toLinearMap_one :
    (one (R := R) : HomDual R C).toLinearMap = counit (R := R) := by rfl

/-- Explicit formula for `bullet R X c` in terms of `comul c`. -/
theorem bullet_def (X : HomDual R C) (c : C) : bullet R X c = (TensorProduct.rid R C)
    ((TensorProduct.map ((twist (R := R)).toLinearMap.comp (twist (R := R)).toLinearMap)
      (X.toLinearMap.comp (twist (R := R)).toLinearMap)) (comul (R := R) c)) := by rfl

@[simp] theorem bulletMap_tmul (X : HomDual R C) (c : C) :
    bulletMap R C (X ⊗ₜ[R] c) = bullet R X c := by rfl

@[simp] theorem bullet_add (X : HomDual R C) (a b : C) :
    bullet R X (a + b) = bullet R X a + bullet R X b := by
  rw [← bulletMap_tmul, TensorProduct.tmul_add, map_add]; rfl

@[simp] theorem bullet_smul (r : R) (X : HomDual R C) (c : C) :
    bullet R X (r • c) = r • bullet R X c := by
  rw [← bulletMap_tmul, TensorProduct.tmul_smul, map_smul]; rfl

@[simp] theorem bullet_twist (X : HomDual R C) (c : C) :
    bullet R (twist (R := R) X) (twist (R := R) c) = twist (R := R) (bullet R X c) := by
  simp only [bullet_def, comul_twist_apply]
  induction comul (R := R) c using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ hu hv => simp only [map_add, hu, hv]

@[simp] theorem one_bullet (c : C) : bullet R (one (R := R)) c = twist (R := R) c := by
  have htw := congrArg (fun x ↦ twist (R := R) (twist (R := R) x))
    (DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := C)) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twist_twistInv] at htw
  rw [bullet_def, HomDual.toLinearMap_one, ← htw]
  induction comul (R := R) c using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ hu hv => simp only [map_add, hu, hv]

private def bulletCoassocContraction (X Y : HomDual R C) : C ⊗[R] (C ⊗[R] C) →ₗ[R] C :=
  let γ2 := (twist (R := R) (M := C)).toLinearMap.comp (twist (R := R) (M := C)).toLinearMap
  (TensorProduct.rid R C).toLinearMap.comp (TensorProduct.map (γ2.comp γ2)
    ((TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (X.toLinearMap.comp γ2) (Y.toLinearMap.comp γ2))))

/-- Twisted left-action associativity of `bullet`. -/
theorem hmul_bullet_twist (X Y : HomDual R C) (c : C) :
    bullet R (hmul R X Y) (twist (R := R) c) = bullet R (twist (R := R) X) (bullet R Y c) := by
  have hco := hom_coassoc_apply (R := R) c; simp only [LinearMap.comp_apply] at hco
  have hφ := congrArg (bulletCoassocContraction X Y) hco
  have h_lhs : bulletCoassocContraction X Y
      ((TensorProduct.map (twistInv (R := R)).toLinearMap (comul (R := R))) (comul (R := R) c)) =
      bullet R (hmul R X Y) (twist (R := R) c) := by
    rw [bullet_def, comul_twist_apply]
    induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul _ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, HomDual.toLinearMap_apply, HomDual.hmul_apply, comul_twist_apply]
      induction comul (R := R) c₂ using TensorProduct.inductionOn with
      | tmul _ _ => simp [bulletCoassocContraction, smul_eq_mul]
      | add _ _ hp hq => simp only [TensorProduct.tmul_add, map_add, add_smul, hp, hq]
    | add _ _ hu hv => simp only [map_add, hu, hv]
  have h_rhs : bulletCoassocContraction X Y ((TensorProduct.assoc R C C C).toLinearMap
      ((TensorProduct.map (comul (R := R)) (twistInv (R := R)).toLinearMap) (comul (R := R) c))) =
      bullet R (twist (R := R) X) (bullet R Y c) := by
    rw [bullet_def Y c]; induction comul (R := R) c using TensorProduct.inductionOn with
    | tmul c₁ _ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, HomDual.toLinearMap_apply, bullet_smul]
      rw [bullet_def (twist (R := R) X), comul_twist_apply, comul_twist_apply]
      induction comul (R := R) c₁ using TensorProduct.inductionOn with
      | tmul _ _ => simp [bulletCoassocContraction, smul_smul, mul_comm]
      | add _ _ hp hq => simp only [TensorProduct.add_tmul, map_add, smul_add, hp, hq]
    | add _ _ hu hv => simp only [map_add, bullet_add, hu, hv]
  rw [h_lhs, h_rhs] at hφ; exact hφ

/-- Left Hom-module structure on `C` over `HomDual R C` via the hit action `bullet`. -/
instance instHomLeftModuleHomDual : HomLeftModule R (HomDual R C) C where
  hlact := bulletMap R C
  hlact_twist X c := (by simp [bulletMap_tmul]); one_hlact c := (by simp [bulletMap_tmul])
  hom_mul_hlact X Y c := by rw [bulletMap_tmul, bulletMap_tmul, bulletMap_tmul, hmul_bullet_twist]

/-- Identification of `bullet R X c` with `hsmulLeft R X c` from `instHomLeftModuleHomDual`. -/
theorem bullet_eq_hsmulLeft (X : HomDual R C) (c : C) : bullet R X c = hsmulLeft R X c := by
  rw [hsmulLeft_def]; exact (bulletMap_tmul X c).symm

@[simp] theorem bullet_zero (X : HomDual R C) : bullet R X (0 : C) = 0 := by simp [bullet_def]

@[simp] theorem zero_bullet (c : C) : bullet R (0 : HomDual R C) c = 0 := by simp [← bulletMap_tmul]

@[simp] theorem add_bullet (X Y : HomDual R C) (c : C) :
    bullet R (X + Y) c = bullet R X c + bullet R Y c := by simp [bullet_eq_hsmulLeft]

@[simp] theorem smul_bullet (r : R) (X : HomDual R C) (c : C) :
    bullet R (r • X) c = r • bullet R X c := by simp [bullet_eq_hsmulLeft]

@[simp] theorem bullet_twistInv (X : HomDual R C) (c : C) :
    bullet R (twistInv (R := R) X) (twistInv (R := R) c) = twistInv (R := R) (bullet R X c) := by
  simp [bullet_eq_hsmulLeft]

/-- The bundled left hit action `bulletMap R C` is Hom-linear. -/
theorem isHomMap_bulletMap : IsHomMap (bulletMap R C) := isHomMap_hlact

/-- Left-shifted associativity of `bullet`. -/
theorem hmul_bullet (X Y : HomDual R C) (c : C) :
    bullet R (hmul R X Y) c = bullet R (twist (R := R) X) (bullet R Y (twistInv (R := R) c)) := by
  simpa using hmul_bullet_twist (R := R) X Y (twistInv (R := R) c)

/-- Right-shifted associativity of `bullet`. -/
theorem bullet_bullet (X Y : HomDual R C) (c : C) :
    bullet R X (bullet R Y c) = bullet R (hmul R (twistInv (R := R) X) Y) (twist (R := R) c) := by
  simpa using (hmul_bullet_twist (R := R) (twistInv (R := R) X) Y c).symm

@[simp] theorem counit_bullet (X : HomDual R C) (c : C) : counit (R := R) (bullet R X c) = X c := by
  have htw := congrArg (fun x ↦ X (twist (R := R) x))
    (DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := C)) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twist_twistInv] at htw
  rw [bullet_def, ← htw]; induction comul (R := R) c using TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_comm] | add _ _ hu hv => simp only [map_add, hu, hv]
end HomDualCoalgebra

section BulletBialgebra
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]
@[simp] theorem bullet_one (X : HomDual R H) :
    bullet R X (one (R := R)) = X (one (R := R)) • one (R := R) := by
  rw [bullet_def, comul_one_apply]; simp

/-- On right coinvariants `h ∈ rightCoinvariants R H H`, `bullet R X h = X(one) • twist h`. -/
theorem bullet_of_mem_rightCoinvariants {h : H} (hh : h ∈ rightCoinvariants R H H)
    (X : HomDual R H) : bullet R X h = X (one (R := R)) • twist (R := R) h := by
  rw [mem_rightCoinvariants, coactRight_self] at hh; rw [bullet_def, hh]; simp
end BulletBialgebra

/-! ### 3. Dual tensor embedding and the finite dual `FiniteDual K A` over a field `K` -/

/-- Canonical `K`-linear dual tensor embedding into `HomDual K (M ⊗[K] N)`. -/
def dualTensorMap (K M N : Type*) [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] : HomDual K M ⊗[K] HomDual K N →ₗ[K] HomDual K (M ⊗[K] N) :=
  (HomDual.linearEquiv K (M ⊗[K] N)).symm.toLinearMap.comp
    ((LinearMap.llcomp K (M ⊗[K] N) (K ⊗[K] K) K (TensorProduct.lid K K).toLinearMap).comp
      ((TensorProduct.homTensorHomMap (.id K) M N K K).comp
        (TensorProduct.map (HomDual.linearEquiv K M).toLinearMap
          (HomDual.linearEquiv K N).toLinearMap)))

@[simp] theorem dualTensorMap_tmul_apply {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : HomDual K M) (g : HomDual K N) (m : M) (n : N) :
    dualTensorMap K M N (f ⊗ₜ[K] g) (m ⊗ₜ[K] n) = f m * g n := by rfl

/-- When `M` and `N` are Hom-modules over `K`, `dualTensorMap K M N` is Hom-linear. -/
theorem isHomMap_dualTensorMap {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [HomModule K M] [AddCommGroup N] [Module K N] [HomModule K N] :
    IsHomMap (dualTensorMap K M N) := by
  rw [isHomMap_def]; apply TensorProduct.ext'; intro f g
  apply (HomDual.linearEquiv K (M ⊗[K] N)).injective; exact TensorProduct.ext' fun m n ↦ by simp

private lemma exists_dual_family_of_finset {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [DecidableEq ι] (s : Finset ι) {f : ι → (M →ₗ[K] K)}
    (hf : ∀ g : ι → K, ∑ i ∈ s, g i • f i = 0 → ∀ i ∈ s, g i = 0) :
    ∃ a : ι → M, ∀ i ∈ s, ∀ j ∈ s, f i (a j) = if i = j then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert i₀ s hi₀ ih =>
    obtain ⟨b, hb⟩ := ih fun g hg i hi ↦ by
      let g' : ι → K := fun k ↦ if k = i₀ then 0 else g k
      have hs : ∑ k ∈ s, g' k • f k = ∑ k ∈ s, g k • f k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [g', ne_of_mem_of_not_mem hk hi₀]
      have hg' : ∑ k ∈ insert i₀ s, g' k • f k = 0 := by
        rw [Finset.sum_insert hi₀, hs, hg]; simp [g']
      simpa [g', ne_of_mem_of_not_mem hi hi₀] using hf g' hg' i (Finset.mem_insert_of_mem hi)
    let P : M → M := fun m ↦ m - ∑ k ∈ s, f k m • b k
    have hP_s : ∀ j ∈ s, ∀ m : M, f j (P m) = 0 := fun j hj m ↦ by
      simp only [P, map_sub, map_sum, map_smul, smul_eq_mul]
      rw [show ∑ k ∈ s, f k m * f j (b k) = ∑ k ∈ s, f k m * (if j = k then (1 : K) else 0) from
        Finset.sum_congr rfl fun k hk ↦ by rw [hb j hj k hk]]; simp [hj]
    have hex : ∃ m₀ : M, f i₀ (P m₀) ≠ 0 := by
      by_contra h_all; push Not at h_all
      have hrel : f i₀ - ∑ k ∈ s, (f i₀ (b k)) • f k = 0 := by
        ext m; have hm := h_all m; simp only [P, map_sub, map_sum, map_smul, smul_eq_mul] at hm
        have hsum := map_sum (LinearMap.applyₗ m) (fun k ↦ (f i₀ (b k)) • f k) s
        simp only [LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, smul_eq_mul] at hsum
        simp only [LinearMap.sub_apply, LinearMap.zero_apply, hsum]; simpa [mul_comm] using hm
      let g : ι → K := fun k ↦ if k = i₀ then 1 else -f i₀ (b k)
      have hsum : ∑ k ∈ s, g k • f k = -∑ k ∈ s, (f i₀ (b k)) • f k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [g, ne_of_mem_of_not_mem hk hi₀]
      have hg : ∑ k ∈ insert i₀ s, g k • f k = 0 := by
        rw [Finset.sum_insert hi₀, hsum]
        simp only [g, ↓reduceIte, one_smul, ← sub_eq_add_neg, hrel]
      exact one_ne_zero (α := K) (by simpa [g] using hf g hg i₀ (Finset.mem_insert_self i₀ s))
    obtain ⟨m₀, hm₀⟩ := hex; let a₀ : M := (f i₀ (P m₀))⁻¹ • P m₀
    have ha₀_i₀ : f i₀ a₀ = 1 := by simp [a₀, inv_mul_cancel₀ hm₀]
    have ha₀_s : ∀ i ∈ s, f i a₀ = 0 := fun i hi ↦ by simp [a₀, hP_s i hi m₀]
    refine ⟨fun j ↦ if j = i₀ then a₀ else b j - f i₀ (b j) • a₀, fun i hi j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi_s <;>
      rcases Finset.mem_insert.mp hj with rfl | hj_s
    · simp [ha₀_i₀]
    · have hj_ne : j ≠ i := ne_of_mem_of_not_mem hj_s hi₀; simp [hj_ne, hj_ne.symm, ha₀_i₀]
    · simp [ne_of_mem_of_not_mem hi_s hi₀, ha₀_s i hi_s]
    · simp [ne_of_mem_of_not_mem hj_s hi₀, ha₀_s i hi_s, hb i hi_s j hj_s]

private def evalTensorLeft {K V W X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
    (φ : V →ₗ[K] (X →ₗ[K] K)) (x : X) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (TensorProduct.map ((LinearMap.applyₗ x).comp φ) .id)

private lemma exists_lift_right_of_eval {K V W W₀ X : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W₀] [Module K W₀] [AddCommGroup X]
    [Module K X] {φ : V →ₗ[K] (X →ₗ[K] K)} (hφ : Function.Injective φ) (ι : W₀ →ₗ[K] W)
    {z : V ⊗[K] W} (hz : ∀ x : X, ∃ w₀ : W₀, ι w₀ = evalTensorLeft φ x z) :
    ∃ z₀ : V ⊗[K] W₀, TensorProduct.map LinearMap.id ι z₀ = z := by
  classical
  let B := Module.Basis.ofVectorSpace K V; obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left B z
  have hli := (φ.linearIndependent_iff_of_injOn hφ.injOn).mpr B.linearIndependent
  obtain ⟨x, hx⟩ := exists_dual_family_of_finset c.support
    (fun g hg i hi ↦ linearIndependent_iff'.mp hli c.support g hg i hi)
  have hc_mem : ∀ j ∈ c.support, ∃ w₀ : W₀, ι w₀ = c j := fun j hj ↦ by
    obtain ⟨w₀, hw₀⟩ := hz (x j); refine ⟨w₀, hw₀.trans ?_⟩
    simp only [Finsupp.sum, map_sum, evalTensorLeft, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
      TensorProduct.map_tmul, LinearMap.applyₗ_apply_apply, LinearMap.id_apply,
      TensorProduct.lid_tmul]; rw [show ∑ i ∈ c.support, φ (B i) (x j) • c i =
      ∑ i ∈ c.support, (if i = j then (1 : K) else 0) • c i from
        Finset.sum_congr rfl fun i hi ↦ congrArg (· • c i) (hx i hi j hj)]; simp [hj]
  refine ⟨∑ j ∈ c.support.attach, B j.val ⊗ₜ[K] (hc_mem j.val j.property).choose, ?_⟩
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, Finsupp.sum]
  exact (Finset.sum_congr rfl fun j _ ↦ by rw [(hc_mem j.val j.property).choose_spec]).trans
    (Finset.sum_attach c.support (fun i ↦ B i ⊗ₜ[K] c i))

private lemma tensorPairingInjective {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {φ : V →ₗ[K] (X →ₗ[K] K)} (hφ : Function.Injective φ) {ψ : W →ₗ[K] (Y →ₗ[K] K)}
    (hψ : Function.Injective ψ) {Ψ : V ⊗[K] W →ₗ[K] HomDual K (X ⊗[K] Y)}
    (hΨ : ∀ v w x y, Ψ (v ⊗ₜ[K] w) (x ⊗ₜ[K] y) = φ v x * ψ w y) : Function.Injective Ψ := by
  have heval : ∀ z x y, Ψ z (x ⊗ₜ[K] y) = ψ (evalTensorLeft φ x z) y := fun z x y ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [evalTensorLeft, hΨ]
    | add _ _ hp hq => simp only [map_add, HomDual.add_apply, LinearMap.add_apply, hp, hq]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
  obtain ⟨z₀, hz₀⟩ := exists_lift_right_of_eval hφ (0 : Unit →ₗ[K] W) (z := z) fun x ↦
    ⟨(), (hψ (by ext y; rw [← heval, hz]; simp)).symm⟩
  rw [← hz₀]; clear hz₀; induction z₀ using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ hx hy => rw [map_add, hx, hy, add_zero]

/-- Over a field `K`, `dualTensorMap K M N` is injective. -/
theorem dualTensorMap_injective (K M N : Type*) [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] :
    Function.Injective (dualTensorMap K M N) :=
  tensorPairingInjective (HomDual.linearEquiv K M).injective (HomDual.linearEquiv K N).injective
    fun _ _ _ _ ↦ rfl

/-- Predicate characterizing `f : HomDual K A` lying in the finite dual `A°`. -/
def isFiniteDualPred {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [MonoidalHomAlgebra K A]
    (f : HomDual K A) : Prop :=
  ∃ t : HomDual K A ⊗[K] HomDual K A, ∀ a b : A, f (hmul K a b) = dualTensorMap K A A t (a ⊗ₜ[K] b)

/-- The `K`-submodule `finiteDualSubmodule K A` of `HomDual K A`. -/
def finiteDualSubmodule (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [MonoidalHomAlgebra K A] : Submodule K (HomDual K A) where
  carrier := {f | isFiniteDualPred f}; zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := by rintro _ _ ⟨tf, htf⟩ ⟨tg, htg⟩; exact ⟨tf + tg, fun a b ↦ by simp [htf, htg]⟩
  smul_mem' := by rintro r _ ⟨tf, htf⟩; exact ⟨r • tf, fun a b ↦ by simp [htf]⟩

/-- Dedicated carrier for the finite dual `A°` of a monoidal Hom-algebra `A` over a field `K`. -/
structure FiniteDual (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [MonoidalHomAlgebra K A] where
  /-- The underlying linear functional in `HomDual K A`. -/
  val : HomDual K A
  /-- Witness that `val` belongs to `finiteDualSubmodule K A`. -/
  property : val ∈ finiteDualSubmodule K A

section FiniteDualInsts
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [MonoidalHomAlgebra K A]
/-- `finiteDualSubmodule K A` is a Hom-submodule of `HomDual K A`. -/
instance instIsHomSubmoduleFiniteDual : IsHomSubmodule K (finiteDualSubmodule K A) where
  twist_mem' := by
    rintro f ⟨t, ht⟩; refine ⟨twist (R := K) t, fun a b ↦ ?_⟩
    rw [HomDual.twist_apply, ← hmul_twistInv, ht]; exact (DFunLike.congr_fun (congrArg
      HomDual.toLinearMap ((isHomMap_dualTensorMap (K := K)).map_twist t)) (a ⊗ₜ[K] b)).symm
  twistInv_mem' := by
    rintro f ⟨t, ht⟩; refine ⟨twistInv (R := K) t, fun a b ↦ ?_⟩
    rw [HomDual.twistInv_apply, ← hmul_twist, ht]; exact (DFunLike.congr_fun (congrArg
      HomDual.toLinearMap ((isHomMap_dualTensorMap (K := K)).map_twistInv t)) (a ⊗ₜ[K] b)).symm

/-- Function coercion evaluating `f : FiniteDual K A` directly on `A`. -/
instance instFunLikeFiniteDual : FunLike (FiniteDual K A) A K where
  coe f := f.val
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `K`-linear map class structure on `FiniteDual K A`. -/
instance instLinearMapClassFiniteDual : LinearMapClass (FiniteDual K A) K A K where
  map_add f := map_add f.val; map_smulₛₗ f := map_smulₛₗ f.val

@[ext] theorem FiniteDual.ext {f g : FiniteDual K A} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Additive group structure on `FiniteDual K A`. -/
instance instAddCommGroupFiniteDual : AddCommGroup (FiniteDual K A) where
  zero := ⟨0, Submodule.zero_mem _⟩; add f g :=
      ⟨f.val + g.val, Submodule.add_mem _ f.property g.property⟩
  neg f := ⟨-f.val, Submodule.neg_mem _ f.property⟩; sub f g :=
      ⟨f.val - g.val, Submodule.sub_mem _ f.property g.property⟩
  nsmul n f := ⟨n • f.val, nsmul_mem f.property n⟩; zsmul n f := ⟨n • f.val, zsmul_mem f.property n⟩
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  nsmul_zero _ := (by ext; exact zero_smul ℕ _); nsmul_succ _ _ := (by ext; exact succ_nsmul _ _)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _); add_comm _ _ := (by ext; exact add_comm _ _)
  zsmul_zero' _ := (by ext; exact zero_zsmul _)
  zsmul_succ' _ _ := (by ext; exact SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := (by ext; exact SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := (by ext; exact sub_eq_add_neg _ _)

/-- `K`-vector space structure on `FiniteDual K A`. -/
instance instModuleFiniteDual : Module K (FiniteDual K A) where
  smul r f := ⟨r • f.val, Submodule.smul_mem _ r f.property⟩
  one_smul _ := (by ext; exact one_smul K _); mul_smul r s _ := (by ext; exact mul_smul r s _)
  smul_zero r := (by ext; exact smul_zero r); smul_add r _ _ := (by ext; exact smul_add r _ _)
  add_smul r s _ := (by ext; exact add_smul r s _); zero_smul _ := (by ext; exact zero_smul K _)

/-- Hom-module structure on `FiniteDual K A` restricted from `HomDual K A`. -/
instance instHomModuleFiniteDual : HomModule K (FiniteDual K A) where
  twist := { toFun := fun f ↦ ⟨twist (R := K) f.val, twist_mem (R := K) f.property⟩,
             invFun := fun f ↦ ⟨twistInv (R := K) f.val, twistInv_mem (R := K) f.property⟩,
             left_inv := fun _ ↦ by ext a; simp, right_inv := fun _ ↦ by ext a; simp,
             map_add' := fun _ _ ↦ by ext a; rfl, map_smul' := fun _ _ ↦ by ext a; rfl }
end FiniteDualInsts

/-- Canonical `K`-linear inclusion `FiniteDual K A →ₗ[K] HomDual K A`. -/
def FiniteDual.valLinearMap (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [MonoidalHomAlgebra K A] : FiniteDual K A →ₗ[K] HomDual K A where
  toFun := FiniteDual.val; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical `K`-linear equivalence `FiniteDual K A ≃ₗ[K] finiteDualSubmodule K A`. -/
def FiniteDual.submoduleEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [MonoidalHomAlgebra K A] : FiniteDual K A ≃ₗ[K] finiteDualSubmodule K A where
  toFun f := ⟨f.val, f.property⟩; invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical `K`-linear embedding `FiniteDual K A ⊗[K] FiniteDual K A →ₗ[K] HomDual K (A ⊗ A)`. -/
def FiniteDual.tensorMap (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [MonoidalHomAlgebra K A] : FiniteDual K A ⊗[K] FiniteDual K A →ₗ[K] HomDual K (A ⊗[K] A) :=
  (dualTensorMap K A A).comp
    (TensorProduct.map (FiniteDual.valLinearMap K A) (FiniteDual.valLinearMap K A))

/-- Injectivity of `FiniteDual.tensorMap K A` over a field `K`. -/
theorem FiniteDual.tensorMap_injective (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [MonoidalHomAlgebra K A] : Function.Injective (FiniteDual.tensorMap K A) :=
  have hφ : Function.Injective
      ((HomDual.linearEquiv K A).toLinearMap.comp (FiniteDual.valLinearMap K A)) := fun _ _ h ↦
    FiniteDual.ext fun a ↦ DFunLike.congr_fun ((HomDual.linearEquiv K A).injective h) a
  tensorPairingInjective hφ hφ fun _ _ _ _ ↦ rfl

section FiniteDualCoalgebra
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [MonoidalHomAlgebra K A]
/-- Definitional unfolding of `isFiniteDualPred`. -/
theorem isFiniteDualPred_def (f : HomDual K A) : isFiniteDualPred f =
    ∃ t : HomDual K A ⊗[K] HomDual K A, ∀ a b : A, f (hmul K a b) =
      dualTensorMap K A A t (a ⊗ₜ[K] b) := by rfl

@[simp] theorem mem_finiteDualSubmodule (f : HomDual K A) :
    f ∈ finiteDualSubmodule K A ↔ isFiniteDualPred f := by rfl

@[simp] theorem FiniteDual.val_apply (f : FiniteDual K A) (a : A) : f.val a = f a := by rfl

@[simp] theorem FiniteDual.mk_apply (f : HomDual K A) (hf : f ∈ finiteDualSubmodule K A) (a : A) :
    (FiniteDual.mk f hf) a = f a := by rfl

@[simp] theorem FiniteDual.zero_apply (a : A) : (0 : FiniteDual K A) a = 0 := by rfl

@[simp] theorem FiniteDual.add_apply (f g : FiniteDual K A) (a) : (f + g) a = f a + g a := by rfl

@[simp] theorem FiniteDual.neg_apply (f : FiniteDual K A) (a : A) : (-f) a = -f a := by rfl

@[simp] theorem FiniteDual.sub_apply (f g : FiniteDual K A) (a) : (f - g) a = f a - g a := by rfl

@[simp] theorem FiniteDual.smul_apply (r : K) (f : FiniteDual K A) (a : A) :
    (r • f) a = r * f a := by rfl

@[simp] theorem FiniteDual.val_zero : (0 : FiniteDual K A).val = 0 := by rfl

@[simp] theorem FiniteDual.val_add (f g : FiniteDual K A) : (f + g).val = f.val + g.val := by rfl

@[simp] theorem FiniteDual.val_smul (r : K) (f : FiniteDual K A) : (r • f).val = r • f.val := by rfl

@[simp] theorem FiniteDual.val_twist (f : FiniteDual K A) :
    (twist (R := K) f).val = twist (R := K) f.val := by rfl

@[simp] theorem FiniteDual.val_twistInv (f : FiniteDual K A) :
    (twistInv (R := K) f).val = twistInv (R := K) f.val := by rfl

@[simp] theorem FiniteDual.twist_apply (f : FiniteDual K A) (a : A) :
    (twist (R := K) f) a = f (twistInv (R := K) a) := by rfl

@[simp] theorem FiniteDual.twistInv_apply (f : FiniteDual K A) (a : A) :
    (twistInv (R := K) f) a = f (twist (R := K) a) := by rfl

@[simp] theorem FiniteDual.valLinearMap_apply (f : FiniteDual K A) :
    FiniteDual.valLinearMap K A f = f.val := by rfl

@[simp] theorem FiniteDual.sum_apply {ι : Type*} (s : Finset ι) (f : ι → FiniteDual K A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum ((LinearMap.applyₗ a).comp
  ((HomDual.linearEquiv K A).toLinearMap.comp (FiniteDual.valLinearMap K A))) f s

/-- Injectivity of `FiniteDual.valLinearMap K A`. -/
theorem FiniteDual.valLinearMap_injective : Function.Injective (FiniteDual.valLinearMap K A) :=
  fun _ _ h ↦ FiniteDual.ext fun a ↦ DFunLike.congr_fun h a

/-- `FiniteDual.valLinearMap K A` is Hom-linear. -/
theorem FiniteDual.isHomMap_valLinearMap : IsHomMap (FiniteDual.valLinearMap K A) := by ext f a; rfl

@[simp] theorem FiniteDual.tensorMap_tmul_apply (u v : FiniteDual K A) (a b : A) :
    FiniteDual.tensorMap K A (u ⊗ₜ[K] v) (a ⊗ₜ[K] b) = u a * v b := by rfl

/-- `FiniteDual.tensorMap K A` is Hom-linear. -/
theorem FiniteDual.isHomMap_tensorMap : IsHomMap (FiniteDual.tensorMap K A) := by
  rw [isHomMap_def]; apply TensorProduct.ext'; intro u v
  apply (HomDual.linearEquiv K (A ⊗[K] A)).injective; exact TensorProduct.ext' fun a b ↦ by simp

private def translateLeftLinearMap (a₀ : A) : HomDual K A →ₗ[K] HomDual K A where
  toFun f := ⟨{ toFun := fun b ↦ f (hmul K a₀ b), map_add' := fun _ _ ↦ by simp [hmul_add],
                map_smul' := fun _ _ ↦ by simp [hmul_smul] }⟩
  map_add' _ _ := (by ext b; rfl); map_smul' _ _ := (by ext b; rfl)

private def translateRightLinearMap (b₀ : A) : HomDual K A →ₗ[K] HomDual K A where
  toFun f := ⟨{ toFun := fun a ↦ f (hmul K a b₀), map_add' := fun _ _ ↦ by simp [add_hmul],
                map_smul' := fun _ _ ↦ by simp [smul_hmul] }⟩
  map_add' _ _ := (by ext a; rfl); map_smul' _ _ := (by ext a; rfl)

private lemma translateLeftDual_mem_finiteDual {f : HomDual K A} (hf : f ∈ finiteDualSubmodule K A)
    (a₀ : A) : translateLeftLinearMap a₀ f ∈ finiteDualSubmodule K A := by
  obtain ⟨t, ht⟩ := hf; refine ⟨(TensorProduct.map (translateLeftLinearMap (twistInv (R := K) a₀))
    (twistInv (R := K)).toLinearMap) t, fun b c ↦ ?_⟩
  change f (hmul K a₀ (hmul K b c)) = _; rw [hom_assoc_right, ht]; clear ht
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp [translateLeftLinearMap]
  | add _ _ hu hv => simp only [map_add, HomDual.add_apply]; rw [hu, hv]

private lemma translateRightDual_mem_finiteDual {f : HomDual K A}
    (hf : f ∈ finiteDualSubmodule K A) (b₀ : A) :
    translateRightLinearMap b₀ f ∈ finiteDualSubmodule K A := by
  obtain ⟨t, ht⟩ := hf; refine ⟨(TensorProduct.map (twistInv (R := K)).toLinearMap
    (translateRightLinearMap (twistInv (R := K) b₀))) t, fun a b ↦ ?_⟩
  change f (hmul K (hmul K a b) b₀) = _; rw [hom_assoc_left, ht]; clear ht
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp [translateRightLinearMap]
  | add _ _ hu hv => simp only [map_add, HomDual.add_apply]; rw [hu, hv]

/-- Unique factorization of `(a, b) ↦ f (hmul K a b)` into `FiniteDual K A ⊗[K] FiniteDual K A`. -/
theorem FiniteDual.existsUnique_comul_rep (f : FiniteDual K A) :
    ∃! t : FiniteDual K A ⊗[K] FiniteDual K A,
      ∀ a b : A, f (hmul K a b) = FiniteDual.tensorMap K A t (a ⊗ₜ[K] b) := by
  obtain ⟨t₀, ht₀⟩ := f.property; let ι := FiniteDual.valLinearMap K A
  obtain ⟨z₁, hz₁⟩ := exists_lift_right_of_eval (HomDual.linearEquiv K A).injective ι (z := t₀)
    fun a ↦ ⟨⟨translateLeftLinearMap a f.val, translateLeftDual_mem_finiteDual f.property a⟩, by
      ext b; change f.val (hmul K a b) = _; rw [ht₀]; clear ht₀
      induction t₀ using TensorProduct.inductionOn with
      | tmul _ _ => simp [evalTensorLeft]
      | add _ _ hu hv => simp only [map_add, HomDual.add_apply]; rw [hu, hv]⟩
  let φ₂ := (HomDual.linearEquiv K A).toLinearMap.comp ι
  have hφ₂ : Function.Injective φ₂ := fun _ _ h ↦
    FiniteDual.valLinearMap_injective ((HomDual.linearEquiv K A).injective h)
  obtain ⟨t', ht'⟩ := exists_lift_right_of_eval hφ₂ ι
    (z := TensorProduct.comm K (HomDual K A) (FiniteDual K A) z₁) fun b ↦
    ⟨⟨translateRightLinearMap b f.val, translateRightDual_mem_finiteDual f.property b⟩, by
      ext a; change f.val (hmul K a b) = _; rw [ht₀, ← hz₁]; clear hz₁
      induction z₁ using TensorProduct.inductionOn with
      | tmul _ _ => simp [evalTensorLeft, φ₂, ι, mul_comm]
      | add _ _ hu hv => simp only [map_add, HomDual.add_apply]; rw [hu, hv]⟩
  have h1 : TensorProduct.map ι ι (TensorProduct.comm K _ _ t') =
      TensorProduct.map .id ι (TensorProduct.comm K _ _ (TensorProduct.map .id ι t')) := by
    clear ht'; induction t' using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hu hv => simp only [map_add]; rw [hu, hv]
  have h2 : TensorProduct.comm K _ _ (TensorProduct.comm K _ _ z₁) = z₁ := by
    clear hz₁ ht'; induction z₁ using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hu hv => simp only [map_add]; rw [hu, hv]
  have ht_spec : ∀ a b : A, f (hmul K a b) =
      FiniteDual.tensorMap K A (TensorProduct.comm K _ _ t') (a ⊗ₜ[K] b) := fun a b ↦ by
    rw [← FiniteDual.val_apply, ht₀ a b, FiniteDual.tensorMap, LinearMap.comp_apply, h1, ht', h2,
      hz₁]
  refine ⟨TensorProduct.comm K _ _ t', ht_spec, fun t₁ ht₁ ↦ FiniteDual.tensorMap_injective K A <|
    (HomDual.linearEquiv K (A ⊗[K] A)).injective <| TensorProduct.ext' fun a b ↦ ?_⟩
  change FiniteDual.tensorMap K A t₁ (a ⊗ₜ[K] b) =
    FiniteDual.tensorMap K A (TensorProduct.comm K _ _ t') (a ⊗ₜ[K] b)
  rw [← ht₁ a b, ← ht_spec a b]

private lemma choose_comul_spec (f : FiniteDual K A) (a b : A) : f (hmul K a b) =
    FiniteDual.tensorMap K A (FiniteDual.existsUnique_comul_rep f).exists.choose (a ⊗ₜ[K] b) :=
  (FiniteDual.existsUnique_comul_rep f).exists.choose_spec a b

private lemma choose_comul_eq_iff (f : FiniteDual K A) (t : FiniteDual K A ⊗[K] FiniteDual K A) :
    (FiniteDual.existsUnique_comul_rep f).exists.choose = t ↔
      ∀ a b : A, f (hmul K a b) = FiniteDual.tensorMap K A t (a ⊗ₜ[K] b) :=
  ⟨fun h ↦ h ▸ choose_comul_spec f, fun ht ↦ (FiniteDual.existsUnique_comul_rep f).unique
    (FiniteDual.existsUnique_comul_rep f).exists.choose_spec ht⟩

private def finiteDualEval3 :
    FiniteDual K A ⊗[K] (FiniteDual K A ⊗[K] FiniteDual K A) →ₗ[K] HomDual K (A ⊗[K] (A ⊗[K] A)) :=
  (dualTensorMap K A (A ⊗[K] A)).comp
    (TensorProduct.map (FiniteDual.valLinearMap K A) (FiniteDual.tensorMap K A))

private lemma finiteDualEval3_injective : Function.Injective (finiteDualEval3 (K := K) (A := A)) :=
  tensorPairingInjective
    (φ := (HomDual.linearEquiv K A).toLinearMap.comp (FiniteDual.valLinearMap K A))
    (ψ := (HomDual.linearEquiv K (A ⊗[K] A)).toLinearMap.comp (FiniteDual.tensorMap K A))
    (fun _ _ h ↦ FiniteDual.valLinearMap_injective ((HomDual.linearEquiv K A).injective h))
    (fun _ _ h ↦ FiniteDual.tensorMap_injective K A
      ((HomDual.linearEquiv K (A ⊗[K] A)).injective h)) fun _ _ _ _ ↦ rfl

omit [MonoidalHomAlgebra K A] in
private lemma homDual_tensor3_ext {P Q : HomDual K (A ⊗[K] (A ⊗[K] A))}
    (h : ∀ a b c : A, P (a ⊗ₜ[K] (b ⊗ₜ[K] c)) = Q (a ⊗ₜ[K] (b ⊗ₜ[K] c))) : P = Q := by
  apply (HomDual.linearEquiv K _).injective; apply TensorProduct.ext'; intro a bc
  induction bc using TensorProduct.inductionOn with
  | tmul b c => simpa using h a b c
  | add _ _ hx hy =>
    simp only [HomDual.linearEquiv_apply, TensorProduct.tmul_add, map_add] at hx hy ⊢
    exact congrArg₂ (· + ·) hx hy

private noncomputable def rawComul : FiniteDual K A →ₗ[K] FiniteDual K A ⊗[K] FiniteDual K A where
  toFun f := (FiniteDual.existsUnique_comul_rep f).exists.choose
  map_add' _ _ := by rw [choose_comul_eq_iff]; intro a b; simp [← choose_comul_spec]
  map_smul' _ _ := by rw [choose_comul_eq_iff]; intro a b; simp [← choose_comul_spec]

private def rawCounit : FiniteDual K A →ₗ[K] K where
  toFun f := f (one (R := K)); map_add' _ _ := (by simp); map_smul' _ _ := (by simp)

private lemma rawComul_spec (f : FiniteDual K A) (a b : A) :
    f (hmul K a b) = FiniteDual.tensorMap K A (rawComul f) (a ⊗ₜ[K] b) := choose_comul_spec f a b

/-- Canonical monoidal Hom-coalgebra structure on `FiniteDual K A` over a field `K`. -/
noncomputable instance instMonoidalHomCoalgebraFiniteDual :
    MonoidalHomCoalgebra K (FiniteDual K A) where
  comul :=
    { toFun := fun f ↦ (FiniteDual.existsUnique_comul_rep f).exists.choose,
      map_add' := fun _ _ ↦ by rw [choose_comul_eq_iff]; intro a b; simp [← choose_comul_spec],
      map_smul' := fun _ _ ↦ by rw [choose_comul_eq_iff]; intro a b; simp [← choose_comul_spec] }
  counit := { toFun := fun f ↦ f (one (R := K)), map_add' := fun _ _ ↦ by simp,
              map_smul' := fun _ _ ↦ by simp }
  comul_twist := by
    ext f; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk]
    rw [choose_comul_eq_iff]; intro a b
    have htw := DFunLike.congr_fun (congrArg HomDual.toLinearMap
      ((FiniteDual.isHomMap_tensorMap (K := K) (A := A)).map_twist (rawComul f))) (a ⊗ₜ[K] b)
    rw [FiniteDual.twist_apply, ← hmul_twistInv, choose_comul_spec]; exact htw.symm
  counit_twist := by ext f; simp
  hom_coassoc := by
    ext f; apply finiteDualEval3_injective; apply homDual_tensor3_ext; intro a b c
    have h_lhs : finiteDualEval3 ((TensorProduct.map (twistInv (R := K)).toLinearMap rawComul)
        (rawComul f)) (a ⊗ₜ[K] (b ⊗ₜ[K] c)) =
        FiniteDual.tensorMap K A (rawComul f) (twist (R := K) a ⊗ₜ[K] hmul K b c) := by
      induction rawComul f using TensorProduct.inductionOn with
      | tmul _ _ => simp [finiteDualEval3, rawComul, ← choose_comul_spec]
      | add _ _ hx hy => simp only [map_add, HomDual.add_apply, hx, hy]
    have h_rhs : finiteDualEval3 ((TensorProduct.assoc K _ _ _).toLinearMap
        ((TensorProduct.map rawComul (twistInv (R := K)).toLinearMap) (rawComul f)))
        (a ⊗ₜ[K] (b ⊗ₜ[K] c)) =
        FiniteDual.tensorMap K A (rawComul f) (hmul K a b ⊗ₜ[K] twist (R := K) c) := by
      induction rawComul f using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
            FiniteDual.tensorMap_tmul_apply]
        rw [rawComul_spec u a b]; induction rawComul u using TensorProduct.inductionOn with
        | tmul _ _ => simp [finiteDualEval3, mul_assoc]
        | add _ _ hx hy =>
          simp only [TensorProduct.add_tmul, map_add, HomDual.add_apply, add_mul, hx, hy]
      | add _ _ hx hy => simp only [map_add, HomDual.add_apply, hx, hy]
    exact (h_lhs.trans (by simp [rawComul, ← choose_comul_spec, hom_assoc])).trans h_rhs.symm
  counit_comul_left := by
    ext f a; change ((TensorProduct.lid K (FiniteDual K A))
      ((TensorProduct.map rawCounit LinearMap.id) (rawComul f))) a = f (twist (R := K) a)
    rw [← one_hmul (R := K) a, rawComul_spec]; generalize rawComul f = tf
    induction tf using TensorProduct.inductionOn with
    | tmul _ _ => simp [rawCounit]
    | add _ _ hx hy => simp only [map_add, FiniteDual.add_apply, HomDual.add_apply]; rw [hx, hy]
  counit_comul_right := by
    ext f a; change ((TensorProduct.rid K (FiniteDual K A))
      ((TensorProduct.map LinearMap.id rawCounit) (rawComul f))) a = f (twist (R := K) a)
    rw [← hmul_one (R := K) a, rawComul_spec]; generalize rawComul f = tf
    induction tf using TensorProduct.inductionOn with
    | tmul _ _ => simp [rawCounit, mul_comm]
    | add _ _ hx hy => simp only [map_add, FiniteDual.add_apply, HomDual.add_apply]; rw [hx, hy]

@[simp] theorem FiniteDual.counit_apply (f : FiniteDual K A) :
    counit (R := K) f = f (one (R := K)) := by rfl

@[simp] theorem FiniteDual.tensorMap_comul_apply (f : FiniteDual K A) (a b : A) :
    FiniteDual.tensorMap K A (comul (R := K) f) (a ⊗ₜ[K] b) = f (hmul K a b) :=
  (choose_comul_spec f a b).symm

/-- Characterization of `comul f` on `FiniteDual K A` via `FiniteDual.tensorMap K A`. -/
theorem FiniteDual.comul_eq_iff (f : FiniteDual K A) (t : FiniteDual K A ⊗[K] FiniteDual K A) :
    comul (R := K) f = t ↔ ∀ a b : A, f (hmul K a b) = FiniteDual.tensorMap K A t (a ⊗ₜ[K] b) :=
  choose_comul_eq_iff f t

/-- Finite-sum characterization of `comul f` on `FiniteDual K A`. -/
theorem FiniteDual.comul_eq_sum_iff {ι : Type*} (s : Finset ι) (f : FiniteDual K A)
    (u v : ι → FiniteDual K A) : comul (R := K) f = ∑ i ∈ s, u i ⊗ₜ[K] v i ↔
      ∀ a b : A, f (hmul K a b) = ∑ i ∈ s, u i a * v i b := by
  rw [FiniteDual.comul_eq_iff]; simp [map_sum]

/-- If `A` admits a finite `K`-basis, every functional belongs to `finiteDualSubmodule K A`. -/
theorem mem_finiteDualSubmodule_of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι K A)
    (f : HomDual K A) : f ∈ finiteDualSubmodule K A := by
  cases nonempty_fintype ι
  refine ⟨∑ i : ι, (⟨b.coord i⟩ : HomDual K A) ⊗ₜ[K] translateLeftLinearMap (b i) f, fun x y ↦ ?_⟩
  have hx := congrArg (translateRightLinearMap y f) (b.sum_repr x).symm
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  simpa [translateRightLinearMap, translateLeftLinearMap, Module.Basis.coord_apply] using hx
end FiniteDualCoalgebra

section FiniteDualBialgebra
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomBialgebra K H]
/-- The counit `one : HomDual K H` belongs to `finiteDualSubmodule K H`. -/
theorem one_mem_finiteDualSubmodule : (one (R := K) : HomDual K H) ∈ finiteDualSubmodule K H :=
  ⟨one (R := K) ⊗ₜ[K] one (R := K), fun a b ↦ by simp⟩

private lemma dualTensorMap_hmul_spec {f g : HomDual K H} {tf tg : HomDual K H ⊗[K] HomDual K H}
    (hf : ∀ x y : H, f (hmul K x y) = dualTensorMap K H H tf (x ⊗ₜ[K] y))
    (hg : ∀ x y : H, g (hmul K x y) = dualTensorMap K H H tg (x ⊗ₜ[K] y)) (a b : H) :
    (hmul K f g) (hmul K a b) = dualTensorMap K H H (hmul K tf tg) (a ⊗ₜ[K] b) := by
  have h1 : ∀ t₁ t₂ : HomDual K H ⊗[K] HomDual K H, dualTensorMap K H H (hmul K t₁ t₂) (a ⊗ₜ[K] b) =
      (TensorProduct.lid K K) ((TensorProduct.map (dualTensorMap K H H t₁).toLinearMap
        (dualTensorMap K H H t₂).toLinearMap) (TensorProduct.tensorTensorTensorComm K H H H H
          (comul (R := K) a ⊗ₜ[K] comul (R := K) b))) := fun t₁ t₂ ↦ by
    induction t₁ using TensorProduct.inductionOn with
    | tmul _ _ =>
      induction t₂ using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [hmul_tmul, dualTensorMap_tmul_apply, HomDual.hmul_apply]
        generalize comul (R := K) a = ca; generalize comul (R := K) b = cb
        induction ca using TensorProduct.inductionOn with
        | tmul _ _ =>
          induction cb using TensorProduct.inductionOn with
          | tmul _ _ => simp [smul_eq_mul]; ring
          | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]
        | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]
      | add _ _ hu hv => simp only [hmul_add, map_add, HomDual.add_apply, HomDual.toLinearMap_add,
          TensorProduct.map_add_right, LinearMap.add_apply, hu, hv]
    | add _ _ hu hv => simp only [add_hmul, map_add, HomDual.add_apply, HomDual.toLinearMap_add,
        TensorProduct.map_add_left, LinearMap.add_apply, hu, hv]
  rw [HomDual.hmul_apply, comul_hmul, h1 tf tg]
  generalize comul (R := K) a = ca; generalize comul (R := K) b = cb
  induction ca using TensorProduct.inductionOn with
  | tmul _ _ =>
    induction cb using TensorProduct.inductionOn with
    | tmul _ _ => simp [hf, hg]
    | add _ _ hx hy => simp only [hmul_add, TensorProduct.tmul_add, map_add, hx, hy]
  | add _ _ hx hy => simp only [add_hmul, TensorProduct.add_tmul, map_add, hx, hy]

/-- `finiteDualSubmodule K H` is closed under convolution multiplication `hmul K`. -/
theorem hmul_mem_finiteDualSubmodule {f g : HomDual K H} (hf : f ∈ finiteDualSubmodule K H)
    (hg : g ∈ finiteDualSubmodule K H) : hmul K f g ∈ finiteDualSubmodule K H := by
  obtain ⟨tf, htf⟩ := hf; obtain ⟨tg, htg⟩ := hg
  exact ⟨hmul K tf tg, dualTensorMap_hmul_spec htf htg⟩

/-- Convolution monoidal Hom-algebra structure on `FiniteDual K H` restricted from `HomDual K H`. -/
instance instMonoidalHomAlgebraFiniteDual : MonoidalHomAlgebra K (FiniteDual K H) where
  mul := TensorProduct.lift <| LinearMap.mk₂ K
    (fun f g ↦ ⟨hmul K f.val g.val, hmul_mem_finiteDualSubmodule f.property g.property⟩)
    (fun _ _ _ ↦ by ext h; simp) (fun _ _ _ ↦ by ext h; simp)
    (fun _ _ _ ↦ by ext h; simp) (fun _ _ _ ↦ by ext h; simp)
  one := ⟨one (R := K), one_mem_finiteDualSubmodule⟩
  mul_twist f g := by
    ext h; simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, FiniteDual.val_twist,
      FiniteDual.mk_apply, FiniteDual.twist_apply, hmul_twist, HomDual.twist_apply]
  twist_one := by ext h; simp
  hom_assoc f g k := by
    ext h; simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, FiniteDual.val_twist,
      FiniteDual.mk_apply, hom_assoc]
  one_mul f := (by ext h; simp); mul_one f := (by ext h; simp)

@[simp] theorem FiniteDual.val_one : (one (R := K) : FiniteDual K H).val = one (R := K) := by rfl

@[simp] theorem FiniteDual.one_apply (h : H) :
    (one (R := K) : FiniteDual K H) h = counit (R := K) h := by rfl

@[simp] theorem FiniteDual.val_hmul (f g : FiniteDual K H) :
    (hmul K f g).val = hmul K f.val g.val := by rfl

@[simp] theorem FiniteDual.hmul_apply (f g : FiniteDual K H) (h : H) :
    (hmul K f g) h = (hmul K f.val g.val) h := by rfl

/-- Canonical monoidal Hom-bialgebra structure on `FiniteDual K H` over a field `K`. -/
noncomputable instance instMonoidalHomBialgebraFiniteDual :
    MonoidalHomBialgebra K (FiniteDual K H) where
  comul_hmul f g := by
    rw [FiniteDual.comul_eq_iff]; intro a b; let ι := FiniteDual.valLinearMap K H
    have hval : TensorProduct.map ι ι (hmul K (comul (R := K) f) (comul (R := K) g)) =
        hmul K (TensorProduct.map ι ι (comul (R := K) f))
          (TensorProduct.map ι ι (comul (R := K) g)) := by
      induction comul (R := K) f using TensorProduct.inductionOn with
      | tmul _ _ =>
        induction comul (R := K) g using TensorProduct.inductionOn with
        | tmul _ _ => simp [ι] | add _ _ hu hv => simp only [hmul_add, map_add, hu, hv]
      | add _ _ hu hv => simp only [add_hmul, map_add, hu, hv]
    simp only [FiniteDual.tensorMap, LinearMap.comp_apply, FiniteDual.hmul_apply]
    rw [show TensorProduct.map (FiniteDual.valLinearMap K H) (FiniteDual.valLinearMap K H)
      (hmul K (comul (R := K) f) (comul (R := K) g)) = _ from hval]
    exact dualTensorMap_hmul_spec (fun x y ↦ (FiniteDual.tensorMap_comul_apply f x y).symm)
      (fun x y ↦ (FiniteDual.tensorMap_comul_apply g x y).symm) a b
  comul_one := by rw [FiniteDual.comul_eq_iff]; intro a b; simp
  counit_hmul f g := by
    simp [FiniteDual.counit_apply, FiniteDual.hmul_apply, HomDual.hmul_apply, comul_one_apply]
  counit_one := by simp

/-- Left Hom-module hit action of `FiniteDual K H` on `H` restricted from `HomDual K H`. -/
instance instHomLeftModuleFiniteDual : HomLeftModule K (FiniteDual K H) H where
  hlact := (bulletMap K H).comp (TensorProduct.map (FiniteDual.valLinearMap K H) LinearMap.id)
  hlact_twist X h := (by simp); one_hlact h := (by simp)
  hom_mul_hlact X Y h := by simpa using hmul_bullet_twist (R := K) X.val Y.val h

@[simp] theorem FiniteDual.hsmulLeft_eq_bullet (X : FiniteDual K H) (h : H) :
    hsmulLeft K X h = bullet K X.val h := by rw [hsmulLeft_def]; exact bulletMap_tmul X.val h
end FiniteDualBialgebra

section FiniteDualHopfAlgebra
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
private def antipodePullbackDual : HomDual K H →ₗ[K] HomDual K H where
  toFun f := ⟨f.toLinearMap.comp (antipode (R := K) (H := H))⟩
  map_add' _ _ := (by ext h; rfl); map_smul' _ _ := (by ext h; rfl)

/-- Precomposition with `antipode : H →ₗ[K] H` preserves `finiteDualSubmodule K H`. -/
theorem antipode_comp_mem_finiteDualSubmodule {f : HomDual K H} (hf : f ∈ finiteDualSubmodule K H) :
    (⟨f.toLinearMap.comp (antipode (R := K) (H := H))⟩ : HomDual K H) ∈ finiteDualSubmodule K H :=
  by
    obtain ⟨t, ht⟩ := hf; refine ⟨(TensorProduct.map antipodePullbackDual antipodePullbackDual)
      ((TensorProduct.comm K (HomDual K H) (HomDual K H)) t), fun a b ↦ ?_⟩
    simp only [HomDual.mk_apply, LinearMap.comp_apply, antipode_hmul, HomDual.toLinearMap_apply]
    rw [ht (antipode (R := K) b) (antipode (R := K) a)]; clear ht
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => simp [antipodePullbackDual, mul_comm]
    | add _ _ hu hv => simp only [map_add, HomDual.add_apply]; rw [hu, hv]

private lemma finiteDual_conv_eq (p q : FiniteDual K H →ₗ[K] FiniteDual K H)
    (u v : H →ₗ[K] H) (hp : ∀ g x, p g x = g (u x)) (hq : ∀ g x, q g x = g (v x))
    (huv : convMul K u v = convOne K H H) :
    convMul K p q = convOne K (FiniteDual K H) (FiniteDual K H) := by
  ext f h; simp only [convMul_apply, convOne_apply]
  have hs := DFunLike.congr_fun huv h; simp only [convMul_apply, convOne_apply] at hs
  have h_tf : (FiniteDual.tensorMap K H (comul (R := K) f)).toLinearMap =
      f.val.toLinearMap.comp (mul (R := K)) := TensorProduct.ext' fun x y ↦ by simp [← hmul_def]
  have h_pair : ((mul (R := K)) ((TensorProduct.map p q) (comul (R := K) f))) h =
      FiniteDual.tensorMap K H (comul (R := K) f) ((TensorProduct.map u v) (comul (R := K) h)) := by
    clear h_tf; generalize comul (R := K) f = tf; induction tf using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.map_tmul, ← hmul_def, FiniteDual.hmul_apply, HomDual.hmul_apply]
      generalize comul (R := K) h = ch; induction ch using TensorProduct.inductionOn with
      | tmul _ _ => simp [hp, hq] | add _ _ hx hy => simp only [map_add]; rw [hx, hy]
    | add _ _ hx hy => simp only [map_add, FiniteDual.add_apply, HomDual.add_apply]; rw [hx, hy]
  have h_rhs := DFunLike.congr_fun h_tf ((TensorProduct.map u v) (comul (R := K) h))
  simp only [HomDual.toLinearMap_apply, LinearMap.comp_apply, FiniteDual.val_apply] at h_rhs
  rw [h_pair, h_rhs, hs, map_smul, smul_eq_mul, mul_comm]; simp

/-- Canonical monoidal Hom-Hopf algebra structure on `FiniteDual K H` over a field `K`. -/
noncomputable instance instMonoidalHomHopfAlgebraFiniteDual :
    MonoidalHomHopfAlgebra K (FiniteDual K H) where
  antipode := { toFun := fun f ↦ ⟨⟨f.val.toLinearMap.comp (antipode (R := K) (H := H))⟩,
                  antipode_comp_mem_finiteDualSubmodule f.property⟩,
                map_add' := fun _ _ ↦ by ext h; rfl, map_smul' := fun _ _ ↦ by ext h; rfl }
  antipode_twist := by ext f h; simp [antipode_twistInv_apply]
  mul_antipode_comul := by
    exact finiteDual_conv_eq _ .id (antipode (R := K)) .id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      convMul_antipode_id
  mul_comul_antipode := by
    exact finiteDual_conv_eq .id _ .id (antipode (R := K)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      convMul_id_antipode

@[simp] theorem FiniteDual.antipode_apply (f : FiniteDual K H) (h : H) :
    (antipode (R := K) f) h = f (antipode (R := K) h) := by rfl

@[simp] theorem FiniteDual.val_antipode (f : FiniteDual K H) :
    (antipode (R := K) f).val = ⟨f.val.toLinearMap.comp (antipode (R := K))⟩ := by rfl
end FiniteDualHopfAlgebra

end MonoidalHom
