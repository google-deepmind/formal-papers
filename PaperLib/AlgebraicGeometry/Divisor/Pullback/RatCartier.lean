module

public import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse

import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Rational and Real Cartier Divisors, Flatness, and Clearing Denominators

We define the $\mathbb{Q}$- and $\mathbb{R}$-vector spaces of rational and real Cartier divisors
$\mathrm{Cart}_{\mathbb{Q}}(X) = \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cart}(X)$ and
$\mathrm{Cart}_{\mathbb{R}}(X) = \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Cart}(X)$ on an
integral scheme $X$, construct their functorial dominant pullbacks and $\mathbb{Z}$-flatness
injectivity of the extended cycle maps, establish clearing denominators for $\mathbb{Q}$-linear
equivalence, and record concrete non-degenerate witnesses on $\mathrm{Spec}\,\mathbb{Q} \to
\mathrm{Spec}\,\mathbb{Z}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor`,
  `TauCeti.AlgebraicGeometry.Scheme.RealCartierDivisor`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toRatCartierDivisor`,
  `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.toRealCartierDivisor`: scalar extensions
  $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cart}(X)$ and
  $\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Cart}(X)$.
- `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.pullback`,
  `TauCeti.AlgebraicGeometry.Scheme.RealCartierDivisor.pullback`: functorial dominant pullbacks
  (`pullback_id`, `pullback_comp`).
- `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.principalLinearMap`,
  `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.IsQLinearEquiv`,
  `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.isQLinearEquiv_tmul_one_iff`:
  $\mathbb{Q}$-linear equivalence, invariance under dominant pullback, and clearing denominators.
- `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.toWeilDivisorLinearMap`,
  `TauCeti.AlgebraicGeometry.Scheme.RealCartierDivisor.toWeilDivisorLinearMap`,
  `Scheme.RatCartierDivisor.toWeilDivisorLinearMap_injective_of_injective`,
  `Scheme.RealCartierDivisor.toWeilDivisorLinearMap_injective_of_injective`:
  $\mathbb{Q}$- and $\mathbb{R}$-extended cycle homomorphisms and injectivity via
  $\mathbb{Z}$-flatness.
- `TauCeti.AlgebraicGeometry.specRatToSpecInt`, `TauCeti.AlgebraicGeometry.specIntTwoUnit`,
  `TauCeti.AlgebraicGeometry.specIntTwoDivisor`,
  `TauCeti.AlgebraicGeometry.instNontrivialCartierDivisorSpecInt`: concrete non-degenerate
  witnesses on $\mathrm{Spec}\,\mathbb{Z}$ and $\mathrm{Spec}\,\mathbb{Q} \to
  \mathrm{Spec}\,\mathbb{Z}$.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace Scheme

/-- The $\mathbb{Q}$-vector space $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cart}(X)$ of
$\mathbb{Q}$-Cartier divisors on an integral scheme $X$. -/
abbrev RatCartierDivisor (X : Scheme.{u}) [IsIntegral X] : Type u :=
  ℚ ⊗[ℤ] CartierDivisor X

/-- The $\mathbb{R}$-vector space $\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Cart}(X)$ of
$\mathbb{R}$-Cartier divisors on an integral scheme $X$. -/
abbrev RealCartierDivisor (X : Scheme.{u}) [IsIntegral X] : Type u :=
  ℝ ⊗[ℤ] CartierDivisor X

/-- Canonical additive homomorphism $\mathrm{Cart}(X) \to \mathrm{Cart}_{\mathbb{Q}}(X)$ sending $D$
to $1 \otimes D$. -/
noncomputable def CartierDivisor.toRatCartierDivisor {X : Scheme.{u}} [IsIntegral X] :
    CartierDivisor X →+ RatCartierDivisor X :=
  (TensorProduct.mk ℤ ℚ (CartierDivisor X) 1).toAddMonoidHom

/-- Definitional unfolding of `toRatCartierDivisor`. -/
lemma CartierDivisor.toRatCartierDivisor_def {X : Scheme.{u}} [IsIntegral X] :
    (CartierDivisor.toRatCartierDivisor (X := X)) =
      (TensorProduct.mk ℤ ℚ (CartierDivisor X) 1).toAddMonoidHom := by rfl

/-- Evaluation of `toRatCartierDivisor` on an integral Cartier divisor `D`. -/
@[simp, grind =]
lemma CartierDivisor.toRatCartierDivisor_apply {X : Scheme.{u}} [IsIntegral X]
    (D : CartierDivisor X) : D.toRatCartierDivisor = (1 : ℚ) ⊗ₜ[ℤ] D := by rfl

namespace RatCartierDivisor

section Integral

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Scalar extension $\mathrm{Cart}_{\mathbb{Q}}(X) \toₗ[\mathbb{Q}] \mathrm{Cart}_{\mathbb{R}}(X)$
induced by $\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
noncomputable def toRealCartierDivisor :
    RatCartierDivisor X →ₗ[ℚ] RealCartierDivisor X where
  toFun := TensorProduct.map ((Algebra.linearMap ℚ ℝ).restrictScalars ℤ) LinearMap.id
  map_add' := map_add _
  map_smul' q x := by
    induction x using TensorProduct.inductionOn with
    | tmul r D =>
      simp only [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, Algebra.linearMap_apply, LinearMap.id_coe, id_eq]
      change ((q * r : ℚ) : ℝ) ⊗ₜ[ℤ] D = (q • (r : ℝ)) ⊗ₜ[ℤ] D
      rw [Rat.smul_def, Rat.cast_mul]
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

/-- Action of `toRealCartierDivisor` on a pure tensor `q ⊗ₜ[ℤ] D`. -/
@[simp, grind =]
lemma toRealCartierDivisor_tmul (q : ℚ) (D : CartierDivisor X) :
    toRealCartierDivisor (q ⊗ₜ[ℤ] D) = (q : ℝ) ⊗ₜ[ℤ] D := by rfl

/-- Dominant pullback of $\mathbb{Q}$-Cartier divisors by $\mathbb{Q}$-base-change. -/
noncomputable def pullback (f : X ⟶ Y) [IsDominant f] :
    RatCartierDivisor Y →ₗ[ℚ] RatCartierDivisor X :=
  LinearMap.baseChange ℚ (CartierDivisor.pullback f).toIntLinearMap

/-- Definitional unfolding of `pullback`. -/
lemma pullback_def (f : X ⟶ Y) [IsDominant f] :
    pullback f = LinearMap.baseChange ℚ (CartierDivisor.pullback f).toIntLinearMap := by rfl

/-- Action of `RatCartierDivisor.pullback f` on a pure tensor `q ⊗ₜ[ℤ] D`. -/
@[simp, grind =]
lemma pullback_tmul (f : X ⟶ Y) [IsDominant f] (q : ℚ) (D : CartierDivisor Y) :
    pullback f (q ⊗ₜ[ℤ] D) = q ⊗ₜ[ℤ] CartierDivisor.pullback f D := by rfl

/-- Identity functoriality of `RatCartierDivisor.pullback`. -/
@[simp, grind =]
theorem pullback_id : pullback (𝟙 X) = LinearMap.id := by ext D; simp [pullback_def]

/-- Composition functoriality of `RatCartierDivisor.pullback` along dominant morphisms. -/
@[simp, grind =]
theorem pullback_comp [IsIntegral Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    pullback (f ≫ g) = (pullback f).comp (pullback g) := by ext D; simp [pullback_def]

variable (X) in
/-- The $\mathbb{Q}$-linear principal $\mathbb{Q}$-Cartier divisor homomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} K(X)^\times \to \mathrm{Cart}_{\mathbb{Q}}(X)$. -/
noncomputable def principalLinearMap :
    (ℚ ⊗[ℤ] Additive X.functionFieldˣ) →ₗ[ℚ] RatCartierDivisor X :=
  LinearMap.baseChange ℚ (principalCartierDivisorAddHom X).toIntLinearMap

variable (X) in
/-- Definitional unfolding of `principalLinearMap`. -/
lemma principalLinearMap_def :
    principalLinearMap X =
      LinearMap.baseChange ℚ (principalCartierDivisorAddHom X).toIntLinearMap := by rfl

/-- Action of `principalLinearMap X` on a pure tensor `q ⊗ₜ[ℤ] g`. -/
@[simp, grind =]
lemma principalLinearMap_tmul (q : ℚ) (g : Additive X.functionFieldˣ) :
    principalLinearMap X (q ⊗ₜ[ℤ] g) = q ⊗ₜ[ℤ] principalCartierDivisor X (Additive.toMul g) := by
  rw [principalLinearMap_def, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    principalCartierDivisorAddHom_apply]

/-- Two $\mathbb{Q}$-Cartier divisors $D_1, D_2$ on $X$ are *$\mathbb{Q}$-linearly equivalent*
when $D_1 - D_2$ lies in the image of `principalLinearMap X`. -/
def IsQLinearEquiv (D₁ D₂ : RatCartierDivisor X) : Prop :=
  D₁ - D₂ ∈ LinearMap.range (principalLinearMap X)

/-- Characterization of `IsQLinearEquiv` via membership of `D₁ - D₂` in
`LinearMap.range (principalLinearMap X)`. -/
@[simp, grind =]
lemma isQLinearEquiv_iff {D₁ D₂ : RatCartierDivisor X} :
    IsQLinearEquiv D₁ D₂ ↔ D₁ - D₂ ∈ LinearMap.range (principalLinearMap X) := Iff.rfl

/-- $\mathbb{Q}$-linear equivalence of $\mathbb{Q}$-Cartier divisors is reflexive. -/
@[refl]
theorem isQLinearEquiv_refl (D : RatCartierDivisor X) : IsQLinearEquiv D D := by
  rw [isQLinearEquiv_iff, sub_self]; exact Submodule.zero_mem _

/-- $\mathbb{Q}$-linear equivalence of $\mathbb{Q}$-Cartier divisors is symmetric. -/
theorem isQLinearEquiv_symm {D₁ D₂ : RatCartierDivisor X} (h : IsQLinearEquiv D₁ D₂) :
    IsQLinearEquiv D₂ D₁ := by
  rw [isQLinearEquiv_iff, ← neg_sub]; exact Submodule.neg_mem _ h

/-- $\mathbb{Q}$-linear equivalence of $\mathbb{Q}$-Cartier divisors is transitive. -/
theorem isQLinearEquiv_trans {D₁ D₂ D₃ : RatCartierDivisor X}
    (h₁₂ : IsQLinearEquiv D₁ D₂) (h₂₃ : IsQLinearEquiv D₂ D₃) :
    IsQLinearEquiv D₁ D₃ := by
  rw [isQLinearEquiv_iff, ← sub_add_sub_cancel D₁ D₂ D₃]; exact Submodule.add_mem _ h₁₂ h₂₃

/-- Dominant pullback preserves $\mathbb{Q}$-linear equivalence of $\mathbb{Q}$-Cartier divisors. -/
theorem IsQLinearEquiv.pullback {D₁ D₂ : RatCartierDivisor Y} (h : IsQLinearEquiv D₁ D₂)
    (f : X ⟶ Y) [IsDominant f] :
    IsQLinearEquiv (pullback f D₁) (pullback f D₂) := by
  rcases h with ⟨z, hz⟩
  refine ⟨LinearMap.baseChange ℚ
    (Units.map f.functionFieldMap.hom.toMonoidHom).toAdditive.toIntLinearMap z, ?_⟩
  rw [← map_sub, ← hz]
  have hcomm : ∀ w : ℚ ⊗[ℤ] Additive Y.functionFieldˣ,
      principalLinearMap X
        (LinearMap.baseChange ℚ
          (Units.map f.functionFieldMap.hom.toMonoidHom).toAdditive.toIntLinearMap w) =
      RatCartierDivisor.pullback f (principalLinearMap Y w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul q g => simp
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  exact hcomm z

/-- **Clearing denominators for $\mathbb{Q}$-linear equivalence.** For integral Cartier divisors
$E_1, E_2 \in \mathrm{Cart}(X)$, the $\mathbb{Q}$-Cartier divisors $1 \otimes E_1$ and
$1 \otimes E_2$ are $\mathbb{Q}$-linearly equivalent if and only if there exist $m \in \mathbb{N}$
with $0 < m$ and $h \in K(X)^\times$ such that $m \cdot (E_1 - E_2) = \mathrm{div}(h)$. -/
theorem isQLinearEquiv_tmul_one_iff (E₁ E₂ : CartierDivisor X) :
    IsQLinearEquiv ((1 : ℚ) ⊗ₜ[ℤ] E₁) ((1 : ℚ) ⊗ₜ[ℤ] E₂) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ h : X.functionFieldˣ,
        m • (E₁ - E₂) = principalCartierDivisor X h := by
  rw [isQLinearEquiv_iff, ← TensorProduct.tmul_sub, principalLinearMap_def]
  set φ := principalCartierDivisorAddHom X
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, g, hsg⟩ := IsLocalizedModule.exists_integer_multiple (ℤ⁰)
      (TensorProduct.mk ℤ ℚ (Additive X.functionFieldˣ) 1) x
    have hs0 : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
    have hmap := congrArg (LinearMap.baseChange ℚ φ.toIntLinearMap) hsg
    rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.map_smul_of_tower, hx] at hmap
    have hsmul : (s : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] (E₁ - E₂)) =
        (1 : ℚ) ⊗ₜ[ℤ] ((s : ℤ) • (E₁ - E₂)) :=
      (LinearMap.map_smul (TensorProduct.mk ℤ ℚ (CartierDivisor X) 1) (s : ℤ) (E₁ - E₂)).symm
    rw [hsmul] at hmap
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists (ℤ⁰)
      (TensorProduct.mk ℤ ℚ (CartierDivisor X) 1)).mp hmap
    have ht0 : (t : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.property
    simp only [Submonoid.smul_def, ← map_zsmul, ← mul_smul] at ht
    set k : ℤ := (t : ℤ) * (s : ℤ)
    have hk0 : k ≠ 0 := mul_ne_zero ht0 hs0
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk0, ?_⟩
    rcases le_or_gt 0 k with hk | hk
    · refine ⟨Additive.toMul ((t : ℤ) • g), ?_⟩
      have hknat : (k.natAbs : ℤ) = k := by omega
      rw [← Nat.cast_smul_eq_nsmul ℤ, hknat, ← ht]
      exact principalCartierDivisorAddHom_apply X ((t : ℤ) • g)
    · refine ⟨Additive.toMul (-((t : ℤ) • g)), ?_⟩
      have hknat : (k.natAbs : ℤ) = -k := by omega
      rw [← Nat.cast_smul_eq_nsmul ℤ, hknat, neg_smul, ← ht, ← map_neg]
      exact principalCartierDivisorAddHom_apply X (-((t : ℤ) • g))
  · rintro ⟨m, hm, h, hh⟩
    refine ⟨((m : ℚ)⁻¹) ⊗ₜ[ℤ] Additive.ofMul h, ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hnsmul : (1 : ℚ) ⊗ₜ[ℤ] (m • (E₁ - E₂)) = m • ((1 : ℚ) ⊗ₜ[ℤ] (E₁ - E₂)) :=
      map_nsmul (TensorProduct.mk ℤ ℚ (CartierDivisor X) 1) m (E₁ - E₂)
    have hmul : (m : ℚ) •
          (LinearMap.baseChange ℚ φ.toIntLinearMap (((m : ℚ)⁻¹) ⊗ₜ[ℤ] Additive.ofMul h)) =
        (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (E₁ - E₂)) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_inv_cancel₀ hm0,
        LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
      change (1 : ℚ) ⊗ₜ[ℤ] principalCartierDivisorAddHom X (Additive.ofMul h) = _
      rw [principalCartierDivisorAddHom_apply, toMul_ofMul, ← hh,
        Nat.cast_smul_eq_nsmul, hnsmul]
    simpa [inv_smul_smul₀ hm0] using congrArg ((m : ℚ)⁻¹ • ·) hmul

section Noetherian

variable [IsNoetherian X]

/-- The $\mathbb{Q}$-base-changed cycle homomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Cart}(X) \to
\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Div}(X)$. -/
noncomputable def toWeilDivisorLinearMap :
    RatCartierDivisor X →ₗ[ℚ] ℚ ⊗[ℤ] SchemeWeilDivisor X :=
  LinearMap.baseChange ℚ CartierDivisor.toWeilDivisorHom.toIntLinearMap

/-- Definitional unfolding of `toWeilDivisorLinearMap`. -/
lemma toWeilDivisorLinearMap_def :
    (toWeilDivisorLinearMap (X := X)) =
      LinearMap.baseChange ℚ CartierDivisor.toWeilDivisorHom.toIntLinearMap := by rfl

/-- Action of `RatCartierDivisor.toWeilDivisorLinearMap` on a pure tensor `q ⊗ₜ[ℤ] D`. -/
@[simp, grind =]
lemma toWeilDivisorLinearMap_tmul (q : ℚ) (D : CartierDivisor X) :
    toWeilDivisorLinearMap (q ⊗ₜ[ℤ] D) = q ⊗ₜ[ℤ] D.toWeilDivisor := by
  rw [toWeilDivisorLinearMap_def, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    CartierDivisor.toWeilDivisorHom_apply]

/-- **Injectivity of the $\mathbb{Q}$-extended cycle homomorphism** via $\mathbb{Z}$-flatness of
$\mathbb{Q}$. -/
theorem toWeilDivisorLinearMap_injective_of_injective
    (hinj : Function.Injective (CartierDivisor.toWeilDivisorHom (X := X))) :
    Function.Injective (toWeilDivisorLinearMap (X := X)) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    (M := ℚ) (CartierDivisor.toWeilDivisorHom (X := X)).toIntLinearMap hinj

end Noetherian

end Integral

end RatCartierDivisor

namespace RealCartierDivisor

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Dominant pullback of $\mathbb{R}$-Cartier divisors by $\mathbb{R}$-base-change. -/
noncomputable def pullback (f : X ⟶ Y) [IsDominant f] :
    RealCartierDivisor Y →ₗ[ℝ] RealCartierDivisor X :=
  LinearMap.baseChange ℝ (CartierDivisor.pullback f).toIntLinearMap

/-- Definitional unfolding of `pullback`. -/
lemma pullback_def (f : X ⟶ Y) [IsDominant f] :
    pullback f = LinearMap.baseChange ℝ (CartierDivisor.pullback f).toIntLinearMap := by rfl

/-- Action of `RealCartierDivisor.pullback f` on a pure tensor `r ⊗ₜ[ℤ] D`. -/
@[simp, grind =]
lemma pullback_tmul (f : X ⟶ Y) [IsDominant f] (r : ℝ) (D : CartierDivisor Y) :
    pullback f (r ⊗ₜ[ℤ] D) = r ⊗ₜ[ℤ] CartierDivisor.pullback f D := by rfl

/-- Identity functoriality of `RealCartierDivisor.pullback`. -/
@[simp, grind =]
theorem pullback_id : pullback (𝟙 X) = LinearMap.id := by ext D; simp [pullback_def]

/-- Composition functoriality of `RealCartierDivisor.pullback` along dominant morphisms. -/
@[simp, grind =]
theorem pullback_comp [IsIntegral Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    pullback (f ≫ g) = (pullback f).comp (pullback g) := by ext D; simp [pullback_def]

section Noetherian

variable [IsNoetherian X]

/-- The $\mathbb{R}$-base-changed cycle homomorphism
$\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Cart}(X) \to
\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Div}(X)$. -/
noncomputable def toWeilDivisorLinearMap :
    RealCartierDivisor X →ₗ[ℝ] ℝ ⊗[ℤ] SchemeWeilDivisor X :=
  LinearMap.baseChange ℝ CartierDivisor.toWeilDivisorHom.toIntLinearMap

/-- Definitional unfolding of `toWeilDivisorLinearMap`. -/
lemma toWeilDivisorLinearMap_def :
    (toWeilDivisorLinearMap (X := X)) =
      LinearMap.baseChange ℝ CartierDivisor.toWeilDivisorHom.toIntLinearMap := by rfl

/-- Action of `RealCartierDivisor.toWeilDivisorLinearMap` on a pure tensor `r ⊗ₜ[ℤ] D`. -/
@[simp, grind =]
lemma toWeilDivisorLinearMap_tmul (r : ℝ) (D : CartierDivisor X) :
    toWeilDivisorLinearMap (r ⊗ₜ[ℤ] D) = r ⊗ₜ[ℤ] D.toWeilDivisor := by
  rw [toWeilDivisorLinearMap_def, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    CartierDivisor.toWeilDivisorHom_apply]

/-- **Injectivity of the $\mathbb{R}$-extended cycle homomorphism** via $\mathbb{Z}$-flatness of
$\mathbb{R}$. -/
theorem toWeilDivisorLinearMap_injective_of_injective
    (hinj : Function.Injective (CartierDivisor.toWeilDivisorHom (X := X))) :
    Function.Injective (toWeilDivisorLinearMap (X := X)) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    (M := ℝ) (CartierDivisor.toWeilDivisorHom (X := X)).toIntLinearMap hinj

end Noetherian

end RealCartierDivisor

end Scheme

section Witnesses

/-- Canonical localization morphism $\mathrm{Spec}\,\mathbb{Q} \to \mathrm{Spec}\,\mathbb{Z}$. -/
noncomputable def specRatToSpecInt : Spec (.of ℚ) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

/-- Localization morphism $\mathrm{Spec}\,\mathbb{Q} \to \mathrm{Spec}\,\mathbb{Z}$ is dominant. -/
scoped instance isDominant_specRatToSpecInt : IsDominant specRatToSpecInt := by
  rw [isDominant_iff_genericPoint_eq, genericPoint_eq_bot_of_affine (.of ℚ),
    genericPoint_eq_bot_of_affine (.of ℤ)]
  change PrimeSpectrum.comap (algebraMap ℤ ℚ) ⊥ = (⊥ : PrimeSpectrum ℤ)
  ext x; change (x : ℚ) = 0 ↔ x = 0; exact Int.cast_eq_zero

/-- The rational unit $2 \in K(\mathrm{Spec}\,\mathbb{Z})^\times$. -/
noncomputable def specIntTwoUnit : (Spec (.of ℤ)).functionFieldˣ := by
  let _ : Nonempty (⊤ : (Spec (.of ℤ)).Opens) := ⟨⟨genericPoint (Spec (.of ℤ)), trivial⟩⟩
  refine Units.mk0 ((Spec (.of ℤ)).germToFunctionField ⊤ 2) fun h ↦ ?_
  have h2 : (2 : Γ(Spec (.of ℤ), ⊤)) = 0 :=
    (Spec (.of ℤ)).germToFunctionField_injective ⊤ (h.trans (map_zero _).symm)
  have h2Z : (2 : ℤ) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom h2
  omega

/-- The principal Cartier divisor $\mathrm{div}(2)$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
noncomputable def specIntTwoDivisor : Scheme.CartierDivisor (Spec (.of ℤ)) :=
  Scheme.principalCartierDivisor (Spec (.of ℤ)) specIntTwoUnit

/-- Definitional unfolding of `specIntTwoDivisor`. -/
lemma specIntTwoDivisor_def :
    specIntTwoDivisor = Scheme.principalCartierDivisor (Spec (.of ℤ)) specIntTwoUnit := by rfl

/-- Non-triviality witness: $\mathrm{div}(2) \ne 0$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem specIntTwoDivisor_ne_zero : specIntTwoDivisor ≠ 0 := by
  let _ : Nonempty (⊤ : (Spec (.of ℤ)).Opens) := ⟨⟨genericPoint (Spec (.of ℤ)), trivial⟩⟩
  rw [specIntTwoDivisor_def]; intro h
  have h1 : Scheme.rationalUnitClass (Spec (.of ℤ)) ⊤
      (Additive.ofMul (1 : (Spec (.of ℤ)).functionFieldˣ)) = 0 := by rw [ofMul_one, map_zero]
  have h' : Scheme.rationalUnitClass (Spec (.of ℤ)) ⊤ (Additive.ofMul specIntTwoUnit) =
      Scheme.rationalUnitClass (Spec (.of ℤ)) ⊤ (Additive.ofMul 1) := by
    rw [← Scheme.principalCartierDivisor_restrict (Spec (.of ℤ)) specIntTwoUnit ⊤, h, h1]
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_zero]
  obtain ⟨r, hr⟩ :=
    (Scheme.rationalUnitClass_eq_rationalUnitClass_iff (Spec (.of ℤ)) ⊤ specIntTwoUnit 1).mp h'
  rw [mul_one, Scheme.regularUnitToFunctionField_apply] at hr
  have hr2 : (r : Γ(Spec (.of ℤ), ⊤)) = 2 :=
    (Spec (.of ℤ)).germToFunctionField_injective ⊤ (congrArg Units.val hr)
  have hu : IsUnit (2 : ℤ) := by
    have hu' : IsUnit (2 : Γ(Spec (.of ℤ), ⊤)) := hr2 ▸ r.isUnit
    have huZ := hu'.map (Scheme.ΓSpecIso (.of ℤ)).hom.hom
    simpa only [map_ofNat] using huZ
  rcases Int.isUnit_iff.mp hu with h2 | h2 <;> omega

/-- `Scheme.CartierDivisor (Spec (.of ℤ))` is nontrivial. -/
scoped instance instNontrivialCartierDivisorSpecInt :
    Nontrivial (Scheme.CartierDivisor (Spec (.of ℤ))) :=
  ⟨⟨specIntTwoDivisor, 0, specIntTwoDivisor_ne_zero⟩⟩

/-- Positive effectivity witness on $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem isEffective_specIntTwoDivisor : specIntTwoDivisor.IsEffective := by
  let _ : Nonempty (⊤ : (Spec (.of ℤ)).Opens) := ⟨⟨genericPoint (Spec (.of ℤ)), trivial⟩⟩
  rw [specIntTwoDivisor_def, Scheme.CartierDivisor.isEffective_principalCartierDivisor_iff]
  exact ⟨2, rfl⟩

/-- Negative effectivity witness on $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_isEffective_neg_specIntTwoDivisor : ¬ (-specIntTwoDivisor).IsEffective := by
  let _ : Nonempty (⊤ : (Spec (.of ℤ)).Opens) := ⟨⟨genericPoint (Spec (.of ℤ)), trivial⟩⟩
  rw [specIntTwoDivisor_def, ← Scheme.principalCartierDivisor_inv,
    Scheme.CartierDivisor.isEffective_principalCartierDivisor_iff]
  rintro ⟨a, ha⟩
  have hmul : (Spec (.of ℤ)).germToFunctionField ⊤ (2 * a) = 1 := by
    rw [map_mul, ha]; exact Units.mul_inv specIntTwoUnit
  have h2a : (2 * a : Γ(Spec (.of ℤ), ⊤)) = 1 :=
    (Spec (.of ℤ)).germToFunctionField_injective ⊤ (hmul.trans (map_one _).symm)
  set k : ℤ := (Scheme.ΓSpecIso (.of ℤ)).hom.hom a
  have h2aZ : 2 * k = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom h2a
  omega

/-- Dominant Cartier pullback witness on $\mathrm{Spec}\,\mathbb{Q} \to \mathrm{Spec}\,\mathbb{Z}$:
the nonzero divisor $\mathrm{div}(2)$ pulls back to $0$ on $\mathrm{Spec}\,\mathbb{Q}$. -/
@[simp]
theorem pullback_specRatToSpecInt_specIntTwoDivisor :
    Scheme.CartierDivisor.pullback specRatToSpecInt specIntTwoDivisor = 0 := by
  let _ : Nonempty (⊤ : (Spec (.of ℤ)).Opens) := ⟨⟨genericPoint (Spec (.of ℤ)), trivial⟩⟩
  let _ : Nonempty (⊤ : (Spec (.of ℚ)).Opens) := ⟨⟨genericPoint (Spec (.of ℚ)), trivial⟩⟩
  rw [specIntTwoDivisor_def, Scheme.CartierDivisor.pullback_principalCartierDivisor]
  let u2 : Γ(Spec (.of ℚ), ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (.of ℚ)).inv.hom.toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))
  have hu2 : (u2 : Γ(Spec (.of ℚ), ⊤)) = 2 := map_ofNat (Scheme.ΓSpecIso (.of ℚ)).inv.hom 2
  have heq : Units.map specRatToSpecInt.functionFieldMap.hom.toMonoidHom specIntTwoUnit =
      Units.map ((Spec (.of ℚ)).germToFunctionField ⊤).hom.toMonoidHom u2 := by
    ext; simp only [Units.coe_map, specIntTwoUnit, Units.val_mk0]
    have hcomm := congrArg (fun f ↦ f (2 : Γ(Spec (.of ℤ), ⊤)))
      (specRatToSpecInt.germToFunctionField_functionFieldMap ⊤)
    simp only [CommRingCat.comp_apply] at hcomm
    refine hcomm.trans ?_
    change (Spec (.of ℚ)).germToFunctionField ⊤ (specRatToSpecInt.app ⊤ 2) =
      (Spec (.of ℚ)).germToFunctionField ⊤ (u2 : Γ(Spec (.of ℚ), ⊤))
    congr 1; rw [hu2]; exact map_ofNat specRatToSpecInt.appTop.hom 2
  rw [heq]
  exact Scheme.principalCartierDivisor_regularUnitToFunctionField (Spec (.of ℚ)) u2

end Witnesses

end

end TauCeti.AlgebraicGeometry
