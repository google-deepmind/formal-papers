module

public import PaperLib.Algebra.HopfAlgebra.HopfModule
public import PaperLib.Algebra.HopfAlgebra.Quasitriangular
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.Cancellation
public import TauCeti.Algebra.HopfAlgebra.Star

import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.Frobenius
import TauCeti.Algebra.HopfAlgebra.Integral.MonoidAlgebra

/-!
# Modular Characters, Unimodularity, Sweedler Finiteness, and Maschke and Dual Maschke Theorems

Unimodularity criteria over `TauCeti.IsUnimodular`, modular characters of finite-dimensional Hopf
algebras, Sweedler's integral finiteness theorem, Maschke's semisimplicity theorem, and Dual Maschke
and Haar uniqueness.

## Main declarations
- `Bialgebra.isUnimodular_congr`, `Bialgebra.isUnimodular_of_commSemiring`,
  `HopfAlgebra.algHom_inverseAntipode`, `HopfAlgebra.modularChar`, `HopfAlgebra.isUnimodular_tfae`,
  `HopfAlgebra.SweedlerFour.modularChar_g`, `HopfAlgebra.SweedlerFour.not_isUnimodular`.
- `HopfAlgebra.finiteDimensional_of_leftIntegral_or_rightIntegral_ne_bot`,
  `HopfAlgebra.isSemisimpleRing_tfae`, `HopfAlgebra.finiteDimensional_of_isSemisimpleRing`,
  `HopfAlgebra.isUnimodular_of_isSemisimpleRing`,
  `HopfAlgebra.isSemisimpleRing_iff_map_counit_leftIntegral_ne_bot`.
- `HopfAlgebra.isLinearlyReductive_iff_exists_isRightCointegral`,
  `HopfAlgebra.isLinearlyReductive_of_exists_isLeftCointegral`,
  `HopfAlgebra.eq_of_isRightCointegral_of_isLeftCointegral`,
  `HopfAlgebra.isLinearlyReductive_tfae_of_bijective_antipode`,
  `HopfAlgebra.existsUnique_isRightCointegral_of_isLinearlyReductive_of_bijective_antipode`.
-/

@[expose] public section
open scoped TensorProduct Coalgebra
open WithConv

namespace Bialgebra

/-- Unimodularity is invariant under `R`-bialgebra isomorphism. -/
theorem isUnimodular_congr {R B C : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
    [Semiring C] [Bialgebra R C] (e : B ≃ₐc[R] C) :
    TauCeti.IsUnimodular R B ↔ TauCeti.IsUnimodular R C := by
  simp only [TauCeti.isUnimodular_iff]
  refine ⟨fun h ↦ Submodule.ext fun c ↦ ?_, fun h ↦ Submodule.ext fun b ↦ ?_⟩
  · rw [← e.symm.apply_mem_leftIntegral_iff, ← e.symm.apply_mem_rightIntegral_iff, h]
  · rw [← e.apply_mem_leftIntegral_iff, ← e.apply_mem_rightIntegral_iff, h]

/-- Every commutative `R`-bialgebra is unimodular. -/
theorem isUnimodular_of_commSemiring (R B : Type*) [CommSemiring R] [CommSemiring B]
    [Bialgebra R B] : TauCeti.IsUnimodular R B :=
  (TauCeti.isUnimodular_iff R B).mpr <| Submodule.ext fun b ↦ by
    simp only [TauCeti.mem_leftIntegral_iff, TauCeti.mem_rightIntegral_iff, mul_comm _ b]

end Bialgebra

namespace MonoidAlgebra
/-- Every group algebra `MonoidAlgebra R G` over a commutative semiring is unimodular. -/
theorem isUnimodular (R G : Type*) [CommSemiring R] [Group G] :
    TauCeti.IsUnimodular R (MonoidAlgebra R G) :=
  (TauCeti.isUnimodular_iff R _).mpr MonoidAlgebra.leftIntegral_eq_rightIntegral
end MonoidAlgebra

namespace HopfAlgebra
/-! ### 1. Algebra Characters and the Distinguished Modular Character -/
section CharacterCalculus
/-- For bijective `S` with inverse `S⁻¹`, any `χ : H →ₐ[k] A` into a commutative `k`-algebra
satisfies `χ (S⁻¹ h) = χ (S h)`. -/
theorem algHom_inverseAntipode {k H A : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
    [CommSemiring A] [Algebra k A] (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (χ : H →ₐ[k] A) (h : H) :
    χ (TauCeti.HopfAlgebra.inverseAntipode hS h) = χ (antipode k h) := by
  simpa [TauCeti.HopfAlgebra.antipode_inverseAntipode, eq_comm] using
    χ.apply_antipode_antipode (TauCeti.HopfAlgebra.inverseAntipode hS h)
end CharacterCalculus

section FiniteDualGroupLike
variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Finite k H] [Module.Projective k H]
/-- Group-like elements in `ConvolutionDual k H` are `k`-linear maps preserving `1` and `*`. -/
theorem isGroupLikeElem_toConv_iff (φ : Module.Dual k H) :
    IsGroupLikeElem k (toConv φ : TauCeti.ConvolutionDual k H) ↔
      φ 1 = 1 ∧ ∀ a b : H, φ (a * b) = φ a * φ b := by
  refine ⟨fun h ↦ ⟨by simpa using h.counit_eq_one, fun a b ↦ ?_⟩, fun ⟨h1, hmul⟩ ↦
    ⟨by simpa using h1, (TauCeti.ConvolutionDual.dualDistribEquiv k H).injective <|
      TensorProduct.ext' fun a b ↦ by simp [hmul]⟩⟩
  simpa [TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply] using
    congrArg (fun w ↦ TauCeti.ConvolutionDual.dualDistribEquiv k H w (a ⊗ₜ[k] b))
      h.comul_eq_tmul_self

/-- Every `k`-algebra homomorphism `χ : H →ₐ[k] k` is group-like in `ConvolutionDual k H`. -/
theorem isGroupLikeElem_toConv_algHom (χ : H →ₐ[k] k) : IsGroupLikeElem k
    (toConv χ.toLinearMap : TauCeti.ConvolutionDual k H) :=
  (isGroupLikeElem_toConv_iff χ.toLinearMap).mpr ⟨map_one χ, map_mul χ⟩
end FiniteDualGroupLike

section ModularChar
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- Existence and uniqueness of `α : H → k` satisfying `t * h = α h • t` on `leftIntegral k H`. -/
theorem existsUnique_modularChar_fun :
    ∃! α : H → k, ∀ t ∈ TauCeti.leftIntegral k H, ∀ h : H, t * h = α h • t := by
  obtain ⟨t₀_val, ht₀_mem, ht₀_ne⟩ := TauCeti.exists_leftIntegral_ne_zero k H
  let t₀ : TauCeti.leftIntegral k H := ⟨t₀_val, ht₀_mem⟩
  have hspan := (finrank_eq_one_iff_of_ne_zero' t₀ fun h ↦ ht₀_ne (congrArg Subtype.val h)).mp
    (TauCeti.finrank_leftIntegral k H)
  have hmul_unique (h : H) : ∃! c : k, t₀_val * h = c • t₀_val := by
    obtain ⟨c, hc⟩ := hspan ⟨t₀_val * h, TauCeti.mul_mem_leftIntegral ht₀_mem h⟩
    have hc' : c • t₀_val = t₀_val * h := congrArg Subtype.val hc
    exact ⟨c, hc'.symm, fun d hd ↦ eq_of_sub_eq_zero <| (smul_eq_zero.mp
      (by rw [sub_smul, ← hd, hc', sub_self])).resolve_right ht₀_ne⟩
  refine ⟨fun h ↦ (hmul_unique h).choose, fun t ht h ↦ ?_, fun β hβ ↦ funext fun h ↦
    (hmul_unique h).unique (hβ t₀_val ht₀_mem h) (hmul_unique h).choose_spec.1⟩
  obtain ⟨c, hc⟩ := hspan ⟨t, ht⟩; have hct : t = c • t₀_val := (congrArg Subtype.val hc).symm
  rw [hct, smul_mul_assoc, (hmul_unique h).choose_spec.1, smul_comm]

variable (k H) in /-- Distinguished modular character `α_H : H →ₐ[k] k` (`t * h = α_H h • t`). -/
noncomputable def modularChar : H →ₐ[k] k :=
  let α := (existsUnique_modularChar_fun k H).choose
  have hα := (existsUnique_modularChar_fun k H).choose_spec.1
  have huniq (h : H) (c : k) (hc : ∀ t ∈ TauCeti.leftIntegral k H, t * h = c • t) : α h = c := by
    obtain ⟨t₀, ht₀, hne⟩ := TauCeti.exists_leftIntegral_ne_zero k H
    exact eq_of_sub_eq_zero ((smul_eq_zero.mp (by
      rw [sub_smul, ← hα t₀ ht₀ h, ← hc t₀ ht₀, sub_self])).resolve_right hne)
  AlgHom.ofLinearMap
    { toFun := α, map_add' := fun a b ↦ huniq (a + b) (α a + α b) fun t ht ↦ by
        rw [mul_add, hα t ht a, hα t ht b, add_smul]
      map_smul' := fun r a ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using
          huniq (r • a) (r * α a) fun t ht ↦ by rw [mul_smul_comm, hα t ht a, smul_smul] }
    (huniq 1 1 fun t _ ↦ by rw [mul_one, one_smul])
    (fun a b ↦ huniq (a * b) (α a * α b) fun t ht ↦ by
      rw [← mul_assoc, hα t ht a, smul_mul_assoc, hα t ht b, smul_smul])

variable (k H) in /-- Evaluation of `HopfAlgebra.modularChar` via `existsUnique_modularChar_fun`. -/
theorem modularChar_def (h : H) : modularChar k H h = (existsUnique_modularChar_fun k H).choose h :=
  rfl

/-- Right multiplication on `t ∈ TauCeti.leftIntegral k H` acts by `modularChar k H`. -/
theorem mul_eq_modularChar_smul {t : H} (ht : t ∈ TauCeti.leftIntegral k H) (h : H) :
    t * h = modularChar k H h • t := (existsUnique_modularChar_fun k H).choose_spec.1 t ht h

/-- Uniqueness of `modularChar k H h` tested on a single nonzero left integral `t₀`. -/
theorem eq_modularChar_apply_of_mul_eq_smul {t₀ : H} (ht₀ : t₀ ∈ TauCeti.leftIntegral k H)
    (hne : t₀ ≠ 0) {h : H} {c : k} (hc : t₀ * h = c • t₀) : c = modularChar k H h :=
  eq_of_sub_eq_zero ((smul_eq_zero.mp (by
    rw [sub_smul, ← hc, ← mul_eq_modularChar_smul ht₀ h, sub_self])).resolve_right hne)

/-- Any `β : H →ₐ[k] k` satisfying `t * h = β h • t` on `leftIntegral k H` equals `modularChar`. -/
theorem eq_modularChar_of_mul_eq_smul {β : H →ₐ[k] k}
    (hβ : ∀ t ∈ TauCeti.leftIntegral k H, ∀ h : H, t * h = β h • t) : β = modularChar k H :=
  AlgHom.ext fun h ↦ congrFun ((existsUnique_modularChar_fun k H).choose_spec.2 β hβ) h

/-- `modularChar k H` is a group-like element of `TauCeti.ConvolutionDual k H`. -/
theorem isGroupLikeElem_toConv_modularChar :
    IsGroupLikeElem k (toConv (modularChar k H).toLinearMap : TauCeti.ConvolutionDual k H) :=
  isGroupLikeElem_toConv_algHom (modularChar k H)

/-- Invariance of `modularChar k H` under `S²`: `modularChar k H (S (S h)) = modularChar k H h`. -/
@[grind =] theorem modularChar_antipode_antipode (h : H) :
    modularChar k H (antipode k (antipode k h)) = modularChar k H h :=
  (modularChar k H).apply_antipode_antipode h

/-- Right convolution inverse law `α_H * (α_H ∘ S) = 1` in `TauCeti.ConvolutionDual k H`. -/
@[simp] theorem modularChar_mul_comp_antipode :
    (toConv (modularChar k H).toLinearMap : TauCeti.ConvolutionDual k H) *
      toConv ((modularChar k H).toLinearMap ∘ₗ antipode k) = 1 := by
  simpa [WithConv.algHom_inv_def, AlgHom.toLinearMap_antipodeComp] using
    WithConv.algHom_toConv_mul_toConv_inv (toConv (modularChar k H))

/-- Left convolution inverse law `(α_H ∘ S) * α_H = 1` in `TauCeti.ConvolutionDual k H`. -/
@[simp] theorem comp_antipode_mul_modularChar :
    (toConv ((modularChar k H).toLinearMap ∘ₗ antipode k) : TauCeti.ConvolutionDual k H) *
      toConv (modularChar k H).toLinearMap = 1 := by
  simpa [WithConv.algHom_inv_def, AlgHom.toLinearMap_antipodeComp] using
    WithConv.algHom_toConv_inv_mul_toConv (toConv (modularChar k H))

/-- Left multiplication on `u ∈ TauCeti.rightIntegral k H` acts by `modularChar k H ∘ S`. -/
theorem mul_eq_modularChar_antipode_smul {u : H} (hu : u ∈ TauCeti.rightIntegral k H) (h : H) :
    h * u = modularChar k H (antipode k h) • u := by
  have hS := TauCeti.antipode_bijective k H
  let t : TauCeti.leftIntegral k H := (TauCeti.integralAntipodeEquiv hS).symm ⟨u, hu⟩
  have hSt : antipode k (t : H) = u :=
    TauCeti.antipode_integralAntipodeEquiv_symm_apply hS ⟨u, hu⟩
  have hSinv_u : TauCeti.HopfAlgebra.inverseAntipode hS u = (t : H) := by
    rw [← hSt, TauCeti.HopfAlgebra.inverseAntipode_antipode]
  apply hS.injective
  rw [← TauCeti.HopfAlgebra.antipode_inverseAntipode hS (h * u),
    TauCeti.HopfAlgebra.inverseAntipode_mul hS, hSinv_u,
    mul_eq_modularChar_smul t.property (TauCeti.HopfAlgebra.inverseAntipode hS h),
    algHom_inverseAntipode hS (modularChar k H) h, map_smul, hSt, map_smul]

variable (k H) in
/-- Four-way characterization of unimodularity for a finite-dimensional `k`-Hopf algebra `H`. -/
theorem isUnimodular_tfae : List.TFAE [TauCeti.IsUnimodular k H,
    TauCeti.leftIntegral k H ⊓ TauCeti.rightIntegral k H ≠ ⊥,
    modularChar k H = Bialgebra.counitAlgHom k H,
    ∀ t ∈ TauCeti.leftIntegral k H, antipode k t ∈ TauCeti.leftIntegral k H] := by
  have hdim := (TauCeti.finrank_leftIntegral k H).trans (TauCeti.finrank_rightIntegral k H).symm
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨t₀, ht₀, hne⟩ := TauCeti.exists_leftIntegral_ne_zero k H
    rw [TauCeti.isUnimodular_iff] at h
    rw [h, inf_idem, ← h]; exact (Submodule.ne_bot_iff _).mpr ⟨t₀, ht₀, hne⟩
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨t₀, ⟨htL, htR⟩, hne⟩ := (Submodule.ne_bot_iff _).mp h; ext x
    exact (eq_modularChar_apply_of_mul_eq_smul htL hne
      (TauCeti.mem_rightIntegral_iff.mp htR x)).symm
  tfae_have 3 → 4 := fun h t ht ↦ by
    have hle : TauCeti.leftIntegral k H ≤ TauCeti.rightIntegral k H := fun y hy ↦
      TauCeti.mem_rightIntegral_iff.mpr fun x ↦ by
        rw [mul_eq_modularChar_smul hy x, h, Bialgebra.counitAlgHom_apply]
    rw [Submodule.eq_of_le_of_finrank_eq hle hdim]; exact TauCeti.antipode_mem_rightIntegral ht
  tfae_have 4 → 1 := fun h ↦ by
    have hS := TauCeti.antipode_bijective k H
    rw [TauCeti.isUnimodular_iff]
    refine (Submodule.eq_of_le_of_finrank_eq (fun u hu ↦ ?_) hdim.symm).symm
    let t := (TauCeti.integralAntipodeEquiv hS).symm ⟨u, hu⟩
    have hSt : antipode k (t : H) = u :=
      TauCeti.antipode_integralAntipodeEquiv_symm_apply hS ⟨u, hu⟩
    rw [← hSt]; exact h t.val t.property
  tfae_finish

/-- A finite-dimensional `k`-Hopf algebra `H` is unimodular iff its left and right integral
submodules have nontrivial intersection. -/
theorem isUnimodular_iff_leftIntegral_inf_rightIntegral_ne_bot :
    TauCeti.IsUnimodular k H ↔ TauCeti.leftIntegral k H ⊓ TauCeti.rightIntegral k H ≠ ⊥ :=
  (isUnimodular_tfae k H).out 1 2

/-- A finite-dimensional `k`-Hopf algebra `H` is unimodular iff `modularChar k H` equals the counit
algebra homomorphism. -/
theorem isUnimodular_iff_modularChar_eq_counitAlgHom :
    TauCeti.IsUnimodular k H ↔ modularChar k H = Bialgebra.counitAlgHom k H :=
  (isUnimodular_tfae k H).out 1 3

/-- A finite-dimensional `k`-Hopf algebra `H` is unimodular iff `antipode k` preserves left
integrals. -/
theorem isUnimodular_iff_antipode_mem_leftIntegral : TauCeti.IsUnimodular k H ↔
    ∀ t ∈ TauCeti.leftIntegral k H, antipode k t ∈ TauCeti.leftIntegral k H :=
  (isUnimodular_tfae k H).out 1 4
end ModularChar

/-! ### 2. Sweedler's Four-Dimensional Non-Unimodular Witness -/
namespace SweedlerFour
/-- In `HopfAlgebra.SweedlerFour R` over `CommRing R`, `(1 + g) * x` is a left integral. -/
theorem one_add_g_mul_x_mem_leftIntegral {R : Type*} [CommRing R] :
    ((1 + g) * x : SweedlerFour R) ∈ TauCeti.leftIntegral R (SweedlerFour R) :=
  TauCeti.mem_leftIntegral_iff.mpr fun h ↦ by rw [← basis_decomp h]; ext <;> simp

/-- In `HopfAlgebra.SweedlerFour R`, right multiplication by `g` negates `(1 + g) * x`. -/
theorem one_add_g_mul_x_mul_g {R : Type*} [CommRing R] :
    ((1 + g) * x : SweedlerFour R) * g = -((1 + g) * x) := by ext <;> simp

/-- Over any field `k`, the modular character of `HopfAlgebra.SweedlerFour k` sends `g` to `-1`. -/
@[simp, grind =] theorem modularChar_g {k : Type*} [Field k] :
    modularChar k (SweedlerFour k) g = -1 :=
  (eq_modularChar_apply_of_mul_eq_smul one_add_g_mul_x_mem_leftIntegral
    (fun h ↦ one_ne_zero (α := k) (by simpa using congrArg cx h))
    (by rw [one_add_g_mul_x_mul_g, neg_one_smul])).symm

/-- Over any field `k` with `(2 : k) ≠ 0`, `HopfAlgebra.SweedlerFour k` is not unimodular. -/
theorem not_isUnimodular {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ TauCeti.IsUnimodular k (SweedlerFour k) := fun h ↦ by
  have hg := congrArg (fun f : SweedlerFour k →ₐ[k] k ↦ f g)
    (isUnimodular_iff_modularChar_eq_counitAlgHom.mp h)
  simp only [modularChar_g, Bialgebra.counitAlgHom_apply, counit_g] at hg
  exact h2 ((one_add_one_eq_two.symm.trans (congrArg (· + (1 : k)) hg.symm)).trans
    (neg_add_cancel 1))
end SweedlerFour

/-- Positive `[Nontrivial]` witness for `TauCeti.IsUnimodular`. -/
theorem exists_isUnimodular_monoidAlgebra : Nontrivial (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
    TauCeti.IsUnimodular ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  ⟨inferInstance, MonoidAlgebra.isUnimodular ℚ (Multiplicative (ZMod 2))⟩

/-- Negative `[Nontrivial]` witness for `TauCeti.IsUnimodular`: `HopfAlgebra.SweedlerFour ℚ`. -/
theorem exists_not_isUnimodular_sweedlerFour :
    Nontrivial (SweedlerFour ℚ) ∧ ¬ TauCeti.IsUnimodular ℚ (SweedlerFour ℚ) :=
  ⟨inferInstance, SweedlerFour.not_isUnimodular two_ne_zero⟩

/-! ### 3. Sweedler's Integral Finiteness Theorem and Maschke's Theorem -/
section SweedlerTripleHelpers
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- Intertwining `(b ⊗ 1) ((id ⊗ S) Δ(t)) = ((id ⊗ S) Δ(t)) (1 ⊗ b)` for `t ∈ leftIntegral R H`. -/
theorem leftIntegral_comul_antipode_intertwine {t : H} (ht : t ∈ TauCeti.leftIntegral R H)
    (b : H) :
    (b ⊗ₜ[R] (1 : H)) * _root_.TensorProduct.map LinearMap.id (antipode R) (Coalgebra.comul t) =
      _root_.TensorProduct.map LinearMap.id (antipode R) (Coalgebra.comul t) *
        ((1 : H) ⊗ₜ[R] b) := by
  have h1 : ∀ w : H ⊗[R] H, (b ⊗ₜ[R] (1 : H)) * w = (LinearMap.mulLeft R b).rTensor H w := by
    intro w; induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [mul_add, map_add, hu, hv]
    | tmul x y => simp
  have h2 : ∀ w : H ⊗[R] H,
      _root_.TensorProduct.map LinearMap.id (antipode R) w * ((1 : H) ⊗ₜ[R] b) =
        (LinearMap.mulRight R b ∘ₗ antipode R).lTensor H w := by
    intro w; induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, add_mul, hu, hv]
    | tmul x y => simp
  rw [h1, h2]
  exact TauCeti.rTensor_mulLeft_lTensor_antipode_comul_of_mem_leftIntegral ht b

/-- Intertwining `((S ⊗ id) Δ(u)) (1 ⊗ a) = (a ⊗ 1) ((S ⊗ id) Δ(u))` for `u ∈ rightIntegral R H`. -/
theorem rightIntegral_antipode_comul_intertwine {u : H} (hu : u ∈ TauCeti.rightIntegral R H)
    (a : H) :
    _root_.TensorProduct.map (antipode R) LinearMap.id (Coalgebra.comul u) * ((1 : H) ⊗ₜ[R] a) =
      (a ⊗ₜ[R] (1 : H)) *
        _root_.TensorProduct.map (antipode R) LinearMap.id (Coalgebra.comul u) := by
  classical
  let ru := ℛ R u; let ra := ℛ R a
  let z' := _root_.TensorProduct.map (antipode R) LinearMap.id (Coalgebra.comul (R := R) u)
  let P : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := LinearMap.mul' R (H ⊗[R] H) ∘ₗ
    _root_.TensorProduct.map (LinearMap.mulRight R z' ∘ₗ (TensorProduct.mk R H H).flip 1 ∘ₗ
        LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) (TensorProduct.mk R H H 1) ∘ₗ
      (TensorProduct.assoc R H H H).symm.toLinearMap
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq ra
    (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i)))
  have hL : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ R (ra.left i)).index,
      (ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i)) =
      z' * ((1 : H) ⊗ₜ[R] a) := by
    have hstep : ∀ i ∈ ra.index, P (∑ j ∈ (ℛ R (ra.left i)).index,
        (ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i)) =
        z' * ((1 : H) ⊗ₜ[R] (Coalgebra.counit (R := R) (ra.left i) • ra.right i)) := fun i _ ↦ by
      have hassoc : (TensorProduct.assoc R H H H).symm (∑ j ∈ (ℛ R (ra.left i)).index,
          (ℛ R (ra.left i)).left j ⊗ₜ[R] ((ℛ R (ra.left i)).right j ⊗ₜ[R] ra.right i)) =
          Coalgebra.comul (R := R) (ra.left i) ⊗ₜ[R] ra.right i := by
        rw [map_sum, ← (ℛ R (ra.left i)).eq, TensorProduct.sum_tmul]; rfl
      dsimp only [P, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [hassoc]
      simp only [_root_.TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.flip_apply, TensorProduct.mk_apply, mul_antipode_lTensor_comul_apply,
        Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, LinearMap.mul'_apply]
      rw [show ((1 : H) ⊗ₜ[R] (1 : H) : H ⊗[R] H) = 1 from rfl, one_mul, ← mul_smul_comm,
        TensorProduct.tmul_smul]
    rw [map_sum, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← TensorProduct.tmul_sum,
      Coalgebra.sum_counit_smul ra]
  have hR : P (∑ i ∈ ra.index, ∑ j ∈ (ℛ R (ra.right i)).index,
      ra.left i ⊗ₜ[R] ((ℛ R (ra.right i)).left j ⊗ₜ[R] (ℛ R (ra.right i)).right j)) =
      (a ⊗ₜ[R] (1 : H)) * z' := by
    have hmul (c y : H) : (∑ j ∈ (ℛ R y).index,
        P (c ⊗ₜ[R] ((ℛ R y).left j ⊗ₜ[R] (ℛ R y).right j))) =
        (Coalgebra.counit (R := R) y • c) ⊗ₜ[R] (1 : H) * z' := by
      have h1 : (∑ j ∈ (ℛ R y).index, P (c ⊗ₜ[R] ((ℛ R y).left j ⊗ₜ[R] (ℛ R y).right j))) =
          (c ⊗ₜ[R] (1 : H)) * _root_.TensorProduct.map (antipode R) LinearMap.id
            (Coalgebra.comul (R := R) (u * y)) := by
        dsimp [P, z']; rw [Bialgebra.comul_mul, ← ru.eq, ← (ℛ R y).eq]
        simp only [Finset.mul_sum, Finset.sum_mul, map_sum, _root_.TensorProduct.map_tmul,
          LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib,
          one_mul, mul_one, mul_assoc]
      rw [h1, TauCeti.mem_rightIntegral_iff.mp hu y, map_smul, map_smul, mul_smul_comm,
        ← smul_mul_assoc, TensorProduct.smul_tmul']
    simp_rw [map_sum, hmul, ← Finset.sum_mul, ← TensorProduct.sum_tmul,
      Coalgebra.sum_smul_counit ra]
  exact hL.symm.trans (hc.trans hR)

private lemma rightCointegral_antipode_shift {φ : Module.Dual R H}
    (hφ : TauCeti.IsRightCointegral φ) (x b : H) : TensorProduct.lid R H
      ((φ ∘ₗ LinearMap.mulLeft R (antipode R x)).rTensor H (Coalgebra.comul b)) =
    TensorProduct.rid R H
      ((φ ∘ₗ LinearMap.mulRight R b ∘ₗ antipode R).lTensor H (Coalgebra.comul x)) := by
  classical
  let rx := ℛ R x; let rb := ℛ R b
  let fR : H ⊗[R] H →ₗ[R] H := (TensorProduct.lid R H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ
    LinearMap.mulRight R (Coalgebra.comul (R := R) b) ∘ₗ
    _root_.TensorProduct.map (antipode R) (antipode R) ∘ₗ (TensorProduct.comm R H H).toLinearMap
  let P : H ⊗[R] (H ⊗[R] H) →ₗ[R] H := LinearMap.mul' R H ∘ₗ fR.lTensor H
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq rx
    (fun i ↦ ℛ R (rx.left i)) (fun i ↦ ℛ R (rx.right i)))
  have hR : P (∑ i ∈ rx.index, ∑ j ∈ (ℛ R (rx.right i)).index,
      rx.left i ⊗ₜ[R] ((ℛ R (rx.right i)).left j ⊗ₜ[R] (ℛ R (rx.right i)).right j)) =
      TensorProduct.rid R H
        ((φ ∘ₗ LinearMap.mulRight R b ∘ₗ antipode R).lTensor H (Coalgebra.comul x)) := by
    have hstep : ∀ i ∈ rx.index, P (∑ j ∈ (ℛ R (rx.right i)).index,
        rx.left i ⊗ₜ[R] ((ℛ R (rx.right i)).left j ⊗ₜ[R] (ℛ R (rx.right i)).right j)) =
        φ (antipode R (rx.right i) * b) • rx.left i := fun i _ ↦ by
      rw [← TensorProduct.tmul_sum, (ℛ R (rx.right i)).eq]
      simp only [P, fR, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        LinearMap.mulRight_apply, LinearEquiv.coe_toLinearMap]
      rw [← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← Bialgebra.comul_mul,
        (TauCeti.isRightCointegral_def φ).mp hφ, mul_smul_comm, mul_one]
    rw [map_sum, Finset.sum_congr rfl hstep, ← rx.eq]; simp [map_sum]
  let F : H →ₗ[R] H := (TensorProduct.lid R H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ
    LinearMap.mulRight R (Coalgebra.comul (R := R) b) ∘ₗ
    (TensorProduct.mk R H H).flip 1 ∘ₗ antipode R
  have hFz (z : H) : F z = TensorProduct.lid R H
      ((φ ∘ₗ LinearMap.mulLeft R (antipode R z)).rTensor H (Coalgebra.comul b)) := by
    dsimp [F]; rw [← rb.eq]; simp [Finset.mul_sum, map_sum]
  have hL : P (∑ i ∈ rx.index, ∑ j ∈ (ℛ R (rx.left i)).index,
      (ℛ R (rx.left i)).left j ⊗ₜ[R] ((ℛ R (rx.left i)).right j ⊗ₜ[R] rx.right i)) = F x := by
    have hinner (y w : H) : (∑ j ∈ (ℛ R y).index,
        P ((ℛ R y).left j ⊗ₜ[R] ((ℛ R y).right j ⊗ₜ[R] w))) =
        F (Coalgebra.counit (R := R) y • w) := by
      have h1 : (∑ j ∈ (ℛ R y).index, P ((ℛ R y).left j ⊗ₜ[R] ((ℛ R y).right j ⊗ₜ[R] w))) =
          (∑ j ∈ (ℛ R y).index, (ℛ R y).left j * antipode R ((ℛ R y).right j)) * F w := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [P, fR, F]
        rw [← rb.eq]; simp [Finset.mul_sum, map_sum, mul_assoc]
      rw [h1, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ R y), smul_mul_assoc, one_mul, map_smul]
    simp_rw [map_sum, hinner, ← map_sum, Coalgebra.sum_counit_smul rx]
  rw [← hFz x]; exact hL.symm.trans (hc.trans hR)

private lemma leftCointegral_antipode_shift {ψ : Module.Dual R H}
    (hψ : TauCeti.IsLeftCointegral ψ) (x b : H) : TensorProduct.rid R H
      ((ψ ∘ₗ LinearMap.mulRight R (antipode R b)).lTensor H (Coalgebra.comul x)) =
    TensorProduct.lid R H
      ((ψ ∘ₗ LinearMap.mulLeft R x ∘ₗ antipode R).rTensor H (Coalgebra.comul b)) := by
  classical
  let rx := ℛ R x; let rb := ℛ R b
  let fL : H ⊗[R] H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ ψ.lTensor H ∘ₗ
    LinearMap.mulLeft R (Coalgebra.comul (R := R) x) ∘ₗ
    _root_.TensorProduct.map (antipode R) (antipode R) ∘ₗ (TensorProduct.comm R H H).toLinearMap
  let P : H ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ fL.rTensor H ∘ₗ (TensorProduct.assoc R H H H).symm.toLinearMap
  have hc := congrArg P (Coalgebra.sum_tmul_tmul_eq rb
    (fun i ↦ ℛ R (rb.left i)) (fun i ↦ ℛ R (rb.right i)))
  have hL : P (∑ i ∈ rb.index, ∑ j ∈ (ℛ R (rb.left i)).index,
      (ℛ R (rb.left i)).left j ⊗ₜ[R] ((ℛ R (rb.left i)).right j ⊗ₜ[R] rb.right i)) =
      TensorProduct.lid R H
        ((ψ ∘ₗ LinearMap.mulLeft R x ∘ₗ antipode R).rTensor H (Coalgebra.comul b)) := by
    have hstep : ∀ i ∈ rb.index, P (∑ j ∈ (ℛ R (rb.left i)).index,
        (ℛ R (rb.left i)).left j ⊗ₜ[R] ((ℛ R (rb.left i)).right j ⊗ₜ[R] rb.right i)) =
        ψ (x * antipode R (rb.left i)) • rb.right i := fun i _ ↦ by
      have hassoc : (TensorProduct.assoc R H H H).symm (∑ j ∈ (ℛ R (rb.left i)).index,
          (ℛ R (rb.left i)).left j ⊗ₜ[R] ((ℛ R (rb.left i)).right j ⊗ₜ[R] rb.right i)) =
          Coalgebra.comul (R := R) (rb.left i) ⊗ₜ[R] rb.right i := by
        rw [map_sum, ← (ℛ R (rb.left i)).eq, TensorProduct.sum_tmul]; rfl
      dsimp only [P, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [hassoc]
      simp only [fL, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
        LinearMap.mulLeft_apply, LinearEquiv.coe_toLinearMap]
      rw [← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← Bialgebra.comul_mul,
        (TauCeti.isLeftCointegral_def ψ).mp hψ, smul_mul_assoc, one_mul]
    rw [map_sum, Finset.sum_congr rfl hstep, ← rb.eq]; simp [map_sum]
  let F : H →ₗ[R] H := (TensorProduct.rid R H).toLinearMap ∘ₗ ψ.lTensor H ∘ₗ
    LinearMap.mulLeft R (Coalgebra.comul (R := R) x) ∘ₗ TensorProduct.mk R H H 1 ∘ₗ antipode R
  have hFz (z : H) : F z = TensorProduct.rid R H
      ((ψ ∘ₗ LinearMap.mulRight R (antipode R z)).lTensor H (Coalgebra.comul x)) := by
    dsimp [F]; rw [← rx.eq]; simp [Finset.sum_mul, map_sum]
  have hR : P (∑ i ∈ rb.index, ∑ j ∈ (ℛ R (rb.right i)).index,
      rb.left i ⊗ₜ[R] ((ℛ R (rb.right i)).left j ⊗ₜ[R] (ℛ R (rb.right i)).right j)) = F b := by
    have hinner (u y : H) : (∑ j ∈ (ℛ R y).index,
        P (u ⊗ₜ[R] ((ℛ R y).left j ⊗ₜ[R] (ℛ R y).right j))) =
        F (Coalgebra.counit (R := R) y • u) := by
      have h1 : (∑ j ∈ (ℛ R y).index, P (u ⊗ₜ[R] ((ℛ R y).left j ⊗ₜ[R] (ℛ R y).right j))) =
          F u * (∑ j ∈ (ℛ R y).index, antipode R ((ℛ R y).left j) * (ℛ R y).right j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [P, fL, F]
        rw [← rx.eq]; simp [Finset.sum_mul, map_sum, mul_assoc]
      rw [h1, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ R y), mul_smul_comm, mul_one, map_smul]
    simp_rw [map_sum, hinner, ← map_sum, Coalgebra.sum_smul_counit rb]
  rw [← hFz b]; exact hR.symm.trans (hc.symm.trans hL)
end SweedlerTripleHelpers
section SweedlerFinitenessAndMaschke
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
private lemma exists_dual_apply_eq_one {V : Type*} [AddCommGroup V] [Module k V]
    {x : V} (hx : x ≠ 0) : ∃ φ : Module.Dual k V, φ x = 1 :=
  let ⟨f, hfx⟩ := Module.Projective.exists_dual_ne_zero k hx; ⟨(f x)⁻¹ • f, inv_mul_cancel₀ hfx⟩

private lemma finiteDimensional_of_injective_tensor_finset {ι : Type*}
    (s : Finset ι) (u₀ v₀ : ι → H) (wMap : H →ₗ[k] H ⊗[k] H) (hw_inj : Function.Injective wMap)
    (hwU : ∀ b : H, ∃ v : ι → H, wMap b = ∑ i ∈ s, u₀ i ⊗ₜ[k] v i)
    (hwV : ∀ b : H, ∃ u : ι → H, wMap b = ∑ i ∈ s, u i ⊗ₜ[k] v₀ i) : FiniteDimensional k H := by
  classical
  let U := Submodule.span k (s.image u₀ : Set H)
  let V := Submodule.span k (s.image v₀ : Set H)
  have hfinU : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Finset.finite_toSet _)
  have hfinV : FiniteDimensional k V := FiniteDimensional.span_of_finite k (Finset.finite_toSet _)
  obtain ⟨QU, hQU⟩ := Submodule.exists_isCompl U; obtain ⟨QV, hQV⟩ := Submodule.exists_isCompl V
  let πU := U.projection QU hQU; let πV := V.projection QV hQV
  let πU₀ := U.projectionOnto QU hQU; let πV₀ := V.projectionOnto QV hQV
  have hw_proj (b : H) :
      _root_.TensorProduct.map U.subtype V.subtype (_root_.TensorProduct.map πU₀ πV₀ (wMap b)) =
        wMap b := by
    have hcomp : _root_.TensorProduct.map U.subtype V.subtype ∘ₗ
        _root_.TensorProduct.map πU₀ πV₀ = πU.rTensor H ∘ₗ πV.lTensor H := by ext x y; rfl
    have hfixV : πV.lTensor H (wMap b) = wMap b := by
      obtain ⟨u, hb⟩ := hwV b; rw [hb, map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [LinearMap.lTensor_tmul, Submodule.projection_apply_of_mem_left hQV
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))]
    have hfixU : πU.rTensor H (wMap b) = wMap b := by
      obtain ⟨v, hb⟩ := hwU b; rw [hb, map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [LinearMap.rTensor_tmul, Submodule.projection_apply_of_mem_left hQU
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))]
    rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, hfixV, hfixU]
  have hnoeth := isNoetherian_of_isNoetherianRing_of_finite k (U ⊗[k] V)
  refine Module.Finite.of_injective (_root_.TensorProduct.map πU₀ πV₀ ∘ₗ wMap) fun x y hxy ↦
    hw_inj ?_
  simpa only [LinearMap.comp_apply, hw_proj] using
    congrArg (_root_.TensorProduct.map U.subtype V.subtype) hxy

/-- **Sweedler's Integral Finiteness Theorem (left)**: `leftIntegral k H ≠ ⊥` implies finiteness. -/
theorem finiteDimensional_of_leftIntegral_ne_bot (h : TauCeti.leftIntegral k H ≠ ⊥) :
    FiniteDimensional k H := by
  classical
  obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨φ, hφt⟩ := exists_dual_apply_eq_one (k := k) ht0
  let r := ℛ k t; let e := (TauCeti.HopfAlgebra.comulMulRightEquiv (R := k) (H := H)).symm
  have hw_inj : Function.Injective (e.toLinearMap ∘ₗ TensorProduct.mk k H H t) :=
    e.injective.comp <| Function.LeftInverse.injective (g := TensorProduct.lid k H ∘ φ.rTensor H)
      fun b ↦ by simp [hφt]
  refine finiteDimensional_of_injective_tensor_finset r.index r.left (antipode k ∘ r.right) _
    hw_inj (fun b ↦ ⟨fun i ↦ antipode k (r.right i) * b, ?_⟩) (fun b ↦ ⟨fun i ↦ b * r.left i, ?_⟩)
  · change e (t ⊗ₜ[k] b) = _; rw [TauCeti.HopfAlgebra.comulMulRightEquiv_symm_tmul, ← r.eq]
    simp [map_sum, Finset.sum_mul]
  · change e (t ⊗ₜ[k] b) = _; rw [TauCeti.HopfAlgebra.comulMulRightEquiv_symm_tmul,
      ← leftIntegral_comul_antipode_intertwine ht b, ← r.eq]; simp [map_sum, Finset.mul_sum]

/-- **Sweedler's Integral Finiteness Theorem (right)**: `rightIntegral ≠ ⊥` implies finiteness. -/
theorem finiteDimensional_of_rightIntegral_ne_bot (h : TauCeti.rightIntegral k H ≠ ⊥) :
    FiniteDimensional k H := by
  classical
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨φ, hφu⟩ := exists_dual_apply_eq_one (k := k) hu0
  let r := ℛ k u; let e := (TauCeti.HopfAlgebra.leftMulComulEquiv (R := k) (H := H)).symm
  have hw_inj : Function.Injective (e.toLinearMap ∘ₗ (TensorProduct.mk k H H).flip u) :=
    e.injective.comp <| Function.LeftInverse.injective (g := TensorProduct.rid k H ∘ φ.lTensor H)
      fun a ↦ by simp [hφu]
  refine finiteDimensional_of_injective_tensor_finset r.index (antipode k ∘ r.left) r.right _
    hw_inj (fun a ↦ ⟨fun i ↦ r.right i * a, ?_⟩) (fun a ↦ ⟨fun i ↦ a * antipode k (r.left i), ?_⟩)
  · change e (a ⊗ₜ[k] u) = _; rw [TauCeti.HopfAlgebra.leftMulComulEquiv_symm_tmul,
      ← rightIntegral_antipode_comul_intertwine hu a, ← r.eq]; simp [map_sum, Finset.sum_mul]
  · change e (a ⊗ₜ[k] u) = _; rw [TauCeti.HopfAlgebra.leftMulComulEquiv_symm_tmul, ← r.eq]
    simp [map_sum, Finset.mul_sum]

/-- **Sweedler's Integral Finiteness Theorem**: nonzero left or right integrals imply finiteness. -/
theorem finiteDimensional_of_leftIntegral_or_rightIntegral_ne_bot
    (h : TauCeti.leftIntegral k H ≠ ⊥ ∨ TauCeti.rightIntegral k H ≠ ⊥) : FiniteDimensional k H :=
  h.elim finiteDimensional_of_leftIntegral_ne_bot finiteDimensional_of_rightIntegral_ne_bot

private lemma exists_leftIntegral_counit_eq_one_of_isSemisimpleRing [IsSemisimpleRing H] :
    ∃ t ∈ TauCeti.leftIntegral k H, Coalgebra.counit (R := k) t = 1 := by
  let aug : Ideal H := RingHom.ker (Bialgebra.counitAlgHom k H).toRingHom
  obtain ⟨I, hI⟩ := exists_isCompl (aug : Submodule H H)
  obtain ⟨⟨x₀, hx₀⟩, ⟨t, htI⟩, hxt, -⟩ := Submodule.existsUnique_add_of_isCompl hI (1 : H)
  have hx₀' : Coalgebra.counit (R := k) x₀ = 0 := hx₀
  refine ⟨t, TauCeti.mem_leftIntegral_iff.mpr fun h ↦ ?_,
    by simpa [hx₀'] using congrArg (Coalgebra.counit (R := k)) hxt⟩
  have hmem : (h - Coalgebra.counit (R := k) h • (1 : H)) * t ∈ (aug : Submodule H H) := by
    change Bialgebra.counitAlgHom k H ((h - Coalgebra.counit (R := k) h • (1 : H)) * t) = 0; simp
  simpa [sub_mul, one_mul, sub_eq_zero] using
    Submodule.disjoint_def.mp hI.disjoint _ hmem (I.smul_mem _ htI)

/-- Every left `H`-module `M` is semisimple if `H` has `t ∈ leftIntegral k H` with `ε(t) = 1`. -/
theorem isSemisimpleModule_of_leftIntegral_counit_eq_one
    {t : H} (ht : t ∈ TauCeti.leftIntegral k H) (ht1 : Coalgebra.counit (R := k) t = 1)
    (M : Type*) [AddCommGroup M] [Module H M] : IsSemisimpleModule H M := by
  let _ : Module k M := Module.compHom M (algebraMap k H)
  have htower : IsScalarTower k H M := IsScalarTower.of_compHom k H M
  refine (isSemisimpleModule_iff H M).mpr ⟨fun N ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (N.restrictScalars k)
  let p : M →ₗ[k] M := (N.restrictScalars k).projection Q hQ
  let z : H ⊗[k] H :=
    _root_.TensorProduct.map LinearMap.id (antipode k) (Coalgebra.comul (R := k) t)
  let smulM : H ⊗[k] M →ₗ[k] M := TensorProduct.lift <| LinearMap.mk₂ k (· • ·) add_smul
    (fun _ _ _ ↦ smul_assoc _ _ _) smul_add (fun _ _ _ ↦ smul_comm _ _ _)
  let act : H ⊗[k] H →ₗ[k] M →ₗ[k] M := TensorProduct.curry <| smulM ∘ₗ
    _root_.TensorProduct.map LinearMap.id (p ∘ₗ smulM) ∘ₗ (TensorProduct.assoc k H H M).toLinearMap
  have hact_tmul (x y : H) (m : M) : act (x ⊗ₜ[k] y) m = x • p (y • m) := rfl
  let pTilde : M →ₗ[H] M :=
    { toFun := act z, map_add' := map_add (act z)
      map_smul' := fun h m ↦ by
        have hl (w : H ⊗[k] H) : act w (h • m) = act (w * ((1 : H) ⊗ₜ[k] h)) m := by
          induction w using TensorProduct.inductionOn with
          | add u v hu hv => simp only [map_add, add_mul, LinearMap.add_apply, hu, hv]
          | tmul x y => simp [hact_tmul, mul_smul]
        have hr (w : H ⊗[k] H) : h • act w m = act ((h ⊗ₜ[k] (1 : H)) * w) m := by
          induction w using TensorProduct.inductionOn with
          | add u v hu hv => simp only [map_add, smul_add, mul_add, LinearMap.add_apply, hu, hv]
          | tmul x y => simp [hact_tmul, mul_smul]
        simp only [RingHom.id_apply]; rw [hl, hr, leftIntegral_comul_antipode_intertwine ht h] }
  have hpTilde_mem (m : M) : pTilde m ∈ N := by
    suffices ∀ w, act w m ∈ N from this z; intro w; induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact N.add_mem hu hv
    | tmul x y => exact N.smul_mem x (Submodule.projection_apply_mem hQ (y • m))
  have hpTilde_self (n : N) : pTilde.codRestrict N hpTilde_mem n = n := by
    apply Subtype.ext; change act z (n : M) = (n : M)
    have hn (w : H ⊗[k] H) : act (_root_.TensorProduct.map LinearMap.id (antipode k) w) (n : M) =
        LinearMap.mul' k H ((antipode k).lTensor H w) • (n : M) := by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, add_smul, hu, hv]
      | tmul x y =>
        simp only [_root_.TensorProduct.map_tmul, LinearMap.id_apply, hact_tmul,
          LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_smul]
        exact congrArg (x • ·) (Submodule.projection_apply_of_mem_left hQ (N.smul_mem _ n.property))
    rw [show z = _root_.TensorProduct.map LinearMap.id (antipode k) (Coalgebra.comul t) from rfl,
      hn, mul_antipode_lTensor_comul_apply, ht1, map_one, one_smul]
  exact ⟨LinearMap.ker (pTilde.codRestrict N hpTilde_mem), LinearMap.isCompl_of_proj hpTilde_self⟩

variable (k H) in
/-- **Maschke's Theorem for Hopf Algebras** (no prior finite-dimensionality assumption on `H`). -/
theorem isSemisimpleRing_tfae : List.TFAE [IsSemisimpleRing H,
    ∃ t ∈ TauCeti.leftIntegral k H, Coalgebra.counit (R := k) t = 1,
    ∃ u ∈ TauCeti.rightIntegral k H, Coalgebra.counit (R := k) u = 1] := by
  tfae_have 1 → 2 := fun _ ↦ exists_leftIntegral_counit_eq_one_of_isSemisimpleRing (k := k)
  tfae_have 2 → 3 := fun ⟨t, ht, ht1⟩ ↦
    ⟨antipode k t, TauCeti.antipode_mem_rightIntegral ht, (counit_antipode t).trans ht1⟩
  tfae_have 3 → 2 := fun ⟨u, hu, hu1⟩ ↦
    ⟨antipode k u, TauCeti.antipode_mem_leftIntegral hu, (counit_antipode u).trans hu1⟩
  tfae_have 2 → 1 := fun ⟨_, ht, ht1⟩ ↦ isSemisimpleModule_of_leftIntegral_counit_eq_one ht ht1 H
  tfae_finish

variable (k) in
/-- A `k`-Hopf algebra `H` is semisimple iff it admits a left integral with counit `1`. -/
theorem isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one :
    IsSemisimpleRing H ↔ ∃ t ∈ TauCeti.leftIntegral k H, Coalgebra.counit (R := k) t = 1 :=
  (isSemisimpleRing_tfae k H).out 1 2

variable (k) in
/-- A `k`-Hopf algebra `H` is semisimple iff it admits a right integral with counit `1`. -/
theorem isSemisimpleRing_iff_exists_rightIntegral_counit_eq_one :
    IsSemisimpleRing H ↔ ∃ u ∈ TauCeti.rightIntegral k H, Coalgebra.counit (R := k) u = 1 :=
  (isSemisimpleRing_tfae k H).out 1 3

variable (k H) in
/-- Every semisimple `k`-Hopf algebra `H` over a field `k` is finite-dimensional over `k`. -/
theorem finiteDimensional_of_isSemisimpleRing [IsSemisimpleRing H] : FiniteDimensional k H := by
  obtain ⟨t, ht, ht1⟩ :=
    (isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k).mp ‹IsSemisimpleRing H›
  refine finiteDimensional_of_leftIntegral_ne_bot ((Submodule.ne_bot_iff _).mpr ⟨t, ht, ?_⟩)
  rintro rfl; exact zero_ne_one ((map_zero (Coalgebra.counit (R := k))).symm.trans ht1)

variable (k H) in
/-- Every semisimple `k`-Hopf algebra `H` over a field `k` is unimodular. -/
theorem isUnimodular_of_isSemisimpleRing [IsSemisimpleRing H] : TauCeti.IsUnimodular k H := by
  have hfin : FiniteDimensional k H := finiteDimensional_of_isSemisimpleRing k H
  obtain ⟨t, ht, ht1⟩ :=
    (isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k).mp ‹IsSemisimpleRing H›
  rw [isUnimodular_iff_modularChar_eq_counitAlgHom]; ext h
  simpa [ht1] using (congrArg (Bialgebra.counitAlgHom k H) (mul_eq_modularChar_smul ht h)).symm

variable (k) in
/-- `H` is semisimple iff `Submodule.map (counit (R := k)) (TauCeti.leftIntegral k H) ≠ ⊥`. -/
theorem isSemisimpleRing_iff_map_counit_leftIntegral_ne_bot : IsSemisimpleRing H ↔
    Submodule.map (Coalgebra.counit (R := k)) (TauCeti.leftIntegral k H) ≠ ⊥ := by
  rw [isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k, Submodule.ne_bot_iff]
  exact ⟨fun ⟨t, ht, ht1⟩ ↦ ⟨1, ⟨t, ht, ht1⟩, one_ne_zero⟩, fun ⟨c, ⟨t, ht, htc⟩, hc0⟩ ↦
    ⟨c⁻¹ • t, Submodule.smul_mem _ c⁻¹ ht, by rw [map_smul, htc, smul_eq_mul, inv_mul_cancel₀ hc0]⟩⟩

variable (k) in
/-- `H` is semisimple iff there exists a left integral with nonzero counit. -/
theorem isSemisimpleRing_iff_exists_leftIntegral_counit_ne_zero :
    IsSemisimpleRing H ↔ ∃ t ∈ TauCeti.leftIntegral k H, Coalgebra.counit (R := k) t ≠ 0 := by
  rw [isSemisimpleRing_iff_map_counit_leftIntegral_ne_bot k, Submodule.ne_bot_iff]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h0⟩ ↦ ⟨t, ht, h0⟩, fun ⟨t, ht, h0⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, h0⟩⟩
end SweedlerFinitenessAndMaschke
/-- Positive `[Nontrivial]` witness for Maschke: `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`. -/
theorem exists_isSemisimpleRing_monoidAlgebra :
    Nontrivial (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      IsSemisimpleRing (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  refine ⟨inferInstance, (isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one ℚ).mpr
    ⟨(2⁻¹ : ℚ) • ∑ g : Multiplicative (ZMod 2), MonoidAlgebra.single g (1 : ℚ),
      Submodule.smul_mem _ _ (MonoidAlgebra.sum_single_one_mem_leftIntegral ℚ _), ?_⟩⟩
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  simp [map_sum, hcard]

/-- Negative `[Nontrivial]` witness for Maschke's theorem: `HopfAlgebra.SweedlerFour ℚ`. -/
theorem exists_not_isSemisimpleRing_sweedlerFour :
    Nontrivial (SweedlerFour ℚ) ∧ ¬ IsSemisimpleRing (SweedlerFour ℚ) :=
  ⟨inferInstance, fun hss ↦ SweedlerFour.not_isUnimodular two_ne_zero
    (@isUnimodular_of_isSemisimpleRing ℚ (SweedlerFour ℚ) _ _ _ hss)⟩
/-! ### 4. Dual Maschke's Theorem, Haar Uniqueness, and Bijective-Antipode Corollaries -/
section DualMaschke
universe u v w
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
private lemma isCompletelyReducible_of_pairing_proj (θ : H ⊗[k] H →ₗ[k] k)
    (hunit : ∀ x : H, θ (Coalgebra.comul (R := k) x) = Coalgebra.counit x)
    (hshift : ∀ x b : H,
      TensorProduct.lid k H ((θ ∘ₗ TensorProduct.mk k H H x).rTensor H (Coalgebra.comul b)) =
        TensorProduct.rid k H
          ((θ ∘ₗ (TensorProduct.mk k H H).flip b).lTensor H (Coalgebra.comul x)))
    (M : Type w) [AddCommMonoid M] [Module k M] [TauCeti.Comodule k H M] :
    TauCeti.Comodule.IsCompletelyReducible k H M := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  refine (TauCeti.Comodule.isCompletelyReducible_iff_forall_exists_hom (R := k) (C := H)
    (V := M)).mpr fun W ↦ ?_
  obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W.toSubmodule
  let p : M →ₗ[k] M := W.toSubmodule.projection Q hWQ
  let pTildeStep : M ⊗[k] H →ₗ[k] M := (TensorProduct.rid k M).toLinearMap ∘ₗ θ.lTensor M ∘ₗ
    (TensorProduct.assoc k M H H).toLinearMap ∘ₗ
    (TauCeti.Comodule.coact (R := k) (C := H) (M := M) ∘ₗ p).rTensor H
  let pTildeLin : M →ₗ[k] M := pTildeStep ∘ₗ TauCeti.Comodule.coact (R := k) (C := H) (M := M)
  have hpTilde_mem (m : M) : pTildeLin m ∈ W := by
    suffices ∀ z : M ⊗[k] H, pTildeStep z ∈ W from this (TauCeti.Comodule.coact m)
    intro z; induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | tmul x b =>
      change TensorProduct.rid k M (θ.lTensor M (TensorProduct.assoc k M H H
        (TauCeti.Comodule.coact (C := H) (p x) ⊗ₜ[k] b))) ∈ W
      obtain ⟨wz, hwz⟩ := W.coact_mem (Submodule.projection_apply_mem hWQ x); rw [← hwz]; clear hwz
      induction wz using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, TensorProduct.add_tmul]; exact add_mem hu hv
      | tmul y a =>
        simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
          TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        exact SMulMemClass.smul_mem _ y.property
  have hpTilde_self {w : M} (hw : w ∈ W) : pTildeLin w = w := by
    obtain ⟨wz, hwz⟩ := W.coact_mem hw
    have hp_on_coact : (TauCeti.Comodule.coact (R := k) (C := H) (M := M) ∘ₗ p).rTensor H
        (TauCeti.Comodule.coact w) =
        (TauCeti.Comodule.coact (R := k) (C := H) (M := M)).rTensor H
          (TauCeti.Comodule.coact w) := by
      rw [← hwz]; clear hwz; induction wz using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul y a =>
        simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
          LinearMap.rTensor_tmul, LinearMap.comp_apply]
        rw [show p (y : M) = (y : M) from Submodule.projection_apply_of_mem_left hWQ y.property]
    change pTildeStep (TauCeti.Comodule.coact w) = w
    simp only [pTildeStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp_on_coact,
      TauCeti.Comodule.coassoc_apply, ← LinearMap.lTensor_comp_apply]
    rw [show θ ∘ₗ Coalgebra.comul = Coalgebra.counit from LinearMap.ext hunit,
      TauCeti.Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]
  have hpTilde_coact : _root_.TensorProduct.map pTildeLin LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := k) (C := H) (M := M) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := M) ∘ₗ pTildeLin := by
    ext m; change pTildeLin.rTensor H (TauCeti.Comodule.coact m) =
      TauCeti.Comodule.coact (pTildeStep (TauCeti.Comodule.coact m))
    rw [show pTildeLin = pTildeStep ∘ₗ TauCeti.Comodule.coact (C := H) from rfl,
      LinearMap.rTensor_comp_apply, ← (TensorProduct.assoc k M H H).symm_apply_apply
        ((TauCeti.Comodule.coact (C := H)).rTensor H (TauCeti.Comodule.coact m)),
      TauCeti.Comodule.coassoc_apply]
    suffices ∀ z : M ⊗[k] H,
        pTildeStep.rTensor H ((TensorProduct.assoc k M H H).symm (Coalgebra.comul.lTensor M z)) =
          TauCeti.Comodule.coact (C := H) (pTildeStep z) from this (TauCeti.Comodule.coact m)
    intro z; induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x b =>
      simp only [LinearMap.lTensor_tmul]
      let Lmap : H ⊗[k] H →ₗ[k] H →ₗ[k] H :=
        (TensorProduct.curry <| (TensorProduct.lid k H).toLinearMap ∘ₗ θ.rTensor H ∘ₗ
          (TensorProduct.assoc k H H H).symm.toLinearMap).flip
      have hrew1 (wb : H ⊗[k] H) :
          pTildeStep.rTensor H ((TensorProduct.assoc k M H H).symm (x ⊗ₜ[k] wb)) =
            (Lmap wb).lTensor M (TauCeti.Comodule.coact (C := H) (p x)) := by
        induction wb using TensorProduct.inductionOn with
        | add b₁ b₂ hb₁ hb₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, hb₁, hb₂, map_add, LinearMap.lTensor_add,
            LinearMap.add_apply]
        | tmul b₁ b₂ =>
          simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, pTildeStep,
            LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          suffices ∀ wm : M ⊗[k] H,
              TensorProduct.rid k M (θ.lTensor M (TensorProduct.assoc k M H H (wm ⊗ₜ[k] b₁)))
                ⊗ₜ[k] b₂ = (Lmap (b₁ ⊗ₜ[k] b₂)).lTensor M wm from
            this (TauCeti.Comodule.coact (C := H) (p x))
          intro wm; induction wm using TensorProduct.inductionOn with
          | add m₁ m₂ hm₁ hm₂ => simp only [TensorProduct.add_tmul, map_add, hm₁, hm₂]
          | tmul y c => simp [Lmap, TensorProduct.smul_tmul]
      have hLshift : Lmap (Coalgebra.comul b) = (TensorProduct.rid k H).toLinearMap ∘ₗ
          (θ ∘ₗ (TensorProduct.mk k H H).flip b).lTensor H ∘ₗ Coalgebra.comul := by
        ext c; dsimp [Lmap]; rw [← hshift c b]
        induction Coalgebra.comul (R := k) b using TensorProduct.inductionOn with
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | tmul b₁ b₂ => rfl
      rw [hrew1, hLshift, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply,
        ← TauCeti.Comodule.coassoc_apply]
      suffices ∀ wm : M ⊗[k] H,
          (TensorProduct.rid k H).toLinearMap.lTensor M
            (((θ ∘ₗ (TensorProduct.mk k H H).flip b).lTensor H).lTensor M
              (TensorProduct.assoc k M H H ((TauCeti.Comodule.coact (C := H)).rTensor H wm))) =
          TauCeti.Comodule.coact (C := H)
            (TensorProduct.rid k M (θ.lTensor M (TensorProduct.assoc k M H H (wm ⊗ₜ[k] b)))) from
        this (TauCeti.Comodule.coact (C := H) (p x))
      intro wm; induction wm using TensorProduct.inductionOn with
      | add m₁ m₂ hm₁ hm₂ => simp only [map_add, TensorProduct.add_tmul, hm₁, hm₂]
      | tmul y c =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, map_smul]
        induction TauCeti.Comodule.coact (R := k) (C := H) y using TensorProduct.inductionOn with
        | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]
        | tmul y₀ y₁ => simp [TensorProduct.smul_tmul']
  exact ⟨⟨pTildeLin, hpTilde_coact⟩, hpTilde_mem, fun _ hw ↦ hpTilde_self hw⟩

/-- Any right `H`-comodule `M` is completely reducible given a normalized right cointegral. -/
theorem isCompletelyReducible_of_isRightCointegral_one_eq_one
    {φ : Module.Dual k H} (hφ : TauCeti.IsRightCointegral φ) (hφ1 : φ 1 = 1)
    (M : Type w) [AddCommMonoid M] [Module k M] [TauCeti.Comodule k H M] :
    TauCeti.Comodule.IsCompletelyReducible k H M :=
  let θ : H ⊗[k] H →ₗ[k] k := φ ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).rTensor H
  isCompletelyReducible_of_pairing_proj θ
    (fun x ↦ by simp [θ, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, hφ1])
    (fun x b ↦ rightCointegral_antipode_shift hφ x b) M

/-- Any right `H`-comodule `M` is completely reducible given a normalized left cointegral. -/
theorem isCompletelyReducible_of_isLeftCointegral_one_eq_one
    {ψ : Module.Dual k H} (hψ : TauCeti.IsLeftCointegral ψ) (hψ1 : ψ 1 = 1)
    (M : Type w) [AddCommMonoid M] [Module k M] [TauCeti.Comodule k H M] :
    TauCeti.Comodule.IsCompletelyReducible k H M :=
  let θ : H ⊗[k] H →ₗ[k] k := ψ ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H
  isCompletelyReducible_of_pairing_proj θ
    (fun x ↦ by simp [θ, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, hψ1])
    (fun x b ↦ (leftCointegral_antipode_shift hψ x b).symm) M

/-- Complete reducibility of `(H, Δ)` yields a normalized right cointegral `φ ∈ H*`. -/
theorem exists_isRightCointegral_of_isCompletelyReducible_self
    (hcr : TauCeti.Comodule.IsCompletelyReducible k H H) :
    ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1 := by
  let K : TauCeti.Subcomodule k H H :=
    { carrier := Submodule.span k {(1 : H)}
      coact_mem' := fun x hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        refine ⟨⟨c • (1 : H), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ ⊗ₜ[k] (1 : H), ?_⟩
        simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] }
  obtain ⟨Q, hKQ⟩ := hcr.exists_isCompl K
  have h10 : (1 : H) ≠ 0 := fun h10 ↦ one_ne_zero (α := k) <| by
    simpa only [Bialgebra.counit_one, map_zero] using congrArg (Coalgebra.counit (R := k)) h10
  obtain ⟨ψ, hψ1⟩ := exists_dual_apply_eq_one (k := k) h10
  let φ : Module.Dual k H := ψ ∘ₗ K.toSubmodule.projection Q.toSubmodule hKQ
  have hφ1 : φ 1 = 1 := by
    change ψ (K.toSubmodule.projection Q.toSubmodule hKQ 1) = 1
    rw [Submodule.projection_apply_of_mem_left hKQ (Submodule.mem_span_singleton_self 1), hψ1]
  have hφQ {q : H} (hq : q ∈ Q) : φ q = 0 := by
    change ψ (K.toSubmodule.projection Q.toSubmodule hKQ q) = 0
    rw [Submodule.projection_apply_of_mem_right hKQ hq, map_zero]
  refine ⟨φ, (TauCeti.isRightCointegral_def φ).mpr fun x ↦ ?_, hφ1⟩
  obtain ⟨⟨u, hu⟩, ⟨q, hq⟩, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hKQ x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; obtain ⟨wq, hwq⟩ := Q.coact_mem hq
  have hq_coint : TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul q)) = 0 := by
    change TensorProduct.lid k H (φ.rTensor H (TauCeti.Comodule.coact (C := H) q)) = 0
    rw [← hwq]; clear hwq; induction wq using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂, add_zero]
    | tmul y z => simp [hφQ y.property]
  simp [map_add, map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hφ1, hq_coint,
    hφQ hq]

variable (k H) in
/-- **Dual Maschke's Theorem**: linear reductivity iff a normalized right cointegral exists. -/
theorem isLinearlyReductive_iff_exists_isRightCointegral :
    TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H ↔
      ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1 :=
  ⟨fun h ↦ exists_isRightCointegral_of_isCompletelyReducible_self h.isCompletelyReducible,
   fun ⟨_, hφ, hφ1⟩ ↦ TauCeti.Coalgebra.IsLinearlyReductive.of_forall_isCompletelyReducible k
     fun V _ _ _ _ ↦ isCompletelyReducible_of_isRightCointegral_one_eq_one hφ hφ1 V⟩

variable (k H) in
/-- Linear reductivity of `H` in carrier universe `u` implies linear reductivity in every `w`. -/
theorem isLinearlyReductive_of_isLinearlyReductive_base
    (h : TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    TauCeti.Coalgebra.IsLinearlyReductive.{u, v, w} k H :=
  TauCeti.Coalgebra.IsLinearlyReductive.of_forall_isCompletelyReducible k fun _ _ _ _ _ ↦
    h.isCompletelyReducible

variable (k H) in
/-- Linear reductivity of `H` is equivalent to complete reducibility of every right `H`-comodule. -/
theorem isLinearlyReductive_iff_forall_isCompletelyReducible :
    TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H ↔
      ∀ (V : Type v) [AddCommMonoid V] [Module k V] [TauCeti.Comodule k H V],
        TauCeti.Comodule.IsCompletelyReducible k H V :=
  ⟨fun h _ _ _ _ ↦ h.isCompletelyReducible, fun h ↦
    (isLinearlyReductive_iff_exists_isRightCointegral k H).mpr
      (exists_isRightCointegral_of_isCompletelyReducible_self (h H))⟩

/-- A normalized left cointegral `ψ ∈ H*` implies linear reductivity of `H` in any universe `w`. -/
theorem isLinearlyReductive_of_exists_isLeftCointegral
    (h : ∃ ψ : Module.Dual k H, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1) :
    TauCeti.Coalgebra.IsLinearlyReductive.{u, v, w} k H :=
  let ⟨_, hψ, hψ1⟩ := h
  TauCeti.Coalgebra.IsLinearlyReductive.of_forall_isCompletelyReducible k fun V _ _ _ _ ↦
    isCompletelyReducible_of_isLeftCointegral_one_eq_one hψ hψ1 V

/-- **Haar Cointegral Uniqueness**: normalized right and left cointegrals on `H` coincide. -/
theorem eq_of_isRightCointegral_of_isLeftCointegral {φ ψ : Module.Dual k H}
    (hφ : TauCeti.IsRightCointegral φ) (hφ1 : φ 1 = 1)
    (hψ : TauCeti.IsLeftCointegral ψ) (hψ1 : ψ 1 = 1) : φ = ψ := WithConv.toConv_injective <| by
  calc toConv φ = toConv φ * toConv ψ := by rw [hφ.convMul (toConv ψ), ofConv_toConv, hψ1, one_smul]
    _ = toConv ψ := by rw [hψ.convMul (toConv φ), ofConv_toConv, hφ1, one_smul]

/-- Under bijective `antipode k`, any normalized right cointegral `φ` satisfies `φ ∘ₗ S = φ`. -/
theorem comp_antipode_eq_of_isRightCointegral_of_bijective_antipode
    (hS : Function.Bijective (antipode k : H → H))
    {φ : Module.Dual k H} (hφ : TauCeti.IsRightCointegral φ) (hφ1 : φ 1 = 1) :
    φ ∘ₗ antipode k = φ := (eq_of_isRightCointegral_of_isLeftCointegral hφ hφ1
  ((HopfAlgebra.isLeftCointegral_comp_antipode_iff hS φ).mpr hφ) (by simp [hφ1])).symm

/-- Under bijective `antipode k`, any normalized right cointegral `φ` on `H` is two-sided. -/
theorem isLeftCointegral_of_isRightCointegral_of_bijective_antipode
    (hS : Function.Bijective (antipode k : H → H))
    {φ : Module.Dual k H} (hφ : TauCeti.IsRightCointegral φ) (hφ1 : φ 1 = 1) :
    TauCeti.IsLeftCointegral φ := by
  rw [← comp_antipode_eq_of_isRightCointegral_of_bijective_antipode hS hφ hφ1]
  exact (HopfAlgebra.isLeftCointegral_comp_antipode_iff hS φ).mpr hφ

/-- **Dual Maschke's Theorem (bijective antipode TFAE)**. -/
theorem isLinearlyReductive_tfae_of_bijective_antipode
    (hS : Function.Bijective (antipode k : H → H)) :
    List.TFAE [TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H,
      ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1,
      ∃ ψ : Module.Dual k H, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1] := by
  tfae_have 1 → 2 := (isLinearlyReductive_iff_exists_isRightCointegral k H).mp
  tfae_have 2 → 3 := fun ⟨φ, hφ, hφ1⟩ ↦
    ⟨φ, isLeftCointegral_of_isRightCointegral_of_bijective_antipode hS hφ hφ1, hφ1⟩
  tfae_have 3 → 1 := isLinearlyReductive_of_exists_isLeftCointegral
  tfae_finish

/-- Unique normalized Haar cointegral `φ` under bijective `antipode k` and linear reductivity. -/
theorem existsUnique_isRightCointegral_of_isLinearlyReductive_of_bijective_antipode
    (hS : Function.Bijective (antipode k : H → H))
    (hlr : TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    ∃! φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1 := by
  obtain ⟨φ, hφ, hφ1⟩ := (isLinearlyReductive_iff_exists_isRightCointegral k H).mp hlr
  exact ⟨φ, ⟨hφ, hφ1⟩, fun _ ⟨hχ, hχ1⟩ ↦ eq_of_isRightCointegral_of_isLeftCointegral hχ hχ1
    (isLeftCointegral_of_isRightCointegral_of_bijective_antipode hS hφ hφ1) hφ1⟩

/-- Specialization of bijective-antipode Dual Maschke TFAE to finite-dimensional Hopf algebras. -/
theorem isLinearlyReductive_tfae_of_finiteDimensional [FiniteDimensional k H] : List.TFAE
    [TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H,
      ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1,
      ∃ ψ : Module.Dual k H, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1] :=
  isLinearlyReductive_tfae_of_bijective_antipode (TauCeti.antipode_bijective k H)

/-- Specialization of bijective-antipode Dual Maschke TFAE to cocommutative Hopf algebras. -/
theorem isLinearlyReductive_tfae_of_isCocomm [Coalgebra.IsCocomm k H] : List.TFAE
    [TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H,
      ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1,
      ∃ ψ : Module.Dual k H, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1] :=
  isLinearlyReductive_tfae_of_bijective_antipode TauCeti.HopfAlgebra.antipode_bijective_of_isCocomm

/-- Specialization of bijective-antipode Dual Maschke TFAE to quasitriangular Hopf algebras. -/
theorem isLinearlyReductive_tfae_of_isUniversalRMatrix (𝓡 : (H ⊗[k] H)ˣ)
    [IsUniversalRMatrix k 𝓡] : List.TFAE [TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H,
      ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1,
      ∃ ψ : Module.Dual k H, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1] :=
  isLinearlyReductive_tfae_of_bijective_antipode (bijective_antipode_of_isUniversalRMatrix 𝓡)

/-- Specialization of bijective-antipode Dual Maschke TFAE to Hopf star algebras. -/
theorem isLinearlyReductive_tfae_of_star [StarRing k] [StarRing H] [StarModule k H]
    [TauCeti.StarCoalgebra k H] : List.TFAE [TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H,
      ∃ φ : Module.Dual k H, TauCeti.IsRightCointegral φ ∧ φ 1 = 1,
      ∃ ψ : Module.Dual k H, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1] :=
  isLinearlyReductive_tfae_of_bijective_antipode TauCeti.HopfAlgebra.antipode_bijective
end DualMaschke
/-- Specialization of bijective-antipode Dual Maschke TFAE to commutative Hopf algebras. -/
theorem isLinearlyReductive_tfae_of_commRing.{u, v} {k : Type u} {A : Type v} [Field k] [CommRing A]
    [HopfAlgebra k A] : List.TFAE [TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k A,
      ∃ φ : Module.Dual k A, TauCeti.IsRightCointegral φ ∧ φ 1 = 1,
      ∃ ψ : Module.Dual k A, TauCeti.IsLeftCointegral ψ ∧ ψ 1 = 1] :=
  isLinearlyReductive_tfae_of_bijective_antipode
    (Function.Involutive.bijective TauCeti.HopfAlgebra.antipode_antipode)

/-- `HopfAlgebra.SweedlerFour k` over any field `k` is not linearly reductive. -/
theorem SweedlerFour.not_isLinearlyReductive.{u} (k : Type u) [Field k] :
    ¬ TauCeti.Coalgebra.IsLinearlyReductive.{u, u, u} k (SweedlerFour k) := fun h ↦ by
  obtain ⟨φ, hφ, hφ1⟩ := (isLinearlyReductive_iff_exists_isRightCointegral k _).mp h
  have hgx := congrArg SweedlerFour.cgx ((TauCeti.isRightCointegral_def φ).mp hφ SweedlerFour.gx)
  simp [hφ1] at hgx

/-- Positive `[Nontrivial]` witness for Dual Maschke: `MonoidAlgebra ℚ (Multiplicative ℤ)`. -/
theorem exists_isLinearlyReductive_monoidAlgebra : Nontrivial (MonoidAlgebra ℚ (Multiplicative ℤ)) ∧
    TauCeti.Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
  ⟨inferInstance, (isLinearlyReductive_iff_exists_isRightCointegral ℚ _).mpr
    ⟨(MonoidAlgebra.basis (Multiplicative ℤ) ℚ).coord 1,
      TauCeti.isRightCointegral_monoidAlgebra_coord_one,
      by simp [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply]⟩⟩

/-- Negative `[Nontrivial]` witness for Dual Maschke: `HopfAlgebra.SweedlerFour ℚ`. -/
theorem exists_not_isLinearlyReductive_sweedlerFour : Nontrivial (SweedlerFour ℚ) ∧
    ¬ TauCeti.Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ (SweedlerFour ℚ) :=
  ⟨inferInstance, SweedlerFour.not_isLinearlyReductive ℚ⟩
end HopfAlgebra
