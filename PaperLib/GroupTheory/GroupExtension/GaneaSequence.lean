module

public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier
public import PaperLib.GroupTheory.GroupHomology.HopfFormula.MutualCommutator
public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.Module.CharacterModule
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.FreeGroup.Basis
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Functoriality, Hopf's Formula, Capability, and Ganea's Five-Term Sequence

This module develops functoriality of the homological Schur multiplier
$M(G) = H_2(G; \mathbb{Z})$, universe-polymorphic Hopf's formula, unconditional stem
transgression, the Beyl--Tappe epicenter $Z^*(G)$, and Ganea's five-term exact sequence for
central extensions of arbitrary groups.

## Main declarations

* `Group.barC₁Map`, `Group.barC₂Map`, `Group.barC₃Map`, `Group.SchurMultiplier.map`,
  `Group.SchurMultiplier.congr`, `MonoidHom.IsCentralExtension.map_schurTransgression_of_comp_eq`.
* `MonoidHom.IsCentralExtension.coe_schurTransgression_mem_commutator`,
  `MonoidHom.IsCentralExtension.range_schurTransgression_map_subtype`,
  `Group.SchurMultiplier.hopfFreeAddEquiv`, `Group.SchurMultiplier.hopfFreeAddEquiv_naturality`.
* `MonoidHom.IsStemExtension.surjective_schurTransgression'`,
  `MonoidHom.IsStemExtension.card_ker_dvd_card_schurMultiplier'`,
  `MonoidHom.IsStemExtension.finite_ker'`, `MonoidHom.IsStemExtension.finite'`.
* `Group.epicenter`, `Group.epicenter_eq_map_center_free_quotient`, `Group.epicenter_le_center`,
  `Group.instIsCapableQuotientEpicenter`, `Group.epicenter_le_of_isCapable_quotient`,
  `Group.isLeast_isCapable_quotient`, `Group.epicenter_eq_sInf_isCapable_quotient`,
  `Group.isCapable_iff_epicenter_eq_bot`.
* `Group.ganeaMap`, `Group.schurTransgression_ganeaMap_tmul`, `Group.ganeaTransgression`,
  `Group.ganeaTransgression_surjective`, `Group.range_map_mk_eq_ker_ganeaTransgression`,
  `Group.range_ganeaMap_eq_ker_map_mk`, `Group.card_schurMultiplier_mul_card_inf_commutator`,
  `Group.le_epicenter_iff_ganeaMap_eq_zero`,
  `Group.le_epicenter_iff_injective_schurMultiplier_map`,
  `Group.card_schurMultiplier_mul_card_eq_of_le_epicenter`,
  `Group.exists_le_epicenter_card_eq_prime`.
* `Group.not_isCapable_multiplicative_zmod_four`, `Group.isCapable_multiplicative_zmod_two_prod`,
  `Group.exists_normal_epicenter_le_and_not_isCapable_quotient`.
-/

public section

open Subgroup
open scoped commutatorElement TensorProduct IsMulCommutative

universe u v w u₁ u₂ v₁ v₂

/-! ## 1. Functoriality of `Group.SchurMultiplier` and Transgression Naturality -/

namespace Group
section BarChainFunctoriality
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Degree-$1$ inhomogeneous bar chain map $C_1(f) \colon C_1(G) \to C_1(H)$ induced by a group
homomorphism $f \colon G \to^* H$, sending $[g] \mapsto [f(g)]$. -/
noncomputable def barC₁Map (f : G →* H) : (G →₀ ℤ) →ₗ[ℤ] (H →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ f

@[simp, grind =]
theorem barC₁Map_single (f : G →* H) (g : G) (n : ℤ) :
    barC₁Map f (Finsupp.single g n) = Finsupp.single (f g) n := by
  simp [barC₁Map]

/-- Degree-$2$ inhomogeneous bar chain map $C_2(f) \colon C_2(G) \to C_2(H)$ induced by a group
homomorphism $f \colon G \to^* H$, sending $[g_1 \mid g_2] \mapsto [f(g_1) \mid f(g_2)]$. -/
noncomputable def barC₂Map (f : G →* H) : (G × G →₀ ℤ) →ₗ[ℤ] (H × H →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (Prod.map f f)

/-- Defining expression for `Group.barC₂Map`. -/
theorem barC₂Map_def (f : G →* H) :
    barC₂Map f = Finsupp.lmapDomain ℤ ℤ (Prod.map f f) := by rfl

@[simp, grind =]
theorem barC₂Map_single (f : G →* H) (g₁ g₂ : G) (n : ℤ) :
    barC₂Map f (Finsupp.single (g₁, g₂) n) = Finsupp.single (f g₁, f g₂) n := by
  simp [barC₂Map]

/-- Degree-$3$ inhomogeneous bar chain map $C_3(f) \colon C_3(G) \to C_3(H)$ induced by a group
homomorphism $f \colon G \to^* H$, sending
$[g_1 \mid g_2 \mid g_3] \mapsto [f(g_1) \mid f(g_2) \mid f(g_3)]$. -/
noncomputable def barC₃Map (f : G →* H) : (G × G × G →₀ ℤ) →ₗ[ℤ] (H × H × H →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (Prod.map f (Prod.map f f))

/-- Defining expression for `Group.barC₃Map`. -/
theorem barC₃Map_def (f : G →* H) :
    barC₃Map f = Finsupp.lmapDomain ℤ ℤ (Prod.map f (Prod.map f f)) := by rfl

@[simp, grind =]
theorem barC₃Map_single (f : G →* H) (g₁ g₂ g₃ : G) (n : ℤ) :
    barC₃Map f (Finsupp.single (g₁, g₂, g₃) n) = Finsupp.single (f g₁, f g₂, f g₃) n := by
  simp [barC₃Map]

@[simp]
theorem barC₂Map_id : barC₂Map (MonoidHom.id G) = LinearMap.id := by
  refine Finsupp.lhom_ext fun ⟨g₁, g₂⟩ n ↦ ?_; simp

/-- Functoriality of `barC₂Map` under composition of group homomorphisms. -/
theorem barC₂Map_comp {K : Type w} [Group K] (g : H →* K) (f : G →* H) :
    (barC₂Map g).comp (barC₂Map f) = barC₂Map (g.comp f) := by
  refine Finsupp.lhom_ext fun ⟨g₁, g₂⟩ n ↦ ?_; simp

/-- The inhomogeneous bar boundary $\partial_2$ commutes with `barC₂Map` and `barC₁Map`. -/
theorem barD₂_comp_barC₂Map (f : G →* H) :
    (barD₂ H).comp (barC₂Map f) = (barC₁Map f).comp (barD₂ G) := by
  refine Finsupp.lhom_ext fun ⟨g₁, g₂⟩ n ↦ ?_; simp

/-- The inhomogeneous bar boundary $\partial_3$ commutes with `barC₃Map` and `barC₂Map`. -/
theorem barD₃_comp_barC₃Map (f : G →* H) :
    (barD₃ H).comp (barC₃Map f) = (barC₂Map f).comp (barD₃ G) := by
  refine Finsupp.lhom_ext fun ⟨g₁, g₂, g₃⟩ n ↦ ?_; simp

end BarChainFunctoriality

namespace SchurMultiplier
section Functoriality
variable {G : Type u} [Group G] {H : Type v} [Group H] {K : Type w} [Group K]

/-- Covariant $\mathbb{Z}$-linear functoriality $M(f) \colon M(G) \to M(H)$ of the homological
Schur multiplier along a group homomorphism $f \colon G \to^* H$. -/
noncomputable def map (f : G →* H) : SchurMultiplier G →ₗ[ℤ] SchurMultiplier H :=
  Submodule.liftQ ((LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype)
    (mk.comp (((barC₂Map f).comp (LinearMap.ker (barD₂ G)).subtype).codRestrict
      (LinearMap.ker (barD₂ H)) fun z ↦ LinearMap.mem_ker.mpr
        ((DFunLike.congr_fun (barD₂_comp_barC₂Map f) z.val).trans
          (by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]))))
    (fun z ⟨y, hy⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
      exact ⟨barC₃Map f y,
        (DFunLike.congr_fun (barD₃_comp_barC₃Map f) y).trans (congrArg (barC₂Map f) hy)⟩)

@[simp, grind =]
theorem map_mk (f : G →* H) (z : ↥(LinearMap.ker (barD₂ G))) :
    map f (mk z) = mk ⟨barC₂Map f z.val, LinearMap.mem_ker.mpr
      ((DFunLike.congr_fun (barD₂_comp_barC₂Map f) z.val).trans
        (by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]))⟩ := by
  unfold map
  have hmk : mk z = Submodule.mkQ
      ((LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype) z :=
    DFunLike.congr_fun mk_def z
  rw [hmk, Submodule.mkQ_apply]
  exact Submodule.liftQ_apply _ _ z

/-- Two $\mathbb{Z}$-linear maps out of `SchurMultiplier G` agreeing on all $2$-cycles are
equal. -/
@[ext]
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f₁ f₂ : SchurMultiplier G →ₗ[ℤ] M}
    (h : ∀ z : ↥(LinearMap.ker (barD₂ G)), f₁ (mk z) = f₂ (mk z)) : f₁ = f₂ :=
  LinearMap.ext fun x ↦ by obtain ⟨z, rfl⟩ := mk_surjective x; exact h z

@[simp]
theorem map_id : map (MonoidHom.id G) = LinearMap.id := by ext z; simp

/-- Functoriality of `Group.SchurMultiplier.map` under composition of group homomorphisms. -/
theorem map_comp (g : H →* K) (f : G →* H) :
    (map g).comp (map f) = map (g.comp f) := by
  ext z; simp only [LinearMap.comp_apply, map_mk]
  exact congrArg mk (Subtype.ext (DFunLike.congr_fun (barC₂Map_comp g f) z.val))

@[simp]
theorem map_comp_apply (g : H →* K) (f : G →* H) (x : SchurMultiplier G) :
    map g (map f x) = map (g.comp f) x :=
  DFunLike.congr_fun (map_comp g f) x

/-- $\mathbb{Z}$-linear isomorphism $M(G) \simeq_{\mathbb{Z}} M(H)$ induced by a group isomorphism
$e \colon G \simeq^* H$. -/
noncomputable def congr (e : G ≃* H) : SchurMultiplier G ≃ₗ[ℤ] SchurMultiplier H :=
  LinearEquiv.ofLinearMap (map e.toMonoidHom) (map e.symm.toMonoidHom)
    (by rw [map_comp, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H by ext; simp,
          map_id])
    (by rw [map_comp, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G by ext; simp,
          map_id])

/-- Defining expression for `Group.SchurMultiplier.congr`. -/
theorem congr_def (e : G ≃* H) :
    congr e = LinearEquiv.ofLinearMap (map e.toMonoidHom) (map e.symm.toMonoidHom)
      (by rw [map_comp, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H by ext; simp,
            map_id])
      (by rw [map_comp, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G by ext; simp,
            map_id]) := by rfl

@[simp, grind =]
theorem congr_apply (e : G ≃* H) (x : SchurMultiplier G) :
    congr e x = map e.toMonoidHom x := by rfl

@[simp]
theorem congr_refl : congr (MulEquiv.refl G) = LinearEquiv.refl ℤ (SchurMultiplier G) := by
  ext x; simp

@[simp]
theorem congr_symm (e : G ≃* H) : (congr e).symm = congr e.symm := by rfl

@[simp]
theorem congr_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (congr e₁).trans (congr e₂) = congr (e₁.trans e₂) := by
  ext x; simp [MulEquiv.toMonoidHom_trans]

end Functoriality
end SchurMultiplier
end Group

namespace MonoidHom.IsCentralExtension
section FullNaturality
variable {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂]
  {E₁ : Type v₁} [Group E₁] {E₂ : Type v₂} [Group E₂]
  {p₁ : E₁ →* G₁} {p₂ : E₂ →* G₂}

/-- **Full naturality of the Schur transgression** along any morphism $(\varphi, \psi)$ of central
extensions satisfying $p_2 \circ \varphi = \psi \circ p_1$:
$\varphi(\tau_{E_1}(x)) = \tau_{E_2}(M(\psi)(x))$. -/
theorem map_schurTransgression_of_comp_eq (hp₁ : p₁.IsCentralExtension)
    (hp₂ : p₂.IsCentralExtension) {φ : E₁ →* E₂} {ψ : G₁ →* G₂} (hcomm : p₂.comp φ = ψ.comp p₁)
    (x : Multiplicative (Group.SchurMultiplier G₁)) :
    φ (hp₁.schurTransgression x) =
      (hp₂.schurTransgression
        (Multiplicative.ofAdd (Group.SchurMultiplier.map ψ (Multiplicative.toAdd x))) : E₂) := by
  obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) := by rw [hz]; rfl
  rw [hx, toAdd_ofAdd, Group.SchurMultiplier.map_mk]
  let s₁ : G₁ → E₁ := Function.surjInv hp₁.surjective
  have hs₁ : ∀ g, p₁ (s₁ g) = g := Function.surjInv_eq hp₁.surjective
  let s₂ : G₂ → E₂ := Function.surjInv hp₂.surjective
  have hs₂ : ∀ g, p₂ (s₂ g) = g := Function.surjInv_eq hp₂.surjective
  rw [hp₁.schurTransgression_ofAdd_mk hs₁ z, hp₂.schurTransgression_ofAdd_mk hs₂]
  let : CommGroup ↥p₁.ker := kerCommGroup hp₁
  let : CommGroup ↥p₂.ker := kerCommGroup hp₂
  have hφ_ker (k : ↥p₁.ker) : (φ.comp p₁.ker.subtype) k ∈ p₂.ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.comp_apply,
      hcomm, MonoidHom.comp_apply, MonoidHom.mem_ker.mp k.property, map_one]
  let φKer : Additive ↥p₁.ker →+ Additive ↥p₂.ker :=
    AddMonoidHom.toMultiplicative.symm ((φ.comp p₁.ker.subtype).codRestrict p₂.ker hφ_ker)
  let c : G₁ → ↥p₂.ker := fun g ↦
    ⟨φ (s₁ g) * (s₂ (ψ g))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hcomm,
        MonoidHom.comp_apply, hs₁, hs₂, mul_inv_cancel]⟩
  let γ : (G₁ →₀ ℤ) →+ Additive ↥p₂.ker :=
    Finsupp.liftAddHom fun g ↦ zmultiplesHom (Additive ↥p₂.ker) (Additive.ofMul (c g))
  have hγ_single (g : G₁) : γ (Finsupp.single g 1) = Additive.ofMul (c g) := by simp [γ]
  have hchain : φKer.comp (hp₁.sectionChainMap s₁ hs₁) =
      (hp₂.sectionChainMap s₂ hs₂).comp (Group.barC₂Map ψ).toAddMonoidHom +
        γ.comp (Group.barD₂ G₁).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
    change φKer (hp₁.sectionChainMap s₁ hs₁ (Finsupp.single (g₁, g₂) 1)) =
      hp₂.sectionChainMap s₂ hs₂ (Group.barC₂Map ψ (Finsupp.single (g₁, g₂) 1)) +
        γ (Group.barD₂ G₁ (Finsupp.single (g₁, g₂) 1))
    rw [Group.barC₂Map_single, Group.barD₂_single, map_add, map_sub,
      sectionChainMap_single_one, sectionChainMap_single_one, hγ_single, hγ_single, hγ_single]
    have hfac : (φ.comp p₁.ker.subtype).codRestrict p₂.ker hφ_ker (sectionFactor s₁ hs₁ g₁ g₂) =
        sectionFactor s₂ hs₂ (ψ g₁) (ψ g₂) * (c g₂ * (c (g₁ * g₂))⁻¹ * c g₁) := by
      apply Subtype.ext
      simp only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.coe_mul, Subgroup.coe_inv, coe_sectionFactor, ← map_mul ψ g₁ g₂]
      have hs₁_eq (g : G₁) : φ (s₁ g) = (c g : E₂) * s₂ (ψ g) :=
        (inv_mul_cancel_right (φ (s₁ g)) (s₂ (ψ g))).symm
      have hcz₁ := fun y ↦ (mem_center_iff.mp (hp₂.ker_le_center (c g₁).property) y).symm
      have hcz₂ := fun y ↦ (mem_center_iff.mp (hp₂.ker_le_center (c g₂).property) y).symm
      rw [map_mul, map_mul, map_inv, hs₁_eq g₁, hs₁_eq g₂, hs₁_eq (g₁ * g₂), mul_inv_rev]
      simp only [mul_assoc]
      rw [hcz₁, ← mul_assoc (s₂ (ψ g₂)) (s₂ (ψ (g₁ * g₂)))⁻¹,
        ← mul_assoc (c g₂ : E₂) (s₂ (ψ g₂) * (s₂ (ψ (g₁ * g₂)))⁻¹), hcz₂ (s₂ (ψ g₂) * _)]
      simp only [mul_assoc]
    change Additive.ofMul ((φ.comp p₁.ker.subtype).codRestrict p₂.ker hφ_ker
      (sectionFactor s₁ hs₁ g₁ g₂)) = _
    rw [hfac, ofMul_mul, ofMul_mul, ofMul_mul, ofMul_inv]; abel
  have hval := DFunLike.congr_fun hchain z.val
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    AddMonoidHom.add_apply, LinearMap.mem_ker.mp z.property, map_zero, add_zero] at hval
  change ((Additive.toMul (φKer (hp₁.sectionChainMap s₁ hs₁ z.val)) : ↥p₂.ker) : E₂) = _
  rw [hval]

end FullNaturality
end MonoidHom.IsCentralExtension

/-! ## 2. Universe-Polymorphic Hopf's Formula and Unconditional Stem Transgression -/

namespace MonoidHom.IsCentralExtension
section CommutatorImage
variable {G : Type u} [Group G] {E : Type v} [Group E] {p : E →* G}

/-- For **every** central extension $p \colon E \to G$ of an arbitrary group $G$, every element in
the image of `hp.schurTransgression` lies in the derived subgroup $[E, E]$. -/
theorem coe_schurTransgression_mem_commutator (hp : p.IsCentralExtension)
    (x : Multiplicative (Group.SchurMultiplier G)) :
    (hp.schurTransgression x : E) ∈ commutator E := by
  obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) :=
    Multiplicative.toAdd.injective (by simpa using hz.symm)
  let s : G → E := Function.surjInv hp.surjective
  have hs : ∀ g, p (s g) = g := Function.surjInv_eq hp.surjective
  rw [hx, hp.schurTransgression_ofAdd_mk hs z]
  let : CommGroup ↥p.ker := kerCommGroup hp
  let abKer : Additive ↥p.ker →+ Additive (Group.Abelianization E) :=
    ((Group.Abelianization.of (G := E)).comp p.ker.subtype).toAdditive
  let ψ_s : (G →₀ ℤ) →+ Additive (Group.Abelianization E) :=
    Finsupp.liftAddHom fun g ↦
      zmultiplesHom (Additive (Group.Abelianization E))
        (Additive.ofMul (Group.Abelianization.of (s g)))
  have hψ_single (g : G) : ψ_s (Finsupp.single g 1) =
    Additive.ofMul (Group.Abelianization.of (s g)) := by
    simp [ψ_s]
  have hcomp : abKer.comp (hp.sectionChainMap s hs) = ψ_s.comp (Group.barD₂ G).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
    change abKer (hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) 1)) =
      ψ_s (Group.barD₂ G (Finsupp.single (g₁, g₂) 1))
    rw [sectionChainMap_single_one, Group.barD₂_single, map_add, map_sub,
      hψ_single, hψ_single, hψ_single]
    change Additive.ofMul (Group.Abelianization.of (sectionFactor s hs g₁ g₂ : E)) = _
    rw [coe_sectionFactor, map_mul (Group.Abelianization.of (G := E)),
      map_mul (Group.Abelianization.of (G := E)), map_inv (Group.Abelianization.of (G := E)),
      ofMul_mul, ofMul_mul, ofMul_inv]
    abel
  have h0 := DFunLike.congr_fun hcomp z.val
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearMap.mem_ker.mp z.property, map_zero] at h0
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  exact Additive.ofMul.injective h0

/-- For every central extension $p \colon E \to G$, `(hp.schurTransgression x : E)` lies in
$\ker(p) \cap [E, E]$. -/
theorem coe_schurTransgression_mem_ker_inf_commutator (hp : p.IsCentralExtension)
    (x : Multiplicative (Group.SchurMultiplier G)) :
    (hp.schurTransgression x : E) ∈ p.ker ⊓ commutator E :=
  ⟨(hp.schurTransgression x).property, hp.coe_schurTransgression_mem_commutator x⟩

end CommutatorImage
end MonoidHom.IsCentralExtension

section FreeModuleSplitting
attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- For **every** group $G : \mathrm{Type}\ u$, $\mathrm{im}(\partial_2) \le C_1(G)$ is free
over $\mathbb{Z}$ (hence projective), so $\partial_2 \colon C_2(G) \to \mathrm{im}(\partial_2)$
admits a normalized splitting $\sigma([1]) = [1 \mid 1]$ and retraction
$\Pi \colon C_2(G) \to M(G)$. -/
private theorem exists_barD₂_range_splitting_retraction (G : Type u) [Group G] :
    ∃ (σ : ↥(LinearMap.range (Group.barD₂ G)) →ₗ[ℤ] (G × G →₀ ℤ))
      (πRetr : (G × G →₀ ℤ) →ₗ[ℤ] Group.SchurMultiplier G)
      (hmem : ∀ w : G × G →₀ ℤ,
        w - σ ((Group.barD₂ G).rangeRestrict w) ∈ LinearMap.ker (Group.barD₂ G)),
      (∀ y : ↥(LinearMap.range (Group.barD₂ G)), Group.barD₂ G (σ y) = y.val) ∧
      σ ⟨Finsupp.single 1 1, LinearMap.mem_range.mpr ⟨Finsupp.single (1, 1) 1, by simp⟩⟩ =
        Finsupp.single (1, 1) 1 ∧
      (∀ w, πRetr w =
        Group.SchurMultiplier.mk ⟨w - σ ((Group.barD₂ G).rangeRestrict w), hmem w⟩) ∧
      (∀ z : ↥(LinearMap.ker (Group.barD₂ G)), πRetr z.val = Group.SchurMultiplier.mk z) ∧
      (∀ y, πRetr (Group.barD₃ G y) = 0) ∧
      πRetr (Finsupp.single (1, 1) 1) = 0 := by
  classical
  have hfree : Module.Free ℤ ↥(LinearMap.range (Group.barD₂ G)) :=
    Submodule.free_of_isPrincipalIdealRing (LinearMap.range (Group.barD₂ G))
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property (Group.barD₂ G).rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict (Group.barD₂ G))
  have hbar_σ₀ (y : ↥(LinearMap.range (Group.barD₂ G))) : Group.barD₂ G (σ₀ y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hσ₀ y)
  let e₁ : ↥(LinearMap.range (Group.barD₂ G)) :=
    ⟨Finsupp.single 1 1, LinearMap.mem_range.mpr ⟨Finsupp.single (1, 1) 1, by simp⟩⟩
  let u₁ : G × G →₀ ℤ := Finsupp.single (1, 1) 1 - σ₀ e₁
  have hu₁_ker : Group.barD₂ G u₁ = 0 := by simp [u₁, hbar_σ₀ e₁, e₁]
  let φ₁ : ↥(LinearMap.range (Group.barD₂ G)) →ₗ[ℤ] (G × G →₀ ℤ) :=
    (LinearMap.toSpanSingleton ℤ (G × G →₀ ℤ) u₁).comp
      ((FunLike.evalLinearMap ℤ (G →₀ ℤ) (1 : G)).comp (LinearMap.range (Group.barD₂ G)).subtype)
  let σ : ↥(LinearMap.range (Group.barD₂ G)) →ₗ[ℤ] (G × G →₀ ℤ) := σ₀ + φ₁
  have hbar_σ (y : ↥(LinearMap.range (Group.barD₂ G))) : Group.barD₂ G (σ y) = y.val := by
    simp [σ, φ₁, hbar_σ₀ y, hu₁_ker]
  have hσ_one : σ e₁ = Finsupp.single (1, 1) 1 := by
    change σ₀ e₁ + (Finsupp.single (1 : G) (1 : ℤ) 1) • u₁ = Finsupp.single (1, 1) 1; simp [u₁]
  let dRange := (Group.barD₂ G).rangeRestrict
  have hmem (w : G × G →₀ ℤ) : w - σ (dRange w) ∈ LinearMap.ker (Group.barD₂ G) := by
    rw [LinearMap.mem_ker, map_sub, hbar_σ]; exact sub_self _
  let πRetr : (G × G →₀ ℤ) →ₗ[ℤ] Group.SchurMultiplier G :=
    Group.SchurMultiplier.mk.comp
      ((LinearMap.id - σ.comp dRange).codRestrict (LinearMap.ker (Group.barD₂ G)) hmem)
  refine ⟨σ, πRetr, hmem, hbar_σ, hσ_one, fun _ ↦ rfl, fun z ↦ ?_, fun y ↦ ?_, ?_⟩
  · change Group.SchurMultiplier.mk ⟨z.val - σ (dRange z.val), hmem z.val⟩ = _
    congr 1; apply Subtype.ext
    have hz0 : dRange z.val = 0 := Subtype.ext (LinearMap.mem_ker.mp z.property)
    change z.val - σ (dRange z.val) = z.val; rw [hz0, map_zero, sub_zero]
  · refine Group.SchurMultiplier.mk_eq_zero_iff.mpr ?_
    have hy0 : dRange (Group.barD₃ G y) = 0 := Subtype.ext (Group.barD₂_barD₃ y)
    change Group.barD₃ G y - σ (dRange (Group.barD₃ G y)) ∈ LinearMap.range (Group.barD₃ G)
    rw [hy0, map_zero, sub_zero]; exact ⟨y, rfl⟩
  · refine Group.SchurMultiplier.mk_eq_zero_iff.mpr ?_
    have heq : dRange (Finsupp.single (1, 1) 1) = e₁ := by apply Subtype.ext; simp [dRange, e₁]
    change Finsupp.single ((1 : G), (1 : G)) 1 - σ (dRange (Finsupp.single (1, 1) 1)) ∈ _
    rw [heq, hσ_one, sub_self]; exact zero_mem _

/-- Every group $G : \mathrm{Type}\ u$ admits a central extension $p_{\mathrm{hom}} \colon
E_{\mathrm{hom}} \to G$ in $\mathrm{Type}\ u$ whose `schurTransgression` is injective. -/
private theorem exists_centralExtension_injective_schurTransgression (G : Type u) [Group G] :
    ∃ (E : Type u) (_ : Group E) (p : E →* G) (hp : p.IsCentralExtension),
      Function.Injective hp.schurTransgression := by
  obtain ⟨_, πRetr, _, _, _, _, hretr_cycle, hretr_barD₃, hretr_one_one⟩ :=
    exists_barD₂_range_splitting_retraction G
  let M : Type u := Multiplicative (Group.SchurMultiplier G)
  let α₀ : TauCeti.FactorSet G M :=
    { toFun p := Multiplicative.ofAdd (πRetr (Finsupp.single p 1))
      isMulCocycle₂' g h j := by
        rw [TauCeti.trivialMulDistribMulAction_smul]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        have h0 := hretr_barD₃ (Finsupp.single (g, h, j) 1)
        rw [Group.barD₃_single, map_sub, map_add, map_sub] at h0
        have heq : πRetr (Finsupp.single (g * h, j) 1) + πRetr (Finsupp.single (g, h) 1) -
            (πRetr (Finsupp.single (h, j) 1) + πRetr (Finsupp.single (g, h * j) 1)) =
            -(πRetr (Finsupp.single (h, j) 1) - πRetr (Finsupp.single (g * h, j) 1) +
              πRetr (Finsupp.single (g, h * j) 1) - πRetr (Finsupp.single (g, h) 1)) := by abel
        exact sub_eq_zero.mp (by rw [heq, h0, neg_zero])
      map_one_one' := by
        change Multiplicative.ofAdd (πRetr (Finsupp.single (1, 1) 1)) = 1
        rw [hretr_one_one, ofAdd_zero] }
  let pHom : α₀.Extension →* G := TauCeti.FactorSet.rightHom α₀
  have hpHom : pHom.IsCentralExtension :=
    ⟨TauCeti.FactorSet.rightHom_surjective α₀, by
      rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]
      exact α₀.range_inl_le_center_iff.mpr TauCeti.trivialMulDistribMulAction_smul⟩
  let s₀ : G → α₀.Extension := fun g ↦ α₀.canonicalSection g
  have hs₀ : ∀ g, pHom (s₀ g) = g := fun g ↦ by simp [pHom, s₀]
  have hτ_hom (x : M) : (hpHom.schurTransgression x : α₀.Extension) =
      TauCeti.FactorSet.inl α₀ x := by
    obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
    have hx : x = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) :=
      Multiplicative.toAdd.injective (by simpa using hz.symm)
    rw [hx, hpHom.schurTransgression_ofAdd_mk hs₀ z]
    let : CommGroup ↥pHom.ker := MonoidHom.IsCentralExtension.kerCommGroup hpHom
    let inlMul : M →* ↥pHom.ker :=
      (TauCeti.FactorSet.inl α₀).codRestrict pHom.ker fun m ↦ by
        rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]; exact ⟨m, rfl⟩
    let inlAdd : Group.SchurMultiplier G →+ Additive ↥pHom.ker :=
      { toFun a := Additive.ofMul (inlMul (Multiplicative.ofAdd a))
        map_zero' := by change Additive.ofMul (inlMul 1) = 0; rw [map_one, ofMul_one]
        map_add' a b := by
          change Additive.ofMul (inlMul (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) = _
          rw [map_mul, ofMul_mul] }
    have hchain : hpHom.sectionChainMap s₀ hs₀ = inlAdd.comp πRetr.toAddMonoidHom := by
      refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
      change hpHom.sectionChainMap s₀ hs₀ (Finsupp.single (g₁, g₂) 1) =
        inlAdd (πRetr (Finsupp.single (g₁, g₂) 1))
      rw [MonoidHom.IsCentralExtension.sectionChainMap_single_one]
      apply Additive.toMul.injective; apply Subtype.ext
      rw [toMul_ofMul, MonoidHom.IsCentralExtension.coe_sectionFactor]
      have hsec := congrArg (· * (α₀.canonicalSection (g₁ * g₂))⁻¹) (α₀.canonicalSection_mul g₁ g₂)
      rwa [mul_inv_cancel_right] at hsec
    rw [DFunLike.congr_fun hchain z.val]
    change ((Additive.toMul (inlAdd (πRetr z.val)) : ↥pHom.ker) : α₀.Extension) = _
    rw [hretr_cycle z]; rfl
  refine ⟨α₀.Extension, inferInstance, pHom, hpHom, fun x₁ x₂ h12 ↦
    TauCeti.FactorSet.inl_injective α₀ ?_⟩
  rw [← hτ_hom x₁, ← hτ_hom x₂, h12]

/-- **Universal central-extension image theorem**: for **every** central extension
$p \colon E \to G$ of an arbitrary group $G$, the image of `hp.schurTransgression` in $E$ equals
$\ker(p) \cap [E, E]$ unconditionally (with no perfectness assumption on $G$). -/
theorem MonoidHom.IsCentralExtension.range_schurTransgression_map_subtype
    {G : Type u} [Group G] {E : Type v} [Group E] {p : E →* G} (hp : p.IsCentralExtension) :
    hp.schurTransgression.range.map p.ker.subtype = p.ker ⊓ commutator E := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨k, ⟨x, rfl⟩, rfl⟩; exact hp.coe_schurTransgression_mem_ker_inf_commutator x
  · obtain ⟨σ, πRetr, _, _, hσ_one, hretr_apply, _, _, _⟩ :=
      exists_barD₂_range_splitting_retraction G
    let : CommGroup ↥p.ker := MonoidHom.IsCentralExtension.kerCommGroup hp
    let Q := Additive ↥p.ker ⧸
      (hp.schurTransgression.range.toAddSubgroup : AddSubgroup (Additive ↥p.ker))
    let qHom : Additive ↥p.ker →+ Q :=
      QuotientAddGroup.mk' (hp.schurTransgression.range.toAddSubgroup)
    let s : G → E := fun g ↦ if g = 1 then 1 else Function.surjInv hp.surjective g
    have hs1 : s 1 = 1 := by simp [s]
    have hs (g : G) : p (s g) = g := by
      by_cases hg : g = 1 <;> simp [s, hg, Function.surjInv_eq hp.surjective]
    intro y ⟨hy_ker, hy_comm⟩
    suffices hq0 : qHom (Additive.ofMul (⟨y, hy_ker⟩ : ↥p.ker)) = 0 by
      obtain ⟨x, hx⟩ : (⟨y, hy_ker⟩ : ↥p.ker) ∈ hp.schurTransgression.range :=
        (QuotientAddGroup.eq_zero_iff _).mp hq0
      exact ⟨⟨y, hy_ker⟩, ⟨x, hx⟩, rfl⟩
    refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
    let f₀ : CharacterModule ↥(LinearMap.range (Group.barD₂ G)) :=
      (χ.comp qHom).comp ((hp.sectionChainMap s hs).comp σ.toAddMonoidHom)
    obtain ⟨fExt, hfExt⟩ :=
      CharacterModule.dual_surjective_of_injective (LinearMap.range (Group.barD₂ G)).subtype
        (Submodule.injective_subtype _) f₀
    have hfExt_apply (r : ↥(LinearMap.range (Group.barD₂ G))) :
        fExt r.val = χ (qHom (hp.sectionChainMap s hs (σ r))) := DFunLike.congr_fun hfExt r
    have hfExt_one : fExt (Finsupp.single 1 1) = 0 := by
      have he₁ : Finsupp.single (1 : G) (1 : ℤ) ∈ LinearMap.range (Group.barD₂ G) :=
        LinearMap.mem_range.mpr ⟨Finsupp.single (1, 1) 1, by simp⟩
      change fExt (⟨Finsupp.single 1 1, he₁⟩ : ↥(LinearMap.range (Group.barD₂ G))).val = 0
      rw [hfExt_apply]; simp [hσ_one, hp.sectionChainMap_single_one_left hs hs1]
    let ψFun : E → AddCircle (1 : ℚ) := fun x ↦
      χ (qHom (Additive.ofMul (⟨x * (s (p x))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩ : ↥p.ker))) +
        fExt (Finsupp.single (p x) 1)
    have hψ_mul (x₁ x₂ : E) : ψFun (x₁ * x₂) = ψFun x₁ + ψFun x₂ := by
      let g₁ := p x₁; let g₂ := p x₂
      let k₁ : ↥p.ker := ⟨x₁ * (s g₁)⁻¹, by simp [g₁, MonoidHom.mem_ker, hs]⟩
      let k₂ : ↥p.ker := ⟨x₂ * (s g₂)⁻¹, by simp [g₂, MonoidHom.mem_ker, hs]⟩
      have hk12 : (⟨x₁ * x₂ * (s (p (x₁ * x₂)))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩ : ↥p.ker) =
          k₁ * k₂ * MonoidHom.IsCentralExtension.sectionFactor s hs g₁ g₂ := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, MonoidHom.IsCentralExtension.coe_sectionFactor, map_mul]
        change x₁ * x₂ * (s (g₁ * g₂))⁻¹ = (k₁ : E) * (k₂ : E) * (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹)
        have hx₁ : x₁ = (k₁ : E) * s g₁ := (inv_mul_cancel_right x₁ (s g₁)).symm
        have hx₂ : x₂ = (k₂ : E) * s g₂ := (inv_mul_cancel_right x₂ (s g₂)).symm
        have hcomm : s g₁ * (k₂ : E) = (k₂ : E) * s g₁ :=
          Subgroup.mem_center_iff.mp (hp.ker_le_center k₂.property) (s g₁)
        calc x₁ * x₂ * (s (g₁ * g₂))⁻¹
            = ((k₁ : E) * s g₁) * ((k₂ : E) * s g₂) * (s (g₁ * g₂))⁻¹ := by rw [hx₁, hx₂]
          _ = (k₁ : E) * (s g₁ * (k₂ : E)) * (s g₂ * (s (g₁ * g₂))⁻¹) := by
                simp only [mul_assoc]
          _ = (k₁ : E) * ((k₂ : E) * s g₁) * (s g₂ * (s (g₁ * g₂))⁻¹) := by rw [hcomm]
          _ = (k₁ : E) * (k₂ : E) * (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) := by
                simp only [mul_assoc]
      let d₁₂ := (Group.barD₂ G).rangeRestrict (Finsupp.single (g₁, g₂) 1)
      have hsec_eq : qHom (Additive.ofMul (MonoidHom.IsCentralExtension.sectionFactor s hs g₁ g₂)) =
          qHom (hp.sectionChainMap s hs (σ d₁₂)) := by
        have hdiff : hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) 1) -
            hp.sectionChainMap s hs (σ d₁₂) = Additive.ofMul (hp.schurTransgression
              (Multiplicative.ofAdd (πRetr (Finsupp.single (g₁, g₂) 1)))) := by
          rw [hretr_apply, hp.schurTransgression_ofAdd_mk hs, ofMul_toMul, map_sub]
        have hq_diff : qHom (hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) 1) -
            hp.sectionChainMap s hs (σ d₁₂)) = 0 := by
          rw [hdiff]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
        rw [← hp.sectionChainMap_single_one s hs g₁ g₂]
        exact sub_eq_zero.mp (by rw [← map_sub, hq_diff])
      have hfExt_d2 : χ (qHom (hp.sectionChainMap s hs (σ d₁₂))) =
          fExt (Finsupp.single g₂ 1) - fExt (Finsupp.single (g₁ * g₂) 1) +
            fExt (Finsupp.single g₁ 1) := by
        rw [← hfExt_apply d₁₂]; change fExt (Group.barD₂ G (Finsupp.single (g₁, g₂) 1)) = _
        rw [Group.barD₂_single, map_add, map_sub]
      change χ (qHom (Additive.ofMul ⟨x₁ * x₂ * (s (p (x₁ * x₂)))⁻¹, _⟩)) +
          fExt (Finsupp.single (p (x₁ * x₂)) 1) =
        (χ (qHom (Additive.ofMul k₁)) + fExt (Finsupp.single g₁ 1)) +
          (χ (qHom (Additive.ofMul k₂)) + fExt (Finsupp.single g₂ 1))
      rw [hk12, ofMul_mul, ofMul_mul, map_add, map_add, map_add, map_add, hsec_eq, hfExt_d2,
        show p (x₁ * x₂) = g₁ * g₂ from map_mul p x₁ x₂]
      abel
    let ψHom : E →* Multiplicative (AddCircle (1 : ℚ)) :=
      { toFun x := Multiplicative.ofAdd (ψFun x)
        map_one' := by
          have hk1 : (⟨(1 : E) * (s (p 1))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩ : ↥p.ker) = 1 :=
            Subtype.ext (by simp [hs1])
          change Multiplicative.ofAdd
            (χ (qHom (Additive.ofMul _)) + fExt (Finsupp.single (p 1) 1)) = 1
          rw [hk1, ofMul_one, map_zero, map_zero, map_one, hfExt_one, add_zero, ofAdd_zero]
        map_mul' x₁ x₂ := by rw [hψ_mul, ofAdd_add] }
    have hcomm_ker : commutator E ≤ ψHom.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    have hy0 : ψFun y = 0 := Multiplicative.ofAdd.injective (hcomm_ker hy_comm)
    have hpy : p y = 1 := hy_ker
    have hy_eval : ψFun y = χ (qHom (Additive.ofMul (⟨y, hy_ker⟩ : ↥p.ker))) := by
      have hk_eq : (⟨y * (s (p y))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩ : ↥p.ker) =
          ⟨y, hy_ker⟩ := Subtype.ext (by simp [hpy, hs1])
      change χ (qHom (Additive.ofMul _)) + fExt (Finsupp.single (p y) 1) = _
      rw [hk_eq, hpy, hfExt_one, add_zero]
    exact hy_eval.symm.trans hy0

end FreeModuleSplitting

namespace Group.SchurMultiplier
section HopfFormula
variable {α : Type v} {G : Type u} [Group G]

/-- Auxiliary central extension
$E_0 = \mathrm{FreeGroup}(\alpha) / [\mathrm{FreeGroup}(\alpha), R]$ associated to a presentation
$\pi \colon \mathrm{FreeGroup}(\alpha) \to^* G$ with $R = \ker(\pi)$. -/
private abbrev PresentationCentralExt (π : FreeGroup α →* G) : Type v :=
  FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆

private instance instNormalMutualCommutatorFree (π : FreeGroup α →* G) :
    (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆).Normal :=
  Subgroup.commutator_normal ⊤ π.ker

private noncomputable def presentationCentralProj (π : FreeGroup α →* G) :
    PresentationCentralExt π →* G :=
  QuotientGroup.lift (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) π fun _ hx ↦
    Subgroup.commutator_le_right ⊤ π.ker hx

private theorem isCentralExtension_presentationCentralProj {π : FreeGroup α →* G}
    (hp : Function.Surjective π) : (presentationCentralProj π).IsCentralExtension where
  surjective := fun g ↦ by obtain ⟨f, rfl⟩ := hp g; exact ⟨QuotientGroup.mk f, rfl⟩
  ker_le_center := fun q hq ↦ by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    refine Subgroup.mem_center_iff.mpr fun u ↦ ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective u
    exact QuotientGroup.commute_mk_iff.mpr (Subgroup.commutator_mem_commutator (mem_top f) hq)

private theorem exists_presentationCentralExt_lift {E : Type w} [Group E]
    (π : FreeGroup α →* G) {p : E →* G} (hp : p.IsCentralExtension) :
    ∃ φ : PresentationCentralExt π →* E, p.comp φ = presentationCentralProj π := by
  classical
  let ψ : FreeGroup α →* E :=
    FreeGroup.lift fun i ↦ Function.surjInv hp.surjective (π (FreeGroup.of i))
  have hψ : p.comp ψ = π :=
    FreeGroup.ext_hom _ _ fun i ↦ by simp [ψ, Function.surjInv_eq hp.surjective]
  have hker : ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆ ≤ ψ.ker := by
    have h := MonoidHom.commutator_top_ker_comp_le_ker hp.ker_le_center ψ; rwa [hψ] at h
  refine ⟨QuotientGroup.lift _ ψ hker, QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun f ↦ ?_)⟩
  exact DFunLike.congr_fun hψ f

private noncomputable def hopfQuotientMulEquivKerInfCommutator (π : FreeGroup α →* G) :
    (↥(π.ker ⊓ commutator (FreeGroup α)) ⧸
        ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆.subgroupOf (π.ker ⊓ commutator (FreeGroup α))) ≃*
      ↥((presentationCentralProj π).ker ⊓ commutator (PresentationCentralExt π)) := by
  let N := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆
  have hmap (x : ↥(π.ker ⊓ commutator (FreeGroup α))) :
      (QuotientGroup.mk' N) x.val ∈
        (presentationCentralProj π).ker ⊓ commutator (PresentationCentralExt π) := by
    refine ⟨x.property.1, ?_⟩
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
    exact ⟨x.val, x.property.2, rfl⟩
  let toTarget :=
    ((QuotientGroup.mk' N).comp (π.ker ⊓ commutator (FreeGroup α)).subtype).codRestrict _ hmap
  have hker : toTarget.ker = N.subgroupOf (π.ker ⊓ commutator (FreeGroup α)) := by
    ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact QuotientGroup.eq_one_iff x.val
  have hsurj : Function.Surjective toTarget := by
    rintro ⟨y, hy_ker, hy_comm⟩
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)] at hy_comm
    obtain ⟨c, hc_comm, rfl⟩ := hy_comm
    exact ⟨⟨c, hy_ker, hc_comm⟩, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective toTarget hsurj)

private noncomputable def presentationCentralProjTransgressionMulEquiv
    (π : FreeGroup α →* G) (hp : Function.Surjective π) :
    Multiplicative (SchurMultiplier G) ≃*
      ↥((presentationCentralProj π).ker ⊓ commutator (PresentationCentralExt π)) := by
  let hp₀ := isCentralExtension_presentationCentralProj hp
  let fHom := ((presentationCentralProj π).ker.subtype.comp hp₀.schurTransgression).codRestrict _
    fun x ↦ hp₀.coe_schurTransgression_mem_ker_inf_commutator x
  have hinj : Function.Injective fHom := by
    obtain ⟨_, _, _, hpHom, hinj_hom⟩ := exists_centralExtension_injective_schurTransgression G
    obtain ⟨φ, hφ⟩ := exists_presentationCentralExt_lift π hpHom
    intro x₁ x₂ h12
    apply hinj_hom; apply Subtype.ext
    rw [← hp₀.map_schurTransgression hpHom hφ x₁, ← hp₀.map_schurTransgression hpHom hφ x₂]
    exact congrArg (fun u ↦ φ u.val) h12
  have hsurj : Function.Surjective fHom := by
    rintro ⟨y, hy⟩
    rw [← hp₀.range_schurTransgression_map_subtype] at hy
    obtain ⟨k, ⟨x, rfl⟩, rfl⟩ := hy; exact ⟨x, rfl⟩
  exact MulEquiv.ofBijective fHom ⟨hinj, hsurj⟩

/-- **Universe-polymorphic Hopf's formula** for `Group.SchurMultiplier G`: for any group
$G : \mathrm{Type}\ u$ and any free presentation $\pi \colon \mathrm{FreeGroup}(\alpha) \to^* G$
($\alpha : \mathrm{Type}\ v$), $M(G)$ is canonically additively isomorphic to
$\mathrm{Additive}((R \cap [F, F]) / [F, R])$ where $R = \ker(\pi)$. -/
noncomputable def hopfFreeAddEquiv (π : FreeGroup α →* G) (hp : Function.Surjective π) :
    SchurMultiplier G ≃+
      Additive (↥(π.ker ⊓ commutator (FreeGroup α)) ⧸
        ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆.subgroupOf (π.ker ⊓ commutator (FreeGroup α))) :=
  ((presentationCentralProjTransgressionMulEquiv π hp).trans
    (hopfQuotientMulEquivKerInfCommutator π).symm).toAdditive

private theorem quotientMk_eq_schurTransgression_iff_hopfFreeAddEquiv_eq
    {π : FreeGroup α →* G} (hp : Function.Surjective π) (x : SchurMultiplier G)
    (r : ↥(π.ker ⊓ commutator (FreeGroup α))) :
    Additive.ofMul (QuotientGroup.mk r) = hopfFreeAddEquiv π hp x ↔
      (QuotientGroup.mk r.val : PresentationCentralExt π) =
        ((isCentralExtension_presentationCentralProj hp).schurTransgression
          (Multiplicative.ofAdd x) : PresentationCentralExt π) := by
  have heq : hopfFreeAddEquiv π hp x =
      Additive.ofMul ((hopfQuotientMulEquivKerInfCommutator π).symm
        (presentationCentralProjTransgressionMulEquiv π hp (Multiplicative.ofAdd x))) := rfl
  rw [heq, Additive.ofMul.injective.eq_iff, ← MulEquiv.apply_eq_iff_eq
    (hopfQuotientMulEquivKerInfCommutator π), MulEquiv.apply_symm_apply, Subtype.ext_iff]
  rfl

/-- **Naturality of `Group.SchurMultiplier.hopfFreeAddEquiv`** along presentation lifts
$\pi_2 \circ \tilde{\psi} = \psi \circ \pi_1$. -/
theorem hopfFreeAddEquiv_naturality {α₁ : Type v₁} {α₂ : Type v₂}
    {G₁ : Type u₁} [Group G₁] {G₂ : Type u₂} [Group G₂]
    {π₁ : FreeGroup α₁ →* G₁} (hp₁ : Function.Surjective π₁)
    {π₂ : FreeGroup α₂ →* G₂} (hp₂ : Function.Surjective π₂)
    {ψ : G₁ →* G₂} (ψt : FreeGroup α₁ →* FreeGroup α₂) (hcomm : π₂.comp ψt = ψ.comp π₁)
    (x : SchurMultiplier G₁) :
    hopfFreeAddEquiv π₂ hp₂ (map ψ x) =
      groupHomology.hopfQuotientMap ψt hcomm (hopfFreeAddEquiv π₁ hp₁ x) := by
  obtain ⟨q, hq⟩ : ∃ r : ↥(π₁.ker ⊓ commutator (FreeGroup α₁)),
      Additive.ofMul (QuotientGroup.mk r) = hopfFreeAddEquiv π₁ hp₁ x :=
    ⟨Quotient.out (hopfFreeAddEquiv π₁ hp₁ x).toMul, by simp [QuotientGroup.mk]⟩
  rw [← hq, groupHomology.hopfQuotientMap_mk]; symm
  rw [quotientMk_eq_schurTransgression_iff_hopfFreeAddEquiv_eq hp₂ (map ψ x)]
  have hq_τ := (quotientMk_eq_schurTransgression_iff_hopfFreeAddEquiv_eq hp₁ x q).mp hq
  let N₁ := ⁅(⊤ : Subgroup (FreeGroup α₁)), π₁.ker⁆
  let N₂ := ⁅(⊤ : Subgroup (FreeGroup α₂)), π₂.ker⁆
  have hle : π₁.ker ≤ π₂.ker.comap ψt := fun w hw ↦ Subgroup.mem_comap.mpr <|
    MonoidHom.mem_ker.mpr <| (DFunLike.congr_fun hcomm w).trans ((congrArg ψ hw).trans (map_one ψ))
  let φExt : PresentationCentralExt π₁ →* PresentationCentralExt π₂ :=
    QuotientGroup.lift N₁ ((QuotientGroup.mk' N₂).comp ψt) fun w hw ↦
      (QuotientGroup.eq_one_iff _).mpr
        (groupHomology.map_mutualCommutator_le_of_le_comap ψt hle w hw)
  have hφExt_comm : (presentationCentralProj π₂).comp φExt = ψ.comp (presentationCentralProj π₁) :=
    QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun f ↦ DFunLike.congr_fun hcomm f)
  have hnat := (isCentralExtension_presentationCentralProj hp₁).map_schurTransgression_of_comp_eq
    (isCentralExtension_presentationCentralProj hp₂) hφExt_comm (Multiplicative.ofAdd x)
  rw [toAdd_ofAdd] at hnat
  calc (QuotientGroup.mk (ψt q.val) : PresentationCentralExt π₂)
      = φExt (QuotientGroup.mk q.val) := rfl
    _ = φExt ((isCentralExtension_presentationCentralProj hp₁).schurTransgression
          (Multiplicative.ofAdd x)) := by rw [hq_τ]
    _ = _ := hnat

end HopfFormula
end Group.SchurMultiplier

namespace MonoidHom.IsStemExtension
section UnconditionalStem
variable {G : Type u} [Group G] {E : Type v} [Group E] {p : E →* G}

/-- **Unconditional stem-extension transgression surjectivity**: for **every** stem central
extension $p \colon E \to G$ of an arbitrary group $G$ (without `[Group.IsPerfect G]`), the
canonical Schur transgression $\tau_E \colon M(G) \to \ker(p)$ is surjective. -/
theorem surjective_schurTransgression' (hp : p.IsStemExtension) :
    Function.Surjective hp.toIsCentralExtension.schurTransgression := by
  intro y
  have hy_mem : (y : E) ∈ p.ker ⊓ commutator E := ⟨y.property, hp.ker_le_commutator y.property⟩
  rw [← hp.toIsCentralExtension.range_schurTransgression_map_subtype] at hy_mem
  obtain ⟨k, ⟨x, rfl⟩, hk_eq⟩ := hy_mem
  exact ⟨x, Subtype.ext hk_eq⟩

/-- **Unconditional stem kernel cardinality bound**: for **every** stem central extension
$p \colon E \to G$ of an arbitrary group $G$ (without `[Group.IsPerfect G]`),
$|\ker(p)| \mid |M(G)|$. -/
theorem card_ker_dvd_card_schurMultiplier' (hp : p.IsStemExtension) :
    Nat.card ↥p.ker ∣ Nat.card (Group.SchurMultiplier G) := by
  let τ := hp.toIsCentralExtension.schurTransgression
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective τ
      hp.surjective_schurTransgression').toEquiv,
    ← Nat.card_congr (Multiplicative.toAdd (α := Group.SchurMultiplier G))]
  exact τ.ker.card_quotient_dvd_card

/-- The kernel of any stem central extension of a finite group $G$ (without `[Group.IsPerfect G]`)
is finite. -/
theorem finite_ker' [Finite G] (hp : p.IsStemExtension) : Finite ↥p.ker :=
  Finite.of_surjective _ hp.surjective_schurTransgression'

/-- The total group $E$ of any stem central extension of a finite group $G$ (without
`[Group.IsPerfect G]`) is finite. -/
theorem finite' [Finite G] (hp : p.IsStemExtension) : Finite E := by
  have : Finite ↥p.ker := hp.finite_ker'
  have hr : Finite ↥p.range := by
    rw [MonoidHom.range_eq_top_of_surjective p hp.surjective]
    exact Finite.of_equiv G Subgroup.topEquiv.symm.toEquiv
  exact p.finite_iff_finite_ker_range.mpr ⟨inferInstance, hr⟩

end UnconditionalStem
end MonoidHom.IsStemExtension

/-! ## 3. Capable Groups, the Beyl–Tappe Epicenter, and Ganea's Five-Term Sequence -/

/-- Two isomorphic groups in the same universe are simultaneously capable. -/
theorem MulEquiv.isCapable_iff {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCapable G ↔ Group.IsCapable H :=
  Group.isCapable_congr e

/-- Any subgroup $Z \le Z(G)$ contained in the center of $G$ carries a canonical `CommGroup`
structure. -/
@[expose, instance_reducible]
def Subgroup.commGroupOfLeCenter {G : Type u} [Group G] {Z : Subgroup G} (hZ : Z ≤ center G) :
    CommGroup ↥Z :=
  { (inferInstance : Group ↥Z) with
    mul_comm := fun a b ↦ Subtype.ext (mem_center_iff.mp (hZ b.property) a.val) }

namespace Group
section Epicenter
variable (G : Type u) [Group G]

/-- Unfolded characterization of `Group.IsCapable G`. -/
theorem isCapable_def :
    IsCapable G ↔ ∃ (H : Type u) (_ : Group H), Nonempty (H ⧸ center H ≃* G) :=
  isCapable_iff G

private abbrev CanonicalCentralExt : Type u :=
  SchurMultiplier.PresentationCentralExt (FreeGroup.prod : FreeGroup G →* G)

private noncomputable def canonicalCentralProj : CanonicalCentralExt G →* G :=
  SchurMultiplier.presentationCentralProj (FreeGroup.prod : FreeGroup G →* G)

private theorem isCentralExtension_canonicalCentralProj :
    (canonicalCentralProj G).IsCentralExtension :=
  SchurMultiplier.isCentralExtension_presentationCentralProj FreeGroup.prod_surjective

variable {G} in
private theorem map_mem_center_of_comp_eq {E₁ : Type v₁} [Group E₁] {E₂ : Type v₂} [Group E₂]
    {p₁ : E₁ →* G} {p₂ : E₂ →* G} (hp₁ : p₁.IsCentralExtension) (hp₂ : p₂.IsCentralExtension)
    {φ : E₁ →* E₂} (hcomm : p₂.comp φ = p₁) {z : E₁} (hz : z ∈ center E₁) :
    φ z ∈ center E₂ := by
  refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
  obtain ⟨u, hu⟩ := hp₁.surjective (p₂ y)
  have hk : y * (φ u)⁻¹ ∈ center E₂ := hp₂.ker_le_center (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply p₂ φ u, hcomm, hu,
      mul_inv_cancel])
  have hcomm_u : φ u * φ z = φ z * φ u := by
    rw [← map_mul, Subgroup.mem_center_iff.mp hz u, map_mul]
  rw [← inv_mul_cancel_right y (φ u), mul_assoc _ (φ u), hcomm_u, ← mul_assoc,
    ← Subgroup.mem_center_iff.mp hk (φ z), mul_assoc]

/-- **Beyl–Tappe epicenter** $Z^*(G)$ of a group $G : \mathrm{Type}\ u$: the intersection of
$p(Z(E))$ over all central extensions $(E, p)$ of $G$ in $\mathrm{Type}\ u$. -/
def epicenter : Subgroup G :=
  ⨅ (E : Type u) (_ : Group E) (p : E →* G) (_ : p.IsCentralExtension), (center E).map p

/-- Defining expression for `Group.epicenter`. -/
theorem epicenter_def :
    epicenter G =
      ⨅ (E : Type u) (_ : Group E) (p : E →* G) (_ : p.IsCentralExtension), (center E).map p := by
  rfl

variable {G} in
/-- Membership in `Group.epicenter G` holds iff $g \in p(Z(E))$ for every central extension
$p \colon E \to^* G$ in $\mathrm{Type}\ u$. -/
theorem mem_epicenter_iff {g : G} :
    g ∈ epicenter G ↔
      ∀ (E : Type u) [Group E] (p : E →* G), p.IsCentralExtension → g ∈ (center E).map p := by
  simp [epicenter_def, Subgroup.mem_iInf]

variable {G} in
/-- For any central extension $p \colon E \to^* G$ in $\mathrm{Type}\ u$,
`Group.epicenter G ≤ (center E).map p`. -/
theorem epicenter_le_map_center {E : Type u} [Group E] {p : E →* G}
    (hp : p.IsCentralExtension) : epicenter G ≤ (center E).map p :=
  fun _ hg ↦ mem_epicenter_iff.mp hg E p hp

private theorem epicenter_eq_map_center_canonicalCentralProj :
    epicenter G = (center (CanonicalCentralExt G)).map (canonicalCentralProj G) := by
  refine le_antisymm (epicenter_le_map_center (isCentralExtension_canonicalCentralProj G)) ?_
  rintro g ⟨z, hz, rfl⟩
  rw [mem_epicenter_iff]
  intro E _ p hp
  obtain ⟨φ, hφ⟩ := SchurMultiplier.exists_presentationCentralExt_lift
    (FreeGroup.prod : FreeGroup G →* G) hp
  exact ⟨φ z, map_mem_center_of_comp_eq (isCentralExtension_canonicalCentralProj G) hp hφ hz,
    DFunLike.congr_fun hφ z⟩

/-- For **every** free presentation $\pi \colon \mathrm{FreeGroup}(\alpha) \to^* G$
($\alpha : \mathrm{Type}\ v$), the epicenter $Z^*(G)$ equals $p_0(Z(E_0))$ where
$E_0 = \mathrm{FreeGroup}(\alpha) / [\mathrm{FreeGroup}(\alpha), \ker(\pi)]$. -/
theorem epicenter_eq_map_center_free_quotient {α : Type v} (π : FreeGroup α →* G)
    (hp : Function.Surjective π) :
    epicenter G =
      (center (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆)).map
        (QuotientGroup.lift (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) π fun _ hx ↦
          Subgroup.commutator_le_right ⊤ π.ker hx) := by
  let hp₀ := SchurMultiplier.isCentralExtension_presentationCentralProj hp
  rw [epicenter_eq_map_center_canonicalCentralProj]
  refine le_antisymm ?_ ?_ <;> rintro g ⟨z, hz, rfl⟩
  · obtain ⟨φ, hφ⟩ := SchurMultiplier.exists_presentationCentralExt_lift
      (FreeGroup.prod : FreeGroup G →* G) hp₀
    exact ⟨φ z, map_mem_center_of_comp_eq (isCentralExtension_canonicalCentralProj G) hp₀ hφ hz,
      DFunLike.congr_fun hφ z⟩
  · obtain ⟨φ, hφ⟩ := SchurMultiplier.exists_presentationCentralExt_lift π
      (isCentralExtension_canonicalCentralProj G)
    exact ⟨φ z, map_mem_center_of_comp_eq hp₀ (isCentralExtension_canonicalCentralProj G) hφ hz,
      DFunLike.congr_fun hφ z⟩

/-- The epicenter $Z^*(G)$ is contained in the center $Z(G)$. -/
theorem epicenter_le_center : epicenter G ≤ center G := by
  have hp_id : (MonoidHom.id G).IsCentralExtension := ⟨Function.surjective_id, by simp⟩
  simpa using epicenter_le_map_center hp_id

/-- The epicenter $Z^*(G)$ is a normal subgroup of $G$. -/
instance instNormalEpicenter : (epicenter G).Normal :=
  normal_of_le_center (epicenter_le_center G)

/-- The quotient $G / Z^*(G)$ of any group $G$ by its epicenter is capable. -/
instance instIsCapableQuotientEpicenter : IsCapable (G ⧸ epicenter G) := by
  rw [isCapable_iff]
  have hp₀ := isCentralExtension_canonicalCentralProj G
  let qHom := (QuotientGroup.mk' (epicenter G)).comp (canonicalCentralProj G)
  have hq_surj : Function.Surjective qHom := (QuotientGroup.mk'_surjective _).comp hp₀.surjective
  have hker : qHom.ker = center (CanonicalCentralExt G) := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, epicenter_eq_map_center_canonicalCentralProj]
    refine ⟨fun ⟨z, hz, hxz⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hdiff : x * z⁻¹ ∈ center (CanonicalCentralExt G) := hp₀.ker_le_center
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, hxz, mul_inv_cancel])
    simpa only [inv_mul_cancel_right] using mul_mem hdiff hz
  exact ⟨CanonicalCentralExt G, inferInstance, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective qHom hq_surj)⟩⟩

variable {G} in
/-- **Beyl–Tappe Quotient Capability Necessity**: if $G / N$ is capable for a normal subgroup
$N \trianglelefteq G$, then $\mathrm{epicenter}(G) \le N$. -/
theorem epicenter_le_of_isCapable_quotient {N : Subgroup G} [N.Normal]
    (hcap : IsCapable (G ⧸ N)) : epicenter G ≤ N := by
  rw [isCapable_iff] at hcap
  obtain ⟨H, _, ⟨e⟩⟩ := hcap
  let qN := QuotientGroup.mk' N
  let qH : H →* G ⧸ N := e.toMonoidHom.comp (QuotientGroup.mk' (center H))
  have hqH_surj : Function.Surjective qH :=
    e.surjective.comp (QuotientGroup.mk'_surjective (center H))
  let P : Subgroup (G × H) :=
    (qN.comp (MonoidHom.fst G H)).eqLocus (qH.comp (MonoidHom.snd G H))
  let p₁ : ↥P →* G := (MonoidHom.fst G H).comp P.subtype
  have hp₁ : p₁.IsCentralExtension :=
    ⟨fun g ↦ by obtain ⟨h, hh⟩ := hqH_surj (qN g); exact ⟨⟨(g, h), hh.symm⟩, rfl⟩,
     fun x hx ↦ by
      have hx1 : x.val.1 = 1 := hx
      have hqh : qH x.val.2 = 1 := by
        have hxP : qN x.val.1 = qH x.val.2 := x.property
        rw [hx1, map_one] at hxP; exact hxP.symm
      have hx2_cen : x.val.2 ∈ center H :=
        (QuotientGroup.eq_one_iff _).mp (e.injective (hqh.trans (map_one e).symm))
      refine Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Prod.ext ?_ ?_)
      · change y.val.1 * x.val.1 = x.val.1 * y.val.1; rw [hx1, mul_one, one_mul]
      · exact Subgroup.mem_center_iff.mp hx2_cen y.val.2⟩
  refine (epicenter_le_map_center hp₁).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz2_cen : z.val.2 ∈ center H := Subgroup.mem_center_iff.mpr fun h ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N (qH h)
    exact congrArg (fun u : ↥P ↦ u.val.2) (Subgroup.mem_center_iff.mp hz ⟨(g, h), hg⟩)
  have hqh1 : qH z.val.2 = 1 := by
    change e (z.val.2 : H ⧸ center H) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hz2_cen, map_one]
  exact (QuotientGroup.eq_one_iff z.val.1).mp ((z.property : qN z.val.1 = qH z.val.2).trans hqh1)

/-- **Least Capable-Quotient Characterization**: `Group.epicenter G` is the least normal subgroup
$N \trianglelefteq G$ whose quotient $G / N$ is capable. -/
theorem isLeast_isCapable_quotient :
    IsLeast { N : Subgroup G | ∃ (_ : N.Normal), IsCapable (G ⧸ N) } (epicenter G) :=
  ⟨⟨inferInstance, inferInstance⟩, fun _ ⟨_, hcap⟩ ↦ epicenter_le_of_isCapable_quotient hcap⟩

/-- The epicenter $Z^*(G)$ equals the intersection of all normal subgroups $N \trianglelefteq G$
with capable quotient $G / N$. -/
theorem epicenter_eq_sInf_isCapable_quotient :
    epicenter G = sInf { N : Subgroup G | ∃ (_ : N.Normal), IsCapable (G ⧸ N) } :=
  le_antisymm
    (le_sInf fun _ ⟨_, hcap⟩ ↦ epicenter_le_of_isCapable_quotient hcap)
    (sInf_le ⟨inferInstance, inferInstance⟩)

variable {G} in
/-- **Beyl–Tappe Capability Criterion**: a group $G$ is capable if and only if its epicenter
$Z^*(G)$ is trivial. -/
theorem isCapable_iff_epicenter_eq_bot : IsCapable G ↔ epicenter G = ⊥ := by
  refine ⟨fun hcap ↦ ?_, fun hbot ↦ ?_⟩
  · have hcap_bot : IsCapable (G ⧸ (⊥ : Subgroup G)) :=
      (MulEquiv.isCapable_iff QuotientGroup.quotientBot.symm).mp hcap
    exact le_bot_iff.mp (epicenter_le_of_isCapable_quotient hcap_bot)
  · exact (MulEquiv.isCapable_iff
      ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot)).mp inferInstance

end Epicenter

/-! ### Ganea's Five-Term Exact Sequence and Beyl–Tappe Epicenter Criteria -/

section GaneaSequence
variable {G : Type u} [Group G] {Z : Subgroup G}

/-- For a central subgroup $Z \le Z(G)$, the alternating bar $2$-chain
$[z \mid g] - [g \mid z]$ is a $2$-cycle (`∈ ker (barD₂ G)`). -/
theorem ganeaCycle_mem_ker_barD₂ (hZ : Z ≤ center G) (z : ↥Z) (g : G) :
    Finsupp.single (z.val, g) (1 : ℤ) - Finsupp.single (g, z.val) 1 ∈ LinearMap.ker (barD₂ G) := by
  have hcomm : z.val * g = g * z.val := (Subgroup.mem_center_iff.mp (hZ z.property) g).symm
  rw [LinearMap.mem_ker, map_sub, barD₂_single, barD₂_single, hcomm]; abel

/-- Right-factor additive homomorphism $G^{\mathrm{ab}} \to M(G)$ of Ganea's pairing at fixed
$z \in Z$, sending $\bar{g}$ to the class of $[z \mid g] - [g \mid z]$. -/
noncomputable def ganeaPairingAux (hZ : Z ≤ center G) (z : Additive ↥Z) :
    Additive (Group.Abelianization G) →+ SchurMultiplier G :=
  let zMul : ↥Z := Additive.toMul z
  let toMult (g : G) : Multiplicative (SchurMultiplier G) :=
    Multiplicative.ofAdd (SchurMultiplier.mk ⟨_, ganeaCycle_mem_ker_barD₂ hZ zMul g⟩)
  let homG : G →* Multiplicative (SchurMultiplier G) :=
    { toFun := toMult
      map_one' := Multiplicative.toAdd.injective <| by
        rw [toAdd_one, toAdd_ofAdd, SchurMultiplier.mk_eq_zero_iff]
        refine ⟨-(Finsupp.single (1, 1, zMul.val) 1 + Finsupp.single (zMul.val, 1, 1) 1), ?_⟩
        simp only [map_neg, map_add, barD₃_single, mul_one, one_mul]; abel
      map_mul' g₁ g₂ := Multiplicative.toAdd.injective <| by
        rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, ← map_add,
          SchurMultiplier.mk_eq_mk_iff]
        let y : G × G × G →₀ ℤ :=
          Finsupp.single (zMul.val, g₁, g₂) 1 - Finsupp.single (g₁, zMul.val, g₂) 1 +
            Finsupp.single (g₁, g₂, zMul.val) 1
        refine ⟨y, ?_⟩
        have hcz₁ : g₁ * zMul.val = zMul.val * g₁ :=
            Subgroup.mem_center_iff.mp (hZ zMul.property) g₁
        have hcz₂ : g₂ * zMul.val = zMul.val * g₂ :=
            Subgroup.mem_center_iff.mp (hZ zMul.property) g₂
        change barD₃ G y =
          (Finsupp.single (zMul.val, g₁ * g₂) 1 - Finsupp.single (g₁ * g₂, zMul.val) 1) -
            ((Finsupp.single (zMul.val, g₁) 1 - Finsupp.single (g₁, zMul.val) 1) +
              (Finsupp.single (zMul.val, g₂) 1 - Finsupp.single (g₂, zMul.val) 1))
        simp only [y, map_add, map_sub, barD₃_single]
        rw [← hcz₁, hcz₂]; abel }
  (Group.Abelianization.lift homG).toAdditive

/-- Defining evaluation of `Group.ganeaPairingAux` on `Abelianization.of g`. -/
theorem ganeaPairingAux_def (hZ : Z ≤ center G) (z : ↥Z) (g : G) :
    ganeaPairingAux hZ (Additive.ofMul z) (Additive.ofMul (Group.Abelianization.of g)) =
      SchurMultiplier.mk ⟨Finsupp.single (z.val, g) 1 - Finsupp.single (g, z.val) 1,
        ganeaCycle_mem_ker_barD₂ hZ z g⟩ := by rfl

/-- Left-factor additivity of `Group.ganeaPairingAux` on `Additive ↥Z`. -/
theorem ganeaPairingAux_add_left (hZ : Z ≤ center G)
    (z₁ z₂ : Additive ↥Z) (x : Additive (Group.Abelianization G)) :
    ganeaPairingAux hZ (z₁ + z₂) x = ganeaPairingAux hZ z₁ x + ganeaPairingAux hZ z₂ x := by
  obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Group.Abelianization.of g) = x :=
    ⟨(QuotientGroup.mk'_surjective (commutator G) x.toMul).choose,
      Additive.toMul.injective (QuotientGroup.mk'_surjective (commutator G) x.toMul).choose_spec⟩
  let u₁ : ↥Z := Additive.toMul z₁
  let u₂ : ↥Z := Additive.toMul z₂
  change ganeaPairingAux hZ (Additive.ofMul (u₁ * u₂)) _ =
    ganeaPairingAux hZ (Additive.ofMul u₁) _ + ganeaPairingAux hZ (Additive.ofMul u₂) _
  rw [ganeaPairingAux_def, ganeaPairingAux_def, ganeaPairingAux_def,
    ← map_add, SchurMultiplier.mk_eq_mk_iff]
  let y : G × G × G →₀ ℤ :=
    Finsupp.single (u₁.val, u₂.val, g) 1 - Finsupp.single (u₁.val, g, u₂.val) 1 +
      Finsupp.single (g, u₁.val, u₂.val) 1
  refine ⟨-y, ?_⟩
  have hc₁ : u₁.val * g = g * u₁.val := (Subgroup.mem_center_iff.mp (hZ u₁.property) g).symm
  have hc₂ : u₂.val * g = g * u₂.val := (Subgroup.mem_center_iff.mp (hZ u₂.property) g).symm
  change barD₃ G (-y) =
      (Finsupp.single (u₁.val * u₂.val, g) 1 - Finsupp.single (g, u₁.val * u₂.val) 1) -
    ((Finsupp.single (u₁.val, g) 1 - Finsupp.single (g, u₁.val) 1) +
      (Finsupp.single (u₂.val, g) 1 - Finsupp.single (g, u₂.val) 1))
  simp only [y, map_neg, map_add, map_sub, barD₃_single]
  rw [hc₁, hc₂]; abel

/-- **Ganea's pairing map** $\gamma_Z \colon Z \otimes_{\mathbb{Z}} G^{\mathrm{ab}} \to M(G)$ for a
central subgroup $Z \le Z(G)$, sending $z \otimes \bar{g}$ to the homology class of the alternating
$2$-cycle $[z \mid g] - [g \mid z]$. -/
noncomputable def ganeaMap (hZ : Z ≤ center G) [IsMulCommutative ↥Z] :
    Additive ↥Z ⊗[ℤ] Additive (Group.Abelianization G) →ₗ[ℤ] SchurMultiplier G :=
  TensorProduct.lift
    ((AddMonoidHom.mk' (fun z ↦ (ganeaPairingAux hZ z).toIntLinearMap) fun z₁ z₂ ↦
      LinearMap.ext (ganeaPairingAux_add_left hZ z₁ z₂)).toIntLinearMap)

/-- Defining expression for `Group.ganeaMap`. -/
theorem ganeaMap_def (hZ : Z ≤ center G) [IsMulCommutative ↥Z] :
    ganeaMap hZ =
      TensorProduct.lift
        ((AddMonoidHom.mk' (fun z ↦ (ganeaPairingAux hZ z).toIntLinearMap) fun z₁ z₂ ↦
          LinearMap.ext (ganeaPairingAux_add_left hZ z₁ z₂)).toIntLinearMap) := by rfl

@[simp, grind =]
theorem ganeaMap_tmul_of (hZ : Z ≤ center G) [IsMulCommutative ↥Z] (z : ↥Z) (g : G) :
    ganeaMap hZ (Additive.ofMul z ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)) =
      SchurMultiplier.mk ⟨Finsupp.single (z.val, g) 1 - Finsupp.single (g, z.val) 1,
        ganeaCycle_mem_ker_barD₂ hZ z g⟩ := by rfl

/-- Evaluating any central-extension Schur transgression $\tau_E$ on `ganeaMap hZ (z ⊗ gᵃᵇ)` gives
the commutator $\⁅s(z), s(g)⁆ \in \ker(p)$ for any section $s \colon G \to E$ of $p$. -/
theorem schurTransgression_ganeaMap_tmul {E : Type v} [Group E] {p : E →* G}
    (hp : p.IsCentralExtension) (hZ : Z ≤ center G) [IsMulCommutative ↥Z]
    {s : G → E} (hs : ∀ g, p (s g) = g) (z : ↥Z) (g : G) :
    (hp.schurTransgression
      (Multiplicative.ofAdd
        (ganeaMap hZ (Additive.ofMul z ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)))) : E) =
      ⁅s z.val, s g⁆ := by
  rw [ganeaMap_tmul_of, hp.schurTransgression_ofAdd_mk hs]
  let _ : CommGroup ↥p.ker := MonoidHom.IsCentralExtension.kerCommGroup hp
  have hsub : hp.sectionChainMap s hs
      (Finsupp.single (z.val, g) (1 : ℤ) - Finsupp.single (g, z.val) 1) =
      Additive.ofMul (MonoidHom.IsCentralExtension.sectionFactor s hs z.val g *
        (MonoidHom.IsCentralExtension.sectionFactor s hs g z.val)⁻¹) := by
    rw [map_sub, MonoidHom.IsCentralExtension.sectionChainMap_single_one,
      MonoidHom.IsCentralExtension.sectionChainMap_single_one, ofMul_mul, ofMul_inv, sub_eq_add_neg]
  rw [hsub, toMul_ofMul, Subgroup.coe_mul, Subgroup.coe_inv,
    MonoidHom.IsCentralExtension.coe_sectionFactor,
    MonoidHom.IsCentralExtension.coe_sectionFactor,
    (Subgroup.mem_center_iff.mp (hZ z.property) g).symm, mul_inv_rev, inv_inv, mul_inv_rev]
  simp only [commutatorElement_def, mul_assoc, inv_mul_cancel_left]

/-- **Ganea's transgression homomorphism** $\tau_Z \colon M(G / Z) \to Z \cap [G, G]$ for a central
subgroup $Z \le Z(G)$, induced by the canonical Schur transgression of the central extension
$1 \to Z \to G \to G / Z \to 1$. -/
noncomputable def ganeaTransgression (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥(Z ⊓ commutator G)] :
    SchurMultiplier (G ⧸ Z) →ₗ[ℤ] Additive ↥(Z ⊓ commutator G) :=
  let qZ : G →* G ⧸ Z := QuotientGroup.mk' Z
  have hqZ : qZ.IsCentralExtension :=
    ⟨QuotientGroup.mk'_surjective Z, by rw [QuotientGroup.ker_mk']; exact hZ⟩
  let mulHom : Multiplicative (SchurMultiplier (G ⧸ Z)) →* ↥(Z ⊓ commutator G) :=
    (qZ.ker.subtype.comp hqZ.schurTransgression).codRestrict (Z ⊓ commutator G) fun x ↦
      have hm := hqZ.coe_schurTransgression_mem_ker_inf_commutator x
      ⟨(QuotientGroup.eq_one_iff _).mp hm.1, hm.2⟩
  (AddMonoidHom.mk' (fun x ↦ Additive.ofMul (mulHom (Multiplicative.ofAdd x))) fun a b ↦ by
    rw [ofAdd_add, map_mul, ofMul_mul]).toIntLinearMap

/-- Defining evaluation of `Group.ganeaTransgression` via `schurTransgression`. -/
theorem ganeaTransgression_def (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥(Z ⊓ commutator G)] (x : SchurMultiplier (G ⧸ Z)) :
    let hqZ : (QuotientGroup.mk' Z).IsCentralExtension :=
      ⟨QuotientGroup.mk'_surjective Z, by rw [QuotientGroup.ker_mk']; exact hZ⟩
    ((Additive.toMul (ganeaTransgression hZ x) : ↥(Z ⊓ commutator G)) : G) =
      (hqZ.schurTransgression (Multiplicative.ofAdd x) : G) := by rfl

/-- **Exactness of Ganea's sequence at $Z \cap [G, G]$**: `Group.ganeaTransgression hZ` is
surjective onto `Additive ↥(Z ⊓ commutator G)`. -/
theorem ganeaTransgression_surjective (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥(Z ⊓ commutator G)] :
    Function.Surjective (ganeaTransgression hZ) := by
  let qZ := QuotientGroup.mk' Z
  have hqZ : qZ.IsCentralExtension :=
    ⟨QuotientGroup.mk'_surjective Z, by rw [QuotientGroup.ker_mk']; exact hZ⟩
  intro y
  have hy_mem : ((Additive.toMul y : ↥(Z ⊓ commutator G)) : G) ∈ qZ.ker ⊓ commutator G := by
    rw [QuotientGroup.ker_mk']; exact (Additive.toMul y).property
  rw [← hqZ.range_schurTransgression_map_subtype] at hy_mem
  obtain ⟨k, ⟨m, rfl⟩, hk_eq⟩ := hy_mem
  refine ⟨Multiplicative.toAdd m, Additive.toMul.injective (Subtype.ext ?_)⟩
  change (hqZ.schurTransgression (Multiplicative.ofAdd (Multiplicative.toAdd m)) : G) = _
  rw [ofAdd_toAdd]; exact hk_eq

/-- **Exactness of Ganea's sequence at $M(G / Z)$**:
$\mathrm{im}(M(G) \to M(G / Z)) = \ker(\tau_Z \colon M(G / Z) \to Z \cap [G, G])$. -/
theorem range_map_mk_eq_ker_ganeaTransgression (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥(Z ⊓ commutator G)] :
    LinearMap.range (SchurMultiplier.map (QuotientGroup.mk' Z)) =
      LinearMap.ker (ganeaTransgression hZ) := by
  classical
  let qZ := QuotientGroup.mk' Z
  have hqZ : qZ.IsCentralExtension :=
    ⟨QuotientGroup.mk'_surjective Z, by rw [QuotientGroup.ker_mk']; exact hZ⟩
  let π : FreeGroup G →* G := FreeGroup.prod
  have hπ := FreeGroup.prod_surjective (α := G)
  let πQ := qZ.comp π
  have hπQ := hqZ.surjective.comp hπ
  have hcomm_id : πQ.comp (MonoidHom.id (FreeGroup G)) = qZ.comp π := by ext; rfl
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    have hp_id : (MonoidHom.id G).IsCentralExtension := ⟨Function.surjective_id, by simp⟩
    have hnat := hp_id.map_schurTransgression_of_comp_eq hqZ rfl (Multiplicative.ofAdd w)
    rw [toAdd_ofAdd] at hnat
    apply Additive.toMul.injective; apply Subtype.ext
    change (hqZ.schurTransgression (Multiplicative.ofAdd (SchurMultiplier.map qZ w)) : G) = 1
    rw [← hnat]
    exact (hp_id.schurTransgression (Multiplicative.ofAdd w)).property
  · intro hx0
    obtain ⟨c, hc⟩ : ∃ c : ↥(πQ.ker ⊓ commutator (FreeGroup G)),
        Additive.ofMul (QuotientGroup.mk c) = SchurMultiplier.hopfFreeAddEquiv πQ hπQ x :=
      ⟨Quotient.out (SchurMultiplier.hopfFreeAddEquiv πQ hπQ x).toMul, by simp [QuotientGroup.mk]⟩
    let φQ : SchurMultiplier.PresentationCentralExt πQ →* G :=
      QuotientGroup.lift _ π (MonoidHom.commutator_top_ker_comp_le_ker hqZ.ker_le_center π)
    have hφQ_comm : qZ.comp φQ = SchurMultiplier.presentationCentralProj πQ :=
      QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ ↦ rfl)
    have hnatQ := (SchurMultiplier.isCentralExtension_presentationCentralProj
      hπQ).map_schurTransgression hqZ hφQ_comm (Multiplicative.ofAdd x)
    have hc_τ :=
      (SchurMultiplier.quotientMk_eq_schurTransgression_iff_hopfFreeAddEquiv_eq hπQ x c).mp hc
    have hπc : π c.val = 1 := by
      have h1 : π c.val = φQ (QuotientGroup.mk c.val) := rfl
      rw [h1, hc_τ, hnatQ, ← ganeaTransgression_def hZ x, hx0, toMul_zero, OneMemClass.coe_one]
    let y₀ := (SchurMultiplier.hopfFreeAddEquiv π hπ).symm
      (Additive.ofMul (QuotientGroup.mk ⟨c.val, hπc, c.property.2⟩))
    refine ⟨y₀, (SchurMultiplier.hopfFreeAddEquiv πQ hπQ).injective ?_⟩
    rw [SchurMultiplier.hopfFreeAddEquiv_naturality hπ hπQ (MonoidHom.id (FreeGroup G))
      hcomm_id y₀, AddEquiv.apply_symm_apply, groupHomology.hopfQuotientMap_mk, ← hc]
    rfl

/-- **Exactness of Ganea's sequence at $M(G)$**:
$\mathrm{im}(\gamma_Z \colon Z \otimes_{\mathbb{Z}} G^{\mathrm{ab}} \to M(G)) =
\ker(M(G) \to M(G / Z))$. -/
theorem range_ganeaMap_eq_ker_map_mk (hZ : Z ≤ center G) [Z.Normal] [IsMulCommutative ↥Z] :
    LinearMap.range (ganeaMap hZ) =
      LinearMap.ker (SchurMultiplier.map (QuotientGroup.mk' Z)) := by
  classical
  let qZ := QuotientGroup.mk' Z
  have hqZ : qZ.IsCentralExtension :=
    ⟨QuotientGroup.mk'_surjective Z, by rw [QuotientGroup.ker_mk']; exact hZ⟩
  let π : FreeGroup G →* G := FreeGroup.prod
  have hπ := FreeGroup.prod_surjective (α := G)
  let πQ := qZ.comp π
  have hπQ := hqZ.surjective.comp hπ
  have hcomm_id : πQ.comp (MonoidHom.id (FreeGroup G)) = qZ.comp π := by ext; rfl
  let hp₀ := SchurMultiplier.isCentralExtension_presentationCentralProj hπ
  let s₀ : G → SchurMultiplier.PresentationCentralExt π := fun g ↦ QuotientGroup.mk (FreeGroup.of g)
  have hs₀ (g : G) : SchurMultiplier.presentationCentralProj π (s₀ g) = g := by
    change π (FreeGroup.of g) = g; simp [π]
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    have hcomp_zero : (SchurMultiplier.map qZ).comp (ganeaMap hZ) = 0 := by
      refine TensorProduct.ext' fun z xAb ↦ ?_
      obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Group.Abelianization.of g) = xAb :=
        ⟨(QuotientGroup.mk'_surjective (commutator G) xAb.toMul).choose,
          Additive.toMul.injective
            (QuotientGroup.mk'_surjective (commutator G) xAb.toMul).choose_spec⟩
      let zMul : ↥Z := Additive.toMul z
      change SchurMultiplier.map qZ (ganeaMap hZ
        (Additive.ofMul zMul ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g))) = 0
      rw [ganeaMap_tmul_of, SchurMultiplier.map_mk, SchurMultiplier.mk_eq_zero_iff]
      have hqz1 : qZ zMul.val = 1 := (QuotientGroup.eq_one_iff zMul.val).mpr zMul.property
      refine ⟨-(Finsupp.single (1, qZ g, 1) 1 - Finsupp.single (1, 1, qZ g) 1 -
          Finsupp.single (qZ g, 1, 1) 1), ?_⟩
      change barD₃ (G ⧸ Z) _ =
        barC₂Map qZ (Finsupp.single (zMul.val, g) 1 - Finsupp.single (g, zMul.val) 1)
      simp only [map_neg, map_sub, barD₃_single, barC₂Map_single, hqz1, one_mul, mul_one]; abel
    exact DFunLike.congr_fun hcomp_zero t
  · intro hx0
    obtain ⟨r, hr⟩ : ∃ r : ↥(π.ker ⊓ commutator (FreeGroup G)),
        Additive.ofMul (QuotientGroup.mk r) = SchurMultiplier.hopfFreeAddEquiv π hπ x :=
      ⟨Quotient.out (SchurMultiplier.hopfFreeAddEquiv π hπ x).toMul, by simp [QuotientGroup.mk]⟩
    have hnat := SchurMultiplier.hopfFreeAddEquiv_naturality hπ hπQ
      (MonoidHom.id (FreeGroup G)) hcomm_id x
    rw [hx0, map_zero, ← hr, groupHomology.hopfQuotientMap_mk] at hnat
    let rQ : ↥(πQ.ker ⊓ commutator (FreeGroup G)) :=
      ⟨r.val, ⟨by change qZ (π r.val) = 1; rw [r.property.1, map_one], r.property.2⟩⟩
    have hr_mem : r.val ∈ ⁅(⊤ : Subgroup (FreeGroup G)), πQ.ker⁆ :=
      (QuotientGroup.eq_one_iff rQ).mp (Additive.ofMul.injective hnat.symm)
    let mk₀ := QuotientGroup.mk' ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆
    have hgen_mem (w : FreeGroup G) (hw : w ∈ ⁅(⊤ : Subgroup (FreeGroup G)), πQ.ker⁆) :
        ∃ t : Additive ↥Z ⊗[ℤ] Additive (Group.Abelianization G),
          mk₀ w = (hp₀.schurTransgression (Multiplicative.ofAdd (ganeaMap hZ t)) :
            SchurMultiplier.PresentationCentralExt π) := by
      refine Subgroup.closure_induction ?_ ⟨0, by simp⟩ ?_ ?_ hw
      · rintro _ ⟨f, -, u, hu, rfl⟩
        let z_u : ↥Z := ⟨π u, (QuotientGroup.eq_one_iff (π u)).mp (show qZ (π u) = 1 from hu)⟩
        refine ⟨-(Additive.ofMul z_u ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (π f))), ?_⟩
        rw [map_neg, ofAdd_neg, map_inv, Subgroup.coe_inv,
          schurTransgression_ganeaMap_tmul hp₀ hZ hs₀ z_u (π f), commutatorElement_inv,
          map_commutatorElement]
        exact MonoidHom.commutatorElement_eq_of_ker_le_center hp₀.ker_le_center
          (by change π f = SchurMultiplier.presentationCentralProj π (s₀ (π f)); rw [hs₀])
          (by change π u = SchurMultiplier.presentationCentralProj π (s₀ z_u.val); rw [hs₀])
      · rintro a b - - ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ + t₂, by rw [map_mul, ht₁, ht₂, map_add, ofAdd_add, map_mul, Subgroup.coe_mul]⟩
      · rintro a - ⟨t, ht⟩
        exact ⟨-t, by rw [map_inv, ht, map_neg, ofAdd_neg, map_inv, Subgroup.coe_inv]⟩
    obtain ⟨t, ht⟩ := hgen_mem r.val hr_mem
    refine ⟨t, ?_⟩
    have hr_τ := (SchurMultiplier.quotientMk_eq_schurTransgression_iff_hopfFreeAddEquiv_eq
      hπ x r).mp hr
    have hτ_inj : Function.Injective hp₀.schurTransgression := fun m₁ m₂ hm ↦
      (SchurMultiplier.presentationCentralProjTransgressionMulEquiv π hπ).injective
        (Subtype.ext (congrArg (·.val) hm))
    exact Multiplicative.ofAdd.injective (hτ_inj (Subtype.ext (ht.symm.trans hr_τ)))

/-- **Ganea's Cardinality Identity**: for any group $G$ and central subgroup $Z \le Z(G)$,
$|M(G)| \cdot |Z \cap [G, G]| = |M(G / Z)| \cdot |\mathrm{im}(\gamma_Z)|$. -/
theorem card_schurMultiplier_mul_card_inf_commutator (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥Z] [IsMulCommutative ↥(Z ⊓ commutator G)] :
    Nat.card (SchurMultiplier G) * Nat.card ↥(Z ⊓ commutator G) =
      Nat.card (SchurMultiplier (G ⧸ Z)) * Nat.card ↥(LinearMap.range (ganeaMap hZ)) := by
  let f := SchurMultiplier.map (QuotientGroup.mk' Z)
  let τ := ganeaTransgression hZ
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker f).toAddSubgroup
  have hq1 : (SchurMultiplier G ⧸ (LinearMap.ker f).toAddSubgroup) ≃ ↥(LinearMap.range f) :=
    f.quotKerEquivRange.toAddEquiv.toEquiv
  rw [Nat.card_congr hq1, ← range_ganeaMap_eq_ker_map_mk hZ] at h1
  change Nat.card (SchurMultiplier G) =
    Nat.card ↥(LinearMap.range f) * Nat.card ↥(LinearMap.range (ganeaMap hZ)) at h1
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker τ).toAddSubgroup
  have hq2 : (SchurMultiplier (G ⧸ Z) ⧸ (LinearMap.ker τ).toAddSubgroup) ≃
      Additive ↥(Z ⊓ commutator G) :=
    (τ.quotKerEquivOfSurjective (ganeaTransgression_surjective hZ)).toAddEquiv.toEquiv
  rw [Nat.card_congr hq2, ← range_map_mk_eq_ker_ganeaTransgression hZ,
    Nat.card_congr Additive.toMul] at h2
  change Nat.card (SchurMultiplier (G ⧸ Z)) =
    Nat.card ↥(Z ⊓ commutator G) * Nat.card ↥(LinearMap.range f) at h2
  calc Nat.card (SchurMultiplier G) * Nat.card ↥(Z ⊓ commutator G)
      = (Nat.card ↥(LinearMap.range f) * Nat.card ↥(LinearMap.range (ganeaMap hZ))) *
          Nat.card ↥(Z ⊓ commutator G) := by rw [h1]
    _ = Nat.card (SchurMultiplier (G ⧸ Z)) * Nat.card ↥(LinearMap.range (ganeaMap hZ)) := by
          rw [h2]; ring

/-- **Beyl–Tappe Homological Epicenter Criterion (Ganea Pairing Form)**: a central subgroup
$Z \le Z(G)$ lies in $\mathrm{epicenter}(G)$ if and only if Ganea's pairing
$\gamma_Z \colon Z \otimes_{\mathbb{Z}} G^{\mathrm{ab}} \to M(G)$ is zero. -/
theorem le_epicenter_iff_ganeaMap_eq_zero (hZ : Z ≤ center G) [IsMulCommutative ↥Z] :
    Z ≤ epicenter G ↔ ganeaMap hZ = 0 := by
  classical
  let hp₀ := isCentralExtension_canonicalCentralProj G
  let s₀ : G → CanonicalCentralExt G := fun g ↦ QuotientGroup.mk (FreeGroup.of g)
  have hs₀ (g : G) : canonicalCentralProj G (s₀ g) = g := by
    change FreeGroup.prod (FreeGroup.of g) = g; simp
  have hτ_inj : Function.Injective hp₀.schurTransgression := fun m₁ m₂ hm ↦
    (SchurMultiplier.presentationCentralProjTransgressionMulEquiv
      (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective).injective
      (Subtype.ext (congrArg (·.val) hm))
  have hmem_epi_iff (z : ↥Z) : z.val ∈ epicenter G ↔ s₀ z.val ∈ center (CanonicalCentralExt G) := by
    rw [epicenter_eq_map_center_canonicalCentralProj]
    refine ⟨fun ⟨u, hu_cen, hu_eq⟩ ↦ ?_, fun hz_cen ↦ ⟨s₀ z.val, hz_cen, hs₀ z.val⟩⟩
    have hdiff : s₀ z.val * u⁻¹ ∈ center (CanonicalCentralExt G) := hp₀.ker_le_center
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, hs₀, hu_eq, mul_inv_cancel])
    simpa only [inv_mul_cancel_right] using mul_mem hdiff hu_cen
  have hcen_iff (z : ↥Z) :
      s₀ z.val ∈ center (CanonicalCentralExt G) ↔ ∀ g : G, ⁅s₀ z.val, s₀ g⁆ = 1 := by
    refine ⟨fun hz g ↦ commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hz (s₀ g)).symm,
      fun hcomm ↦ Subgroup.mem_center_iff.mpr fun y ↦ ?_⟩
    have hc1 : ⁅s₀ z.val, y⁆ = 1 := by
      rw [MonoidHom.commutatorElement_eq_of_ker_le_center hp₀.ker_le_center rfl (hs₀ _).symm]
      exact hcomm _
    exact (commutatorElement_eq_one_iff_mul_comm.mp hc1).symm
  constructor
  · intro hle
    refine TensorProduct.ext' fun z xAb ↦ ?_
    obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Group.Abelianization.of g) = xAb :=
      ⟨(QuotientGroup.mk'_surjective (commutator G) xAb.toMul).choose,
        Additive.toMul.injective
          (QuotientGroup.mk'_surjective (commutator G) xAb.toMul).choose_spec⟩
    let zMul : ↥Z := Additive.toMul z
    change ganeaMap hZ (Additive.ofMul zMul ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)) = 0
    refine Multiplicative.ofAdd.injective (hτ_inj (Subtype.ext ?_))
    rw [schurTransgression_ganeaMap_tmul hp₀ hZ hs₀ zMul g, ofAdd_zero, map_one,
      OneMemClass.coe_one]
    exact (hcen_iff zMul).mp ((hmem_epi_iff zMul).mp (hle zMul.property)) g
  · intro hzero z hz
    let zSub : ↥Z := ⟨z, hz⟩
    refine (hmem_epi_iff zSub).mpr ((hcen_iff zSub).mpr fun g ↦ ?_)
    rw [← schurTransgression_ganeaMap_tmul hp₀ hZ hs₀ zSub g, hzero, LinearMap.zero_apply,
      ofAdd_zero, map_one, OneMemClass.coe_one]

/-- **Beyl–Tappe Homological Epicenter Criterion (Deflation Injectivity Form)**: a central subgroup
$Z \le Z(G)$ lies in $\mathrm{epicenter}(G)$ if and only if
`Group.SchurMultiplier.map (QuotientGroup.mk' Z) : M(G) →ₗ[ℤ] M(G ⧸ Z)` is injective. -/
theorem le_epicenter_iff_injective_schurMultiplier_map (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥Z] :
    Z ≤ epicenter G ↔ Function.Injective (SchurMultiplier.map (QuotientGroup.mk' Z)) := by
  rw [le_epicenter_iff_ganeaMap_eq_zero hZ, ← LinearMap.ker_eq_bot,
    ← range_ganeaMap_eq_ker_map_mk hZ, LinearMap.range_eq_bot]

/-- **Multiplicative Schur-Multiplier Growth along Central Epicenter Subgroups in $[G, G]$**: for a
group $G$ and a subgroup $Z \le Z(G)$ satisfying $Z \le [G, G]$ and $Z \le \mathrm{epicenter}(G)$,
$|M(G)| \cdot |Z| = |M(G / Z)|$. -/
theorem card_schurMultiplier_mul_card_eq_of_le_epicenter (hZ : Z ≤ center G) [Z.Normal]
    [IsMulCommutative ↥Z] [IsMulCommutative ↥(Z ⊓ commutator G)]
    (hZ_comm : Z ≤ commutator G) (hZ_epi : Z ≤ epicenter G) :
    Nat.card (SchurMultiplier G) * Nat.card ↥Z = Nat.card (SchurMultiplier (G ⧸ Z)) := by
  have hcard := card_schurMultiplier_mul_card_inf_commutator hZ
  have hganea0 : ganeaMap hZ = 0 := (le_epicenter_iff_ganeaMap_eq_zero hZ).mp hZ_epi
  have hcard_range : Nat.card ↥(LinearMap.range (ganeaMap hZ)) = 1 := by
    rw [hganea0, LinearMap.range_zero]; exact Nat.card_unique
  rwa [inf_eq_left.mpr hZ_comm, hcard_range, mul_one] at hcard

/-- For any finite non-capable $p$-group $G$ ($p$ prime), there exists a central subgroup
$Z \le \mathrm{epicenter}(G)$ of prime order $|Z| = p$. -/
theorem exists_le_epicenter_card_eq_prime {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) (hncap : ¬ IsCapable G) :
    ∃ Z : Subgroup G, Z ≤ center G ∧ Z ≤ epicenter G ∧ Nat.card ↥Z = p := by
  have hepi_ne_bot : epicenter G ≠ ⊥ := fun hbot ↦ hncap (isCapable_iff_epicenter_eq_bot.mpr hbot)
  have : Nontrivial ↥(epicenter G) := (Subgroup.nontrivial_iff_ne_bot (epicenter G)).mpr hepi_ne_bot
  obtain ⟨z, -, hz_ord⟩ := (hG.to_subgroup (epicenter G)).exists_mem_center_orderOf_eq_prime
  let Z : Subgroup G := Subgroup.zpowers z.val
  have hZ_epi : Z ≤ epicenter G := Subgroup.zpowers_le.mpr z.property
  refine ⟨Z, hZ_epi.trans (epicenter_le_center G), hZ_epi, ?_⟩
  rw [Nat.card_zpowers, (Subgroup.orderOf_coe z).trans hz_ord]

end GaneaSequence

/-! ## 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Negative capability witness on a nontrivial cyclic $2$-group of order $4$:
`Multiplicative (ZMod 4)` is not capable, so its epicenter is nontrivial. -/
theorem not_isCapable_multiplicative_zmod_four :
    Nontrivial (Multiplicative (ZMod 4)) ∧ ¬ IsCapable (Multiplicative (ZMod 4)) ∧
      epicenter (Multiplicative (ZMod 4)) ≠ ⊥ := by
  have hnt : Nontrivial (Multiplicative (ZMod 4)) := ⟨Multiplicative.ofAdd 1, 1, by decide⟩
  have hncap : ¬ IsCapable (Multiplicative (ZMod 4)) := not_isCapable_of_isCyclic
  exact ⟨hnt, hncap, fun hbot ↦ hncap (isCapable_iff_epicenter_eq_bot.mpr hbot)⟩

/-- Positive capability witness on `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` via
`DihedralGroup 4`, with vanishing epicenter. -/
theorem isCapable_multiplicative_zmod_two_prod :
    Nontrivial (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      IsCapable (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      epicenter (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = ⊥ := by
  let e : Multiplicative (ZMod 2 × ZMod 2) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  have hcap : IsCapable (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    (MulEquiv.isCapable_iff e).mp inferInstance
  exact ⟨⟨(Multiplicative.ofAdd 1, 1), (1, 1), by decide⟩, hcap,
    isCapable_iff_epicenter_eq_bot.mp hcap⟩

/-- **Sharpness counterexample**: the converse of `Group.epicenter_le_of_isCapable_quotient` fails.
For $G = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, there exists a normal subgroup
$N \trianglelefteq G$ containing $\mathrm{epicenter}(G)$ whose quotient
$G / N \cong \mathbb{Z}/2\mathbb{Z}$ is **not** capable. -/
theorem exists_normal_epicenter_le_and_not_isCapable_quotient :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
    Nontrivial G ∧ ∃ (N : Subgroup G) (_ : N.Normal), epicenter G ≤ N ∧ ¬ IsCapable (G ⧸ N) := by
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let cHom : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let q₁ : G →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun p := (Multiplicative.ofAdd (cHom p.1.toAdd), p.2)
      map_one' := rfl
      map_mul' a b := Prod.ext (by
        change Multiplicative.ofAdd (cHom (a.1.toAdd + b.1.toAdd)) =
          Multiplicative.ofAdd (cHom a.1.toAdd) * Multiplicative.ofAdd (cHom b.1.toAdd)
        rw [map_add, ofAdd_add]) rfl }
  have hq₁_surj : Function.Surjective q₁ := fun ⟨a, b⟩ ↦
    ⟨(Multiplicative.ofAdd (a.toAdd.val : ZMod 4), b), Prod.ext
      (Multiplicative.toAdd.injective <| by
        change cHom (a.toAdd.val : ZMod 4) = a.toAdd; rw [map_natCast, ZMod.natCast_zmod_val]) rfl⟩
  have hcap_V4 : IsCapable (G ⧸ q₁.ker) :=
    (MulEquiv.isCapable_iff (QuotientGroup.quotientKerEquivOfSurjective q₁ hq₁_surj)).mpr
      isCapable_multiplicative_zmod_two_prod.2.1
  let q₂ : G →* Multiplicative (ZMod 2) := (MonoidHom.fst _ _).comp q₁
  have hker₁_le_ker₂ : q₁.ker ≤ q₂.ker := fun x hx ↦ by
    change (q₁ x).1 = 1; rw [MonoidHom.mem_ker.mp hx]; rfl
  have hncap_C2 : ¬ IsCapable (G ⧸ q₂.ker) := fun hcap ↦ not_isCapable_multiplicative_zmod_two
    ((MulEquiv.isCapable_iff
      (QuotientGroup.quotientKerEquivOfSurjective q₂ (Prod.fst_surjective.comp hq₁_surj))).mp hcap)
  exact ⟨⟨(Multiplicative.ofAdd 1, 1), (1, 1), by decide⟩, q₂.ker, inferInstance,
    (epicenter_le_of_isCapable_quotient hcap_V4).trans hker₁_le_ker₂, hncap_C2⟩

end Witnesses
end Group

end
