module

public import PaperLib.GroupTheory.GroupExtension.StemExtension
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# Homological Schur Multiplier, Bar Transgression, and Finite Cover Bounds

Building on `PaperLib.GroupTheory.GroupExtension.StemExtension`, we construct the
universe-polymorphic homological Schur multiplier $M(G) = H_2(G; \mathbb{Z})$
(`Group.SchurMultiplier`) via the inhomogeneous bar resolution with its `Type 0` bridge
`Group.schurMultiplierAddEquivH2` to Mathlib's `groupHomology.H2`, the canonical Schur
transgression $\tau_E \colon M(G) \to \ker(p)$ identifying $M(G) \xrightarrow{\sim} \ker(u)$ for
universal central extensions of perfect groups and surjecting onto $\ker(p)$ for all stem central
extensions, and finiteness, exponent, and order bounds for Schur multipliers and stem covers of
finite groups.

## Main declarations

* `Group.barD₂`, `Group.barD₂_def`, `Group.barD₃`, `Group.barD₃_def`, `Group.barD₂_comp_barD₃`,
  `Group.SchurMultiplier`, `Group.SchurMultiplier.mk`, `Group.schurMultiplierAddEquivH2`
* `MonoidHom.IsCentralExtension.sectionChainMap`, `MonoidHom.IsCentralExtension.schurTransgression`,
  `MonoidHom.IsUniversalCentralExtension.bijective_schurTransgression`,
  `MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv`,
  `MonoidHom.IsStemExtension.surjective_schurTransgression`
* `Group.SchurMultiplier.instFinite`, `Group.SchurMultiplier.nsmul_card_eq_zero`,
  `Group.SchurMultiplier.exponent_dvd_card`, `Group.SchurMultiplier.card_dvd_card_pow_sq`,
  `MonoidHom.IsUniversalCentralExtension.card_eq_card_schurMultiplier_mul_card`,
  `MonoidHom.IsUniversalCentralExtension.finite`,
  `MonoidHom.IsStemExtension.finite_ker`, `MonoidHom.IsStemExtension.finite`,
  `MonoidHom.IsStemExtension.card_ker_dvd_card_schurMultiplier`
-/

public section

open Subgroup

universe u v u₁ u₂

/-! ## 1. Universe-Polymorphic Homological Schur Multiplier $M(G) = H_2(G; \mathbb{Z})$ -/

namespace Group
section BarResolution
variable (G : Type u) [Group G]

/-- The inhomogeneous bar boundary $\partial_2 \colon C_2(G) \to C_1(G)$ sending
$[g_1 \mid g_2] \mapsto [g_2] - [g_1 g_2] + [g_1]$. -/
noncomputable def barD₂ : (G × G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.lsum ℤ fun g ↦ Finsupp.lsingle g.2 - Finsupp.lsingle (g.1 * g.2) + Finsupp.lsingle g.1

/-- Definitional expansion of `Group.barD₂`. -/
theorem barD₂_def :
    barD₂ G = Finsupp.lsum ℤ fun g : G × G ↦
      Finsupp.lsingle g.2 - Finsupp.lsingle (g.1 * g.2) + Finsupp.lsingle g.1 := by rfl

/-- The inhomogeneous bar boundary $\partial_3 \colon C_3(G) \to C_2(G)$ sending
$[g_1 \mid g_2 \mid g_3] \mapsto [g_2 \mid g_3] - [g_1 g_2 \mid g_3] + [g_1 \mid g_2 g_3]
- [g_1 \mid g_2]$. -/
noncomputable def barD₃ : (G × G × G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
  Finsupp.lsum ℤ fun g ↦
    Finsupp.lsingle (g.2.1, g.2.2) - Finsupp.lsingle (g.1 * g.2.1, g.2.2) +
      Finsupp.lsingle (g.1, g.2.1 * g.2.2) - Finsupp.lsingle (g.1, g.2.1)

/-- Definitional expansion of `Group.barD₃`. -/
theorem barD₃_def :
    barD₃ G = Finsupp.lsum ℤ fun g : G × G × G ↦
      Finsupp.lsingle (g.2.1, g.2.2) - Finsupp.lsingle (g.1 * g.2.1, g.2.2) +
        Finsupp.lsingle (g.1, g.2.1 * g.2.2) - Finsupp.lsingle (g.1, g.2.1) := by rfl

variable {G} in
@[simp, grind =]
theorem barD₂_single (g₁ g₂ : G) (n : ℤ) :
    barD₂ G (Finsupp.single (g₁, g₂) n) =
      Finsupp.single g₂ n - Finsupp.single (g₁ * g₂) n + Finsupp.single g₁ n := by
  simp [barD₂]

variable {G} in
@[simp, grind =]
theorem barD₃_single (g₁ g₂ g₃ : G) (n : ℤ) :
    barD₃ G (Finsupp.single (g₁, g₂, g₃) n) =
      Finsupp.single (g₂, g₃) n - Finsupp.single (g₁ * g₂, g₃) n +
        Finsupp.single (g₁, g₂ * g₃) n - Finsupp.single (g₁, g₂) n := by
  simp [barD₃]

/-- The bar boundary operators satisfy $\partial_2 \circ \partial_3 = 0$. -/
@[simp]
theorem barD₂_comp_barD₃ : (barD₂ G).comp (barD₃ G) = 0 := by
  refine Finsupp.lhom_ext fun ⟨g₁, g₂, g₃⟩ n ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, barD₃_single, map_sub, map_add,
    barD₂_single, mul_assoc, LinearMap.zero_apply]
  abel

variable {G} in
@[simp]
theorem barD₂_barD₃ (x : G × G × G →₀ ℤ) : barD₂ G (barD₃ G x) = 0 :=
  DFunLike.congr_fun (barD₂_comp_barD₃ G) x

variable {G} in
/-- Every $2$-boundary in $\mathrm{im}(\partial_3)$ is a $2$-cycle in $\ker(\partial_2)$. -/
theorem range_barD₃_le_ker_barD₂ : LinearMap.range (barD₃ G) ≤ LinearMap.ker (barD₂ G) := by
  rintro _ ⟨x, rfl⟩; exact barD₂_barD₃ x

variable {G} in
/-- When $G$ is perfect, $\partial_2 \colon C_2(G) \to C_1(G)$ is surjective. -/
theorem barD₂_surjective [IsPerfect G] : Function.Surjective (barD₂ G) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  let Q := (G →₀ ℤ) ⧸ LinearMap.range (barD₂ G)
  let q : (G →₀ ℤ) →ₗ[ℤ] Q := Submodule.mkQ (LinearMap.range (barD₂ G))
  let θ : G →* Multiplicative Q :=
    { toFun g := Multiplicative.ofAdd (q (Finsupp.single g 1))
      map_one' := by
        have h1 : Finsupp.single (1 : G) 1 ∈ LinearMap.range (barD₂ G) :=
          ⟨Finsupp.single (1, 1) 1, by simp⟩
        change Multiplicative.ofAdd (q (Finsupp.single 1 1)) = 1
        have hq1 : q (Finsupp.single 1 1) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h1
        rw [hq1, ofAdd_zero]
      map_mul' g₁ g₂ := by
        have hm : Finsupp.single g₂ 1 - Finsupp.single (g₁ * g₂) 1 + Finsupp.single g₁ 1 ∈
            LinearMap.range (barD₂ G) := ⟨Finsupp.single (g₁, g₂) 1, barD₂_single g₁ g₂ 1⟩
        have hq0 : q (Finsupp.single g₂ 1 - Finsupp.single (g₁ * g₂) 1 + Finsupp.single g₁ 1) =
            0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
        rw [map_add, map_sub] at hq0
        have heq : q (Finsupp.single (g₁ * g₂) 1) =
            q (Finsupp.single g₁ 1) + q (Finsupp.single g₂ 1) := sub_eq_zero.mp (by
          calc q (Finsupp.single (g₁ * g₂) 1) - (q (Finsupp.single g₁ 1) + q (Finsupp.single g₂ 1))
              = -(q (Finsupp.single g₂ 1) - q (Finsupp.single (g₁ * g₂) 1) +
                  q (Finsupp.single g₁ 1)) := by abel
            _ = 0 := by rw [hq0, neg_zero])
        change Multiplicative.ofAdd (q (Finsupp.single (g₁ * g₂) 1)) = _; rw [heq, ofAdd_add] }
  have hθ : θ = 1 := by
    have hker : commutator G ≤ θ.ker := by
      rw [commutator_eq_closure, closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    rw [IsPerfect.commutator_eq_top, top_le_iff] at hker
    ext g; exact MonoidHom.mem_ker.mp (hker ▸ mem_top g)
  have hsingle (g : G) : Finsupp.single g (1 : ℤ) ∈ LinearMap.range (barD₂ G) :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (barD₂ G))).mp
      (Multiplicative.ofAdd.injective (DFunLike.congr_fun hθ g))
  intro x _
  refine Finsupp.induction x (zero_mem _) fun g n f _ _ hf ↦ add_mem ?_ hf
  have hn : Finsupp.single g n = n • Finsupp.single g (1 : ℤ) := by simp
  rw [hn]; exact Submodule.smul_mem _ n (hsingle g)

/-- The **homological Schur multiplier** $M(G) = H_2(G; \mathbb{Z}) = \ker(\partial_2) /
\mathrm{im}(\partial_3)$ of a group $G : \mathrm{Type}\ u$. -/
@[expose]
def SchurMultiplier : Type u :=
  ↥(LinearMap.ker (barD₂ G)) ⧸
    (LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype

/-- Additive abelian group structure on the Schur multiplier $M(G)$. -/
noncomputable instance SchurMultiplier.instAddCommGroup : AddCommGroup (SchurMultiplier G) :=
  Submodule.Quotient.addCommGroup _

/-- Integral module structure on the Schur multiplier $M(G)$. -/
noncomputable instance SchurMultiplier.instModuleInt : Module ℤ (SchurMultiplier G) :=
  Submodule.Quotient.module _

end BarResolution

namespace SchurMultiplier
section QuotientAPI
variable {G : Type u} [Group G]

/-- The canonical $\mathbb{Z}$-linear quotient projection $\ker(\partial_2) \to M(G)$. -/
noncomputable def mk : ↥(LinearMap.ker (barD₂ G)) →ₗ[ℤ] SchurMultiplier G :=
  Submodule.mkQ ((LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype)

/-- Defining expression for `Group.SchurMultiplier.mk`. -/
theorem mk_def :
    mk (G := G) =
      Submodule.mkQ ((LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype) := by rfl

/-- The quotient projection $\ker(\partial_2) \to M(G)$ is surjective. -/
theorem mk_surjective : Function.Surjective (mk (G := G)) := Submodule.mkQ_surjective _

@[simp, grind =]
theorem mk_eq_zero_iff {z : ↥(LinearMap.ker (barD₂ G))} :
    mk z = 0 ↔ (z : G × G →₀ ℤ) ∈ LinearMap.range (barD₃ G) :=
  Submodule.Quotient.mk_eq_zero
    ((LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype)

/-- Two $2$-cycles define the same class in $M(G)$ if and only if their difference lies in
$\mathrm{im}(\partial_3)$. -/
theorem mk_eq_mk_iff {z₁ z₂ : ↥(LinearMap.ker (barD₂ G))} :
    mk z₁ = mk z₂ ↔ (z₁ : G × G →₀ ℤ) - z₂ ∈ LinearMap.range (barD₃ G) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- Two additive homomorphisms out of `Group.SchurMultiplier G` agreeing on all $2$-cycles are
equal. -/
@[ext]
theorem addMonoidHom_ext {A : Type*} [AddGroup A] {f₁ f₂ : SchurMultiplier G →+ A}
    (h : ∀ z : ↥(LinearMap.ker (barD₂ G)), f₁ (mk z) = f₂ (mk z)) : f₁ = f₂ := by
  ext x; obtain ⟨z, rfl⟩ := mk_surjective x; exact h z

end QuotientAPI
end SchurMultiplier

section BridgeH2

private theorem d₂₁_trivial_eq_barD₂ (G : Type) [Group G] :
    (groupHomology.d₂₁ (Rep.trivial ℤ G ℤ)).hom = barD₂ G := by
  refine Finsupp.lhom_ext fun g a ↦ ?_
  simpa [barD₂] using groupHomology.d₂₁_single (A := Rep.trivial ℤ G ℤ) g a

private theorem d₃₂_trivial_eq_barD₃ (G : Type) [Group G] :
    (groupHomology.d₃₂ (Rep.trivial ℤ G ℤ)).hom = barD₃ G := by
  refine Finsupp.lhom_ext fun g a ↦ ?_
  simpa [barD₃] using groupHomology.d₃₂_single (A := Rep.trivial ℤ G ℤ) g a

/-- For $G : \mathrm{Type}\ 0$, `LinearMap.ker (barD₂ G)` equals Mathlib's $2$-cycles. -/
theorem ker_barD₂_eq_cycles₂ (G : Type) [Group G] :
    LinearMap.ker (barD₂ G) = groupHomology.cycles₂ (Rep.trivial ℤ G ℤ) := by
  rw [groupHomology.cycles₂, d₂₁_trivial_eq_barD₂]

/-- For $G : \mathrm{Type}\ 0$, `LinearMap.range (barD₃ G)` equals Mathlib's $2$-boundaries. -/
theorem range_barD₃_eq_boundaries₂ (G : Type) [Group G] :
    LinearMap.range (barD₃ G) = groupHomology.boundaries₂ (Rep.trivial ℤ G ℤ) := by
  rw [groupHomology.boundaries₂, d₃₂_trivial_eq_barD₃]

/-- For $G : \mathrm{Type}\ 0$, `Group.SchurMultiplier G` is canonically additively isomorphic to
Mathlib's `groupHomology.H2 (Rep.trivial ℤ G ℤ)`. -/
noncomputable def schurMultiplierAddEquivH2 (G : Type) [Group G] :
    SchurMultiplier G ≃+ groupHomology.H2 (Rep.trivial ℤ G ℤ) := by
  let A := Rep.trivial ℤ G ℤ
  let eC : ↥(LinearMap.ker (barD₂ G)) ≃ₗ[ℤ] ↥(groupHomology.cycles₂ A) :=
    LinearEquiv.ofEq _ _ (ker_barD₂_eq_cycles₂ G)
  let f : ↥(LinearMap.ker (barD₂ G)) →ₗ[ℤ] groupHomology.H2 A :=
    (groupHomology.H2π A).hom.comp eC.toLinearMap
  have hf_surj : Function.Surjective f := fun y ↦ by
    induction y using groupHomology.H2_induction_on with
    | h z =>
      refine ⟨eC.symm z, ?_⟩
      simp only [f, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.apply_symm_apply]
  have hf_ker : (LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype =
      LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_comap, Submodule.coe_subtype, range_barD₃_eq_boundaries₂,
      LinearMap.mem_ker, f, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
    exact (groupHomology.H2π_eq_zero_iff (A := A) (eC x)).symm
  exact ((Submodule.quotEquivOfEq _ _ hf_ker).trans
    (f.quotKerEquivOfSurjective hf_surj)).toAddEquiv

@[simp]
theorem schurMultiplierAddEquivH2_mk (G : Type) [Group G] (z : ↥(LinearMap.ker (barD₂ G))) :
    schurMultiplierAddEquivH2 G (SchurMultiplier.mk z) =
      groupHomology.H2π (Rep.trivial ℤ G ℤ) ⟨z.val, ker_barD₂_eq_cycles₂ G ▸ z.property⟩ := by rfl

@[simp]
theorem schurMultiplierAddEquivH2_symm_H2π (G : Type) [Group G]
    (z : ↥(groupHomology.cycles₂ (Rep.trivial ℤ G ℤ))) :
    (schurMultiplierAddEquivH2 G).symm (groupHomology.H2π (Rep.trivial ℤ G ℤ) z) =
      SchurMultiplier.mk ⟨z.val, (ker_barD₂_eq_cycles₂ G).symm ▸ z.property⟩ := by
  apply (schurMultiplierAddEquivH2 G).injective
  rw [AddEquiv.apply_symm_apply, schurMultiplierAddEquivH2_mk]

end BridgeH2
end Group

/-! ## 2. Canonical Schur Transgression and Universal Central Kernel Identification -/

namespace MonoidHom
namespace IsCentralExtension
section Transgression
variable {G : Type u} [Group G] {E : Type v} [Group E] {p : E →* G}

/-- The central kernel $\ker(p)$ of a central extension equipped with its `CommGroup` structure. -/
@[expose, instance_reducible]
def kerCommGroup (hp : p.IsCentralExtension) : CommGroup ↥p.ker :=
  { (inferInstance : Group ↥p.ker) with
    mul_comm := fun a b ↦ Subtype.ext (mem_center_iff.mp (hp.ker_le_center b.property) a.val) }

/-- The factor-set element $s(g_1) s(g_2) s(g_1 g_2)^{-1} \in \ker(p)$ of a section $s$. -/
def sectionFactor (s : G → E) (hs : ∀ g, p (s g) = g) (g₁ g₂ : G) : ↥p.ker :=
  ⟨s g₁ * s g₂ * (s (g₁ * g₂))⁻¹, by
    rw [mem_ker, map_mul, map_mul, map_inv, hs, hs, hs, mul_inv_cancel]⟩

@[simp]
theorem coe_sectionFactor (s : G → E) (hs : ∀ g, p (s g) = g) (g₁ g₂ : G) :
    (sectionFactor s hs g₁ g₂ : E) = s g₁ * s g₂ * (s (g₁ * g₂))⁻¹ := by rfl

private theorem sectionFactor_cocycle (hp : p.IsCentralExtension) (s : G → E)
    (hs : ∀ g, p (s g) = g) (g₁ g₂ g₃ : G) :
    sectionFactor s hs g₂ g₃ * sectionFactor s hs g₁ (g₂ * g₃) =
      sectionFactor s hs g₁ g₂ * sectionFactor s hs (g₁ * g₂) g₃ := by
  apply Subtype.ext; apply mul_right_cancel (b := s (g₁ * g₂ * g₃))
  have hmul (a b : G) : (sectionFactor s hs a b : E) * s (a * b) = s a * s b :=
    inv_mul_cancel_right (s a * s b) (s (a * b))
  have hcen : Commute (sectionFactor s hs g₂ g₃ : E) (s g₁) :=
    (mem_center_iff.mp (hp.ker_le_center (sectionFactor s hs g₂ g₃).property) (s g₁)).symm
  calc ((sectionFactor s hs g₂ g₃ * sectionFactor s hs g₁ (g₂ * g₃) : ↥p.ker) : E) *
          s (g₁ * g₂ * g₃)
      = (sectionFactor s hs g₂ g₃ : E) *
          ((sectionFactor s hs g₁ (g₂ * g₃) : E) * s (g₁ * (g₂ * g₃))) := by
        simp only [Subgroup.coe_mul, mul_assoc]
    _ = ((sectionFactor s hs g₂ g₃ : E) * s g₁) * s (g₂ * g₃) := by rw [hmul, mul_assoc]
    _ = s g₁ * ((sectionFactor s hs g₂ g₃ : E) * s (g₂ * g₃)) := by rw [hcen.eq, mul_assoc]
    _ = ((sectionFactor s hs g₁ g₂ : E) * s (g₁ * g₂)) * s g₃ := by rw [hmul, ← mul_assoc, hmul]
    _ = (sectionFactor s hs g₁ g₂ : E) * (s (g₁ * g₂) * s g₃) := by rw [mul_assoc]
    _ = (sectionFactor s hs g₁ g₂ : E) *
          ((sectionFactor s hs (g₁ * g₂) g₃ : E) * s ((g₁ * g₂) * g₃)) := by rw [← hmul]
    _ = ((sectionFactor s hs g₁ g₂ * sectionFactor s hs (g₁ * g₂) g₃ : ↥p.ker) : E) *
          s (g₁ * g₂ * g₃) := by simp only [Subgroup.coe_mul, mul_assoc]

/-- Given a central extension $p \colon E \to G$ and a set-theoretic section $s \colon G \to E$,
`sectionChainMap` is the additive map $\Phi_s \colon C_2(G) \to \mathrm{Additive}(\ker(p))$
sending $[g_1 \mid g_2] \mapsto s(g_1) s(g_2) s(g_1 g_2)^{-1}$. -/
noncomputable def sectionChainMap (hp : p.IsCentralExtension) (s : G → E)
    (hs : ∀ g, p (s g) = g) : (G × G →₀ ℤ) →+ Additive ↥p.ker :=
  let : CommGroup ↥p.ker := kerCommGroup hp
  Finsupp.liftAddHom fun q : G × G ↦
    zmultiplesHom (Additive ↥p.ker) (Additive.ofMul (sectionFactor s hs q.1 q.2))

/-- Defining expression for `MonoidHom.IsCentralExtension.sectionChainMap`. -/
theorem sectionChainMap_def (hp : p.IsCentralExtension) (s : G → E) (hs : ∀ g, p (s g) = g) :
    let : CommGroup ↥p.ker := kerCommGroup hp
    hp.sectionChainMap s hs =
      Finsupp.liftAddHom fun q : G × G ↦
        zmultiplesHom (Additive ↥p.ker) (Additive.ofMul (sectionFactor s hs q.1 q.2)) := by rfl

@[simp]
theorem coe_toMul_sectionChainMap_single (hp : p.IsCentralExtension) (s : G → E)
    (hs : ∀ g, p (s g) = g) (g₁ g₂ : G) (n : ℤ) :
    ((Additive.toMul (hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) n)) : ↥p.ker) : E) =
      (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) ^ n := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  have h : hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) n) =
      n • Additive.ofMul (sectionFactor s hs g₁ g₂) := by
    change (Finsupp.liftAddHom _) (Finsupp.single (g₁, g₂) n) = _
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  rw [h, toMul_zsmul, toMul_ofMul, Subgroup.coe_zpow, coe_sectionFactor]

@[simp]
theorem sectionChainMap_single_one (hp : p.IsCentralExtension) (s : G → E)
    (hs : ∀ g, p (s g) = g) (g₁ g₂ : G) :
    hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) 1) =
      Additive.ofMul (sectionFactor s hs g₁ g₂) := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  change (Finsupp.liftAddHom _) (Finsupp.single (g₁, g₂) 1) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

/-- When $s(1) = 1$, $\Phi_s([1 \mid g]) = 0$. -/
@[simp]
theorem sectionChainMap_single_one_left (hp : p.IsCentralExtension) {s : G → E}
    (hs : ∀ g, p (s g) = g) (hs1 : s 1 = 1) (g : G) (n : ℤ) :
    hp.sectionChainMap s hs (Finsupp.single (1, g) n) = 0 := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [coe_toMul_sectionChainMap_single, hs1, one_mul, one_mul, mul_inv_cancel, one_zpow]; rfl

/-- When $s(1) = 1$, $\Phi_s([g \mid 1]) = 0$. -/
@[simp]
theorem sectionChainMap_single_one_right (hp : p.IsCentralExtension) {s : G → E}
    (hs : ∀ g, p (s g) = g) (hs1 : s 1 = 1) (g : G) (n : ℤ) :
    hp.sectionChainMap s hs (Finsupp.single (g, 1) n) = 0 := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [coe_toMul_sectionChainMap_single, hs1, mul_one, mul_one, mul_inv_cancel, one_zpow]; rfl

/-- For every section $s \colon G \to E$, $\Phi_s$ vanishes on $\mathrm{im}(\partial_3)$. -/
@[simp]
theorem sectionChainMap_barD₃ (hp : p.IsCentralExtension) (s : G → E)
    (hs : ∀ g, p (s g) = g) (y : G × G × G →₀ ℤ) :
    hp.sectionChainMap s hs (Group.barD₃ G y) = 0 := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  have hcomp : (hp.sectionChainMap s hs).comp (Group.barD₃ G).toAddMonoidHom = 0 := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂, g₃⟩ ↦ AddMonoidHom.ext_int ?_
    change hp.sectionChainMap s hs (Group.barD₃ G (Finsupp.single (g₁, g₂, g₃) 1)) = 0
    rw [Group.barD₃_single, map_sub, map_add, map_sub, sectionChainMap_single_one,
      sectionChainMap_single_one, sectionChainMap_single_one, sectionChainMap_single_one]
    have hcoc := congrArg Additive.ofMul (sectionFactor_cocycle hp s hs g₁ g₂ g₃)
    simp only [ofMul_mul] at hcoc
    exact sub_eq_zero.mpr (by
      calc Additive.ofMul (sectionFactor s hs g₂ g₃) -
            Additive.ofMul (sectionFactor s hs (g₁ * g₂) g₃) +
            Additive.ofMul (sectionFactor s hs g₁ (g₂ * g₃)) =
            Additive.ofMul (sectionFactor s hs g₂ g₃) +
              Additive.ofMul (sectionFactor s hs g₁ (g₂ * g₃)) -
              Additive.ofMul (sectionFactor s hs (g₁ * g₂) g₃) := by abel
        _ = Additive.ofMul (sectionFactor s hs g₁ g₂) := by rw [hcoc]; abel)
  exact DFunLike.congr_fun hcomp y

/-- The $1$-cochain map $\Gamma_c \colon C_1(G) \to \mathrm{Additive}(\ker(p))$ sending
$[g] \mapsto c(g)$ for $c \colon G \to \ker(p)$. -/
noncomputable def cochainOneMap (hp : p.IsCentralExtension) (c : G → ↥p.ker) :
    (G →₀ ℤ) →+ Additive ↥p.ker :=
  let : CommGroup ↥p.ker := kerCommGroup hp
  Finsupp.liftAddHom fun g ↦ zmultiplesHom (Additive ↥p.ker) (Additive.ofMul (c g))

@[simp]
theorem cochainOneMap_single_one (hp : p.IsCentralExtension) (c : G → ↥p.ker) (g : G) :
    hp.cochainOneMap c (Finsupp.single g 1) = Additive.ofMul (c g) := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  change (Finsupp.liftAddHom _) (Finsupp.single g 1) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

/-- **Coboundary difference formula**: if $s'(g) = c(g) s(g)$ with $c \colon G \to \ker(p)$, then
$\Phi_{s'}(w) = \Phi_s(w) + \Gamma_c(\partial_2(w))$ for all $w \in C_2(G)$. -/
theorem sectionChainMap_eq_add_comp_barD₂ (hp : p.IsCentralExtension) {s s' : G → E}
    (hs : ∀ g, p (s g) = g) (hs' : ∀ g, p (s' g) = g) (c : G → ↥p.ker)
    (hc : ∀ g, s' g = (c g : E) * s g) (w : G × G →₀ ℤ) :
    hp.sectionChainMap s' hs' w =
      hp.sectionChainMap s hs w + hp.cochainOneMap c (Group.barD₂ G w) := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  have hhom : hp.sectionChainMap s' hs' =
      hp.sectionChainMap s hs + (hp.cochainOneMap c).comp (Group.barD₂ G).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
    change hp.sectionChainMap s' hs' (Finsupp.single (g₁, g₂) 1) =
      hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) 1) +
        hp.cochainOneMap c (Group.barD₂ G (Finsupp.single (g₁, g₂) 1))
    rw [Group.barD₂_single, map_add, map_sub, sectionChainMap_single_one,
      sectionChainMap_single_one, cochainOneMap_single_one, cochainOneMap_single_one,
      cochainOneMap_single_one]
    have hfac : sectionFactor s' hs' g₁ g₂ =
        sectionFactor s hs g₁ g₂ * (c g₂ * (c (g₁ * g₂))⁻¹ * c g₁) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_sectionFactor, hc, mul_inv_rev]
      have hc1 := mem_center_iff.mp (hp.ker_le_center (c g₁).property)
      have hc2 := mem_center_iff.mp (hp.ker_le_center (c g₂).property)
      have hcomm : (c g₁ : E) * (c g₂ : E) * ((c (g₁ * g₂))⁻¹ : E) =
          (c g₂ : E) * ((c (g₁ * g₂))⁻¹ : E) * (c g₁ : E) := by
        rw [mul_assoc (c g₁ : E), ← hc1 ((c g₂ : E) * ((c (g₁ * g₂))⁻¹ : E))]
      have hc12 : ((c g₁ : E) * (c g₂ : E)) * (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) =
          (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) * ((c g₁ : E) * (c g₂ : E)) := by
        rw [mul_assoc (c g₁ : E), ← hc2 _, ← mul_assoc, ← hc1 _, mul_assoc]
      calc (c g₁ : E) * s g₁ * ((c g₂ : E) * s g₂) * ((s (g₁ * g₂))⁻¹ * ((c (g₁ * g₂))⁻¹ : E))
          = (c g₁ : E) * (s g₁ * (c g₂ : E)) * s g₂ * (s (g₁ * g₂))⁻¹ *
              ((c (g₁ * g₂))⁻¹ : E) := by simp only [mul_assoc]
        _ = ((c g₁ : E) * (c g₂ : E)) * (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) *
              ((c (g₁ * g₂))⁻¹ : E) := by rw [hc2 (s g₁)]; simp only [mul_assoc]
        _ = (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) *
              ((c g₁ : E) * (c g₂ : E) * ((c (g₁ * g₂))⁻¹ : E)) := by rw [hc12, mul_assoc]
        _ = s g₁ * s g₂ * (s (g₁ * g₂))⁻¹ *
              ((c g₂ : E) * ((c (g₁ * g₂))⁻¹ : E) * (c g₁ : E)) := by rw [hcomm]
    rw [hfac, ofMul_mul, ofMul_mul, ofMul_mul, ofMul_inv]; abel
  exact DFunLike.congr_fun hhom w

/-- On $2$-cycles $z \in \ker(\partial_2)$, $\Phi_s(z)$ is independent of the section $s$. -/
theorem sectionChainMap_eq_on_ker_barD₂ (hp : p.IsCentralExtension) {s s' : G → E}
    (hs : ∀ g, p (s g) = g) (hs' : ∀ g, p (s' g) = g) {z : G × G →₀ ℤ}
    (hz : z ∈ LinearMap.ker (Group.barD₂ G)) :
    hp.sectionChainMap s hs z = hp.sectionChainMap s' hs' z := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  let c : G → ↥p.ker := fun g ↦
    ⟨s' g * (s g)⁻¹, by rw [mem_ker, map_mul, map_inv, hs', hs, mul_inv_cancel]⟩
  have hc (g : G) : s' g = (c g : E) * s g := (inv_mul_cancel_right (s' g) (s g)).symm
  rw [hp.sectionChainMap_eq_add_comp_barD₂ hs hs' c hc z, LinearMap.mem_ker.mp hz, map_zero,
    add_zero]

/-- **Canonical Schur transgression homomorphism** $\tau_E \colon M(G) \to \ker(p)$ of a central
extension $p \colon E \to G$, induced by the section-independent restriction of $\Phi_s$ to
$\ker(\partial_2)$ modulo $\mathrm{im}(\partial_3)$. -/
noncomputable def schurTransgression (hp : p.IsCentralExtension) :
    Multiplicative (Group.SchurMultiplier G) →* ↥p.ker := by
  let : CommGroup ↥p.ker := kerCommGroup hp
  let s : G → E := Function.surjInv hp.surjective
  have hs : ∀ g, p (s g) = g := Function.surjInv_eq hp.surjective
  let ψ : ↥(LinearMap.ker (Group.barD₂ G)) →ₗ[ℤ] Additive ↥p.ker :=
    ((hp.sectionChainMap s hs).comp
      (LinearMap.ker (Group.barD₂ G)).toAddSubgroup.subtype).toIntLinearMap
  have hker : (LinearMap.range (Group.barD₃ G)).comap (LinearMap.ker (Group.barD₂ G)).subtype ≤
      LinearMap.ker ψ := by
    rintro z ⟨y, hy⟩
    change hp.sectionChainMap s hs z.val = 0
    have hy' : Group.barD₃ G y = z.val := hy
    rw [← hy']; exact hp.sectionChainMap_barD₃ s hs y
  let descLin : Group.SchurMultiplier G →ₗ[ℤ] Additive ↥p.ker := Submodule.liftQ _ ψ hker
  exact
    { toFun x := Additive.toMul (descLin (Multiplicative.toAdd x))
      map_one' := by change Additive.toMul (descLin 0) = 1; rw [map_zero, toMul_zero]
      map_mul' x y := by
        change Additive.toMul (descLin (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add, toMul_add] }

/-- Evaluating `schurTransgression` on the class of $z \in \ker(\partial_2)$ agrees with
$\Phi_s(z)$ for **every** set-theoretic section $s \colon G \to E$. -/
theorem schurTransgression_ofAdd_mk (hp : p.IsCentralExtension) {s : G → E}
    (hs : ∀ g, p (s g) = g) (z : ↥(LinearMap.ker (Group.barD₂ G))) :
    hp.schurTransgression (Multiplicative.ofAdd (Group.SchurMultiplier.mk z)) =
      Additive.toMul (hp.sectionChainMap s hs z.val) := by
  have hdef : hp.schurTransgression (Multiplicative.ofAdd (Group.SchurMultiplier.mk z)) =
      Additive.toMul (hp.sectionChainMap (Function.surjInv hp.surjective)
        (Function.surjInv_eq hp.surjective) z.val) := by rfl
  rw [hdef, hp.sectionChainMap_eq_on_ker_barD₂ (Function.surjInv_eq hp.surjective) hs z.property]

end Transgression

section Naturality
variable {G : Type u} [Group G] {E₁ : Type u₁} [Group E₁] {E₂ : Type u₂} [Group E₂]
  {p₁ : E₁ →* G} {p₂ : E₂ →* G}

/-- **Naturality of the Schur transgression** along a morphism $\varphi$ over $G$. -/
theorem map_schurTransgression (hp₁ : p₁.IsCentralExtension) (hp₂ : p₂.IsCentralExtension)
    {φ : E₁ →* E₂} (hφ : p₂.comp φ = p₁) (x : Multiplicative (Group.SchurMultiplier G)) :
    φ (hp₁.schurTransgression x) = (hp₂.schurTransgression x : E₂) := by
  obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) :=
    Multiplicative.toAdd.injective (by simpa using hz.symm)
  rw [hx]
  let s₁ : G → E₁ := Function.surjInv hp₁.surjective
  have hs₁ : ∀ g, p₁ (s₁ g) = g := Function.surjInv_eq hp₁.surjective
  let s₂ : G → E₂ := fun g ↦ φ (s₁ g)
  have hs₂ : ∀ g, p₂ (s₂ g) = g := fun g ↦ by change (p₂.comp φ) (s₁ g) = g; rw [hφ, hs₁]
  rw [hp₁.schurTransgression_ofAdd_mk hs₁ z, hp₂.schurTransgression_ofAdd_mk hs₂ z]
  let : CommGroup ↥p₁.ker := kerCommGroup hp₁
  let : CommGroup ↥p₂.ker := kerCommGroup hp₂
  have hφ_ker (k : ↥p₁.ker) : φ k ∈ p₂.ker := by rw [mem_ker, ← comp_apply, hφ]; exact k.property
  let φKer : Additive ↥p₁.ker →+ Additive ↥p₂.ker :=
    AddMonoidHom.toMultiplicative.symm ((φ.comp p₁.ker.subtype).codRestrict p₂.ker hφ_ker)
  have hchain : hp₂.sectionChainMap s₂ hs₂ = φKer.comp (hp₁.sectionChainMap s₁ hs₁) := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
    change hp₂.sectionChainMap s₂ hs₂ (Finsupp.single (g₁, g₂) 1) =
      φKer (hp₁.sectionChainMap s₁ hs₁ (Finsupp.single (g₁, g₂) 1))
    rw [sectionChainMap_single_one, sectionChainMap_single_one]
    apply Additive.toMul.injective; apply Subtype.ext
    change s₂ g₁ * s₂ g₂ * (s₂ (g₁ * g₂))⁻¹ = φ (s₁ g₁ * s₁ g₂ * (s₁ (g₁ * g₂))⁻¹)
    simp [s₂]
  rw [DFunLike.congr_fun hchain z.val]; rfl

/-- Bundled `MonoidHom` naturality of `schurTransgression` along $\varphi$ over $G$. -/
theorem subtype_comp_schurTransgression_eq (hp₁ : p₁.IsCentralExtension)
    (hp₂ : p₂.IsCentralExtension) {φ : E₁ →* E₂} (hφ : p₂.comp φ = p₁) :
    p₂.ker.subtype.comp hp₂.schurTransgression =
      φ.comp (p₁.ker.subtype.comp hp₁.schurTransgression) :=
  MonoidHom.ext fun x ↦ (hp₁.map_schurTransgression hp₂ hφ x).symm

end Naturality
end IsCentralExtension

namespace IsUniversalCentralExtension
section SchurIdentification

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- Existence of a normalized $\mathbb{Z}$-linear splitting $\sigma \colon C_1(G) \to C_2(G)$ of
$\partial_2$ and the associated cycle retraction $\Pi \colon C_2(G) \to M(G)$ for perfect $G$. -/
private theorem exists_barD₂_splitting_retraction (G : Type u) [Group G] [Group.IsPerfect G] :
    ∃ (σ : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ)) (πRetr : (G × G →₀ ℤ) →ₗ[ℤ] Group.SchurMultiplier G)
      (hmem : ∀ w : G × G →₀ ℤ, w - σ (Group.barD₂ G w) ∈ LinearMap.ker (Group.barD₂ G)),
      σ (Finsupp.single 1 1) = Finsupp.single (1, 1) 1 ∧
      (∀ w, πRetr w = Group.SchurMultiplier.mk ⟨w - σ (Group.barD₂ G w), hmem w⟩) ∧
      (∀ z : ↥(LinearMap.ker (Group.barD₂ G)), πRetr z.val = Group.SchurMultiplier.mk z) ∧
      (∀ y, πRetr (Group.barD₃ G y) = 0) ∧
      πRetr (Finsupp.single (1, 1) 1) = 0 := by
  classical
  let σ₀ : G → (G × G →₀ ℤ) := fun g ↦
    if g = 1 then Finsupp.single (1, 1) 1 else (Group.barD₂_surjective (Finsupp.single g 1)).choose
  have hσ₀_one : σ₀ 1 = Finsupp.single (1, 1) 1 := by simp [σ₀]
  have hσ₀ (g : G) : Group.barD₂ G (σ₀ g) = Finsupp.single g 1 := by
    by_cases hg : g = 1
    · subst hg; simp [hσ₀_one]
    · simp only [σ₀, hg, ↓reduceIte]
      exact (Group.barD₂_surjective (Finsupp.single g 1)).choose_spec
  let σ : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
    Finsupp.lsum ℤ fun g ↦ LinearMap.toSpanSingleton ℤ (G × G →₀ ℤ) (σ₀ g)
  have hσ_single (g : G) (n : ℤ) : σ (Finsupp.single g n) = n • σ₀ g := by simp [σ]
  have hbarD₂_σ : (Group.barD₂ G).comp σ = LinearMap.id := by
    refine Finsupp.lhom_ext fun g n ↦ ?_; simp [hσ_single, hσ₀]
  have hmem (w : G × G →₀ ℤ) : w - σ (Group.barD₂ G w) ∈ LinearMap.ker (Group.barD₂ G) := by
    rw [LinearMap.mem_ker, map_sub]
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, sub_eq_zero] using
      (DFunLike.congr_fun hbarD₂_σ (Group.barD₂ G w)).symm
  let πRetr : (G × G →₀ ℤ) →ₗ[ℤ] Group.SchurMultiplier G :=
    Group.SchurMultiplier.mk.comp
      ((LinearMap.id - σ.comp (Group.barD₂ G)).codRestrict (LinearMap.ker (Group.barD₂ G)) hmem)
  refine ⟨σ, πRetr, hmem, by rw [hσ_single, one_smul, hσ₀_one], fun _ ↦ rfl, fun z ↦ ?_,
    fun y ↦ ?_, ?_⟩
  · change Group.SchurMultiplier.mk ⟨z.val - σ (Group.barD₂ G z.val), _⟩ = _
    congr 1; apply Subtype.ext; simp [LinearMap.mem_ker.mp z.property]
  · refine Group.SchurMultiplier.mk_eq_zero_iff.mpr ?_
    change Group.barD₃ G y - σ (Group.barD₂ G (Group.barD₃ G y)) ∈ LinearMap.range (Group.barD₃ G)
    rw [Group.barD₂_barD₃, map_zero, sub_zero]; exact ⟨y, rfl⟩
  · refine Group.SchurMultiplier.mk_eq_zero_iff.mpr ?_
    change Finsupp.single ((1 : G), (1 : G)) 1 -
      σ (Group.barD₂ G (Finsupp.single (1, 1) 1)) ∈ LinearMap.range (Group.barD₃ G)
    rw [Group.barD₂_single, one_mul, sub_self, zero_add, hσ_single, one_smul, hσ₀_one, sub_self]
    exact zero_mem _

variable {G : Type u} [Group G] {U : Type v} [Group U] {u : U →* G}

private theorem injective_schurTransgression [Group.IsPerfect G]
    (hu : u.IsUniversalCentralExtension.{max u v}) :
    Function.Injective hu.isCentralExtension.schurTransgression := by
  obtain ⟨_, πRetr, _, _, _, hretr_cycle, hretr_barD₃, hretr_one_one⟩ :=
    exists_barD₂_splitting_retraction G
  let M : Type u := Multiplicative (Group.SchurMultiplier G)
  let α₀ : TauCeti.FactorSet G M :=
    { toFun p := Multiplicative.ofAdd (πRetr (Finsupp.single p 1))
      isMulCocycle₂' g h j := by
        rw [TauCeti.trivialMulDistribMulAction_smul]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        have h0 := hretr_barD₃ (Finsupp.single (g, h, j) 1)
        rw [Group.barD₃_single, map_sub, map_add, map_sub] at h0
        exact sub_eq_zero.mp (by
          calc πRetr (Finsupp.single (g * h, j) 1) + πRetr (Finsupp.single (g, h) 1) -
                (πRetr (Finsupp.single (h, j) 1) + πRetr (Finsupp.single (g, h * j) 1)) =
                -(πRetr (Finsupp.single (h, j) 1) - πRetr (Finsupp.single (g * h, j) 1) +
                  πRetr (Finsupp.single (g, h * j) 1) - πRetr (Finsupp.single (g, h) 1)) := by abel
            _ = 0 := by rw [h0, neg_zero])
      map_one_one' := by
        change Multiplicative.ofAdd (πRetr (Finsupp.single (1, 1) 1)) = 1
        rw [hretr_one_one, ofAdd_zero] }
  let pHom : α₀.Extension →* G := TauCeti.FactorSet.rightHom α₀
  have hpHom : pHom.IsCentralExtension :=
    ⟨TauCeti.FactorSet.rightHom_surjective α₀, by
      rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]
      exact α₀.range_inl_le_center_iff.mpr TauCeti.trivialMulDistribMulAction_smul⟩
  let eLift : ULift.{v} α₀.Extension ≃* α₀.Extension := MulEquiv.ulift
  have hpLift : (pHom.comp eLift.toMonoidHom).IsCentralExtension :=
    hpHom.congr eLift.symm (MulEquiv.refl G)
      (by ext x; exact congrArg pHom (eLift.apply_symm_apply x))
  let ψ : U →* α₀.Extension := eLift.toMonoidHom.comp (hu.lift hpLift)
  have hψ : pHom.comp ψ = u := by rw [← comp_assoc]; exact hu.comp_lift hpLift
  let s₀ : G → α₀.Extension := fun g ↦ α₀.canonicalSection g
  have hs₀ : ∀ g, pHom (s₀ g) = g := fun g ↦ by simp [pHom, s₀]
  have hτ_hom (x : M) : (hpHom.schurTransgression x : α₀.Extension) =
      TauCeti.FactorSet.inl α₀ x := by
    obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
    have hx : x = Multiplicative.ofAdd (Group.SchurMultiplier.mk z) :=
      Multiplicative.toAdd.injective (by simpa using hz.symm)
    rw [hx, hpHom.schurTransgression_ofAdd_mk hs₀ z]
    let : CommGroup ↥pHom.ker := IsCentralExtension.kerCommGroup hpHom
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
      rw [IsCentralExtension.sectionChainMap_single_one]
      apply Additive.toMul.injective; apply Subtype.ext
      rw [toMul_ofMul, IsCentralExtension.coe_sectionFactor]
      change s₀ g₁ * s₀ g₂ * (s₀ (g₁ * g₂))⁻¹ =
        TauCeti.FactorSet.inl α₀ (Multiplicative.ofAdd (πRetr (Finsupp.single (g₁, g₂) 1)))
      have hsec := congrArg (· * (α₀.canonicalSection (g₁ * g₂))⁻¹) (α₀.canonicalSection_mul g₁ g₂)
      rw [mul_inv_cancel_right] at hsec
      exact hsec
    rw [DFunLike.congr_fun hchain z.val]
    change ((Additive.toMul (inlAdd (πRetr z.val)) : ↥pHom.ker) : α₀.Extension) = _
    rw [hretr_cycle z]; rfl
  exact fun x₁ x₂ h12 ↦ TauCeti.FactorSet.inl_injective α₀ (by
    rw [← hτ_hom x₁, ← hτ_hom x₂, ← hu.isCentralExtension.map_schurTransgression hpHom hψ x₁,
      ← hu.isCentralExtension.map_schurTransgression hpHom hψ x₂, h12])

/-- Given a perfect group $G$ and a universal central extension $u \colon U \to G$, the canonical
Schur transgression $\tau_U \colon M(G) \to \ker(u)$ is bijective. -/
theorem bijective_schurTransgression [Group.IsPerfect G]
    (hu : u.IsUniversalCentralExtension.{max u v}) :
    Function.Bijective hu.isCentralExtension.schurTransgression := by
  classical
  have hU_perf : Group.IsPerfect U := hu.isPerfect
  obtain ⟨σ, πRetr, hmem_ker, hσ_one, hretr_apply, _, _, _⟩ :=
    exists_barD₂_splitting_retraction G
  refine ⟨hu.injective_schurTransgression, ?_⟩
  let : CommGroup ↥u.ker := IsCentralExtension.kerCommGroup hu.isCentralExtension
  let s : G → U := fun g ↦
    if g = 1 then 1 else Function.surjInv hu.isCentralExtension.surjective g
  have hs1 : s 1 = 1 := by simp [s]
  have hs (g : G) : u (s g) = g := by
    by_cases hg : g = 1
    · subst hg; simp [hs1]
    · simp only [s, hg, ↓reduceIte]; exact Function.surjInv_eq hu.isCentralExtension.surjective g
  let c : G → ↥u.ker := fun g ↦
    (Additive.toMul (hu.isCentralExtension.sectionChainMap s hs (σ (Finsupp.single g 1))))⁻¹
  have hc1 : c 1 = 1 := by
    simp only [c, hσ_one, hu.isCentralExtension.sectionChainMap_single_one_left hs hs1,
      toMul_zero, inv_one]
  let s' : G → U := fun g ↦ (c g : U) * s g
  have hs' (g : G) : u (s' g) = g := by
      simp only [s', map_mul, mem_ker.mp (c g).property, one_mul, hs]
  have hs'1 : s' 1 = 1 := by simp [s', hc1, hs1]
  have hfs' (g₁ g₂ : G) : s' g₁ * s' g₂ * (s' (g₁ * g₂))⁻¹ =
      (hu.isCentralExtension.schurTransgression
        (Multiplicative.ofAdd (πRetr (Finsupp.single (g₁, g₂) 1))) : U) := by
    have hcob := hu.isCentralExtension.sectionChainMap_eq_add_comp_barD₂ hs hs' c
      (fun _ ↦ rfl) (Finsupp.single (g₁, g₂) 1)
    have hΓ_eq : hu.isCentralExtension.cochainOneMap c =
        -(hu.isCentralExtension.sectionChainMap s hs).comp σ.toAddMonoidHom := by
      refine Finsupp.addHom_ext' fun g ↦ AddMonoidHom.ext_int ?_
      change hu.isCentralExtension.cochainOneMap c (Finsupp.single g 1) =
        -(hu.isCentralExtension.sectionChainMap s hs (σ (Finsupp.single g 1)))
      rw [IsCentralExtension.cochainOneMap_single_one]; simp [c]
    have hval : hu.isCentralExtension.sectionChainMap s' hs' (Finsupp.single (g₁, g₂) 1) =
        hu.isCentralExtension.sectionChainMap s hs
          (Finsupp.single (g₁, g₂) 1 - σ (Group.barD₂ G (Finsupp.single (g₁, g₂) 1))) := by
      rw [hcob, hΓ_eq, AddMonoidHom.neg_apply, AddMonoidHom.coe_comp,
        LinearMap.toAddMonoidHom_coe, Function.comp_apply, map_sub, sub_eq_add_neg]
    rw [hretr_apply, hu.isCentralExtension.schurTransgression_ofAdd_mk hs, ← hval,
      hu.isCentralExtension.sectionChainMap_single_one, toMul_ofMul,
      IsCentralExtension.coe_sectionFactor]
  let K₀ : Subgroup U := hu.isCentralExtension.schurTransgression.range.map u.ker.subtype
  have hK₀_cen : K₀ ≤ center U := by
    rintro _ ⟨k, -, rfl⟩; exact hu.isCentralExtension.ker_le_center k.property
  have hK₀_ker : K₀ ≤ u.ker := by rintro _ ⟨k, -, rfl⟩; exact k.property
  have hfs'_mem (g₁ g₂ : G) : s' g₁ * s' g₂ * (s' (g₁ * g₂))⁻¹ ∈ K₀ := by
    rw [hfs' g₁ g₂]
    exact ⟨_, ⟨Multiplicative.ofAdd (πRetr (Finsupp.single (g₁, g₂) 1)), rfl⟩, rfl⟩
  let U₀ : Subgroup U :=
    { carrier := { x : U | ∃ k ∈ K₀, ∃ g : G, x = k * s' g }
      one_mem' := ⟨1, one_mem K₀, 1, by simp [hs'1]⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, hk₁, g₁, rfl⟩ ⟨k₂, hk₂, g₂, rfl⟩
        refine ⟨k₁ * k₂ * (s' g₁ * s' g₂ * (s' (g₁ * g₂))⁻¹),
          mul_mem (mul_mem hk₁ hk₂) (hfs'_mem g₁ g₂), g₁ * g₂, ?_⟩
        have hc2 := mem_center_iff.mp (hK₀_cen hk₂) (s' g₁)
        calc k₁ * s' g₁ * (k₂ * s' g₂) = k₁ * (s' g₁ * k₂) * s' g₂ := by simp only [mul_assoc]
          _ = k₁ * k₂ * (s' g₁ * s' g₂) := by rw [hc2]; simp only [mul_assoc]
          _ = k₁ * k₂ * (s' g₁ * s' g₂ * (s' (g₁ * g₂))⁻¹) * s' (g₁ * g₂) := by
            rw [mul_assoc (k₁ * k₂), inv_mul_cancel_right]
      inv_mem' := by
        rintro _ ⟨k, hk, g, rfl⟩
        let f := s' g * s' g⁻¹ * (s' (g * g⁻¹))⁻¹
        have hprod : s' g * s' g⁻¹ = f := by simp [f, hs'1]
        have hsinv : (s' g)⁻¹ = f⁻¹ * s' g⁻¹ := by
          have h1 : s' g * (s' g⁻¹ * f⁻¹) = 1 := by rw [← mul_assoc, hprod, mul_inv_cancel]
          rw [mul_eq_one_iff_inv_eq.mp h1,
            ← mem_center_iff.mp (hK₀_cen (inv_mem (hfs'_mem g g⁻¹))) (s' g⁻¹)]
        refine ⟨k⁻¹ * f⁻¹, mul_mem (inv_mem hk) (inv_mem (hfs'_mem g g⁻¹)), g⁻¹, ?_⟩
        rw [mul_inv_rev, mem_center_iff.mp (hK₀_cen (inv_mem hk)) ((s' g)⁻¹), hsinv,
          ← mul_assoc] }
  have hs'_mem (g : G) : s' g ∈ U₀ := ⟨1, one_mem K₀, g, (one_mul _).symm⟩
  have hU₀_top : U₀ = ⊤ := by
    rw [eq_top_iff, ← Group.IsPerfect.commutator_eq_top (G := U), commutator_eq_closure,
      closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [commutatorElement_eq_of_ker_le_center hu.isCentralExtension.ker_le_center
      (hs' (u x)).symm (hs' (u y)).symm]
    exact U₀.mul_mem (U₀.mul_mem (U₀.mul_mem (hs'_mem (u x)) (hs'_mem (u y)))
      (U₀.inv_mem (hs'_mem (u x)))) (U₀.inv_mem (hs'_mem (u y)))
  intro k
  obtain ⟨k₀, hk₀, g, heq⟩ : (k : U) ∈ U₀ := hU₀_top ▸ mem_top (k : U)
  have hg1 : g = 1 := by
    have hu_eq := congrArg u heq
    rw [mem_ker.mp k.property, map_mul, mem_ker.mp (hK₀_ker hk₀), one_mul, hs'] at hu_eq
    exact hu_eq.symm
  subst hg1; rw [hs'1, mul_one] at heq
  obtain ⟨k', ⟨m, hm⟩, hk'⟩ := hk₀
  have hk'eq : (k' : U) = k₀ := hk'
  exact ⟨m, Subtype.ext (by rw [hm, hk'eq, heq])⟩

/-- **Canonical identification of the universal central kernel with $M(G)$**: for a perfect group
$G$ and universal central extension $u \colon U \to G$, $\tau_U$ gives
$\mathrm{Multiplicative}(M(G)) \simeq^* \ker(u)$. -/
noncomputable def schurTransgressionEquiv [Group.IsPerfect G]
    (hu : u.IsUniversalCentralExtension.{max u v}) :
    Multiplicative (Group.SchurMultiplier G) ≃* ↥u.ker :=
  MulEquiv.ofBijective hu.isCentralExtension.schurTransgression hu.bijective_schurTransgression

/-- Underlying homomorphism of `MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv`. -/
theorem schurTransgressionEquiv_def [Group.IsPerfect G]
    (hu : u.IsUniversalCentralExtension.{max u v}) :
    (hu.schurTransgressionEquiv).toMonoidHom = hu.isCentralExtension.schurTransgression := by rfl

@[simp]
theorem schurTransgressionEquiv_apply [Group.IsPerfect G]
    (hu : u.IsUniversalCentralExtension.{max u v})
    (x : Multiplicative (Group.SchurMultiplier G)) :
    hu.schurTransgressionEquiv x = hu.isCentralExtension.schurTransgression x := by rfl

end SchurIdentification
end IsUniversalCentralExtension

namespace IsStemExtension

/-- For every stem central extension $p \colon E \to G$ of a perfect group $G$, the canonical
Schur transgression $\tau_E \colon M(G) \to \ker(p)$ is surjective. -/
theorem surjective_schurTransgression {G : Type u} [Group G] [Group.IsPerfect G]
    {E : Type v} [Group E] {p : E →* G} (hp : p.IsStemExtension) :
    Function.Surjective hp.toIsCentralExtension.schurTransgression := by
  let π : FreeGroup G →* G := FreeGroup.prod
  let u : π.CentralCover →* G := CentralCover.projection π
  have hu_u : u.IsUniversalCentralExtension.{max u u} :=
    CentralCover.isUniversalCentralExtension_projection π FreeGroup.prod_surjective
  have hu_v : u.IsUniversalCentralExtension.{v} :=
    CentralCover.isUniversalCentralExtension_projection π FreeGroup.prod_surjective
  let φ : π.CentralCover →* E := hu_v.lift hp.toIsCentralExtension
  have hφ_surj : Function.Surjective φ := hu_v.lift_surjective_of_isStemExtension hp
  have hφ_comp : p.comp φ = u := hu_v.comp_lift hp.toIsCentralExtension
  intro y
  obtain ⟨x, hx⟩ := hφ_surj (y : E)
  have hx_ker : x ∈ u.ker := by
    rw [mem_ker, ← hu_v.apply_lift hp.toIsCentralExtension x]
    change p (φ x) = 1; rw [hx]; exact y.property
  obtain ⟨m, hm⟩ := hu_u.bijective_schurTransgression.2 ⟨x, hx_ker⟩
  refine ⟨m, Subtype.ext ?_⟩
  rw [← hu_u.isCentralExtension.map_schurTransgression hp.toIsCentralExtension hφ_comp m, hm, hx]

/-- For any stem central extension $p \colon E \to G$ of a perfect group $G$,
$|\ker(p)| \mid |M(G)|$ (with `Nat.card = 0` when infinite). -/
theorem card_ker_dvd_card_schurMultiplier {G : Type u} [Group G] [Group.IsPerfect G]
    {E : Type v} [Group E] {p : E →* G} (hp : p.IsStemExtension) :
    Nat.card ↥p.ker ∣ Nat.card (Group.SchurMultiplier G) := by
  let τ := hp.toIsCentralExtension.schurTransgression
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective τ
      hp.surjective_schurTransgression).toEquiv,
    ← Nat.card_congr (Multiplicative.toAdd (α := Group.SchurMultiplier G))]
  exact τ.ker.card_quotient_dvd_card

end IsStemExtension
end MonoidHom

/-! ## 3. Finiteness, Exponent, and Order Bounds -/

namespace Group.SchurMultiplier
section BarHomotopy
variable {G : Type u} [Group G] [Fintype G]

private noncomputable def barH₁ : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
  Finsupp.lsum ℤ fun x : G ↦ ∑ y : G, Finsupp.lsingle (R := ℤ) (x, y)

private noncomputable def barH₂ : (G × G →₀ ℤ) →ₗ[ℤ] (G × G × G →₀ ℤ) :=
  Finsupp.lsum ℤ fun p : G × G ↦ ∑ y : G, Finsupp.lsingle (R := ℤ) (p.1, p.2, y)

private theorem nsmul_card_eq_barH₁_sub_barD₃_barH₂ (w : G × G →₀ ℤ) :
    Nat.card G • w = barH₁ (barD₂ G w) - barD₃ G (barH₂ w) := by
  have hhom : Nat.card G • (LinearMap.id : (G × G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ)) =
      barH₁.comp (barD₂ G) - (barD₃ G).comp barH₂ := by
    refine Finsupp.lhom_ext fun ⟨g₁, g₂⟩ k ↦ ?_
    have hH₁ (x : G) : barH₁ (Finsupp.single x k) = ∑ y : G, Finsupp.single (x, y) k := by
      simp [barH₁]
    have hH₂ : barH₂ (Finsupp.single (g₁, g₂) k) = ∑ y : G, Finsupp.single (g₁, g₂, y) k := by
      simp [barH₂]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, barD₂_single, map_add, map_sub, hH₁, hH₂, map_sum, barD₃_single,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    have hperm : (∑ y : G, Finsupp.single (g₁, g₂ * y) k) = ∑ y : G, Finsupp.single (g₁, y) k :=
      Fintype.sum_equiv (Equiv.mulLeft g₂) _ _ fun _ ↦ rfl
    rw [hperm]; abel
  exact DFunLike.congr_fun hhom w

end BarHomotopy

section FiniteBounds
variable {G : Type u} [Group G] [Finite G]

/-- Every homology class in $M(G)$ of a finite group $G$ is annihilated by $|G|$. -/
theorem nsmul_card_eq_zero (x : SchurMultiplier G) : Nat.card G • x = 0 := by
  classical
  cases nonempty_fintype G
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [← map_nsmul, mk_eq_zero_iff]
  refine ⟨-barH₂ z.val, ?_⟩
  have h := nsmul_card_eq_barH₁_sub_barD₃_barH₂ z.val
  rw [LinearMap.mem_ker.mp z.property, map_zero, zero_sub] at h
  rw [map_neg, ← h]; rfl

/-- The exponent of $M(G)$ of a finite group $G$ divides $|G|$. -/
theorem exponent_dvd_card : AddMonoid.exponent (SchurMultiplier G) ∣ Nat.card G :=
  AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero nsmul_card_eq_zero

private theorem exists_surjective_from_subquotient :
    ∃ (H : Type u) (_ : AddCommGroup H),
      (∃ ι : H →+ ((G × G) → ZMod (Nat.card G)), Function.Injective ι) ∧
      (∃ π : H →+ SchurMultiplier G, Function.Surjective π) := by
  classical
  cases nonempty_fintype G
  have hcard_ne : (Nat.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let q : ↥(LinearMap.ker (barD₂ G)) →+ ((G × G) → ZMod (Nat.card G)) :=
    { toFun z p := ((z.val p : ℤ) : ZMod (Nat.card G)), map_zero' := by ext; simp,
      map_add' _ _ := by ext; simp }
  have hker_le : q.ker ≤
      ((LinearMap.range (barD₃ G)).comap (LinearMap.ker (barD₂ G)).subtype).toAddSubgroup := by
    intro z hz
    have hdvd (p : G × G) : (Nat.card G : ℤ) ∣ z.val p :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z.val p) (Nat.card G)).mp (congrFun hz p)
    let c : G × G →₀ ℤ := Finsupp.mapRange (fun m ↦ m / (Nat.card G : ℤ)) (Int.zero_ediv _) z.val
    have hnc : Nat.card G • c = z.val := by
      ext p; simp only [FunLike.coe_smul, Pi.smul_apply, c, Finsupp.mapRange_apply, nsmul_eq_mul]
      exact Int.mul_ediv_cancel' (hdvd p)
    have hc_ker : barD₂ G c = 0 := by
      have h0 : Nat.card G • barD₂ G c = 0 := by
          rw [← map_nsmul, hnc, LinearMap.mem_ker.mp z.property]
      ext g
      have hg : (Nat.card G : ℤ) * (barD₂ G c g) = 0 := by
        simpa only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, FunLike.coe_zero,
          Pi.zero_apply] using congrFun (congrArg DFunLike.coe h0) g
      exact (mul_eq_zero.mp hg).resolve_left hcard_ne
    have hhom := nsmul_card_eq_barH₁_sub_barD₃_barH₂ c
    rw [hnc, hc_ker, map_zero, zero_sub] at hhom
    exact ⟨-barH₂ c, by rw [map_neg, ← hhom]; rfl⟩
  let π : (↥(LinearMap.ker (barD₂ G)) ⧸ q.ker) →+ SchurMultiplier G :=
    QuotientAddGroup.lift q.ker mk.toAddMonoidHom fun x hx ↦ mk_eq_zero_iff.mpr (hker_le hx)
  refine ⟨↥(LinearMap.ker (barD₂ G)) ⧸ q.ker, inferInstance,
    ⟨QuotientAddGroup.kerLift q, QuotientAddGroup.kerLift_injective q⟩, ⟨π, fun y ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ := mk_surjective y; exact ⟨QuotientAddGroup.mk' q.ker z, rfl⟩

/-- For any finite group $G$, the Schur multiplier $M(G)$ is finite. -/
instance instFinite : Finite (SchurMultiplier G) := by
  obtain ⟨H, _, ⟨ι, hι⟩, ⟨π, hπ⟩⟩ := exists_surjective_from_subquotient (G := G)
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have : Finite H := Finite.of_injective ι hι
  exact Finite.of_surjective π hπ

/-- For a finite group $G$ of order $n = |G|$, $|M(G)| \mid n^{n^2}$. -/
theorem card_dvd_card_pow_sq :
    Nat.card (SchurMultiplier G) ∣ Nat.card G ^ (Nat.card G ^ 2) := by
  obtain ⟨H, _, ⟨ι, hι⟩, ⟨π, hπ⟩⟩ := exists_surjective_from_subquotient (G := G)
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have : Finite H := Finite.of_injective ι hι
  have hdvd₁ : Nat.card (SchurMultiplier G) ∣ Nat.card H := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv]
    exact π.ker.card_quotient_dvd_card
  have hdvd₂ : Nat.card H ∣ Nat.card ((G × G) → ZMod (Nat.card G)) := by
    rw [Nat.card_congr (Equiv.ofInjective ι hι)]; exact ι.range.card_addSubgroup_dvd_card
  have hcard_cod : Nat.card ((G × G) → ZMod (Nat.card G)) = Nat.card G ^ (Nat.card G ^ 2) := by
    classical
    cases nonempty_fintype G
    rw [Nat.card_fun, Nat.card_prod, Nat.card_zmod, sq]
  rw [← hcard_cod]; exact dvd_trans hdvd₁ hdvd₂

end FiniteBounds
end Group.SchurMultiplier

namespace MonoidHom

private theorem finite_of_surjective_of_finite_ker {G : Type u} [Group G] [Finite G]
    {E : Type v} [Group E] {p : E →* G} (hp : Function.Surjective p) [Finite ↥p.ker] : Finite E :=
  have hr : Finite ↥p.range := by
    rw [range_eq_top_of_surjective p hp]; exact Finite.of_equiv G Subgroup.topEquiv.symm.toEquiv
  p.finite_iff_finite_ker_range.mpr ⟨inferInstance, hr⟩

namespace IsUniversalCentralExtension
section Card
variable {G : Type u} [Group G] [Group.IsPerfect G] {U : Type v} [Group U] {u : U →* G}

/-- The order of a universal central extension $U$ of a perfect group $G$ equals
$|M(G)| \cdot |G|$ (with `Nat.card = 0` when infinite). -/
theorem card_eq_card_schurMultiplier_mul_card (hu : u.IsUniversalCentralExtension.{max u v}) :
    Nat.card U = Nat.card (Group.SchurMultiplier G) * Nat.card G := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup u.ker, mul_comm,
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective u hu.isCentralExtension.surjective).toEquiv,
    ← Nat.card_congr (hu.schurTransgressionEquiv).toEquiv, Nat.card_congr Multiplicative.toAdd]

/-- The total group $U$ of a universal central extension of a finite perfect group $G$ is finite. -/
theorem finite [Finite G] (hu : u.IsUniversalCentralExtension.{max u v}) : Finite U :=
  have : Finite ↥u.ker :=
    Finite.of_equiv (Multiplicative (Group.SchurMultiplier G)) (hu.schurTransgressionEquiv).toEquiv
  finite_of_surjective_of_finite_ker hu.isCentralExtension.surjective

end Card
end IsUniversalCentralExtension

namespace IsStemExtension
section FiniteCovers
variable {G : Type u} [Group G] [Group.IsPerfect G] [Finite G] {E : Type v} [Group E] {p : E →* G}

/-- The kernel of any stem central extension of a finite perfect group is finite. -/
theorem finite_ker (hp : p.IsStemExtension) : Finite ↥p.ker :=
  Finite.of_surjective _ hp.surjective_schurTransgression

/-- The total group of any stem central extension of a finite perfect group is finite. -/
theorem finite (hp : p.IsStemExtension) : Finite E :=
  have := hp.finite_ker
  finite_of_surjective_of_finite_ker hp.surjective

end FiniteCovers

end IsStemExtension
end MonoidHom

namespace Group.SchurMultiplier
section Witnesses

/-- Non-vacuity witness: on the nontrivial cyclic group `Multiplicative (ZMod 2)` of order $2$,
the Schur multiplier is finite and its order divides $16$. -/
theorem card_zmodTwo_dvd_sixteen :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Finite (SchurMultiplier (Multiplicative (ZMod 2))) ∧
      Nat.card (SchurMultiplier (Multiplicative (ZMod 2))) ∣ 16 := by
  refine ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩, inferInstance, ?_⟩
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  simpa [hcard] using card_dvd_card_pow_sq (G := Multiplicative (ZMod 2))

/-- Non-vacuity witness: the Schur multiplier of the Klein four-group
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` is nontrivial, detected by the Schur
transgression of the non-abelian central extension of order $8$ arising from the bilinear
$2$-cocycle $((a_1, b_1), (a_2, b_2)) \mapsto a_1 b_2$. -/
theorem nontrivial_kleinFour :
    Nontrivial (SchurMultiplier (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let C2 := Multiplicative (ZMod 2)
  let : MulDistribMulAction V4 C2 := TauCeti.trivialMulDistribMulAction V4 C2
  let α : TauCeti.FactorSet V4 C2 :=
    { toFun p := Multiplicative.ofAdd (p.1.1.toAdd * p.2.2.toAdd)
      isMulCocycle₂' g h j := by
        rw [TauCeti.trivialMulDistribMulAction_smul]
        revert g h j; decide
      map_one_one' := rfl }
  let pHom : α.Extension →* V4 := TauCeti.FactorSet.rightHom α
  have hpHom : pHom.IsCentralExtension :=
    ⟨TauCeti.FactorSet.rightHom_surjective α, by
      rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]
      exact α.range_inl_le_center_iff.mpr TauCeti.trivialMulDistribMulAction_smul⟩
  let a : V4 := (Multiplicative.ofAdd 1, 1)
  let b : V4 := (1, Multiplicative.ofAdd 1)
  let c : V4 × V4 →₀ ℤ := Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1
  have hab : a * b = b * a := rfl
  have hc : c ∈ LinearMap.ker (barD₂ V4) := by
    rw [LinearMap.mem_ker, map_sub, barD₂_single, barD₂_single, hab]; abel
  refine ⟨mk ⟨c, hc⟩, 0, fun h0 ↦ ?_⟩
  have hτ := congrArg
    (fun x ↦ (hpHom.schurTransgression (Multiplicative.ofAdd x) : α.Extension)) h0
  have hs : ∀ g : V4, pHom (α.canonicalSection g) = g := fun g ↦ by simp [pHom]
  rw [ofAdd_zero, map_one, OneMemClass.coe_one, hpHom.schurTransgression_ofAdd_mk hs ⟨c, hc⟩] at hτ
  have hval : ((Additive.toMul (hpHom.sectionChainMap α.canonicalSection hs c) : ↥pHom.ker) :
      α.Extension) = TauCeti.FactorSet.inl α (Multiplicative.ofAdd 1) := by
    let : CommGroup ↥pHom.ker := MonoidHom.IsCentralExtension.kerCommGroup hpHom
    have hfac (g₁ g₂ : V4) : α.canonicalSection g₁ * α.canonicalSection g₂ *
        (α.canonicalSection (g₁ * g₂))⁻¹ = TauCeti.FactorSet.inl α (α (g₁, g₂)) := by
      have h := congrArg (· * (α.canonicalSection (g₁ * g₂))⁻¹) (α.canonicalSection_mul g₁ g₂)
      rwa [mul_inv_cancel_right] at h
    rw [show c = Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1 from rfl, map_sub, toMul_sub,
      Subgroup.coe_div, MonoidHom.IsCentralExtension.coe_toMul_sectionChainMap_single,
      MonoidHom.IsCentralExtension.coe_toMul_sectionChainMap_single, zpow_one, zpow_one,
      hfac a b, hfac b a]
    change TauCeti.FactorSet.inl α (Multiplicative.ofAdd (1 * 1)) /
      TauCeti.FactorSet.inl α (Multiplicative.ofAdd (0 * 0)) = _
    simp
  rw [hval] at hτ
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
    (TauCeti.FactorSet.inl_injective α (hτ.trans (map_one _).symm))

end Witnesses
end Group.SchurMultiplier
