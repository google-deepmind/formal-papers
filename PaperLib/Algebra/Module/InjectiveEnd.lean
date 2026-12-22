module

public import PaperLib.Topology.Separation.PSpace
public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import PaperLib.Algebra.Module.BaerInjective
import PaperLib.RingTheory.Jacobson.Quotient
import PaperLib.RingTheory.TwoSidedIdeal.Mul
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Utumi's Endomorphism Theorem for Injective Modules and Square-Free Modules

This module develops two general pieces of module-theoretic infrastructure over associative rings
and semirings `R`:

1. **Utumi's theorem for `Module.End R M` of an injective module `M`** (`[Module.Injective R M]`):
   * **Jacobson radical via essential kernels**: an endomorphism `f : Module.End R M` lies in
     `Ring.jacobson (Module.End R M)` if and only if `TauCeti.IsEssential (LinearMap.ker f)`
     (`Module.End.mem_jacobson_iff_isEssential_ker`).
   * **Von Neumann regularity of the radical quotient**: `Module.End R M ⧸ Ring.jacobson _` is a
     von Neumann regular ring (`Module.End.isVonNeumannRegular_quotient_jacobson`).
   * **Idempotent lifting modulo `Ring.jacobson`**: every idempotent modulo `Ring.jacobson`
     (`f - f * f ∈ Ring.jacobson (Module.End R M)`) lifts to a genuine idempotent
     `e : Module.End R M` with `e - f ∈ Ring.jacobson (Module.End R M)`
     (`Module.End.exists_isIdempotentElem_sub_mem_jacobson`); consequently, every `f` shares its
     left and right principal ideals modulo `Ring.jacobson` with idempotents
     (`Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_left`,
     `Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_right`), and `f ∈ e * S` holds if
     and only if `LinearMap.range f ≤ LinearMap.range e` (`Module.End.mem_mul_top_iff_range_le`).
   * **Osofsky–Utumi left-congruence criterion**: `g - h * f ∈ Ring.jacobson (Module.End R M)`
     for some `h` holds if and only if `LinearMap.ker f ⊓ A ≤ LinearMap.ker g` for some essential
     submodule `A` of `M`
     (`Module.End.exists_sub_mul_mem_jacobson_iff_exists_isEssential_ker_inf_le`).
2. **Summand-square-free modules** (`Module.IsSquareFree`): a module `M` over a semiring `R`
   satisfies `Module.IsSquareFree R M` if it contains no pair of isomorphic nonzero disjoint
   submodules `A, B` whose sum `A ⊔ B` is a direct summand of `M` (equivalently, over a ring `R`,
   no direct summand `D` linearly equivalent to `X × X` for a nonzero submodule `X` of `M`). For
   injective modules this coincides with the classical square-free condition (having no nonzero
   square submodule), while for general non-injective modules it is strictly weaker. We establish
   `LinearEquiv` invariance, direct-summand inheritance, indecomposable sufficiency,
   intersection-envelope lemmas for injective `Module.IsSquareFree` modules
   (`Module.IsSquareFree.isInjectiveEnvelope_inf_of_equiv`,
   `Module.IsSquareFree.isInjectiveEnvelope_inf_sup_inf_of_isCompl`), and concrete examples over
   `ℤ`: `ℚ` is injective and summand-square-free, while `ℚ × ℚ` is injective and not
   summand-square-free.

## Main declarations

* `Module.End.mem_jacobson_iff_isEssential_ker`,
  `Module.End.isVonNeumannRegular_quotient_jacobson`,
  `Module.End.exists_isIdempotentElem_sub_mem_jacobson`,
  `Module.End.exists_isIdempotentElem_quotient_mk_eq`,
  `Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_left`,
  `Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_right`,
  `Module.End.mem_mul_top_iff_range_le`,
  `Module.End.exists_sub_mul_mem_jacobson_iff_exists_isEssential_ker_inf_le`.
* `Module.IsSquareFree`, `Module.isSquareFree_def`, `Module.isSquareFree_iff`,
  `Module.isSquareFree_iff_forall_isCompl`, `Module.IsSquareFree.of_linearEquiv`,
  `LinearEquiv.isSquareFree_iff`, `Module.IsSquareFree.of_isCompl`,
  `Module.IsSquareFree.of_isIndecomposableModule`,
  `Module.IsSquareFree.isInjectiveEnvelope_inf_of_equiv`,
  `Module.IsSquareFree.isInjectiveEnvelope_inf_sup_inf_of_isCompl`.
* `Module.isSquareFree_int_rat`, `Module.not_isSquareFree_int_rat_prod`.

## References

* Mai Hoang Bien, *The endomorphism ring of an injective square-free module*, arXiv:1309.0409
  (2013) (source licensed under CC-PDDC).
-/

public section

universe u v w

private lemma injective_prod {R : Type u} {A B : Type v} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : Module.Injective R A) (hB : Module.Injective R B) :
    Module.Injective R (A × B) :=
  ⟨fun _ _ _ _ _ _ f hf g ↦ by
    obtain ⟨h₁, hh₁⟩ := hA.out f hf ((LinearMap.fst R A B).comp g)
    obtain ⟨h₂, hh₂⟩ := hB.out f hf ((LinearMap.snd R A B).comp g)
    exact ⟨h₁.prod h₂, fun x ↦ Prod.ext (hh₁ x) (hh₂ x)⟩⟩

private lemma isCompl_range_ker_of_leftInverse {R B X : Type*} [Ring R]
    [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X]
    {f : B →ₗ[R] X} (hf : Function.Injective f) {r : X →ₗ[R] B}
    (hr : ∀ b : B, r (f b) = b) :
    IsCompl (LinearMap.range f) (LinearMap.ker r) := by
  let r' : X →ₗ[R] LinearMap.range f := (LinearEquiv.ofInjective f hf).toLinearMap ∘ₗ r
  have hr' : ∀ x : LinearMap.range f, r' x = x := fun ⟨x, b, hb⟩ ↦ by
    apply Subtype.ext
    change f (r x) = x
    rw [← hb, hr b]
  have hker : LinearMap.ker r' = LinearMap.ker r := by ext y; simp [r', LinearMap.mem_ker]
  exact hker ▸ LinearMap.isCompl_of_proj hr'

private lemma injective_sup_of_disjoint {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] {A B : Submodule R M} (hAB : Disjoint A B)
    (hA : Module.Injective R A) (hB : Module.Injective R B) :
    Module.Injective R ↥(A ⊔ B) := by
  let eSum : (↥A × ↥B) ≃ₗ[R] ↥(A ⊔ B) :=
    LinearEquiv.ofBijective
      ((A.subtype.codRestrict (A ⊔ B) fun x ↦ Submodule.mem_sup_left x.property).coprod
        (B.subtype.codRestrict (A ⊔ B) fun x ↦ Submodule.mem_sup_right x.property))
      ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h ↦ by
        have hcoe := congrArg Subtype.val h
        change (x₁ : M) + (x₂ : M) = (y₁ : M) + (y₂ : M) at hcoe
        have hsub : (x₁ : M) - (y₁ : M) = (y₂ : M) - (x₂ : M) :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [hcoe, add_comm])
        have hx1y1 : (x₁ : M) = (y₁ : M) := sub_eq_zero.mp
          (Submodule.disjoint_def.mp hAB _ (A.sub_mem x₁.property y₁.property)
            (hsub ▸ B.sub_mem y₂.property x₂.property))
        have hx2y2 : (x₂ : M) = (y₂ : M) := by rw [hx1y1] at hcoe; exact add_left_cancel hcoe
        exact Prod.ext (Subtype.ext hx1y1) (Subtype.ext hx2y2),
      fun ⟨z, hz⟩ ↦ by
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩⟩
  exact Module.Injective.of_leftInverse (injective_prod hA hB)
    eSum.symm.toLinearMap eSum.toLinearMap eSum.apply_symm_apply

/-! ### 1. Utumi's Endomorphism Theorem for Injective Modules -/

namespace Module.End

section Utumi

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma isUnit_of_injective_of_isEssential_range [Module.Injective R M]
    {h : Module.End R M} (hinj : Function.Injective h)
    (hess : TauCeti.IsEssential (LinearMap.range h)) : IsUnit h := by
  obtain ⟨r, hr⟩ := Module.Injective.out h hinj LinearMap.id
  let p : Module.End R M := h ∘ₗ r
  have hp : IsIdempotentElem p := by
    ext x
    change h (r (h (r x))) = h (r x)
    rw [hr (r x), LinearMap.id_apply]
  have hrp : LinearMap.range p = LinearMap.range h := by
    refine le_antisymm (LinearMap.range_comp_le_range r h) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨h x, by change h (r (h x)) = h x; rw [hr x, LinearMap.id_apply]⟩
  have hcompl := LinearMap.IsIdempotentElem.isCompl hp
  rw [hrp] at hcompl
  have hker : LinearMap.ker p = ⊥ := TauCeti.isEssential_iff.mp hess _ hcompl.inf_eq_bot
  have hrange : LinearMap.range h = ⊤ := by
    simpa [hker] using hcompl.sup_eq_top
  have hbij : Function.Bijective h := ⟨hinj, LinearMap.range_eq_top.mp hrange⟩
  let e : M ≃ₗ[R] M := LinearEquiv.ofBijective h hbij
  refine ⟨⟨h, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
    LinearMap.ext e.symm_apply_apply⟩, rfl⟩

/-- **Utumi's Jacobson-radical characterization for injective modules**: for an injective left
`R`-module `M`, an endomorphism `f : Module.End R M` lies in `Ring.jacobson (Module.End R M)` if
and only if its kernel `LinearMap.ker f` is essential in `M`. -/
theorem mem_jacobson_iff_isEssential_ker [Module.Injective R M] {f : Module.End R M} :
    f ∈ Ring.jacobson (Module.End R M) ↔ TauCeti.IsEssential (LinearMap.ker f) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro hf
    rw [TauCeti.isEssential_iff]
    intro K hK
    have hfinj : Set.InjOn f K := by
      intro x hx y hy hxy
      have hmem : x - y ∈ LinearMap.ker f ⊓ K :=
        ⟨LinearMap.mem_ker.mpr (by rw [map_sub, hxy, sub_self]), K.sub_mem hx hy⟩
      rw [hK, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
    let eK : ↥K ≃ₗ[R] ↥(LinearMap.range (f ∘ₗ K.subtype)) :=
      LinearEquiv.ofInjective (f ∘ₗ K.subtype) fun x y hxy ↦
        Subtype.ext (hfinj x.property y.property hxy)
    let inv : ↥(LinearMap.range (f ∘ₗ K.subtype)) →ₗ[R] M :=
      K.subtype ∘ₗ eK.symm.toLinearMap
    obtain ⟨g, hg⟩ := Module.Injective.out (LinearMap.range (f ∘ₗ K.subtype)).subtype
      (Submodule.injective_subtype _) inv
    have hgf : ∀ x ∈ K, g (f x) = x := fun x hx ↦ by
      have hmem_range : f x ∈ LinearMap.range (f ∘ₗ K.subtype) := ⟨⟨x, hx⟩, rfl⟩
      have hx' := hg ⟨f x, hmem_range⟩
      change g (f x) = K.subtype (eK.symm ⟨f x, hmem_range⟩) at hx'
      have hsub : (⟨f x, hmem_range⟩ : LinearMap.range (f ∘ₗ K.subtype)) = eK ⟨x, hx⟩ :=
        Subtype.ext rfl
      rw [hsub, eK.symm_apply_apply] at hx'
      exact hx'
    have hu : IsUnit ((1 : Module.End R M) + (-g) * f) := hf (-g)
    refine (Submodule.eq_bot_iff K).mpr fun x hx ↦ ?_
    have h0 : ((1 : Module.End R M) + (-g) * f) x = 0 := by
      change x + -(g (f x)) = 0
      rw [hgf x hx, add_neg_cancel]
    have hker0 : LinearMap.ker ((1 : Module.End R M) + (-g) * f) = ⊥ :=
      LinearMap.ker_eq_bot.mpr ((Module.End.isUnit_iff _).mp hu).1
    exact (Submodule.mem_bot R).mp (hker0 ▸ LinearMap.mem_ker.mpr h0)
  · intro hess g
    let u : Module.End R M := 1 + g * f
    have hinj : Function.Injective u := by
      rw [← LinearMap.ker_eq_bot]
      refine TauCeti.isEssential_iff.mp hess _ ((Submodule.eq_bot_iff _).mpr fun x ⟨hxk, hx1⟩ ↦ ?_)
      have hfx0 : f x = 0 := LinearMap.mem_ker.mp hxk
      have hx0 : x + g (f x) = 0 := LinearMap.mem_ker.mp hx1
      rwa [hfx0, map_zero, add_zero] at hx0
    have hrange : LinearMap.ker f ≤ LinearMap.range u := fun x hx ↦ ⟨x, by
      change x + g (f x) = x
      rw [LinearMap.mem_ker.mp hx, map_zero, add_zero]⟩
    exact isUnit_of_injective_of_isEssential_range hinj (hess.mono hrange)

/-- **Utumi's von Neumann regularity theorem**: for any injective left `R`-module `M`, the
quotient ring `Module.End R M ⧸ Ring.jacobson (Module.End R M)` is von Neumann regular. -/
theorem isVonNeumannRegular_quotient_jacobson [Module.Injective R M] :
    Ring.IsVonNeumannRegular (Module.End R M ⧸ Ring.jacobson (Module.End R M)) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨K, hK⟩ := Submodule.exists_maximal_disjoint (LinearMap.ker f)
  have hfinj : Function.Injective (f ∘ₗ K.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot]
    exact hK.prop.symm
  obtain ⟨g, hg⟩ := Module.Injective.out (f ∘ₗ K.subtype) hfinj K.subtype
  refine ⟨Ideal.Quotient.mk _ g, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, mem_jacobson_iff_isEssential_ker]
  refine (Submodule.isEssential_sup_of_maximal_disjoint hK).mono ?_
  refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [LinearMap.mem_ker]
    change f (g (f x)) - f x = 0
    rw [LinearMap.mem_ker.mp hx, map_zero, map_zero, sub_self]
  · rw [LinearMap.mem_ker]
    change f (g (f x)) - f x = 0
    have hgfx : g (f x) = x := hg ⟨x, hx⟩
    rw [hgfx, sub_self]

/-- **Utumi's idempotent-lifting lemma** for injective modules: if `f : Module.End R M` satisfies
`f - f * f ∈ Ring.jacobson (Module.End R M)`, then there exists a genuine idempotent
`e : Module.End R M` such that `e - f ∈ Ring.jacobson (Module.End R M)`. -/
theorem exists_isIdempotentElem_sub_mem_jacobson [Module.Injective R M]
    {f : Module.End R M} (hf : f - f * f ∈ Ring.jacobson (Module.End R M)) :
    ∃ e : Module.End R M, IsIdempotentElem e ∧ e - f ∈ Ring.jacobson (Module.End R M) := by
  have hessN : TauCeti.IsEssential (LinearMap.ker (f - f * f)) :=
    mem_jacobson_iff_isEssential_ker.mp hf
  let N : Submodule R M := LinearMap.ker (f - f * f)
  have hN_idem : ∀ x ∈ N, f (f x) = f x := fun x hx ↦ by
    have h0 : f x - f (f x) = 0 := LinearMap.mem_ker.mp hx
    exact (sub_eq_zero.mp h0).symm
  let A₁ : Submodule R M := N.map f
  let A₂ : Submodule R M := LinearMap.ker f ⊓ N
  have hA₁_le_N : A₁ ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker]
    change f (f x) - f (f (f x)) = 0
    rw [hN_idem x hx, hN_idem x hx, sub_self]
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Submodule.disjoint_def]
    rintro z ⟨x, hxN, rfl⟩ ⟨hz_ker, _⟩
    rw [← hN_idem x hxN]
    exact LinearMap.mem_ker.mp hz_ker
  have hN_eq : A₁ ⊔ A₂ = N := by
    refine le_antisymm (sup_le hA₁_le_N inf_le_right) fun x hxN ↦ ?_
    have hx1 : f x ∈ A₁ := Submodule.mem_map_of_mem hxN
    have hx2 : x - f x ∈ A₂ :=
      ⟨by change f (x - f x) = 0; rw [map_sub, hN_idem x hxN, sub_self],
       N.sub_mem hxN (hA₁_le_N hx1)⟩
    simpa [add_sub_cancel] using Submodule.add_mem_sup hx1 hx2
  obtain ⟨E₁, K₁, hE₁K₁, hA₁_le_E₁, hess₁⟩ := Module.IsExtending.exists_isCompl_and_isEssential A₁
  obtain ⟨E₂, K₂, hE₂K₂, hA₂_le_E₂, hess₂⟩ := Module.IsExtending.exists_isCompl_and_isEssential A₂
  have hE_disj : Disjoint E₁ E₂ := by
    have hA₁_E₂ : (A₁ ⊓ E₂).comap E₁.subtype = ⊥ := by
      have hinf : A₁ ⊓ E₂ = ⊥ := by
        have hstep : A₂.comap E₂.subtype ⊓ (A₁ ⊓ E₂).comap E₂.subtype = ⊥ := by
          ext ⟨y, hy⟩
          simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype,
            Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
          exact ⟨fun ⟨hy₂, hy₁, _⟩ ↦ Submodule.disjoint_def.mp hA_disj y hy₁ hy₂,
            fun h ↦ by simp [h]⟩
        have hcomap_bot := TauCeti.isEssential_iff.mp hess₂ _ hstep
        refine (Submodule.eq_bot_iff _).mpr fun y ⟨hy₁, hy₂⟩ ↦ ?_
        have hmem : (⟨y, hy₂⟩ : E₂) ∈ (A₁ ⊓ E₂).comap E₂.subtype := ⟨hy₁, hy₂⟩
        rw [hcomap_bot, Submodule.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      rw [hinf, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr E₁.injective_subtype]
    have hE_comap : (E₁ ⊓ E₂).comap E₁.subtype = ⊥ :=
      TauCeti.isEssential_iff.mp hess₁ _ (by
        rw [← Submodule.comap_inf]
        have hle : A₁ ⊓ (E₁ ⊓ E₂) ≤ A₁ ⊓ E₂ := inf_le_inf_left A₁ inf_le_right
        rw [Submodule.eq_bot_iff]
        intro ⟨y, hy₁⟩ hy
        have hmem : (⟨y, hy₁⟩ : E₁) ∈ (A₁ ⊓ E₂).comap E₁.subtype := hle hy
        rwa [hA₁_E₂, Submodule.mem_bot] at hmem)
    rw [Submodule.disjoint_def]
    intro y hy₁ hy₂
    have hmem : (⟨y, hy₁⟩ : E₁) ∈ (E₁ ⊓ E₂).comap E₁.subtype := ⟨hy₁, hy₂⟩
    rw [hE_comap, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  let sumSub := E₁ ⊔ E₂
  have hSum_inj : Module.Injective R ↥sumSub := injective_sup_of_disjoint hE_disj
    (Module.Injective.of_isCompl hE₁K₁) (Module.Injective.of_isCompl hE₂K₂)
  obtain ⟨r, hr⟩ := hSum_inj.out sumSub.subtype (Submodule.injective_subtype _) LinearMap.id
  have hN_le_sum : N ≤ sumSub :=
    hN_eq ▸ sup_le (hA₁_le_E₁.trans le_sup_left) (hA₂_le_E₂.trans le_sup_right)
  have hsum_ess : TauCeti.IsEssential sumSub := hessN.mono hN_le_sum
  have hcomp := LinearMap.isCompl_of_proj hr
  have hker_r : LinearMap.ker r = ⊥ := TauCeti.isEssential_iff.mp hsum_ess _ hcomp.inf_eq_bot
  have hsup_top : sumSub = ⊤ := by simpa [hker_r] using hcomp.sup_eq_top
  have hcompl : IsCompl E₁ E₂ := ⟨hE_disj, codisjoint_iff.mpr hsup_top⟩
  refine ⟨E₁.projection E₂ hcompl, E₁.isIdempotentElem_projection hcompl, ?_⟩
  rw [mem_jacobson_iff_isEssential_ker]
  refine hessN.mono fun x hxN ↦ ?_
  change E₁.projection E₂ hcompl x - f x = 0
  have hx_de : x = f x + (x - f x) := (add_sub_cancel _ _).symm
  have hfx_E₁ : f x ∈ E₁ := hA₁_le_E₁ (Submodule.mem_map_of_mem hxN)
  have hsub_E₂ : x - f x ∈ E₂ := hA₂_le_E₂
    ⟨by change f (x - f x) = 0; rw [map_sub, hN_idem x hxN, sub_self],
     N.sub_mem hxN (hA₁_le_N (Submodule.mem_map_of_mem hxN))⟩
  have hproj : E₁.projection E₂ hcompl x = f x := by
    conv_lhs => rw [hx_de, map_add, E₁.projection_apply_of_mem_left hcompl hfx_E₁,
      E₁.projection_apply_of_mem_right hcompl hsub_E₂, add_zero]
  rw [hproj, sub_self]

/-- **Idempotent lifting to `Module.End R M`**: every idempotent in
`Module.End R M ⧸ Ring.jacobson (Module.End R M)` is the residue class of a genuine idempotent
of `Module.End R M`. -/
theorem exists_isIdempotentElem_quotient_mk_eq [Module.Injective R M]
    {q : Module.End R M ⧸ Ring.jacobson (Module.End R M)} (hq : IsIdempotentElem q) :
    ∃ e : Module.End R M, IsIdempotentElem e ∧
      Ideal.Quotient.mk (Ring.jacobson (Module.End R M)) e = q := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hf : f - f * f ∈ Ring.jacobson (Module.End R M) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq.eq, sub_self]
  obtain ⟨e, he, hef⟩ := exists_isIdempotentElem_sub_mem_jacobson hf
  exact ⟨e, he, Ideal.Quotient.eq.mpr hef⟩

/-- For any `f : Module.End R M` with `M` injective, there exist an idempotent `e` and
`g, h : Module.End R M`, `i, j ∈ Ring.jacobson (Module.End R M)` such that `e = f * g + i` and
`f = e * h + j`. -/
theorem exists_isIdempotentElem_eq_mul_add_mem_jacobson_right [Module.Injective R M]
    (f : Module.End R M) :
    ∃ (e g h : Module.End R M) (i j : Module.End R M),
      IsIdempotentElem e ∧ i ∈ Ring.jacobson (Module.End R M) ∧
        j ∈ Ring.jacobson (Module.End R M) ∧ e = f * g + i ∧ f = e * h + j := by
  let J := Ring.jacobson (Module.End R M)
  let π := Ideal.Quotient.mk J
  have hvnr := isVonNeumannRegular_quotient_jacobson (R := R) (M := M)
  obtain ⟨q, hq⟩ := (Ring.isVonNeumannRegular_iff.mp hvnr) (π f)
  have hq_idem : IsIdempotentElem (π f * q) := by
    change (π f * q) * (π f * q) = π f * q
    calc
      (π f * q) * (π f * q) = (π f * q * π f) * q := by simp only [mul_assoc]
      _ = π f * q := by rw [hq]
  obtain ⟨e, he, hπe⟩ := exists_isIdempotentElem_quotient_mk_eq hq_idem
  obtain ⟨g, hπg⟩ := Ideal.Quotient.mk_surjective q
  have hi : e - f * g ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hπe, hπg, sub_self]
  have hj : f - e * f ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hπe]
    change π f - π f * q * π f = 0
    rw [hq, sub_self]
  exact ⟨e, g, f, e - f * g, f - e * f, he, hi, hj, (add_sub_cancel _ _).symm,
    (add_sub_cancel _ _).symm⟩

/-- For any `f : Module.End R M` with `M` injective, there exist an idempotent `e` and
`g, h : Module.End R M`, `i, j ∈ Ring.jacobson (Module.End R M)` such that `e = g * f + i` and
`f = h * e + j`. -/
theorem exists_isIdempotentElem_eq_mul_add_mem_jacobson_left [Module.Injective R M]
    (f : Module.End R M) :
    ∃ (e g h : Module.End R M) (i j : Module.End R M),
      IsIdempotentElem e ∧ i ∈ Ring.jacobson (Module.End R M) ∧
        j ∈ Ring.jacobson (Module.End R M) ∧ e = g * f + i ∧ f = h * e + j := by
  let J := Ring.jacobson (Module.End R M)
  let π := Ideal.Quotient.mk J
  have hvnr := isVonNeumannRegular_quotient_jacobson (R := R) (M := M)
  obtain ⟨q, hq⟩ := (Ring.isVonNeumannRegular_iff.mp hvnr) (π f)
  have hq_idem : IsIdempotentElem (q * π f) := by
    change (q * π f) * (q * π f) = q * π f
    calc
      (q * π f) * (q * π f) = q * (π f * q * π f) := by simp only [mul_assoc]
      _ = q * π f := by rw [hq]
  obtain ⟨e, he, hπe⟩ := exists_isIdempotentElem_quotient_mk_eq hq_idem
  obtain ⟨g, hπg⟩ := Ideal.Quotient.mk_surjective q
  have hi : e - g * f ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hπe, hπg, sub_self]
  have hj : f - f * e ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hπe]
    change π f - π f * (q * π f) = 0
    rw [← mul_assoc, hq, sub_self]
  exact ⟨e, g, f, e - g * f, f - f * e, he, hi, hj, (add_sub_cancel _ _).symm,
    (add_sub_cancel _ _).symm⟩

/-- For an idempotent `e : Module.End R M` and any `f : Module.End R M`, `f ∈ e S`
(i.e. `∃ h, f = e * h`) if and only if `LinearMap.range f ≤ LinearMap.range e`. -/
theorem mem_mul_top_iff_range_le {e f : Module.End R M} (he : IsIdempotentElem e) :
    (∃ h : Module.End R M, f = e * h) ↔ LinearMap.range f ≤ LinearMap.range e := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range h e
  · intro hle
    exact ⟨f, ((LinearMap.IsIdempotentElem.comp_eq_right_iff he f).mpr hle).symm⟩

/-- **Osofsky–Utumi left-congruence criterion**: for an injective left `R`-module `M` and
`f, g : Module.End R M`, there exist `h : Module.End R M` and `j ∈ Ring.jacobson (Module.End R M)`
such that `g = h * f + j` if and only if there exists an essential submodule `A` of `M` such that
`LinearMap.ker f ⊓ A ≤ LinearMap.ker g`. -/
theorem exists_sub_mul_mem_jacobson_iff_exists_isEssential_ker_inf_le [Module.Injective R M]
    {f g : Module.End R M} :
    (∃ (h : Module.End R M) (j : Module.End R M),
      j ∈ Ring.jacobson (Module.End R M) ∧ g = h * f + j) ↔
      ∃ A : Submodule R M, TauCeti.IsEssential A ∧ LinearMap.ker f ⊓ A ≤ LinearMap.ker g := by
  constructor
  · rintro ⟨h, j, hj, rfl⟩
    refine ⟨LinearMap.ker j, mem_jacobson_iff_isEssential_ker.mp hj, fun x ⟨hxf, hxj⟩ ↦ ?_⟩
    rw [LinearMap.mem_ker]
    change h (f x) + j x = 0
    rw [LinearMap.mem_ker.mp hxf, LinearMap.mem_ker.mp hxj, map_zero, zero_add]
  · rintro ⟨A, hA, hle⟩
    obtain ⟨M₁, M₂, hM₁₂, hKA_le_M₁, hKA_ess_M₁⟩ :=
      Module.IsExtending.exists_isCompl_and_isEssential (LinearMap.ker f ⊓ A)
    have hM₂_disj_kerfA : Disjoint M₂ (LinearMap.ker f ⊓ A) := by
      rw [Submodule.disjoint_def]
      intro x hxM₂ hxKA
      exact Submodule.disjoint_def.mp hM₁₂.symm.disjoint x hxM₂ (hKA_le_M₁ hxKA)
    have hM₂A_disj_kerf : Disjoint (M₂ ⊓ A) (LinearMap.ker f) := by
      rw [Submodule.disjoint_def]
      intro x ⟨hxM₂, hxA⟩ hxf
      exact Submodule.disjoint_def.mp hM₂_disj_kerfA x hxM₂ ⟨hxf, hxA⟩
    have hM₂_disj_kerf : Disjoint M₂ (LinearMap.ker f) := by
      have hcomap_bot : (M₂ ⊓ LinearMap.ker f).comap M₂.subtype = ⊥ := by
        refine TauCeti.isEssential_iff.mp (hA.comap M₂.subtype) _ ?_
        rw [← Submodule.comap_inf]
        refine (Submodule.eq_bot_iff _).mpr fun ⟨x, hxM₂⟩ ⟨hxA, _, hxf⟩ ↦ ?_
        exact Subtype.ext (Submodule.disjoint_def.mp hM₂A_disj_kerf x ⟨hxM₂, hxA⟩ hxf)
      rw [Submodule.disjoint_def]
      intro x hxM₂ hxf
      have hmem : (⟨x, hxM₂⟩ : M₂) ∈ (M₂ ⊓ LinearMap.ker f).comap M₂.subtype := ⟨hxM₂, hxf⟩
      rw [hcomap_bot, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    have hfinj : Function.Injective (f ∘ₗ M₂.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot]
      exact hM₂_disj_kerf
    obtain ⟨h, hh⟩ := Module.Injective.out (f ∘ₗ M₂.subtype) hfinj (g ∘ₗ M₂.subtype)
    have hj : g - h * f ∈ Ring.jacobson (Module.End R M) := by
      rw [mem_jacobson_iff_isEssential_ker]
      have hKA_sup_M₂_ess : TauCeti.IsEssential ((LinearMap.ker f ⊓ A) ⊔ M₂) := by
        rw [TauCeti.isEssential_iff]
        intro K hK
        have hK_disj_M₂ : Disjoint K M₂ := by
          rw [disjoint_iff, ← le_bot_iff]
          exact le_trans (inf_le_inf_left K le_sup_right) (inf_comm K _ ▸ hK.le)
        have hinf_KA_bot : (LinearMap.ker f ⊓ A) ⊓ (K ⊔ M₂) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro x ⟨hxKA, hxKM⟩
          obtain ⟨k, hkK, m, hmM₂, rfl⟩ := Submodule.mem_sup.mp hxKM
          have hk_mem : k ∈ ((LinearMap.ker f ⊓ A) ⊔ M₂) ⊓ K :=
            ⟨Submodule.mem_sup.mpr ⟨k + m, hxKA, -m, neg_mem hmM₂, by abel⟩, hkK⟩
          rw [hK, Submodule.mem_bot] at hk_mem
          rw [hk_mem, zero_add] at hxKA ⊢
          exact Submodule.disjoint_def.mp hM₂_disj_kerfA m hmM₂ hxKA
        have h_comap_M₁ : (M₁ ⊓ (K ⊔ M₂)).comap M₁.subtype = ⊥ := by
          refine TauCeti.isEssential_iff.mp hKA_ess_M₁ _ ?_
          rw [← Submodule.comap_inf]
          refine (Submodule.eq_bot_iff _).mpr fun ⟨x, hxM₁⟩ ⟨hxKA, _, hxKM⟩ ↦ ?_
          exact Subtype.ext ((Submodule.eq_bot_iff _).mp hinf_KA_bot x ⟨hxKA, hxKM⟩)
        have hM₁_disj : Disjoint M₁ (K ⊔ M₂) := by
          rw [Submodule.disjoint_def]
          intro x hxM₁ hxKM
          have hmem : (⟨x, hxM₁⟩ : M₁) ∈ (M₁ ⊓ (K ⊔ M₂)).comap M₁.subtype := ⟨hxM₁, hxKM⟩
          rw [h_comap_M₁, Submodule.mem_bot] at hmem
          exact congrArg Subtype.val hmem
        have hmod : (M₁ ⊔ M₂) ⊓ (K ⊔ M₂) = M₁ ⊓ (K ⊔ M₂) ⊔ M₂ := by
          rw [sup_comm M₁ M₂, sup_inf_assoc_of_le M₁ (le_sup_right : M₂ ≤ K ⊔ M₂), sup_comm]
        rw [hM₁₂.sup_eq_top, top_inf_eq, hM₁_disj.eq_bot, bot_sup_eq] at hmod
        exact (Submodule.eq_bot_iff K).mpr fun k hkK ↦
          Submodule.disjoint_def.mp hK_disj_M₂ k hkK (hmod ▸ Submodule.mem_sup_left hkK)
      refine hKA_sup_M₂_ess.mono (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_))
      · rw [LinearMap.mem_ker]
        change g x - h (f x) = 0
        rw [LinearMap.mem_ker.mp (hle hx), LinearMap.mem_ker.mp hx.1, map_zero, sub_self]
      · rw [LinearMap.mem_ker]
        change g x - h (f x) = 0
        have hhx : h (f x) = g x := hh ⟨x, hx⟩
        rw [hhx, sub_self]
    exact ⟨h, g - h * f, hj, (add_sub_cancel _ _).symm⟩

end Utumi

end Module.End

/-! ### 2. Square-Free Modules and Intersection-Envelope Lemmas -/

section SquareFreeDefs

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- A module `M` over a semiring `R` is **summand-square-free** (`Module.IsSquareFree R M`) if it
contains no pair of isomorphic nonzero disjoint submodules `A, B` whose sum `A ⊔ B` is a direct
summand of `M` (equivalently, over a ring `R`, no direct summand `D` linearly equivalent to `X × X`
for a nonzero submodule `X` of `M`).

For injective modules this coincides with the textbook square-free condition (containing no nonzero
square submodule), whereas for general non-injective modules it is strictly weaker. -/
@[expose] def Module.IsSquareFree : Prop :=
  ∀ A B C : Submodule R M,
    A ⊓ B = ⊥ → IsCompl (A ⊔ B) C → Nonempty (A ≃ₗ[R] B) → A = ⊥

end SquareFreeDefs

section SquareFreeSemiringAPI

variable {R : Type u} {M : Type v} {N : Type w}
  [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable (R M) in
/-- Definitional expansion of `Module.IsSquareFree`. -/
theorem Module.isSquareFree_def :
    Module.IsSquareFree R M =
      (∀ A B C : Submodule R M,
        A ⊓ B = ⊥ → IsCompl (A ⊔ B) C → Nonempty (A ≃ₗ[R] B) → A = ⊥) :=
  rfl

/-- Direct characterization of `Module.IsSquareFree` in terms of internal direct sums of three
summands `A ⊕ B ⊕ C = M`. -/
theorem Module.isSquareFree_iff :
    Module.IsSquareFree R M ↔
      ∀ A B C : Submodule R M,
        A ⊓ B = ⊥ → IsCompl (A ⊔ B) C → Nonempty (A ≃ₗ[R] B) → A = ⊥ :=
  Iff.rfl

/-- `Module.IsSquareFree` transfers along `R`-linear equivalences. -/
theorem Module.IsSquareFree.of_linearEquiv (hM : Module.IsSquareFree R M) (e : M ≃ₗ[R] N) :
    Module.IsSquareFree R N := by
  intro A B C hAB hABC ⟨eAB⟩
  let φ := Submodule.orderIsoMapComap e.symm
  have hAB' : φ A ⊓ φ B = ⊥ := by
    rw [← map_inf, hAB]
    exact OrderIso.map_bot φ
  have hABC' : IsCompl (φ A ⊔ φ B) (φ C) := by
    rw [← map_sup]
    exact φ.isCompl hABC
  let e' : ↥(φ A) ≃ₗ[R] ↥(φ B) :=
    (A.equivMapOfInjective e.symm.toLinearMap e.symm.injective).symm ≪≫ₗ eAB ≪≫ₗ
      (B.equivMapOfInjective e.symm.toLinearMap e.symm.injective)
  have hbot : φ A = ⊥ := hM (φ A) (φ B) (φ C) hAB' hABC' ⟨e'⟩
  have heq : A = φ.symm (φ A) := (φ.symm_apply_apply A).symm
  rw [heq, hbot]
  exact OrderIso.map_bot φ.symm

/-- `R`-linear equivalences preserve and reflect `Module.IsSquareFree`. -/
theorem LinearEquiv.isSquareFree_iff (e : M ≃ₗ[R] N) :
    Module.IsSquareFree R M ↔ Module.IsSquareFree R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

end SquareFreeSemiringAPI

section SquareFreeGroupAPI

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Equivalence characterization of `Module.IsSquareFree` in terms of direct summands `D`
isomorphic to a square `X × X`. -/
theorem Module.isSquareFree_iff_forall_isCompl :
    Module.IsSquareFree R M ↔
      ∀ D K X : Submodule R M, IsCompl D K → Nonempty (D ≃ₗ[R] X × X) → X = ⊥ := by
  constructor
  · intro h D K X hDK ⟨e⟩
    let A : Submodule R M := ((LinearMap.inl R X X).range.map e.symm.toLinearMap).map D.subtype
    let B : Submodule R M := ((LinearMap.inr R X X).range.map e.symm.toLinearMap).map D.subtype
    have hAB_disj : A ⊓ B = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro z ⟨⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, hzx⟩, ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hzy⟩⟩
      have hzx' : D.subtype (e.symm (x, 0)) = z := hzx
      have hzy' : D.subtype (e.symm (0, y)) = z := hzy
      have h2 := e.symm.injective (D.injective_subtype (hzx'.trans hzy'.symm))
      have hx0 : (x : X) = 0 := congrArg Prod.fst h2
      rw [← hzx', hx0]
      simp
    have hAB_sup : A ⊔ B = D := by
      refine le_antisymm (sup_le (Submodule.map_subtype_le D _) (Submodule.map_subtype_le D _))
        fun z hz ↦ ?_
      let xy := e ⟨z, hz⟩
      have hexy : e.symm (xy.1, xy.2) = ⟨z, hz⟩ := e.symm_apply_apply ⟨z, hz⟩
      have hsum : e.symm (xy.1, 0) + e.symm (0, xy.2) = ⟨z, hz⟩ := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, hexy]
      have hz_eq : D.subtype (e.symm (xy.1, 0)) + D.subtype (e.symm (0, xy.2)) = z :=
        congrArg Subtype.val hsum
      refine hz_eq ▸ Submodule.add_mem_sup ?_ ?_
      · exact ⟨e.symm (xy.1, 0), ⟨(xy.1, 0), ⟨xy.1, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨e.symm (0, xy.2), ⟨(0, xy.2), ⟨xy.2, rfl⟩, rfl⟩, rfl⟩
    let eXA : X ≃ₗ[R] A :=
      (LinearEquiv.ofInjective (LinearMap.inl R X X) LinearMap.inl_injective) ≪≫ₗ
        ((LinearMap.range (LinearMap.inl R X X)).equivMapOfInjective
          e.symm.toLinearMap e.symm.injective) ≪≫ₗ
        (((LinearMap.range (LinearMap.inl R X X)).map e.symm.toLinearMap).equivMapOfInjective
          D.subtype D.injective_subtype)
    let eXB : X ≃ₗ[R] B :=
      (LinearEquiv.ofInjective (LinearMap.inr R X X) LinearMap.inr_injective) ≪≫ₗ
        ((LinearMap.range (LinearMap.inr R X X)).equivMapOfInjective
          e.symm.toLinearMap e.symm.injective) ≪≫ₗ
        (((LinearMap.range (LinearMap.inr R X X)).map e.symm.toLinearMap).equivMapOfInjective
          D.subtype D.injective_subtype)
    have hA0 : A = ⊥ := h A B K hAB_disj (hAB_sup.symm ▸ hDK) ⟨eXA.symm.trans eXB⟩
    refine (Submodule.eq_bot_iff X).mpr fun x hx ↦ ?_
    have hmem : D.subtype (e.symm (⟨x, hx⟩, 0)) ∈ A :=
      ⟨e.symm (⟨x, hx⟩, 0), ⟨(⟨x, hx⟩, 0), ⟨⟨x, hx⟩, rfl⟩, rfl⟩, rfl⟩
    rw [hA0, Submodule.mem_bot] at hmem
    have h0 : e.symm (⟨x, hx⟩, 0) = 0 := Subtype.ext hmem
    have hpair : ((⟨x, hx⟩ : X), (0 : X)) = (0, 0) :=
      e.symm.injective (h0.trans (map_zero e.symm).symm)
    exact congrArg Subtype.val (congrArg Prod.fst hpair)
  · intro h A B C hAB hABC ⟨e⟩
    let f : (↥A × ↥A) →ₗ[R] ↥(A ⊔ B) :=
      ((A.subtype.codRestrict (A ⊔ B) fun x ↦ Submodule.mem_sup_left x.property)).coprod
        ((B.subtype.codRestrict
            (A ⊔ B) fun x ↦ Submodule.mem_sup_right x.property) ∘ₗ e.toLinearMap)
    have hfbij : Function.Bijective f := by
      refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · have hcoe := congrArg Subtype.val hxy
        change (x₁ : M) + (e x₂ : M) = (y₁ : M) + (e y₂ : M) at hcoe
        have hsub : (x₁ : M) - (y₁ : M) = (e y₂ : M) - (e x₂ : M) :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [hcoe, add_comm])
        have hb_mem : (e y₂ : M) - (e x₂ : M) ∈ B := B.sub_mem (e y₂).property (e x₂).property
        have h0 : (x₁ : M) - (y₁ : M) ∈ A ⊓ B :=
          ⟨A.sub_mem x₁.property y₁.property, hsub ▸ hb_mem⟩
        rw [hAB, Submodule.mem_bot, sub_eq_zero] at h0
        have hx1y1 : x₁ = y₁ := Subtype.ext h0
        have hexy : e x₂ = e y₂ := Subtype.ext (by
          rw [h0] at hcoe
          exact add_left_cancel hcoe)
        exact Prod.ext hx1y1 (e.injective hexy)
      · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
        refine ⟨(⟨a, ha⟩, e.symm ⟨b, hb⟩), Subtype.ext ?_⟩
        change a + (e (e.symm ⟨b, hb⟩) : M) = a + b
        rw [e.apply_symm_apply]
    exact h (A ⊔ B) C A hABC ⟨(LinearEquiv.ofBijective f hfbij).symm⟩

private lemma isCompl_map_sup_of_isCompl {D K : Submodule R M} (hDK : IsCompl D K)
    {A B : Submodule R D} (hAB : IsCompl A B) :
    IsCompl (A.map D.subtype) (B.map D.subtype ⊔ K) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨a, haA, rfl⟩ hxBK
    obtain ⟨u, ⟨b, hbB, rfl⟩, k, hkK, huk⟩ := Submodule.mem_sup.mp hxBK
    have hkD : k ∈ D := (eq_sub_of_add_eq' huk) ▸ D.sub_mem a.property b.property
    have hk0 : k = 0 := Submodule.disjoint_def.mp hDK.disjoint k hkD hkK
    rw [hk0, add_zero] at huk
    have hab : a = b := D.injective_subtype huk.symm
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hAB.disjoint a haA (hab ▸ hbB))
  · rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
    intro x _
    have hx_top : x ∈ D ⊔ K := hDK.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨d, hdD, k, hkK, rfl⟩ := Submodule.mem_sup.mp hx_top
    have hd_top : (⟨d, hdD⟩ : D) ∈ A ⊔ B := hAB.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, haA, b, hbB, hab⟩ := Submodule.mem_sup.mp hd_top
    have hd_eq : d = (a : M) + (b : M) := congrArg Subtype.val hab.symm
    rw [hd_eq, add_assoc]
    exact Submodule.add_mem_sup ⟨a, haA, rfl⟩ (Submodule.add_mem_sup ⟨b, hbB, rfl⟩ hkK)

private lemma isEssential_map_sup_of_isCompl {N₁ N₂ : Submodule R M}
    (hN₁₂ : IsCompl N₁ N₂) {A : Submodule R N₁} (hA : TauCeti.IsEssential A) :
    TauCeti.IsEssential (A.map N₁.subtype ⊔ N₂) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro x hx0
  have hx_top : x ∈ N₁ ⊔ N₂ := hN₁₂.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hx_top
  by_cases hn₁0 : n₁ = 0
  · refine ⟨1, ?_, by simpa [hn₁0] using hx0⟩
    simpa [hn₁0] using Submodule.mem_sup_right hn₂
  · have hn₁_sub0 : (⟨n₁, hn₁⟩ : N₁) ≠ 0 := fun h ↦ hn₁0 (congrArg Subtype.val h)
    obtain ⟨s, hsA, hs0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hA ⟨n₁, hn₁⟩ hn₁_sub0
    refine ⟨s, ?_, ?_⟩
    · rw [smul_add]
      exact Submodule.add_mem_sup ⟨s • ⟨n₁, hn₁⟩, hsA, rfl⟩ (N₂.smul_mem s hn₂)
    · intro hsum0
      rw [smul_add] at hsum0
      have hsn₂0 : s • n₂ = 0 := by
        have hin : s • n₂ ∈ N₁ ⊓ N₂ :=
          ⟨eq_neg_of_add_eq_zero_right hsum0 ▸ N₁.neg_mem (N₁.smul_mem s hn₁),
           N₂.smul_mem s hn₂⟩
        rwa [hN₁₂.inf_eq_bot, Submodule.mem_bot] at hin
      rw [hsn₂0, add_zero] at hsum0
      exact hs0 (Subtype.ext hsum0)

private lemma isEssential_sup_map_of_isCompl {N₁ N₂ : Submodule R M} (hN₁₂ : IsCompl N₁ N₂)
    {A₁ : Submodule R N₁} {A₂ : Submodule R N₂}
    (hA₁ : TauCeti.IsEssential A₁) (hA₂ : TauCeti.IsEssential A₂) :
    TauCeti.IsEssential (A₁.map N₁.subtype ⊔ A₂.map N₂.subtype) := by
  refine ((isEssential_map_sup_of_isCompl hN₁₂ hA₁).inf
    (isEssential_map_sup_of_isCompl hN₁₂.symm hA₂)).mono fun x ⟨hx₁, hx₂⟩ ↦ ?_
  obtain ⟨a₁, ha₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hx₁
  obtain ⟨a₂, ha₂, n₁, hn₁, h_eq⟩ := Submodule.mem_sup.mp hx₂
  have hsub : a₁ - n₁ = a₂ - n₂ := sub_eq_sub_iff_add_eq_add.mpr (by rw [← h_eq, add_comm])
  have han0 : a₁ - n₁ = 0 := Submodule.disjoint_def.mp hN₁₂.disjoint _
    (N₁.sub_mem (Submodule.map_subtype_le N₁ _ ha₁) hn₁)
    (hsub ▸ N₂.sub_mem (Submodule.map_subtype_le N₂ _ ha₂) hn₂)
  have ha₁_eq : a₁ = n₁ := sub_eq_zero.mp han0
  have hn₂_eq : n₂ = a₂ := add_left_cancel (ha₁_eq ▸ h_eq.symm.trans (add_comm _ _))
  exact hn₂_eq ▸ Submodule.add_mem_sup ha₁ ha₂

/-- Every direct summand of a summand-square-free module is summand-square-free. -/
theorem Module.IsSquareFree.of_isCompl (hM : Module.IsSquareFree R M) {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.IsSquareFree R D := by
  intro A B C hAB hABC ⟨eAB⟩
  let f := D.subtype
  have hf : Function.Injective f := D.injective_subtype
  let A' : Submodule R M := A.map f
  let B' : Submodule R M := B.map f
  let C' : Submodule R M := C.map f ⊔ K
  have hAB' : A' ⊓ B' = ⊥ := by
    rw [← Submodule.map_inf f hf, hAB, Submodule.map_bot]
  have hcompl_top : IsCompl (A' ⊔ B') C' :=
    Submodule.map_sup A B f ▸ isCompl_map_sup_of_isCompl hDK hABC
  let eA : A ≃ₗ[R] A' := A.equivMapOfInjective f hf
  let eB : B ≃ₗ[R] B' := B.equivMapOfInjective f hf
  have hA'0 : A' = ⊥ := hM A' B' C' hAB' hcompl_top ⟨eA.symm.trans (eAB.trans eB)⟩
  refine (Submodule.eq_bot_iff A).mpr fun a ha ↦ ?_
  have ha' : (a : M) ∈ A' := ⟨a, ha, rfl⟩
  rw [hA'0, Submodule.mem_bot] at ha'
  exact Subtype.ext ha'

/-- Every indecomposable module is summand-square-free. -/
theorem Module.IsSquareFree.of_isIndecomposableModule
    (hM : TauCeti.IsIndecomposableModule R M) : Module.IsSquareFree R M := by
  intro A B C hAB hABC ⟨eAB⟩
  rcases hM.eq_bot_or_eq_bot hABC with hsup | _
  · exact le_bot_iff.mp (le_sup_left.trans hsup.le)
  · have hCtop : A ⊔ B = ⊤ := by simpa [‹C = ⊥›] using hABC.sup_eq_top
    have hcompl : IsCompl A B := ⟨disjoint_iff.mpr hAB, codisjoint_iff.mpr hCtop⟩
    rcases hM.eq_bot_or_eq_bot hcompl with rfl | rfl
    · rfl
    · refine (Submodule.eq_bot_iff A).mpr fun a ha ↦ ?_
      have he0 : eAB ⟨a, ha⟩ = 0 := Subsingleton.elim _ _
      have ha0 : (⟨a, ha⟩ : A) = 0 := eAB.injective (he0.trans (map_zero eAB).symm)
      exact congrArg Subtype.val ha0

private lemma isInjectiveEnvelope_inf_left [Module.Injective R M] (hM : Module.IsSquareFree R M)
    {X₁ X₂ KX₁ KX₂ : Submodule R M} (hXK₁ : IsCompl X₁ KX₁) (hXK₂ : IsCompl X₂ KX₂)
    (e₁₂ : X₁ ≃ₗ[R] X₂) :
    TauCeti.IsInjectiveEnvelope ((X₁ ⊓ X₂).comap X₁.subtype).subtype := by
  have hX₁_inj : Module.Injective R X₁ := Module.Injective.of_isCompl hXK₁
  have hX₂_inj : Module.Injective R X₂ := Module.Injective.of_isCompl hXK₂
  rw [TauCeti.isInjectiveEnvelope_subtype_iff]
  obtain ⟨A₁, B₁, hAB₁, hinf_le_A₁, hess_A₁⟩ :=
    Module.IsExtending.exists_isCompl_and_isEssential ((X₁ ⊓ X₂).comap X₁.subtype)
  let fB₁ : B₁ →ₗ[R] X₂ := e₁₂.toLinearMap ∘ₗ B₁.subtype
  have hfB₁_inj : Function.Injective fB₁ := e₁₂.injective.comp B₁.injective_subtype
  have hB₁_inj : Module.Injective R B₁ := Module.Injective.of_isCompl hAB₁.symm
  obtain ⟨rC, hrC⟩ := hB₁_inj.out fB₁ hfB₁_inj LinearMap.id
  let C : Submodule R X₂ := LinearMap.range fB₁
  have hC_compl : IsCompl C (LinearMap.ker rC) := isCompl_range_ker_of_leftInverse hfB₁_inj hrC
  let B₁' : Submodule R M := B₁.map X₁.subtype
  let C' : Submodule R M := C.map X₂.subtype
  have hB₁'_disj_X₂ : Disjoint B₁' X₂ := by
    rw [Submodule.disjoint_def]
    rintro x ⟨b, hbB₁, rfl⟩ hxX₂
    have hb_inf : b ∈ (X₁ ⊓ X₂).comap X₁.subtype := ⟨b.property, hxX₂⟩
    exact congrArg Subtype.val
      (Submodule.disjoint_def.mp hAB₁.symm.disjoint b hbB₁ (hinf_le_A₁ hb_inf))
  have hB₁'_C'_disj : B₁' ⊓ C' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxB₁', hxC'⟩
    exact Submodule.disjoint_def.mp hB₁'_disj_X₂ x hxB₁' ((Submodule.map_subtype_le X₂ C) hxC')
  let eB₁B₁' : B₁ ≃ₗ[R] B₁' := B₁.equivMapOfInjective X₁.subtype X₁.injective_subtype
  have hB₁'_inj : Module.Injective R B₁' :=
    Module.Injective.of_leftInverse hB₁_inj eB₁B₁'.symm.toLinearMap eB₁B₁'.toLinearMap
      eB₁B₁'.apply_symm_apply
  have hSum_inj : Module.Injective R ↥(B₁' ⊔ X₂) :=
    injective_sup_of_disjoint hB₁'_disj_X₂ hB₁'_inj hX₂_inj
  obtain ⟨rSum, hrSum⟩ :=
    hSum_inj.out (B₁' ⊔ X₂).subtype (Submodule.injective_subtype _) LinearMap.id
  have hCompl_sum : IsCompl (B₁' ⊔ X₂) (LinearMap.ker rSum) := LinearMap.isCompl_of_proj hrSum
  let D' : Submodule R M := (LinearMap.ker rC).map X₂.subtype
  have hC'_sup_D' : C' ⊔ D' = X₂ := by
    rw [← Submodule.map_sup, hC_compl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hC'_disj_D' : Disjoint C' D' := by
    rw [disjoint_iff, ← Submodule.map_inf X₂.subtype X₂.injective_subtype,
      hC_compl.inf_eq_bot, Submodule.map_bot]
  have hdisj_D'_sum : Disjoint (B₁' ⊔ C') (D' ⊔ LinearMap.ker rSum) := by
    rw [Submodule.disjoint_def]
    intro x hxBC hxDK
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hxBC
    obtain ⟨d, hd, k, hk, hdk⟩ := Submodule.mem_sup.mp hxDK
    have hk_in : k ∈ (B₁' ⊔ X₂) ⊓ LinearMap.ker rSum :=
      ⟨(eq_sub_of_add_eq' hdk) ▸ (B₁' ⊔ X₂).sub_mem
        (Submodule.add_mem_sup hb ((Submodule.map_subtype_le X₂ C) hc))
        (Submodule.mem_sup_right ((Submodule.map_subtype_le X₂ _) hd)), hk⟩
    rw [hCompl_sum.inf_eq_bot, Submodule.mem_bot] at hk_in
    rw [hk_in, add_zero] at hdk
    have hb0 : b = 0 := Submodule.disjoint_def.mp hB₁'_disj_X₂ b hb
      ((eq_sub_of_add_eq hdk.symm) ▸ X₂.sub_mem ((Submodule.map_subtype_le X₂ _) hd)
        ((Submodule.map_subtype_le X₂ C) hc))
    rw [hb0, zero_add] at hdk ⊢
    exact Submodule.disjoint_def.mp hC'_disj_D' c hc (hdk ▸ hd)
  have hcodisj_D'_sum : Codisjoint (B₁' ⊔ C') (D' ⊔ LinearMap.ker rSum) := by
    rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
    intro x _
    have hx_top : x ∈ (B₁' ⊔ X₂) ⊔ LinearMap.ker rSum :=
      hCompl_sum.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hx_top
    obtain ⟨b, hb, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hu
    have hx₂_top : x₂ ∈ C' ⊔ D' := hC'_sup_D'.symm ▸ hx₂
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hx₂_top
    rw [show b + (c + d) + k = (b + c) + (d + k) by abel]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hb hc) (Submodule.add_mem_sup hd hk)
  let eB₁C : B₁ ≃ₗ[R] C := LinearEquiv.ofInjective fB₁ hfB₁_inj
  let eCC' : C ≃ₗ[R] C' := C.equivMapOfInjective X₂.subtype X₂.injective_subtype
  have hB₁'_bot : B₁' = ⊥ :=
    hM B₁' C' (D' ⊔ LinearMap.ker rSum) hB₁'_C'_disj ⟨hdisj_D'_sum, hcodisj_D'_sum⟩
      ⟨eB₁B₁'.symm.trans (eB₁C.trans eCC')⟩
  have hB₁_bot : B₁ = ⊥ := (Submodule.eq_bot_iff B₁).mpr fun b hb ↦ by
    have hb' : (b : M) ∈ B₁' := ⟨b, hb, rfl⟩
    rw [hB₁'_bot, Submodule.mem_bot] at hb'
    exact Subtype.ext hb'
  have hA₁_top : A₁ = ⊤ := by simpa [hB₁_bot] using hAB₁.sup_eq_top
  have hess_top : TauCeti.IsEssential
      (((X₁ ⊓ X₂).comap X₁.subtype).comap (⊤ : Submodule R X₁).subtype) :=
    hA₁_top ▸ hess_A₁
  rw [TauCeti.isEssential_comap_subtype_iff] at hess_top
  exact TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ hess_top x trivial hx0

/-- **Square-free injective intersection-envelope lemma (first intersection lemma)**: if `M` is a
square-free injective left `R`-module and `N₁, N₂` are isomorphic direct summands of `M`, then the
inclusions `(N₁ ⊓ N₂).comap N₁.subtype →ₗ[R] N₁` and `(N₁ ⊓ N₂).comap N₂.subtype →ₗ[R] N₂` are
injective envelopes of `N₁ ⊓ N₂` (equivalently, `N₁ ⊓ N₂` is essential in both `N₁` and `N₂`). -/
theorem Module.IsSquareFree.isInjectiveEnvelope_inf_of_equiv [Module.Injective R M]
    (hM : Module.IsSquareFree R M) {N₁ N₂ K₁ K₂ : Submodule R M}
    (hNK₁ : IsCompl N₁ K₁) (hNK₂ : IsCompl N₂ K₂) (e : N₁ ≃ₗ[R] N₂) :
    TauCeti.IsInjectiveEnvelope ((N₁ ⊓ N₂).comap N₁.subtype).subtype ∧
      TauCeti.IsInjectiveEnvelope ((N₁ ⊓ N₂).comap N₂.subtype).subtype := by
  refine ⟨isInjectiveEnvelope_inf_left hM hNK₁ hNK₂ e, ?_⟩
  rw [inf_comm]
  exact isInjectiveEnvelope_inf_left hM hNK₂ hNK₁ e.symm

/-- **Square-free injective decomposition lemma (second intersection lemma)**: if `M` is a
square-free injective left `R`-module with decomposition `M = M₁ ⊕ M₂` and `N` is a direct summand
of `M`, then `((N ⊓ M₁) ⊔ (N ⊓ M₂)).comap N.subtype` is essential in `N` (so `N` is an injective
envelope of `(N ⊓ M₁) ⊕ (N ⊓ M₂)`). -/
theorem Module.IsSquareFree.isInjectiveEnvelope_inf_sup_inf_of_isCompl [Module.Injective R M]
    (hM : Module.IsSquareFree R M) {M₁ M₂ N K : Submodule R M}
    (hM₁₂ : IsCompl M₁ M₂) (hNK : IsCompl N K) :
    TauCeti.IsInjectiveEnvelope (((N ⊓ M₁) ⊔ (N ⊓ M₂)).comap N.subtype).subtype := by
  have hN_inj : Module.Injective R N := Module.Injective.of_isCompl hNK
  rw [TauCeti.isInjectiveEnvelope_subtype_iff]
  obtain ⟨A, B, hAB, hNM₁_le_A, hA_ess⟩ :=
    Module.IsExtending.exists_isCompl_and_isEssential ((N ⊓ M₁).comap N.subtype)
  let π : M →ₗ[R] M₂ := M₂.projectionOnto M₁ hM₁₂.symm
  let fB : B →ₗ[R] M₂ := π ∘ₗ N.subtype ∘ₗ B.subtype
  have hB_disj_M₁ : Disjoint (B.map N.subtype) M₁ := by
    rw [Submodule.disjoint_def]
    rintro x ⟨b, hbB, rfl⟩ hxM₁
    have hb_in : b ∈ (N ⊓ M₁).comap N.subtype := ⟨b.property, hxM₁⟩
    exact congrArg Subtype.val
      (Submodule.disjoint_def.mp hAB.symm.disjoint b hbB (hNM₁_le_A hb_in))
  have hfB_inj : Function.Injective fB := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    have hπ : π (N.subtype (B.subtype b)) = 0 := LinearMap.mem_ker.mp hb
    rw [Submodule.projectionOnto_apply_eq_zero_iff] at hπ
    exact Subtype.ext (Subtype.ext (Submodule.disjoint_def.mp hB_disj_M₁ _ ⟨b, b.property, rfl⟩ hπ))
  have hB_inj : Module.Injective R B := Module.Injective.of_isCompl hAB.symm
  obtain ⟨rC, hrC⟩ := hB_inj.out fB hfB_inj LinearMap.id
  let C : Submodule R M₂ := LinearMap.range fB
  have hCK_C : IsCompl C (LinearMap.ker rC) := isCompl_range_ker_of_leftInverse hfB_inj hrC
  let B' : Submodule R M := B.map N.subtype
  let C' : Submodule R M := C.map M₂.subtype
  have hBK_M : IsCompl B' (A.map N.subtype ⊔ K) := isCompl_map_sup_of_isCompl hNK hAB.symm
  have hCM_M : IsCompl C' ((LinearMap.ker rC).map M₂.subtype ⊔ M₁) :=
    isCompl_map_sup_of_isCompl hM₁₂.symm hCK_C
  let eBB' : B ≃ₗ[R] B' := B.equivMapOfInjective N.subtype N.injective_subtype
  have : Module.Injective R B' :=
    Module.Injective.of_leftInverse hB_inj eBB'.symm.toLinearMap eBB'.toLinearMap
      eBB'.apply_symm_apply
  let eBC : B' ≃ₗ[R] C' :=
    eBB'.symm ≪≫ₗ (LinearEquiv.ofInjective fB hfB_inj) ≪≫ₗ
      (C.equivMapOfInjective M₂.subtype M₂.injective_subtype)
  have hBC_env := TauCeti.isInjectiveEnvelope_subtype_iff.mp
    (hM.isInjectiveEnvelope_inf_of_equiv hBK_M hCM_M eBC).1
  have hess_B'_M₂ : TauCeti.IsEssential ((B' ⊓ M₂).comap B'.subtype) :=
    hBC_env.mono (Submodule.comap_mono (inf_le_inf_left B' (Submodule.map_subtype_le M₂ C)))
  have hess_B_M₂ : TauCeti.IsEssential (((N ⊓ M₂).comap N.subtype).comap B.subtype) := by
    rw [← TauCeti.isEssential_map_equiv_iff eBB']
    refine hess_B'_M₂.mono fun ⟨x, hxB'⟩ ⟨_, hxM₂⟩ ↦ ?_
    obtain ⟨b, hbB, rfl⟩ := hxB'
    exact ⟨⟨b, hbB⟩, ⟨b.property, hxM₂⟩, rfl⟩
  refine (isEssential_sup_map_of_isCompl hAB hA_ess hess_B_M₂).mono (sup_le ?_ ?_)
  · rintro ⟨x, hxN⟩ ⟨a, ha, hax⟩
    have ha' : ((a : N) : M) ∈ N ⊓ M₁ := ha
    have hx_eq : ((a : N) : M) = x := congrArg Subtype.val hax
    exact Submodule.mem_sup_left (hx_eq ▸ ha')
  · rintro ⟨x, hxN⟩ ⟨b, hb, hbx⟩
    have hb' : ((b : N) : M) ∈ N ⊓ M₂ := hb
    have hx_eq : ((b : N) : M) = x := congrArg Subtype.val hbx
    exact Submodule.mem_sup_right (hx_eq ▸ hb')

end SquareFreeGroupAPI

section SquareFreeExamples

/-- `ℚ` is an injective, summand-square-free `ℤ`-module. -/
theorem Module.isSquareFree_int_rat : Module.Injective ℤ ℚ ∧ Module.IsSquareFree ℤ ℚ := by
  have hinj : Module.Injective ℤ ℚ := (Module.Baer.of_isDivisibleBy ℚ).injective
  have hind : TauCeti.IsIndecomposableModule ℤ ℚ := by
    refine TauCeti.isIndecomposableModule_of_forall_isCompl fun N P hNP ↦ ?_
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hnot.1
    obtain ⟨y, hyP, hy0⟩ := (Submodule.ne_bot_iff P).mp hnot.2
    have h1 : x.den • y.num • x = (x.num * y.num : ℤ) • (1 : ℚ) := by
      have hxz : (x.den : ℤ) • x = (x.num : ℤ) := by
        change (x.den : ℚ) * x = x.num
        exact (mul_comm (x.den : ℚ) x).trans (Rat.mul_den_eq_num x)
      calc
        x.den • y.num • x = y.num • (x.den • x) := smul_comm _ _ _
        _ = y.num • ((x.num : ℤ) : ℚ) := by rw [← Nat.cast_smul_eq_nsmul ℤ x.den x, hxz]
        _ = (x.num * y.num : ℤ) • (1 : ℚ) := by simp [zsmul_eq_mul, mul_comm]
    have h2 : y.den • x.num • y = (x.num * y.num : ℤ) • (1 : ℚ) := by
      have hyz : (y.den : ℤ) • y = (y.num : ℤ) := by
        change (y.den : ℚ) * y = y.num
        exact (mul_comm (y.den : ℚ) y).trans (Rat.mul_den_eq_num y)
      calc
        y.den • x.num • y = x.num • (y.den • y) := smul_comm _ _ _
        _ = x.num • ((y.num : ℤ) : ℚ) := by rw [← Nat.cast_smul_eq_nsmul ℤ y.den y, hyz]
        _ = (x.num * y.num : ℤ) • (1 : ℚ) := by simp [zsmul_eq_mul]
    have hmem : (x.num * y.num : ℤ) • (1 : ℚ) ∈ N ⊓ P :=
      ⟨h1 ▸ N.smul_mem (x.den : ℕ) (N.smul_mem y.num hxN),
       h2 ▸ P.smul_mem (y.den : ℕ) (P.smul_mem x.num hyP)⟩
    rw [hNP.inf_eq_bot, Submodule.mem_bot] at hmem
    have hxnum : x.num ≠ 0 := Rat.num_ne_zero.mpr hx0
    have hynum : y.num ≠ 0 := Rat.num_ne_zero.mpr hy0
    have hprod : (x.num * y.num : ℚ) = 0 := by simpa [zsmul_eq_mul] using hmem
    exact mul_ne_zero (Int.cast_ne_zero.mpr hxnum) (Int.cast_ne_zero.mpr hynum)
      (by exact_mod_cast hprod)
  exact ⟨hinj, Module.IsSquareFree.of_isIndecomposableModule hind⟩

/-- `ℚ × ℚ` is an injective `ℤ`-module that is not summand-square-free. -/
theorem Module.not_isSquareFree_int_rat_prod :
    Module.Injective ℤ (ℚ × ℚ) ∧ ¬ Module.IsSquareFree ℤ (ℚ × ℚ) := by
  have hQ : Module.Injective ℤ ℚ := (Module.Baer.of_isDivisibleBy ℚ).injective
  refine ⟨injective_prod hQ hQ, fun hsf ↦ ?_⟩
  let A : Submodule ℤ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℤ ℚ ℚ)
  let B : Submodule ℤ (ℚ × ℚ) := LinearMap.range (LinearMap.inr ℤ ℚ ℚ)
  have hAB : A ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hx : x = 0 := (congrArg Prod.fst hb).symm
    have hy : y = 0 := (congrArg Prod.snd ha).symm
    simp [hx, hy]
  have hAB_top : A ⊔ B = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have heq : (x, y) = (x, 0) + (0, y) := by simp
    rw [heq]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩
  let eA : ℚ ≃ₗ[ℤ] A := LinearEquiv.ofInjective (LinearMap.inl ℤ ℚ ℚ) LinearMap.inl_injective
  let eB : ℚ ≃ₗ[ℤ] B := LinearEquiv.ofInjective (LinearMap.inr ℤ ℚ ℚ) LinearMap.inr_injective
  have hbot : A = ⊥ := hsf A B ⊥ hAB (hAB_top ▸ isCompl_top_bot) ⟨eA.symm.trans eB⟩
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ A := ⟨1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

end SquareFreeExamples
