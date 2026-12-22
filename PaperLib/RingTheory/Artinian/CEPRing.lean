module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.SimpleModule.Socle
public import TauCeti.RingTheory.TrivSqZeroExt

import PaperLib.RingTheory.SimpleModule.Socle
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Rings Whose Cyclic Modules Embed Essentially into Projective Modules (CEP Rings)

A ring `R` is a **left CEP ring** (`Ring.IsLeftCEPRing R`) if every cyclic left `R`-module embeds
essentially into a projective left `R`-module, and a **right CEP ring** (`Ring.IsRightCEPRing R`)
if every cyclic right `R`-module embeds essentially into a projective right `R`-module (equivalently
`Ring.IsLeftCEPRing Rᵐᵒᵖ`).

Because any essential embedding of a cyclic module `R ⧸ I` into a projective module `P` forces `P`
to embed into a finite free module `Fin n → R`, the universe-`u` existential quantification over `P`
in `Ring.IsLeftCEPRing R` is provably equivalent to quantifying over arbitrary-universe cyclic
modules and arbitrary-universe projective modules.

## Main declarations

* `Ring.IsLeftCEPRing`, `Ring.IsRightCEPRing`, `Ring.isLeftCEPRing_def`,
  `Ring.isLeftCEPRing_iff`, `Ring.isRightCEPRing_def`, `Ring.isRightCEPRing_iff`,
  `Ring.isRightCEPRing_iff_isLeftCEPRing_mulOpposite`, `RingEquiv.isLeftCEPRing_iff`,
  `RingEquiv.isRightCEPRing_iff`.
* `Ring.exists_injective_fin_pi_of_isEssential_projective`,
  `Ring.IsLeftCEPRing.forall_cyclic`, `Ring.isLeftCEPRing_iff_forall_cyclic`: universe-polymorphic
  invariance of `IsLeftCEPRing`.
* `Ring.isArtinianRing_of_isLeftCEPRing_of_fg_isEssential_socle`: unconditional Vámos
  finite-cogeneration base case under standard Lean axioms.
* `Ring.isLeftCEPRing_of_isSemisimpleRing`, `Ring.isLeftCEPRing_zmod_four`,
  `Ring.not_isLeftCEPRing_int`, `Ring.not_isLeftCEPRing_trivSqZeroExt_rat_prod`: concrete examples
  and separation witnesses under standard Lean axioms.

## References

* Nasief Khlaif, Mohammad Saleh, *Further Notes on Tightness*, arXiv:2411.12410 (2025) (source
  licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Ring

/-- A ring `R` is a **left CEP ring** if every cyclic left `R`-module `R ⧸ I` admits an essential
embedding into a projective left `R`-module. -/
def IsLeftCEPRing (R : Type u) [Ring R] : Prop :=
  ∀ I : Ideal R,
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
      Module.Projective R P ∧
        ∃ f : (R ⧸ I) →ₗ[R] P, Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f)

/-- Unfolding identity for `Ring.IsLeftCEPRing`. -/
theorem isLeftCEPRing_def (R : Type u) [Ring R] :
    IsLeftCEPRing R =
      ∀ I : Ideal R,
        ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
          Module.Projective R P ∧
            ∃ f : (R ⧸ I) →ₗ[R] P,
              Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  rfl

/-- Characterization of `Ring.IsLeftCEPRing`. -/
@[simp]
theorem isLeftCEPRing_iff (R : Type u) [Ring R] :
    IsLeftCEPRing R ↔
      ∀ I : Ideal R,
        ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
          Module.Projective R P ∧
            ∃ f : (R ⧸ I) →ₗ[R] P,
              Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  rfl

/-- A ring `R` is a **right CEP ring** if its opposite ring `Rᵐᵒᵖ` is a left CEP ring, i.e., every
cyclic right `R`-module embeds essentially into a projective right `R`-module. -/
def IsRightCEPRing (R : Type u) [Ring R] : Prop :=
  IsLeftCEPRing Rᵐᵒᵖ

/-- Unfolding identity for `Ring.IsRightCEPRing`. -/
theorem isRightCEPRing_def (R : Type u) [Ring R] :
    IsRightCEPRing R = IsLeftCEPRing Rᵐᵒᵖ := by
  rfl

/-- Right CEP rings coincide with rings whose opposite ring is left CEP. -/
@[simp]
theorem isRightCEPRing_iff_isLeftCEPRing_mulOpposite (R : Type u) [Ring R] :
    IsRightCEPRing R ↔ IsLeftCEPRing Rᵐᵒᵖ := by
  rfl

/-- Characterization of `Ring.IsRightCEPRing` via quotients of `Rᵐᵒᵖ`. -/
theorem isRightCEPRing_iff (R : Type u) [Ring R] :
    IsRightCEPRing R ↔
      ∀ I : Ideal Rᵐᵒᵖ,
        ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
          Module.Projective Rᵐᵒᵖ P ∧
            ∃ f : (Rᵐᵒᵖ ⧸ I) →ₗ[Rᵐᵒᵖ] P,
              Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  rfl

/-- Opposite-ring symmetry for `Ring.IsLeftCEPRing`. -/
theorem isLeftCEPRing_mulOpposite_iff (R : Type u) [Ring R] :
    IsLeftCEPRing Rᵐᵒᵖ ↔ IsRightCEPRing R := by
  rfl

/-- If a cyclic left `R`-module `C` embeds essentially into a projective left `R`-module `P` in any
universe, then `P` embeds into a finite free module `Fin n → R` in `Type u`. -/
theorem exists_injective_fin_pi_of_isEssential_projective
    {R : Type u} [Ring R] {C : Type v} {P : Type w}
    [AddCommGroup C] [Module R C] [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hC : ∃ c : C, Submodule.span R ({c} : Set C) = ⊤)
    (f : C →ₗ[R] P) (hf : Function.Injective f) (hess : TauCeti.IsEssential (LinearMap.range f)) :
    ∃ (n : ℕ) (g : P →ₗ[R] (Fin n → R)), Function.Injective g := by
  classical
  obtain ⟨c, hc⟩ := hC
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R P)
  have hs_inj : Function.Injective s := hs.injective
  let S : Finset P := (s (f c)).support
  let e : S ≃ Fin S.card := S.equivFin
  let proj : (P →₀ R) →ₗ[R] (Fin S.card → R) :=
    { toFun := fun v k ↦ v (e.symm k).val
      map_add' := fun v w ↦ by ext k; simp
      map_smul' := fun r v ↦ by ext k; simp }
  let g : P →ₗ[R] (Fin S.card → R) := proj ∘ₗ s
  have hgf : Function.Injective (g ∘ₗ f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_mem : x ∈ Submodule.span R ({c} : Set C) := by rw [hc]; trivial
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx_mem
    have hsupp : ∀ p : P, (s (f (r • c))) p = 0 := by
      intro p
      by_cases hp : p ∈ S
      · have h0 := congrArg (fun fn : Fin S.card → R ↦ fn (e ⟨p, hp⟩)) hx
        simpa [g, proj] using h0
      · have hp0 : (s (f c)) p = 0 := Finsupp.notMem_support_iff.mp hp
        rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, hp0, smul_zero]
    have hsf0 : s (f (r • c)) = 0 := Finsupp.ext hsupp
    exact hf (hs_inj (by simpa using hsf0))
  exact ⟨S.card, g, hess.injective_of_injective_comp hgf⟩

/-- Over a left CEP ring, every cyclic left `R`-module in any universe `Type v` embeds essentially
into a projective left `R`-module in `Type (max u w)`. -/
theorem IsLeftCEPRing.forall_cyclic {R : Type u} [Ring R] (hR : IsLeftCEPRing R)
    (C : Type v) [AddCommGroup C] [Module R C]
    (hC : ∃ c : C, Submodule.span R ({c} : Set C) = ⊤) :
    ∃ (P : Type (max u w)) (_ : AddCommGroup P) (_ : Module R P),
      Module.Projective R P ∧
        ∃ f : C →ₗ[R] P, Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  obtain ⟨c, hc⟩ := hC
  let φ : R →ₗ[R] C := LinearMap.toSpanSingleton R C c
  have hφ_surj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Submodule.span R ({c} : Set C) := by rw [hc]; trivial
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨r, rfl⟩
  let eC : (R ⧸ LinearMap.ker φ) ≃ₗ[R] C := LinearMap.quotKerEquivOfSurjective φ hφ_surj
  obtain ⟨P, _, _, hP, f, hf, hess⟩ := hR (LinearMap.ker φ)
  let f' : C →ₗ[R] ULift.{w} P :=
    (ULift.moduleEquiv (R := R) (M := P)).symm.toLinearMap ∘ₗ f ∘ₗ eC.symm.toLinearMap
  refine ⟨ULift.{w} P, inferInstance, inferInstance, inferInstance, f', ?_, ?_⟩
  · exact (ULift.moduleEquiv (R := R) (M := P)).symm.injective.comp (hf.comp eC.symm.injective)
  · have hrange : LinearMap.range f' =
        (LinearMap.range f).map (ULift.moduleEquiv (R := R) (M := P)).symm.toLinearMap := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.mem_map, f']
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨f (eC.symm x), ⟨eC.symm x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨eC z, by simp⟩
    rw [hrange]
    exact (TauCeti.isEssential_map_equiv_iff (ULift.moduleEquiv (R := R) (M := P)).symm).mpr hess

/-- Universe-polymorphic characterization of `Ring.IsLeftCEPRing`: `R` is left CEP if and only if
every cyclic left `R`-module in `Type (max u v)` embeds essentially into a projective left
`R`-module in `Type (max u w)`. -/
theorem isLeftCEPRing_iff_forall_cyclic (R : Type u) [Ring R] :
    IsLeftCEPRing R ↔
      ∀ (C : Type (max u v)) [AddCommGroup C] [Module R C],
        (∃ c : C, Submodule.span R ({c} : Set C) = ⊤) →
        ∃ (P : Type (max u w)) (_ : AddCommGroup P) (_ : Module R P),
          Module.Projective R P ∧
            ∃ f : C →ₗ[R] P, Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  constructor
  · intro hR C _ _ hC
    exact hR.forall_cyclic C hC
  · intro h I
    have hcyc : ∃ c : ULift.{v} (R ⧸ I),
        Submodule.span R ({c} : Set (ULift.{v} (R ⧸ I))) = ⊤ := by
      refine ⟨ULift.up (Submodule.Quotient.mk 1), ?_⟩
      rw [eq_top_iff]
      intro x _
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I x.down
      rw [Submodule.mem_span_singleton]
      refine ⟨r, ?_⟩
      ext
      change r • (Submodule.Quotient.mk 1 : R ⧸ I) = x.down
      rw [← hr, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    obtain ⟨P, _, _, hP, f, hf, hess⟩ := h (ULift.{v} (R ⧸ I)) hcyc
    obtain ⟨n, g, hg⟩ := exists_injective_fin_pi_of_isEssential_projective hcyc f hf hess
    let Q : Submodule R (Fin n → R) := LinearMap.range g
    let ePQ : P ≃ₗ[R] Q := LinearEquiv.ofInjective g hg
    have hQ : Module.Projective R Q := Module.Projective.of_equiv' ePQ
    let f' : (R ⧸ I) →ₗ[R] Q :=
      ePQ.toLinearMap ∘ₗ f ∘ₗ (ULift.moduleEquiv (R := R) (M := R ⧸ I)).symm.toLinearMap
    refine ⟨Q, inferInstance, inferInstance, hQ, f', ?_, ?_⟩
    · exact ePQ.injective.comp (hf.comp (ULift.moduleEquiv (R := R) (M := R ⧸ I)).symm.injective)
    · have hrange : LinearMap.range f' = (LinearMap.range f).map ePQ.toLinearMap := by
        ext y
        simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Submodule.mem_map, f']
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨f (ULift.up x), ⟨ULift.up x, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨z.down, rfl⟩
      rw [hrange]
      exact (TauCeti.isEssential_map_equiv_iff ePQ).mpr hess

end Ring

namespace RingEquiv

/-- Ring equivalences preserve `Ring.IsLeftCEPRing`. -/
theorem isLeftCEPRing {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : Ring.IsLeftCEPRing R) : Ring.IsLeftCEPRing S := by
  intro J
  let I : Ideal R := J.comap e.toRingHom
  obtain ⟨P, _, _, hP, f, hf, hess⟩ := hR I
  let _ : Module S P := Module.compHom P e.symm.toRingHom
  have hcomp : ∀ (r : R) (p : P), (e r) • p = r • p := fun r p ↦ by
    change e.symm (e r) • p = r • p
    simp
  have hinv1 : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext fun _ ↦ e.symm_apply_apply _, RingHom.ext fun _ ↦ e.apply_symm_apply _⟩
  have hinv2 : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext fun _ ↦ e.apply_symm_apply _, RingHom.ext fun _ ↦ e.symm_apply_apply _⟩
  have hP_S : Module.Projective S P := by
    let eP : P ≃ₛₗ[e.toRingHom] P :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r p ↦ (hcomp r p).symm }
    exact Module.Projective.of_equiv (σ := e.toRingHom) (σ' := e.symm.toRingHom) eP
  let qEquiv : (S ⧸ J) ≃ₛₗ[e.symm.toRingHom] (R ⧸ I) :=
    { toFun := Quotient.lift (fun s : S ↦ (Submodule.Quotient.mk (e.symm s) : R ⧸ I))
        (fun a b hab ↦ by
          have hsub : a - b ∈ J := (Submodule.quotientRel_def J).mp hab
          apply Quotient.sound
          refine (Submodule.quotientRel_def I).mpr ?_
          change e (e.symm a - e.symm b) ∈ J
          rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
          exact hsub)
      invFun := Quotient.lift (fun r : R ↦ (Submodule.Quotient.mk (e r) : S ⧸ J))
        (fun a b hab ↦ by
          have hsub : a - b ∈ I := (Submodule.quotientRel_def I).mp hab
          apply Quotient.sound
          refine (Submodule.quotientRel_def J).mpr ?_
          have hmem : e (a - b) ∈ J := hsub
          rwa [map_sub] at hmem)
      left_inv := fun x ↦ by
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective J x
        change (Submodule.Quotient.mk (e (e.symm s)) : S ⧸ J) = Submodule.Quotient.mk s
        simp
      right_inv := fun x ↦ by
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
        change (Submodule.Quotient.mk (e.symm (e r)) : R ⧸ I) = Submodule.Quotient.mk r
        simp
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J y
        change (Submodule.Quotient.mk (e.symm (a + b)) : R ⧸ I) =
          Submodule.Quotient.mk (e.symm a) + Submodule.Quotient.mk (e.symm b)
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun s x ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J x
        change (Submodule.Quotient.mk (e.symm (s * a)) : R ⧸ I) =
          e.symm s • Submodule.Quotient.mk (e.symm a)
        rw [map_mul, ← Submodule.Quotient.mk_smul, smul_eq_mul] }
  let fS : (S ⧸ J) →ₗ[S] P :=
    { toFun := fun x ↦ f (qEquiv x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun s x ↦ by
        change f (qEquiv (s • x)) = e.symm s • f (qEquiv x)
        rw [map_smulₛₗ, map_smul]
        rfl }
  have hfS : Function.Injective fS := hf.comp qEquiv.injective
  have hessS : TauCeti.IsEssential (LinearMap.range fS) := by
    rw [TauCeti.isEssential_iff]
    intro K hdisj
    let KR : Submodule R P :=
      { carrier := K
        add_mem' := K.add_mem
        zero_mem' := K.zero_mem
        smul_mem' := fun r p hp ↦ by
          rw [← hcomp r p]
          exact K.smul_mem (e r) hp }
    have hdisjR : LinearMap.range f ⊓ KR = ⊥ := by
      rw [eq_bot_iff]
      rintro p ⟨⟨y, rfl⟩, hp2⟩
      have hp1 : f y ∈ LinearMap.range fS := ⟨qEquiv.symm y, by
        change f (qEquiv (qEquiv.symm y)) = f y
        rw [qEquiv.apply_symm_apply]⟩
      have hmem : f y ∈ LinearMap.range fS ⊓ K := ⟨hp1, hp2⟩
      rw [hdisj] at hmem
      exact hmem
    have hKR : KR = ⊥ := (TauCeti.isEssential_iff.mp hess) KR hdisjR
    ext p
    exact Set.ext_iff.mp (congrArg SetLike.coe hKR) p
  have hcycS : ∃ c : S ⧸ J, Submodule.span S ({c} : Set (S ⧸ J)) = ⊤ := by
    refine ⟨Submodule.Quotient.mk 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective J x
    rw [Submodule.mem_span_singleton]
    refine ⟨s, ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  obtain ⟨n, g, hg⟩ := Ring.exists_injective_fin_pi_of_isEssential_projective hcycS fS hfS hessS
  let Q : Submodule S (Fin n → S) := LinearMap.range g
  let ePQ : P ≃ₗ[S] Q := LinearEquiv.ofInjective g hg
  refine ⟨Q, inferInstance, inferInstance, Module.Projective.of_equiv' ePQ,
    ePQ.toLinearMap ∘ₗ fS, ePQ.injective.comp hfS, ?_⟩
  have hrange : LinearMap.range (ePQ.toLinearMap ∘ₗ fS) =
      (LinearMap.range fS).map ePQ.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨fS x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  rw [hrange]
  exact (TauCeti.isEssential_map_equiv_iff ePQ).mpr hessS

/-- Ring equivalences preserve and reflect `Ring.IsLeftCEPRing`. -/
theorem isLeftCEPRing_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) : Ring.IsLeftCEPRing R ↔ Ring.IsLeftCEPRing S :=
  ⟨e.isLeftCEPRing, e.symm.isLeftCEPRing⟩

/-- Ring equivalences preserve and reflect `Ring.IsRightCEPRing`. -/
theorem isRightCEPRing_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) : Ring.IsRightCEPRing R ↔ Ring.IsRightCEPRing S :=
  e.op.isLeftCEPRing_iff

end RingEquiv

namespace Ring

/-! ### Unconditional Base Cases and Sharpness Witnesses -/

private lemma socle_pi_fin_fg {R : Type u} [Ring R] (n : ℕ)
    (hfg : (TauCeti.socle R R).FG) : (TauCeti.socle R (Fin n → R)).FG := by
  classical
  have hsoc : TauCeti.socle R (Fin n → R) =
      ⨆ i : Fin n, (TauCeti.socle R R).map (LinearMap.single R (fun _ : Fin n ↦ R) i) := by
    apply le_antisymm
    · intro x hx
      have hcoord : ∀ i : Fin n, x i ∈ TauCeti.socle R R := fun i ↦ by
        have hproj := TauCeti.map_socle_le (LinearMap.proj (R := R) (φ := fun _ : Fin n ↦ R) i)
        exact hproj ⟨x, hx, rfl⟩
      have hx_eq : x = ∑ i : Fin n, LinearMap.single R (fun _ : Fin n ↦ R) i (x i) := by
        ext j
        simp [LinearMap.single_apply]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.mem_iSup_of_mem i ⟨x i, hcoord i, rfl⟩
    · refine iSup_le fun i ↦ ?_
      exact TauCeti.map_socle_le (LinearMap.single R (fun _ : Fin n ↦ R) i)
  rw [hsoc]
  exact Submodule.fg_iSup (fun i : Fin n ↦ (TauCeti.socle R R).map
    (LinearMap.single R (fun _ : Fin n ↦ R) i)) fun i ↦ hfg.map _

private lemma socle_pi_fin_isEssential {R : Type u} [Ring R] (n : ℕ)
    (hess : TauCeti.IsEssential (TauCeti.socle R R)) :
    TauCeti.IsEssential (TauCeti.socle R (Fin n → R)) := by
  classical
  induction n with
  | zero =>
    rw [TauCeti.isEssential_iff]
    intro K _
    exact Subsingleton.elim _ _
  | succ k ih =>
    let e : (Fin (k + 1) → R) ≃ₗ[R] (R × (Fin k → R)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by ext <;> simp
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hprod : TauCeti.IsEssential (TauCeti.socle R (R × (Fin k → R))) := by
      rw [TauCeti.socle_prod, TauCeti.isEssential_iff_forall_exists_smul]
      rintro ⟨a, b⟩ hab
      by_cases ha : a = 0
      · subst ha
        have hb : b ≠ 0 := fun hb ↦ hab (Prod.ext rfl hb)
        obtain ⟨r, hrS, hr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp ih) b hb
        exact ⟨r, ⟨by simp, hrS⟩, fun h0 ↦ hr0 (congrArg Prod.snd h0)⟩
      · obtain ⟨r, hrS, hr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hess) a ha
        by_cases hrb : r • b = 0
        · refine ⟨r, ⟨hrS, ?_⟩, fun h0 ↦ hr0 (congrArg Prod.fst h0)⟩
          change r • b ∈ TauCeti.socle R (Fin k → R)
          rw [hrb]
          exact Submodule.zero_mem _
        · obtain ⟨t, htS, ht0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp ih) (r • b) hrb
          refine ⟨t * r, ⟨?_, ?_⟩, fun h0 ↦ ht0 ?_⟩
          · change (t * r) • a ∈ TauCeti.socle R R
            rw [mul_smul]
            exact Submodule.smul_mem _ t hrS
          · change (t * r) • b ∈ TauCeti.socle R (Fin k → R)
            rw [mul_smul]
            exact htS
          · have h2 := congrArg Prod.snd h0
            simpa [mul_smul] using h2
    exact (TauCeti.isEssential_map_equiv_iff e).mp (by rwa [TauCeti.socle_map_equiv e])

/-- **Vámos–CEP Artinian Base Case** (unconditional under standard Lean axioms): if `R` is a left
CEP ring whose regular left module `R` is finitely cogenerated (meaning its socle is finitely
generated and essential), then `R` is left Artinian. -/
theorem isArtinianRing_of_isLeftCEPRing_of_fg_isEssential_socle {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R)
    (hfg : (TauCeti.socle R R).FG)
    (hess : TauCeti.IsEssential (TauCeti.socle R R)) : IsArtinianRing R := by
  classical
  rw [isArtinianRing_iff]
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hanti : ∀ {a b : ℕ}, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (le_of_lt (hf k)) ih
  let K : Ideal R := ⨅ n : ℕ, f n
  obtain ⟨P, _, _, hP, ι, hι_inj, hι_ess⟩ := hCEP K
  have hcyc : ∃ c : R ⧸ K, Submodule.span R ({c} : Set (R ⧸ K)) = ⊤ := by
    refine ⟨Submodule.Quotient.mk 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K x
    rw [Submodule.mem_span_singleton]
    exact ⟨r, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  obtain ⟨m, g, hg⟩ := exists_injective_fin_pi_of_isEssential_projective hcyc ι hι_inj hι_ess
  let ψ : (R ⧸ K) →ₗ[R] (Fin m → R) := g ∘ₗ ι
  have hψ : Function.Injective ψ := hg.comp hι_inj
  have hsoc_fg : (TauCeti.socle R (Fin m → R)).FG := socle_pi_fin_fg m hfg
  have hsoc_ess : TauCeti.IsEssential (TauCeti.socle R (Fin m → R)) :=
    socle_pi_fin_isEssential m hess
  have : IsSemisimpleModule R (TauCeti.socle R (Fin m → R)) :=
    TauCeti.isSemisimpleModule_socle
  have hfin : Module.Finite R (TauCeti.socle R (Fin m → R)) :=
    Module.Finite.iff_fg.mpr hsoc_fg
  have : IsArtinian R (TauCeti.socle R (Fin m → R)) :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := TauCeti.socle R (Fin m → R))).out 1 3).mp hfin
  let chain : ℕ →o (Submodule R (TauCeti.socle R (Fin m → R)))ᵒᵈ :=
    { toFun := fun n ↦
        OrderDual.toDual
          (((f n).map K.mkQ).map ψ |>.comap (TauCeti.socle R (Fin m → R)).subtype)
      monotone' := fun a b hab x hx ↦ by
        obtain ⟨q, ⟨r, hr, rfl⟩, hq⟩ := hx
        exact ⟨K.mkQ r, ⟨r, hanti hab hr, rfl⟩, hq⟩ }
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition chain
  have hN_eq : TauCeti.socle R (Fin m → R) ⊓ (((f N).map K.mkQ).map ψ) = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyS, hyN⟩
    have hy_all : ∀ k ≥ N, y ∈ ((f k).map K.mkQ).map ψ := fun k hk ↦ by
      have heq : (((f N).map K.mkQ).map ψ).comap (TauCeti.socle R (Fin m → R)).subtype =
          (((f k).map K.mkQ).map ψ).comap (TauCeti.socle R (Fin m → R)).subtype :=
        congrArg OrderDual.ofDual (hN k hk)
      have h1 : (⟨y, hyS⟩ : TauCeti.socle R (Fin m → R)) ∈
          (((f N).map K.mkQ).map ψ).comap (TauCeti.socle R (Fin m → R)).subtype := hyN
      rw [heq] at h1
      exact h1
    obtain ⟨q, hqN, hqy⟩ := hyN
    obtain ⟨r, hrN, rfl⟩ := hqN
    have hrK : r ∈ K := by
      rw [Submodule.mem_iInf]
      intro k
      by_cases hk : N ≤ k
      · obtain ⟨q', ⟨r', hr', rfl⟩, hq'⟩ := hy_all k hk
        have hqq : K.mkQ r' = K.mkQ r := hψ (hq'.trans hqy.symm)
        have hsub : r - r' ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change K.mkQ (r - r') = 0
          rw [map_sub, sub_eq_zero]
          exact hqq.symm
        have hsubk : r - r' ∈ f k := by
          rw [Submodule.mem_iInf] at hsub
          exact hsub k
        have := (f k).add_mem hsubk hr'
        simpa using this
      · exact hanti (Nat.le_of_not_ge hk) hrN
    have hq0 : K.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hrK
    rw [← hqy, hq0, map_zero]
    exact Submodule.zero_mem _
  have hbot : (((f N).map K.mkQ).map ψ) = ⊥ :=
    (TauCeti.isEssential_iff.mp hsoc_ess) _ hN_eq
  have hleK : f N ≤ K := by
    intro r hr
    have hmem : ψ (K.mkQ r) ∈ (((f N).map K.mkQ).map ψ) := ⟨K.mkQ r, ⟨r, hr, rfl⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (Submodule.Quotient.mk_eq_zero K).mp (hψ (by simpa using hmem))
  exact not_le_of_gt (hf N) (le_trans hleK (iInf_le _ (N + 1)))

/-- Every semisimple ring is a left CEP ring (unconditional under standard Lean axioms). -/
theorem isLeftCEPRing_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    IsLeftCEPRing R := by
  intro I
  exact ⟨R ⧸ I, inferInstance, inferInstance, Module.projective_of_isSemisimpleRing R (R ⧸ I),
    LinearMap.id, Function.injective_id, by simp [TauCeti.isEssential_top]⟩

private lemma zmod_four_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

/-- The finite local non-semisimple ring `ZMod 4` is a left CEP ring (unconditional under standard
Lean axioms). -/
theorem isLeftCEPRing_zmod_four : IsLeftCEPRing (ZMod 4) := by
  intro I
  have hcases : I = ⊥ ∨ I = Ideal.span {(2 : ZMod 4)} ∨ I = ⊤ := by
    by_cases h1 : (1 : ZMod 4) ∈ I
    · exact Or.inr (Or.inr (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one))
    · by_cases h3 : (3 : ZMod 4) ∈ I
      · have h1' : (1 : ZMod 4) ∈ I := by
          have hmul : (3 : ZMod 4) * 3 ∈ I := I.mul_mem_left 3 h3
          have h33 : (3 : ZMod 4) * 3 = 1 := by decide
          rwa [h33] at hmul
        exact absurd h1' h1
      · by_cases h2 : (2 : ZMod 4) ∈ I
        · right; left
          apply le_antisymm
          · intro x hx
            rcases zmod_four_cases x with rfl | rfl | rfl | rfl
            · exact Submodule.zero_mem _
            · exact absurd hx h1
            · exact Ideal.mem_span_singleton_self 2
            · exact absurd hx h3
          · rw [Ideal.span_singleton_le_iff_mem]
            exact h2
        · left
          apply le_antisymm
          · intro x hx
            rcases zmod_four_cases x with rfl | rfl | rfl | rfl
            · exact Submodule.zero_mem _
            · exact absurd hx h1
            · exact absurd hx h2
            · exact absurd hx h3
          · exact bot_le
  rcases hcases with rfl | rfl | rfl
  · refine ⟨ZMod 4, inferInstance, inferInstance, inferInstance,
      (Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap,
      (Submodule.quotEquivOfEqBot ⊥ rfl).injective, ?_⟩
    rw [LinearEquiv.range]
    exact TauCeti.isEssential_top
  · let f : (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) →ₗ[ZMod 4] ZMod 4 :=
      Submodule.liftQ (Ideal.span {(2 : ZMod 4)})
        (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4))
        (by
          intro x hx
          rw [LinearMap.mem_ker]
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
          change (2 : ZMod 4) * (2 * r) = 0
          rcases zmod_four_cases r with rfl | rfl | rfl | rfl <;> decide)
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hx : (2 : ZMod 4) * x = 0 := hq
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      rcases zmod_four_cases x with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exfalso; revert hx; decide
      · exact ⟨1, by decide⟩
      · exfalso; revert hx; decide
    have hf_ess : TauCeti.IsEssential (LinearMap.range f) := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      intro x hx
      have h2_mem : (2 : ZMod 4) ∈ LinearMap.range f :=
        ⟨Submodule.Quotient.mk 1, by
          change (2 : ZMod 4) * 1 = 2
          decide⟩
      rcases zmod_four_cases x with rfl | rfl | rfl | rfl
      · exact absurd rfl hx
      · exact ⟨2, by simpa using h2_mem, by decide⟩
      · exact ⟨1, by simpa using h2_mem, by decide⟩
      · refine ⟨2, ?_, by decide⟩
        have h23 : (2 : ZMod 4) • (3 : ZMod 4) = 2 := by decide
        rwa [h23]
    exact ⟨ZMod 4, inferInstance, inferInstance, inferInstance, f, hf_inj, hf_ess⟩
  · refine ⟨PUnit, inferInstance, inferInstance, inferInstance, 0, ?_, ?_⟩
    · intro x y _
      have : Subsingleton (ZMod 4 ⧸ (⊤ : Ideal (ZMod 4))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Subsingleton.elim x y
    · rw [TauCeti.isEssential_iff]
      intro K _
      exact Subsingleton.elim _ _

/-- Hypothesis-sharpness witness: `ℤ` is neither left CEP nor left Artinian. -/
theorem not_isLeftCEPRing_int : ¬ IsLeftCEPRing ℤ := by
  intro hCEP
  obtain ⟨P, _, _, hP, f, hf, hess⟩ := hCEP (Ideal.span {(2 : ℤ)})
  have hcyc : ∃ c : ℤ ⧸ Ideal.span {(2 : ℤ)},
      Submodule.span ℤ ({c} : Set (ℤ ⧸ Ideal.span {(2 : ℤ)})) = ⊤ := by
    refine ⟨Submodule.Quotient.mk 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mem_span_singleton]
    exact ⟨r, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  obtain ⟨n, g, hg⟩ := exists_injective_fin_pi_of_isEssential_projective hcyc f hf hess
  let q : ℤ ⧸ Ideal.span {(2 : ℤ)} := Submodule.Quotient.mk 1
  have hq0 : (2 : ℤ) • q = 0 := by
    change (2 : ℤ) • (Submodule.Quotient.mk 1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self 2
  have hgf0 : (2 : ℤ) • g (f q) = 0 := by
    rw [← g.map_smul, ← f.map_smul, hq0, map_zero, map_zero]
  have hzero : g (f q) = 0 := by
    ext i
    have hi : (2 : ℤ) * g (f q) i = 0 := by
      have := congrArg (fun v : Fin n → ℤ ↦ v i) hgf0
      simpa [Pi.smul_apply, Pi.zero_apply] using this
    change g (f q) i = 0
    omega
  have hq_eq : q = 0 := hf (hg (by simpa using hzero))
  have h1mem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := (Submodule.Quotient.mk_eq_zero _).mp hq_eq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1mem
  omega

/-- Hypothesis-sharpness witness: the Artinian local ring `TrivSqZeroExt ℚ (ℚ × ℚ)` is not a left
CEP ring, showing that left Artinianity alone does not imply the left CEP property. -/
theorem not_isLeftCEPRing_trivSqZeroExt_rat_prod :
    ¬ IsLeftCEPRing (TrivSqZeroExt ℚ (ℚ × ℚ)) := by
  intro hCEP
  let e1 : TrivSqZeroExt ℚ (ℚ × ℚ) := TrivSqZeroExt.inr (1, 0)
  let e2 : TrivSqZeroExt ℚ (ℚ × ℚ) := TrivSqZeroExt.inr (0, 1)
  let I : Ideal (TrivSqZeroExt ℚ (ℚ × ℚ)) := Ideal.span {e1}
  obtain ⟨P, _, _, hP, f, hf, hess⟩ := hCEP I
  have hcyc : ∃ c : TrivSqZeroExt ℚ (ℚ × ℚ) ⧸ I,
      Submodule.span (TrivSqZeroExt ℚ (ℚ × ℚ))
        ({c} : Set (TrivSqZeroExt ℚ (ℚ × ℚ) ⧸ I)) = ⊤ := by
    refine ⟨Submodule.Quotient.mk 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
    rw [Submodule.mem_span_singleton]
    exact ⟨r, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  obtain ⟨n, g, hg⟩ := exists_injective_fin_pi_of_isEssential_projective hcyc f hf hess
  let q1 : TrivSqZeroExt ℚ (ℚ × ℚ) ⧸ I := Submodule.Quotient.mk 1
  have he1q : e1 • q1 = 0 := by
    change e1 • (Submodule.Quotient.mk 1 : TrivSqZeroExt ℚ (ℚ × ℚ) ⧸ I) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self e1
  have hfst : ∀ i : Fin n, (g (f q1) i).fst = 0 := by
    intro i
    have hi : e1 * g (f q1) i = 0 := by
      have h0 : e1 • g (f q1) = 0 := by
        rw [← g.map_smul, ← f.map_smul, he1q, map_zero, map_zero]
      exact congrArg (fun v : Fin n → TrivSqZeroExt ℚ (ℚ × ℚ) ↦ v i) h0
    have h2 := congrArg (fun z : TrivSqZeroExt ℚ (ℚ × ℚ) ↦ z.snd.1) hi
    simpa [e1] using h2
  have he2g : e2 • g (f q1) = 0 := by
    ext i
    · simp [e2]
    · simp [e2, hfst i]
    · simp [e2, hfst i]
  have he2q : e2 • q1 = 0 := by
    apply hf; apply hg
    rw [f.map_smul, g.map_smul, he2g, map_zero, map_zero]
  have he2I : e2 ∈ I := by
    have hq2 : (Submodule.Quotient.mk e2 : TrivSqZeroExt ℚ (ℚ × ℚ) ⧸ I) = 0 := by
      rw [← mul_one e2, ← smul_eq_mul, Submodule.Quotient.mk_smul]
      exact he2q
    exact (Submodule.Quotient.mk_eq_zero I).mp hq2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp he2I
  have h2 := congrArg (fun z : TrivSqZeroExt ℚ (ℚ × ℚ) ↦ z.snd.2) hr
  simp [e1, e2] at h2

end Ring

end
