module

public import TauCeti.RingTheory.KrullSchmidt.Existence

import TauCeti.LinearAlgebra.Projection

/-!
# The Two-Exchange Property, Warfield's Theorem, and Noetherian Decompositions

This module develops the module-theoretic exchange framework underlying Krull–Schmidt–Azumaya
theory beyond finite length, complementing `TauCeti.RingTheory.KrullSchmidt`:

1. **Noetherian indecomposable decompositions**: building on
   `TauCeti.RingTheory.KrullSchmidt.Existence`
   (`TauCeti.exists_isInternal_isIndecomposableModule_of_isNoetherian` and
   `Submodule.acc_isProperDirectSummand_of_isNoetherian`), we record the external direct-sum
   equivalence and indecomposable direct-summand corollaries for Noetherian modules
   (`Module.exists_linearEquiv_directSum_isIndecomposableModule_of_isNoetherian`,
   `Module.exists_isCompl_isIndecomposableModule_of_isNoetherian`).
2. **Crawley–Jónsson's 2-exchange property** (`Module.HasTwoExchange`): a module `M` has the
   2-exchange property when, in every ambient module `X = M' ⊕ N = B₁ ⊕ B₂` in the same universe
   with `M ≃ₗ[A] M'`, there exist `C₁ ≤ B₁` and `C₂ ≤ B₂` satisfying `X = M' ⊕ (C₁ ⊔ C₂)`.
3. **Warfield's theorem** (`Module.isLocalRing_end_iff_isIndecomposableModule_and_hasTwoExchange`):
   `Module.End A M` is a local ring if and only if `M` is indecomposable and has 2-exchange.
4. **Finite-sum closure and Crawley–Jónsson–Azumaya summand refinement**: subsingleton (zero-module)
   closure (`Module.hasTwoExchange_of_subsingleton`), binary product, finite indexed product, and
   finite external direct-sum closure (`Module.HasTwoExchange.prod`, `Module.HasTwoExchange.pi`,
   `Module.HasTwoExchange.directSum`), 2-exchange for finite-length modules
   (`Module.hasTwoExchange_of_isFiniteLength`), and refinement of an arbitrary finite internal
   direct sum `⨆ i, B i = ⊤` (without indecomposability on `B i`) against a summand with local
   endomorphism ring (`Module.exists_isCompl_and_le_of_isLocalRing_end`).
5. **Domain-authentic witnesses**: positive witnesses on `ℚ` and `ℚ × ℚ`, and negative witness on
   the indecomposable Noetherian `ℤ`-module `ℤ` (`Module.not_hasTwoExchange_int`).

## Main declarations

* `Module.exists_linearEquiv_directSum_isIndecomposableModule_of_isNoetherian`,
  `Module.exists_isCompl_isIndecomposableModule_of_isNoetherian`: Noetherian external direct-sum
  equivalence and indecomposable direct-summand corollaries.
* `Module.HasTwoExchange`, `Module.hasTwoExchange_iff`, `Module.hasTwoExchange_of_subsingleton`,
  `Module.instHasTwoExchangeSubsingleton`, `Module.HasTwoExchange.of_linearEquiv`,
  `Module.hasTwoExchange_congr`: Crawley–Jónsson's 2-exchange property, subsingleton (zero-module)
  closure, and linear-equivalence invariance.
* `Module.hasTwoExchange_of_isLocalRing_end`, `Module.isLocalRing_end_of_hasTwoExchange`,
  `Module.isLocalRing_end_iff_isIndecomposableModule_and_hasTwoExchange`: **Warfield's theorem**.
* `Module.HasTwoExchange.prod`, `Module.instHasTwoExchangeProd`, `Module.HasTwoExchange.pi`,
  `Module.instHasTwoExchangePi`, `Module.HasTwoExchange.fin_pi`,
  `Module.HasTwoExchange.directSum`, `Module.instHasTwoExchangeDirectSum`,
  `Module.HasTwoExchange.fin_directSum`, `Module.hasTwoExchange_of_isFiniteLength`: binary product,
  finite indexed product, and finite external direct-sum closure, and finite-length 2-exchange.
* `Module.exists_isCompl_and_le_of_isLocalRing_end`: **Crawley–Jónsson–Azumaya summand refinement**.
* `Module.hasTwoExchange_rat`, `Module.hasTwoExchange_rat_prod`,
  `Module.isIndecomposableModule_int`, `Module.not_hasTwoExchange_int`: nontrivial witnesses.
-/

@[expose] public section

namespace Module

open DirectSum

universe u v w x

/-! ### Noetherian existence of indecomposable decompositions -/

section Noetherian

variable {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module A M]

/-- Every Noetherian `A`-module is linearly equivalent to the external direct sum of a finite set
of indecomposable submodules. -/
theorem exists_linearEquiv_directSum_isIndecomposableModule_of_isNoetherian [IsNoetherian A M] :
    ∃ s : Finset (Submodule A M), (∀ P ∈ s, TauCeti.IsIndecomposableModule A P) ∧
      Nonempty (M ≃ₗ[A] ⨁ P : s, (P : Submodule A M)) := by
  obtain ⟨s, hs, hsi⟩ :=
    TauCeti.exists_isInternal_isIndecomposableModule_of_isNoetherian (A := A) (M := M)
  exact ⟨s, hs,
    ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap fun P : s ↦ (P : Submodule A M)) hsi).symm⟩⟩

/-- Every nontrivial Noetherian `A`-module admits an indecomposable direct summand. -/
theorem exists_isCompl_isIndecomposableModule_of_isNoetherian [IsNoetherian A M] [Nontrivial M] :
    ∃ P Q : Submodule A M, IsCompl P Q ∧ TauCeti.IsIndecomposableModule A P := by
  classical
  obtain ⟨s, hs, hsi, hss⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc (⊤ : Submodule A M)
      (Submodule.acc_isProperDirectSummand_of_isNoetherian (⊤ : Submodule A M))
  obtain ⟨P, hP⟩ : s.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he ↦
    top_ne_bot (α := Submodule A M) (by simpa [he] using hss.symm)
  exact ⟨P, (s.erase P).sup id, hsi.isCompl_sup_erase hss hP, hs P hP⟩

end Noetherian

/-! ### Crawley–Jónsson's 2-exchange property -/

/-- An `A`-module `M` in universe `v` has the **2-exchange property** (`Module.HasTwoExchange A M`)
if in every `A`-module `X` in universe `v` with internal direct-sum decompositions
`X = M' ⊕ N = B₁ ⊕ B₂` and `M ≃ₗ[A] M'`, there exist submodules `C₁ ≤ B₁` and `C₂ ≤ B₂` such that
`X = M' ⊕ (C₁ ⊔ C₂)`. -/
class HasTwoExchange (A : Type u) (M : Type v) [Ring A] [AddCommGroup M] [Module A M] : Prop where
  /-- Given `X = M' ⊕ N = B₁ ⊕ B₂` with `M ≃ₗ[A] M'`, there exist `C₁ ≤ B₁` and `C₂ ≤ B₂`
  complementing `M'` in `X`. -/
  exists_le_isCompl :
    ∀ {X : Type v} [AddCommGroup X] [Module A X] {M' N B₁ B₂ : Submodule A X},
      IsCompl M' N → IsCompl B₁ B₂ → Nonempty (M ≃ₗ[A] M') →
        ∃ C₁ ≤ B₁, ∃ C₂ ≤ B₂, IsCompl M' (C₁ ⊔ C₂)

section Ring

variable {A : Type u} [Ring A]

section BasicAPI

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- Unfolding characterization of `Module.HasTwoExchange A M`. -/
@[simp, grind =]
lemma hasTwoExchange_iff :
    HasTwoExchange A M ↔
      ∀ {X : Type v} [AddCommGroup X] [Module A X] {M' N B₁ B₂ : Submodule A X},
        IsCompl M' N → IsCompl B₁ B₂ → Nonempty (M ≃ₗ[A] M') →
          ∃ C₁ ≤ B₁, ∃ C₂ ≤ B₂, IsCompl M' (C₁ ⊔ C₂) :=
  ⟨fun h ↦ h.exists_le_isCompl, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton (zero) `A`-module satisfies the 2-exchange property. -/
theorem hasTwoExchange_of_subsingleton [Subsingleton M] : HasTwoExchange A M :=
  ⟨fun {_} _ _ {M' _ B₁ B₂} _ hB ⟨e⟩ ↦ by
    have : Subsingleton M' := e.symm.toEquiv.subsingleton
    exact ⟨B₁, le_rfl, B₂, le_rfl,
      by rw [Submodule.eq_bot_of_subsingleton (p := M'), hB.sup_eq_top]; exact isCompl_bot_top⟩⟩

/-- Subsingleton (zero) module instance for `Module.HasTwoExchange`. -/
instance instHasTwoExchangeSubsingleton [Subsingleton M] : HasTwoExchange A M :=
  hasTwoExchange_of_subsingleton

end BasicAPI

/-- The 2-exchange property transfers along `A`-linear equivalences within the same universe. -/
theorem HasTwoExchange.of_linearEquiv {M₁ M₂ : Type v} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (h : HasTwoExchange A M₁) (e : M₁ ≃ₗ[A] M₂) :
    HasTwoExchange A M₂ :=
  ⟨fun hMN hB ⟨e'⟩ ↦ h.exists_le_isCompl hMN hB ⟨e.trans e'⟩⟩

/-- Two linearly equivalent `A`-modules in the same universe simultaneously satisfy or fail the
2-exchange property. -/
theorem hasTwoExchange_congr {M₁ M₂ : Type v} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (e : M₁ ≃ₗ[A] M₂) :
    HasTwoExchange A M₁ ↔ HasTwoExchange A M₂ :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-! ### Warfield's theorem -/

private lemma split_summand_of_isUnit_projectionOnto {X : Type w} [AddCommGroup X] [Module A X]
    {M' N B₁ B₂ : Submodule A X} (hMN : IsCompl M' N) (hB : IsCompl B₁ B₂)
    (hu : IsUnit ((M'.projectionOnto N hMN ∘ₗ B₁.subtype) ∘ₗ
      (B₁.projectionOnto B₂ hB).domRestrict M')) :
    let pM := M'.projectionOnto N hMN
    let α := B₁.subtype ∘ₗ (B₁.projectionOnto B₂ hB).domRestrict M'
    let K := LinearMap.range α
    let C₁ := B₁ ⊓ LinearMap.ker pM
    Disjoint K C₁ ∧ K ⊔ C₁ = B₁ ∧ Function.Injective α ∧ IsCompl M' (C₁ ⊔ B₂) := by
  let pM := M'.projectionOnto N hMN
  let π₁ := B₁.projectionOnto B₂ hB
  let π₂ := B₂.projectionOnto B₁ hB.symm
  let α := B₁.subtype ∘ₗ π₁.domRestrict M'
  let u : Module.End A M' := pM ∘ₗ α
  have hbij : Function.Bijective u := (Module.End.isUnit_iff u).mp hu
  have hinj : Function.Injective α := Function.Injective.of_comp (f := pM) hbij.1
  let K := LinearMap.range α
  let C₁ := B₁ ⊓ LinearMap.ker pM
  have hdKC : Disjoint K C₁ := Submodule.disjoint_def.mpr <| by
    rintro x ⟨m, rfl⟩ ⟨-, hxker⟩
    rw [hbij.1 ((LinearMap.mem_ker.mp hxker).trans u.map_zero.symm), map_zero]
  have hsKC : K ⊔ C₁ = B₁ := by
    refine le_antisymm (sup_le ((LinearMap.range_comp_le_range _ _).trans (by simp)) inf_le_left)
      fun b hb ↦ ?_
    obtain ⟨m, hm⟩ := hbij.2 (pM b)
    have hc : b - α m ∈ C₁ := ⟨B₁.sub_mem hb (π₁ m).property, LinearMap.mem_ker.mpr <| by
      rw [map_sub, show pM (α m) = u m from rfl, hm, sub_self]⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup (LinearMap.mem_range_self α m) hc
  refine ⟨hdKC, hsKC, hinj, Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rintro x hxM hxcb
    obtain ⟨c, hc, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hxcb
    have hπ : π₁ (c + b₂) = ⟨c, hc.1⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_left hB hc.1,
        Submodule.projectionOnto_apply_of_mem_right hB hb₂, add_zero]
    have hux : u ⟨c + b₂, hxM⟩ = 0 := by
      change pM (π₁ (c + b₂) : X) = 0
      rw [hπ]
      exact LinearMap.mem_ker.mp hc.2
    exact congrArg Subtype.val (hbij.1 (hux.trans u.map_zero.symm) : (⟨c + b₂, hxM⟩ : M') = 0)
  · rw [← top_le_iff, ← hB.sup_eq_top]
    refine sup_le (hsKC.symm.le.trans (sup_le ?_ (le_sup_of_le_right le_sup_left)))
      (le_sup_of_le_right le_sup_right)
    rintro _ ⟨m, rfl⟩
    rw [show α m = (m : X) - (π₂ m : X) from
      eq_sub_of_add_eq (Submodule.projection_add_projection_eq_self hB (m : X)), sub_eq_add_neg]
    exact Submodule.add_mem_sup m.property (Submodule.mem_sup_right (B₂.neg_mem (π₂ m).property))

section Warfield

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- If `Module.End A M` is a local ring, then `M` satisfies the 2-exchange property. -/
theorem hasTwoExchange_of_isLocalRing_end [IsLocalRing (Module.End A M)] :
    HasTwoExchange A M := by
  refine ⟨fun {X} _ _ {M' N B₁ B₂} hMN hB ⟨e⟩ ↦ ?_⟩
  have : IsLocalRing (Module.End A M') := e.conjRingEquiv.isLocalRing
  let pM := M'.projectionOnto N hMN
  let u₁ : Module.End A M' := (pM ∘ₗ B₁.subtype) ∘ₗ (B₁.projectionOnto B₂ hB).domRestrict M'
  let u₂ : Module.End A M' := (pM ∘ₗ B₂.subtype) ∘ₗ (B₂.projectionOnto B₁ hB.symm).domRestrict M'
  have hsum : u₁ + u₂ = 1 := by
    ext x
    have hx : pM ((B₁.projection B₂ hB (x : X)) + (B₂.projection B₁ hB.symm (x : X))) = x := by
      rw [Submodule.projection_add_projection_eq_self hB, Submodule.projectionOnto_apply_left]
    rw [map_add] at hx
    exact congrArg Subtype.val hx
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu₁ | hu₂
  · obtain ⟨-, -, -, hcompl⟩ := split_summand_of_isUnit_projectionOnto hMN hB hu₁
    exact ⟨B₁ ⊓ LinearMap.ker pM, inf_le_left, B₂, le_rfl, hcompl⟩
  · obtain ⟨-, -, -, hcompl⟩ := split_summand_of_isUnit_projectionOnto hMN hB.symm hu₂
    exact ⟨B₁, le_rfl, B₂ ⊓ LinearMap.ker pM, inf_le_left, sup_comm _ B₁ ▸ hcompl⟩

private lemma isUnit_of_isCompl_range_prod_le_inr (hind : TauCeti.IsIndecomposableModule A M)
    {f g : Module.End A M} (hfg : ∀ x : M, f x + g x = x) {C₂ : Submodule A (M × M)}
    (hC₂ : C₂ ≤ LinearMap.range (LinearMap.inr A M M))
    (hMC₂ : IsCompl (LinearMap.range (f.prod g)) C₂) : IsUnit f := by
  set M' : Submodule A (M × M) := LinearMap.range (f.prod g)
  set B₂ : Submodule A (M × M) := LinearMap.range (LinearMap.inr A M M)
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨_, ⟨x, rfl⟩, v, hvC₂, hxv⟩ :=
      Submodule.mem_sup.mp (hMC₂.sup_eq_top.symm ▸ (Submodule.mem_top : (y, (0 : M)) ∈ ⊤))
    obtain ⟨z, rfl⟩ := hC₂ hvC₂
    exact ⟨x, by simpa using congrArg Prod.fst hxv⟩
  have hindB₂ : TauCeti.IsIndecomposableModule A B₂ :=
    hind.of_linearEquiv (LinearEquiv.ofInjective (LinearMap.inr A M M) LinearMap.inr_injective)
  have hmod : C₂ ⊔ M' ⊓ B₂ = B₂ := by
    rw [← sup_inf_assoc_of_le M' hC₂, sup_comm, hMC₂.sup_eq_top, top_inf_eq]
  have hC₂0 : C₂ ≠ ⊥ := by
    rintro rfl
    have := hind.nontrivial
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have htop : M' = ⊤ := by simpa using hMC₂.sup_eq_top
    obtain ⟨x, hx⟩ : (m, -m) ∈ M' := htop.symm ▸ Submodule.mem_top
    have h1 : f x = m := congrArg Prod.fst hx
    have h2 : g x = -m := congrArg Prod.snd hx
    have hx0 : x = 0 := by rw [← hfg x, h1, h2, add_neg_cancel]
    exact hm (by rw [← h1, hx0, map_zero])
  have hinf : M' ⊓ B₂ = ⊥ :=
    (((TauCeti.isIndecomposableModule_coe_iff B₂).mp hindB₂).2 C₂ (M' ⊓ B₂) hC₂ inf_le_right
      (hMC₂.disjoint.symm.mono_right inf_le_left) hmod).resolve_left hC₂0
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hfx : f x = 0 := LinearMap.mem_ker.mp hx
    have hgx : g x = x := by simpa [hfx] using hfg x
    have hmem : ((0 : M), x) ∈ M' ⊓ B₂ := ⟨⟨x, by ext <;> simp [hfx, hgx]⟩, ⟨x, rfl⟩⟩
    exact congrArg Prod.snd ((Submodule.mem_bot A).mp (hinf ▸ hmem))
  exact (Module.End.isUnit_iff f).mpr ⟨hinj, hsurj⟩

/-- If an indecomposable `A`-module `M` satisfies the 2-exchange property, then its endomorphism
ring `Module.End A M` is local. -/
theorem isLocalRing_end_of_hasTwoExchange
    (hind : TauCeti.IsIndecomposableModule A M) [HasTwoExchange A M] :
    IsLocalRing (Module.End A M) := by
  have := hind.nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  set g : Module.End A M := 1 - f
  have hfg : ∀ x : M, f x + g x = x := fun x ↦ add_sub_cancel (f x) x
  let ι : M →ₗ[A] M × M := f.prod g
  let π : M × M →ₗ[A] M := LinearMap.fst A M M + LinearMap.snd A M M
  have hπι : ∀ x : M, π (ι x) = x := fun x ↦ hfg x
  set M' : Submodule A (M × M) := LinearMap.range ι
  set N : Submodule A (M × M) := LinearMap.ker π
  have hMN : IsCompl M' N := by
    refine ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun p ↦ ?_)⟩
    · rintro _ ⟨x, rfl⟩ hxN
      rw [(hπι x).symm.trans (LinearMap.mem_ker.mp hxN), map_zero]
    · refine Submodule.mem_sup.mpr ⟨ι (π p), ⟨π p, rfl⟩, p - ι (π p), ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hπι, sub_self]
  let ν : M →ₗ[A] M × M := LinearMap.id.prod (-LinearMap.id)
  have hrange_ν : LinearMap.range ν = N := by
    ext ⟨y, z⟩
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hyz ↦
      ⟨y, Prod.ext rfl (eq_neg_of_add_eq_zero_right (hyz : y + z = 0)).symm⟩⟩
    have hy : x = y := congrArg Prod.fst hx
    have hz : -x = z := congrArg Prod.snd hx
    change y + z = 0
    rw [← hy, ← hz, add_neg_cancel]
  let eN : M ≃ₗ[A] N :=
    (LinearEquiv.ofInjective ν fun _ _ h ↦ congrArg Prod.fst h).trans
      (LinearEquiv.ofEq _ _ hrange_ν)
  set B₁ : Submodule A (M × M) := LinearMap.range (LinearMap.inl A M M)
  set B₂ : Submodule A (M × M) := LinearMap.range (LinearMap.inr A M M)
  have hB : IsCompl B₁ B₂ := LinearMap.isCompl_range_inl_inr
  obtain ⟨C₁, hC₁, C₂, hC₂, hMC⟩ := HasTwoExchange.exists_le_isCompl hMN hB
    ⟨LinearEquiv.ofInjective ι (Function.LeftInverse.injective hπι)⟩
  let eNC : N ≃ₗ[A] ↥(C₁ ⊔ C₂) :=
    (Submodule.quotientEquivOfIsCompl M' N hMN).symm.trans
      (Submodule.quotientEquivOfIsCompl M' (C₁ ⊔ C₂) hMC)
  have hindC : TauCeti.IsIndecomposableModule A ↥(C₁ ⊔ C₂) := hind.of_linearEquiv (eN.trans eNC)
  rcases ((TauCeti.isIndecomposableModule_coe_iff (C₁ ⊔ C₂)).mp hindC).2 C₁ C₂ le_sup_left
      le_sup_right (hB.disjoint.mono hC₁ hC₂) rfl with rfl | rfl
  · exact Or.inl (isUnit_of_isCompl_range_prod_le_inr hind hfg hC₂ (bot_sup_eq C₂ ▸ hMC))
  · rw [sup_bot_eq] at hMC
    let s : (M × M) ≃ₗ[A] M × M := LinearEquiv.prodComm A M M
    have hsM' : M'.map s.toLinearMap = LinearMap.range (g.prod f) := by
      ext ⟨y, z⟩
      simp only [M', ι, s, Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [Prod.swap] using hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, by simpa [Prod.swap] using hx⟩⟩
    have hsC₁ : C₁.map s.toLinearMap ≤ B₂ :=
      (Submodule.map_mono hC₁).trans <| by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    have hsCompl : IsCompl (LinearMap.range (g.prod f)) (C₁.map s.toLinearMap) := by
      rw [← hsM']
      exact (Submodule.orderIsoMapComap s).isCompl hMC
    exact Or.inr (isUnit_of_isCompl_range_prod_le_inr hind
      (fun x ↦ by rw [add_comm]; exact hfg x) hsC₁ hsCompl)

/-- **Warfield's Theorem**: an `A`-module `M` has a local endomorphism ring if and only if `M` is
indecomposable and satisfies the 2-exchange property. -/
theorem isLocalRing_end_iff_isIndecomposableModule_and_hasTwoExchange :
    IsLocalRing (Module.End A M) ↔
      TauCeti.IsIndecomposableModule A M ∧ HasTwoExchange A M :=
  ⟨fun _ ↦ ⟨TauCeti.isIndecomposableModule_of_isLocalRing_end, hasTwoExchange_of_isLocalRing_end⟩,
    fun ⟨hind, _⟩ ↦ isLocalRing_end_of_hasTwoExchange hind⟩

end Warfield

/-! ### Product closure, finite-length modules, and summand refinement -/

/-- The 2-exchange property is closed under binary direct products of `A`-modules in the same
universe. -/
theorem HasTwoExchange.prod {M₁ M₂ : Type v} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (h₁ : HasTwoExchange A M₁) (h₂ : HasTwoExchange A M₂) :
    HasTwoExchange A (M₁ × M₂) := by
  refine ⟨fun {X} _ _ {M' N B₁ B₂} hMN hB ⟨e⟩ ↦ ?_⟩
  let eX : M₁ × M₂ →ₗ[A] X := M'.subtype ∘ₗ e.toLinearMap
  have hinj_eX : Function.Injective eX := M'.injective_subtype.comp e.injective
  set M₁' : Submodule A X := LinearMap.range (eX ∘ₗ LinearMap.inl A M₁ M₂)
  set M₂' : Submodule A X := LinearMap.range (eX ∘ₗ LinearMap.inr A M₁ M₂)
  have hd₁₂ : Disjoint M₁' M₂' := Submodule.disjoint_def.mpr <| by
    rintro _ ⟨m₁, rfl⟩ ⟨m₂, hm⟩
    rw [show m₁ = 0 from congrArg Prod.fst (hinj_eX hm.symm), map_zero]
  have hs₁₂ : M₁' ⊔ M₂' = M' := by
    refine le_antisymm (sup_le ?_ ?_) fun x hx ↦ ?_
    · rintro _ ⟨m₁, rfl⟩
      exact (e (m₁, 0)).property
    · rintro _ ⟨m₂, rfl⟩
      exact (e (0, m₂)).property
    · obtain ⟨⟨m₁, m₂⟩, hm⟩ := e.surjective ⟨x, hx⟩
      have hx' : eX (m₁, 0) + eX (0, m₂) = x := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        exact congrArg Subtype.val hm
      exact hx' ▸ Submodule.add_mem_sup ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
  have hM₁compl : IsCompl M₁' (M₂' ⊔ N) :=
    ⟨hd₁₂.disjoint_sup_right_of_disjoint_sup_left (hs₁₂ ▸ hMN.disjoint),
      codisjoint_iff.mpr <| by rw [← sup_assoc, hs₁₂, hMN.sup_eq_top]⟩
  obtain ⟨C₁', hC₁', C₂', hC₂', hMC'⟩ := h₁.exists_le_isCompl hM₁compl hB
    ⟨LinearEquiv.ofInjective _ (hinj_eX.comp LinearMap.inl_injective)⟩
  set S : Submodule A X := C₁' ⊔ C₂'
  let pS : X →ₗ[A] S := S.projectionOnto M₁' hMC'.symm
  set M₂'' : Submodule A S := M₂'.map pS
  set N'' : Submodule A S := N.map pS
  have hinj_pS₂ : Function.Injective (pS.domRestrict M₂') := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m₂ hm₂
    exact Subtype.ext <|
      Submodule.disjoint_def.mp hd₁₂ (m₂ : X)
        (by simpa [pS] using LinearMap.mem_ker.mp hm₂) m₂.property
  have hrange_pS₂ : LinearMap.range (pS.domRestrict M₂') = M₂'' := by
    ext
    simp [M₂'']
  let e₂'' : M₂ ≃ₗ[A] M₂'' :=
    (LinearEquiv.ofInjective (eX ∘ₗ LinearMap.inr A M₁ M₂)
      (hinj_eX.comp LinearMap.inr_injective)).trans
      ((LinearEquiv.ofInjective (pS.domRestrict M₂') hinj_pS₂).trans
        (LinearEquiv.ofEq _ _ hrange_pS₂))
  have hM₂''N'' : IsCompl M₂'' N'' := by
    refine ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun s ↦ ?_)⟩
    · rintro _ ⟨m₂, hm₂, rfl⟩ ⟨n, hn, hmn⟩
      have hsub : m₂ - n ∈ M₁' :=
        (Submodule.projectionOnto_apply_eq_zero_iff hMC'.symm).mp (by rw [map_sub, hmn, sub_self])
      have hnM' : n ∈ M' := by
        rw [← hs₁₂, show n = -(m₂ - n) + m₂ by abel]
        exact Submodule.add_mem_sup (M₁'.neg_mem hsub) hm₂
      rw [← hmn, Submodule.disjoint_def.mp hMN.disjoint n hnM' hn, map_zero]
    · have hsX : (s : X) ∈ (M₁' ⊔ M₂') ⊔ N := by
        rw [hs₁₂, hMN.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨u, hu, n, hn, hun⟩ := Submodule.mem_sup.mp hsX
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hu
      have hpS : pS m₂ + pS n = s := by
        calc pS m₂ + pS n = pS m₁ + pS m₂ + pS n := by
              rw [Submodule.projectionOnto_apply_of_mem_right hMC'.symm hm₁, zero_add]
          _ = pS (m₁ + m₂ + n) := by rw [← map_add, ← map_add]
          _ = s := by rw [hun, Submodule.projectionOnto_apply_left]
      exact hpS ▸ Submodule.add_mem_sup ⟨m₂, hm₂, rfl⟩ ⟨n, hn, rfl⟩
  have hB' : IsCompl (C₁'.comap S.subtype) (C₂'.comap S.subtype) := by
    refine ⟨Submodule.disjoint_def.mpr fun s hs₁ hs₂ ↦ Subtype.ext
      (Submodule.disjoint_def.mp (hB.disjoint.mono hC₁' hC₂') (s : X) hs₁ hs₂),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun s ↦ ?_)⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hcs⟩ := Submodule.mem_sup.mp s.property
    exact Submodule.mem_sup.mpr ⟨⟨c₁, le_sup_left (a := C₁') hc₁⟩, hc₁,
      ⟨c₂, le_sup_right (b := C₂') hc₂⟩, hc₂, Subtype.ext hcs⟩
  obtain ⟨D₁, hD₁, D₂, hD₂, hMD⟩ := h₂.exists_le_isCompl hM₂''N'' hB' ⟨e₂''⟩
  refine ⟨D₁.map S.subtype,
    (Submodule.map_mono hD₁).trans ((Submodule.map_comap_le _ _).trans hC₁'),
    D₂.map S.subtype, (Submodule.map_mono hD₂).trans ((Submodule.map_comap_le _ _).trans hC₂'), ?_⟩
  rw [← Submodule.map_sup]
  set D : Submodule A S := D₁ ⊔ D₂
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rintro x hxM' ⟨d, hdD, rfl⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, hxm⟩ := Submodule.mem_sup.mp (hs₁₂ ▸ hxM')
    have hdM₂ : d ∈ M₂'' := ⟨m₂, hm₂, by
      calc pS m₂ = pS m₁ + pS m₂ := by
            rw [Submodule.projectionOnto_apply_of_mem_right hMC'.symm hm₁, zero_add]
        _ = pS (S.subtype d) := by rw [← map_add, hxm]
        _ = d := Submodule.projectionOnto_apply_left hMC'.symm d⟩
    simp [Submodule.disjoint_def.mp hMD.disjoint d hdM₂ hdD]
  · rw [← top_le_iff, ← hMC'.sup_eq_top]
    refine sup_le ((le_sup_left (a := M₁') (b := M₂')).trans (hs₁₂.le.trans le_sup_left))
      fun x hxS ↦ ?_
    obtain ⟨_, ⟨m₂, hm₂, rfl⟩, d, hdD, hsd⟩ :=
      Submodule.mem_sup.mp (hMD.sup_eq_top.symm ▸ (Submodule.mem_top : (⟨x, hxS⟩ : S) ∈ ⊤))
    have hpSm₂ : (pS m₂ : X) ∈ M' := by
      have hproj : (M₁'.projection S hMC' m₂) + (pS m₂ : X) = m₂ :=
        Submodule.projection_add_projection_eq_self hMC' m₂
      rw [eq_sub_of_add_eq' hproj]
      exact M'.sub_mem (hs₁₂ ▸ Submodule.mem_sup_right hm₂)
        (hs₁₂ ▸ Submodule.mem_sup_left (Submodule.projection_apply_mem hMC' m₂))
    have hxsum : (pS m₂ : X) + (d : X) = x := congrArg Subtype.val hsd
    exact hxsum ▸ Submodule.add_mem_sup hpSm₂ ⟨d, hdD, rfl⟩

/-- Binary product instance for `Module.HasTwoExchange`. -/
instance instHasTwoExchangeProd {M₁ M₂ : Type v} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [h₁ : HasTwoExchange A M₁] [h₂ : HasTwoExchange A M₂] :
    HasTwoExchange A (M₁ × M₂) :=
  h₁.prod h₂

/-- The 2-exchange property is closed under finite indexed products of `A`-modules (with fibers in
`Type (max v w)` over a finite index type `ι : Type w`). -/
theorem HasTwoExchange.pi {ι : Type w} [Finite ι] {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] (h : ∀ i, HasTwoExchange A (M i)) :
    HasTwoExchange A (∀ i, M i) := by
  let P : ∀ (α : Type w) [Fintype α], Prop := fun α _ ↦
    ∀ {M : α → Type (max v w)} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)],
      (∀ i, HasTwoExchange A (M i)) → HasTwoExchange A (∀ i, M i)
  refine @Fintype.induction_empty_option P ?_ ?_ ?_ ι (Fintype.ofFinite ι) M _ _ h
  · intro α β _ e ih M _ _ hM
    exact (ih fun i ↦ hM (e i)).of_linearEquiv (LinearEquiv.piCongrLeft A M e)
  · intro M _ _ _
    have : Subsingleton (∀ i : PEmpty, M i) := ⟨fun _ _ ↦ funext fun i ↦ i.elim⟩
    exact hasTwoExchange_of_subsingleton
  · intro α _ ih M _ _ hM
    exact ((hM none).prod (ih fun a ↦ hM (some a))).of_linearEquiv
      (LinearEquiv.piOptionEquivProd A).symm

/-- Finite indexed product instance for `Module.HasTwoExchange`. -/
instance instHasTwoExchangePi {ι : Type w} [Finite ι] {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [h : ∀ i, HasTwoExchange A (M i)] :
    HasTwoExchange A (∀ i, M i) :=
  HasTwoExchange.pi h

/-- The 2-exchange property is closed under `Fin r`-indexed products of `A`-modules in the same
universe. -/
theorem HasTwoExchange.fin_pi {r : ℕ} {M : Fin r → Type v}
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] (h : ∀ k, HasTwoExchange A (M k)) :
    HasTwoExchange A (∀ k, M k) :=
  HasTwoExchange.pi h

/-- The 2-exchange property is closed under finite external direct sums `⨁ i, M i` of `A`-modules
(with fibers in `Type (max v w)` over a finite index type `ι : Type w`). -/
theorem HasTwoExchange.directSum {ι : Type w} [Finite ι] {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] (h : ∀ i, HasTwoExchange A (M i)) :
    HasTwoExchange A (⨁ i, M i) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (HasTwoExchange.pi h).of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι M).symm

/-- Finite external direct sum instance for `Module.HasTwoExchange`. -/
instance instHasTwoExchangeDirectSum {ι : Type w} [Finite ι] {M : ι → Type (max v w)}
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [h : ∀ i, HasTwoExchange A (M i)] :
    HasTwoExchange A (⨁ i, M i) :=
  HasTwoExchange.directSum h

/-- The 2-exchange property is closed under `Fin r`-indexed external direct sums `⨁ k, M k` of
`A`-modules in the same universe. -/
theorem HasTwoExchange.fin_directSum {r : ℕ} {M : Fin r → Type v}
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] (h : ∀ k, HasTwoExchange A (M k)) :
    HasTwoExchange A (⨁ k, M k) :=
  HasTwoExchange.directSum h

section Refinement

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- Every `A`-module of finite length satisfies the 2-exchange property. -/
theorem hasTwoExchange_of_isFiniteLength (hM : IsFiniteLength A M) : HasTwoExchange A M := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
  suffices ∀ Q : Submodule A M, HasTwoExchange A Q from
    (this ⊤).of_linearEquiv Submodule.topEquiv
  intro Q
  induction Q using WellFoundedLT.induction with
  | ind Q ih =>
  rcases subsingleton_or_nontrivial Q with hQ | hQ
  · exact hasTwoExchange_of_subsingleton
  obtain ⟨N₁, Q₁, hc, hN₁⟩ := TauCeti.exists_isCompl_isIndecomposableModule (A := A) (M := Q)
  have : IsLocalRing (Module.End A N₁) := TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) hN₁
  have hlt : Q₁.map Q.subtype < Q := by
    have hQ₁ : Q₁ ≠ ⊤ := fun htop ↦
      (Submodule.nontrivial_iff_ne_bot.mp hN₁.nontrivial) (by simpa [htop] using hc.inf_eq_bot)
    simpa using Submodule.map_strictMono_of_injective Q.injective_subtype
      (lt_top_iff_ne_top.mpr hQ₁)
  exact (hasTwoExchange_of_isLocalRing_end.prod
    ((ih _ hlt).of_linearEquiv
      (Submodule.equivMapOfInjective Q.subtype Q.injective_subtype Q₁).symm)).of_linearEquiv
    (Submodule.prodEquivOfIsCompl N₁ Q₁ hc)

/-- **Crawley–Jónsson–Azumaya Summand Refinement**: if `Module.End A M` is a local ring, `X` splits
internally as `M' ⊕ N` with `M ≃ₗ[A] M'`, and `(B i)_{i : ι}` is a finite `iSupIndep` family of
submodules spanning `X` (with *no* indecomposability assumption on the `B i`), then there exist an
index `i₀ : ι` and submodules `K, C₀` of `X` decomposing `B i₀ = K ⊕ C₀` with `M ≃ₗ[A] K` such
that `M'` is complementary to `C₀ ⊔ ⨆ j ≠ i₀, B j` in `X`. -/
theorem exists_isCompl_and_le_of_isLocalRing_end {X : Type w} [AddCommGroup X] [Module A X]
    {ι : Type x} [Finite ι] {B : ι → Submodule A X} [IsLocalRing (Module.End A M)]
    {M' N : Submodule A X} (hMN : IsCompl M' N) (e : M ≃ₗ[A] M')
    (hBi : iSupIndep B) (hBt : ⨆ i, B i = ⊤) :
    ∃ (i₀ : ι) (K C₀ : Submodule A X),
      Disjoint K C₀ ∧ K ⊔ C₀ = B i₀ ∧ Nonempty (M ≃ₗ[A] K) ∧
        IsCompl M' (C₀ ⊔ ⨆ j ≠ i₀, B j) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : IsLocalRing (Module.End A M') := e.conjRingEquiv.isLocalRing
  let pM := M'.projectionOnto N hMN
  have hsum : ∑ i, ((pM ∘ₗ (B i).subtype) ∘ₗ
      (TauCeti.internalProjection hBi hBt i).domRestrict M') = (1 : Module.End A M') := by
    refine LinearMap.ext fun x ↦ ?_
    have hx : pM (∑ i, (TauCeti.internalProjection hBi hBt i (x : X) : X)) = x := by
      rw [TauCeti.sum_coe_internalProjection hBi hBt, Submodule.projectionOnto_apply_left]
    rw [map_sum] at hx
    rw [LinearMap.sum_apply]
    simpa only [LinearMap.comp_apply, LinearMap.domRestrict_apply, Submodule.subtype_apply,
      one_apply_eq_self] using hx
  obtain ⟨i₀, -, hu₀⟩ : ∃ i₀ ∈ Finset.univ, IsUnit ((pM ∘ₗ (B i₀).subtype) ∘ₗ
      (TauCeti.internalProjection hBi hBt i₀).domRestrict M') :=
    IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one)
  have hB₀ : IsCompl (B i₀) (⨆ j, ⨆ (_ : j ≠ i₀), B j) := hBi.isCompl_biSup_ne hBt i₀
  have hπ : TauCeti.internalProjection hBi hBt i₀ = (B i₀).projectionOnto _ hB₀ := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Submodule.mem_sup.mp (hB₀.sup_eq_top.symm ▸ (Submodule.mem_top : x ∈ ⊤))
    have hzker : TauCeti.internalProjection hBi hBt i₀ z = 0 := by
      rwa [← LinearMap.mem_ker, TauCeti.ker_internalProjection]
    rw [map_add, map_add, TauCeti.internalProjection_apply_of_mem hBi hBt hy, hzker,
      Submodule.projectionOnto_apply_of_mem_left hB₀ hy,
      Submodule.projectionOnto_apply_of_mem_right hB₀ hz]
  rw [hπ] at hu₀
  obtain ⟨hd, hs, hinj, hcompl⟩ := split_summand_of_isUnit_projectionOnto hMN hB₀ hu₀
  exact ⟨i₀, _, _, hd, hs, ⟨e.trans (LinearEquiv.ofInjective _ hinj)⟩, hcompl⟩

end Refinement

end Ring

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

/-- The 1-dimensional `ℚ`-vector space `ℚ` satisfies the 2-exchange property. -/
theorem hasTwoExchange_rat : HasTwoExchange ℚ ℚ :=
  hasTwoExchange_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- The decomposable 2-dimensional `ℚ`-vector space `ℚ × ℚ` satisfies the 2-exchange property
despite having a non-local endomorphism ring. -/
theorem hasTwoExchange_rat_prod : HasTwoExchange ℚ (ℚ × ℚ) :=
  hasTwoExchange_rat.prod hasTwoExchange_rat

/-- The ring of integers `ℤ` is indecomposable as a left `ℤ`-module over itself. -/
theorem isIndecomposableModule_int : TauCeti.IsIndecomposableModule ℤ ℤ :=
  (TauCeti.isIndecomposableModule_self_iff ℤ).mpr
    ⟨inferInstance, fun _ h ↦ IsIdempotentElem.iff_eq_zero_or_one.mp h⟩

/-- The indecomposable Noetherian `ℤ`-module `ℤ` fails the 2-exchange property: by Warfield's
theorem, `HasTwoExchange ℤ ℤ` would force `Module.End ℤ ℤ` to be local, contradicting
`3 + (-2) = 1` with neither `3` nor `-2` invertible on `ℤ`. -/
theorem not_hasTwoExchange_int : ¬ HasTwoExchange ℤ ℤ := by
  intro hex
  have : IsLocalRing (Module.End ℤ ℤ) :=
    isLocalRing_end_iff_isIndecomposableModule_and_hasTwoExchange.mpr
      ⟨isIndecomposableModule_int, hex⟩
  have hsum : (3 : Module.End ℤ ℤ) + (-2 : Module.End ℤ ℤ) = 1 := by norm_num
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu3 | hu2
  · obtain ⟨k, hk⟩ := ((Module.End.isUnit_iff _).mp hu3).2 (1 : ℤ)
    have hk' : 3 * k = 1 := by simpa using hk
    omega
  · obtain ⟨k, hk⟩ := ((Module.End.isUnit_iff _).mp hu2).2 (1 : ℤ)
    have hk' : -2 * k = 1 := by simpa using hk
    omega

end Witnesses

end Module
