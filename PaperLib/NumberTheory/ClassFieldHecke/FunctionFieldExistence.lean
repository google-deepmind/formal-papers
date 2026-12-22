/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldCompat
import PaperLib.NumberTheory.ClassFieldHecke.ArtinSchreierNorm
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldKummer
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import TauCeti.GroupTheory.Index.Comap
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ExistenceInduction
import TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation

/-!
# Global Function-Field Existence Theorem and Type-0 Abelian CFT

This module completes the Type-0 existence theorem for global function fields over finite fields,
with explicit tracking of unramified places:

1. **Invariant-preserving index induction**: strengthens Milne VII, Theorem 9.5 to carry a
   level invariant `Q : OpenSubgroup G → Prop` (used for unramifiedness at a prescribed `P₀`).
2. **Constant-layer descent**: shows `constLayer hK W n hn` is unramified everywhere, and
   produces `HasEnoughRootsOfUnity` over `constLayer hK W (p - 1) _` whenever `¬ CharP E p`.
3. **Admissible idele-class subgroups**: defines `levelIdeleSubgroup` and `ffAdmissible`, closed
   under enlargement and norm preimage (preserving local unit subgroups above `P₀`).
4. **Prime-index step**: combines `exists_artinSchreier_norm_le_avoiding` (`p = char`) and
   `exists_kummer_norm_le_avoiding` (`p ≠ char`), transferring fields into `SeparableClosure K`.
5. **Existence + unramifiedness + Type-0 Global CFT**: proves
   `exists_abelianLayer_of_open_subgroup` and `functionField_global_classFieldTheory_type0`
   via `ffGlobalArtinMap`.
-/

public section

noncomputable section

open IntermediateField TauCeti.ClassFieldTheory
open scoped BigOperators

namespace TauCeti.FunctionField

/-! ### 1. Invariant-preserving index induction in a formation -/

section PreservingInduction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

private theorem exists_range_levelNorm_le_of_comap_preserving (F : Formation G)
    {Q : OpenSubgroup G → Prop} {W W₁ : OpenSubgroup G} (h₁ : W₁ ≤ W)
    {N : AddSubgroup (F.level W)}
    (h : ∃ (W₂ : OpenSubgroup G) (h₂ : W₂ ≤ W₁),
      Q W₂ ∧ (F.levelNorm h₂).range ≤ N.comap (F.levelNorm h₁)) :
    ∃ (W' : OpenSubgroup G) (h' : W' ≤ W), Q W' ∧ (F.levelNorm h').range ≤ N := by
  obtain ⟨W₂, h₂, hQW₂, hle⟩ := h
  refine ⟨W₂, h₂.trans h₁, hQW₂, ?_⟩
  rw [F.levelNorm_trans h₁ h₂, AddMonoidHom.range_comp]
  exact AddSubgroup.map_le_iff_le_comap.2 hle

private theorem nsmul_range_ne_top_of_prime_dvd_card {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card A) :
    (nsmulAddMonoidHom p : A →+ A).range ≠ ⊤ := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (Multiplicative A) := Fintype.ofFinite _
  have hcard : Fintype.card (Multiplicative A) = Nat.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr Multiplicative.toAdd
  have hmul : p ∣ Fintype.card (Multiplicative A) := hcard.symm ▸ hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative A) p hmul
  have hx0 : Multiplicative.toAdd x ≠ 0 := by
    intro h0
    have h1 : x = 1 := Multiplicative.toAdd.injective (by simpa using h0)
    rw [h1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hpx : p • Multiplicative.toAdd x = 0 := by
    have hpow : x ^ p = 1 := by rw [← hx, pow_orderOf_eq_one]
    have h2 := congrArg Multiplicative.toAdd hpow
    simpa [toAdd_pow] using h2
  intro htop
  have hsurj : Function.Surjective (nsmulAddMonoidHom p : A →+ A) :=
    AddMonoidHom.range_eq_top.1 htop
  have hinj : Function.Injective (nsmulAddMonoidHom p : A →+ A) :=
    Finite.injective_iff_surjective.2 hsurj
  exact hx0 (hinj (by simpa [nsmulAddMonoidHom_apply] using hpx))

/-- Index induction in a formation preserving an open-subgroup predicate `Q`. -/
private theorem exists_range_levelNorm_le_of_forall_prime_preserving (F : Formation G)
    (P : ∀ W : OpenSubgroup G, AddSubgroup (F.level W) → Prop)
    (Q : OpenSubgroup G → Prop)
    (hP_mono : ∀ {W : OpenSubgroup G} {N N' : AddSubgroup (F.level W)},
      P W N → N ≤ N' → P W N')
    (hP_comap : ∀ {W W' : OpenSubgroup G} (h : W' ≤ W) {N : AddSubgroup (F.level W)},
      P W N → P W' (N.comap (F.levelNorm h)))
    (hkummer : ∀ p : ℕ, p.Prime → ∀ W : OpenSubgroup G, Q W →
      ∃ W' : OpenSubgroup G, W' ≤ W ∧ Q W' ∧
        ∀ N : AddSubgroup (F.level W'), P W' N → N.FiniteIndex →
          (∀ a : F.level W', p • a ∈ N) →
            ∃ (W'' : OpenSubgroup G) (h : W'' ≤ W'), Q W'' ∧ (F.levelNorm h).range ≤ N)
    {W : OpenSubgroup G} (hQW : Q W) (N : AddSubgroup (F.level W)) (hN : P W N)
    [N.FiniteIndex] :
    ∃ (W' : OpenSubgroup G) (h : W' ≤ W), Q W' ∧ (F.levelNorm h).range ≤ N := by
  suffices key : ∀ n : ℕ, ∀ (W : OpenSubgroup G) (N : AddSubgroup (F.level W)),
      Q W → P W N → N.FiniteIndex → N.index = n →
      ∃ (W' : OpenSubgroup G) (h : W' ≤ W), Q W' ∧ (F.levelNorm h).range ≤ N from
    key _ W N hQW hN inferInstance rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W N hQW hN hfin hn
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨W, le_rfl, hQW, by rw [AddSubgroup.index_eq_one.1 hn]; exact le_top⟩
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨W', hW', hQW', hK⟩ := hkummer p hp W hQW
  set N' := N.comap (F.levelNorm hW')
  have hPN' : P W' N' := hP_comap hW' hN
  refine exists_range_levelNorm_le_of_comap_preserving F hW' ?_
  have hN'n : N'.index ≤ n := hn ▸ N.index_comap_le _
  rcases hN'n.lt_or_eq with hlt | heq
  · exact ih _ hlt W' N' hQW' hPN' inferInstance rfl
  let A := F.level W' ⧸ N'
  let N₁ : AddSubgroup (F.level W') :=
    (nsmulAddMonoidHom p : A →+ A).range.comap (QuotientAddGroup.mk' N')
  have hN'N₁ : N' ≤ N₁ :=
    (QuotientAddGroup.ker_mk' N').ge.trans (AddMonoidHom.ker_le_comap _ _)
  have hpN₁ (a : F.level W') : p • a ∈ N₁ := AddSubgroup.mem_comap.2 <|
    AddMonoidHom.mem_range.2 ⟨QuotientAddGroup.mk' N' a, by
      rw [nsmulAddMonoidHom_apply, map_nsmul]⟩
  have hN₁ : N₁ ≠ ⊤ := by
    have _ : Finite A := AddSubgroup.finite_quotient_of_finiteIndex
    refine fun htop ↦ nsmul_range_ne_top_of_prime_dvd_card hp ?_ <|
      AddSubgroup.comap_injective (QuotientAddGroup.mk'_surjective N') <|
        htop.trans (AddSubgroup.comap_top _).symm
    rw [← AddSubgroup.index_eq_card, heq]
    exact hpn
  have _ : N₁.FiniteIndex := AddSubgroup.finiteIndex_of_le hN'N₁
  obtain ⟨W₁, h₁, hQW₁, hle₁⟩ := hK N₁ (hP_mono hPN' hN'N₁) inferInstance hpN₁
  refine exists_range_levelNorm_le_of_comap_preserving F h₁ ?_
  exact ih _ (heq ▸ N'.index_comap_lt_of_range_le _ hN'N₁ hN₁ hle₁) W₁ _ hQW₁
    (hP_comap h₁ hPN') inferInstance rfl

end PreservingInduction

/-! ### 2. Constant-layer unramifiedness and roots of unity -/

section ConstantLayerDescent

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

omit [IsScalarTower Fq K (SeparableClosure K)] in
private theorem constField_eq_adjoin {d : ℕ} (hd : d ≠ 0) :
    constField Fq K d =
      IntermediateField.adjoin K (constSubfield Fq K d : Set (SeparableClosure K)) := by
  let A := IntermediateField.adjoin K (constSubfield Fq K d : Set (SeparableClosure K))
  have hle : A ≤ constField Fq K d :=
    IntermediateField.adjoin_le_iff.2 fun _ hx ↦ mem_constField_of_mem_constSubfield hx
  have _ : FiniteDimensional K (constField Fq K d) := finiteDimensional_constField hd
  have _ : FiniteDimensional K A :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hfix : A.fixingSubgroup = (constSubgroup Fq K d hd).toSubgroup := by
    ext g
    change g ∈ A.fixingSubgroup ↔ g ∈ constSubgroup Fq K d hd
    rw [IntermediateField.mem_fixingSubgroup_iff, mem_constSubgroup_iff hd]
    refine ⟨fun hg x hx ↦ hg x (IntermediateField.subset_adjoin K _ hx), fun hg x hx ↦ ?_⟩
    have h1 : A ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
      IntermediateField.adjoin_le_iff.2 fun y hy ↦
        (IntermediateField.mem_fixedField_zpowers_iff g y).2 (hg y hy)
    exact (IntermediateField.mem_fixedField_zpowers_iff g x).1 (h1 hx)
  rw [← fixedField_constSubgroup (Fq := Fq) (K := K) hd, ← hfix]
  exact InfiniteGalois.fixedField_fixingSubgroup A

/-- Every constant-field layer `constLayer hK W n hn` is unramified at every place of `K` that is
already unramified in `fixedField W`. -/
private theorem isUnramified_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) {n : ℕ} (hn : n ≠ 0) (P₀ : Place Fq K)
    (hP₀ : IsUnramifiedIn P₀ (fixedField W.toSubgroup)) :
    IsUnramifiedIn P₀ (fixedField (constLayer hK W n hn).top.toSubgroup) := by
  let W' := (constLayer hK W n hn).top
  let E := fixedField W.toSubgroup
  let E' := fixedField W'.toSubgroup
  have hW'W : W' ≤ W :=
    (constLayer hK W n hn).top_le_ground.trans (ground_constLayer hK W n hn).le
  have hEE' : E ≤ E' := IntermediateField.fixedField_antitone (OpenSubgroup.toSubgroup_le.1 hW'W)
  let _ : Algebra E E' := (IntermediateField.inclusion hEE').toRingHom.toAlgebra
  have _ : IsScalarTower Fq E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower E E' (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite K E E'
  have _ : Algebra.IsIntegral E E' := Algebra.IsIntegral.of_finite E E'
  have hE : IsFunctionField Fq E := hK.finite_extension (E := E)
  have hE' : IsFunctionField Fq E' := hK.finite_extension (E := E')
  let m := constDeg hK W * n
  have hm : m ≠ 0 := mul_ne_zero (constDeg_ne_zero hK W) hn
  let kE := constSubfield Fq K m
  have _ : Finite kE := finite_constSubfield hm
  have hkE_le : kE ≤ E'.toSubfield := fun x hx ↦ by
    have h1 : E' = E ⊔ constField Fq K m := fixedField_top_constLayer hK W n hn
    rw [h1]
    exact (le_sup_right : constField Fq K m ≤ E ⊔ constField Fq K m)
      (mem_constField_of_mem_constSubfield hx)
  let _ : Algebra Fq kE :=
    ((algebraMap Fq (SeparableClosure K)).codRestrict kE.toSubring
      (algebraMap_mem_constSubfield hm)).toAlgebra
  let _ : Algebra kE E' :=
    (kE.subtype.codRestrict E'.toSubring fun x ↦ hkE_le x.property).toAlgebra
  have _ : IsScalarTower Fq kE E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional Fq kE := Module.Finite.of_finite
  have _ : Algebra.IsSeparable Fq kE := inferInstance
  have hcomp : constantCompositum E kE E' = ⊤ :=
    constantCompositum_eq_top_of_sup (F := E) (E := E') (kE := kE) (C := constField Fq K m)
      (fun _ ↦ rfl) (constField_eq_adjoin hm) (fixedField_top_constLayer hK W n hn)
  have hall : ∀ P : Place Fq E, P.IsUnramified (k' := Fq) (F' := E') := fun P ↦
    (isUnramified_iff_forall_ramificationIdx_eq_one hE P).2 fun Q _ ↦ by
      let Q' : Place kE E' := Place.constantsEquiv Fq kE E' Q
      have hQ' : Q'.ramificationIdx E = 1 :=
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := Fq) hcomp Q'
      simpa only [Q', Place.ramificationIdx_def, Place.valuation_constantsEquiv] using hQ'
  exact (Place.isUnramified_tower_iff (k₀ := Fq) (k₁ := Fq) (k₂ := Fq)
    (F₀ := K) (F₁ := E) (F₂ := E') hE' P₀).2 ⟨hP₀, fun P _ ↦ hall P⟩

/-- If `¬ CharP (fixedField W) p` for prime `p`, then the top field of
`constLayer hK W (p - 1) _` contains all `p`-th roots of unity. -/
private theorem hasEnoughRootsOfUnity_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) {p : ℕ} [Fact p.Prime]
    (hchar : ¬ CharP (fixedField W.toSubgroup) p) :
    HasEnoughRootsOfUnity
      (fixedField (constLayer hK W (p - 1)
        (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne').top.toSubgroup) p := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hndvd : ¬ p ∣ Nat.card Fq := by
    intro hdvd
    let _ : Fintype Fq := Fintype.ofFinite Fq
    obtain ⟨n, _, hcard⟩ := FiniteField.card Fq (ringChar Fq)
    rw [Nat.card_eq_fintype_card, hcard] at hdvd
    have hp_eq : p = ringChar Fq :=
      (Nat.prime_dvd_prime_iff_eq hp (CharP.char_is_prime Fq (ringChar Fq))).1
        (hp.dvd_of_dvd_pow hdvd)
    have _ : CharP Fq p := hp_eq ▸ ringChar.charP Fq
    exact hchar (charP_of_injective_algebraMap (algebraMap Fq _).injective p)
  let hpm1 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  let W' := (constLayer hK W (p - 1) hpm1).top
  let m := constDeg hK W'
  have hm : m ≠ 0 := constDeg_ne_zero hK W'
  have hm_eq : m = constDeg hK W * (p - 1) := constDeg_top_constLayer hK W (p - 1) hpm1
  let k' := constSubfield Fq K m
  have _ : Finite k' := finite_constSubfield hm
  let _ : Fintype k' := Fintype.ofFinite k'
  have hk_card : Nat.card k' = Nat.card Fq ^ m := natCard_constSubfield hm
  have hflt : (Nat.card Fq : ZMod p) ^ (p - 1) = 1 := by
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff (Nat.card Fq) p).1 h0)
  have hk_mod : (Nat.card k' : ZMod p) = 1 := by
    rw [hk_card, hm_eq, mul_comm, pow_mul, Nat.cast_pow, Nat.cast_pow, hflt, one_pow]
  have hdvd_units : p ∣ Fintype.card k'ˣ := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, ← ZMod.natCast_eq_zero_iff]
    have hpos : 1 ≤ Nat.card k' := Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
    rw [Nat.cast_sub hpos, hk_mod, Nat.cast_one, sub_self]
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card (G := k'ˣ) p hdvd_units
  have hord : orderOf (ζ : k') = p := (orderOf_units (y := ζ)).trans hζ
  have hprim : IsPrimitiveRoot (ζ : k') p := IsPrimitiveRoot.iff_orderOf.2 hord
  have _ : HasEnoughRootsOfUnity k' p := ⟨⟨(ζ : k'), hprim⟩, rootsOfUnity.isCyclic k' p⟩
  let ι : k' →+* fixedField W'.toSubgroup :=
    k'.subtype.codRestrict (fixedField W'.toSubgroup).toSubring fun x ↦
      constSubfield_constDeg_le_fixedField hK W' x.property
  exact hasEnoughRootsOfUnity_of_ringHom ι

end ConstantLayerDescent

/-! ### 3. Admissible idele-class subgroups and norm preimages -/

section AdmissibleSubgroups

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

omit [Finite Fq] in
/-- Tower descent for `IsUnramifiedIn`: if `P₀` is unramified in `M` and `E ≤ M`, then `P₀` is
unramified in `E`. -/
private theorem isUnramifiedIn_of_le (hK : IsFunctionField Fq K)
    {E M : IntermediateField K (SeparableClosure K)} (hEM : E ≤ M)
    [FiniteDimensional K M] (P₀ : Place Fq K)
    (hM : IsUnramifiedIn P₀ M) : IsUnramifiedIn P₀ E := by
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  have _ : IsScalarTower Fq E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite K E M
  have _ : Algebra.IsIntegral E M := Algebra.IsIntegral.of_finite E M
  exact ((Place.isUnramified_tower_iff (k₀ := Fq) (k₁ := Fq) (k₂ := Fq)
    (F₀ := K) (F₁ := E) (F₂ := M) (hK.finite_extension (E := M)) P₀).1 hM).1

omit [Finite Fq] in
/-- Tower ascent for `IsUnramifiedIn` combined with an `E`-isomorphism `f : M ≃ₐ[E] M'`. -/
private theorem isUnramifiedIn_of_algEquiv_tower (hK : IsFunctionField Fq K)
    {E M' : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K M']
    [Algebra E M'] [IsScalarTower Fq E M'] [IsScalarTower K E M'] [FiniteDimensional E M']
    {M : Type} [Field M] [Algebra Fq M] [Algebra E M] [IsScalarTower Fq E M]
    [FiniteDimensional E M] (f : M ≃ₐ[E] M') (P₀ : Place Fq K)
    (hE : IsUnramifiedIn P₀ E)
    (hM : have _hScM : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _hScE : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _hIntM : Algebra.IsIntegral E M := Algebra.IsIntegral.of_finite E M
      ∀ P : Place Fq E, P.restrict Fq K = P₀ → P.IsUnramified (k' := Fq) (F' := M)) :
    IsUnramifiedIn P₀ M' := by
  have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral E M := Algebra.IsIntegral.of_finite E M
  have _ : Algebra.IsIntegral E M' := Algebra.IsIntegral.of_finite E M'
  exact (Place.isUnramified_tower_iff (k₀ := Fq) (k₁ := Fq) (k₂ := Fq)
    (F₀ := K) (F₁ := E) (F₂ := M') (hK.finite_extension (E := M')) P₀).2
    ⟨hE, fun P hP ↦ (Place.isUnramified_iff_of_algEquiv P f).1 (hM P hP)⟩

/-- The idele subgroup of `fixedField W` corresponding to a level subgroup `N ≤ A^W`. -/
private def levelIdeleSubgroup (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (N : AddSubgroup ((ffGlobalFormation hK).level W)) :
    Subgroup (FunctionFieldIdeleGroup Fq (fixedField W.toSubgroup)) where
  carrier := {a | ffIdeleClassLevelEquiv hK (U := W) rfl (.ofMul (QuotientGroup.mk a)) ∈ N}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ffIdeleClassLevelEquiv hK (U := W) rfl (.ofMul (QuotientGroup.mk (a * b))) ∈ N
    rw [QuotientGroup.mk_mul, ofMul_mul, map_add]
    exact N.add_mem ha hb
  inv_mem' {a} ha := by
    change ffIdeleClassLevelEquiv hK (U := W) rfl (.ofMul (QuotientGroup.mk a⁻¹)) ∈ N
    rw [QuotientGroup.mk_inv, ofMul_inv, map_neg]
    exact N.neg_mem ha

omit [Finite Fq] in
private theorem mem_levelIdeleSubgroup_iff (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (N : AddSubgroup ((ffGlobalFormation hK).level W))
    (a : FunctionFieldIdeleGroup Fq (fixedField W.toSubgroup)) :
    a ∈ levelIdeleSubgroup hK W N ↔
      ffIdeleClassLevelEquiv hK (U := W) rfl (.ofMul (QuotientGroup.mk a)) ∈ N := Iff.rfl

omit [Finite Fq] in
private theorem levelIdeleSubgroup_mono (hK : IsFunctionField Fq K)
    {W : OpenSubgroup (AbsoluteGaloisGroup K)}
    {N N' : AddSubgroup ((ffGlobalFormation hK).level W)} (h : N ≤ N') :
    levelIdeleSubgroup hK W N ≤ levelIdeleSubgroup hK W N' :=
  fun _ ha ↦ h ha

private theorem levelIdeleSubgroup_comap_levelNorm (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    [Algebra (fixedField W.toSubgroup) (fixedField W'.toSubgroup)]
    [IsScalarTower Fq (fixedField W.toSubgroup) (fixedField W'.toSubgroup)]
    [IsScalarTower (fixedField W.toSubgroup) (fixedField W'.toSubgroup) (SeparableClosure K)]
    [FiniteDimensional (fixedField W.toSubgroup) (fixedField W'.toSubgroup)]
    (N : AddSubgroup ((ffGlobalFormation hK).level W)) :
    levelIdeleSubgroup hK W' (N.comap ((ffGlobalFormation hK).levelNorm h)) =
      (levelIdeleSubgroup hK W N).comap
        (ffIdeleNorm Fq (fixedField W.toSubgroup) (fixedField W'.toSubgroup)
          (hK.finite_extension (E := fixedField W.toSubgroup))).toMonoidHom := by
  ext a
  rw [mem_levelIdeleSubgroup_iff, AddSubgroup.mem_comap, Subgroup.mem_comap,
    mem_levelIdeleSubgroup_iff, levelNorm_ffIdeleClassLevelEquiv hK h rfl rfl]
  simp only [ffIdeleClassNorm_mk]
  rfl

/-- The relative idele norm sends local units at `Q'` into local units at `Q = Q'|_E`. -/
private theorem ffIdeleNorm_localUnitIdeleSubgroup_le {E E' : Type*} [Field E] [Field E']
    [Algebra Fq E] [Algebra Fq E'] [Algebra E E'] [IsScalarTower Fq E E'] [FiniteDimensional E E']
    (hE : IsFunctionField Fq E) (Q' : Place Fq E') :
    (localUnitIdeleSubgroup Q').map (ffIdeleNorm Fq E E' hE).toMonoidHom ≤
      localUnitIdeleSubgroup (Q'.restrict Fq E) := by
  let Q := Q'.restrict Fq E
  let _ := Q.completionExtensionAlgebra Q' rfl
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  change ffIdeleNorm Fq E E' hE (ofPlaceCompletionUnits Q' u) ∈ localUnitIdeleSubgroup Q
  rw [ffIdeleNorm_ofPlaceCompletionUnits Fq E E' hE Q Q' rfl u]
  refine ⟨Algebra.normUnits Q.Completion u, ⟨?_, ?_⟩, rfl⟩
  · change (Algebra.normUnits Q.Completion u : Q.Completion) ∈ Q.completionPlace.integers
    rw [Algebra.coe_normUnits]
    exact ffNorm_mem_completionIntegers hE Q Q' rfl hu.1
  · change (((Algebra.normUnits Q.Completion u)⁻¹ : Q.Completionˣ) : Q.Completion) ∈
        Q.completionPlace.integers
    rw [← map_inv, Algebra.coe_normUnits]
    exact ffNorm_mem_completionIntegers hE Q Q' rfl hu.2

/-- Admissible level subgroups for the existence induction: open in the idele topology, and
containing all local unit groups above `P₀` whenever `P₀? = some P₀`. -/
private def ffAdmissible (hK : IsFunctionField Fq K) (P₀? : Option (Place Fq K))
    (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (N : AddSubgroup ((ffGlobalFormation hK).level W)) : Prop :=
  let _ : IsScalarTower Fq Fq (fixedField W.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  IsOpen (levelIdeleSubgroup hK W N :
      Set (FunctionFieldIdeleGroup Fq (fixedField W.toSubgroup))) ∧
    ∀ P₀ ∈ P₀?, ∀ Q : Place Fq (fixedField W.toSubgroup), Q.restrict Fq K = P₀ →
      localUnitIdeleSubgroup Q ≤ levelIdeleSubgroup hK W N

omit [Finite Fq] in
private theorem ffAdmissible_mono (hK : IsFunctionField Fq K) (P₀? : Option (Place Fq K))
    {W : OpenSubgroup (AbsoluteGaloisGroup K)}
    {N N' : AddSubgroup ((ffGlobalFormation hK).level W)}
    (hN : ffAdmissible hK P₀? W N) (hle : N ≤ N') : ffAdmissible hK P₀? W N' :=
  ⟨Subgroup.isOpen_mono (levelIdeleSubgroup_mono hK hle) hN.1,
    fun P₀ hP₀ Q hQ ↦ (hN.2 P₀ hP₀ Q hQ).trans (levelIdeleSubgroup_mono hK hle)⟩

private theorem ffAdmissible_comap (hK : IsFunctionField Fq K) (P₀? : Option (Place Fq K))
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    {N : AddSubgroup ((ffGlobalFormation hK).level W)}
    (hN : ffAdmissible hK P₀? W N) :
    ffAdmissible hK P₀? W' (N.comap ((ffGlobalFormation hK).levelNorm h)) := by
  have hEE' : fixedField W.toSubgroup ≤ fixedField W'.toSubgroup :=
    IntermediateField.fixedField_antitone (OpenSubgroup.toSubgroup_le.1 h)
  let _ : Algebra (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    (IntermediateField.inclusion hEE').toRingHom.toAlgebra
  have _ : IsScalarTower Fq (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (fixedField W.toSubgroup) (fixedField W'.toSubgroup)
      (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq (fixedField W.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq (fixedField W'.toSubgroup) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have _ : Algebra.IsIntegral (fixedField W.toSubgroup) (fixedField W'.toSubgroup) :=
    Algebra.IsIntegral.of_finite _ _
  have hE : IsFunctionField Fq (fixedField W.toSubgroup) :=
    hK.finite_extension (E := fixedField W.toSubgroup)
  have hcomap := levelIdeleSubgroup_comap_levelNorm hK h N
  constructor
  · rw [hcomap]
    exact hN.1.preimage (ffIdeleNorm Fq _ _ hE).continuous
  · intro P₀ hP₀ Q' hQ'
    rw [hcomap]
    have hQ : (Q'.restrict Fq (fixedField W.toSubgroup)).restrict Fq K = P₀ := by
      rw [Place.restrict_restrict]; exact hQ'
    exact Subgroup.map_le_iff_le_comap.1
      ((ffIdeleNorm_localUnitIdeleSubgroup_le hE Q').trans
        (hN.2 P₀ hP₀ (Q'.restrict Fq (fixedField W.toSubgroup)) hQ))

end AdmissibleSubgroups

/-! ### 4. Prime-index existence step -/

/-- Abstract-type wrapper dispatching between Artin-Schreier (`CharP E p`) and Kummer
(`HasEnoughRootsOfUnity E p`), returning a finite separable extension `M : Type` without exposing
`SeparableClosure E` in its signature. -/
private theorem exists_prime_extension_norm_le_avoiding {Fq E : Type} [Field Fq] [Finite Fq]
    [Field E] [Algebra Fq E] (hE : IsFunctionField Fq E) (p : ℕ) [Fact p.Prime]
    (hcase : CharP E p ∨ HasEnoughRootsOfUnity E p)
    {H : Subgroup (FunctionFieldIdeleGroup Fq E)}
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq E)))
    (hpow : (powMonoidHom (α := FunctionFieldIdeleGroup Fq E) p).range ≤ H)
    (T : Finset (Place Fq E)) (hT : ∀ P ∈ T, localUnitIdeleSubgroup P ≤ H) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra Fq M) (_ : Algebra E M)
      (_ : IsScalarTower Fq E M) (_ : FiniteDimensional E M) (_ : Algebra.IsSeparable E M),
      (have _hSc : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        ∀ P ∈ T, P.IsUnramified (k' := Fq) (F' := M)) ∧
      (ffIdeleClassNorm (L := M) hE).toMonoidHom.range ≤
        H.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hE).range) := by
  let _ : Algebra Fq (SeparableClosure E) :=
    RingHom.toAlgebra ((algebraMap E (SeparableClosure E)).comp (algebraMap Fq E))
  have _ : IsScalarTower Fq E (SeparableClosure E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rcases hcase with hchar | hroots
  · obtain ⟨M, _, _, _, hunram, hnorm⟩ :=
      exists_artinSchreier_norm_le_avoiding hE p hH_open hpow T hT
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hunram, hnorm⟩
  · obtain ⟨M, _, _, _, hunram, hnorm⟩ :=
      exists_kummer_norm_le_avoiding hE p hH_open hpow T hT
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hunram, hnorm⟩

section PrimeStep

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

omit [Finite Fq] [Algebra Fq K] [Algebra Fq (SeparableClosure K)]
  [IsScalarTower Fq K (SeparableClosure K)] in
private theorem exists_intermediateField_algEquiv {E : IntermediateField K (SeparableClosure K)}
    (M : Type) [Field M] [Algebra E M] [Algebra.IsSeparable E M] :
    ∃ (M' : IntermediateField K (SeparableClosure K)) (hEM' : E ≤ M'),
      let _ : Algebra E M' := (IntermediateField.inclusion hEM').toRingHom.toAlgebra
      Nonempty (M ≃ₐ[E] M') := by
  let ι : M →ₐ[E] SeparableClosure K := IsSepClosed.lift
  let M' : IntermediateField K (SeparableClosure K) := ι.fieldRange.restrictScalars K
  have hEM' : E ≤ M' := fun x hx ↦
    ⟨algebraMap E M ⟨x, hx⟩, by simp [ι.commutes ⟨x, hx⟩]⟩
  let _ : Algebra E M' := (IntermediateField.inclusion hEM').toRingHom.toAlgebra
  refine ⟨M', hEM', ⟨AlgEquiv.ofBijective
    { toFun := fun x ↦ ⟨ι x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ι x y)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun x y ↦ Subtype.ext (map_add ι x y)
      commutes' := fun x ↦ Subtype.ext (ι.commutes x) }
    ⟨fun x y hxy ↦ ι.injective (congrArg Subtype.val hxy),
     fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩⟩⟩

private theorem levelNorm_range_le_of_ideleClassNorm_le (hK : IsFunctionField Fq K)
    {W' W'' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW'' : W'' ≤ W')
    {M' : IntermediateField K (SeparableClosure K)} [FiniteDimensional K M']
    [Algebra (fixedField W'.toSubgroup) M']
    [IsScalarTower Fq (fixedField W'.toSubgroup) M']
    [IsScalarTower (fixedField W'.toSubgroup) M' (SeparableClosure K)]
    [FiniteDimensional (fixedField W'.toSubgroup) M']
    (hM' : fixedField W''.toSubgroup = M')
    {N : AddSubgroup ((ffGlobalFormation hK).level W')}
    (hnorm' : (ffIdeleClassNorm (L := M')
        (hK.finite_extension (E := fixedField W'.toSubgroup))).toMonoidHom.range ≤
      (levelIdeleSubgroup hK W' N).map
        (QuotientGroup.mk' (functionFieldPrincipalIdeleHom
          (hK.finite_extension (E := fixedField W'.toSubgroup))).range)) :
    ((ffGlobalFormation hK).levelNorm hW'').range ≤ N := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := (ffIdeleClassLevelEquiv hK (U := W'') hM').surjective a
  rw [← hc]
  obtain ⟨c, rfl⟩ := Additive.ofMul.surjective c
  rw [levelNorm_ffIdeleClassLevelEquiv hK hW'' rfl hM']
  obtain ⟨x, hx, hxc⟩ := hnorm' ⟨c, rfl⟩
  have hxc' : (x : FunctionFieldIdeleClassGroup
      (hK.finite_extension (E := fixedField W'.toSubgroup))) =
      ffIdeleClassNorm (L := M') (hK.finite_extension (E := fixedField W'.toSubgroup)) c := hxc
  rw [← hxc']
  exact (mem_levelIdeleSubgroup_iff hK W' N x).1 hx

/-- Transfer a finite separable extension `M` of `fixedField W'` into `SeparableClosure K` as
an open subgroup `W'' ≤ W'` of `AbsoluteGaloisGroup K`, preserving unramifiedness at `P₀?` and
norm-group containment. -/
private theorem exists_openSubgroup_of_finite_separable (hK : IsFunctionField Fq K)
    {W' : OpenSubgroup (AbsoluteGaloisGroup K)} (P₀? : Option (Place Fq K))
    (hQW' : ∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W'.toSubgroup))
    {N : AddSubgroup ((ffGlobalFormation hK).level W')}
    (M : Type) [Field M] [Algebra Fq M] [Algebra (fixedField W'.toSubgroup) M]
    [IsScalarTower Fq (fixedField W'.toSubgroup) M]
    [FiniteDimensional (fixedField W'.toSubgroup) M]
    [Algebra.IsSeparable (fixedField W'.toSubgroup) M]
    (hMunram :
      have _hSc : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _hScE : IsScalarTower Fq Fq (fixedField W'.toSubgroup) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      ∀ P₀ ∈ P₀?, ∀ P : Place Fq (fixedField W'.toSubgroup), P.restrict Fq K = P₀ →
        P.IsUnramified (k' := Fq) (F' := M))
    (hnorm : (ffIdeleClassNorm (L := M)
        (hK.finite_extension (E := fixedField W'.toSubgroup))).toMonoidHom.range ≤
      (levelIdeleSubgroup hK W' N).map
        (QuotientGroup.mk' (functionFieldPrincipalIdeleHom
          (hK.finite_extension (E := fixedField W'.toSubgroup))).range)) :
    ∃ (W'' : OpenSubgroup (AbsoluteGaloisGroup K)) (h : W'' ≤ W'),
      (∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W''.toSubgroup)) ∧
      ((ffGlobalFormation hK).levelNorm h).range ≤ N := by
  let E := fixedField W'.toSubgroup
  have hE : IsFunctionField Fq E := hK.finite_extension (E := E)
  obtain ⟨M', hEM', ⟨f⟩⟩ := exists_intermediateField_algEquiv (E := E) M
  let _ : Algebra E M' := (IntermediateField.inclusion hEM').toRingHom.toAlgebra
  have _ : IsScalarTower Fq E M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K E M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower E M' (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional E M' := Module.Finite.equiv f.toLinearEquiv
  have _ : FiniteDimensional K M' := Module.Finite.trans E M'
  let W'' : OpenSubgroup (AbsoluteGaloisGroup K) :=
    ⟨M'.fixingSubgroup, (InfiniteGalois.isOpen_iff_finite M').2 inferInstance⟩
  have hM' : fixedField W''.toSubgroup = M' := InfiniteGalois.fixedField_fixingSubgroup M'
  have hW'' : W'' ≤ W' := OpenSubgroup.toSubgroup_le.1 <|
    (IntermediateField.fixingSubgroup_antitone hEM').trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨W'.toSubgroup, W'.isClosed⟩).le
  refine ⟨W'', hW'', ?_, ?_⟩
  · intro P₀ hP₀
    have hM'_unram : IsUnramifiedIn P₀ M' :=
      isUnramifiedIn_of_algEquiv_tower hK f P₀ (hQW' P₀ hP₀) (hMunram P₀ hP₀)
    exact hM'.symm ▸ hM'_unram
  · exact levelNorm_range_le_of_ideleClassNorm_le hK hW'' hM'
      ((range_ffIdeleClassNorm_eq_of_algEquiv hE f).symm.trans_le hnorm)

/-- Prime-index step for the existence induction, dispatching between Artin-Schreier (`p = char`)
and constant-layer + Kummer (`p ≠ char`) while preserving unramifiedness at `P₀?`. -/
private theorem ffExistence_prime_step (hK : IsFunctionField Fq K) (P₀? : Option (Place Fq K))
    (p : ℕ) (hp : p.Prime) (W : OpenSubgroup (AbsoluteGaloisGroup K))
    (hQ : ∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W.toSubgroup)) :
    ∃ W' : OpenSubgroup (AbsoluteGaloisGroup K), W' ≤ W ∧
      (∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W'.toSubgroup)) ∧
      ∀ N : AddSubgroup ((ffGlobalFormation hK).level W'),
        ffAdmissible hK P₀? W' N → N.FiniteIndex →
        (∀ a : (ffGlobalFormation hK).level W', p • a ∈ N) →
          ∃ (W'' : OpenSubgroup (AbsoluteGaloisGroup K)) (h : W'' ≤ W'),
            (∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W''.toSubgroup)) ∧
            ((ffGlobalFormation hK).levelNorm h).range ≤ N := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let buildStep (W' : OpenSubgroup (AbsoluteGaloisGroup K)) (hW' : W' ≤ W)
      (hQW' : ∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W'.toSubgroup))
      (hcase : CharP (fixedField W'.toSubgroup) p ∨
        HasEnoughRootsOfUnity (fixedField W'.toSubgroup) p) :
      ∃ W' : OpenSubgroup (AbsoluteGaloisGroup K), W' ≤ W ∧
        (∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W'.toSubgroup)) ∧
        ∀ N : AddSubgroup ((ffGlobalFormation hK).level W'),
          ffAdmissible hK P₀? W' N → N.FiniteIndex →
          (∀ a : (ffGlobalFormation hK).level W', p • a ∈ N) →
            ∃ (W'' : OpenSubgroup (AbsoluteGaloisGroup K)) (h : W'' ≤ W'),
              (∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W''.toSubgroup)) ∧
              ((ffGlobalFormation hK).levelNorm h).range ≤ N := by
    refine ⟨W', hW', hQW', fun N hN _ hpN ↦ ?_⟩
    let E := fixedField W'.toSubgroup
    have hE : IsFunctionField Fq E := hK.finite_extension (E := E)
    have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hTfin : {P : Place Fq E | ∃ P₀ ∈ P₀?, P.restrict Fq K = P₀}.Finite := by
      cases P₀? with
      | none => simp
      | some P₀ =>
        have hEq : {P : Place Fq E | ∃ P₁ ∈ some P₀, P.restrict Fq K = P₁} =
            {P : Place Fq E | P.restrict Fq K = P₀} := by ext P; simp [eq_comm]
        rw [hEq]
        exact Place.finite_setOf_restrict_eq (k' := Fq) (F' := E) Fq K P₀
    let T : Finset (Place Fq E) := hTfin.toFinset
    have hpow : (powMonoidHom (α := FunctionFieldIdeleGroup Fq E) p).range ≤
        levelIdeleSubgroup hK W' N := by
      rintro _ ⟨a, rfl⟩
      rw [mem_levelIdeleSubgroup_iff, powMonoidHom_apply, QuotientGroup.mk_pow, ofMul_pow,
        map_nsmul]
      exact hpN _
    have hT : ∀ P ∈ T, localUnitIdeleSubgroup P ≤ levelIdeleSubgroup hK W' N := by
      intro P hPT
      obtain ⟨P₀, hP₀, hres⟩ := hTfin.mem_toFinset.1 hPT
      exact hN.2 P₀ hP₀ P hres
    obtain ⟨M, _, _, _, _, _, _, hMunram, hnorm⟩ :=
      exists_prime_extension_norm_le_avoiding hE p hcase hN.1 hpow T hT
    exact exists_openSubgroup_of_finite_separable hK P₀? hQW' M
      (fun P₀ hP₀ P hP ↦ hMunram P (hTfin.mem_toFinset.2 ⟨P₀, hP₀, hP⟩)) hnorm
  by_cases hchar : CharP (fixedField W.toSubgroup) p
  · exact buildStep W le_rfl hQ (Or.inl hchar)
  · let hpm1 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
    let W' := (constLayer hK W (p - 1) hpm1).top
    have hW' : W' ≤ W :=
      (constLayer hK W (p - 1) hpm1).top_le_ground.trans (ground_constLayer hK W (p - 1) hpm1).le
    have hQW' : ∀ P₀ ∈ P₀?, IsUnramifiedIn P₀ (fixedField W'.toSubgroup) :=
      fun P₀ hP₀ ↦ isUnramified_constLayer hK W hpm1 P₀ (hQ P₀ hP₀)
    exact buildStep W' hW' hQW' (Or.inr (hasEnoughRootsOfUnity_constLayer hK W hchar))

end PrimeStep

/-! ### 5. Global existence with unramifiedness and Type-0 abelian CFT -/

section Type0CFT

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

/-- Ground-level `ℤ`-submodule of `(ffGlobalFormation hK).level ⊤` corresponding to a subgroup
`H ≤ 𝔸_Kˣ` containing `Kˣ`. -/
private def groundLevelSubmodule (hK : IsFunctionField Fq K)
    (H : Subgroup (FunctionFieldIdeleGroup Fq K)) :
    Submodule ℤ ((ffGlobalFormation hK).level ⊤) :=
  (AddSubgroup.comap (ffGlobalGroundEquiv hK).symm.toAddMonoidHom
    (Subgroup.toAddSubgroup
      (H.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hK).range)))).toIntSubmodule

omit [Finite Fq] [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
private theorem mem_map_mk'_iff (hK : IsFunctionField Fq K)
    {H : Subgroup (FunctionFieldIdeleGroup Fq K)}
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H)
    (a : FunctionFieldIdeleGroup Fq K) :
    (a : FunctionFieldIdeleClassGroup hK) ∈
      H.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hK).range) ↔ a ∈ H := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨b, hb, hba⟩
    have hdiff : b⁻¹ * a ∈ (functionFieldPrincipalIdeleHom hK).range :=
      QuotientGroup.eq.1 hba
    have ha : a = b * (b⁻¹ * a) := by simp
    rw [ha]
    exact H.mul_mem hb (hprin hdiff)
  · intro ha
    exact ⟨a, ha, rfl⟩

omit [Finite Fq] in
private theorem mem_groundLevelSubmodule_iff (hK : IsFunctionField Fq K)
    {H : Subgroup (FunctionFieldIdeleGroup Fq K)}
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H)
    (a : FunctionFieldIdeleGroup Fq K) :
    ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)) ∈
      groundLevelSubmodule hK H ↔ a ∈ H := by
  change (ffGlobalGroundEquiv hK).symm
      (ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK))) ∈
    Subgroup.toAddSubgroup
      (H.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hK).range)) ↔ a ∈ H
  rw [AddEquiv.symm_apply_apply]
  exact mem_map_mk'_iff hK hprin a

omit [Finite Fq] in
private theorem groundLevelSubmodule_finiteIndex (hK : IsFunctionField Fq K)
    {H : Subgroup (FunctionFieldIdeleGroup Fq K)} [H.FiniteIndex]
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H) :
    (groundLevelSubmodule hK H).toAddSubgroup.FiniteIndex := by
  let q := QuotientGroup.mk' (functionFieldPrincipalIdeleHom hK).range
  have hcomap : (H.map q).comap q = H := by
    ext a
    exact mem_map_mk'_iff hK hprin a
  have hidx1 : (H.map q).index = H.index := by
    rw [← Subgroup.index_comap_of_surjective (H.map q) (QuotientGroup.mk'_surjective _), hcomap]
  have hidx2 : (groundLevelSubmodule hK H).toAddSubgroup.index = (H.map q).index := by
    rw [← Subgroup.index_toAddSubgroup]
    exact AddSubgroup.index_comap_of_surjective _ (ffGlobalGroundEquiv hK).symm.surjective
  exact ⟨by rw [hidx2, hidx1]; exact Subgroup.FiniteIndex.index_ne_zero⟩

omit [Finite Fq] [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
private theorem ffIdeleExtension_ffIdeleEquiv_symm {E : Type*} [Field E] [Algebra Fq E]
    [Algebra K E] [IsScalarTower Fq K E] [FiniteDimensional K E]
    (e : K ≃ₐ[K] E) (b : FunctionFieldIdeleGroup Fq E) :
    ffIdeleExtension Fq K E (ffIdeleEquiv Fq (e.restrictScalars Fq).symm b) = b := by
  apply Units.ext
  rw [coe_ffIdeleExtension, coe_ffIdeleEquiv]
  have h1 := ffAdeleEquiv_ffAdeleExtension Fq K e
    ((ffIdeleEquiv Fq (e.restrictScalars Fq).symm b : FunctionFieldIdeleGroup Fq K) :
      FunctionFieldAdeleRing Fq K)
  rw [ffAdeleExtension_self, RingHom.id_apply, coe_ffIdeleEquiv] at h1
  rw [← h1, ← ffAdeleEquiv_symm Fq (e.restrictScalars Fq)]
  exact (ffAdeleEquiv Fq (e.restrictScalars Fq)).apply_symm_apply b

omit [Finite Fq] in
private theorem ffIdeleClassLevelEquiv_eq_ffGlobalGroundEquiv_of_eq_bot (hK : IsFunctionField Fq K)
    {E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K E]
    (hE_top : fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup = E)
    (hE_bot : E = ((⊥ : FiniteGaloisIntermediateField K (SeparableClosure K)) :
      IntermediateField K (SeparableClosure K)))
    (eE_K : K ≃ₐ[K] E) (b : FunctionFieldIdeleGroup Fq E) :
    ffIdeleClassLevelEquiv hK (U := ⊤) hE_top (.ofMul (QuotientGroup.mk b)) =
      ffGlobalGroundEquiv hK
        (.ofMul (QuotientGroup.mk (ffIdeleEquiv Fq (eE_K.restrictScalars Fq).symm b))) := by
  subst hE_bot
  apply Subtype.ext
  rw [ffGlobalGroundEquiv_mk, ffIdeleClassLevelEquiv_mk,
    ffIdeleCoeffOfIntermediateField_coe
      (⊥ : FiniteGaloisIntermediateField K (SeparableClosure K)),
    ffIdeleExtension_ffIdeleEquiv_symm eE_K b]

omit [Finite Fq] in
private theorem ffIdeleClassLevelEquiv_top_eq_ffGlobalGroundEquiv (hK : IsFunctionField Fq K)
    (eB_K : K ≃ₐ[K] fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup)
    (b : FunctionFieldIdeleGroup Fq
      (fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup)) :
    ffIdeleClassLevelEquiv hK (U := ⊤) rfl (.ofMul (QuotientGroup.mk b)) =
      ffGlobalGroundEquiv hK
        (.ofMul (QuotientGroup.mk (ffIdeleEquiv Fq (eB_K.restrictScalars Fq).symm b))) :=
  ffIdeleClassLevelEquiv_eq_ffGlobalGroundEquiv_of_eq_bot hK rfl
    (TauCeti.fixedField_toSubgroup_top K) eB_K b

omit [Finite Fq] in
private theorem groundLevelSubmodule_ffAdmissible (hK : IsFunctionField Fq K)
    {H : Subgroup (FunctionFieldIdeleGroup Fq K)}
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq K)))
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H)
    (P₀? : Option (Place Fq K))
    (hP₀? : ∀ P₀ ∈ P₀?, localUnitIdeleSubgroup P₀ ≤ H) :
    ffAdmissible hK P₀? ⊤ (groundLevelSubmodule hK H).toAddSubgroup := by
  let B := fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup
  have hB_eq : B = ⊥ := TauCeti.fixedField_toSubgroup_top K
  have _ : IsScalarTower Fq Fq B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eB_K : K ≃ₐ[K] B :=
    (IntermediateField.botEquiv K (SeparableClosure K)).symm.trans
      (IntermediateField.equivOfEq hB_eq.symm)
  let eB : K ≃ₐ[Fq] B := eB_K.restrictScalars Fq
  have hsub : levelIdeleSubgroup hK ⊤ (groundLevelSubmodule hK H).toAddSubgroup =
      H.comap (ffIdeleEquiv Fq eB.symm).toMonoidHom := by
    ext b
    rw [mem_levelIdeleSubgroup_iff, Subgroup.mem_comap,
      ffIdeleClassLevelEquiv_top_eq_ffGlobalGroundEquiv hK eB_K b]
    exact mem_groundLevelSubmodule_iff hK hprin (ffIdeleEquiv Fq eB.symm b)
  constructor
  · rw [hsub]
    exact hH_open.preimage (continuous_ffIdeleEquiv Fq eB.symm)
  · intro P₀ hP₀ Q hQ
    rw [hsub]
    rintro _ ⟨u, hu, rfl⟩
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    have hmap : Q.map eB.symm = P₀ := by
      rw [← hQ, ← (Q.map eB.symm).restrict_self]
      exact Place.restrict_map_restrictScalars Q eB_K.symm
    have hloc : ffIdeleEquiv Fq eB.symm (ofPlaceCompletionUnits Q u) ∈
        localUnitIdeleSubgroup P₀ := by
      have hval : ∀ y : B, P₀.valuation (eB.symm y) = Q.valuation y := fun y ↦ by
        rw [← hmap, Place.valuation_map_apply]
      let u₀ : P₀.Completionˣ :=
        Units.map (Place.completionCongr Q P₀ eB.symm hval).toRingHom.toMonoidHom u
      refine ⟨u₀, ⟨?_, ?_⟩, ?_⟩
      · change (u₀ : P₀.Completion) ∈ P₀.completionPlace.integers
        rw [Units.coe_map]
        exact (Place.completionCongr_mem_integers_iff hval).2 hu.1
      · change ((u₀⁻¹ : P₀.Completionˣ) : P₀.Completion) ∈
            P₀.completionPlace.integers
        rw [← map_inv, Units.coe_map]
        exact (Place.completionCongr_mem_integers_iff hval).2 hu.2
      · apply Units.ext
        ext P'
        rw [coe_ffIdeleEquiv, ffAdeleEquiv_apply]
        by_cases hPP' : P' = P₀
        · subst hPP'
          have hP'eq : P'.map eB.symm.symm = Q := by
            rw [← hmap, AlgEquiv.symm_symm]
            exact Place.map_map_symm eB Q
          subst hP'eq
          rw [ofPlaceCompletionUnits_val_same, ofPlaceCompletionUnits_val_same]
          rfl
        · have hne : P'.map eB.symm.symm ≠ Q := fun h ↦ hPP' (by
            rw [← hmap, ← h, AlgEquiv.symm_symm]
            exact (Place.map_symm_map eB P').symm)
          rw [ofPlaceCompletionUnits_val_of_ne hne, map_one,
            ofPlaceCompletionUnits_val_of_ne hPP']
    exact hP₀? P₀ hP₀ hloc

/-- Base-level unramifiedness: every place of `K` is unramified in `fixedField ⊤ = ⊥`. -/
private theorem isUnramifiedIn_fixedField_top (hK : IsFunctionField Fq K) (P₀ : Place Fq K) :
    IsUnramifiedIn P₀ (fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup) := by
  let B := fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup
  have _ : IsScalarTower Fq Fq B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e : B ≃ₐ[K] K :=
    (IntermediateField.equivOfEq (TauCeti.fixedField_toSubgroup_top K)).trans
      (IntermediateField.botEquiv K (SeparableClosure K))
  exact (Place.isUnramified_iff_of_algEquiv P₀ e).2
    ((isUnramified_iff_forall_ramificationIdx_eq_one hK P₀).2 fun Q _ ↦ Q.ramificationIdx_self)

omit [Finite Fq] in
/-- Normal-closure unramifiedness transfer: if `P₀` is unramified in `fixedField W`, then it is
unramified in the Galois closure `M = normalClosure K (fixedField W)`. -/
private theorem isUnramifiedIn_normalClosure_fixedField (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (P₀ : Place Fq K)
    (hP₀ : IsUnramifiedIn P₀ (fixedField W.toSubgroup)) :
    IsUnramifiedIn P₀
      ((FiniteGaloisIntermediateField.normalClosure K (fixedField W.toSubgroup) :
        IntermediateField K (SeparableClosure K))) := by
  let E := fixedField W.toSubgroup
  let M : IntermediateField K (SeparableClosure K) :=
    FiniteGaloisIntermediateField.normalClosure K E
  have hM_eq : M = IntermediateField.normalClosure K E (SeparableClosure K) :=
    FiniteGaloisIntermediateField.normalClosure_toIntermediateField K E
  have hEM : E ≤ M := FiniteGaloisIntermediateField.le_normalClosure K E
  have _ : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let E' : IntermediateField K M := E.restrict hEM
  have _ : IsScalarTower Fq Fq E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE'_unram : P₀.IsUnramified (k' := Fq) (F' := E') :=
    (Place.isUnramified_iff_of_algEquiv P₀ (IntermediateField.restrictAlgEquiv hEM)).1 hP₀
  have hnc_top : IntermediateField.normalClosure K E' M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxM : x.val ∈ (IntermediateField.normalClosure K E' M).map M.val := by
      have hle : M ≤ (IntermediateField.normalClosure K E' M).map M.val := by
        refine hM_eq.le.trans ?_
        rw [normalClosure_le_iff]
        intro f
        rintro _ ⟨y, rfl⟩
        let φ : E' →ₐ[K] M :=
          (f.comp (IntermediateField.restrictAlgEquiv hEM).symm.toAlgHom).codRestrict
            M.toSubalgebra fun z ↦ hM_eq.ge (f.fieldRange_le_normalClosure ⟨_, rfl⟩)
        refine ⟨φ (IntermediateField.restrictAlgEquiv hEM y),
          φ.fieldRange_le_normalClosure ⟨_, rfl⟩, ?_⟩
        change f ((IntermediateField.restrictAlgEquiv hEM).symm
          (IntermediateField.restrictAlgEquiv hEM y)) = f y
        rw [(IntermediateField.restrictAlgEquiv hEM).symm_apply_apply]
      exact hle x.property
    obtain ⟨z, hz, hzx⟩ := hxM
    exact (Subtype.ext hzx : z = x) ▸ hz
  have _ : IsScalarTower Fq Fq (IntermediateField.normalClosure K E' M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq Fq (⊤ : IntermediateField K M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hnc_unram : P₀.IsUnramified (k' := Fq) (F' := IntermediateField.normalClosure K E' M) :=
    (Place.isUnramified_normalClosure_iff hK P₀ E').2 hE'_unram
  have htop_unram : P₀.IsUnramified (k' := Fq) (F' := (⊤ : IntermediateField K M)) :=
    (Place.isUnramified_iff_of_algEquiv P₀ (IntermediateField.equivOfEq hnc_top)).1 hnc_unram
  exact (Place.isUnramified_iff_of_algEquiv P₀
    (IntermediateField.topEquiv (F := K) (E := M))).1 htop_unram

/-- **Global function-field existence theorem**: every open finite-index subgroup `H ≤ 𝔸_Kˣ`
containing `Kˣ` is realized as the norm subgroup of an abelian open normal subgroup `V ◁ G_K`. -/
private theorem exists_abelianLayer_normSubgroup_eq (hK : IsFunctionField Fq K)
    {H : Subgroup (FunctionFieldIdeleGroup Fq K)}
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq K))) [H.FiniteIndex]
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup K),
      V.IsAbelianClassFieldLayer ∧
      (ffGlobalFormation hK).normSubgroup V = groundLevelSubmodule hK H := by
  let N_H := groundLevelSubmodule hK H
  have _ : N_H.toAddSubgroup.FiniteIndex := groundLevelSubmodule_finiteIndex hK hprin
  obtain ⟨W₀, _, _, hle₀⟩ := exists_range_levelNorm_le_of_forall_prime_preserving
    (ffGlobalFormation hK) (ffAdmissible hK none) (fun _ ↦ True)
    (fun hN hle ↦ ffAdmissible_mono hK none hN hle)
    (fun h _ hN ↦ ffAdmissible_comap hK none h hN)
    (fun p hp W _ ↦ by
      obtain ⟨W', hW', _, hstep⟩ := ffExistence_prime_step hK none p hp W (by simp)
      exact ⟨W', hW', trivial, fun N hN hfin hpN ↦ by
        obtain ⟨W'', hW'', _, hle⟩ := hstep N hN hfin hpN
        exact ⟨W'', hW'', trivial, hle⟩⟩)
    trivial N_H.toAddSubgroup (groundLevelSubmodule_ffAdmissible hK hH_open hprin none (by simp))
  exact (ffGlobalClassFormation hK).exists_abelianLayer_normSubgroup_eq_of_range_levelNorm_le
    (W := W₀) (N := N_H) hle₀

/-- **Unramifiedness of global abelian class fields**: if `V` is the abelian layer with norm
subgroup `groundLevelSubmodule hK H` and `localUnitIdeleSubgroup P₀ ≤ H`, then `P₀` is unramified
in `classField K V`. -/
private theorem isUnramifiedIn_classField_of_localUnitIdeleSubgroup_le (hK : IsFunctionField Fq K)
    {H : Subgroup (FunctionFieldIdeleGroup Fq K)}
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq K))) [H.FiniteIndex]
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} (hV : V.IsAbelianClassFieldLayer)
    (hVN : (ffGlobalFormation hK).normSubgroup V = groundLevelSubmodule hK H)
    {P₀ : Place Fq K} (hP₀ : localUnitIdeleSubgroup P₀ ≤ H) :
    IsUnramifiedIn P₀ (classField K V) := by
  let N_H := groundLevelSubmodule hK H
  have _ : N_H.toAddSubgroup.FiniteIndex := groundLevelSubmodule_finiteIndex hK hprin
  obtain ⟨W, _, hWP₀, hle⟩ := exists_range_levelNorm_le_of_forall_prime_preserving
    (ffGlobalFormation hK) (ffAdmissible hK (some P₀))
    (fun W ↦ IsUnramifiedIn P₀ (fixedField W.toSubgroup))
    (fun hN hle ↦ ffAdmissible_mono hK (some P₀) hN hle)
    (fun h _ hN ↦ ffAdmissible_comap hK (some P₀) h hN)
    (fun p hp W hQW ↦ by
      obtain ⟨W', hW', hQW', hstep⟩ :=
        ffExistence_prime_step hK (some P₀) p hp W (by simpa using hQW)
      exact ⟨W', hW', hQW' P₀ rfl, fun N hN hfin hpN ↦ by
        obtain ⟨W'', hW'', hQW'', hle⟩ := hstep N hN hfin hpN
        exact ⟨W'', hW'', hQW'' P₀ rfl, hle⟩⟩)
    (isUnramifiedIn_fixedField_top hK P₀) N_H.toAddSubgroup
    (groundLevelSubmodule_ffAdmissible hK hH_open hprin (some P₀) (by simpa using hP₀))
  let M : IntermediateField K (SeparableClosure K) :=
    FiniteGaloisIntermediateField.normalClosure K (fixedField W.toSubgroup)
  have hMP₀ : IsUnramifiedIn P₀ M := isUnramifiedIn_normalClosure_fixedField hK W P₀ hWP₀
  let U : OpenNormalSubgroup (AbsoluteGaloisGroup K) := fixingOpenNormalSubgroup K M
  have hcfU : classField K U = M := by
    rw [classField_fixingOpenNormalSubgroup M.val, IntermediateField.fieldRange_val]
  have hUW : U.toOpenSubgroup ≤ W := OpenSubgroup.toSubgroup_le.1 <| by
    have hEM : fixedField W.toSubgroup ≤ M :=
      FiniteGaloisIntermediateField.le_normalClosure K (fixedField W.toSubgroup)
    rw [← fixingSubgroup_classField U, hcfU]
    exact (IntermediateField.fixingSubgroup_antitone hEM).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨W.toSubgroup, W.isClosed⟩).le
  have hnormU : (ffGlobalFormation hK).normSubgroup U ≤ N_H :=
    ((ffGlobalFormation hK).normSubgroup_le_range_levelNorm hUW).trans hle
  obtain ⟨V', hV', hUV', hV'N⟩ :=
    (ffGlobalClassFormation hK).exists_abelianLayer_normSubgroup_eq_of_le hnormU
  have hVV' : V' = V :=
    (ffGlobalClassFormation hK).eq_of_normSubgroup_eq_of_isAbelian hV' hV (hV'N.trans hVN.symm)
  have hVM : classField K V ≤ M := by
    rw [← hcfU, ← hVV']
    exact (classField_le_classField_iff K U V').2 hUV'
  exact isUnramifiedIn_of_le hK hVM P₀ hMP₀

end Type0CFT

/-- **Type-0 Global Function-Field Abelian Class Field Theory**: for a global function field
`K / Fq` in `Type 0` and an open finite-index subgroup `H ≤ 𝔸_Kˣ` containing `Kˣ`, there exist
a finite abelian Galois extension `L / K` in `Type 0` and a global Artin homomorphism
`θ : 𝔸_Kˣ →* Gal(L/K)` satisfying all four axioms of `IsFunctionFieldArtinMap`. -/
theorem functionField_global_classFieldTheory_type0 {Fq : Type} [Field Fq] [Fintype Fq]
    {K : Type} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    (H : Subgroup (FunctionFieldIdeleGroup Fq K))
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq K))) (hH_fin : H.FiniteIndex)
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ H) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra Fq L) (_ : Algebra K L)
      (_ : IsScalarTower Fq K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (_ : IsMulCommutative (L ≃ₐ[K] L))
      (θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)),
      Function.Surjective θ ∧ θ.ker = H ∧
        (∀ z : FunctionFieldIdeleGroup Fq K,
          IsFrobeniusCompatibleAtDeg Fq K L (θ z) (ideleDegree z)) ∧
        ∀ P : Place Fq K, localUnitIdeleSubgroup P ≤ H →
          ∀ u : P.Completionˣ, P.completionPlace.ord (u : P.Completion) = 1 →
            HasUnramifiedPlaceArtinSymbol Fq K L P (θ (ofPlaceCompletionUnits P u)) := by
  let _ : Algebra Fq (SeparableClosure K) :=
    RingHom.toAlgebra ((algebraMap K (SeparableClosure K)).comp (algebraMap Fq K))
  have _ : IsScalarTower Fq K (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨V, hV, hVN⟩ := exists_abelianLayer_normSubgroup_eq hK hH_open hprin
  have _ : IsMulCommutative (classField K V ≃ₐ[K] classField K V) :=
    (isAbelianGalois_classField_iff.2 hV).toIsMulCommutative
  refine ⟨classField K V, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ffGlobalArtinMap hK hV,
    surjective_ffGlobalArtinMap hK hV, ?_,
    isFrobeniusCompatibleAtDeg_ffGlobalArtinMap hK hV,
    fun P hP u hu ↦ hasUnramifiedPlaceArtinSymbol_ffGlobalArtinMap hK hV
      (isUnramifiedIn_classField_of_localUnitIdeleSubgroup_le hK hH_open hprin hV hVN hP) u hu⟩
  ext a
  rw [mem_ker_ffGlobalArtinMap_iff hK hV, hVN]
  exact mem_groundLevelSubmodule_iff hK hprin a

end TauCeti.FunctionField

end
