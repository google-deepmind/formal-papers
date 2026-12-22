/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSupport
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic

/-!
# Kummer Existence Step for Global Function Fields

This module proves the prime-to-`char Fq` prime-index existence step
`exists_kummer_norm_le_avoiding`: given a global function field `F / Fq` containing the `ℓ`-th
roots of unity (`HasEnoughRootsOfUnity F ℓ` for prime `ℓ`) and an open subgroup `H ≤ 𝔸_Fˣ`
containing `Fˣ`, `(𝔸_Fˣ)^ℓ`, and the local unit groups at a finite set `T` of places, there
exists a finite abelian Galois extension `M / F` inside `SeparableClosure F`, unramified at every
place in `T`, whose idele-class norm group is contained in `H̄ = H / Fˣ`.

## Structure

1. **Roots of unity & local `ℓ`-th power index**: pushing `HasEnoughRootsOfUnity` to completions
   and computing `|F_Pˣ / (F_Pˣ)^ℓ| = ℓ ^ 2`.
2. **Kummer idele subgroup `E_S`**: `[I_S : E_S] = ℓ ^ (2 |S|)` and `E_S ≤ H` for `S ⊇ S₀`.
3. **Simple Kummer extensions & local-to-global splitting**: `U_S ∩ E_S = U_S^ℓ`, giving
   `[C_F : Ē_S] = ℓ ^ |S|`.
4. **Kummer compositum & index pinch**: `M = F(U_S^{1/ℓ})` has degree `ℓ ^ |S|`, is unramified
   outside `S`, and satisfies `Ē_S ≤ N_{M/F}(C_M)`, forcing `N_{M/F}(C_M) = Ē_S ≤ H̄`.
-/

public section

noncomputable section

open Polynomial TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField ValuativeRel

namespace TauCeti.FunctionField

section KummerLocal

variable {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]

/-- Push `HasEnoughRootsOfUnity` along any ring homomorphism between fields. -/
theorem hasEnoughRootsOfUnity_of_ringHom {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K₁ n] (f : K₁ →+* K₂) :
    HasEnoughRootsOfUnity K₂ n where
  prim := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₁ n
    exact ⟨f ζ, hζ.map_of_injective f.injective⟩
  cyc := rootsOfUnity.isCyclic K₂ n

/-- If `K` has enough `n`-th roots of unity, then `(powMonoidHom n).ker` on `Kˣ` has size `n`. -/
theorem natCard_ker_powMonoidHom_of_hasEnoughRootsOfUnity {K : Type*} [Field K]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] :
    Nat.card (powMonoidHom (α := Kˣ) n).ker = n := by
  let e : (powMonoidHom (α := Kˣ) n).ker ≃ rootsOfUnity n K :=
    { toFun := fun x ↦ ⟨x.val, (mem_rootsOfUnity n x.val).mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, (mem_rootsOfUnity n x.val).mp x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity K n

omit [Finite Fq] in
/-- If `F` has enough `ℓ`-th roots of unity, then `(ℓ : Fq) ≠ 0`. -/
private theorem natCast_ne_zero_base_of_hasEnoughRootsOfUnity {ℓ : ℕ} [NeZero ℓ]
    [HasEnoughRootsOfUnity F ℓ] : (ℓ : Fq) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F ℓ
  have hF0 : (ℓ : F) ≠ 0 := hζ.neZero'.out
  intro h0
  apply hF0
  rw [← map_natCast (algebraMap Fq F), h0, map_zero]

/-- If `F` has enough `ℓ`-th roots of unity, then `ℓ` is a unit in `𝒪[P.Completion]`. -/
private theorem isUnit_natCast_completionIntegers_of_hasEnoughRootsOfUnity
    (hF : IsFunctionField Fq F) {ℓ : ℕ} [NeZero ℓ] [HasEnoughRootsOfUnity F ℓ]
    (P : Place Fq F) :
    have _ := isNonarchimedeanLocalField_completion hF P
    IsUnit (ℓ : 𝒪[P.Completion]) := by
  have _ := isNonarchimedeanLocalField_completion hF P
  have hℓq : (ℓ : Fq) ≠ 0 := natCast_ne_zero_base_of_hasEnoughRootsOfUnity (Fq := Fq) (F := F)
  let inv : P.Completion := algebraMap Fq P.Completion ((ℓ : Fq)⁻¹)
  have hinv_mem : inv ∈ 𝒪[P.Completion] := by
    rw [integer_eq_completionIntegers P, ValuationSubring.mem_toSubring]
    exact P.completionPlace.algebraMap_mem_integers ((ℓ : Fq)⁻¹)
  refine isUnit_iff_exists_inv.mpr ⟨⟨inv, hinv_mem⟩, Subtype.ext ?_⟩
  change (ℓ : P.Completion) * inv = 1
  rw [show (ℓ : P.Completion) = algebraMap Fq P.Completion (ℓ : Fq) from (map_natCast _ _).symm,
    ← map_mul, mul_inv_cancel₀ hℓq, map_one]

/-- Away from the characteristic, `[F_Pˣ : (F_Pˣ)^ℓ] = ℓ ^ 2` when `F` has `ℓ`-th roots of unity.
-/
theorem card_powerClasses_completion_eq_sq (hF : IsFunctionField Fq F)
    {ℓ : ℕ} [NeZero ℓ] [HasEnoughRootsOfUnity F ℓ] (P : Place Fq F) :
    Nat.card (P.Completionˣ ⧸ (powMonoidHom (α := P.Completionˣ) ℓ).range) = ℓ ^ 2 := by
  have _ := isNonarchimedeanLocalField_completion hF P
  have _ : HasEnoughRootsOfUnity P.Completion ℓ :=
    hasEnoughRootsOfUnity_of_ringHom P.completionEmbedding.toRingHom
  have hunit := isUnit_natCast_completionIntegers_of_hasEnoughRootsOfUnity (ℓ := ℓ) hF P
  rw [TauCeti.card_powerClasses_of_isUnit hunit,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity P.Completion ℓ, sq]

end KummerLocal

/-! ### 2. The Kummer idele subgroup `E_S` -/

section KummerIdeleSubgroup

variable {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]

omit [Finite Fq] in
/-- The Kummer idele subgroup `E_S ≤ I_S`: ideles that are local units outside `S` and local
`ℓ`-th powers at every place `P ∈ S`. -/
def kummerIdeleSubgroup (ℓ : ℕ) (S : Finset (Place Fq F)) :
    Subgroup (FunctionFieldIdeleGroup Fq F) where
  carrier :=
    {x | (∀ P ∉ S, P.completionPlace.ord (x.val P) = 0) ∧
      ∀ P ∈ S, ideleCoordUnit P x ∈ (powMonoidHom (α := P.Completionˣ) ℓ).range}
  one_mem' := ⟨fun P _ ↦ by simp, fun P _ ↦ by
    rw [map_one]; exact OneMemClass.one_mem _⟩
  mul_mem' {x y} hx hy :=
    ⟨fun P hPS ↦ by
      change P.completionPlace.ord (x.val P * y.val P) = 0
      rw [P.completionPlace.ord_mul (idele_val_ne_zero x P) (idele_val_ne_zero y P),
        hx.1 P hPS, hy.1 P hPS, add_zero],
     fun P hPS ↦ by
      rw [map_mul]; exact Subgroup.mul_mem _ (hx.2 P hPS) (hy.2 P hPS)⟩
  inv_mem' {x} hx :=
    ⟨fun P hPS ↦ by
      rw [← ideleCoordUnit_val P x⁻¹, map_inv, Units.val_inv_eq_inv_val, ideleCoordUnit_val,
        P.completionPlace.ord_inv, hx.1 P hPS, neg_zero],
     fun P hPS ↦ by
      rw [map_inv]; exact Subgroup.inv_mem _ (hx.2 P hPS)⟩

omit [Finite Fq] in
theorem kummerIdeleSubgroup_le_ffSIdeleSubgroup (ℓ : ℕ) (S : Finset (Place Fq F)) :
    kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S ≤ ffSIdeleSubgroup S :=
  fun _ hx ↦ hx.1

omit [Finite Fq] in
/-- Coordinate values of a finite product of `ofPlaceCompletionUnits` over `S.attach`. -/
private theorem ideleCoordUnit_prod_ofPlaceCompletionUnits (S : Finset (Place Fq F))
    (u : ∀ P : S, P.val.Completionˣ) (P : Place Fq F) [Decidable (P ∈ S)] :
    ideleCoordUnit P (∏ Q ∈ S.attach, ofPlaceCompletionUnits Q.val (u Q)) =
      if hP : P ∈ S then u ⟨P, hP⟩ else 1 := by
  rw [map_prod]
  by_cases hP : P ∈ S
  · rw [dite_eq_left hP, Finset.prod_eq_single ⟨P, hP⟩]
    · exact ideleCoordUnit_ofPlaceCompletionUnits_same P (u ⟨P, hP⟩)
    · intro Q _ hQP
      exact ideleCoordUnit_ofPlaceCompletionUnits_of_ne (P := Q.val) (Q := P)
        (fun h ↦ hQP (Subtype.ext h.symm)) (u Q)
    · intro h; exact absurd (Finset.mem_attach S ⟨P, hP⟩) h
  · rw [dite_eq_right hP]
    exact Finset.prod_eq_one fun Q _ ↦
      ideleCoordUnit_ofPlaceCompletionUnits_of_ne (P := Q.val) (Q := P)
        (fun h ↦ hP (h ▸ Q.property)) (u Q)

/-- The relative index `[I_S : E_S]` equals `ℓ ^ (2 * |S|)`. -/
theorem relIndex_kummerIdeleSubgroup (hF : IsFunctionField Fq F)
    {ℓ : ℕ} [NeZero ℓ] [HasEnoughRootsOfUnity F ℓ] (S : Finset (Place Fq F)) :
    (kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S).relIndex (ffSIdeleSubgroup S) =
      ℓ ^ (2 * S.card) := by
  classical
  let Es := kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S
  let Is := ffSIdeleSubgroup S
  let G : S → Type _ := fun P ↦ P.val.Completionˣ ⧸ (powMonoidHom (α := P.val.Completionˣ) ℓ).range
  let φ : Is →* ∀ P : S, G P :=
    { toFun := fun x P ↦ QuotientGroup.mk (ideleCoordUnit P.val x.val)
      map_one' := by ext P; simp
      map_mul' := fun x y ↦ by ext P; simp [map_mul] }
  have hker : φ.ker = Es.subgroupOf Is := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, funext_iff, Pi.one_apply]
    constructor
    · intro h
      refine ⟨x.property, fun P hPS ↦ ?_⟩
      exact (QuotientGroup.eq_one_iff _).mp (h ⟨P, hPS⟩)
    · rintro hx ⟨P, hPS⟩
      exact (QuotientGroup.eq_one_iff _).mpr (hx.2 P hPS)
  have hsurj : Function.Surjective φ := by
    intro f
    choose u hu using fun P : S ↦ QuotientGroup.mk_surjective (f P)
    let x : FunctionFieldIdeleGroup Fq F :=
      ∏ P ∈ S.attach, ofPlaceCompletionUnits P.val (u P)
    have hx_coord (P : Place Fq F) :
        ideleCoordUnit P x = if hP : P ∈ S then u ⟨P, hP⟩ else 1 :=
      ideleCoordUnit_prod_ofPlaceCompletionUnits S u P
    have hxIs : x ∈ Is := by
      intro P hPS
      have h1 : (ideleCoordUnit P x : P.Completion) = 1 := by
        rw [hx_coord P, dite_eq_right hPS, Units.val_one]
      rw [← ideleCoordUnit_val P x, h1, P.completionPlace.ord_one]
    refine ⟨⟨x, hxIs⟩, funext fun P ↦ ?_⟩
    change QuotientGroup.mk (ideleCoordUnit P.val x) = f P
    rw [hx_coord P.val, dite_eq_left P.property, hu P]
  have hcard : Nat.card (Is ⧸ Es.subgroupOf Is) = ∏ P : S, Nat.card (G P) := by
    rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      Nat.card_pi]
  rw [Subgroup.relIndex, Subgroup.index_eq_card, hcard]
  calc ∏ P : S, Nat.card (G P)
      = ∏ _P : S, ℓ ^ 2 :=
        Finset.prod_congr rfl fun P _ ↦ card_powerClasses_completion_eq_sq hF P.val
    _ = (ℓ ^ 2) ^ S.card := by simp
    _ = ℓ ^ (2 * S.card) := by rw [← pow_mul]

omit [Finite Fq] in
/-- If `H` contains `(𝔸_Fˣ)^ℓ` and a basic open neighborhood supported on `S₀ ⊆ S`, then
`E_S ≤ H`. -/
theorem kummerIdeleSubgroup_le_of_open_nhd {ℓ : ℕ}
    {H : Subgroup (FunctionFieldIdeleGroup Fq F)}
    (hH_pow : (powMonoidHom (α := FunctionFieldIdeleGroup Fq F) ℓ).range ≤ H)
    {S₀ S : Finset (Place Fq F)} (hS₀S : S₀ ⊆ S) {m₀ : Place Fq F → ℕ}
    (hopen : ∀ z : FunctionFieldIdeleGroup Fq F,
      (∀ P ∈ S₀, z.val P - 1 ∈ P.completionPlace.filtration (m₀ P)) →
      (∀ P ∉ S₀, P.completionPlace.ord (z.val P) = 0) → z ∈ H) :
    kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S ≤ H := by
  classical
  intro x hx
  choose u hu using fun P : S ↦ hx.2 P.val P.property
  let y : FunctionFieldIdeleGroup Fq F :=
    ∏ P ∈ S.attach, ofPlaceCompletionUnits P.val (u P)
  have hy_coord (P : Place Fq F) :
      ideleCoordUnit P y = if hP : P ∈ S then u ⟨P, hP⟩ else 1 :=
    ideleCoordUnit_prod_ofPlaceCompletionUnits S u P
  let z : FunctionFieldIdeleGroup Fq F := x * (y ^ ℓ)⁻¹
  have hz_coord (P : Place Fq F) :
      ideleCoordUnit P z = ideleCoordUnit P x * ((ideleCoordUnit P y) ^ ℓ)⁻¹ := by
    simp [z, map_mul, map_inv, map_pow]
  have hzH : z ∈ H := by
    refine hopen z (fun P hP₀ ↦ ?_) (fun P hP₀ ↦ ?_)
    · have hPS : P ∈ S := hS₀S hP₀
      have hz1 : z.val P = 1 := by
        rw [← ideleCoordUnit_val P z, hz_coord P, hy_coord P, dite_eq_left hPS,
          ← powMonoidHom_apply ℓ, hu ⟨P, hPS⟩, mul_inv_cancel, Units.val_one]
      rw [hz1, sub_self]
      exact zero_mem (P.completionPlace.filtration (m₀ P))
    · by_cases hPS : P ∈ S
      · have hz1 : z.val P = 1 := by
          rw [← ideleCoordUnit_val P z, hz_coord P, hy_coord P, dite_eq_left hPS,
            ← powMonoidHom_apply ℓ, hu ⟨P, hPS⟩, mul_inv_cancel, Units.val_one]
        rw [hz1, P.completionPlace.ord_one]
      · have hzx : z.val P = x.val P := by
          rw [← ideleCoordUnit_val P z, hz_coord P, hy_coord P, dite_eq_right hPS,
            one_pow, inv_one, mul_one, ideleCoordUnit_val]
        rw [hzx]
        exact hx.1 P hPS
  have hyH : y ^ ℓ ∈ H := hH_pow ⟨y, rfl⟩
  have hxy : x = z * y ^ ℓ := by simp [z]
  rw [hxy]
  exact H.mul_mem hzH hyH

end KummerIdeleSubgroup

/-! ### 3. Simple Kummer extensions, local splitting, and `U_S ∩ E_S = U_S^ℓ` -/

section KummerCompositum

variable {Fq F : Type} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
  [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)]

/-- Every unit `a : Fˣ` has an `ℓ`-th root in `SeparableClosure F` when `F` has `ℓ`-th roots of
unity. -/
private theorem exists_kummer_root {ℓ : ℕ} [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ] (a : Fˣ) :
    ∃ α : SeparableClosure F, α ^ ℓ = algebraMap F (SeparableClosure F) (a : F) := by
  have hℓ_prime : ℓ.Prime := Fact.out
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F ℓ
  have hℓF : (ℓ : F) ≠ 0 := hζ.neZero'.out
  have hℓS : (ℓ : SeparableClosure F) ≠ 0 := by
    intro h0
    apply hℓF
    exact (algebraMap F (SeparableClosure F)).injective (by rw [map_natCast, h0, map_zero])
  have haS : algebraMap F (SeparableClosure F) (a : F) ≠ 0 :=
    (_root_.map_ne_zero _).mpr a.ne_zero
  let f : (SeparableClosure F)[X] := X ^ ℓ - C (algebraMap F (SeparableClosure F) (a : F))
  have hsep : f.Separable := separable_X_pow_sub_C _ hℓS haS
  have hdeg : f.degree ≠ 0 := by
    have hmonic : f.Monic := monic_X_pow_sub_C _ hℓ_prime.ne_zero
    rw [degree_eq_natDegree hmonic.ne_zero, natDegree_X_pow_sub_C, Nat.cast_ne_zero]
    exact hℓ_prime.ne_zero
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root f hdeg hsep
  refine ⟨α, sub_eq_zero.mp ?_⟩
  simpa [f] using hα

omit [Field Fq] [Finite Fq] [Algebra Fq F] [Algebra Fq (SeparableClosure F)]
  [IsScalarTower Fq F (SeparableClosure F)] in
/-- For a single `ℓ`-th root `α` of `a`, `F⟮α⟯` equals the Kummer field `F((zpowers a)^{1/ℓ})`. -/
private theorem adjoin_eq_kummerField_zpowers {ℓ : ℕ} [NeZero ℓ] [HasEnoughRootsOfUnity F ℓ]
    {a : Fˣ} {α : SeparableClosure F}
    (hα : α ^ ℓ = algebraMap F (SeparableClosure F) (a : F)) :
    (F⟮α⟯ : IntermediateField F (SeparableClosure F)) =
      TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers a) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers a) hα
  · refine TauCeti.kummerField_le_iff.mpr fun b hb x hx ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have hpow : x ^ ℓ = (α ^ k) ^ ℓ := by
      rw [hx, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hα, ← map_zpow₀,
        Units.val_zpow_eq_zpow_val]
    obtain ⟨z, hz⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := F) hpow
    rw [hz]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (zpow_mem (IntermediateField.mem_adjoin_simple_self F α) k)

/-- The relative index of `(Fˣ)^ℓ` in `zpowers a` divides prime `ℓ`. -/
private theorem relIndex_pow_zpowers_dvd {ℓ : ℕ} [Fact ℓ.Prime] (a : Fˣ) :
    (powMonoidHom (α := Fˣ) ℓ).range.relIndex (Subgroup.zpowers a) ∣ ℓ := by
  let Pℓ := (powMonoidHom (α := Fˣ) ℓ).range
  let Z := Subgroup.zpowers a
  let Q := Z ⧸ Pℓ.subgroupOf Z
  let powZ (k : ℤ) : Z := ⟨a ^ k, ⟨k, rfl⟩⟩
  let f : Multiplicative (ZMod ℓ) →* Q :=
    { toFun := fun k ↦ QuotientGroup.mk (powZ (k.toAdd.val : ℤ))
      map_one' := by
        rw [toAdd_one, ZMod.val_zero, Nat.cast_zero]
        change (QuotientGroup.mk (powZ 0) : Q) = 1
        rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        change a ^ (0 : ℤ) ∈ Pℓ
        rw [zpow_zero]
        exact OneMemClass.one_mem _
      map_mul' := fun x y ↦ by
        change QuotientGroup.mk (powZ ((x.toAdd + y.toAdd).val : ℤ)) =
          QuotientGroup.mk (powZ (x.toAdd.val : ℤ)) *
            QuotientGroup.mk (powZ (y.toAdd.val : ℤ))
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
        change (a ^ ((x.toAdd + y.toAdd).val : ℤ))⁻¹ *
            (a ^ (x.toAdd.val : ℤ) * a ^ (y.toAdd.val : ℤ)) ∈ Pℓ
        rw [← zpow_add, ← zpow_neg, ← zpow_add]
        have hmod : ((x.toAdd + y.toAdd).val : ℤ) ≡ (x.toAdd.val : ℤ) + (y.toAdd.val : ℤ)
            [ZMOD (ℓ : ℤ)] := by
          rw [ZMod.val_add]
          exact_mod_cast (Nat.mod_modEq (x.toAdd.val + y.toAdd.val) ℓ)
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
        refine ⟨a ^ t, ?_⟩
        rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm, ← ht]
        ring_nf }
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨Multiplicative.ofAdd (k : ZMod ℓ), ?_⟩
    change QuotientGroup.mk (powZ ((k : ZMod ℓ).val : ℤ)) = QuotientGroup.mk (powZ k)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (a ^ (((k : ZMod ℓ).val : ℤ)))⁻¹ * a ^ k ∈ Pℓ
    rw [← zpow_neg, ← zpow_add]
    have hmod : (((k : ZMod ℓ).val : ℤ)) ≡ k [ZMOD (ℓ : ℤ)] := by
      have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨a ^ t, ?_⟩
    rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm, ← ht]
    ring_nf
  have hcard : Nat.card Q ∣ Nat.card (Multiplicative (ZMod ℓ)) := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv]
    exact Subgroup.card_quotient_dvd_card f.ker
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  simpa [Nat.card_zmod] using hcard

private theorem relIndex_pow_zpowers_eq {ℓ : ℕ} [Fact ℓ.Prime] {a : Fˣ}
    (ha : a ∉ (powMonoidHom (α := Fˣ) ℓ).range) :
    (powMonoidHom (α := Fˣ) ℓ).range.relIndex (Subgroup.zpowers a) = ℓ := by
  have hdvd := relIndex_pow_zpowers_dvd (F := F) (ℓ := ℓ) a
  rcases (Fact.out : ℓ.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hℓ
  · exfalso
    have hle := Subgroup.relIndex_eq_one.mp h1
    exact ha (hle (Subgroup.mem_zpowers a))
  · exact hℓ

/-- Simple Kummer extension `F(α)` with `α ^ ℓ = a` is unramified at every place `P` where
`P.ord a = 0` (and `ℓ` is invertible in `Fq`). -/
private theorem kummer_simple_unramified_of_ord_zero (hF : IsFunctionField Fq F)
    {ℓ : ℕ} [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ] {a : Fˣ} {α : SeparableClosure F}
    (hα : α ^ ℓ = algebraMap F (SeparableClosure F) (a : F))
    [FiniteDimensional F (F⟮α⟯ : IntermediateField F (SeparableClosure F))]
    (P : Place Fq F) (hord : P.ord (a : F) = 0) :
    have _ : IsScalarTower Fq Fq (F⟮α⟯ : IntermediateField F (SeparableClosure F)) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    P.IsUnramified (k' := Fq) (F' := (F⟮α⟯ : IntermediateField F (SeparableClosure F))) := by
  have _ : IsScalarTower Fq Fq (F⟮α⟯ : IntermediateField F (SeparableClosure F)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hℓ_prime : ℓ.Prime := Fact.out
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  let E : IntermediateField F (SeparableClosure F) := F⟮α⟯
  let αE : E := ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  have hαE : αE ^ ℓ = algebraMap F E (a : F) := Subtype.ext hα
  have hgenE : F⟮αE⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.val ∈ F⟮αE⟯.map E.val := by
      have hle : E ≤ F⟮αE⟯.map E.val := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact ⟨αE, IntermediateField.mem_adjoin_simple_self F αE, rfl⟩
      exact hle x.property
    obtain ⟨z, hz, hzx⟩ := hx
    exact (Subtype.ext hzx : z = x) ▸ hz
  have ha_int : (a : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hainv_int : ((a⁻¹ : Fˣ) : F) ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, Units.val_inv_eq_inv_val, P.ord_inv]
    omega
  let aO : P.integers := ⟨(a : F), ha_int⟩
  have haO_unit : IsUnit aO :=
    isUnit_iff_exists_inv.mpr ⟨⟨((a⁻¹ : Fˣ) : F), hainv_int⟩, Subtype.ext (by simp [aO])⟩
  let φ : P.integers[X] := X ^ ℓ - C aO
  have hmonic : φ.Monic := monic_X_pow_sub_C aO hℓ_prime.ne_zero
  have hroot : Polynomial.aeval αE (φ.map (algebraMap P.integers F)) = 0 := by
    simp [φ, aO, hαE]
  have hsep : (φ.map (IsLocalRing.residue P.integers)).Separable := by
    have hmap : φ.map (IsLocalRing.residue P.integers) =
        X ^ ℓ - C (IsLocalRing.residue P.integers aO) := by simp [φ]
    rw [hmap]
    have hℓ_res : (ℓ : P.ResidueField) ≠ 0 := by
      have hℓq : (ℓ : Fq) ≠ 0 :=
        natCast_ne_zero_base_of_hasEnoughRootsOfUnity (Fq := Fq) (F := F)
      intro h0
      apply hℓq
      exact (algebraMap Fq P.ResidueField).injective (by rw [map_natCast, h0, map_zero])
    have ha_res : IsLocalRing.residue P.integers aO ≠ 0 :=
      (haO_unit.map (IsLocalRing.residue P.integers)).ne_zero
    exact separable_X_pow_sub_C _ hℓ_res ha_res
  exact isUnramified_of_separable_reduction hF P hgenE hmonic hroot hsep

omit [Finite Fq] in
/-- If `a` is an `ℓ`-th power in `P.Completionˣ`, then `E = F(α)` splits completely at `P`: every
place `Q` above `P` has local degree `[E_Q : F_P] = 1`. -/
private theorem kummer_simple_finrank_completion_eq_one_of_local_pow
    {ℓ : ℕ} [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ]
    {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E] [IsGalois F E]
    [IsScalarTower Fq Fq E] {a : Fˣ} {α : SeparableClosure F} (hE : E = F⟮α⟯)
    (hα : α ^ ℓ = algebraMap F (SeparableClosure F) (a : F)) (P : Place Fq F)
    (hpow : ∃ u : P.Completionˣ, (u : P.Completion) ^ ℓ = P.completionEmbedding (a : F))
    (Q : Place Fq E) (hQ : Q.restrict Fq F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    Module.finrank P.Completion Q.Completion = 1 := by
  dsimp only
  let _ := P.completionExtensionAlgebra Q hQ
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have _ : HasEnoughRootsOfUnity P.Completion ℓ :=
    hasEnoughRootsOfUnity_of_ringHom P.completionEmbedding.toRingHom
  obtain ⟨u, hu⟩ := hpow
  let αE : E := ⟨α, hE ▸ IntermediateField.mem_adjoin_simple_self F α⟩
  have hαE : αE ^ ℓ = algebraMap F E (a : F) := Subtype.ext hα
  have hmem_range : Q.completionEmbedding αE ∈ (algebraMap P.Completion Q.Completion).range := by
    have hx : (Q.completionEmbedding αE) ^ ℓ =
        algebraMap P.Completion Q.Completion (P.completionEmbedding (a : F)) := by
      rw [← map_pow, hαE, P.algebraMap_completionExtensionAlgebra Q hQ,
        ← Place.completionExtension_completionEmbedding P Q hQ (a : F)]
    exact TauCeti.mem_range_algebraMap_of_pow_eq (K := P.Completion) (R := P.Completion)
      (M := Q.Completion) hx (by simpa using hu)
  obtain ⟨w, hw⟩ := hmem_range
  have hsub : Subsingleton (Q.integers.decompositionSubgroup F) := by
    refine ⟨fun g₁ g₂ ↦ ?_⟩
    have hfix (g : Q.integers.decompositionSubgroup F) : (g : E ≃ₐ[F] E) = 1 := by
      have hfixα : (g : E ≃ₐ[F] E) αE = αE := by
        apply Q.completionEmbedding.injective
        change Q.completionEmbedding ((g : E ≃ₐ[F] E) αE) = Q.completionEmbedding αE
        rw [← completionDecompositionHom_completionEmbedding P Q hQ g αE, ← hw,
          AlgEquiv.commutes]
      have hgenE : F⟮αE⟯ = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x.val ∈ F⟮αE⟯.map E.val := by
          have hsub : (F⟮α⟯ : IntermediateField F (SeparableClosure F)) ≤ F⟮αE⟯.map E.val := by
            rw [IntermediateField.adjoin_simple_le_iff]
            exact ⟨αE, IntermediateField.mem_adjoin_simple_self F αE, rfl⟩
          exact hsub (hE ▸ x.property)
        obtain ⟨z, hz, hzx⟩ := hx
        exact (Subtype.ext hzx : z = x) ▸ hz
      let eqF : IntermediateField F E :=
        { toSubalgebra := AlgHom.equalizer (g : E ≃ₐ[F] E).toAlgHom (AlgHom.id F E)
          inv_mem' := fun {y} hy ↦ by
            change (g : E ≃ₐ[F] E) y = y at hy
            change (g : E ≃ₐ[F] E) y⁻¹ = y⁻¹
            rw [map_inv₀, hy] }
      have hle : F⟮αE⟯ ≤ eqF := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact hfixα
      rw [hgenE] at hle
      exact AlgEquiv.ext fun x ↦ hle (x := x) trivial
    exact Subtype.ext ((hfix g₁).trans (hfix g₂).symm)
  rw [← card_decompositionSubgroup_eq_finrank_completion P Q hQ]
  exact Nat.card_unique

/-- **Key Kummer local-to-global intersection**: `U_S ∩ E_S = U_S^ℓ` whenever `I_S ⊔ Fˣ = 𝔸_Fˣ`.
-/
theorem sUnit_inf_kummerIdeleSubgroup_eq_pow (hF : IsFunctionField Fq F)
    {ℓ : ℕ} [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ]
    {S : Finset (Place Fq F)}
    (hsup : ffSIdeleSubgroup S ⊔ (functionFieldPrincipalIdeleHom hF).range = ⊤) :
    (kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S).comap (functionFieldPrincipalIdeleHom hF) ⊓
        ffSUnitSubgroup S =
      (ffSUnitSubgroup S).map (powMonoidHom ℓ) := by
  have hℓ_prime : ℓ.Prime := Fact.out
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  apply le_antisymm
  · intro a ⟨haEs, haUs⟩
    have ha_pow : a ∈ (powMonoidHom (α := Fˣ) ℓ).range := by
      by_contra hnot
      obtain ⟨α, hα⟩ := exists_kummer_root (F := F) (ℓ := ℓ) a
      let K₁ : IntermediateField F (SeparableClosure F) := F⟮α⟯
      have hK₁_eq : K₁ = TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers a) :=
        adjoin_eq_kummerField_zpowers hα
      have hrel : (powMonoidHom (α := Fˣ) ℓ).range.relIndex (Subgroup.zpowers a) = ℓ :=
        relIndex_pow_zpowers_eq hnot
      have _ : (powMonoidHom (α := Fˣ) ℓ).range.IsFiniteRelIndex (Subgroup.zpowers a) :=
        ⟨by rw [hrel]; exact hℓ_prime.ne_zero⟩
      let eK₁ : K₁ ≃ₐ[F] TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers a) :=
        IntermediateField.equivOfEq hK₁_eq
      have _ : FiniteDimensional F K₁ :=
        Module.Finite.equiv eK₁.symm.toLinearEquiv
      have _ : IsGalois F K₁ := IsGalois.of_algEquiv eK₁.symm
      have _ : IsMulCommutative (K₁ ≃ₐ[F] K₁) := by
        let eAut : (TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers a) ≃ₐ[F] _) ≃*
            (K₁ ≃ₐ[F] K₁) :=
          { toFun := fun σ ↦ (eK₁.trans σ).trans eK₁.symm
            invFun := fun τ ↦ (eK₁.symm.trans τ).trans eK₁
            left_inv := fun σ ↦ by ext x; simp
            right_inv := fun τ ↦ by ext x; simp
            map_mul' := fun σ τ ↦ by ext x; simp }
        exact eAut.surjective.isMulCommutative
      have _ : IsScalarTower Fq Fq K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hrank : Module.finrank F K₁ = ℓ := by
        rw [eK₁.toLinearEquiv.finrank_eq,
          TauCeti.finrank_kummerField (fun b _ ↦ exists_kummer_root (F := F) b), hrel]
      have hidx : (ffIdeleClassNorm (L := K₁) hF).toMonoidHom.range.index = ℓ := by
        rw [index_range_ffIdeleClassNorm_eq_finrank_of_isAbelian hF, hrank]
      have hL : IsFunctionField Fq K₁ := hF.finite_extension (E := K₁)
      choose qP hqP using fun P : Place Fq F ↦
        Place.restrict_surjective_of_finiteDimensional (k' := Fq) hF hL P
      have hIs_le : ffSIdeleSubgroup S ≤ (ffIdeleNorm Fq F K₁ hF).toMonoidHom.range := by
        intro x hx
        refine mem_range_ffIdeleNorm_of_local_norms hF (fun P ↦ ⟨qP P, hqP P⟩)
          (fun Q hQ ↦ (kummer_simple_unramified_of_ord_zero hF hα (Q.restrict Fq F)
            (haUs (Q.restrict Fq F) hQ)).ramificationIdx_eq_one rfl)
          (fun P hPS ↦ ?_) hx
        let _ := P.completionExtensionAlgebra (qP P) (hqP P)
        let _ := P.finiteDimensional_completion (qP P) (hqP P)
        have hloc_pow : ∃ u : P.Completionˣ,
            (u : P.Completion) ^ ℓ = P.completionEmbedding (a : F) := by
          obtain ⟨u, hu⟩ := haEs.2 P hPS
          refine ⟨u, ?_⟩
          have hval := congrArg Units.val hu
          simpa [ideleCoordUnit_val] using hval
        have hfin1 : Module.finrank P.Completion (qP P).Completion = 1 :=
          kummer_simple_finrank_completion_eq_one_of_local_pow (E := K₁) rfl hα P hloc_pow
            (qP P) (hqP P)
        refine ⟨Units.map (algebraMap P.Completion (qP P).Completion).toMonoidHom
          (ideleCoordUnit P x), Units.ext ?_⟩
        rw [Algebra.coe_normUnits, Units.coe_map]
        change Algebra.norm P.Completion (algebraMap P.Completion (qP P).Completion
          ((ideleCoordUnit P x : P.Completionˣ) : P.Completion)) = _
        rw [Algebra.norm_algebraMap, hfin1, pow_one]
      have hnorm_top : (ffIdeleClassNorm (L := K₁) hF).toMonoidHom.range = ⊤ := by
        rw [eq_top_iff]
        intro c _
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
        have hz : z ∈ ffSIdeleSubgroup S ⊔ (functionFieldPrincipalIdeleHom hF).range := by
          rw [hsup]; trivial
        rw [Subgroup.mem_sup] at hz
        obtain ⟨x, hx, p₀, hp₀, rfl⟩ := hz
        obtain ⟨y, hy⟩ := hIs_le hx
        refine ⟨QuotientGroup.mk y, ?_⟩
        change ffIdeleClassNorm (L := K₁) hF (QuotientGroup.mk y) = QuotientGroup.mk (x * p₀)
        change ffIdeleNorm Fq F K₁ hF y = x at hy
        rw [ffIdeleClassNorm_mk, hy, QuotientGroup.eq]
        simpa [mul_assoc] using hp₀
      rw [hnorm_top, Subgroup.index_top] at hidx
      exact hℓ_prime.ne_one hidx.symm
    obtain ⟨b, rfl⟩ := ha_pow
    refine ⟨b, fun P hPS ↦ ?_, rfl⟩
    have hord := haUs P hPS
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, P.ord_pow] at hord
    have hℓz : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ_prime.ne_zero
    exact (mul_eq_zero.mp hord).resolve_left hℓz
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨⟨fun P hPS ↦ ?_, fun P _ ↦ ?_⟩, Subgroup.pow_mem _ hb ℓ⟩
    · change P.completionPlace.ord (P.completionEmbedding ((b ^ ℓ : Fˣ) : F)) = 0
      rw [Units.val_pow_eq_pow_val, map_pow, P.completionPlace.ord_pow,
        P.ord_completionEmbedding, hb P hPS, mul_zero]
    · rw [powMonoidHom_apply, map_pow, map_pow]
      exact ⟨ideleCoordUnit P (functionFieldPrincipalIdeleHom hF b), rfl⟩

/-- Exact idele-class index of `Ē_S`: `[C_F : Ē_S] = ℓ ^ |S|`. -/
theorem index_map_mk_kummerIdeleSubgroup (hF : IsFunctionField Fq F)
    {ℓ : ℕ} [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ]
    {S : Finset (Place Fq F)} (hSne : S.Nonempty)
    (hsup : ffSIdeleSubgroup S ⊔ (functionFieldPrincipalIdeleHom hF).range = ⊤) :
    ((kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S).map
      (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range)).index = ℓ ^ S.card := by
  have hℓ_prime : ℓ.Prime := Fact.out
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have hmul := index_map_mk_mul_relIndex_sUnit hF S hsup
    (kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S)
    (kummerIdeleSubgroup_le_ffSIdeleSubgroup ℓ S)
  rw [relIndex_kummerIdeleSubgroup hF S, ← Subgroup.inf_relIndex_right,
    sUnit_inf_kummerIdeleSubgroup_eq_pow hF hsup,
    relIndex_pow_ffSUnitSubgroup_of_card_roots hF hSne hℓ_prime.ne_zero
      (natCard_ker_powMonoidHom_of_hasEnoughRootsOfUnity (K := F) (n := ℓ))] at hmul
  have h2 : ℓ ^ (2 * S.card) = ℓ ^ S.card * ℓ ^ S.card := by
    rw [← pow_add, two_mul]
  rw [h2] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hℓ_prime.pos S.card) hmul

/-- A finite compositum of finite Galois extensions unramified at `P` is unramified at `P`. -/
private theorem isUnramified_biSup_of_forall {ι : Type*} (hF : IsFunctionField Fq F)
    (s : Finset ι) (E : ι → IntermediateField F (SeparableClosure F))
    [∀ i, FiniteDimensional F (E i)] [∀ i, IsGalois F (E i)]
    (P : Place Fq F)
    (hE : ∀ i ∈ s,
      have _hSc : IsScalarTower Fq Fq ↥(E i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      P.IsUnramified (k' := Fq) (F' := E i)) :
    have _hSc : IsScalarTower Fq Fq ↥(⨆ i ∈ s, E i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    P.IsUnramified (k' := Fq) (F' := ↥(⨆ i ∈ s, E i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    have _hScBot : IsScalarTower Fq Fq ↥(⨆ i ∈ (∅ : Finset ι), E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let ebot := (IntermediateField.equivOfEq hbot).trans
      (IntermediateField.botEquiv F (SeparableClosure F))
    exact (Place.isUnramified_iff_of_algEquiv P ebot).mpr
      ((isUnramified_iff_forall_ramificationIdx_eq_one hF P).mpr fun Q _ ↦ Q.ramificationIdx_self)
  | insert a t _ ih =>
    have hEq : (⨆ i ∈ insert a t, E i) = E a ⊔ ⨆ i ∈ t, E i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have _hScIns : IsScalarTower Fq Fq ↥(⨆ i ∈ insert a t, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _hScSup : IsScalarTower Fq Fq ↥(E a ⊔ ⨆ i ∈ t, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _hScEa : IsScalarTower Fq Fq ↥(E a) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _hScT : IsScalarTower Fq Fq ↥(⨆ i ∈ t, E i) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hFinT := finiteDimensional_biSup t E
    have hGalT := isGalois_biSup t E
    rw [Place.isUnramified_iff_of_algEquiv P (IntermediateField.equivOfEq hEq),
      Place.isUnramified_sup_iff hF P (E a) (⨆ i ∈ t, E i)]
    exact ⟨hE a (Finset.mem_insert_self a t), ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)⟩

/-- The degree `[F(α) : F]` of a simple Kummer extension divides `ℓ`. -/
private theorem finrank_kummer_simple_dvd {ℓ : ℕ} [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ]
    {a : Fˣ} {α : SeparableClosure F}
    (hα : α ^ ℓ = algebraMap F (SeparableClosure F) (a : F)) :
    Module.finrank F (F⟮α⟯ : IntermediateField F (SeparableClosure F)) ∣ ℓ := by
  have hℓ_prime : ℓ.Prime := Fact.out
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have hE_eq : (F⟮α⟯ : IntermediateField F (SeparableClosure F)) =
      TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers a) :=
    adjoin_eq_kummerField_zpowers hα
  have hdvd_rel : (powMonoidHom (α := Fˣ) ℓ).range.relIndex (Subgroup.zpowers a) ∣ ℓ :=
    relIndex_pow_zpowers_dvd (F := F) a
  have _ : (powMonoidHom (α := Fˣ) ℓ).range.IsFiniteRelIndex (Subgroup.zpowers a) :=
    ⟨ne_zero_of_dvd_ne_zero hℓ_prime.ne_zero hdvd_rel⟩
  rw [(IntermediateField.equivOfEq hE_eq).toLinearEquiv.finrank_eq,
    TauCeti.finrank_kummerField (fun b _ ↦ exists_kummer_root (F := F) b)]
  exact hdvd_rel

/-- Local norm helper: if `[L_Q : F_P] ∣ ℓ` and `v` is an `ℓ`-th power in `F_Pˣ`, then `v` is a
local norm from `L_Qˣ`. -/
private theorem local_pow_mem_range_normUnits {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Algebra K₁ K₂] [FiniteDimensional K₁ K₂] {ℓ : ℕ} (hdvd : Module.finrank K₁ K₂ ∣ ℓ)
    {v : K₁ˣ} (hv : v ∈ (powMonoidHom (α := K₁ˣ) ℓ).range) :
    v ∈ (Algebra.normUnits K₁ (S := K₂)).range := by
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨u, hu⟩ := hv
  refine ⟨Units.map (algebraMap K₁ K₂).toMonoidHom (u ^ k), Units.ext ?_⟩
  rw [Algebra.coe_normUnits, Units.coe_map]
  change Algebra.norm K₁ (algebraMap K₁ K₂ ((u ^ k : K₁ˣ) : K₁)) = (v : K₁)
  rw [Algebra.norm_algebraMap, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k, ← hk,
    ← Units.val_pow_eq_pow_val]
  exact congrArg Units.val hu

/-- Every element of `Ē_S` lies in the idele-class norm range of any finite Galois extension `E/F`
of degree dividing `ℓ` that is unramified outside `S`. -/
private theorem kummerIdeleSubgroup_le_range_ffIdeleClassNorm (hF : IsFunctionField Fq F)
    {ℓ : ℕ} {S : Finset (Place Fq F)}
    {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E] [IsGalois F E]
    (hrank_dvd : Module.finrank F E ∣ ℓ)
    (hunram : ∀ P ∉ S,
      have _hSc : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      P.IsUnramified (k' := Fq) (F' := E)) :
    (kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S).map
        (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range) ≤
      (ffIdeleClassNorm (L := E) hF).toMonoidHom.range := by
  have _hScE : IsScalarTower Fq Fq E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hL : IsFunctionField Fq E := hF.finite_extension (E := E)
  choose qP hqP using fun P : Place Fq F ↦
    Place.restrict_surjective_of_finiteDimensional (k' := Fq) hF hL P
  rintro _ ⟨x, hx, rfl⟩
  have hx_idele : x ∈ (ffIdeleNorm Fq F E hF).toMonoidHom.range :=
    mem_range_ffIdeleNorm_of_local_norms hF (fun P ↦ ⟨qP P, hqP P⟩)
      (fun Q hQ ↦ (hunram (Q.restrict Fq F) hQ).ramificationIdx_eq_one rfl)
      (fun P hPS ↦ by
        let _ := P.completionExtensionAlgebra (qP P) (hqP P)
        let _ := P.finiteDimensional_completion (qP P) (hqP P)
        have hdvd_loc : Module.finrank P.Completion (qP P).Completion ∣ ℓ := by
          have hd1 : Module.finrank P.Completion (qP P).Completion ∣ Module.finrank F E := by
            rw [← card_decompositionSubgroup_eq_finrank_completion P (qP P) (hqP P),
              ← IsGalois.card_aut_eq_finrank]
            exact Subgroup.card_subgroup_dvd_card _
          exact hd1.trans hrank_dvd
        exact local_pow_mem_range_normUnits hdvd_loc (hx.2 P hPS))
      (fun P hPS ↦ hx.1 P hPS)
  obtain ⟨y, hy⟩ := hx_idele
  refine ⟨QuotientGroup.mk y, ?_⟩
  change ffIdeleClassNorm (L := E) hF (QuotientGroup.mk y) = QuotientGroup.mk x
  change ffIdeleNorm Fq F E hF y = x at hy
  rw [ffIdeleClassNorm_mk, hy]

/-- **Prime-to-characteristic Kummer existence step** avoiding an unramified place set `T`:
given `HasEnoughRootsOfUnity F ℓ` (with `ℓ` prime) and an open subgroup `H ≤ 𝔸_Fˣ` containing
`Fˣ`, `(𝔸_Fˣ)^ℓ`, and `localUnitIdeleSubgroup P` for all `P ∈ T`, there exists a finite abelian
Galois extension `M / F` inside `SeparableClosure F`, unramified at all `P ∈ T`, with
`N_{M/F}(C_M) ≤ H / Fˣ`. -/
theorem exists_kummer_norm_le_avoiding (hF : IsFunctionField Fq F)
    (ℓ : ℕ) [Fact ℓ.Prime] [HasEnoughRootsOfUnity F ℓ]
    {H : Subgroup (FunctionFieldIdeleGroup Fq F)}
    (hH_open : IsOpen (H : Set (FunctionFieldIdeleGroup Fq F)))
    (hH_pow : (powMonoidHom (α := FunctionFieldIdeleGroup Fq F) ℓ).range ≤ H)
    (T : Finset (Place Fq F)) (hT : ∀ P ∈ T, localUnitIdeleSubgroup P ≤ H) :
    ∃ (M : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F M),
      IsGalois F M ∧ IsMulCommutative (M ≃ₐ[F] M) ∧
      (have _ : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        ∀ P ∈ T, P.IsUnramified (k' := Fq) (F' := M)) ∧
      (ffIdeleClassNorm (L := M) hF).toMonoidHom.range ≤
        H.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range) := by
  classical
  have hℓ_prime : ℓ.Prime := Fact.out
  have _ : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  obtain ⟨S₀, m₀, hS₀T, _, hopen⟩ := exists_open_nhd_disjoint hH_open T hT
  obtain ⟨S, hS₀S, hSne, hST, hsup⟩ := exists_finset_disjoint_sup_eq_top hF S₀ T hS₀T
  let Pℓ := (powMonoidHom (α := Fˣ) ℓ).range
  have hinf_pow : Pℓ ⊓ ffSUnitSubgroup S = (ffSUnitSubgroup S).map (powMonoidHom ℓ) := by
    apply le_antisymm
    · rintro a ⟨⟨b, rfl⟩, ha⟩
      refine ⟨b, fun P hPS ↦ ?_, rfl⟩
      have hord := ha P hPS
      rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, P.ord_pow] at hord
      exact (mul_eq_zero.mp hord).resolve_left (by exact_mod_cast hℓ_prime.ne_zero)
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨b, rfl⟩, Subgroup.pow_mem _ hb ℓ⟩
  have hrel_Us : Pℓ.relIndex (ffSUnitSubgroup S) = ℓ ^ S.card := by
    rw [← Subgroup.inf_relIndex_right, hinf_pow]
    exact relIndex_pow_ffSUnitSubgroup_of_card_roots hF hSne hℓ_prime.ne_zero
      (natCard_ker_powMonoidHom_of_hasEnoughRootsOfUnity (K := F) (n := ℓ))
  have _ : Pℓ.IsFiniteRelIndex (ffSUnitSubgroup S) :=
    ⟨by rw [hrel_Us]; exact (pow_pos hℓ_prime.pos S.card).ne'⟩
  have _ : (Pℓ.subgroupOf (ffSUnitSubgroup S)).FiniteIndex :=
    ⟨by rw [← Subgroup.relIndex]; exact Subgroup.IsFiniteRelIndex.relIndex_ne_zero⟩
  let Q := ffSUnitSubgroup S ⧸ Pℓ.subgroupOf (ffSUnitSubgroup S)
  have _ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let a : Q → Fˣ := fun q ↦ q.out.val
  have ha_mem : ∀ q : Q, a q ∈ ffSUnitSubgroup S := fun q ↦ q.out.property
  choose α hα using fun q : Q ↦ exists_kummer_root (F := F) (ℓ := ℓ) (a q)
  let E : Q → IntermediateField F (SeparableClosure F) := fun q ↦ F⟮α q⟯
  have hE_eq : ∀ q : Q,
      E q = TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers (a q)) :=
    fun q ↦ adjoin_eq_kummerField_zpowers (hα q)
  have _ : ∀ q : Q, FiniteDimensional F (E q) := fun q ↦ by
    have hdvd := relIndex_pow_zpowers_dvd (F := F) (ℓ := ℓ) (a q)
    have _ : Pℓ.IsFiniteRelIndex (Subgroup.zpowers (a q)) :=
      ⟨ne_zero_of_dvd_ne_zero hℓ_prime.ne_zero hdvd⟩
    exact Module.Finite.equiv (IntermediateField.equivOfEq (hE_eq q)).symm.toLinearEquiv
  have _ : ∀ q : Q, IsGalois F (E q) := fun q ↦
    IsGalois.of_algEquiv (IntermediateField.equivOfEq (hE_eq q)).symm
  have _ : ∀ q : Q, IsMulCommutative (E q ≃ₐ[F] E q) := fun q ↦ by
    let e := IntermediateField.equivOfEq (hE_eq q)
    let eAut : (TauCeti.kummerField (SeparableClosure F) ℓ (Subgroup.zpowers (a q)) ≃ₐ[F] _) ≃*
        (E q ≃ₐ[F] E q) :=
      { toFun := fun σ ↦ (e.trans σ).trans e.symm
        invFun := fun τ ↦ (e.symm.trans τ).trans e
        left_inv := fun σ ↦ by ext x; simp
        right_inv := fun τ ↦ by ext x; simp
        map_mul' := fun σ τ ↦ by ext x; simp }
    exact eAut.surjective.isMulCommutative
  let M : IntermediateField F (SeparableClosure F) :=
    ⨆ q ∈ (Finset.univ : Finset Q), E q
  have hScM : IsScalarTower Fq Fq M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional F M := finiteDimensional_biSup Finset.univ E
  have _ : IsGalois F M := isGalois_biSup Finset.univ E
  have _ : IsMulCommutative (M ≃ₐ[F] M) := isMulCommutative_aut_biSup Finset.univ E
  have hM_eq : M = TauCeti.kummerField (SeparableClosure F) ℓ (ffSUnitSubgroup S) := by
    apply le_antisymm
    · refine iSup₂_le fun q _ ↦ ?_
      rw [hE_eq q]
      exact TauCeti.kummerField_mono (Subgroup.zpowers_le.mpr (ha_mem q))
    · refine TauCeti.kummerField_le_iff.mpr fun b hb x hx ↦ ?_
      let q : Q := QuotientGroup.mk ⟨b, hb⟩
      have hrelq : (⟨b, hb⟩ : ffSUnitSubgroup S)⁻¹ * q.out ∈ Pℓ.subgroupOf (ffSUnitSubgroup S) :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hrelq
      have hxc_pow : (x * algebraMap F (SeparableClosure F) (c : F)) ^ ℓ = (α q) ^ ℓ := by
        rw [mul_pow, hx, hα q, ← map_pow, ← map_mul]
        congr 1
        have hmul : (b : F) * (c : F) ^ ℓ = (a q : F) := by
          have hc' : (b⁻¹ * a q : Fˣ) = c ^ ℓ := hc.symm
          have h1 : b * c ^ ℓ = a q := by rw [← hc', mul_inv_cancel_left]
          simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val h1
        exact hmul
      obtain ⟨z, hz⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := F) hxc_pow
      have hxc_mem : x * algebraMap F (SeparableClosure F) (c : F) ∈ M := by
        rw [hz]
        refine M.mul_mem (M.algebraMap_mem z) ?_
        exact (le_biSup E (Finset.mem_univ q)) (IntermediateField.mem_adjoin_simple_self F (α q))
      have hc0 : algebraMap F (SeparableClosure F) (c : F) ≠ 0 :=
        (_root_.map_ne_zero _).mpr c.ne_zero
      rw [← mul_div_cancel_right₀ x hc0]
      exact M.div_mem hxc_mem (M.algebraMap_mem c)
  have hM_rank : Module.finrank F M = ℓ ^ S.card := by
    rw [(IntermediateField.equivOfEq hM_eq).toLinearEquiv.finrank_eq,
      TauCeti.finrank_kummerField (fun b _ ↦ exists_kummer_root (F := F) b), hrel_Us]
  have hM_unram : ∀ P ∉ S, P.IsUnramified (k' := Fq) (F' := M) := fun P hPS ↦
    isUnramified_biSup_of_forall hF Finset.univ E P fun q _ ↦
      kummer_simple_unramified_of_ord_zero hF (hα q) P (ha_mem q P hPS)
  let qmk := QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range
  let Es := kummerIdeleSubgroup (Fq := Fq) (F := F) ℓ S
  have hEs_le_norm : Es.map qmk ≤ (ffIdeleClassNorm (L := M) hF).toMonoidHom.range := by
    rw [range_ffIdeleClassNorm_biSup_eq_biInf hF (Finset.univ : Finset Q) E]
    exact le_iInf fun q ↦ le_iInf fun _ ↦
      kummerIdeleSubgroup_le_range_ffIdeleClassNorm hF (finrank_kummer_simple_dvd (hα q))
        fun P hPS ↦ kummer_simple_unramified_of_ord_zero hF (hα q) P (ha_mem q P hPS)
  have hidx_norm : (ffIdeleClassNorm (L := M) hF).toMonoidHom.range.index = ℓ ^ S.card := by
    rw [index_range_ffIdeleClassNorm_eq_finrank_of_isAbelian hF, hM_rank]
  have hidx_Es : (Es.map qmk).index = ℓ ^ S.card :=
    index_map_mk_kummerIdeleSubgroup hF hSne hsup
  have hnorm_eq : (ffIdeleClassNorm (L := M) hF).toMonoidHom.range = Es.map qmk := by
    have hmul := Subgroup.relIndex_mul_index hEs_le_norm
    rw [hidx_norm, hidx_Es] at hmul
    have hrel1 : (Es.map qmk).relIndex (ffIdeleClassNorm (L := M) hF).toMonoidHom.range = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hℓ_prime.pos S.card) (by linarith)
    exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hEs_le_norm
  have hEs_le_H : Es ≤ H := kummerIdeleSubgroup_le_of_open_nhd hH_pow hS₀S hopen
  refine ⟨M, inferInstance, inferInstance, inferInstance,
    fun P hPT ↦ hM_unram P (Finset.disjoint_right.mp hST hPT), ?_⟩
  rw [hnorm_eq]
  exact Subgroup.map_mono hEs_le_H

end KummerCompositum

end TauCeti.FunctionField

end
