/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.MinimalReduction
public import PaperLib.RingTheory.IntegralClosure.Ideal
public import PaperLib.RingTheory.KrullDimension.SystemOfParameters
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.Length

import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Length.Endomorphism

/-!
# Maximal-Ideal Generator Bounds and the Eakin–Sathaye Theorem

## Main declarations

* `IsLocalRing.length_quotient_pow_smul_top_le`, `IsLocalRing.length_quotient_sup_span_pow_le`:
  filtration length bounds under raising elements to powers.
* `IsLocalRing.spanFinrank_le_length_quotient_span_singleton`,
  `IsLocalRing.spanFinrank_maximalIdeal_pow_le`: maximal-ideal power generator bound from parameter
  colength (`μ_A(𝔪^h) ≤ h^(d-1) * ℓ_A(A/Q) + d - 1`).
* `IsLocalRing.eakin_sathaye`: the Eakin–Sathaye theorem over a Noetherian local ring with infinite
  residue field (`(I ^ h).spanFinrank < Nat.choose (h + d) d` implies `d` elements of `I` generate
  a reduction at level `h - 1`).
* `IsLocalRing.isMaximalPrimary_of_isReductionOn`,
  `IsLocalRing.isMinimalReduction_of_span_fin_isReductionOn`: reductions of `𝔪`-primary ideals are
  `𝔪`-primary, and `d`-generated reductions in dimension `d` are minimal.
* `IsLocalRing.length_quotient_ne_top_of_isMaximalPrimary`,
  `IsLocalRing.one_le_length_quotient_of_isMaximalPrimary`: finiteness and positivity of parameter
  colength.
* `IsLocalRing.exists_minimalReduction_maximalIdeal_reductionNumber_le`,
  `IsLocalRing.minReductionNumber_maximalIdeal_le`: factorial-colength bound
  `r(𝔪) ≤ d! * ℓ_A(A/Q) - 1`.
* `IsLocalRing.witness_powerSeries_maximalIdeal`, `IsLocalRing.witness_powerSeries_square`:
  concrete sharpness and non-maximal parameter ideal witnesses over `ℚ⟦X⟧`.

## References

* Mohsen Asgharzadeh, *Reduction numbers under flat extensions*, arXiv:2610.41659 (2026) (source
  licensed under CC BY 4.0).
-/

public section
open scoped Pointwise
namespace IsLocalRing
section FiltrationLength
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- For any `A`-module `M`, scalar `x : A`, and `h : ℕ`, the quotient `M ⧸ (x ^ h • ⊤)` has length
at most `h * Module.length A (M ⧸ (x • ⊤))`. -/
theorem length_quotient_pow_smul_top_le (x : A) (h : ℕ) :
    Module.length A (M ⧸ (x ^ h • (⊤ : Submodule A M))) ≤
      h * Module.length A (M ⧸ (x • (⊤ : Submodule A M))) := by
  have heq : ∀ y : A, LinearMap.lsmul A M y = Algebra.lsmul A A M y := fun _ ↦
    LinearMap.ext fun _ ↦ rfl
  rw [← TauCeti.range_lsmul_eq_smul_top, ← TauCeti.range_lsmul_eq_smul_top, heq, heq, map_pow]
  exact TauCeti.length_quotient_range_pow_le (Algebra.lsmul A A M x) h

/-- Adding `(x ^ h)` to an ideal `I : Ideal A` gives a quotient of length at most `h` times the
length of `A ⧸ (I ⊔ Ideal.span {x})`. -/
theorem length_quotient_sup_span_pow_le (I : Ideal A) (x : A) (h : ℕ) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x ^ h})) ≤
      h * Module.length A (A ⧸ (I ⊔ Ideal.span {x})) := by
  have heq : ∀ y : A, Module.length A (A ⧸ (I ⊔ Ideal.span {y})) =
      Module.length A ((A ⧸ I) ⧸ (y • (⊤ : Submodule A (A ⧸ I)))) := fun y ↦ by
    have hmap : (y • (⊤ : Submodule A (A ⧸ I))) = Submodule.map I.mkQ (Ideal.span {y}) := by
      ext z; rw [← TauCeti.range_lsmul_eq_smul_top, LinearMap.mem_range, Submodule.mem_map]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨b, hb, hbz⟩ ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
        exact ⟨y * a, Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self y), hq⟩
      · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hb; exact ⟨Submodule.Quotient.mk a, hbz⟩
    rw [hmap]; exact (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {y})).length_eq.symm
  rw [heq (x ^ h), heq x]; exact length_quotient_pow_smul_top_le (M := A ⧸ I) x h

private lemma length_quotient_span_pow_prefix_le {d : ℕ} (x : Fin d → A) (h : ℕ) :
    ∀ k ≤ d,
      Module.length A (A ⧸ (Ideal.span ((fun i : Fin d ↦ x i ^ h) '' {i | i.val < k}) ⊔
          Ideal.span ((fun i : Fin d ↦ x i) '' {i | k ≤ i.val}))) ≤
        (h : ℕ∞) ^ k * Module.length A (A ⧸ Ideal.span (Set.range x)) := by
  intro k hk; induction k with
  | zero =>
    rw [show {i : Fin d | i.val < 0} = ∅ by ext i; simp,
      show (fun i : Fin d ↦ x i) '' {i : Fin d | 0 ≤ i.val} = Set.range x by ext a; simp,
      Set.image_empty, Ideal.span_empty, bot_sup_eq, pow_zero, one_mul]
  | succ k ih =>
    let ik : Fin d := ⟨k, Nat.lt_of_succ_le hk⟩
    let J := Ideal.span ((fun i : Fin d ↦ x i ^ h) '' {i : Fin d | i.val < k}) ⊔
      Ideal.span ((fun i : Fin d ↦ x i) '' {i : Fin d | k + 1 ≤ i.val})
    have hlt : {i : Fin d | i.val < k + 1} = insert ik {i : Fin d | i.val < k} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, ik]; omega
    have hge : {i : Fin d | k ≤ i.val} = insert ik {i : Fin d | k + 1 ≤ i.val} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, ik]; omega
    have hlhs : Ideal.span ((fun i : Fin d ↦ x i ^ h) '' {i : Fin d | i.val < k + 1}) ⊔
        Ideal.span ((fun i : Fin d ↦ x i) '' {i : Fin d | k + 1 ≤ i.val}) =
        J ⊔ Ideal.span {x ik ^ h} := by
      dsimp only [J]; rw [hlt, Set.image_insert_eq, Ideal.span_insert]; ac_rfl
    have hrhs : J ⊔ Ideal.span {x ik} =
        Ideal.span ((fun i : Fin d ↦ x i ^ h) '' {i : Fin d | i.val < k}) ⊔
          Ideal.span ((fun i : Fin d ↦ x i) '' {i : Fin d | k ≤ i.val}) := by
      dsimp only [J]; rw [hge, Set.image_insert_eq, Ideal.span_insert]; ac_rfl
    calc _ = Module.length A (A ⧸ (J ⊔ Ideal.span {x ik ^ h})) := by rw [hlhs]
      _ ≤ (h : ℕ∞) * Module.length A (A ⧸ (J ⊔ Ideal.span {x ik})) :=
          length_quotient_sup_span_pow_le J (x ik) h
      _ ≤ (h : ℕ∞) * ((h : ℕ∞) ^ k * Module.length A (A ⧸ Ideal.span (Set.range x))) := by
          rw [hrhs]; exact mul_le_mul_right (ih (Nat.le_of_succ_le hk)) (h : ℕ∞)
      _ = (h : ℕ∞) ^ (k + 1) * Module.length A (A ⧸ Ideal.span (Set.range x)) := by
          rw [pow_succ', mul_assoc]
end FiltrationLength

section GeneratorBound
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- One-parameter colength bound: in a Noetherian local ring `(A, 𝔪)`, if `I` is an `𝔪`-primary
ideal and `x : A` generates an `𝔪`-primary principal ideal `Ideal.span {x}`, then
`I.spanFinrank ≤ Module.length A (A ⧸ Ideal.span {x})` (as elements of `ℕ∞`). -/
theorem spanFinrank_le_length_quotient_span_singleton {I : Ideal A} (hI : IsMaximalPrimary I)
    {x : A} (hx : IsMaximalPrimary (Ideal.span {x})) :
    (I.spanFinrank : ℕ∞) ≤ Module.length A (A ⧸ Ideal.span {x}) := by
  have hx_mem : x ∈ maximalIdeal A := hx.le_maximalIdeal (Ideal.mem_span_singleton_self x)
  have hI_fin : Module.length A (A ⧸ I) ≠ ⊤ := Module.length_ne_top_iff.mpr
    (I.isFiniteLength_quotient_of_isMaximal_radical
      (isMaximalPrimary_iff.mp hI ▸ maximalIdeal.isMaximal A))
  have hlen1 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add (M := A)
    (Ideal.mul_le.mpr fun _ _ _ hb ↦ I.mul_mem_left _ hb : Ideal.span {x} * I ≤ I)
  have hlen2 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add (M := A)
    (Ideal.mul_le.mpr fun _ ha _ _ ↦ (Ideal.span {x}).mul_mem_right _ ha :
      Ideal.span {x} * I ≤ Ideal.span {x})
  have hsurj_mul : Module.length A
      (↥(Ideal.span {x}) ⧸ Submodule.comap (Ideal.span {x}).subtype (Ideal.span {x} * I)) ≤
      Module.length A (A ⧸ I) := by
    let g : A →ₗ[A] ↥(Ideal.span {x}) ⧸
        Submodule.comap (Ideal.span {x}).subtype (Ideal.span {x} * I) :=
      Submodule.mkQ _ ∘ₗ (LinearMap.lsmul A A x).codRestrict _
        (fun a ↦ Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
    exact Module.length_le_of_surjective (Submodule.liftQ I g fun a ha ↦ by
      simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
        LinearMap.codRestrict_apply, LinearMap.lsmul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) ha) fun q ↦ by
      obtain ⟨⟨_, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hy; exact ⟨Submodule.Quotient.mk a, rfl⟩
  have hIxI_le : Module.length A (↥I ⧸ Submodule.comap I.subtype (Ideal.span {x} * I)) ≤
      Module.length A (A ⧸ Ideal.span {x}) := (ENat.add_le_add_iff_right hI_fin).mp <| by
    rw [← hlen1, hlen2, add_comm]; exact add_le_add_right hsurj_mul _
  have hxI_le_mI : Submodule.comap I.subtype (Ideal.span {x} * I) ≤
      maximalIdeal A • (⊤ : Submodule A ↥I) := by
    rintro ⟨y, hy⟩ hmem
    obtain ⟨z, hz, hzy⟩ : y ∈ (maximalIdeal A • (⊤ : Submodule A ↥I)).map I.subtype := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul]
      exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hx_mem) hmem
    exact (Subtype.ext hzy : z = ⟨y, hy⟩) ▸ hz
  have hspan_eq : (I.spanFinrank : ℕ∞) =
      Module.length A (↥I ⧸ (maximalIdeal A • (⊤ : Submodule A ↥I))) := by
    let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
    have : Module.Finite (A ⧸ maximalIdeal A) (↥I ⧸ (maximalIdeal A • (⊤ : Submodule A ↥I))) :=
      Module.Finite.of_restrictScalars_finite A _ _
    rw [spanFinrank_eq_finrank_quotient I (IsNoetherian.noetherian I),
      ← Module.length_eq_finrank (A ⧸ maximalIdeal A),
      Module.length_eq_of_surjective (S := A) (R := A ⧸ maximalIdeal A)
        Ideal.Quotient.mk_surjective]
  exact (hspan_eq.trans_le (TauCeti.length_quotient_anti hxI_le_mI)).trans hIxI_le

/-- **Maximal-ideal power generator bound from parameter colength.** Let `(A, 𝔪)` be a Noetherian
local ring, `d ≥ 1`, and `x : Fin d → A` a family generating an `𝔪`-primary ideal
`Q = Ideal.span (Set.range x)`. Writing `L = (Module.length A (A ⧸ Q)).toNat`, every `h ≥ 1`
satisfies `(maximalIdeal A ^ h).spanFinrank ≤ h ^ (d - 1) * L + d - 1`. -/
theorem spanFinrank_maximalIdeal_pow_le {d : ℕ} (hd : 1 ≤ d) {x : Fin d → A}
    (hx : IsMaximalPrimary (Ideal.span (Set.range x))) {h : ℕ} (hh : 1 ≤ h) :
    (maximalIdeal A ^ h).spanFinrank ≤
      h ^ (d - 1) * (Module.length A (A ⧸ Ideal.span (Set.range x))).toNat + d - 1 := by
  have hh0 : h ≠ 0 := Nat.pos_iff_ne_zero.mp hh; set Q := Ideal.span (Set.range x)
  have hQ_fin : Module.length A (A ⧸ Q) ≠ ⊤ := Module.length_ne_top_iff.mpr
    (Q.isFiniteLength_quotient_of_isMaximal_radical
      (isMaximalPrimary_iff.mp hx ▸ maximalIdeal.isMaximal A))
  let S : Set A := (fun i : Fin d ↦ x i ^ h) '' {i : Fin d | i.val < d - 1}; let J := Ideal.span S
  have hx_mem : ∀ i : Fin d, x i ∈ maximalIdeal A := fun i ↦
    hx.le_maximalIdeal (Ideal.subset_span ⟨i, rfl⟩)
  have hJ_le_mh : J ≤ maximalIdeal A ^ h := Ideal.span_le.mpr fun _ ⟨i, _, hi⟩ ↦
    hi ▸ Ideal.pow_mem_pow (hx_mem i) h
  have hJ_le_m : J ≤ maximalIdeal A := hJ_le_mh.trans (Ideal.pow_le_self hh0)
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ_le_m)
  let _ : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hJ_rank : J.spanFinrank ≤ d - 1 := by
    let g : Fin (d - 1) → A := fun j ↦ x ⟨j.val, by omega⟩ ^ h
    have heq : S = Set.range g := Set.ext fun a ↦ by
      simp only [S, g, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, hi, h'⟩ ↦ ⟨⟨i.val, hi⟩, h'⟩, fun ⟨j, h'⟩ ↦ ⟨⟨j.val, by omega⟩, j.isLt, h'⟩⟩
    exact (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
      (IsNoetherian.noetherian _) (d - 1)).mpr ⟨g, heq ▸ rfl⟩
  have hlift : (maximalIdeal A ^ h).spanFinrank ≤
      (maximalIdeal (A ⧸ J) ^ h).spanFinrank + (d - 1) := by
    have h1 := Ideal.spanFinrank_le_spanFinrank_map_add_spanFinrank hJ_le_mh
      (IsNoetherian.noetherian J)
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    exact h1.trans (Nat.add_le_add_left hJ_rank _)
  let idm1 : Fin d := ⟨d - 1, by omega⟩; let xbar : A ⧸ J := Ideal.Quotient.mk J (x idm1)
  have hsup_prim : IsMaximalPrimary (J ⊔ Ideal.span {x idm1}) := by
    have hrad_le : Q ≤ (J ⊔ Ideal.span {x idm1}).radical := Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      subst hi; by_cases hlt : i.val < d - 1
      · exact ⟨h, Ideal.mem_sup_left (Ideal.subset_span ⟨i, hlt, rfl⟩)⟩
      · rw [show i = idm1 from Fin.ext (by dsimp [idm1]; omega)]
        exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    exact isMaximalPrimary_iff.mpr <| le_antisymm
      ((Ideal.radical_mono (sup_le hJ_le_m ((Ideal.span_singleton_le_iff_mem _).mpr
        (hx_mem idm1)))).trans_eq (maximalIdeal.isMaximal A).isPrime.radical)
      ((isMaximalPrimary_iff.mp hx).symm.trans_le
        ((Ideal.radical_mono hrad_le).trans_eq (Ideal.radical_idem _)))
  have hxbar_prim : IsMaximalPrimary (Ideal.span {xbar}) := by
    rw [isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero,
      show Ideal.span {xbar} = (Ideal.span {x idm1}).map (Ideal.Quotient.mk J) by
        rw [Ideal.map_span, Set.image_singleton],
      ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup J (Ideal.span {x idm1}))]
    exact isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero.mp hsup_prim
  have hlen_quot : Module.length (A ⧸ J) ((A ⧸ J) ⧸ Ideal.span {xbar}) =
      Module.length A (A ⧸ (J ⊔ Ideal.span {x idm1})) := by
    rw [← Module.length_eq_of_surjective (S := A) (R := A ⧸ J) Ideal.Quotient.mk_surjective]
    have hsub : (Ideal.span {xbar}).restrictScalars A =
        Submodule.map J.mkQ (Ideal.span {x idm1}) := by
      ext z; rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton, Submodule.mem_map]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨b, hb, hbz⟩ ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨x idm1 * a, Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _), hq.symm⟩
      · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hb; exact ⟨Ideal.Quotient.mk J a, hbz.symm⟩
    change Module.length A ((A ⧸ J) ⧸ (Ideal.span {xbar}).restrictScalars A) = _
    rw [hsub]; exact (Submodule.quotientQuotientEquivQuotientSup J (Ideal.span {x idm1})).length_eq
  have hprefix := length_quotient_span_pow_prefix_le x h (d - 1) (by omega)
  have hge_eq : (fun i : Fin d ↦ x i) '' {i : Fin d | d - 1 ≤ i.val} = {x idm1} :=
    Set.ext fun a ↦ by
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi, h'⟩ ↦ (show i = idm1 from Fin.ext (by dsimp [idm1]; omega)) ▸ h'.symm,
        fun ha ↦ ⟨idm1, by simp [idm1], ha.symm⟩⟩
  rw [hge_eq] at hprefix
  have hbar_nat : (maximalIdeal (A ⧸ J) ^ h).spanFinrank ≤
      h ^ (d - 1) * (Module.length A (A ⧸ Q)).toNat := ENat.natCast_le_natCast.mp <| by
    calc ((maximalIdeal (A ⧸ J) ^ h).spanFinrank : ℕ∞)
        ≤ Module.length (A ⧸ J) ((A ⧸ J) ⧸ Ideal.span {xbar}) :=
          spanFinrank_le_length_quotient_span_singleton
            (isMaximalPrimary_maximalIdeal_pow (R := A ⧸ J) hh0) hxbar_prim
      _ = Module.length A (A ⧸ (J ⊔ Ideal.span {x idm1})) := hlen_quot
      _ ≤ (h : ℕ∞) ^ (d - 1) * Module.length A (A ⧸ Q) := hprefix
      _ = ((h ^ (d - 1) * (Module.length A (A ⧸ Q)).toNat : ℕ) : ℕ∞) := by
          rw [Nat.cast_mul, Nat.cast_pow, ENat.natCast_toNat hQ_fin]
  have hfinal := hlift.trans (Nat.add_le_add_right hbar_nat (d - 1)); omega
end GeneratorBound
end IsLocalRing
end -- close public section temporarily for private auxiliary theory

/-! ### Generic linear forms on standard-graded modules and the Eakin–Sathaye theorem -/
section EakinSathayePrivate
universe u
open TensorProduct

/-- Standard-graded degree-`1` action data over a field `K` with `n` degree-`1` generators. -/
structure StandardGradedGen (K : Type u) [Field K] (n : ℕ) where
  U : Type u
  [addCommGroupU : AddCommGroup U]
  [moduleU : Module K U]
  V : ℕ → Type u
  [addCommGroupV : ∀ p, AddCommGroup (V p)]
  [moduleV : ∀ p, Module K (V p)]
  [finiteV : ∀ p, Module.Finite K (V p)]
  finrank_zero_le_one : Module.finrank K (V 0) ≤ 1
  act : ∀ p, U →ₗ[K] V p →ₗ[K] V (p + 1)
  act_comm : ∀ p (u₁ u₂ : U) (v : V p), act (p + 1) u₁ (act p u₂ v) = act (p + 1) u₂ (act p u₁ v)
  x : Fin n → U
  span_succ : ∀ p, (⨆ j : Fin n, LinearMap.range (act p (x j))) = (⊤ : Submodule K (V (p + 1)))
attribute [instance] StandardGradedGen.addCommGroupU StandardGradedGen.moduleU
  StandardGradedGen.addCommGroupV StandardGradedGen.moduleV StandardGradedGen.finiteV

namespace StandardGradedGen
section Constructions
variable {K : Type u} [Field K] {n : ℕ} (G : StandardGradedGen K n)
noncomputable def bilinearBaseChange (L : Type u) [Field L] [Algebra K L]
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] (f : M₁ →ₗ[K] M₂ →ₗ[K] M₃) :
    (L ⊗[K] M₁) →ₗ[L] (L ⊗[K] M₂) →ₗ[L] (L ⊗[K] M₃) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c : L ↦
        { toFun := fun m₁ : M₁ ↦ c • (f m₁).baseChange L
          map_add' := fun _ _ ↦ by rw [map_add, LinearMap.baseChange_add, smul_add]
          map_smul' := fun k m₁ ↦ LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun c₂ m₂ ↦ by
              simp only [LinearMap.smul_apply, map_smul, LinearMap.baseChange_tmul,
                RingHom.id_apply, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul,
                Algebra.smul_def]; congr 1; ring)
            (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]) }
      map_add' := fun _ _ ↦ by ext z; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext z; simp [mul_smul] }

@[simp] lemma bilinearBaseChange_tmul (L : Type u) [Field L] [Algebra K L]
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] (f : M₁ →ₗ[K] M₂ →ₗ[K] M₃)
    (c₁ c₂ : L) (m₁ : M₁) (m₂ : M₂) :
    bilinearBaseChange L f (c₁ ⊗ₜ[K] m₁) (c₂ ⊗ₜ[K] m₂) = (c₁ * c₂) ⊗ₜ[K] f m₁ m₂ := by
  simp [bilinearBaseChange, TensorProduct.smul_tmul']

@[reducible] noncomputable def baseChange (L : Type u) [Field L] [Algebra K L] :
    StandardGradedGen L n where
  U := L ⊗[K] G.U
  V p := L ⊗[K] G.V p
  finrank_zero_le_one := Module.finrank_baseChange.trans_le G.finrank_zero_le_one
  act p := bilinearBaseChange L (G.act p)
  act_comm p u₁ u₂ v := TensorProduct.inductionOn u₁ (fun _ _ ↦
      TensorProduct.inductionOn u₂ (fun _ _ ↦ TensorProduct.inductionOn v
        (fun _ _ ↦ by simp only [bilinearBaseChange_tmul, G.act_comm]; congr 1; ring)
        (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]))
      (fun _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]))
    (fun _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
  x j := (1 : L) ⊗ₜ[K] G.x j
  span_succ p := eq_top_iff.mpr fun z _ ↦ TensorProduct.inductionOn z (fun c w ↦
    Submodule.iSup_induction (fun j ↦ LinearMap.range (G.act p (G.x j)))
      (motive := fun w ↦ c ⊗ₜ[K] w ∈ _) (G.span_succ p ▸ Submodule.mem_top)
      (fun j _ ⟨v, hv⟩ ↦ hv ▸ Submodule.mem_iSup_of_mem j ⟨c ⊗ₜ[K] v, by simp⟩) (by simp)
      (fun _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact add_mem ha hb)) (fun _ _ ↦ add_mem)

lemma finrank_baseChange_V (L : Type u) [Field L] [Algebra K L] (p : ℕ) :
    Module.finrank L ((G.baseChange L).V p) = Module.finrank K (G.V p) := Module.finrank_baseChange
section MapBaseChange
variable {L₁ L₂ : Type u} [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
noncomputable def mapBaseChange (e : L₁ ≃ₐ[K] L₂) {M : Type u} [AddCommGroup M] [Module K M] :
    (L₁ ⊗[K] M) →ₗ[K] (L₂ ⊗[K] M) := TensorProduct.map e.toLinearMap LinearMap.id

@[simp] lemma mapBaseChange_tmul (e : L₁ ≃ₐ[K] L₂) {M : Type u} [AddCommGroup M] [Module K M]
    (c : L₁) (m : M) : mapBaseChange e (c ⊗ₜ[K] m) = e c ⊗ₜ[K] m := rfl

lemma mapBaseChange_surjective (e : L₁ ≃ₐ[K] L₂) {M : Type u} [AddCommGroup M] [Module K M] :
    Function.Surjective (mapBaseChange e : (L₁ ⊗[K] M) → (L₂ ⊗[K] M)) := fun z ↦
  ⟨mapBaseChange e.symm z, TensorProduct.inductionOn z (fun _ _ ↦ by simp)
    (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])⟩

lemma mapBaseChange_act (e : L₁ ≃ₐ[K] L₂) (p : ℕ) (u : L₁ ⊗[K] G.U) (v : L₁ ⊗[K] G.V p) :
    mapBaseChange e ((G.baseChange L₁).act p u v) =
      (G.baseChange L₂).act p (mapBaseChange e u) (mapBaseChange e v) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn v (fun _ _ ↦ by simp [map_mul])
      (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]))
    (fun _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
end MapBaseChange
section BaseChangeTower
variable (L₁ L₂ : Type u) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
  [Algebra L₁ L₂] [IsScalarTower K L₁ L₂]
noncomputable def baseChangeTowerEquiv {M : Type u} [AddCommGroup M] [Module K M] :
    (L₂ ⊗[L₁] (L₁ ⊗[K] M)) ≃ₗ[L₂] (L₂ ⊗[K] M) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange K L₁ L₂ L₂ M

@[simp] lemma baseChangeTowerEquiv_tmul {M : Type u} [AddCommGroup M] [Module K M]
    (c₂ : L₂) (c₁ : L₁) (m : M) :
    baseChangeTowerEquiv L₁ L₂ (c₂ ⊗ₜ[L₁] (c₁ ⊗ₜ[K] m)) = (c₁ • c₂) ⊗ₜ[K] m := rfl

lemma baseChangeTowerEquiv_act (p : ℕ) (u : L₂ ⊗[L₁] (L₁ ⊗[K] G.U))
    (v : L₂ ⊗[L₁] (L₁ ⊗[K] G.V p)) :
    baseChangeTowerEquiv L₁ L₂ (((G.baseChange L₁).baseChange L₂).act p u v) =
      (G.baseChange L₂).act p (baseChangeTowerEquiv L₁ L₂ u) (baseChangeTowerEquiv L₁ L₂ v) :=
  TensorProduct.inductionOn u (fun _ u₁ ↦ TensorProduct.inductionOn u₁
      (fun _ _ ↦ TensorProduct.inductionOn v (fun _ v₂ ↦ TensorProduct.inductionOn v₂
          (fun _ _ ↦ by
            simp only [baseChange, bilinearBaseChange_tmul, baseChangeTowerEquiv_tmul,
              Algebra.smul_def, map_mul]; congr 1; ring)
          (fun _ _ ha hb ↦ by simp only [tmul_add, map_add, ha, hb]))
        (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]))
      (fun _ _ ha hb ↦ by simp only [tmul_add, map_add, LinearMap.add_apply, ha, hb]))
    (fun _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
end BaseChangeTower
@[reducible] noncomputable def quotBySubmodules (N : ∀ p, Submodule K (G.V p))
    (hN : ∀ p u, N p ≤ Submodule.comap (G.act p u) (N (p + 1))) : StandardGradedGen K n where
  U := G.U
  V p := G.V p ⧸ N p
  finrank_zero_le_one := (Submodule.finrank_quotient_le (N 0)).trans G.finrank_zero_le_one
  act p :=
    { toFun := fun u ↦ Submodule.mapQ (N p) (N (p + 1)) (G.act p u) (hN p u)
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [Submodule.Quotient.mk_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [Submodule.Quotient.mk_smul] }
  act_comm p u₁ u₂ q := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congrArg Submodule.Quotient.mk (G.act_comm p u₁ u₂ v)
  x := G.x
  span_succ p := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact Submodule.iSup_induction (fun j ↦ LinearMap.range (G.act p (G.x j)))
      (motive := fun w ↦ (Submodule.Quotient.mk w : G.V (p + 1) ⧸ N (p + 1)) ∈ _)
      (G.span_succ p ▸ Submodule.mem_top)
      (fun j _ ⟨v, hv⟩ ↦ hv ▸ Submodule.mem_iSup_of_mem j ⟨Submodule.Quotient.mk v, rfl⟩)
      (zero_mem _) (fun _ _ ha hb ↦ by rw [Submodule.Quotient.mk_add]; exact add_mem ha hb)

noncomputable def yImageSubmodule (y : G.U) : ∀ p : ℕ, Submodule K (G.V p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (G.act p y)

@[reducible] noncomputable def quotByForm (y : G.U) : StandardGradedGen K n :=
  G.quotBySubmodules (G.yImageSubmodule y) fun p u ↦ by
    cases p with
    | zero => simp [yImageSubmodule]
    | succ p' => rintro _ ⟨v, rfl⟩; exact ⟨G.act p' u v, (G.act_comm p' u y v).symm⟩

@[reducible] noncomputable def colonQuotByForm (y : G.U) : StandardGradedGen K n :=
  G.quotBySubmodules (fun p ↦ LinearMap.ker (G.act p y)) fun p u v hv ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, G.act_comm, LinearMap.mem_ker.mp hv, map_zero]

lemma finrank_succ_eq_colonQuot_add_quot (y : G.U) (p : ℕ) :
    Module.finrank K (G.V (p + 1)) =
      Module.finrank K ((G.colonQuotByForm y).V p) +
        Module.finrank K ((G.quotByForm y).V (p + 1)) := by
  have heq : Module.finrank K ((G.colonQuotByForm y).V p) =
      Module.finrank K (LinearMap.range (G.act p y)) :=
    (LinearMap.quotKerEquivRange (G.act p y)).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (G.act p y))
  change Module.finrank K ((G.quotByForm y).V (p + 1)) + _ = _ at hquot; omega

noncomputable def colonQuotBaseChangeEquiv (L : Type u) [Field L] [Algebra K L] (y : G.U) (p : ℕ) :
    ((G.colonQuotByForm y).baseChange L).V p ≃ₗ[L]
      ((G.baseChange L).colonQuotByForm ((1 : L) ⊗ₜ[K] y)).V p := by
  let f : G.V p →ₗ[K] G.V (p + 1) := G.act p y
  let π : G.V p →ₗ[K] G.V p ⧸ LinearMap.ker f := Submodule.mkQ (LinearMap.ker f)
  have hact : (G.baseChange L).act p ((1 : L) ⊗ₜ[K] y) = f.baseChange L :=
    LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [f])
      (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])
  let j : G.V p ⧸ LinearMap.ker f →ₗ[K] G.V (p + 1) := Submodule.liftQ (LinearMap.ker f) f le_rfl
  have hjL_inj : Function.Injective (j.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap j
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have hker : LinearMap.ker (π.baseChange L) =
      LinearMap.ker ((G.baseChange L).act p ((1 : L) ⊗ₜ[K] y)) := by
    have hcomp : (j.baseChange L).comp (π.baseChange L) = f.baseChange L := by
      rw [← LinearMap.baseChange_comp]; rfl
    rw [hact, ← hcomp, LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hjL_inj, Submodule.comap_bot]
  exact ((π.baseChange L).quotKerEquivOfSurjective
      (LinearMap.lTensor_surjective L (Submodule.mkQ_surjective _))).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)

@[simp] lemma colonQuotBaseChangeEquiv_tmul_mk (L : Type u) [Field L] [Algebra K L]
    (y : G.U) (p : ℕ) (c : L) (v : G.V p) :
    G.colonQuotBaseChangeEquiv L y p (c ⊗ₜ[K] Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (c ⊗ₜ[K] v) := by
  apply (G.colonQuotBaseChangeEquiv L y p).symm.injective; rw [LinearEquiv.symm_apply_apply]; rfl

noncomputable def quotBaseChangeMap (L : Type u) [Field L] [Algebra K L] (y : G.U) (p : ℕ) :
    ((G.quotByForm y).baseChange L).V p →ₗ[L]
      ((G.baseChange L).quotByForm ((1 : L) ⊗ₜ[K] y)).V p :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c : L ↦
        Submodule.liftQ (G.yImageSubmodule y p)
          (((Submodule.mkQ ((G.baseChange L).yImageSubmodule ((1 : L) ⊗ₜ[K] y) p)).restrictScalars
            K) ∘ₗ (c • TensorProduct.mk K L (G.V p) 1)) <| by
            cases p with
            | zero => simp [yImageSubmodule]
            | succ p' =>
              rintro _ ⟨v, rfl⟩
              rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
                Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              exact ⟨c ⊗ₜ[K] v, by simp [TensorProduct.smul_tmul']⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [add_smul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [mul_smul] }

@[simp] lemma quotBaseChangeMap_tmul_mk (L : Type u) [Field L] [Algebra K L]
    (y : G.U) (p : ℕ) (c : L) (v : G.V p) :
    G.quotBaseChangeMap L y p (c ⊗ₜ[K] Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (c ⊗ₜ[K] v) := by
  simp [quotBaseChangeMap, TensorProduct.smul_tmul']
end Constructions

section RatFuncIter
variable (K : Type u) [Field K]
private noncomputable def mvRatFuncIterToL (α β : Type*) :
    MvPolynomial (α ⊕ β) K →ₐ[K] FractionRing (MvPolynomial α (FractionRing (MvPolynomial β K))) :=
  (IsScalarTower.toAlgHom K (MvPolynomial α (FractionRing (MvPolynomial β K))) _).comp <|
    (MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K (MvPolynomial β K) _)).comp
      (MvPolynomial.sumAlgEquiv K α β).toAlgHom

private noncomputable def mvRatFuncIterHom (α β : Type*) :
    FractionRing (MvPolynomial (α ⊕ β) K) →ₐ[K]
      FractionRing (MvPolynomial α (FractionRing (MvPolynomial β K))) :=
  IsFractionRing.liftAlgHom (g := mvRatFuncIterToL K α β) fun _ _ h ↦
    (MvPolynomial.sumAlgEquiv K α β).injective <|
    MvPolynomial.map_injective (algebraMap (MvPolynomial β K) (FractionRing (MvPolynomial β K)))
      (IsFractionRing.injective _ _) <|
        IsFractionRing.injective (MvPolynomial α (FractionRing (MvPolynomial β K)))
          (FractionRing (MvPolynomial α (FractionRing (MvPolynomial β K)))) h

private lemma mvRatFuncIterHom_algebraMap (α β : Type*) (p : MvPolynomial (α ⊕ β) K) :
    mvRatFuncIterHom K α β (algebraMap _ _ p) = mvRatFuncIterToL K α β p := by
  unfold mvRatFuncIterHom
  exact IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (α ⊕ β) K)) _ p

noncomputable def mvRatFuncIterEquiv (α β : Type*) :
    FractionRing (MvPolynomial α (FractionRing (MvPolynomial β K))) ≃ₐ[K]
      FractionRing (MvPolynomial (α ⊕ β) K) := by
  let Rβ := MvPolynomial β K; let Kβ := FractionRing Rβ
  let RαKβ := MvPolynomial α Kβ; let L := FractionRing RαKβ
  let Rsum := MvPolynomial (α ⊕ β) K; let Fsum := FractionRing Rsum
  let ψ : Fsum →ₐ[K] L := mvRatFuncIterHom K α β
  have hψ_surj : Function.Surjective ψ := by
    let S : IntermediateField K L := ψ.fieldRange
    have hmem_Kβ : ∀ q : Kβ, algebraMap RαKβ L (MvPolynomial.C q) ∈ S := fun q ↦ by
      obtain ⟨p, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Rβ) q
      have hp : ∀ r : Rβ, algebraMap Kβ L (algebraMap Rβ Kβ r) ∈ S := fun r ↦
        ⟨algebraMap Rsum Fsum ((MvPolynomial.sumAlgEquiv K α β).symm (MvPolynomial.C r)), by
          change mvRatFuncIterHom K α β (algebraMap Rsum Fsum _) = _
          rw [mvRatFuncIterHom_algebraMap]
          simp only [mvRatFuncIterToL, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            AlgEquiv.apply_symm_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C,
            IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_apply Kβ RαKβ L]; rfl⟩
      change algebraMap Kβ L (algebraMap Rβ Kβ p / algebraMap Rβ Kβ s) ∈ S
      rw [map_div₀]; exact S.div_mem (hp p) (hp s)
    have hmem_poly : ∀ P : RαKβ, algebraMap RαKβ L P ∈ S := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C q => exact hmem_Kβ q
      | add _ _ hp hq => rw [map_add]; exact S.add_mem hp hq
      | mul_X _ a hp =>
        rw [map_mul]
        refine S.mul_mem hp ⟨algebraMap Rsum Fsum (MvPolynomial.X (Sum.inl a)), ?_⟩
        change mvRatFuncIterHom K α β (algebraMap Rsum Fsum _) = _
        rw [mvRatFuncIterHom_algebraMap]
        simp only [mvRatFuncIterToL, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
          IsScalarTower.coe_toAlgHom']; rfl
    intro z; obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := RαKβ) z
    exact S.div_mem (hmem_poly P) (hmem_poly Q)
  exact (AlgEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩).symm

lemma mvRatFuncIterEquiv_X_inl (α β : Type*) (a : α) :
    mvRatFuncIterEquiv K α β (algebraMap (MvPolynomial α (FractionRing (MvPolynomial β K)))
      (FractionRing (MvPolynomial α (FractionRing (MvPolynomial β K)))) (MvPolynomial.X a)) =
      algebraMap (MvPolynomial (α ⊕ β) K) (FractionRing (MvPolynomial (α ⊕ β) K))
        (MvPolynomial.X (Sum.inl a)) := by
  unfold mvRatFuncIterEquiv; rw [AlgEquiv.symm_apply_eq]
  change _ = mvRatFuncIterHom K α β (algebraMap _ _ (MvPolynomial.X (Sum.inl a)))
  rw [mvRatFuncIterHom_algebraMap]; simp [mvRatFuncIterToL]

lemma mvRatFuncIterEquiv_C_X_inr (α β : Type*) (b : β) :
    mvRatFuncIterEquiv K α β (algebraMap (MvPolynomial α (FractionRing (MvPolynomial β K)))
      (FractionRing (MvPolynomial α (FractionRing (MvPolynomial β K))))
      (MvPolynomial.C (algebraMap (MvPolynomial β K) (FractionRing (MvPolynomial β K))
        (MvPolynomial.X b)))) =
      algebraMap (MvPolynomial (α ⊕ β) K) (FractionRing (MvPolynomial (α ⊕ β) K))
        (MvPolynomial.X (Sum.inr b)) := by
  unfold mvRatFuncIterEquiv; rw [AlgEquiv.symm_apply_eq]
  change _ = mvRatFuncIterHom K α β (algebraMap _ _ (MvPolynomial.X (Sum.inr b)))
  rw [mvRatFuncIterHom_algebraMap]; simp [mvRatFuncIterToL]

noncomputable def mvRatFuncReindexEquiv {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) :
    FractionRing (MvPolynomial σ₁ K) ≃ₐ[K] FractionRing (MvPolynomial σ₂ K) :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K e)

@[simp] lemma mvRatFuncReindexEquiv_X {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) (s : σ₁) :
    mvRatFuncReindexEquiv K e
      (algebraMap (MvPolynomial σ₁ K) (FractionRing (MvPolynomial σ₁ K)) (MvPolynomial.X s)) =
    algebraMap (MvPolynomial σ₂ K) (FractionRing (MvPolynomial σ₂ K)) (MvPolynomial.X (e s)) := by
  simp [mvRatFuncReindexEquiv]

abbrev GenericField (d n : ℕ) : Type u := FractionRing (MvPolynomial (ULift.{u} (Fin d × Fin n)) K)

abbrev RowField (n : ℕ) : Type u := FractionRing (MvPolynomial (ULift.{u} (Fin n)) K)
end RatFuncIter
noncomputable def genericForm {K : Type u} [Field K] {n : ℕ} (G : StandardGradedGen K n)
    (d : ℕ) (i : Fin d) : (G.baseChange (GenericField K d n)).U :=
  ∑ j : Fin n, (algebraMap (MvPolynomial (ULift.{u} (Fin d × Fin n)) K) (GenericField K d n)
    (MvPolynomial.X (ULift.up (i, j)))) ⊗ₜ[K] G.x j

noncomputable def rowForm {K : Type u} [Field K] {n : ℕ} (G : StandardGradedGen K n) :
    (G.baseChange (RowField K n)).U :=
  ∑ j : Fin n, (algebraMap (MvPolynomial (ULift.{u} (Fin n)) K) (RowField K n)
    (MvPolynomial.X (ULift.up j))) ⊗ₜ[K] G.x j

section GenericForms
private lemma baseChange_repr_algMap_tmul {K R L : Type u} [Field K] [CommRing R] [Field L]
    [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L] {M : Type u} [AddCommGroup M]
    [Module K M] {ι : Type*} (b : Module.Basis ι K M) (p : R) (v : M) (r : ι) :
    (b.baseChange L).repr (algebraMap R L p ⊗ₜ[K] v) r = algebraMap R L (b.repr v r • p) := by
  rw [show algebraMap R L p ⊗ₜ[K] v = algebraMap R L p • ((1 : L) ⊗ₜ[K] v) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, smul_apply, smul_eq_mul, Module.Basis.baseChange_repr_tmul L b 1 v r,
    Algebra.smul_def, mul_one, Algebra.smul_def, map_mul,
    IsScalarTower.algebraMap_apply K R L, mul_comm]

private lemma linearIndependent_of_repr_det_ne_zero {F : Type u} [Field F] {M : Type u}
    [AddCommGroup M] [Module F M] {m : ℕ} (b : Module.Basis (Fin m) F M) (w : Fin m → M)
    (A : Matrix (Fin m) (Fin m) F) (hdet : A.det ≠ 0) (hrepr : ∀ r k, b.repr (w k) r = A r k) :
    LinearIndependent F w := by
  have hdet' : A.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hw_eq : w = fun k ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm (A.transpose.row k)) := by
    ext k; apply b.repr.injective; ext r; rw [LinearEquiv.apply_symm_apply, hrepr]; rfl
  rw [hw_eq]
  exact ((Matrix.linearIndependent_rows_of_det_ne_zero hdet').map'
    (Finsupp.linearEquivFunOnFinite F F (Fin m)).symm.toLinearMap
    (LinearEquiv.ker _)).map' b.repr.symm.toLinearMap (LinearEquiv.ker _)

private theorem genericForm_span_eq_top_one {K : Type u} [Field K] {n : ℕ}
    (G : StandardGradedGen K n) (d : ℕ) (hm_le : Module.finrank K (G.V 1) ≤ d) :
    (⨆ i : Fin d,
        LinearMap.range ((G.baseChange (GenericField K d n)).act 0 (G.genericForm d i))) =
      (⊤ : Submodule (GenericField K d n) ((G.baseChange (GenericField K d n)).V 1)) := by
  let L := GenericField K d n
  by_cases hV0 : Module.finrank K (G.V 0) = 0
  · have : Subsingleton (G.V 0) := (Module.finrank_zero_iff (R := K)).mp hV0
    have htop1 : (⊤ : Submodule K (G.V 1)) = ⊥ := by
      rw [← G.span_succ 0, iSup_eq_bot]; intro j; rw [LinearMap.range_eq_bot]
      exact LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
    have : Subsingleton (G.V 1) := ⟨fun a b ↦ by
      have ha : a ∈ (⊥ : Submodule K (G.V 1)) := htop1 ▸ Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule K (G.V 1)) := htop1 ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at ha hb; rw [ha, hb]⟩
    have : Subsingleton ((G.baseChange L).V 1) := (Module.finrank_zero_iff (R := L)).mp
      (by rw [G.finrank_baseChange_V, Module.finrank_zero_of_subsingleton])
    exact Subsingleton.elim _ _
  · have hV0_eq : Module.finrank K (G.V 0) = 1 :=
      le_antisymm G.finrank_zero_le_one (Nat.pos_of_ne_zero hV0)
    have : Nontrivial (G.V 0) := Module.nontrivial_of_finrank_eq_succ hV0_eq
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : G.V 0)
    have hspan0 : Submodule.span K ({e₀} : Set (G.V 0)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hV0_eq, finrank_span_singleton he₀])
    have hspan1 : Submodule.span K (Set.range fun j : Fin n ↦ G.act 0 (G.x j) e₀) = ⊤ := by
      rw [eq_top_iff, ← G.span_succ 0, iSup_le_iff]; rintro j _ ⟨v, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan0 ▸ Submodule.mem_top : v ∈ _)
      rw [map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨κ, f, hf_inj, hf_span, hf_li⟩ :=
      exists_linearIndependent' K (fun j : Fin n ↦ G.act 0 (G.x j) e₀)
    have : Finite κ := Finite.of_injective f hf_inj; let _ : Fintype κ := Fintype.ofFinite κ
    set m := Module.finrank K (G.V 1)
    have hcard : Fintype.card κ = m := by
      have h := linearIndependent_iff_card_eq_finrank_span.mp hf_li
      rwa [Set.finrank, hf_span, hspan1, finrank_top] at h
    let eqv : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    let g : Fin m ↪ Fin n := eqv.toEmbedding.trans ⟨f, hf_inj⟩
    have hb_span : ⊤ ≤ Submodule.span K (Set.range fun k : Fin m ↦ G.act 0 (G.x (g k)) e₀) := by
      have hrange : (Set.range fun k : Fin m ↦ G.act 0 (G.x (g k)) e₀) =
          Set.range ((fun j : Fin n ↦ G.act 0 (G.x j) e₀) ∘ f) := Set.ext fun w ↦
        ⟨fun ⟨k, hk⟩ ↦ ⟨eqv k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨eqv.symm k, by simpa [g] using hk⟩⟩
      rw [hrange, hf_span, hspan1]
    let b : Module.Basis (Fin m) K (G.V 1) := Module.Basis.mk (hf_li.comp eqv eqv.injective) hb_span
    let bL := b.baseChange L; let Rpoly := MvPolynomial (ULift.{u} (Fin d × Fin n)) K
    let w : Fin m → (G.baseChange L).V 1 := fun k ↦
      (G.baseChange L).act 0 (G.genericForm d (Fin.castLE hm_le k)) ((1 : L) ⊗ₜ[K] e₀)
    let Mpoly : Matrix (Fin m) (Fin m) Rpoly := fun r k ↦
      ∑ j : Fin n, b.repr (G.act 0 (G.x j) e₀) r • MvPolynomial.X (ULift.up (Fin.castLE hm_le k, j))
    have hrepr : ∀ r k : Fin m, bL.repr (w k) r = algebraMap Rpoly L (Mpoly r k) := fun r k ↦ by
      have hwk : w k = ∑ j : Fin n,
          (algebraMap Rpoly L (MvPolynomial.X (ULift.up (Fin.castLE hm_le k, j)))) ⊗ₜ[K]
            (G.act 0 (G.x j) e₀) := by
        simp only [w, genericForm, map_sum, LinearMap.sum_apply, baseChange,
          bilinearBaseChange_tmul, mul_one]; rfl
      change bL.coord r (w k) = algebraMap Rpoly L (Mpoly r k)
      rw [hwk, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ baseChange_repr_algMap_tmul b _ _ r
    let σ : ULift.{u} (Fin d × Fin n) → K := fun p ↦
      if hlt : p.down.1.val < m then if p.down.2 = g ⟨p.down.1.val, hlt⟩ then 1 else 0 else 0
    have heval_M : Mpoly.map (MvPolynomial.eval σ) = 1 := by
      ext r k
      have hsum : (MvPolynomial.eval σ) (Mpoly r k) = b.repr (b k) r := by
        have hterm : ∀ j : Fin n, MvPolynomial.eval σ
            ((b.repr (G.act 0 (G.x j) e₀) r •
              (MvPolynomial.X (ULift.up (Fin.castLE hm_le k, j)) : Rpoly))) =
            b.repr (G.act 0 (G.x j) e₀) r * σ (ULift.up (Fin.castLE hm_le k, j)) := fun j ↦ by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        dsimp only [Mpoly]; rw [map_sum]; simp_rw [hterm]; rw [Finset.sum_eq_single (g k)]
        · rw [show σ (ULift.up (Fin.castLE hm_le k, g k)) = 1 by simp [σ, k.isLt], mul_one]
          exact congrArg (fun x ↦ b.repr x r)
            (Module.Basis.mk_apply (hf_li.comp eqv eqv.injective) hb_span k).symm
        · intro j _ hj; simp [σ, k.isLt, hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      change (MvPolynomial.eval σ) (Mpoly r k) = (1 : Matrix (Fin m) (Fin m) K) r k
      rw [hsum, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    have hdet_L : (Mpoly.map (algebraMap Rpoly L)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      refine (map_ne_zero_iff _ (IsFractionRing.injective Rpoly L)).mpr fun h0 ↦
        (one_ne_zero : (1 : K) ≠ 0) ?_
      rw [← Matrix.det_one (n := Fin m) (R := K), ← heval_M, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, h0, map_zero]
    have hli_w : LinearIndependent L w :=
      linearIndependent_of_repr_det_ne_zero bL w (Mpoly.map (algebraMap Rpoly L)) hdet_L hrepr
    have hspan_w : Submodule.span L (Set.range w) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli_w, Fintype.card_fin, G.finrank_baseChange_V])
    rw [eq_top_iff, ← hspan_w, Submodule.span_le]
    rintro _ ⟨k, rfl⟩; exact Submodule.mem_iSup_of_mem (Fin.castLE hm_le k) ⟨(1 : L) ⊗ₜ[K] e₀, rfl⟩

private lemma eq_top_of_rowForm_range_le {L : Type u} [Field L] {n : ℕ}
    (H : StandardGradedGen L n) (p : ℕ) (W : Submodule L (H.V (p + 1)))
    (hW : ∀ v : H.V p, (H.baseChange (RowField L n)).act p H.rowForm ((1 : RowField L n) ⊗ₜ[L] v) ∈
      Submodule.span (RowField L n)
        ((fun w : H.V (p + 1) ↦ (1 : RowField L n) ⊗ₜ[L] w) '' (W : Set (H.V (p + 1))))) :
    W = ⊤ := by
  rw [eq_top_iff, ← H.span_succ p, iSup_le_iff]; rintro j _ ⟨v, rfl⟩; by_contra hnot
  let π : H.V (p + 1) →ₗ[L] H.V (p + 1) ⧸ W := Submodule.mkQ W
  have hne : π (H.act p (H.x j) v) ≠ 0 := fun h0 ↦ hnot ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let b := Module.Basis.ofVectorSpace L (H.V (p + 1) ⧸ W)
  obtain ⟨ι, hι⟩ : ∃ ι, b.repr (π (H.act p (H.x j) v)) ι ≠ 0 := by
    by_contra! hall; exact hne (b.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm))
  let φ : H.V (p + 1) →ₗ[L] L := (b.coord ι).comp π
  have hφW : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
    change b.repr (Submodule.Quotient.mk w) ι = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero, zero_apply]
  let Rrow := MvPolynomial (ULift.{u} (Fin n)) L; let F := RowField L n
  let φF : (H.baseChange F).V (p + 1) →ₗ[F] F :=
    (TensorProduct.AlgebraTensorModule.rid L F F).toLinearMap ∘ₗ φ.baseChange F
  have hφF_tmul : ∀ (c : F) (w : H.V (p + 1)), φF (c ⊗ₜ[L] w) = c * algebraMap L F (φ w) :=
    fun _ _ ↦ by simp [φF, Algebra.smul_def, mul_comm]
  have hzeroF : φF ((H.baseChange F).act p H.rowForm ((1 : F) ⊗ₜ[L] v)) = 0 := by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) (hW v)
    rintro _ ⟨w, hw, rfl⟩; rw [hφF_tmul, hφW w hw, map_zero, mul_zero]
  let P : Rrow := ∑ k : Fin n, MvPolynomial.X (ULift.up k) * MvPolynomial.C (φ (H.act p (H.x k) v))
  have hP0 : P = 0 := IsFractionRing.injective Rrow F <| by
    rw [map_zero, ← hzeroF]; simp only [P, rowForm, map_sum, LinearMap.sum_apply, baseChange,
      bilinearBaseChange_tmul, mul_one, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hφF_tmul, IsScalarTower.algebraMap_apply L Rrow F]; rfl
  let δ : ULift.{u} (Fin n) → L := fun k ↦ if k = ULift.up j then 1 else 0
  have heval := congrArg (MvPolynomial.eval δ) hP0
  simp only [P, map_zero, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at heval
  rw [Finset.sum_eq_single j] at heval
  · simp only [δ, ↓reduceIte, one_mul, φ, LinearMap.comp_apply, Module.Basis.coord_apply] at heval
    exact hι heval
  · intro k _ hkj; simp [δ, show ULift.up.{u} k ≠ ULift.up.{u} j from fun h ↦ hkj (ULift.up.inj h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma quotBaseChangeMap_act {K : Type u} [Field K] {n : ℕ}
    (G : StandardGradedGen K n) (L : Type u) [Field L] [Algebra K L] (y : G.U) (p : ℕ)
    (u : (G.baseChange L).U) (q : ((G.quotByForm y).baseChange L).V p) :
    G.quotBaseChangeMap L y (p + 1) (((G.quotByForm y).baseChange L).act p u q) =
      ((G.baseChange L).quotByForm ((1 : L) ⊗ₜ[K] y)).act p u (G.quotBaseChangeMap L y p q) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn q (fun _ q₂ ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change G.quotBaseChangeMap L y (p + 1) (_ ⊗ₜ[K] Submodule.Quotient.mk (G.act p _ v)) =
        ((G.baseChange L).quotByForm ((1 : L) ⊗ₜ[K] y)).act p (_ ⊗ₜ[K] _)
          (G.quotBaseChangeMap L y p (_ ⊗ₜ[K] Submodule.Quotient.mk v))
      rw [G.quotBaseChangeMap_tmul_mk, G.quotBaseChangeMap_tmul_mk]; rfl)
    (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]))
    (fun _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])

private lemma colonQuotBaseChangeEquiv_act {K : Type u} [Field K] {n : ℕ}
    (G : StandardGradedGen K n) (L : Type u) [Field L] [Algebra K L] (y : G.U) (p : ℕ)
    (u : (G.baseChange L).U) (q : ((G.colonQuotByForm y).baseChange L).V p) :
    G.colonQuotBaseChangeEquiv L y (p + 1) (((G.colonQuotByForm y).baseChange L).act p u q) =
      ((G.baseChange L).colonQuotByForm ((1 : L) ⊗ₜ[K] y)).act p u
        (G.colonQuotBaseChangeEquiv L y p q) :=
  TensorProduct.inductionOn u (fun _ _ ↦ TensorProduct.inductionOn q (fun _ q₂ ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change G.colonQuotBaseChangeEquiv L y (p + 1) (_ ⊗ₜ[K] Submodule.Quotient.mk (G.act p _ v)) =
        ((G.baseChange L).colonQuotByForm ((1 : L) ⊗ₜ[K] y)).act p (_ ⊗ₜ[K] _)
          (G.colonQuotBaseChangeEquiv L y p (_ ⊗ₜ[K] Submodule.Quotient.mk v))
      rw [G.colonQuotBaseChangeEquiv_tmul_mk, G.colonQuotBaseChangeEquiv_tmul_mk]; rfl)
    (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]))
    (fun _ _ ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
section TowerMap
variable {K L₁ L₂ L₃ : Type u} [Field K] [Field L₁] [Field L₂] [Field L₃]
  [Algebra K L₁] [Algebra K L₂] [Algebra L₁ L₂] [IsScalarTower K L₁ L₂] [Algebra K L₃]
private noncomputable def towerMap (e : L₂ ≃ₐ[K] L₃) {M : Type u} [AddCommGroup M] [Module K M] :
    (L₂ ⊗[L₁] (L₁ ⊗[K] M)) →ₗ[K] (L₃ ⊗[K] M) :=
  (mapBaseChange e).comp ((baseChangeTowerEquiv L₁ L₂).toLinearMap.restrictScalars K)

private lemma towerMap_tmul (e : L₂ ≃ₐ[K] L₃) {M : Type u} [AddCommGroup M] [Module K M]
    (c₂ : L₂) (c₁ : L₁) (m : M) : towerMap e (c₂ ⊗ₜ[L₁] (c₁ ⊗ₜ[K] m)) = e (c₁ • c₂) ⊗ₜ[K] m := rfl

private lemma towerMap_surjective (e : L₂ ≃ₐ[K] L₃) {M : Type u} [AddCommGroup M] [Module K M] :
    Function.Surjective (towerMap (L₁ := L₁) e (M := M)) :=
  (mapBaseChange_surjective e).comp (baseChangeTowerEquiv L₁ L₂).surjective

private lemma towerMap_act {n : ℕ} (G : StandardGradedGen K n) (e : L₂ ≃ₐ[K] L₃) (p : ℕ)
    (u : ((G.baseChange L₁).baseChange L₂).U) (v : ((G.baseChange L₁).baseChange L₂).V p) :
    towerMap e (((G.baseChange L₁).baseChange L₂).act p u v) =
      (G.baseChange L₃).act p (towerMap e u) (towerMap e v) := by
  change mapBaseChange e
      (baseChangeTowerEquiv L₁ L₂ (((G.baseChange L₁).baseChange L₂).act p u v)) = _
  rw [G.baseChangeTowerEquiv_act L₁ L₂ p u v, G.mapBaseChange_act e p]; rfl

private lemma genericForm_step_caseA_aux {n : ℕ} (G : StandardGradedGen K n) (e : L₂ ≃ₐ[K] L₃)
    (d' p' : ℕ) (y : (G.baseChange L₁).U) (z : Fin d' → ((G.baseChange L₁).baseChange L₂).U)
    (w : Fin (d' + 1) → (G.baseChange L₃).U)
    (hz : ∀ i : Fin d', towerMap e (z i) = w i.castSucc)
    (hy : towerMap e ((1 : L₂) ⊗ₜ[L₁] y) = w (Fin.last d'))
    (hIH : (⨆ i : Fin d', LinearMap.range
        ((((G.baseChange L₁).quotByForm y).baseChange L₂).act (p' + 1) (z i))) = ⊤) :
    (⨆ i : Fin (d' + 1), LinearMap.range ((G.baseChange L₃).act (p' + 1) (w i))) = ⊤ := by
  let G₁ := G.baseChange L₁
  have hM : (⨆ i : Fin d', LinearMap.range ((G₁.baseChange L₂).act (p' + 1) (z i))) ⊔
      LinearMap.range ((G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hq_surj : Function.Surjective (G₁.quotBaseChangeMap L₂ y (p' + 2)) := fun q ↦ by
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact TensorProduct.inductionOn t (fun c u ↦ ⟨c ⊗ₜ[L₁] Submodule.Quotient.mk u,
        G₁.quotBaseChangeMap_tmul_mk L₂ y (p' + 2) c u⟩)
        (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb, Submodule.Quotient.mk_add]⟩)
    obtain ⟨q₀, hq₀⟩ := hq_surj (Submodule.Quotient.mk v)
    obtain ⟨v', hv', hvv'⟩ : ∃ v' ∈ (⨆ i : Fin d',
        LinearMap.range ((G₁.baseChange L₂).act (p' + 1) (z i))),
        Submodule.Quotient.mk v' = G₁.quotBaseChangeMap L₂ y (p' + 2) q₀ := by
      refine Submodule.iSup_induction _ (motive := fun q₀ ↦
        ∃ v' ∈ _, Submodule.Quotient.mk v' = G₁.quotBaseChangeMap L₂ y (p' + 2) q₀)
        (hIH.symm ▸ Submodule.mem_top) ?_ ⟨0, zero_mem _, by simp⟩
        (fun _ _ ⟨v₁, hv₁, h1⟩ ⟨v₂, hv₂, h2⟩ ↦
          ⟨v₁ + v₂, add_mem hv₁ hv₂, by rw [map_add, ← h1, ← h2, Submodule.Quotient.mk_add]⟩)
      rintro i _ ⟨q₁, rfl⟩
      obtain ⟨v₁, hv₁⟩ := Submodule.Quotient.mk_surjective _ (G₁.quotBaseChangeMap L₂ y (p' + 1) q₁)
      exact ⟨(G₁.baseChange L₂).act (p' + 1) (z i) v₁, Submodule.mem_iSup_of_mem i ⟨v₁, rfl⟩,
        by rw [G₁.quotBaseChangeMap_act L₂ y (p' + 1) (z i) q₁, ← hv₁]; rfl⟩
    have hsub : v - v' ∈ LinearMap.range ((G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y)) :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change (Submodule.Quotient.mk (v - v') :
          ((G₁.baseChange L₂).quotByForm ((1 : L₂) ⊗ₜ[L₁] y)).V (p' + 2)) = 0
        rw [Submodule.Quotient.mk_sub, hvv', hq₀, sub_self])
    rw [show v = v' + (v - v') by abel]; exact Submodule.add_mem_sup hv' hsub
  rw [eq_top_iff]; intro t _
  obtain ⟨t₂, rfl⟩ := towerMap_surjective (L₁ := L₁) e (M := G.V (p' + 2)) t
  obtain ⟨u₁, hu₁, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hM.symm ▸ Submodule.mem_top : t₂ ∈ _)
  rw [map_add]
  refine add_mem ?_ (by rw [towerMap_act G e (p' + 1), hy]
                        exact Submodule.mem_iSup_of_mem (Fin.last d') ⟨towerMap e v, rfl⟩)
  refine Submodule.iSup_induction _ (motive := fun u ↦ towerMap e u ∈ _) hu₁ ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
  rintro i _ ⟨v, rfl⟩; rw [towerMap_act G e (p' + 1), hz]
  exact Submodule.mem_iSup_of_mem i.castSucc ⟨towerMap e v, rfl⟩
end TowerMap
private lemma genericForm_step_caseA {K : Type u} [Field K] {n : ℕ}
    (G : StandardGradedGen K n) (d' p' : ℕ)
    (hIH : (⨆ i : Fin d', LinearMap.range
        ((((G.baseChange (RowField K n)).quotByForm G.rowForm).baseChange
          (GenericField (RowField K n) d' n)).act (p' + 1)
          (((G.baseChange (RowField K n)).quotByForm G.rowForm).genericForm d' i))) = ⊤) :
    (⨆ i : Fin (d' + 1), LinearMap.range
        ((G.baseChange (GenericField K (d' + 1) n)).act (p' + 1) (G.genericForm (d' + 1) i))) =
      ⊤ := by
  let K₁ := RowField K n; let G₁ := G.baseChange K₁; let L₂ := GenericField K₁ d' n
  let equivA : ULift.{u} (Fin d' × Fin n) ⊕ ULift.{u} (Fin n) ≃
      ULift.{u} (Fin (d' + 1) × Fin n) :=
    { toFun := Sum.elim (fun p ↦ ULift.up (p.down.1.castSucc, p.down.2))
        (fun j ↦ ULift.up (Fin.last d', j.down))
      invFun := fun p ↦ if hlt : p.down.1.val < d' then
        Sum.inl (ULift.up (⟨p.down.1.val, hlt⟩, p.down.2)) else Sum.inr (ULift.up p.down.2)
      left_inv := fun s ↦ by cases s with | inl p => simp [p.down.1.isLt] | inr j => simp
      right_inv := fun p ↦ by
        dsimp only; split_ifs with hlt
        · ext <;> simp
        · have hlast : p.down.1 = Fin.last d' := by ext; simp [Fin.last]; omega
          ext <;> simp [hlast] }
  let eA : L₂ ≃ₐ[K] GenericField K (d' + 1) n :=
    (mvRatFuncIterEquiv K (ULift.{u} (Fin d' × Fin n)) (ULift.{u} (Fin n))).trans
      (mvRatFuncReindexEquiv K equivA)
  refine genericForm_step_caseA_aux G eA d' p' G.rowForm (G₁.genericForm d')
    (G.genericForm (d' + 1)) ?_ ?_ hIH
  · intro i; simp only [genericForm, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change towerMap eA (_ ⊗ₜ[K₁] ((1 : K₁) ⊗ₜ[K] G.x j)) = _; rw [towerMap_tmul, one_smul]
    change (mvRatFuncReindexEquiv K equivA (mvRatFuncIterEquiv K _ _
      (algebraMap (MvPolynomial (ULift.{u} (Fin d' × Fin n)) K₁) L₂
        (MvPolynomial.X (ULift.up (i, j)))))) ⊗ₜ[K] G.x j = _
    rw [mvRatFuncIterEquiv_X_inl, mvRatFuncReindexEquiv_X]; rfl
  · simp only [rowForm, TensorProduct.tmul_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [towerMap_tmul, Algebra.smul_def, mul_one]
    change (mvRatFuncReindexEquiv K equivA (mvRatFuncIterEquiv K _ _
      (algebraMap (MvPolynomial (ULift.{u} (Fin d' × Fin n)) K₁) L₂
        (MvPolynomial.C (algebraMap (MvPolynomial (ULift.{u} (Fin n)) K) K₁
          (MvPolynomial.X (ULift.up j))))))) ⊗ₜ[K] G.x j = _
    rw [mvRatFuncIterEquiv_C_X_inr, mvRatFuncReindexEquiv_X]; rfl

private lemma genericForm_step_caseB_aux {K L₁ L₂ L F : Type u} [Field K] [Field L₁] [Field L₂]
    [Field L] [Field F] [Algebra K L₁] [Algebra K L₂] [Algebra L₁ L₂] [IsScalarTower K L₁ L₂]
    [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    {n : ℕ} (G : StandardGradedGen K n) (e : L₂ ≃ₐ[K] F) (d' p' : ℕ)
    (y : (G.baseChange L₁).U) (z : Fin (d' + 1) → ((G.baseChange L₁).baseChange L₂).U)
    (w : Fin (d' + 1) → (G.baseChange L).U) (rf : ((G.baseChange L).baseChange F).U)
    (hz : ∀ i : Fin (d' + 1), towerMap e (z i) = baseChangeTowerEquiv L F ((1 : F) ⊗ₜ[L] w i))
    (hy : towerMap e ((1 : L₂) ⊗ₜ[L₁] y) = baseChangeTowerEquiv L F rf)
    (hIH : (⨆ i : Fin (d' + 1), LinearMap.range
        ((((G.baseChange L₁).colonQuotByForm y).baseChange L₂).act p' (z i))) = ⊤)
    (v₀ : (G.baseChange L).V (p' + 1)) :
    ((G.baseChange L).baseChange F).act (p' + 1) rf ((1 : F) ⊗ₜ[L] v₀) ∈
      Submodule.span F ((fun t ↦ (1 : F) ⊗ₜ[L] t) ''
        ((⨆ i : Fin (d' + 1), LinearMap.range ((G.baseChange L).act (p' + 1) (w i)) :
          Submodule L ((G.baseChange L).V (p' + 2))) : Set ((G.baseChange L).V (p' + 2)))) := by
  let G₁ := G.baseChange L₁
  have hy_le : ∀ v : (G₁.baseChange L₂).V (p' + 1),
      (G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y) v ∈
        ⨆ i : Fin (d' + 1), LinearMap.range ((G₁.baseChange L₂).act (p' + 1) (z i)) := by
    intro v
    let q₀ := (G₁.colonQuotBaseChangeEquiv L₂ y (p' + 1)).symm (Submodule.Quotient.mk v)
    obtain ⟨v', hv', hvv'⟩ : ∃ v' ∈ (⨆ i : Fin (d' + 1),
        LinearMap.range ((G₁.baseChange L₂).act p' (z i))),
        Submodule.Quotient.mk v' = G₁.colonQuotBaseChangeEquiv L₂ y (p' + 1) q₀ := by
      refine Submodule.iSup_induction _ (motive := fun q₀ ↦
        ∃ v' ∈ _, Submodule.Quotient.mk v' = G₁.colonQuotBaseChangeEquiv L₂ y (p' + 1) q₀)
        (hIH.symm ▸ Submodule.mem_top) ?_ ⟨0, zero_mem _, by simp⟩
        (fun _ _ ⟨v₁, hv₁, h1⟩ ⟨v₂, hv₂, h2⟩ ↦
          ⟨v₁ + v₂, add_mem hv₁ hv₂, by rw [map_add, ← h1, ← h2, Submodule.Quotient.mk_add]⟩)
      rintro i _ ⟨q₁, rfl⟩
      obtain ⟨v₁, hv₁⟩ := Submodule.Quotient.mk_surjective _
        (G₁.colonQuotBaseChangeEquiv L₂ y p' q₁)
      exact ⟨(G₁.baseChange L₂).act p' (z i) v₁, Submodule.mem_iSup_of_mem i ⟨v₁, rfl⟩,
        by rw [G₁.colonQuotBaseChangeEquiv_act L₂ y p' (z i) q₁, ← hv₁]; rfl⟩
    have hker : v - v' ∈ LinearMap.ker ((G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y)) :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change (Submodule.Quotient.mk (v - v') :
          ((G₁.baseChange L₂).colonQuotByForm ((1 : L₂) ⊗ₜ[L₁] y)).V (p' + 1)) = 0
        rw [Submodule.Quotient.mk_sub, hvv', LinearEquiv.apply_symm_apply, sub_self])
    rw [sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp hker :
      (G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y) v -
        (G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y) v' = 0)]
    refine Submodule.iSup_induction _ (motive := fun u ↦
      (G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y) u ∈ _) hv' ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    rintro i _ ⟨u, rfl⟩; rw [(G₁.baseChange L₂).act_comm]
    exact Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := towerMap_surjective (L₁ := L₁) e (M := G.V (p' + 1))
    (baseChangeTowerEquiv L F ((1 : F) ⊗ₜ[L] v₀))
  have hact_eq : ((G.baseChange L).baseChange F).act (p' + 1) rf ((1 : F) ⊗ₜ[L] v₀) =
      (baseChangeTowerEquiv L F).symm
        (towerMap e ((G₁.baseChange L₂).act (p' + 1) ((1 : L₂) ⊗ₜ[L₁] y) v)) := by
    apply (baseChangeTowerEquiv L F).injective
    rw [LinearEquiv.apply_symm_apply, towerMap_act G e (p' + 1),
      G.baseChangeTowerEquiv_act L F (p' + 1), hy, hv]
  rw [hact_eq]
  refine Submodule.iSup_induction _ (motive := fun u ↦
    (baseChangeTowerEquiv L F).symm (towerMap e u) ∈ _)
    (hy_le v) ?_ (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add]; exact add_mem ha hb)
  rintro i _ ⟨u, rfl⟩
  have hstep : (baseChangeTowerEquiv L F).symm
      (towerMap e ((G₁.baseChange L₂).act (p' + 1) (z i) u)) =
      ((G.baseChange L).baseChange F).act (p' + 1) ((1 : F) ⊗ₜ[L] w i)
        ((baseChangeTowerEquiv L F).symm (towerMap e u)) := by
    apply (baseChangeTowerEquiv L F).injective
    rw [LinearEquiv.apply_symm_apply, towerMap_act G e (p' + 1),
      G.baseChangeTowerEquiv_act L F (p' + 1), hz, LinearEquiv.apply_symm_apply]
  rw [hstep]; generalize (baseChangeTowerEquiv L F).symm (towerMap e u) = t
  refine TensorProduct.inductionOn t (fun c x ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
  simp only [baseChange, bilinearBaseChange_tmul, one_mul]
  rw [show c ⊗ₜ[L] ((G.baseChange L).act (p' + 1) (w i) x) =
      c • ((1 : F) ⊗ₜ[L] ((G.baseChange L).act (p' + 1) (w i) x)) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ c
    (Submodule.subset_span ⟨_, Submodule.mem_iSup_of_mem i ⟨x, rfl⟩, rfl⟩)

private lemma genericForm_step_caseB {K : Type u} [Field K] {n : ℕ}
    (G : StandardGradedGen K n) (d' p' : ℕ)
    (hIH : (⨆ i : Fin (d' + 1), LinearMap.range
        ((((G.baseChange (RowField K n)).colonQuotByForm G.rowForm).baseChange
          (GenericField (RowField K n) (d' + 1) n)).act p'
          (((G.baseChange (RowField K n)).colonQuotByForm G.rowForm).genericForm (d' + 1) i))) =
      ⊤) :
    (⨆ i : Fin (d' + 1), LinearMap.range
        ((G.baseChange (GenericField K (d' + 1) n)).act (p' + 1) (G.genericForm (d' + 1) i))) =
      ⊤ := by
  let K₁ := RowField K n; let G₁ := G.baseChange K₁; let L₂ := GenericField K₁ (d' + 1) n
  let L := GenericField K (d' + 1) n; let F := RowField L n
  let eB : L₂ ≃ₐ[K] F :=
    (mvRatFuncIterEquiv K (ULift.{u} (Fin (d' + 1) × Fin n)) (ULift.{u} (Fin n))).trans
      ((mvRatFuncReindexEquiv K (Equiv.sumComm _ _)).trans
        (mvRatFuncIterEquiv K (ULift.{u} (Fin n)) (ULift.{u} (Fin (d' + 1) × Fin n))).symm)
  refine eq_top_of_rowForm_range_le (G.baseChange L) (p' + 1) _ fun v₀ ↦
    genericForm_step_caseB_aux G eB d' p' G.rowForm (G₁.genericForm (d' + 1))
      (G.genericForm (d' + 1)) (G.baseChange L).rowForm ?_ ?_ hIH v₀
  · intro i; simp only [genericForm, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change towerMap eB (_ ⊗ₜ[K₁] ((1 : K₁) ⊗ₜ[K] G.x j)) =
      baseChangeTowerEquiv L F ((1 : F) ⊗ₜ[L] (_ ⊗ₜ[K] G.x j))
    rw [towerMap_tmul, one_smul, baseChangeTowerEquiv_tmul, Algebra.smul_def, mul_one]
    refine congrArg (· ⊗ₜ[K] G.x j) ?_
    change (mvRatFuncIterEquiv K _ _).symm (mvRatFuncReindexEquiv K (Equiv.sumComm _ _)
      (mvRatFuncIterEquiv K _ _ _)) = _
    rw [mvRatFuncIterEquiv_X_inl, mvRatFuncReindexEquiv_X, Equiv.sumComm_apply,
      Sum.swap_inl, AlgEquiv.symm_apply_eq]; exact (mvRatFuncIterEquiv_C_X_inr K _ _ _).symm
  · simp only [rowForm, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change towerMap eB ((1 : L₂) ⊗ₜ[K₁] (_ ⊗ₜ[K] G.x j)) =
      baseChangeTowerEquiv L F (_ ⊗ₜ[L] ((1 : L) ⊗ₜ[K] G.x j))
    rw [towerMap_tmul, Algebra.smul_def, mul_one, baseChangeTowerEquiv_tmul, one_smul]
    refine congrArg (· ⊗ₜ[K] G.x j) ?_
    change (mvRatFuncIterEquiv K _ _).symm (mvRatFuncReindexEquiv K (Equiv.sumComm _ _)
      (mvRatFuncIterEquiv K _ _
        (algebraMap (MvPolynomial (ULift.{u} (Fin (d' + 1) × Fin n)) K₁) L₂
          (MvPolynomial.C (algebraMap (MvPolynomial (ULift.{u} (Fin n)) K) K₁
            (MvPolynomial.X (ULift.up j))))))) = _
    rw [mvRatFuncIterEquiv_C_X_inr, mvRatFuncReindexEquiv_X, Equiv.sumComm_apply,
      Sum.swap_inr, AlgEquiv.symm_apply_eq]; exact (mvRatFuncIterEquiv_X_inl K _ _ _).symm

private theorem genericForm_span_eq_top {K : Type u} [Field K] {n : ℕ}
    (G : StandardGradedGen K n) (d p : ℕ)
    (hfin : Module.finrank K (G.V (p + 1)) < Nat.choose (p + 1 + d) d) :
    (⨆ i : Fin d,
        LinearMap.range ((G.baseChange (GenericField K d n)).act p (G.genericForm d i))) =
      (⊤ : Submodule (GenericField K d n) ((G.baseChange (GenericField K d n)).V (p + 1))) := by
  generalize hsum : d + p = s
  induction s using Nat.strong_induction_on generalizing K G d p with
  | ind s ih =>
    rcases d with _ | d'
    · simp only [add_zero, Nat.choose_zero_right, Nat.lt_one_iff] at hfin
      have : Subsingleton ((G.baseChange (GenericField K 0 n)).V (p + 1)) :=
        (Module.finrank_zero_iff (R := GenericField K 0 n)).mp
          (by rw [G.finrank_baseChange_V, hfin])
      exact Subsingleton.elim _ _
    · rcases p with _ | p'
      · change Module.finrank K (G.V 1) < Nat.choose (1 + (d' + 1)) (d' + 1) at hfin
        rw [show 1 + (d' + 1) = (d' + 1) + 1 by omega, Nat.choose_succ_self_right] at hfin
        exact genericForm_span_eq_top_one G (d' + 1) (by omega)
      · change Module.finrank K (G.V (p' + 2)) <
          Nat.choose (p' + 2 + (d' + 1)) (d' + 1) at hfin
        let K₁ := RowField K n; let G₁ := G.baseChange K₁; let y := G.rowForm
        have hdecomp : Module.finrank K (G.V (p' + 2)) =
            Module.finrank K₁ ((G₁.colonQuotByForm y).V (p' + 1)) +
              Module.finrank K₁ ((G₁.quotByForm y).V (p' + 2)) := by
          rw [← G.finrank_baseChange_V K₁ (p' + 2)]
          exact G₁.finrank_succ_eq_colonQuot_add_quot y (p' + 1)
        have hpascal : Nat.choose (p' + 2 + (d' + 1)) (d' + 1) =
            Nat.choose (p' + 1 + (d' + 1)) (d' + 1) + Nat.choose (p' + 2 + d') d' := by
          rw [show p' + 2 + (d' + 1) = (p' + 2 + d') + 1 by omega,
            show p' + 1 + (d' + 1) = p' + 2 + d' by omega, Nat.choose_succ_succ, add_comm]
        rcases (show Module.finrank K₁ ((G₁.quotByForm y).V (p' + 2)) <
              Nat.choose (p' + 2 + d') d' ∨
            Module.finrank K₁ ((G₁.colonQuotByForm y).V (p' + 1)) <
              Nat.choose (p' + 1 + (d' + 1)) (d' + 1) by omega) with hA | hB
        · exact genericForm_step_caseA G d' p'
            (ih (d' + (p' + 1)) (by omega) (G₁.quotByForm y) d' (p' + 1) hA rfl)
        · exact genericForm_step_caseB G d' p'
            (ih ((d' + 1) + p') (by omega) (G₁.colonQuotByForm y) (d' + 1) p' hB rfl)

theorem exists_linearForms_span_eq_top {K : Type u} [Field K] [Infinite K] {n : ℕ}
    (G : StandardGradedGen K n) (d p : ℕ)
    (hfin : Module.finrank K (G.V (p + 1)) < Nat.choose (p + 1 + d) d) :
    ∃ c : Fin d → Fin n → K,
      (⨆ i : Fin d, LinearMap.range (G.act p (∑ j : Fin n, c i j • G.x j))) =
        (⊤ : Submodule K (G.V (p + 1))) := by
  let L := GenericField K d n; let Rpoly := MvPolynomial (ULift.{u} (Fin d × Fin n)) K
  have hgen := G.genericForm_span_eq_top d p hfin
  let r := Module.finrank K (G.V p); let m := Module.finrank K (G.V (p + 1))
  let b_src := Module.finBasis K (G.V p); let b_tgt := Module.finBasis K (G.V (p + 1))
  let b_srcL := b_src.baseChange L; let b_tgtL := b_tgt.baseChange L
  let Mpoly : Matrix (Fin m) (Fin d × Fin r) Rpoly := fun α q ↦
    ∑ j : Fin n, b_tgt.repr (G.act p (G.x j) (b_src q.2)) α • MvPolynomial.X (ULift.up (q.1, j))
  have hrepr_L : ∀ (α : Fin m) (q : Fin d × Fin r),
      b_tgtL.repr ((G.baseChange L).act p (G.genericForm d q.1) (b_srcL q.2)) α =
        algebraMap Rpoly L (Mpoly α q) := fun α q ↦ by
    have hact : (G.baseChange L).act p (G.genericForm d q.1) (b_srcL q.2) =
        ∑ j : Fin n, (algebraMap Rpoly L (MvPolynomial.X (ULift.up (q.1, j)))) ⊗ₜ[K]
          (G.act p (G.x j) (b_src q.2)) := by
      rw [Module.Basis.baseChange_apply L b_src q.2]
      simp only [genericForm, map_sum, LinearMap.sum_apply, baseChange,
        bilinearBaseChange_tmul, mul_one]; rfl
    change b_tgtL.coord α _ = _; rw [hact, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ baseChange_repr_algMap_tmul b_tgt _ _ α
  let ML : Matrix (Fin m) (Fin d × Fin r) L := Mpoly.map (algebraMap Rpoly L)
  have hcol_span : Submodule.span L (Set.range ML.col) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    let w : (G.baseChange L).V (p + 1) := b_tgtL.repr.symm (Finsupp.equivFunOnFinite.symm v)
    rw [show v = fun α ↦ b_tgtL.repr w α by ext α; simp [w]]
    refine Submodule.iSup_induction _ (motive := fun u ↦ (fun α ↦ b_tgtL.repr u α) ∈ _)
      (hgen.symm ▸ Submodule.mem_top) ?_
      (by simp only [map_zero, zero_apply]; exact zero_mem _)
      (fun u₁ u₂ ha hb ↦ by
        rw [show (fun α ↦ b_tgtL.repr (u₁ + u₂) α) =
          (fun α ↦ b_tgtL.repr u₁ α) + (fun α ↦ b_tgtL.repr u₂ α) by ext α; simp]
        exact add_mem ha hb)
    rintro i _ ⟨u, rfl⟩; rw [(b_srcL.sum_repr u).symm, map_sum]
    have hfn_sum : (fun α ↦ b_tgtL.repr
        (∑ β : Fin r, (G.baseChange L).act p (G.genericForm d i) (b_srcL.repr u β • b_srcL β)) α) =
        ∑ β : Fin r, b_srcL.repr u β • ML.col (i, β) := by
      ext α; change b_tgtL.coord α _ = _; rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact congrArg (b_srcL.repr u β * ·) (hrepr_L α (i, β))
    rw [hfn_sum]
    exact sum_mem fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, β), rfl⟩)
  have hli_row_L : LinearIndependent L ML.row := linearIndependent_iff'.mpr fun s g hg α hα ↦ by
    let φ : (Fin m → L) →ₗ[L] L :=
      { toFun := fun v ↦ ∑ β ∈ s, g β * v β
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [mul_left_comm, Finset.mul_sum] }
    have hφ_top : ∀ v : Fin m → L, φ v = 0 := fun v ↦ by
      have hv_mem : v ∈ Submodule.span L (Set.range ML.col) := hcol_span.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hv_mem
      rintro _ ⟨q, rfl⟩
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.col_apply, Matrix.row_apply, Pi.zero_apply] using congrFun hg q
    simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hα, ↓reduceIte] using hφ_top (Pi.single α 1)
  obtain ⟨e, he⟩ := (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := ML)).mp
    hli_row_L
  have hdet_poly : (Mpoly.submatrix id e).det ≠ 0 := fun h0 ↦ he <| by
    rw [show ML.submatrix id e = (Mpoly.submatrix id e).map (algebraMap Rpoly L) by
      ext; simp [ML], ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨σ, hσ⟩ : ∃ σ : ULift.{u} (Fin d × Fin n) → K,
      MvPolynomial.eval σ (Mpoly.submatrix id e).det ≠ 0 := by
    by_contra! hall; exact hdet_poly (MvPolynomial.funext fun σ ↦ (hall σ).trans (map_zero _).symm)
  let c : Fin d → Fin n → K := fun i j ↦ σ (ULift.up (i, j)); refine ⟨c, ?_⟩
  let MK : Matrix (Fin m) (Fin d × Fin r) K := Mpoly.map (MvPolynomial.eval σ)
  have hdet_K : (MK.submatrix id e).det ≠ 0 := by
    rwa [show MK.submatrix id e = (Mpoly.submatrix id e).map (MvPolynomial.eval σ) by
      ext; simp [MK], ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  let wK : Fin m → G.V (p + 1) := fun k ↦
    G.act p (∑ j : Fin n, c (e k).1 j • G.x j) (b_src (e k).2)
  have hwK_repr : ∀ (α k : Fin m), b_tgt.repr (wK k) α = (MK.submatrix id e) α k := fun α k ↦ by
    change b_tgt.coord α _ = (MvPolynomial.eval σ) (Mpoly α (e k))
    dsimp only [wK, Mpoly, c]; rw [map_sum, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]; rfl
  have hspan_wK : Submodule.span K (Set.range wK) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card
      (linearIndependent_of_repr_det_ne_zero b_tgt wK (MK.submatrix id e) hdet_K hwK_repr),
      Fintype.card_fin]
  rw [eq_top_iff, ← hspan_wK, Submodule.span_le]
  rintro _ ⟨k, rfl⟩; exact Submodule.mem_iSup_of_mem (e k).1 ⟨b_src (e k).2, rfl⟩
end GenericForms
end StandardGradedGen
end EakinSathayePrivate

public section
namespace IsLocalRing
section EakinSathaye
universe u

/-- **Eakin–Sathaye Theorem** (Huneke–Swanson, Theorem 8.6.8): over a Noetherian local ring
`(A, 𝔪)` with infinite residue field, for any ideal `I : Ideal A` and `d, h : ℕ` with `1 ≤ h`, if
`(I ^ h).spanFinrank < Nat.choose (h + d) d`, then there exist `a : Fin d → A` in `I` such that
`Ideal.span (Set.range a) * I ^ (h - 1) = I ^ h`. -/
theorem eakin_sathaye {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Infinite (ResidueField A)] (I : Ideal A) (d : ℕ) {h : ℕ} (hh : 1 ≤ h)
    (hfin : (I ^ h).spanFinrank < Nat.choose (h + d) d) :
    ∃ a : Fin d → A, (∀ i, a i ∈ I) ∧ Ideal.span (Set.range a) * I ^ (h - 1) = I ^ h := by
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
  have _ : Infinite (A ⧸ maximalIdeal A) := show Infinite (ResidueField A) from inferInstance
  let K := A ⧸ maximalIdeal A; let n := I.spanFinrank
  obtain ⟨x, hx⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (IsNoetherian.noetherian I) n).mp le_rfl
  let Wq : ℕ → Type u := fun p ↦ ↥(I ^ p) ⧸ (maximalIdeal A • (⊤ : Submodule A ↥(I ^ p)))
  have hx_mem : ∀ j : Fin n, x j ∈ I := fun j ↦ hx ▸ Ideal.subset_span ⟨j, rfl⟩
  let mulGen : ∀ (p : ℕ) (j : Fin n), Wq p →ₗ[K] Wq (p + 1) := fun p j ↦
    let fA : ↥(I ^ p) →ₗ[A] ↥(I ^ (p + 1)) :=
      { toFun := fun y ↦
          ⟨x j * y.val, by rw [pow_succ']; exact Ideal.mul_mem_mul (hx_mem j) y.property⟩
        map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_eq_mul, mul_left_comm]) }
    let gA : Wq p →ₗ[A] Wq (p + 1) :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp fA) (Submodule.smul_le.mpr fun _ hr _ _ ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top))
    { toFun := gA, map_add' := gA.map_add
      map_smul' := fun c v ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; exact gA.map_smul r v }
  let actFn : ∀ p : ℕ, (Fin n → K) →ₗ[K] Wq p →ₗ[K] Wq (p + 1) := fun p ↦
    { toFun := fun u ↦ ∑ j : Fin n, u j • mulGen p j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl }
  let G : StandardGradedGen K n :=
    { U := Fin n → K, V := Wq, finiteV := fun p ↦ Module.Finite.of_restrictScalars_finite A K (Wq p)
      finrank_zero_le_one := by
        rw [← spanFinrank_eq_finrank_quotient (I ^ 0) (IsNoetherian.noetherian _)]
        exact (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
          (IsNoetherian.noetherian _) 1).mpr ⟨fun _ ↦ (1 : A), by
            rw [pow_zero, Ideal.one_eq_top, eq_top_iff]; intro a _
            rw [← mul_one a]; exact Ideal.mul_mem_left _ a (Ideal.subset_span ⟨0, rfl⟩)⟩
      act := actFn
      act_comm := fun p u₁ u₂ v ↦ by
        simp only [actFn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [smul_comm (u₂ j₁) (u₁ j₂)]; refine congrArg (u₁ j₂ • u₂ j₁ • ·) ?_
        obtain ⟨⟨y, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        exact congrArg (Submodule.Quotient.mk (p := maximalIdeal A • (⊤ : Submodule A _)))
          (Subtype.ext (mul_left_comm (x j₂) (x j₁) y))
      x := fun j ↦ Pi.single j (1 : K)
      span_succ := fun p ↦ eq_top_iff.mpr fun q _ ↦ by
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hmul : y ∈ Ideal.span (Set.range x) * I ^ p := by
          change y ∈ Submodule.span A (Set.range x) * I ^ p; rwa [hx, ← pow_succ']
        suffices ∃ hy' : y ∈ I ^ (p + 1), (Submodule.Quotient.mk ⟨y, hy'⟩ : Wq (p + 1)) ∈
            ⨆ j : Fin n, LinearMap.range (actFn p (Pi.single j 1)) from this.2
        refine Submodule.mul_induction_on hmul ?_
          (fun _ _ ⟨h1, hm1⟩ ⟨h2, hm2⟩ ↦ ⟨add_mem h1 h2, add_mem hm1 hm2⟩)
        intro a ha b hb
        refine Submodule.span_induction ?_
          ⟨by simp, by
            rw [show (⟨0 * b, by simp⟩ : ↥(I ^ (p + 1))) = 0 from Subtype.ext (zero_mul b)]
            exact zero_mem _⟩
          (fun _ _ _ _ ⟨h1, hm1⟩ ⟨h2, hm2⟩ ↦
            ⟨by rw [add_mul]; exact add_mem h1 h2, by
              rw [show (⟨(_ + _) * b, by rw [add_mul]; exact add_mem h1 h2⟩ : ↥(I ^ (p + 1))) =
                  ⟨_ * b, h1⟩ + ⟨_ * b, h2⟩ from Subtype.ext (add_mul _ _ _),
                Submodule.Quotient.mk_add]
              exact add_mem hm1 hm2⟩)
          (fun r a _ ⟨h1, hm1⟩ ↦
            ⟨by rw [smul_eq_mul, mul_assoc]; exact (I ^ (p + 1)).mul_mem_left r h1, by
              rw [show (⟨(r • a) * b, by
                    rw [smul_eq_mul, mul_assoc]; exact (I ^ (p + 1)).mul_mem_left r h1⟩ :
                    ↥(I ^ (p + 1))) = r • ⟨a * b, h1⟩ from Subtype.ext (by simp [mul_assoc]),
                Submodule.Quotient.mk_smul]
              exact Submodule.smul_mem _ (Ideal.Quotient.mk (maximalIdeal A) r) hm1⟩) ha
        rintro _ ⟨j, rfl⟩
        refine ⟨by rw [pow_succ']; exact Ideal.mul_mem_mul (hx_mem j) hb,
          Submodule.mem_iSup_of_mem j ⟨Submodule.Quotient.mk ⟨b, hb⟩, ?_⟩⟩
        simp only [actFn, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl }
  have hp : h - 1 + 1 = h := by omega
  have hfin_G : Module.finrank K (G.V (h - 1 + 1)) < Nat.choose (h - 1 + 1 + d) d := by
    rw [hp]; change Module.finrank K (Wq h) < _
    rwa [← spanFinrank_eq_finrank_quotient (I ^ h) (IsNoetherian.noetherian _)]
  obtain ⟨c, hc⟩ := G.exists_linearForms_span_eq_top d (h - 1) hfin_G
  choose r hr using fun i j ↦ Ideal.Quotient.mk_surjective (I := maximalIdeal A) (c i j)
  let a : Fin d → A := fun i ↦ ∑ j : Fin n, r i j * x j
  have ha_mem : ∀ i, a i ∈ I := fun i ↦ sum_mem fun j _ ↦ I.mul_mem_left _ (hx_mem j)
  let J := Ideal.span (Set.range a)
  have hJ_le : J ≤ I := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ha_mem i)
  refine ⟨a, ha_mem, le_antisymm
    ((Ideal.mul_mono_left hJ_le).trans_eq (by rw [← pow_succ', hp])) ?_⟩
  refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (ringJacobson_eq_maximalIdeal A).ge fun y hy ↦ ?_
  have hy' : y ∈ I ^ (h - 1 + 1) := hp.symm ▸ hy
  obtain ⟨z, hzJ, hzI, hzq⟩ : ∃ z ∈ J * I ^ (h - 1), ∃ hz : z ∈ I ^ (h - 1 + 1),
      (Submodule.Quotient.mk ⟨z, hz⟩ : G.V (h - 1 + 1)) = Submodule.Quotient.mk ⟨y, hy'⟩ := by
    refine Submodule.iSup_induction _ (motive := fun q ↦ ∃ z ∈ J * I ^ (h - 1),
      ∃ hz : z ∈ I ^ (h - 1 + 1), (Submodule.Quotient.mk ⟨z, hz⟩ : G.V (h - 1 + 1)) = q)
      (hc.symm ▸ Submodule.mem_top) ?_ ⟨0, zero_mem _, zero_mem _, rfl⟩
      (fun _ _ ⟨z₁, h1J, h1I, hq1⟩ ⟨z₂, h2J, h2I, hq2⟩ ↦
        ⟨z₁ + z₂, add_mem h1J h2J, add_mem h1I h2I, by
          rw [← hq1, ← hq2, ← Submodule.Quotient.mk_add]; rfl⟩)
    rintro i _ ⟨q₁, rfl⟩; obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    refine ⟨a i * w, Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) hw,
      by rw [pow_succ']; exact Ideal.mul_mem_mul (ha_mem i) hw, ?_⟩
    have hact_eq : G.act (h - 1) (∑ j : Fin n, c i j • G.x j)
          (Submodule.Quotient.mk ⟨w, hw⟩ : G.V (h - 1)) =
        ∑ j : Fin n, c i j • (Submodule.Quotient.mk ⟨x j * w,
          by rw [pow_succ']; exact Ideal.mul_mem_mul (hx_mem j) hw⟩ : G.V (h - 1 + 1)) := by
      have hlin (v : G.V (h - 1)) : G.act (h - 1) (∑ j : Fin n, c i j • G.x j) v =
          ∑ j : Fin n, c i j • G.act (h - 1) (G.x j) v := by
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, LinearMap.smul_apply]
      rw [hlin]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (c i j • ·) ?_
      simp only [G, actFn, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    rw [hact_eq, show (⟨a i * w, by rw [pow_succ']; exact Ideal.mul_mem_mul (ha_mem i) hw⟩ :
        ↥(I ^ (h - 1 + 1))) = ∑ j : Fin n, r i j • ⟨x j * w,
        by rw [pow_succ']; exact Ideal.mul_mem_mul (hx_mem j) hw⟩ by
      ext; simp [a, Finset.sum_mul, mul_assoc]]
    change Submodule.mkQ _ _ = _
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, ← hr i j]; rfl
  have hdiff : (⟨y - z, sub_mem hy' hzI⟩ : ↥(I ^ (h - 1 + 1))) ∈
      maximalIdeal A • (⊤ : Submodule A ↥(I ^ (h - 1 + 1))) :=
    (Submodule.Quotient.mk_eq_zero _).mp (by
      rw [show (⟨y - z, sub_mem hy' hzI⟩ : ↥(I ^ (h - 1 + 1))) = ⟨y, hy'⟩ - ⟨z, hzI⟩ from rfl,
        Submodule.Quotient.mk_sub, hzq, sub_self])
  have hdiff_mem : y - z ∈ maximalIdeal A • (I ^ h) := by
    have hm := Submodule.mem_map_of_mem (f := (I ^ (h - 1 + 1)).subtype) hdiff
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hm; exact hp ▸ hm
  rw [show y = z + (y - z) by ring]; exact Submodule.add_mem_sup hzJ hdiff_mem
end EakinSathaye

section MinimalReductionAndLocalBound
variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- Any reduction of an `𝔪`-primary ideal in a local ring is `𝔪`-primary. -/
theorem isMaximalPrimary_of_isReductionOn {I J : Ideal A} (hI : IsMaximalPrimary I)
    (hJ : J.IsReductionOn I A) : IsMaximalPrimary J := by
  obtain ⟨hJI, m, hm⟩ := (Ideal.isReductionOn_ring_iff J I).mp hJ
  exact (hI.pow (Nat.succ_ne_zero m)).of_le (hm ▸ Ideal.mul_le_left) (hJI.trans hI.le_maximalIdeal)

/-- The quotient `A ⧸ Q` by an `𝔪`-primary ideal `Q` has length at least `1`. -/
theorem one_le_length_quotient_of_isMaximalPrimary {Q : Ideal A} (hQ : IsMaximalPrimary Q) :
    1 ≤ Module.length A (A ⧸ Q) :=
  Ideal.length_quotient_eq_one (maximalIdeal A) ▸
    TauCeti.length_quotient_anti hQ.le_maximalIdeal

variable [IsNoetherianRing A]

/-- The quotient `A ⧸ Q` by an `𝔪`-primary ideal `Q` has finite length. -/
theorem length_quotient_ne_top_of_isMaximalPrimary {Q : Ideal A} (hQ : IsMaximalPrimary Q) :
    Module.length A (A ⧸ Q) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (Q.isFiniteLength_quotient_of_isMaximal_radical
    (isMaximalPrimary_iff.mp hQ ▸ maximalIdeal.isMaximal A))

/-- In a `d`-dimensional Noetherian local ring, any reduction of an `𝔪`-primary ideal generated by
`d` elements is a minimal reduction. -/
theorem isMinimalReduction_of_span_fin_isReductionOn {d : ℕ} (hd : ringKrullDim A = (d : ℕ))
    {I : Ideal A} (hI : IsMaximalPrimary I) {a : Fin d → A}
    (hJ : (Ideal.span (Set.range a)).IsReductionOn I A) :
    (Ideal.span (Set.range a)).IsMinimalReduction I := by
  refine (Ideal.isMinimalReduction_iff _ _).mpr ⟨hJ, fun K hK hKJ ↦ ?_⟩
  set J := Ideal.span (Set.range a)
  have hJ_prim : IsMaximalPrimary J := isMaximalPrimary_of_isReductionOn hI hJ
  have hI_int : I ≤ K.integralClosureIdeal :=
    ((Ideal.isReduction_iff_le_and_le_integralClosureIdeal (IsNoetherian.noetherian I)).mp
      ((Ideal.isReduction_iff K I).mpr ((Ideal.isReductionOn_ring_iff K I).mp hK))).2
  obtain ⟨_, m, hm⟩ := (Ideal.isReduction_iff K J).mp <|
    (Ideal.isReduction_iff_le_and_le_integralClosureIdeal (IsNoetherian.noetherian J)).mpr
      ⟨hKJ, hJ.le.trans hI_int⟩
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
  let 𝔽 := A ⧸ maximalIdeal A; let N : Submodule A ↥J := Submodule.comap J.subtype K
  let q := Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A ↥J))
  let W : Submodule 𝔽 (↥J ⧸ (maximalIdeal A • (⊤ : Submodule A ↥J))) :=
    { carrier := (N.map q : Set _), add_mem' := (N.map q).add_mem', zero_mem' := (N.map q).zero_mem'
      smul_mem' := fun c _ hx ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; exact (N.map q).smul_mem r hx }
  by_cases hW : W = ⊤
  · have hNq : N.map q = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      have : v ∈ (W : Set _) := hW.symm ▸ trivial; exact this
    have _ : Module.Finite A ↥J := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
    have hN : N = ⊤ := IsLocalRing.map_mkQ_eq_top.mp hNq
    exact le_antisymm hKJ fun x hx ↦ (hN.symm ▸ Submodule.mem_top : (⟨x, hx⟩ : ↥J) ∈ N)
  · exfalso
    have _ : Module.Finite 𝔽 (↥J ⧸ (maximalIdeal A • (⊤ : Submodule A ↥J))) :=
      Module.Finite.of_restrictScalars_finite A 𝔽 _
    have hs_lt : Module.finrank 𝔽 W < d := calc
      Module.finrank 𝔽 W < Module.finrank 𝔽 (↥J ⧸ (maximalIdeal A • (⊤ : Submodule A ↥J))) :=
        Submodule.finrank_lt hW
      _ = J.spanFinrank := (spanFinrank_eq_finrank_quotient J (IsNoetherian.noetherian J)).symm
      _ ≤ d := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
          (IsNoetherian.noetherian J) d).mpr ⟨a, rfl⟩
    let s := Module.finrank 𝔽 W; let b := Module.finBasis 𝔽 W
    choose y hyN hyq using (fun i : Fin s ↦ (b i).property :
      ∀ i : Fin s, ∃ y : ↥J, y ∈ N ∧ q y = (b i).val)
    let k : Fin s → A := fun i ↦ (y i).val; let K' := Ideal.span (Set.range k)
    have hK'_le : K' ≤ K := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hyN i)
    have hK_le : K ≤ K' ⊔ maximalIdeal A * J := fun x hx ↦ by
      have hqx : q ⟨x, hKJ hx⟩ ∈ W := ⟨⟨x, hKJ hx⟩, hx, rfl⟩
      let c : Fin s → 𝔽 := fun i ↦ b.repr ⟨q ⟨x, hKJ hx⟩, hqx⟩ i
      choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (I := maximalIdeal A) (c i)
      let t : ↥J := ∑ i : Fin s, r i • y i
      have htK' : t.val ∈ K' := by
        rw [show t.val = ∑ i : Fin s, r i * k i by simp [t, k]]
        exact sum_mem fun i _ ↦ K'.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
      have hqt : q t = q ⟨x, hKJ hx⟩ := by
        have hsum : (∑ i : Fin s, c i • (b i).val) = q ⟨x, hKJ hx⟩ := by
          have h := congrArg W.subtype (b.sum_repr ⟨q ⟨x, hKJ hx⟩, hqx⟩)
          simpa only [map_sum, map_smul, Submodule.coe_subtype] using h
        dsimp only [t]; rw [map_sum, ← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, hyq i, ← hr i]; rfl
      have hdiff : (⟨x, hKJ hx⟩ - t : ↥J) ∈ maximalIdeal A • (⊤ : Submodule A ↥J) :=
        (Submodule.Quotient.mk_eq_zero _).mp (by
          rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hqt.symm)
      have hdiff_mem : x - t.val ∈ maximalIdeal A * J := by
        have hmap := Submodule.mem_map_of_mem (f := J.subtype) hdiff
        rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul] at hmap
      rw [show x = t.val + (x - t.val) by ring]; exact Submodule.add_mem_sup htK' hdiff_mem
    have hJ_le : J ^ (m + 1) ≤ K' * J ^ m ⊔ maximalIdeal A • (J ^ (m + 1)) := calc
      J ^ (m + 1) = K * J ^ m := hm.symm
      _ ≤ (K' ⊔ maximalIdeal A * J) * J ^ m := Ideal.mul_mono_left hK_le
      _ = K' * J ^ m ⊔ maximalIdeal A • (J ^ (m + 1)) := by
        rw [Submodule.sup_mul, mul_assoc, ← pow_succ', smul_eq_mul]
    have hK'_red : K'.IsReductionOn J A := (Ideal.isReductionOn_ring_iff K' J).mpr
      ⟨hK'_le.trans hKJ, m, le_antisymm
        ((Ideal.mul_mono_left (hK'_le.trans hKJ)).trans_eq (pow_succ' J m).symm)
        (Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
          (ringJacobson_eq_maximalIdeal A).ge hJ_le)⟩
    have hdim_le : ringKrullDim A ≤ (s : ℕ) :=
      (ringKrullDim_le_spanFinrank_of_isMaximalPrimary
        (isMaximalPrimary_of_isReductionOn hJ_prim hK'_red)).trans
        (Nat.cast_le.mpr <| (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
          (IsNoetherian.noetherian K') s).mpr ⟨k, rfl⟩)
    rw [hd] at hdim_le
    exact absurd (WithBot.coe_le_coe.mp hdim_le) (by exact_mod_cast not_le_of_gt hs_lt)

private lemma pow_mul_add_sub_one_lt_choose {d L h : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hh : d.factorial * L ≤ h) : h ^ (d - 1) * L + d - 1 < Nat.choose (h + d) d := by
  have h1 : 1 ≤ h := le_trans (Nat.mul_pos (Nat.factorial_pos d) (by omega)) hh
  have hdesc : ∀ k : ℕ, k + 1 ≤ d → (h + d) * h ^ k ≤ (h + d).descFactorial (k + 1) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ, ← mul_assoc, mul_comm ((h + d) * h ^ k) h]
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  have hhd : (h + d) * h ^ (d - 1) ≤ d.factorial * Nat.choose (h + d) d := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := hdesc (d - 1) (by omega); rwa [show d - 1 + 1 = d by omega] at this
  have hrem : (d - 1) * d.factorial < d * h ^ (d - 1) := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simp
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos d)) <|
        Nat.mul_le_mul_left d <| (Nat.le_mul_of_pos_right _ (by omega)).trans <| hh.trans <|
          (pow_one h).symm.trans_le (Nat.pow_le_pow_right h1 (by omega))
  have hmain : (h ^ (d - 1) * L + d - 1) * d.factorial < d.factorial * Nat.choose (h + d) d := by
    rw [Nat.add_sub_assoc hd, add_mul, mul_assoc, mul_comm L d.factorial]
    calc h ^ (d - 1) * (d.factorial * L) + (d - 1) * d.factorial
        < h ^ (d - 1) * h + d * h ^ (d - 1) :=
          Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hh) hrem
      _ = (h + d) * h ^ (d - 1) := by ring
      _ ≤ d.factorial * Nat.choose (h + d) d := hhd
  rw [mul_comm] at hmain; exact Nat.lt_of_mul_lt_mul_left hmain

/-- **Factorial-colength bound on the reduction number of the maximal ideal**:
over a `d`-dimensional Noetherian local ring `(A, 𝔪)` (`d ≥ 1`) with infinite residue field and any
parameter ideal `Q = Ideal.span (Set.range x)` (`x : Fin d → A`, `IsMaximalPrimary Q`), for every
`h ≥ d! * (Module.length A (A ⧸ Q)).toNat` there exists a minimal reduction `J` of `𝔪` with
`J.reductionNumberOn (maximalIdeal A) A ≤ h - 1`. -/
theorem exists_minimalReduction_maximalIdeal_reductionNumber_le [Infinite (ResidueField A)]
    {d : ℕ} (hd : 1 ≤ d) (hdim : ringKrullDim A = (d : ℕ)) {x : Fin d → A}
    (hx : IsMaximalPrimary (Ideal.span (Set.range x))) {h : ℕ}
    (hh : d.factorial * (Module.length A (A ⧸ Ideal.span (Set.range x))).toNat ≤ h) :
    ∃ J : Ideal A, J.IsMinimalReduction (maximalIdeal A) ∧
      J.reductionNumberOn (maximalIdeal A) A ≤ h - 1 := by
  set Q := Ideal.span (Set.range x)
  have hL_ge : 1 ≤ (Module.length A (A ⧸ Q)).toNat := by
    have h1 := one_le_length_quotient_of_isMaximalPrimary hx
    rw [← ENat.natCast_toNat (length_quotient_ne_top_of_isMaximalPrimary hx)] at h1
    exact_mod_cast h1
  have hh1 : 1 ≤ h := le_trans (Nat.mul_pos (Nat.factorial_pos d) (by omega)) hh
  obtain ⟨a, ha_mem, hprod⟩ := eakin_sathaye (maximalIdeal A) d hh1 <|
    lt_of_le_of_lt (spanFinrank_maximalIdeal_pow_le hd hx hh1)
      (pow_mul_add_sub_one_lt_choose hd hL_ge hh)
  let J := Ideal.span (Set.range a)
  have hJ_le : J ≤ maximalIdeal A := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ha_mem i)
  have hJ_red : J.IsReductionOn (maximalIdeal A) A := (Ideal.isReductionOn_ring_iff _ _).mpr
    ⟨hJ_le, h - 1, by rwa [show h - 1 + 1 = h by omega]⟩
  refine ⟨J, isMinimalReduction_of_span_fin_isReductionOn hdim (isMaximalPrimary_maximalIdeal A)
    hJ_red, (hJ_red.reductionNumberOn_le_iff (h - 1)).mpr ?_⟩
  simpa only [smul_eq_mul, Ideal.mul_top, show h - 1 + 1 = h by omega] using hprod

/-- The minimal reduction number of the maximal ideal of a `d`-dimensional Noetherian local ring
(`d ≥ 1`) with infinite residue field is at most `d! * ℓ_A(A / Q) - 1` for every parameter ideal
`Q = Ideal.span (Set.range x)`. -/
theorem minReductionNumber_maximalIdeal_le [Infinite (ResidueField A)]
    {d : ℕ} (hd : 1 ≤ d) (hdim : ringKrullDim A = (d : ℕ)) {x : Fin d → A}
    (hx : IsMaximalPrimary (Ideal.span (Set.range x))) :
    (maximalIdeal A).minReductionNumber ≤
      d.factorial * (Module.length A (A ⧸ Ideal.span (Set.range x))).toNat - 1 := by
  obtain ⟨J, hJ_min, hJ_le⟩ :=
    exists_minimalReduction_maximalIdeal_reductionNumber_le hd hdim hx le_rfl
  exact (Ideal.minReductionNumber_le_of_isMinimalReduction hJ_min).trans hJ_le
end MinimalReductionAndLocalBound

section Witnesses
/-- Concrete sharpness witness over `ℚ⟦X⟧` (`d = 1`, `Q = 𝔪 = (X)`, `ℓ(A/Q) = 1`):
`minReductionNumber_maximalIdeal_le` attains equality `0 ≤ 1! * 1 - 1 = 0`. -/
theorem witness_powerSeries_maximalIdeal :
    (maximalIdeal (PowerSeries ℚ)).minReductionNumber = 0 := by
  have _ : Infinite (ResidueField (PowerSeries ℚ)) :=
    (PowerSeries.residueFieldOfPowerSeries (k := ℚ)).toEquiv.infinite_iff.mpr inferInstance
  have hQ : Ideal.span (Set.range (fun _ : Fin 1 ↦ (PowerSeries.X : PowerSeries ℚ))) =
      maximalIdeal (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; congr 1; ext; simp
  have hle := minReductionNumber_maximalIdeal_le (A := PowerSeries ℚ)
    le_rfl (IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ))
    (hQ.symm ▸ isMaximalPrimary_maximalIdeal (PowerSeries ℚ))
  rw [hQ, Ideal.length_quotient_eq_one] at hle; exact Nat.eq_zero_of_le_zero hle

/-- Concrete non-maximal parameter ideal witness over `ℚ⟦X⟧` (`d = 1`, `Q = (X²) = 𝔪²`):
`Module.length ℚ⟦X⟧ (ℚ⟦X⟧ ⧸ 𝔪²) = 2` and `exists_minimalReduction_maximalIdeal_reductionNumber_le`
yields a minimal reduction of `𝔪` with reduction number at most `1! * 2 - 1 = 1`. -/
theorem witness_powerSeries_square :
    Module.length (PowerSeries ℚ) (PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ) ^ 2) = 2 ∧
      ∃ J : Ideal (PowerSeries ℚ),
        J.IsMinimalReduction (maximalIdeal (PowerSeries ℚ)) ∧
        J.reductionNumberOn (maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) ≤ 1 := by
  have _ : Infinite (ResidueField (PowerSeries ℚ)) :=
    (PowerSeries.residueFieldOfPowerSeries (k := ℚ)).toEquiv.infinite_iff.mpr inferInstance
  have hQ : Ideal.span (Set.range (fun _ : Fin 1 ↦ (PowerSeries.X ^ 2 : PowerSeries ℚ))) =
      maximalIdeal (PowerSeries ℚ) ^ 2 := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow]; congr 1; ext; simp
  have hlen : Module.length (PowerSeries ℚ) (PowerSeries ℚ ⧸ maximalIdeal (PowerSeries ℚ) ^ 2) =
      2 := by
    have hm_ne : maximalIdeal (PowerSeries ℚ) ≠ ⊥ := fun h0 ↦
      PowerSeries.X_ne_zero (Ideal.span_singleton_eq_bot.mp
        (PowerSeries.maximalIdeal_eq_span_X.symm.trans h0))
    rw [Ideal.length_quotient_eq_multiplicity _ (pow_ne_zero 2 hm_ne),
      multiplicity_pow_self hm_ne (Ideal.isUnit_iff.not.mpr (maximalIdeal.isMaximal _).ne_top) 2]
    rfl
  refine ⟨hlen, exists_minimalReduction_maximalIdeal_reductionNumber_le (A := PowerSeries ℚ)
    le_rfl (IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ))
    (hQ.symm ▸ isMaximalPrimary_maximalIdeal_pow (R := PowerSeries ℚ) (by decide : (2 : ℕ) ≠ 0))
    (h := 2) (by rw [hQ, hlen]; decide)⟩
end Witnesses
end IsLocalRing
