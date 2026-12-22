/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.Regular.Transformation
import PaperLib.RingTheory.RegularLocalRing.ParameterQuotient
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Small-Colength Ideals in Local Rings and Regular Local Rings

This module develops the maximal-ideal power containment theory for finite-length modules and
quotients over local rings, together with the classification of ideals of colength at most `2` in
a regular local ring:

1. **Maximal ideal power containment from length bounds**: for any commutative local ring `(R, 𝔪)`
   (without Noetherianity hypotheses) and any `R`-module `M` with `Module.length R M ≤ k`,
   Nakayama's lemma implies `𝔪 ^ k • ⊤ = ⊥`. Specializing to cyclic quotients `R ⧸ a` yields
   `IsLocalRing.maximalIdeal_pow_le_of_length_quotient_le` (`𝔪 ^ k ≤ a`), and in colength `≤ 2`
   gives `𝔪 ^ 2 ≤ a` and `𝔪 ^ (2 * k) ≤ a ^ k` (in particular `𝔪 ^ 6 ≤ a ^ 3`).
2. **Cotangent-space colength formula and colength-`2` ideals**: over a Noetherian local ring
   `(R, 𝔪)`, any ideal `a` with `𝔪² ≤ a ≤ 𝔪` satisfies
   `dim_{κ(R)} (CotangentSpace R ⧸ V(a)) + 1 = length_R (R ⧸ a)` where `V(a)` is the image of
   `a` in `CotangentSpace R`. In particular, `length_R (R ⧸ a) = 2` forces `1 ≤ 𝔪.spanFinrank`,
   `a < 𝔪`, and `𝔪² < a ↔ 2 ≤ 𝔪.spanFinrank`. Over a regular local ring `T`, `V(a)` has
   codimension `1` in `CotangentSpace T`, producing `x₀ ∈ 𝔪 \ 𝔪²` and
   `y : Fin (𝔪.spanFinrank - 1) → T` with `y i ∈ a` such that `x₀ :: List.ofFn y` is a regular
   system of parameters of `T` while `x₀ ^ 2 :: List.ofFn y` generates `a`, is a regular sequence
   in `T`, and is a list system of parameters of `T`. We also provide unified characterizations for
   `1 ≤ length_T (T ⧸ a) ≤ 2`.
3. **Concrete `[Nontrivial]` witnesses and sharpness**: on the two-dimensional regular local ring
   `PowerSeries (PowerSeries ℚ)`, the ideal `(X ^ 2, C X)` has colength `2`, whereas
   `(X ^ 3, C X)` has colength `3 ≠ 2` and does not contain `𝔪 ^ 2`; on `PowerSeries ℚ`
   (dimension `1`), `(X ^ 2) = 𝔪 ^ 2` has colength `2`, showing `2 ≤ 𝔪.spanFinrank` is sharp for
   strict inclusion `𝔪 ^ 2 < a`; and on `ℚ` (dimension `0`), `(⊥)` has colength `1` and admits
   only the empty system of parameters, showing `¬ IsField T` is sharp for positive parameter count.

## Main declarations

* `IsLocalRing.pow_maximalIdeal_smul_top_eq_bot_of_length_le`: Loewy-filtration vanishing
  `(maximalIdeal R ^ k) • ⊤ = ⊥` when `Module.length R M ≤ k`.
* `IsLocalRing.maximalIdeal_pow_le_of_length_quotient_le`,
  `IsLocalRing.maximalIdeal_sq_le_of_length_quotient_le_two`,
  `IsLocalRing.pow_two_mul_le_pow_of_length_quotient_le_two`,
  `IsLocalRing.maximalIdeal_pow_six_le_cube_of_length_quotient_le_two`: maximal-ideal power
  containments from quotient length bounds.
* `IsLocalRing.finrank_quotient_map_toCotangentSpace_add_one`,
  `IsLocalRing.length_quotient_maximalIdeal_sq`: cotangent-space colength formula for ideals
  between `𝔪²` and `𝔪`, and `length_R (R ⧸ 𝔪²) = 𝔪.spanFinrank + 1`.
* `IsLocalRing.lt_maximalIdeal_of_length_quotient_eq_two`,
  `IsLocalRing.one_le_spanFinrank_maximalIdeal_of_length_quotient_eq_two`,
  `IsLocalRing.maximalIdeal_sq_lt_iff_two_le_spanFinrank_of_length_quotient_eq_two`: strict
  containment properties for colength-`2` ideals in Noetherian local rings.
* `IsRegularLocalRing.maximalIdeal_sq_lt_iff_two_le_ringKrullDim_of_length_quotient_eq_two`,
  `IsRegularLocalRing.exists_isRegular_isListSystemOfParameters_maximalIdeal`,
  `IsRegularLocalRing.exists_regularSystem_of_length_quotient_eq_two`,
  `IsRegularLocalRing.exists_isRegular_isListSystemOfParameters_of_length_quotient_le_two`,
  `IsRegularLocalRing.exists_pos_isRegular_isListSystemOfParameters_of_length_quotient_le_two`:
  structure and regular-sequence/parameter-system generation for ideals of colength `1` or `2`
  in regular local rings.
* `IsRegularLocalRing.length_quotient_iteratedPowerSeries_rat_X_sq_C_X`,
  `IsRegularLocalRing.length_quotient_iteratedPowerSeries_rat_X_cube_C_X`,
  `IsRegularLocalRing.not_maximalIdeal_sq_le_iteratedPowerSeries_rat_X_cube_C_X`,
  `IsRegularLocalRing.length_quotient_powerSeries_rat_X_sq`,
  `IsRegularLocalRing.not_exists_pos_isListSystemOfParameters_rat`: positive and boundary
  sharpness `[Nontrivial]` witnesses.
-/

public section

namespace IsLocalRing

section LengthPowerContainment

/-- If `M` is a module of finite length `≤ k` over a commutative local ring `(R, 𝔪)`, then
`𝔪 ^ k` annihilates `M`: `(maximalIdeal R ^ k) • (⊤ : Submodule R M) = ⊥`. -/
theorem pow_maximalIdeal_smul_top_eq_bot_of_length_le
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} (hlen : Module.length R M ≤ k) :
    (maximalIdeal R ^ k) • (⊤ : Submodule R M) = ⊥ := by
  induction k generalizing M with
  | zero =>
    have hzero : Module.length R M = 0 := le_antisymm hlen (bot_le : 0 ≤ Module.length R M)
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp hzero
    rw [Submodule.eq_bot_iff]
    intro x _
    exact Subsingleton.elim x 0
  | succ k ih =>
    by_cases hsub : Subsingleton M
    · rw [Submodule.eq_bot_iff]
      intro x _
      exact Subsingleton.elim x 0
    · have hnontriv : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      have hne_top : Module.length R M ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hlen
      have hfin : IsFiniteLength R M := Module.length_ne_top_iff.mp hne_top
      have hnoeth : IsNoetherian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
      let N : Submodule R M := maximalIdeal R • (⊤ : Submodule R M)
      have hN_ne_top : N ≠ ⊤ := by
        intro hN_top
        have hbot : (⊤ : Submodule R M) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) (⊤ : Submodule R M)
            (IsNoetherian.noetherian _) hN_top.symm.le
            (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
        have hsubM : Subsingleton M := ⟨fun x y ↦ by
          have hx : x = 0 := by
            have hmem : x ∈ (⊥ : Submodule R M) := hbot ▸ (Submodule.mem_top : x ∈ ⊤)
            rwa [Submodule.mem_bot] at hmem
          have hy : y = 0 := by
            have hmem : y ∈ (⊥ : Submodule R M) := hbot ▸ (Submodule.mem_top : y ∈ ⊤)
            rwa [Submodule.mem_bot] at hmem
          exact hx.trans hy.symm⟩
        exact hsub hsubM
      have hnontriv_quot : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN_ne_top
      have hadd := Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype
        N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      have hpos : (1 : ℕ∞) ≤ Module.length R (M ⧸ N) :=
        Order.one_le_iff_pos.mpr Module.length_pos
      have hN_le_succ : Module.length R N + 1 ≤ (k : ℕ∞) + 1 := by
        calc
          Module.length R N + 1 ≤ Module.length R N + Module.length R (M ⧸ N) :=
            add_le_add_right hpos (Module.length R N)
          _ = Module.length R M := hadd.symm
          _ ≤ (k + 1 : ℕ) := hlen
          _ = (k : ℕ∞) + 1 := Nat.cast_succ k
      have hN_le : Module.length R N ≤ k :=
        (WithTop.add_le_add_iff_right ENat.one_ne_top).mp hN_le_succ
      have ihN := ih hN_le
      have hmap := congrArg (Submodule.map N.subtype) ihN
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Submodule.map_bot]
        at hmap
      rw [pow_succ, mul_smul]
      exact hmap

/-- In a commutative local ring `(R, 𝔪)`, if an ideal `a` satisfies `Module.length R (R ⧸ a) ≤ k`,
then `maximalIdeal R ^ k ≤ a`. -/
theorem maximalIdeal_pow_le_of_length_quotient_le
    {R : Type*} [CommRing R] [IsLocalRing R] {a : Ideal R} {k : ℕ}
    (hlen : Module.length R (R ⧸ a) ≤ k) :
    maximalIdeal R ^ k ≤ a := by
  have hbot : (maximalIdeal R ^ k) • (⊤ : Submodule R (R ⧸ a)) = ⊥ :=
    pow_maximalIdeal_smul_top_eq_bot_of_length_le hlen
  intro r hr
  have hmem : r • (1 : R ⧸ a) ∈ (maximalIdeal R ^ k) • (⊤ : Submodule R (R ⧸ a)) :=
    Submodule.smul_mem_smul hr Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one,
    Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

/-- In a commutative local ring `(R, 𝔪)`, any ideal `a` with `Module.length R (R ⧸ a) ≤ 2`
satisfies `maximalIdeal R ^ 2 ≤ a`. -/
theorem maximalIdeal_sq_le_of_length_quotient_le_two
    {R : Type*} [CommRing R] [IsLocalRing R] {a : Ideal R}
    (hlen : Module.length R (R ⧸ a) ≤ 2) :
    maximalIdeal R ^ 2 ≤ a :=
  maximalIdeal_pow_le_of_length_quotient_le hlen

/-- In a commutative local ring `(R, 𝔪)`, if `Module.length R (R ⧸ a) ≤ 2`, then for every
`k : ℕ` one has `maximalIdeal R ^ (2 * k) ≤ a ^ k`. -/
theorem pow_two_mul_le_pow_of_length_quotient_le_two
    {R : Type*} [CommRing R] [IsLocalRing R] {a : Ideal R}
    (hlen : Module.length R (R ⧸ a) ≤ 2) (k : ℕ) :
    maximalIdeal R ^ (2 * k) ≤ a ^ k := by
  rw [pow_mul]
  exact Ideal.pow_right_mono (maximalIdeal_sq_le_of_length_quotient_le_two hlen) k

/-- In a commutative local ring `(R, 𝔪)`, if `Module.length R (R ⧸ a) ≤ 2`, then
`maximalIdeal R ^ 6 ≤ a ^ 3`. -/
theorem maximalIdeal_pow_six_le_cube_of_length_quotient_le_two
    {R : Type*} [CommRing R] [IsLocalRing R] {a : Ideal R}
    (hlen : Module.length R (R ⧸ a) ≤ 2) :
    maximalIdeal R ^ 6 ≤ a ^ 3 :=
  pow_two_mul_le_pow_of_length_quotient_le_two hlen 3

end LengthPowerContainment

section CotangentColength

private lemma eq_of_le_of_length_quotient_eq {R : Type*} [CommRing R] {J K : Ideal R}
    (hJK : J ≤ K) (hfin : Module.length R (R ⧸ K) ≠ ⊤)
    (heq : Module.length R (R ⧸ J) = Module.length R (R ⧸ K)) : J = K := by
  refine le_antisymm hJK fun x hxK ↦ ?_
  have hinj := TauCeti.injective_of_surjective_of_length_eq
    (Submodule.factor_surjective hJK) hfin heq
  have hfx : Submodule.factor hJK (Ideal.Quotient.mk J x) = Submodule.factor hJK 0 := by
    change Ideal.Quotient.mk K x = Ideal.Quotient.mk K 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxK, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj hfx)

private lemma restrictScalars_map_toCotangentSpace {R : Type*} [CommRing R] [IsLocalRing R]
    (a : Ideal R) :
    ((Submodule.comap (maximalIdeal R).subtype a).map (toCotangentSpace R)).restrictScalars R =
      (Submodule.comap (maximalIdeal R).subtype a).map (maximalIdeal R).toCotangent := by
  ext x
  simp [Submodule.mem_map, toCotangentSpace_apply]

/-- **Cotangent-space colength formula**: in a Noetherian local ring `(R, 𝔪)`, if an ideal `a`
satisfies `𝔪 ^ 2 ≤ a ≤ 𝔪`, then `dim_{κ(R)} (CotangentSpace R ⧸ V) + 1 = length_R (R ⧸ a)`,
where `V` is the image of `a` in `CotangentSpace R`. -/
theorem finrank_quotient_map_toCotangentSpace_add_one
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {a : Ideal R} (hsq : maximalIdeal R ^ 2 ≤ a) (hle : a ≤ maximalIdeal R) :
    (Module.finrank (ResidueField R)
      (CotangentSpace R ⧸
        (Submodule.comap (maximalIdeal R).subtype a).map (toCotangentSpace R)) + 1 : ℕ∞) =
      Module.length R (R ⧸ a) := by
  let S : Submodule R (maximalIdeal R) := Submodule.comap (maximalIdeal R).subtype a
  let V : Submodule (ResidueField R) (CotangentSpace R) := S.map (toCotangentSpace R)
  have hadd : Module.length R (R ⧸ a) =
      Module.length R (↥(maximalIdeal R) ⧸ S) + Module.length R (R ⧸ maximalIdeal R) :=
    TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hle
  rw [Ideal.length_quotient_eq_one (maximalIdeal R)] at hadd
  let g : ↥(maximalIdeal R) →ₗ[R] (CotangentSpace R ⧸ V.restrictScalars R) :=
    (V.restrictScalars R).mkQ ∘ₗ (maximalIdeal R).toCotangent
  have hg_surj : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (maximalIdeal R).toCotangent_surjective
  have hg_ker : LinearMap.ker g = S := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, restrictScalars_map_toCotangentSpace]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hsub : ((x - y : maximalIdeal R) : R) ∈ maximalIdeal R ^ 2 := by
        rw [← Ideal.toCotangent_eq_zero, map_sub, hyx, sub_self]
      have hdiff : (x : R) - (y : R) ∈ a := hsq hsub
      have hy_a : (y : R) ∈ a := hy
      have hx_a : (x : R) ∈ a := by simpa using a.add_mem hdiff hy_a
      exact hx_a
    · intro hx
      exact Submodule.mem_map_of_mem hx
  have e1 : (↥(maximalIdeal R) ⧸ S) ≃ₗ[R] (CotangentSpace R ⧸ V.restrictScalars R) :=
    (Submodule.quotEquivOfEq S (LinearMap.ker g) hg_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective g hg_surj)
  have e2 : (CotangentSpace R ⧸ V) ≃ₗ[R] (CotangentSpace R ⧸ V.restrictScalars R) :=
    (Submodule.Quotient.restrictScalarsEquiv R V).symm
  have hquot_len : Module.length R (CotangentSpace R ⧸ V) =
      Module.finrank (ResidueField R) (CotangentSpace R ⧸ V) := by
    rw [Module.length_eq_of_surjective (S := R) (R := ResidueField R) (M := CotangentSpace R ⧸ V)
      IsLocalRing.residue_surjective, Module.length_eq_finrank]
  rw [hadd, e1.length_eq, ← e2.length_eq, hquot_len]

/-- In a Noetherian local ring `(R, 𝔪)`, the quotient by `𝔪 ^ 2` has length
`𝔪.spanFinrank + 1`. -/
theorem length_quotient_maximalIdeal_sq
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (R ⧸ maximalIdeal R ^ 2) = ((maximalIdeal R).spanFinrank + 1 : ℕ) := by
  have hsq : maximalIdeal R ^ 2 ≤ maximalIdeal R := Ideal.pow_le_self (by norm_num)
  have hform := finrank_quotient_map_toCotangentSpace_add_one (R := R) le_rfl hsq
  have hV_bot : (Submodule.comap (maximalIdeal R).subtype (maximalIdeal R ^ 2)).map
      (toCotangentSpace R) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot, toCotangentSpace_apply, Ideal.toCotangent_eq_zero]
    exact hx
  rw [hV_bot] at hform
  have e : (CotangentSpace R ⧸
      (⊥ : Submodule (ResidueField R) (CotangentSpace R))) ≃ₗ[ResidueField R]
      CotangentSpace R := Submodule.quotEquivOfEqBot ⊥ rfl
  rw [e.finrank_eq, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hform
  simpa using hform.symm

/-- In any local ring `(R, 𝔪)`, an ideal `a` with `Module.length R (R ⧸ a) = 2` satisfies
`a < maximalIdeal R`. -/
theorem lt_maximalIdeal_of_length_quotient_eq_two
    {R : Type*} [CommRing R] [IsLocalRing R] {a : Ideal R}
    (hlen : Module.length R (R ⧸ a) = 2) :
    a < maximalIdeal R := by
  have hnontriv : Nontrivial (R ⧸ a) := Module.length_pos_iff.mp (by rw [hlen]; norm_num)
  have ha_ne_top : a ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp hnontriv
  refine lt_of_le_of_ne (le_maximalIdeal ha_ne_top) fun heq ↦ ?_
  rw [heq, Ideal.length_quotient_eq_one] at hlen
  norm_num at hlen

/-- In a Noetherian local ring `(R, 𝔪)`, any ideal `a` with `Module.length R (R ⧸ a) = 2` forces
`1 ≤ (maximalIdeal R).spanFinrank` (in particular, `R` is not a field). -/
theorem one_le_spanFinrank_maximalIdeal_of_length_quotient_eq_two
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {a : Ideal R}
    (hlen : Module.length R (R ⧸ a) = 2) :
    1 ≤ (maximalIdeal R).spanFinrank := by
  by_contra! hlt
  have hzero : (maximalIdeal R).spanFinrank = 0 := Nat.lt_one_iff.mp hlt
  have hm_bot : maximalIdeal R = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp hzero
  have ha_lt := lt_maximalIdeal_of_length_quotient_eq_two hlen
  rw [hm_bot] at ha_lt
  exact not_lt_bot ha_lt

/-- In a Noetherian local ring `(R, 𝔪)` and for `a : Ideal R` with `Module.length R (R ⧸ a) = 2`,
strict inclusion `𝔪 ^ 2 < a` holds if and only if `2 ≤ 𝔪.spanFinrank` (equivalently, `R` has
embedding dimension at least `2`). -/
theorem maximalIdeal_sq_lt_iff_two_le_spanFinrank_of_length_quotient_eq_two
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {a : Ideal R}
    (hlen : Module.length R (R ⧸ a) = 2) :
    maximalIdeal R ^ 2 < a ↔ 2 ≤ (maximalIdeal R).spanFinrank := by
  have hle : maximalIdeal R ^ 2 ≤ a := maximalIdeal_sq_le_of_length_quotient_le_two hlen.le
  have h1 : 1 ≤ (maximalIdeal R).spanFinrank :=
    one_le_spanFinrank_maximalIdeal_of_length_quotient_eq_two hlen
  have hfin : Module.length R (R ⧸ a) ≠ ⊤ := by
    rw [hlen]
    exact ENat.ofNat_ne_top 2
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq]
  constructor
  · intro hne
    by_contra! hlt
    have hspan : (maximalIdeal R).spanFinrank = 1 := by omega
    refine hne (eq_of_le_of_length_quotient_eq hle hfin ?_)
    rw [length_quotient_maximalIdeal_sq, hspan, hlen]
    norm_num
  · intro h2 heq
    have hlen2 : Module.length R (R ⧸ maximalIdeal R ^ 2) = 2 := by rw [heq, hlen]
    rw [length_quotient_maximalIdeal_sq] at hlen2
    have hnat : (maximalIdeal R).spanFinrank + 1 = 2 := by exact_mod_cast hlen2
    omega

end CotangentColength

end IsLocalRing

namespace IsRegularLocalRing

open IsLocalRing

section ColengthStructure

/-- In a regular local ring `(T, 𝔪)`, an ideal `a` with `Module.length T (T ⧸ a) = 2` strictly
contains `𝔪 ^ 2` if and only if `2 ≤ ringKrullDim T`. -/
theorem maximalIdeal_sq_lt_iff_two_le_ringKrullDim_of_length_quotient_eq_two
    {T : Type*} [CommRing T] [IsRegularLocalRing T] {a : Ideal T}
    (hlen : Module.length T (T ⧸ a) = 2) :
    maximalIdeal T ^ 2 < a ↔ 2 ≤ ringKrullDim T := by
  rw [maximalIdeal_sq_lt_iff_two_le_spanFinrank_of_length_quotient_eq_two hlen,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := T)]
  norm_cast

/-- Every regular local ring `(T, 𝔪)` admits a tuple `x : Fin (maximalIdeal T).spanFinrank → T`
generating `maximalIdeal T` such that `List.ofFn x` is both a regular sequence and a list system of
parameters of `T`. -/
theorem exists_isRegular_isListSystemOfParameters_maximalIdeal
    (T : Type*) [CommRing T] [IsRegularLocalRing T] :
    ∃ x : Fin (maximalIdeal T).spanFinrank → T,
      Ideal.ofList (List.ofFn x) = maximalIdeal T ∧
      RingTheory.Sequence.IsRegular T (List.ofFn x) ∧
      IsLocalRing.IsListSystemOfParameters T (List.ofFn x) := by
  classical
  have hfin : Module.finrank (ResidueField T) (CotangentSpace T) = (maximalIdeal T).spanFinrank :=
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace (R := T)).symm
  let b : Module.Basis (Fin (maximalIdeal T).spanFinrank) (ResidueField T) (CotangentSpace T) :=
    (Module.finBasis (ResidueField T) (CotangentSpace T)).reindex (finCongr hfin)
  choose x' hx' using fun i : Fin (maximalIdeal T).spanFinrank ↦
    (maximalIdeal T).toCotangent_surjective (b i)
  let x : Fin (maximalIdeal T).spanFinrank → T := fun i ↦ (x' i : T)
  have hx_max : ∀ i, x i ∈ maximalIdeal T := fun i ↦ (x' i).property
  have hli : LinearIndependent (ResidueField T)
      (fun i ↦ (maximalIdeal T).toCotangent ⟨x i, hx_max i⟩) := by
    convert b.linearIndependent using 1
    ext i
    exact hx' i
  have hcot_span : Submodule.span (ResidueField T)
      ((maximalIdeal T).toCotangent '' Set.range x') = ⊤ := by
    have hrange : (maximalIdeal T).toCotangent '' Set.range x' = Set.range b := by
      ext v
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hx' i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨x' i, ⟨i, rfl⟩, hx' i⟩
    rw [hrange, b.span_eq]
  have hsub_span : Submodule.span T (Set.range x') = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hcot_span
  have hofList : Ideal.ofList (List.ofFn x) = maximalIdeal T := by
    rw [Ideal.ofList_ofFn]
    have hmap := congrArg (Submodule.map (maximalIdeal T).subtype) hsub_span
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype] at hmap
  refine ⟨x, hofList, isRegular_ofFn_of_linearIndependent_cotangentSpace x hx_max hli, ?_⟩
  exact isListSystemOfParameters_of_ofList_eq_maximalIdeal hofList (by simp)

private lemma exists_cotangent_basis_of_length_quotient_eq_two
    {T : Type*} [CommRing T] [IsRegularLocalRing T] {a : Ideal T}
    (hlen : Module.length T (T ⧸ a) = 2) :
    ∃ (x₀ : T) (y : Fin ((maximalIdeal T).spanFinrank - 1) → T)
      (hy_max : ∀ i, y i ∈ maximalIdeal T),
      x₀ ∈ maximalIdeal T ∧
      x₀ ∉ maximalIdeal T ^ 2 ∧
      (∀ i, y i ∈ a) ∧
      LinearIndependent (ResidueField T)
        (fun i ↦ (maximalIdeal T).toCotangent ⟨y i, hy_max i⟩) ∧
      Ideal.ofList (x₀ :: List.ofFn y) = maximalIdeal T ∧
      RingTheory.Sequence.IsRegular T (x₀ :: List.ofFn y) ∧
      IsLocalRing.IsListSystemOfParameters T (x₀ :: List.ofFn y) := by
  classical
  have ha_lt : a < maximalIdeal T := lt_maximalIdeal_of_length_quotient_eq_two hlen
  have hsq_le : maximalIdeal T ^ 2 ≤ a := maximalIdeal_sq_le_of_length_quotient_le_two hlen.le
  have h1_le : 1 ≤ (maximalIdeal T).spanFinrank :=
    one_le_spanFinrank_maximalIdeal_of_length_quotient_eq_two hlen
  set m : ℕ := (maximalIdeal T).spanFinrank - 1
  have hm_succ : m + 1 = (maximalIdeal T).spanFinrank := Nat.sub_add_cancel h1_le
  let V : Submodule (ResidueField T) (CotangentSpace T) :=
    (Submodule.comap (maximalIdeal T).subtype a).map (toCotangentSpace T)
  have hcot_form := finrank_quotient_map_toCotangentSpace_add_one hsq_le ha_lt.le
  rw [hlen] at hcot_form
  have hfin_Q : Module.finrank (ResidueField T) (CotangentSpace T ⧸ V) = 1 := by
    have hnat : Module.finrank (ResidueField T) (CotangentSpace T ⧸ V) + 1 = 2 := by
      exact_mod_cast hcot_form
    omega
  have hfin_V : Module.finrank (ResidueField T) V = m := by
    have hsum := Submodule.finrank_quotient_add_finrank V
    rw [hfin_Q, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hsum
    omega
  let bV : Module.Basis (Fin m) (ResidueField T) V :=
    (Module.finBasis (ResidueField T) V).reindex (finCongr hfin_V)
  have hy_exists : ∀ i : Fin m, ∃ t : maximalIdeal T,
      (t : T) ∈ a ∧ (maximalIdeal T).toCotangent t = (bV i : CotangentSpace T) := by
    intro i
    have hmem : (bV i : CotangentSpace T) ∈ V := (bV i).property
    simpa only [V, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      toCotangentSpace_apply] using hmem
  choose y' hy'_a hy'_cot using hy_exists
  let y : Fin m → T := fun i ↦ (y' i : T)
  have hy_a : ∀ i, y i ∈ a := hy'_a
  have hy_max : ∀ i, y i ∈ maximalIdeal T := fun i ↦ (y' i).property
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have : Subsingleton (CotangentSpace T ⧸ V) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    rw [Module.finrank_zero_of_subsingleton] at hfin_Q
    norm_num at hfin_Q
  have hw_ex : ∃ w : CotangentSpace T, w ∉ V := by
    by_contra! hall
    exact hV_ne_top (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨w, hw_not⟩ := hw_ex
  obtain ⟨x₀', hx₀'_cot⟩ := (maximalIdeal T).toCotangent_surjective w
  let x₀ : T := (x₀' : T)
  have hx₀_max : x₀ ∈ maximalIdeal T := x₀'.property
  have hx₀_not_sq : x₀ ∉ maximalIdeal T ^ 2 := by
    intro hxsq
    have hw0 : w = 0 := hx₀'_cot.symm.trans ((Ideal.toCotangent_eq_zero _ x₀').mpr hxsq)
    exact hw_not (hw0 ▸ V.zero_mem)
  let u : Fin (m + 1) → T := Fin.cons x₀ y
  have hu_max : ∀ j : Fin (m + 1), u j ∈ maximalIdeal T :=
    Fin.cases hx₀_max hy_max
  have hli : LinearIndependent (ResidueField T)
      (fun j : Fin (m + 1) ↦ (maximalIdeal T).toCotangent ⟨u j, hu_max j⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsplit : c 0 • w + ∑ i : Fin m, c i.succ • (bV i : CotangentSpace T) = 0 := by
      rw [Fin.sum_univ_succ] at hc
      have h0 : (maximalIdeal T).toCotangent ⟨u 0, hu_max 0⟩ = w := hx₀'_cot
      have hs : ∀ i : Fin m, (maximalIdeal T).toCotangent ⟨u i.succ, hu_max i.succ⟩ =
          (bV i : CotangentSpace T) := fun i ↦ hy'_cot i
      simpa only [h0, hs] using hc
    have hsum_V : ∑ i : Fin m, c i.succ • (bV i : CotangentSpace T) ∈ V :=
      V.sum_mem fun i _ ↦ V.smul_mem _ (bV i).property
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hsm : c 0 • w ∈ V := by
        have hneg : c 0 • w = -(∑ i : Fin m, c i.succ • (bV i : CotangentSpace T)) :=
          eq_neg_of_add_eq_zero_left hsplit
        exact hneg ▸ V.neg_mem hsum_V
      have hw_mem : w ∈ V := by
        simpa [hne] using V.smul_mem (c 0)⁻¹ hsm
      exact hw_not hw_mem
    have hsum0 : ∑ i : Fin m, c i.succ • (bV i : CotangentSpace T) = 0 := by
      simpa [hc0] using hsplit
    have hc_succ : ∀ i : Fin m, c i.succ = 0 := by
      have hsumV : ∑ i : Fin m, c i.succ • bV i = 0 :=
        Subtype.ext (by simpa [V.coe_sum] using hsum0)
      exact Fintype.linearIndependent_iff.mp bV.linearIndependent _ hsumV
    refine Fin.cases hc0 hc_succ j
  have hcard : Fintype.card (Fin (m + 1)) =
      Module.finrank (ResidueField T) (CotangentSpace T) := by
    rw [Fintype.card_fin, hm_succ, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  have hcot_top : Submodule.span (ResidueField T)
      ((maximalIdeal T).toCotangent '' Set.range fun j ↦ ⟨u j, hu_max j⟩) = ⊤ := by
    rw [← Set.range_comp]
    exact hli.span_eq_top_of_card_eq_finrank hcard
  have hsub_top : Submodule.span T (Set.range fun j : Fin (m + 1) ↦
      (⟨u j, hu_max j⟩ : maximalIdeal T)) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hcot_top
  have hspan_u : Ideal.span (Set.range u) = maximalIdeal T := by
    have hmap := congrArg (Submodule.map (maximalIdeal T).subtype) hsub_top
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype] at hmap
  have hlist_u : x₀ :: List.ofFn y = List.ofFn u := by
    simp [u]
  have hofList_u : Ideal.ofList (x₀ :: List.ofFn y) = maximalIdeal T := by
    rw [hlist_u, Ideal.ofList_ofFn, hspan_u]
  have hreg_u : RingTheory.Sequence.IsRegular T (x₀ :: List.ofFn y) := by
    rw [hlist_u]
    exact isRegular_ofFn_of_linearIndependent_cotangentSpace u hu_max hli
  have hsop_u : IsLocalRing.IsListSystemOfParameters T (x₀ :: List.ofFn y) :=
    isListSystemOfParameters_of_ofList_eq_maximalIdeal hofList_u (by simp [hm_succ])
  have hli_y : LinearIndependent (ResidueField T)
      (fun i : Fin m ↦ (maximalIdeal T).toCotangent ⟨y i, hy_max i⟩) :=
    hli.comp Fin.succ (fun a b hab ↦ by simpa using hab)
  exact ⟨x₀, y, hy_max, hx₀_max, hx₀_not_sq, hy_a, hli_y, hofList_u, hreg_u, hsop_u⟩

/-- **Structure of colength-`2` ideals in a regular local ring**: if `(T, 𝔪)` is a regular local
ring and `a : Ideal T` satisfies `Module.length T (T ⧸ a) = 2`, then there exist
`x₀ ∈ 𝔪 \ 𝔪 ^ 2` and `y : Fin (𝔪.spanFinrank - 1) → T` with `y i ∈ a` such that:

* `x₀ :: List.ofFn y` is a regular system of parameters generating `𝔪` (both `IsRegular` and
  `IsListSystemOfParameters`), and
* `rs := x₀ ^ 2 :: List.ofFn y` generates `a`, forms a regular sequence in `T`, and forms a list
  system of parameters of `T`. -/
theorem exists_regularSystem_of_length_quotient_eq_two
    {T : Type*} [CommRing T] [IsRegularLocalRing T] {a : Ideal T}
    (hlen : Module.length T (T ⧸ a) = 2) :
    ∃ (x₀ : T) (y : Fin ((maximalIdeal T).spanFinrank - 1) → T),
      x₀ ∈ maximalIdeal T ∧
      x₀ ∉ maximalIdeal T ^ 2 ∧
      (∀ i, y i ∈ a) ∧
      Ideal.ofList (x₀ :: List.ofFn y) = maximalIdeal T ∧
      Ideal.ofList (x₀ ^ 2 :: List.ofFn y) = a ∧
      RingTheory.Sequence.IsRegular T (x₀ :: List.ofFn y) ∧
      IsLocalRing.IsListSystemOfParameters T (x₀ :: List.ofFn y) ∧
      RingTheory.Sequence.IsRegular T (x₀ ^ 2 :: List.ofFn y) ∧
      IsLocalRing.IsListSystemOfParameters T (x₀ ^ 2 :: List.ofFn y) := by
  have ha_lt : a < maximalIdeal T := lt_maximalIdeal_of_length_quotient_eq_two hlen
  have hsq_le : maximalIdeal T ^ 2 ≤ a := maximalIdeal_sq_le_of_length_quotient_le_two hlen.le
  have h1_le : 1 ≤ (maximalIdeal T).spanFinrank :=
    one_le_spanFinrank_maximalIdeal_of_length_quotient_eq_two hlen
  set m : ℕ := (maximalIdeal T).spanFinrank - 1
  have hm_succ : m + 1 = (maximalIdeal T).spanFinrank := Nat.sub_add_cancel h1_le
  obtain ⟨x₀, y, hy_max, hx₀_max, hx₀_not_sq, hy_a, hli_y, hofList_u, hreg_u, hsop_u⟩ :=
    exists_cotangent_basis_of_length_quotient_eq_two hlen
  let rs : List T := x₀ ^ 2 :: List.ofFn y
  have hrs_le : Ideal.ofList rs ≤ a := by
    rw [Ideal.ofList_cons, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.ofList_ofFn,
      Ideal.span_le]
    refine ⟨hsq_le (by rw [sq, sq]; exact Ideal.mul_mem_mul hx₀_max hx₀_max), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hy_a i
  let J : Ideal T := Ideal.span (Set.range y)
  let Tbar := T ⧸ J
  let π : T →+* Tbar := Ideal.Quotient.mk J
  have hreg_Tbar : IsRegularLocalRing Tbar :=
    quotient_of_linearIndependent_cotangentSpace y hy_max hli_y
  have hdim_Tbar : ringKrullDim Tbar = 1 := by
    have hdim := ringKrullDim_quotient_of_linearIndependent_cotangentSpace y hy_max hli_y
    rw [Fintype.card_fin] at hdim
    have hsub : (maximalIdeal T).spanFinrank - m = 1 := by omega
    rw [hdim, hsub, Nat.cast_one]
  have hdvr_Tbar : IsDiscreteValuationRing Tbar :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hdim_Tbar
  have hmax_T_eq : maximalIdeal T = J ⊔ Ideal.span (Set.range fun _ : Unit ↦ x₀) := by
    rw [← hofList_u, Ideal.ofList_cons, Ideal.ofList_ofFn, sup_comm]
    congr 2
    ext z
    simp
  have hmax_Tbar : maximalIdeal Tbar = Ideal.span {π x₀} := by
    have hq := TauCeti.IsLocalRing.maximalIdeal_quotient_eq_span_range hmax_T_eq
    rw [hq]
    congr 1
    ext z
    simp [π, eq_comm]
  have hsq_Tbar : maximalIdeal Tbar ^ 2 = Ideal.span {π (x₀ ^ 2)} := by
    rw [hmax_Tbar, Ideal.span_singleton_pow, map_pow]
  have hlen_Tbar : Module.length Tbar (Tbar ⧸ Ideal.span {π (x₀ ^ 2)}) = 2 := by
    rw [← hsq_Tbar]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal Tbar 2
  have hJ_le_rs : J ≤ Ideal.ofList rs := by
    rw [Ideal.ofList_cons, Ideal.ofList_ofFn]
    exact le_sup_right
  have hmap_rs : Ideal.map π (Ideal.ofList rs) = Ideal.span {π (x₀ ^ 2)} := by
    rw [Ideal.ofList_cons, Ideal.ofList_ofFn, Ideal.map_sup, Ideal.map_quotient_self,
      sup_bot_eq, Ideal.map_span, Set.image_singleton]
  have e_double : (Tbar ⧸ Ideal.map π (Ideal.ofList rs)) ≃ₐ[T] (T ⧸ Ideal.ofList rs) :=
    DoubleQuot.quotQuotEquivQuotOfLEₐ T hJ_le_rs
  have hlen_rs : Module.length T (T ⧸ Ideal.ofList rs) = 2 := by
    rw [← e_double.toLinearEquiv.length_eq,
      Module.length_eq_of_surjective (S := T) (R := Tbar)
        (M := Tbar ⧸ Ideal.map π (Ideal.ofList rs)) Ideal.Quotient.mk_surjective,
      hmap_rs, hlen_Tbar]
  have hofList_rs : Ideal.ofList rs = a := by
    refine IsLocalRing.eq_of_le_of_length_quotient_eq hrs_le ?_ (hlen_rs.trans hlen.symm)
    rw [hlen]
    exact ENat.ofNat_ne_top 2
  let e : Fin (x₀ :: List.ofFn y).length → ℕ := Fin.cases 2 (fun _ ↦ 1)
  have he_pos : ∀ i, e i ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [e]
    · intro j
      simp [e]
  have hrs_pow : rs = RingTheory.Sequence.powList (x₀ :: List.ofFn y) e := by
    rw [RingTheory.Sequence.powList_cons]
    have htail : RingTheory.Sequence.powList (List.ofFn y) (fun i ↦ e i.succ) = List.ofFn y := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp [e]
    rw [htail]
    rfl
  have hreg_rs : RingTheory.Sequence.IsRegular T rs := by
    rw [hrs_pow]
    exact (RingTheory.Sequence.isRegular_powList_iff T (x₀ :: List.ofFn y) he_pos).mpr hreg_u
  have hsop_rs : IsLocalRing.IsListSystemOfParameters T rs := by
    rw [isListSystemOfParameters_iff_radical_and_length_le, hofList_rs]
    have hrad : a.radical = maximalIdeal T :=
      le_antisymm ((maximalIdeal.isMaximal T).isPrime.isRadical.radical_le_iff.mpr ha_lt.le) <| by
        rw [← (maximalIdeal.isMaximal T).isPrime.radical, ← Ideal.radical_pow (maximalIdeal T)
          (by norm_num : 2 ≠ 0)]
        exact Ideal.radical_mono hsq_le
    refine ⟨hrad, ?_⟩
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := T)]
    simpa [rs, m] using congrArg (Nat.cast (R := WithBot ℕ∞)) hm_succ |>.le
  exact ⟨x₀, y, hx₀_max, hx₀_not_sq, hy_a, hofList_u, hofList_rs, hreg_u, hsop_u,
    hreg_rs, hsop_rs⟩

/-- **Unified structure theorem for ideals of colength `1` or `2` in a regular local ring**:
if `(T, 𝔪)` is a regular local ring and `a : Ideal T` satisfies
`1 ≤ Module.length T (T ⧸ a) ≤ 2`, then there exists a tuple `x : Fin 𝔪.spanFinrank → T` generating
`a` such that `List.ofFn x` is both a regular sequence and a list system of parameters of `T`. -/
theorem exists_isRegular_isListSystemOfParameters_of_length_quotient_le_two
    {T : Type*} [CommRing T] [IsRegularLocalRing T] {a : Ideal T}
    (h1 : 1 ≤ Module.length T (T ⧸ a)) (h2 : Module.length T (T ⧸ a) ≤ 2) :
    ∃ x : Fin (maximalIdeal T).spanFinrank → T,
      Ideal.ofList (List.ofFn x) = a ∧
      RingTheory.Sequence.IsRegular T (List.ofFn x) ∧
      IsLocalRing.IsListSystemOfParameters T (List.ofFn x) := by
  have hcases : Module.length T (T ⧸ a) = 1 ∨ Module.length T (T ⧸ a) = 2 := by
    have hne_top : Module.length T (T ⧸ a) ≠ ⊤ := ne_top_of_le_ne_top (ENat.ofNat_ne_top 2) h2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hn] at h1 h2 ⊢
    have h1' : 1 ≤ n := by exact_mod_cast h1
    have h2' : n ≤ 2 := by exact_mod_cast h2
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with hlen1 | hlen2
  · have ha_max : a = maximalIdeal T :=
      eq_maximalIdeal (Ideal.isMaximal_def.mpr
        (isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp hlen1)))
    obtain ⟨x, hx_span, hx_reg, hx_sop⟩ :=
      exists_isRegular_isListSystemOfParameters_maximalIdeal T
    exact ⟨x, hx_span.trans ha_max.symm, hx_reg, hx_sop⟩
  · obtain ⟨x₀, y, _, _, _, _, hofList, _, _, hreg, hsop⟩ :=
      exists_regularSystem_of_length_quotient_eq_two hlen2
    have h1_le : 1 ≤ (maximalIdeal T).spanFinrank :=
      one_le_spanFinrank_maximalIdeal_of_length_quotient_eq_two hlen2
    have hm_succ : ((maximalIdeal T).spanFinrank - 1) + 1 = (maximalIdeal T).spanFinrank :=
      Nat.sub_add_cancel h1_le
    let f := Fin.cons (x₀ ^ 2) y ∘ Fin.cast hm_succ.symm
    have hf_list : List.ofFn f = x₀ ^ 2 :: List.ofFn y := by
      have hcast : List.ofFn f = List.ofFn (Fin.cons (x₀ ^ 2) y) := by
        refine List.ext_getElem (by simp [hm_succ]) fun i hi₁ hi₂ ↦ ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]
        rfl
      rw [hcast, List.ofFn_succ]
      simp
    exact ⟨f, by rwa [hf_list], by rwa [hf_list], by rwa [hf_list]⟩

/-- Positive-length specialization of
`IsRegularLocalRing.exists_isRegular_isListSystemOfParameters_of_length_quotient_le_two`: when
`¬ IsField T` (equivalently `1 ≤ ringKrullDim T`), every ideal `a` with `1 ≤ length_T (T ⧸ a) ≤ 2`
is generated by a regular system of parameters of positive length `n ≥ 1`. -/
theorem exists_pos_isRegular_isListSystemOfParameters_of_length_quotient_le_two
    {T : Type*} [CommRing T] [IsRegularLocalRing T] (hT : ¬ IsField T) {a : Ideal T}
    (h1 : 1 ≤ Module.length T (T ⧸ a)) (h2 : Module.length T (T ⧸ a) ≤ 2) :
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → T,
      Ideal.ofList (List.ofFn x) = a ∧
      RingTheory.Sequence.IsRegular T (List.ofFn x) ∧
      IsLocalRing.IsListSystemOfParameters T (List.ofFn x) := by
  obtain ⟨x, hx_span, hx_reg, hx_sop⟩ :=
    exists_isRegular_isListSystemOfParameters_of_length_quotient_le_two h1 h2
  have hpos : 1 ≤ (maximalIdeal T).spanFinrank := by
    by_contra! hlt
    have hzero : (maximalIdeal T).spanFinrank = 0 := Nat.lt_one_iff.mp hlt
    have hm_bot : maximalIdeal T = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal T).fg_of_isNoetherianRing).mp hzero
    exact hT (isField_iff_maximalIdeal_eq.mpr hm_bot)
  exact ⟨(maximalIdeal T).spanFinrank, hpos, x, hx_span, hx_reg, hx_sop⟩

end ColengthStructure

section Witnesses

private theorem length_quotient_iteratedPowerSeries_rat_X_pow_C_X (k : ℕ) :
    let R := PowerSeries (PowerSeries ℚ)
    Module.length R (R ⧸ Ideal.span {(PowerSeries.X : R) ^ k, PowerSeries.C PowerSeries.X}) =
      k := by
  let R := PowerSeries (PowerSeries ℚ)
  let t : PowerSeries ℚ := PowerSeries.X
  let J : Ideal R := Ideal.span {PowerSeries.C t}
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have ht_max : t ∈ maximalIdeal (PowerSeries ℚ) :=
    TauCeti.PowerSeries.X_mem_maximalIdeal (R := ℚ)
  have hCt_max : PowerSeries.C t ∈ maximalIdeal R := by
    rw [PowerSeries.mem_maximalIdeal_iff_constantCoeff, PowerSeries.constantCoeff_C]
    exact ht_max
  have hCt_not_sq : PowerSeries.C t ∉ maximalIdeal R ^ 2 := by
    intro hsq
    have hmap : PowerSeries.constantCoeff (PowerSeries.C t) ∈
        (maximalIdeal R ^ 2).map PowerSeries.constantCoeff := Ideal.mem_map_of_mem _ hsq
    rw [PowerSeries.constantCoeff_C, Ideal.map_pow] at hmap
    have hle : (maximalIdeal R).map PowerSeries.constantCoeff ≤ maximalIdeal (PowerSeries ℚ) := by
      rw [Ideal.map_le_iff_le_comap, ← TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff]
    have ht_sq : t ∈ maximalIdeal (PowerSeries ℚ) ^ 2 :=
      Ideal.pow_right_mono hle 2 hmap
    exact MvPowerSeries.X_notMem_maximalIdeal_sq ℚ () ht_sq
  have hreg_J : IsRegularLocalRing (R ⧸ J) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hCt_max hCt_not_sq
  have hCt_ne : PowerSeries.C t ≠ (0 : R) := fun h ↦
    PowerSeries.X_ne_zero (R := ℚ) (by simpa [t] using congrArg PowerSeries.constantCoeff h)
  have hspan_add : (maximalIdeal (R ⧸ J)).spanFinrank + 1 = (maximalIdeal R).spanFinrank :=
    TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hCt_ne
  have hspan_R : (maximalIdeal R).spanFinrank = 2 := by
    have hdim := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := PowerSeries ℚ)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at hdim
    exact_mod_cast hdim
  have hdim_J : ringKrullDim (R ⧸ J) = 1 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ J)]
    have h1 : (maximalIdeal (R ⧸ J)).spanFinrank = 1 := by omega
    rw [h1, Nat.cast_one]
  have hdvr_J : IsDiscreteValuationRing (R ⧸ J) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hdim_J
  have hmax_R : maximalIdeal R = J ⊔ Ideal.span (Set.range fun _ : Unit ↦ (PowerSeries.X : R)) := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (PowerSeries.irreducible_X (R := ℚ))]
    refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
    · intro f hf
      rcases hf with rfl | rfl
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩)
    · intro f hf
      rcases hf with rfl
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨u, rfl⟩
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hmax_J : maximalIdeal (R ⧸ J) = Ideal.span {π PowerSeries.X} := by
    have hq := TauCeti.IsLocalRing.maximalIdeal_quotient_eq_span_range hmax_R
    rw [hq]
    congr 1
    ext z
    simp [π, eq_comm]
  let I : Ideal R := Ideal.span {(PowerSeries.X : R) ^ k, PowerSeries.C PowerSeries.X}
  have hJ_le : J ≤ I := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hmap_I : Ideal.map π I = maximalIdeal (R ⧸ J) ^ k := by
    rw [hmax_J, Ideal.span_singleton_pow, ← map_pow]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem π
        (Ideal.subset_span (Set.mem_insert _ _))))
    intro f hf
    rcases hf with rfl | rfl
    · exact Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)
    · change π (PowerSeries.C PowerSeries.X) ∈ Ideal.span {π ((PowerSeries.X : R) ^ k)}
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact zero_mem _
  have e : ((R ⧸ J) ⧸ Ideal.map π I) ≃ₐ[R] (R ⧸ I) :=
    DoubleQuot.quotQuotEquivQuotOfLEₐ R hJ_le
  change Module.length R (R ⧸ I) = k
  rw [← e.toLinearEquiv.length_eq,
    Module.length_eq_of_surjective (S := R) (R := R ⧸ J) (M := (R ⧸ J) ⧸ Ideal.map π I)
      Ideal.Quotient.mk_surjective, hmap_I]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R ⧸ J) k

/-- Concrete positive `[Nontrivial]` witness: in the two-dimensional regular local ring
`PowerSeries (PowerSeries ℚ)`, the ideal `(X ^ 2, C X)` has quotient length `2` (and nontrivial
quotient). -/
theorem length_quotient_iteratedPowerSeries_rat_X_sq_C_X :
    let R := PowerSeries (PowerSeries ℚ)
    let I : Ideal R := Ideal.span {(PowerSeries.X : R) ^ 2, PowerSeries.C PowerSeries.X}
    Nontrivial (R ⧸ I) ∧ Module.length R (R ⧸ I) = 2 := by
  have hlen := length_quotient_iteratedPowerSeries_rat_X_pow_C_X 2
  refine ⟨Module.length_pos_iff.mp (by rw [hlen]; norm_num), hlen⟩

/-- Concrete negative boundary `[Nontrivial]` witness: in `PowerSeries (PowerSeries ℚ)`, the ideal
`(X ^ 3, C X)` has quotient length `3 ≠ 2`. -/
theorem length_quotient_iteratedPowerSeries_rat_X_cube_C_X :
    let R := PowerSeries (PowerSeries ℚ)
    let I : Ideal R := Ideal.span {(PowerSeries.X : R) ^ 3, PowerSeries.C PowerSeries.X}
    Nontrivial (R ⧸ I) ∧ Module.length R (R ⧸ I) = 3 ∧ Module.length R (R ⧸ I) ≠ 2 := by
  have hlen := length_quotient_iteratedPowerSeries_rat_X_pow_C_X 3
  refine ⟨Module.length_pos_iff.mp (by rw [hlen]; norm_num), hlen, ?_⟩
  rw [hlen]
  norm_num

/-- Concrete negative inclusion witness: in `PowerSeries (PowerSeries ℚ)`, the colength-`3` ideal
`(X ^ 3, C X)` does not contain `maximalIdeal (PowerSeries (PowerSeries ℚ)) ^ 2`. -/
theorem not_maximalIdeal_sq_le_iteratedPowerSeries_rat_X_cube_C_X :
    let R := PowerSeries (PowerSeries ℚ)
    ¬ (maximalIdeal R ^ 2 ≤ Ideal.span {(PowerSeries.X : R) ^ 3, PowerSeries.C PowerSeries.X}) := by
  intro R hle
  have hX2 : (PowerSeries.X : R) ^ 2 ∈
      Ideal.span {(PowerSeries.X : R) ^ 3, PowerSeries.C PowerSeries.X} :=
    hle (by
      rw [sq, sq]
      exact Ideal.mul_mem_mul TauCeti.PowerSeries.X_mem_maximalIdeal
        TauCeti.PowerSeries.X_mem_maximalIdeal)
  let π₀ : R →+* PowerSeries ℚ := PowerSeries.map (PowerSeries.constantCoeff (R := ℚ))
  have hmap : π₀ ((PowerSeries.X : R) ^ 2) ∈
      (Ideal.span {(PowerSeries.X : R) ^ 3, PowerSeries.C PowerSeries.X}).map π₀ :=
    Ideal.mem_map_of_mem π₀ hX2
  have hmap_span : (Ideal.span {(PowerSeries.X : R) ^ 3, PowerSeries.C PowerSeries.X}).map π₀ =
      Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ 3} := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    have h1 : π₀ ((PowerSeries.X : R) ^ 3) = (PowerSeries.X : PowerSeries ℚ) ^ 3 := by
      rw [map_pow, PowerSeries.map_X]
    have h2 : π₀ (PowerSeries.C (PowerSeries.X : PowerSeries ℚ)) = 0 := by
      rw [PowerSeries.map_C, PowerSeries.constantCoeff_X, map_zero]
    rw [h1, h2, Set.pair_comm, Ideal.span_insert_zero]
  have hX2_eq : π₀ ((PowerSeries.X : R) ^ 2) = (PowerSeries.X : PowerSeries ℚ) ^ 2 := by
    rw [map_pow, PowerSeries.map_X]
  rw [hmap_span, hX2_eq, Ideal.mem_span_singleton] at hmap
  obtain ⟨g, hg⟩ := hmap
  have hmul : (PowerSeries.X : PowerSeries ℚ) ^ 2 * 1 =
      (PowerSeries.X : PowerSeries ℚ) ^ 2 * (PowerSeries.X * g) := by
    calc
      (PowerSeries.X : PowerSeries ℚ) ^ 2 * 1 = (PowerSeries.X : PowerSeries ℚ) ^ 2 := mul_one _
      _ = (PowerSeries.X : PowerSeries ℚ) ^ 3 * g := hg
      _ = (PowerSeries.X : PowerSeries ℚ) ^ 2 * (PowerSeries.X * g) := by ring
  have h1 : (1 : PowerSeries ℚ) = PowerSeries.X * g :=
    mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) hmul
  have hc := congrArg (PowerSeries.constantCoeff (R := ℚ)) h1
  simp at hc

/-- Dimension-`1` sharpness witness for
`IsLocalRing.maximalIdeal_sq_lt_iff_two_le_spanFinrank_of_length_quotient_eq_two`: in the
one-dimensional discrete valuation ring `PowerSeries ℚ`, `(X ^ 2)` has quotient length `2` and
equals `maximalIdeal (PowerSeries ℚ) ^ 2` (so strict inclusion `𝔪 ^ 2 < a` fails when
`𝔪.spanFinrank = 1`). -/
theorem length_quotient_powerSeries_rat_X_sq :
    let I : Ideal (PowerSeries ℚ) := Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ 2}
    Nontrivial (PowerSeries ℚ ⧸ I) ∧
      Module.length (PowerSeries ℚ) (PowerSeries ℚ ⧸ I) = 2 ∧
      maximalIdeal (PowerSeries ℚ) ^ 2 = I := by
  have hmax : maximalIdeal (PowerSeries ℚ) ^ 2 =
      Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ 2} := by
    rw [(PowerSeries.irreducible_X (R := ℚ)).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen : Module.length (PowerSeries ℚ)
      (PowerSeries ℚ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ 2}) = 2 := by
    rw [← hmax]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (PowerSeries ℚ) 2
  exact ⟨Module.length_pos_iff.mp (by rw [hlen]; norm_num), hlen, hmax⟩

/-- Dimension-`0` sharpness witness for
`exists_pos_isRegular_isListSystemOfParameters_of_length_quotient_le_two`: over the field `ℚ`, the
ideal `⊥` satisfies `1 ≤ length_ℚ (ℚ ⧸ ⊥) ≤ 2`, yet no positive-length tuple `x : Fin n → ℚ`
(`1 ≤ n`) can be a list system of parameters of `ℚ`. -/
theorem not_exists_pos_isListSystemOfParameters_rat :
    1 ≤ Module.length ℚ (ℚ ⧸ (⊥ : Ideal ℚ)) ∧
      Module.length ℚ (ℚ ⧸ (⊥ : Ideal ℚ)) ≤ 2 ∧
      ¬ ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℚ,
        IsLocalRing.IsListSystemOfParameters ℚ (List.ofFn x) := by
  have hlen1 : Module.length ℚ (ℚ ⧸ (⊥ : Ideal ℚ)) = 1 := by
    rw [← maximalIdeal_eq_bot (R := ℚ), Ideal.length_quotient_eq_one]
  refine ⟨by rw [hlen1], by rw [hlen1]; norm_num, ?_⟩
  rintro ⟨n, hn, x, hx_sop⟩
  have hdim := hx_sop.length_eq_ringKrullDim
  rw [List.length_ofFn, ringKrullDim_eq_zero_of_field] at hdim
  have hn0 : n = 0 := by exact_mod_cast hdim
  omega

end Witnesses

end IsRegularLocalRing
