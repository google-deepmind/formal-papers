module

public import PaperLib.NumberTheory.LocalField.TeichmullerSeries
public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.InertiaDegree

import Mathlib.RingTheory.AdicCompletion.RingHom
import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Characteristic Dichotomy and Complete Classification of Nonarchimedean Local Fields

Every nonarchimedean local field `K` has a finite residue field `𝓀[K] = 𝒪[K] ⧸ 𝓂[K]` whose ring
characteristic `p := residueChar K = ringChar 𝓀[K]` is prime. Comparing `ringChar K` with `p`
splits nonarchimedean local fields into two mutually exclusive families:

1. **Mixed characteristic `(0, p)`**: `CharZero K` (equivalently `(p : K) ≠ 0`), in which `p` has
   strictly positive normalized valuation `v_K(p) ≥ 1`, generates `𝓂[K] ^ v_K(p)` in `𝒪[K]`, and
   `K` admits a unique ring homomorphism `padicIntToIntegerRing K p : ℤ_[p] →+* 𝒪[K]` and a unique
   continuous field embedding `padicToLocalField K p : ℚ_[p] →+* K`. This embedding preserves and
   reflects `≤ᵥ` and endows `K` with a canonical `FinitePadicExtension K p` structure satisfying the
   fundamental degree identity `[K : ℚ_[p]] = e(K / ℚ_[p]) * [𝓀[K] : 𝔽_p] = v_K(p) * f_K`.
2. **Equal characteristic `(p, p)`**: `CharP K p` (equivalently `(p : K) = 0`), in which `K` is
   isomorphic as a topological ring (preserving and reflecting `≤ᵥ`) to the formal Laurent-series
   field `𝓀[K]⸨X⸩` via `laurentSeriesContinuousRingEquiv` from
   `PaperLib.NumberTheory.LocalField.TeichmullerSeries`.

Conversely, for every prime `p`, every finite extension of `ℚ_[p]` (equipped with its canonical
spectral-norm valuative topology) and every formal Laurent-series field `𝔽_q⸨X⸩` over a finite field
`𝔽_q` of characteristic `p` is a nonarchimedean local field realizing the mixed-characteristic and
equal-characteristic branches respectively.

## Main declarations

- `TauCeti.residueChar`, `TauCeti.prime_residueChar`, `TauCeti.fact_prime_residueChar`,
  `TauCeti.charP_residueField_residueChar`: prime residue characteristic `p = ringChar 𝓀[K]` of a
  nonarchimedean local field `K`.
- `TauCeti.residueChar_mem_maximalIdeal`, `TauCeti.normalizedAbsoluteValue_residueChar_lt_one`,
  `TauCeti.isTopologicallyNilpotent_residueChar_integer`,
  `TauCeti.isTopologicallyNilpotent_residueChar`: maximal-ideal membership, contractive absolute
  value, and topological nilpotence of `p` in `𝒪[K]` and `K`.
- `TauCeti.ringChar_eq_zero_or_residueChar`, `TauCeti.xor_charZero_charP_residueChar`,
  `TauCeti.charZero_iff_residueChar_ne_zero`, `TauCeti.charP_residueChar_iff_eq_zero`,
  `TauCeti.one_le_natCastValuation_residueChar`,
  `TauCeti.span_residueChar_eq_maximalIdeal_pow`: sharp characteristic dichotomy between mixed
  characteristic `(0, p)` and equal characteristic `(p, p)`.
- `TauCeti.padicIntToIntegerRing`, `TauCeti.eq_padicIntToIntegerRing`,
  `TauCeti.uniqueRingHomPadicIntIntegerRing`, `TauCeti.continuous_padicIntToIntegerRing`,
  `TauCeti.injective_padicIntToIntegerRing`: unique continuous ring homomorphism `ℤ_[p] →+* 𝒪[K]`
  (injective in characteristic zero).
- `TauCeti.padicToLocalField`, `TauCeti.continuous_padicToLocalField`,
  `TauCeti.eq_padicToLocalField_of_continuous`, `TauCeti.padicToLocalField_vle_iff`,
  `TauCeti.isClosedEmbedding_padicToLocalField`: unique continuous valuative field embedding
  `ℚ_[p] →+* K` in characteristic zero.
- `TauCeti.finitePadicExtensionOfCharZero`, `TauCeti.algebraMap_eq_padicToLocalField`,
  `TauCeti.finitePadicExtension_eq_ofCharZero`, `TauCeti.absoluteInertiaDegree`,
  `TauCeti.finrank_over_padic_eq`, `TauCeti.finrank_over_padic_eq_natCastValuation_mul_finrank`:
  canonical `FinitePadicExtension K p` structure, uniqueness of `FinitePadicExtension K p`, and
  fundamental degree identity `[K : ℚ_[p]] = v_K(p) * [𝓀[K] : ZMod p]`.
- `TauCeti.classification_dichotomy`, `TauCeti.mixed_char_realization_of_finiteExtension`,
  `TauCeti.equal_char_realization_laurentSeries`,
  `TauCeti.exists_nontrivial_mixed_char_witnesses`,
  `TauCeti.exists_nontrivial_equal_char_witness`,
  `TauCeti.not_nonempty_ringHom_padic_laurentSeries`: complete classification of nonarchimedean
  local fields, converse realizations, and `[Nontrivial]` witnesses separating the branches.

## References

* Chatchawan Panraksa, Pornrat Ruengrot, *Integrality of Averages of Roots of Unity and Perfect
  Isometries*, arXiv:2605.31161 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology ValuativeRel IsLocalRing
open scoped ContinuousRingEquiv LaurentSeries PowerSeries NNRat

namespace TauCeti

/-! ### 1. Residue characteristic and characteristic dichotomy -/

section Dichotomy

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The residue characteristic `p := char(𝓀[K]) = ringChar 𝓀[K]` of a nonarchimedean local field
`K`. -/
noncomputable def residueChar : ℕ :=
  ringChar 𝓀[K]

/-- Definitional formula `residueChar K = ringChar 𝓀[K]`. -/
theorem residueChar_def : residueChar K = ringChar 𝓀[K] := rfl

/-- Simplification lemma rewriting `ringChar 𝓀[K]` to `residueChar K`. -/
@[simp]
theorem ringChar_residueField_eq_residueChar : ringChar 𝓀[K] = residueChar K := rfl

/-- The residue field `𝓀[K]` has characteristic `residueChar K`. -/
instance charP_residueField_residueChar : CharP 𝓀[K] (residueChar K) :=
  ringChar.charP 𝓀[K]

/-- The residue characteristic `residueChar K` of a nonarchimedean local field `K` is a prime
number. -/
theorem prime_residueChar : (residueChar K).Prime :=
  CharP.prime_ringChar 𝓀[K]

/-- Bundled `Fact` witness that `residueChar K` is prime. -/
theorem fact_prime_residueChar : Fact (residueChar K).Prime :=
  ⟨prime_residueChar K⟩

/-- `residueChar K` is nonzero. -/
theorem residueChar_ne_zero : residueChar K ≠ 0 :=
  (prime_residueChar K).ne_zero

/-- `residueChar K` is strictly greater than `1`. -/
theorem one_lt_residueChar : 1 < residueChar K :=
  (prime_residueChar K).one_lt

/-- If `𝓀[K]` has characteristic `p`, then `p = residueChar K`. -/
theorem eq_residueChar_of_charP_residueField (p : ℕ) [CharP 𝓀[K] p] : p = residueChar K :=
  (ringChar.eq 𝓀[K] p).symm

private lemma natCast_mem_maximalIdeal_of_charP (n : ℕ) [CharP 𝓀[K] n] : (n : 𝒪[K]) ∈ 𝓂[K] := by
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

/-- The image of `residueChar K` in `𝒪[K]` lies in the maximal ideal `𝓂[K]`. -/
theorem residueChar_mem_maximalIdeal : (residueChar K : 𝒪[K]) ∈ 𝓂[K] :=
  natCast_mem_maximalIdeal_of_charP K (residueChar K)

/-- For any `p` with `CharP 𝓀[K] p`, the valuation of `(p : K)` in `K` is strictly less than `1`. -/
theorem valuation_natCast_lt_one_of_charP (p : ℕ) [CharP 𝓀[K] p] :
    valuation K (p : K) < 1 := by
  have hmem : (p : 𝒪[K]) ∈ 𝓂[K] := natCast_mem_maximalIdeal_of_charP K p
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    at hmem
  exact hmem

/-- The valuation of `(residueChar K : K)` in `K` is strictly less than `1`. -/
@[simp]
theorem valuation_residueChar_lt_one : valuation K (residueChar K : K) < 1 :=
  valuation_natCast_lt_one_of_charP K (residueChar K)

/-- For any `p` with `CharP 𝓀[K] p`, the normalized absolute value `|p|_K` is strictly less than
`1`. -/
theorem normalizedAbsoluteValue_natCast_lt_one_of_charP (p : ℕ) [CharP 𝓀[K] p] :
    normalizedAbsoluteValue K (p : K) < 1 :=
  (normalizedAbsoluteValue_lt_one_iff (p : K)).mpr (valuation_natCast_lt_one_of_charP K p)

/-- The normalized absolute value `|residueChar K|_K` is strictly less than `1`. -/
theorem normalizedAbsoluteValue_residueChar_lt_one :
    normalizedAbsoluteValue K (residueChar K : K) < 1 :=
  normalizedAbsoluteValue_natCast_lt_one_of_charP K (residueChar K)

/-- For any `p` with `CharP 𝓀[K] p`, `(p : 𝒪[K])` is topologically nilpotent in `𝒪[K]`. -/
theorem isTopologicallyNilpotent_natCast_integer_of_charP (p : ℕ) [CharP 𝓀[K] p] :
    IsTopologicallyNilpotent (p : 𝒪[K]) := by
  refine (isAdic_maximalIdeal K).tendsto_zero_of_mem_pow (.of_forall fun n ↦ ?_) tendsto_id
  exact Ideal.pow_mem_pow (natCast_mem_maximalIdeal_of_charP K p) n

/-- `(residueChar K : 𝒪[K])` is topologically nilpotent in `𝒪[K]`. -/
theorem isTopologicallyNilpotent_residueChar_integer :
    IsTopologicallyNilpotent (residueChar K : 𝒪[K]) :=
  isTopologicallyNilpotent_natCast_integer_of_charP K (residueChar K)

/-- For any `p` with `CharP 𝓀[K] p`, `(p : K)` is topologically nilpotent in `K`. -/
theorem isTopologicallyNilpotent_natCast_of_charP (p : ℕ) [CharP 𝓀[K] p] :
    IsTopologicallyNilpotent (p : K) := by
  have : MulArchimedean (ValueGroupWithZero K) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  exact isTopologicallyNilpotent_of_valuation_lt_one (valuation_natCast_lt_one_of_charP K p)

/-- `(residueChar K : K)` is topologically nilpotent in `K`. -/
theorem isTopologicallyNilpotent_residueChar :
    IsTopologicallyNilpotent (residueChar K : K) :=
  isTopologicallyNilpotent_natCast_of_charP K (residueChar K)

/-- Characteristic dichotomy on `ringChar K`: either `ringChar K = 0` (mixed characteristic) or
`ringChar K = residueChar K` (equal characteristic). -/
theorem ringChar_eq_zero_or_residueChar :
    ringChar K = 0 ∨ ringChar K = residueChar K := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
  · refine Or.inr ?_
    have : Fact (ringChar K).Prime := ⟨hprime⟩
    have : CharP K (ringChar K) := ringChar.charP K
    exact (ringChar_residueField_eq_of_charP (p := ringChar K) K).symm
  · exact Or.inl hzero

/-- Mixed characteristic and equal characteristic cannot hold simultaneously on `K`. -/
theorem not_ringChar_eq_zero_and_residueChar :
    ¬ (ringChar K = 0 ∧ ringChar K = residueChar K) := by
  rintro ⟨h0, hp⟩
  exact residueChar_ne_zero K (hp.symm.trans h0)

/-- Exclusive-or formulation of the characteristic dichotomy for `ringChar K`. -/
theorem xor_ringChar_eq_zero_or_residueChar :
    Xor (ringChar K = 0) (ringChar K = residueChar K) := by
  rcases ringChar_eq_zero_or_residueChar K with h0 | hp
  · exact Or.inl ⟨h0, fun hp ↦ not_ringChar_eq_zero_and_residueChar K ⟨h0, hp⟩⟩
  · exact Or.inr ⟨hp, fun h0 ↦ not_ringChar_eq_zero_and_residueChar K ⟨h0, hp⟩⟩

/-- A nonarchimedean local field `K` has characteristic zero if and only if `(residueChar K : K)`
is nonzero. -/
theorem charZero_iff_residueChar_ne_zero :
    CharZero K ↔ (residueChar K : K) ≠ 0 := by
  refine ⟨fun _ ↦ Nat.cast_ne_zero.mpr (residueChar_ne_zero K), fun hne ↦ ?_⟩
  rcases ringChar_eq_zero_or_residueChar K with h0 | hp
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    exact CharP.charP_to_charZero K
  · exact absurd (hp ▸ ringChar.Nat.cast_ringChar (R := K)) hne

/-- A nonarchimedean local field `K` has characteristic `residueChar K` if and only if
`(residueChar K : K) = 0`. -/
theorem charP_residueChar_iff_eq_zero :
    CharP K (residueChar K) ↔ (residueChar K : K) = 0 := by
  refine ⟨fun _ ↦ CharP.cast_eq_zero K (residueChar K), fun h0 ↦ ?_⟩
  rcases ringChar_eq_zero_or_residueChar K with hz | hp
  · have : CharP K 0 := hz ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact absurd h0 (Nat.cast_ne_zero.mpr (residueChar_ne_zero K))
  · exact hp ▸ ringChar.charP K

/-- Every nonarchimedean local field `K` either has characteristic zero or has characteristic
`residueChar K`. -/
theorem nonempty_charZero_or_charP_residueChar :
    Nonempty (CharZero K) ∨ CharP K (residueChar K) := by
  by_cases h : (residueChar K : K) = 0
  · exact Or.inr ((charP_residueChar_iff_eq_zero K).mpr h)
  · exact Or.inl ⟨(charZero_iff_residueChar_ne_zero K).mpr h⟩

/-- Exclusive-or characteristic dichotomy between `Nonempty (CharZero K)` and
`CharP K (residueChar K)`. -/
theorem xor_charZero_charP_residueChar :
    Xor (Nonempty (CharZero K)) (CharP K (residueChar K)) := by
  by_cases h : (residueChar K : K) = 0
  · refine Or.inr ⟨(charP_residueChar_iff_eq_zero K).mpr h, ?_⟩
    rintro ⟨hcz⟩
    exact ((charZero_iff_residueChar_ne_zero K).mp hcz) h
  · refine Or.inl ⟨⟨(charZero_iff_residueChar_ne_zero K).mpr h⟩, fun hcp ↦ ?_⟩
    exact h ((charP_residueChar_iff_eq_zero K).mp hcp)

/-- In mixed characteristic (`(residueChar K : K) ≠ 0`), the normalized additive valuation
`e_K = natCastValuation K (residueChar K) hp` satisfies `1 ≤ e_K`. -/
theorem one_le_natCastValuation_residueChar (hp : (residueChar K : K) ≠ 0) :
    1 ≤ natCastValuation K (residueChar K) hp := by
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rw [ne_eq, natCastValuation_eq_zero_iff_not_dvd, not_not]
  exact dvd_rfl

/-- In mixed characteristic (`[CharZero K]`), `1 ≤ natCastValuation K (residueChar K) _`. -/
theorem one_le_natCastValuation_residueChar_of_charZero [CharZero K] :
    1 ≤ natCastValuation K (residueChar K) (Nat.cast_ne_zero.mpr (residueChar_ne_zero K)) :=
  one_le_natCastValuation_residueChar K (Nat.cast_ne_zero.mpr (residueChar_ne_zero K))

/-- In mixed characteristic (`(residueChar K : K) ≠ 0`), the principal ideal `(residueChar K)𝒪[K]`
equals `𝓂[K] ^ natCastValuation K (residueChar K) hp`. -/
theorem span_residueChar_eq_maximalIdeal_pow (hp : (residueChar K : K) ≠ 0) :
    Ideal.span {(residueChar K : 𝒪[K])} = 𝓂[K] ^ natCastValuation K (residueChar K) hp :=
  span_natCast_eq_maximalIdeal_pow K (residueChar K) hp

end Dichotomy

/-! ### 2. Canonical `p`-adic integer and field embeddings and finite degree -/

section PadicIntEmbedding

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p]

private noncomputable def zmodPowToQuotient (n : ℕ) : ZMod (p ^ n) →+* 𝒪[K] ⧸ 𝓂[K] ^ n :=
  ZMod.castHom (ringChar.dvd (by
    rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk (𝓂[K] ^ n)), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (natCast_mem_maximalIdeal_of_charP K p) n)) (𝒪[K] ⧸ 𝓂[K] ^ n)

private theorem factorPow_comp_zmodPowToQuotient {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow 𝓂[K] hle).comp
      ((zmodPowToQuotient K p n).comp (PadicInt.toZModPow n)) =
    (zmodPowToQuotient K p m).comp (PadicInt.toZModPow m) := by
  ext z
  have h1 : (Ideal.Quotient.factorPow 𝓂[K] hle).comp (zmodPowToQuotient K p n) =
      (zmodPowToQuotient K p m).comp (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))) :=
    Subsingleton.elim _ _
  rw [← RingHom.comp_assoc, h1, RingHom.comp_assoc, PadicInt.zmod_cast_comp_toZModPow m n hle]

omit [Fact p.Prime] [CharP 𝓀[K] p] in
private theorem isAdicComplete_maximalIdeal_local : IsAdicComplete 𝓂[K] 𝒪[K] := by
  have htop : IsTopologicalAddGroup K := inferInstance
  let _ : UniformSpace K := @IsTopologicalAddGroup.rightUniformSpace K _ _ htop
  have _ : IsUniformAddGroup K := @isUniformAddGroup_of_addCommGroup K _ _ htop
  infer_instance

/-- Existence and uniqueness of a ring homomorphism `φ : ℤ_[p] →+* 𝒪[K]` compatible with `p`-adic
truncations modulo `𝓂[K] ^ n`. -/
theorem existsUnique_padicIntToIntegerRing :
    ∃! φ : ℤ_[p] →+* 𝒪[K], ∀ (n : ℕ) (z : ℤ_[p]),
      Ideal.Quotient.mk (𝓂[K] ^ n) (φ z) = (z.appr n : 𝒪[K] ⧸ 𝓂[K] ^ n) := by
  let _ := isAdicComplete_maximalIdeal_local K
  let f : ℤ_[p] →+* 𝒪[K] := IsAdicComplete.liftRingHom 𝓂[K]
    (fun n ↦ (zmodPowToQuotient K p n).comp (PadicInt.toZModPow n))
    (fun hle ↦ factorPow_comp_zmodPowToQuotient K p hle)
  have hf : ∀ (n : ℕ) (z : ℤ_[p]),
      Ideal.Quotient.mk (𝓂[K] ^ n) (f z) = (z.appr n : 𝒪[K] ⧸ 𝓂[K] ^ n) := fun n z ↦ by
    have h := IsAdicComplete.mk_liftRingHom 𝓂[K]
      (fun k ↦ (zmodPowToQuotient K p k).comp (PadicInt.toZModPow k))
      (fun hle ↦ factorPow_comp_zmodPowToQuotient K p hle) n z
    rw [h, RingHom.comp_apply, PadicInt.toZModPow_eq_natCast_appr, map_natCast]
  refine ⟨f, hf, fun φ _ ↦ ?_⟩
  refine IsAdicComplete.eq_liftRingHom 𝓂[K]
    (fun n ↦ (zmodPowToQuotient K p n).comp (PadicInt.toZModPow n))
    (fun hle ↦ factorPow_comp_zmodPowToQuotient K p hle) φ fun n ↦ ?_
  ext z
  simp only [RingHom.comp_apply]
  rcases PadicInt.dvd_sub_appr z n with ⟨w, hw⟩
  have hz : z = (z.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := by linear_combination hw
  have hmem : φ ((p : ℤ_[p]) ^ n * w) ∈ 𝓂[K] ^ n := by
    rw [map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (natCast_mem_maximalIdeal_of_charP K p) n)
  have h0 : PadicInt.toZModPow n ((p : ℤ_[p]) ^ n * w) = 0 :=
    (PadicInt.toZModPow_eq_zero_iff_dvd n _).mpr (dvd_mul_right _ _)
  rw [hz, map_add, map_natCast, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hmem, add_zero,
    map_add, h0, add_zero, map_natCast, map_natCast, map_natCast]

/-- Canonical ring homomorphism `ι_𝒪 : ℤ_[p] →+* 𝒪[K]` into the valuation ring of any
nonarchimedean local field `K` whose residue field has characteristic `p`, constructed via
`𝓂[K]`-adic completeness from the truncations `ℤ_[p] →+* ZMod (p ^ n) →+* 𝒪[K] ⧸ 𝓂[K] ^ n`. -/
noncomputable def padicIntToIntegerRing : ℤ_[p] →+* 𝒪[K] :=
  (existsUnique_padicIntToIntegerRing K p).choose

/-- Definitional formula for `padicIntToIntegerRing`. -/
theorem padicIntToIntegerRing_def :
    padicIntToIntegerRing K p = (existsUnique_padicIntToIntegerRing K p).choose := rfl

/-- Reduction of `padicIntToIntegerRing K p z` modulo `𝓂[K] ^ n` agrees with the canonical cast of
`z.appr n`. -/
@[simp, grind =]
theorem mk_padicIntToIntegerRing (n : ℕ) (z : ℤ_[p]) :
    Ideal.Quotient.mk (𝓂[K] ^ n) (padicIntToIntegerRing K p z) = (z.appr n : 𝒪[K] ⧸ 𝓂[K] ^ n) :=
  (existsUnique_padicIntToIntegerRing K p).choose_spec.1 n z

/-- Uniqueness of the ring homomorphism `ℤ_[p] →+* 𝒪[K]`: every ring homomorphism from `ℤ_[p]` to
`𝒪[K]` equals `padicIntToIntegerRing K p`. -/
theorem eq_padicIntToIntegerRing (φ : ℤ_[p] →+* 𝒪[K]) : φ = padicIntToIntegerRing K p := by
  refine (existsUnique_padicIntToIntegerRing K p).choose_spec.2 φ fun n z ↦ ?_
  rcases PadicInt.dvd_sub_appr z n with ⟨w, hw⟩
  have hz : z = (z.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := by linear_combination hw
  have hmem : φ ((p : ℤ_[p]) ^ n * w) ∈ 𝓂[K] ^ n := by
    rw [map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (natCast_mem_maximalIdeal_of_charP K p) n)
  nth_rw 1 [hz]
  rw [map_add, map_natCast, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hmem, add_zero,
    map_natCast]

/-- There is a unique ring homomorphism `ℤ_[p] →+* 𝒪[K]`. -/
@[instance_reducible]
noncomputable def uniqueRingHomPadicIntIntegerRing : Unique (ℤ_[p] →+* 𝒪[K]) where
  default := padicIntToIntegerRing K p
  uniq := eq_padicIntToIntegerRing K p

/-- The canonical inhabitant of `uniqueRingHomPadicIntIntegerRing K p` is
`padicIntToIntegerRing K p`. -/
@[simp, grind =]
theorem default_uniqueRingHomPadicIntIntegerRing :
    (uniqueRingHomPadicIntIntegerRing K p).default = padicIntToIntegerRing K p := rfl

/-- `padicIntToIntegerRing K p` carries multiples of `p ^ n` in `ℤ_[p]` into `𝓂[K] ^ n`. -/
theorem padicIntToIntegerRing_mem_maximalIdeal_pow {n : ℕ} {z : ℤ_[p]}
    (hz : (p : ℤ_[p]) ^ n ∣ z) : padicIntToIntegerRing K p z ∈ 𝓂[K] ^ n := by
  rcases hz with ⟨w, rfl⟩
  rw [map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (natCast_mem_maximalIdeal_of_charP K p) n)

/-- `padicIntToIntegerRing K p` maps `p * z` into the maximal ideal `𝓂[K]` for every `z ∈ ℤ_[p]`. -/
theorem padicIntToIntegerRing_mul_natCast_mem_maximalIdeal (z : ℤ_[p]) :
    padicIntToIntegerRing K p ((p : ℤ_[p]) * z) ∈ 𝓂[K] := by
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ (p : ℤ_[p]) * z := by
    rw [pow_one]
    exact dvd_mul_right (p : ℤ_[p]) z
  simpa only [pow_one] using padicIntToIntegerRing_mem_maximalIdeal_pow K p hdvd

/-- `padicIntToIntegerRing K p` is a local ring homomorphism. -/
instance isLocalHom_padicIntToIntegerRing : IsLocalHom (padicIntToIntegerRing K p) where
  map_nonunit z hz := by
    by_contra hnu
    have hdvd : (p : ℤ_[p]) ∣ z := PadicInt.not_isUnit_iff_dvd.mp hnu
    rcases hdvd with ⟨w, rfl⟩
    have hmem := padicIntToIntegerRing_mul_natCast_mem_maximalIdeal K p w
    rw [mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem hz

/-- Continuity of `padicIntToIntegerRing K p : ℤ_[p] →+* 𝒪[K]` for the `p`-adic topology on `ℤ_[p]`
and the valuation topology on `𝒪[K]`. -/
@[fun_prop]
theorem continuous_padicIntToIntegerRing : Continuous (padicIntToIntegerRing K p) := by
  refine continuous_of_continuousAt_zero (padicIntToIntegerRing K p) ?_
  rw [ContinuousAt, map_zero]
  refine (isAdic_maximalIdeal K).hasBasis_nhds_zero.tendsto_right_iff.mpr fun n _ ↦ ?_
  have hopen : IsOpen ((PadicInt.toZModPow (p := p) n) ⁻¹' {0}) :=
    (isOpen_discrete {0}).preimage (PadicInt.continuous_toZModPow n)
  filter_upwards [hopen.mem_nhds (map_zero _)] with z hz
  exact padicIntToIntegerRing_mem_maximalIdeal_pow K p
    ((PadicInt.toZModPow_eq_zero_iff_dvd n z).mp hz)

/-- In characteristic zero, every ring homomorphism `φ : ℤ_[p] →+* 𝒪[K]` is injective. -/
theorem injective_ringHom_padicInt_integerRing {E : Type*} [Field E] [ValuativeRel E] [CharZero E]
    (φ : ℤ_[p] →+* 𝒪[E]) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  by_contra hz0
  rw [PadicInt.unitCoeff_spec hz0, map_mul, map_pow, map_natCast] at hz
  have hu : IsUnit (φ (PadicInt.unitCoeff hz0 : ℤ_[p])) :=
    (PadicInt.unitCoeff hz0).isUnit.map φ
  have hp0 : ((p : 𝒪[E]) ^ z.valuation : 𝒪[E]) = 0 := hu.mul_right_eq_zero.mp hz
  have hpE : (p : E) ^ z.valuation = 0 := by
    simpa only [Subring.coe_pow, Subring.coe_natCast, ZeroMemClass.coe_zero] using
      congrArg Subtype.val hp0
  exact pow_ne_zero z.valuation (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpE

/-- In characteristic zero, `padicIntToIntegerRing K p : ℤ_[p] →+* 𝒪[K]` is injective. -/
theorem injective_padicIntToIntegerRing [CharZero K] :
    Function.Injective (padicIntToIntegerRing K p) :=
  injective_ringHom_padicInt_integerRing p (padicIntToIntegerRing K p)

/-- In characteristic zero, `padicIntToIntegerRing K p : ℤ_[p] → 𝒪[K]` is a topological closed
embedding. -/
theorem isClosedEmbedding_padicIntToIntegerRing [CharZero K] :
    IsClosedEmbedding (padicIntToIntegerRing K p) :=
  (continuous_padicIntToIntegerRing K p).isClosedEmbedding (injective_padicIntToIntegerRing K p)

end PadicIntEmbedding

section PadicFieldEmbedding

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] [CharZero K]

/-- Canonical field embedding `ι_K : ℚ_[p] →+* K` into a characteristic-zero nonarchimedean local
field `K` whose residue field has characteristic `p`, extending `padicIntToIntegerRing K p` from
`ℤ_[p]` to its fraction field `ℚ_[p]`. -/
noncomputable def padicToLocalField : ℚ_[p] →+* K :=
  IsFractionRing.lift (A := ℤ_[p]) (K := ℚ_[p])
    (g := (Subring.subtype 𝒪[K]).comp (padicIntToIntegerRing K p))
    (Subtype.val_injective.comp (injective_padicIntToIntegerRing K p))

/-- Definitional formula for `padicToLocalField`. -/
theorem padicToLocalField_def :
    padicToLocalField K p =
      IsFractionRing.lift (A := ℤ_[p]) (K := ℚ_[p])
        (g := (Subring.subtype 𝒪[K]).comp (padicIntToIntegerRing K p))
        (Subtype.val_injective.comp (injective_padicIntToIntegerRing K p)) := rfl

/-- `padicToLocalField K p` extends `padicIntToIntegerRing K p` on `ℤ_[p] ⊆ ℚ_[p]`. -/
@[simp, grind =]
theorem padicToLocalField_coe (z : ℤ_[p]) :
    padicToLocalField K p (z : ℚ_[p]) = (padicIntToIntegerRing K p z : K) :=
  IsFractionRing.lift_algebraMap
    (Subtype.val_injective.comp (injective_padicIntToIntegerRing K p)) z

/-- Continuity of `padicToLocalField K p : ℚ_[p] →+* K`. -/
@[fun_prop]
theorem continuous_padicToLocalField : Continuous (padicToLocalField K p) := by
  refine continuous_of_continuousAt_zero (padicToLocalField K p) ?_
  have hi : IsOpenEmbedding ((↑) : ℤ_[p] → ℚ_[p]) := PadicInt.isOpenEmbedding_coe
  have hcont : Continuous (padicToLocalField K p ∘ ((↑) : ℤ_[p] → ℚ_[p])) := by
    have heq : padicToLocalField K p ∘ ((↑) : ℤ_[p] → ℚ_[p]) =
        Subtype.val ∘ padicIntToIntegerRing K p :=
      funext (padicToLocalField_coe K p)
    rw [heq]
    exact continuous_subtypeVal.comp (continuous_padicIntToIntegerRing K p)
  have hnhds : Filter.map ((↑) : ℤ_[p] → ℚ_[p]) (𝓝 0) = 𝓝 0 := by
    simpa using hi.map_nhds_eq 0
  rw [ContinuousAt, map_zero, ← hnhds, Filter.tendsto_map'_iff]
  have hc : Tendsto (padicToLocalField K p ∘ ((↑) : ℤ_[p] → ℚ_[p])) (𝓝 (0 : ℤ_[p]))
      (𝓝 ((padicToLocalField K p ∘ ((↑) : ℤ_[p] → ℚ_[p])) 0)) := hcont.continuousAt
  have h0 : (padicToLocalField K p ∘ ((↑) : ℤ_[p] → ℚ_[p])) 0 = 0 :=
    map_zero (padicToLocalField K p)
  rwa [h0] at hc

/-- Uniqueness of the continuous field embedding `ℚ_[p] →+* K`: every continuous ring homomorphism
`ψ : ℚ_[p] →+* K` equals `padicToLocalField K p`. -/
theorem eq_padicToLocalField_of_continuous (ψ : ℚ_[p] →+* K) (hψ : Continuous ψ) :
    ψ = padicToLocalField K p := by
  ext x
  exact congrFun ((Padic.denseRange_ratCast p).equalizer hψ (continuous_padicToLocalField K p)
    (funext fun q ↦ by simp only [Function.comp_apply, map_ratCast])) x

/-- More generally, any ring homomorphism `ψ : ℚ_[p] →+* K` mapping `ℤ_[p]` into `𝒪[K]` equals
`padicToLocalField K p` (without assuming continuity a priori). -/
theorem eq_padicToLocalField_of_mapsTo_integerRing (ψ : ℚ_[p] →+* K)
    (hψ : ∀ z : ℤ_[p], ψ z ∈ 𝒪[K]) : ψ = padicToLocalField K p := by
  let φ : ℤ_[p] →+* 𝒪[K] := (ψ.comp PadicInt.Coe.ringHom).codRestrict 𝒪[K] hψ
  have hφ : φ = padicIntToIntegerRing K p := eq_padicIntToIntegerRing K p φ
  symm
  refine IsFractionRing.lift_unique
    (Subtype.val_injective.comp (injective_padicIntToIntegerRing K p)) fun z ↦ ?_
  have hz : (φ z : K) = ψ z := rfl
  rw [PadicInt.algebraMap_apply, ← hz, hφ, RingHom.comp_apply, Subring.coe_subtype]

/-- `padicToLocalField K p` preserves and reflects the valuative relation:
`padicToLocalField K p x ≤ᵥ padicToLocalField K p y ↔ x ≤ᵥ y`. -/
@[simp, grind =]
theorem padicToLocalField_vle_iff (x y : ℚ_[p]) :
    padicToLocalField K p x ≤ᵥ padicToLocalField K p y ↔ x ≤ᵥ y := by
  have : MulArchimedean (ValueGroupWithZero ℚ_[p]) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have : MulArchimedean (ValueGroupWithZero K) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  exact (padicToLocalField K p).map_vle_map_iff_of_continuous
    (continuous_padicToLocalField K p) x y

/-- Canonical `FinitePadicExtension K p` structure on a characteristic-zero nonarchimedean local
field `K` whose residue field has characteristic `p`. Kept as a named `def` rather than a global
instance so that fields already carrying `[FinitePadicExtension K p]` incur no `Algebra ℚ_[p] K`
diamond. -/
@[instance_reducible]
noncomputable def finitePadicExtensionOfCharZero : FinitePadicExtension K p := by
  let alg : Algebra ℚ_[p] K := (padicToLocalField K p).toAlgebra
  have hval : ValuativeExtension ℚ_[p] K := by
    have : MulArchimedean (ValueGroupWithZero ℚ_[p]) :=
      ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
    have : MulArchimedean (ValueGroupWithZero K) :=
      ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
    exact ValuativeExtension.of_continuous_algebraMap (continuous_padicToLocalField K p)
  have hfin : Module.Finite ℚ_[p] K := finite_of_valuativeExtension ℚ_[p] K
  exact { algebra := alg, toModuleFinite := hfin, toValuativeExtension := hval }

/-- The underlying `ℚ_[p]`-algebra of `finitePadicExtensionOfCharZero K p` is induced by
`padicToLocalField K p`. -/
theorem finitePadicExtensionOfCharZero_algebra :
    (finitePadicExtensionOfCharZero K p).algebra = (padicToLocalField K p).toAlgebra := rfl

/-- Riesz finite-dimensionality via `FiniteDimensional.of_locallyCompactSpace`: equipped with the
`ℚ_[p]`-vector space structure induced by `padicToLocalField K p`, `K` is finite-dimensional over
`ℚ_[p]`. -/
theorem finiteDimensional_over_padic :
    let _ : Algebra ℚ_[p] K := (padicToLocalField K p).toAlgebra
    FiniteDimensional ℚ_[p] K := by
  intro _
  have : ContinuousSMul ℚ_[p] K := by
    refine ⟨?_⟩
    change Continuous fun qx : ℚ_[p] × K ↦ padicToLocalField K p qx.1 * qx.2
    exact ((continuous_padicToLocalField K p).comp continuous_fst).mul continuous_snd
  exact FiniteDimensional.of_locallyCompactSpace ℚ_[p]

/-- `padicToLocalField K p` is a closed topological embedding of `ℚ_[p]` into `K`. -/
theorem isClosedEmbedding_padicToLocalField :
    IsClosedEmbedding (padicToLocalField K p) := by
  let _ : Algebra ℚ_[p] K := (padicToLocalField K p).toAlgebra
  have hsmul : ContinuousSMul ℚ_[p] K := by
    refine ⟨?_⟩
    change Continuous fun qx : ℚ_[p] × K ↦ padicToLocalField K p qx.1 * qx.2
    exact ((continuous_padicToLocalField K p).comp continuous_fst).mul continuous_snd
  let lin : ℚ_[p] →ₗ[ℚ_[p]] K := Algebra.linearMap ℚ_[p] K
  have hker : LinearMap.ker lin = ⊥ := LinearMap.ker_eq_bot.mpr (padicToLocalField K p).injective
  exact lin.isClosedEmbedding_of_injective hker

end PadicFieldEmbedding

section Coherence

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [Fact p.Prime]

private theorem finitePadicExtension_ext {a b : FinitePadicExtension K p}
    (h : a.algebra = b.algebra) : a = b := by
  cases a
  cases b
  congr

/-- Coherence with existing `FinitePadicExtension K p` instances: on any local field `K` already
carrying `[FinitePadicExtension K p]`, its `algebraMap ℚ_[p] K` coincides with
`padicToLocalField K p`. -/
theorem algebraMap_eq_padicToLocalField [FinitePadicExtension K p] :
    let _ : CharP 𝓀[K] p := charP_residueField K p
    let _ : CharZero K := FinitePadicExtension.charZero K p
    algebraMap ℚ_[p] K = padicToLocalField K p := by
  intro _ _
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  exact eq_padicToLocalField_of_continuous K p (algebraMap ℚ_[p] K)
    (continuous_algebraMap_of_valuativeExtension ℚ_[p] K)

/-- `FinitePadicExtension K p` is a subsingleton: any compatible `ℚ_[p]`-extension structure on `K`
equals `finitePadicExtensionOfCharZero K p`. -/
theorem finitePadicExtension_eq_ofCharZero (inst : FinitePadicExtension K p) :
    let _ : FinitePadicExtension K p := inst
    let _ : CharP 𝓀[K] p := charP_residueField K p
    let _ : CharZero K := FinitePadicExtension.charZero K p
    inst = finitePadicExtensionOfCharZero K p := by
  intro _ _ _
  refine finitePadicExtension_ext K p ?_
  apply Algebra.algebra_ext
  intro x
  exact DFunLike.congr_fun (algebraMap_eq_padicToLocalField K p) x

/-- `FinitePadicExtension K p` has at most one inhabitant on any nonarchimedean local field `K`. -/
instance subsingleton_finitePadicExtension : Subsingleton (FinitePadicExtension K p) where
  allEq a b := by
    let _ : FinitePadicExtension K p := a
    let _ : CharP 𝓀[K] p := charP_residueField K p
    let _ : CharZero K := FinitePadicExtension.charZero K p
    have ha := finitePadicExtension_eq_ofCharZero K p a
    have hb := finitePadicExtension_eq_ofCharZero K p b
    exact ha.trans hb.symm

end Coherence

/-! ### 3. Absolute inertia degree and the fundamental degree identity in characteristic zero -/

section DegreeIdentity

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The absolute inertia (residue) degree `f_K = [𝓀[K] : 𝔽_p]` of a nonarchimedean local field `K`
over its prime residue subfield `ZMod (residueChar K)`. Because `𝓀[K]` is a finite field of
characteristic `residueChar K`, it is a finite free vector space over `ZMod (residueChar K)`. -/
noncomputable def absoluteInertiaDegree : ℕ :=
  let _ : Fact (residueChar K).Prime := fact_prime_residueChar K
  let _ : Algebra (ZMod (residueChar K)) 𝓀[K] := _root_.ZMod.algebra 𝓀[K] (residueChar K)
  Module.finrank (ZMod (residueChar K)) 𝓀[K]

/-- Definitional formula for `absoluteInertiaDegree`. -/
theorem absoluteInertiaDegree_def :
    absoluteInertiaDegree K =
      (let _ : Fact (residueChar K).Prime := fact_prime_residueChar K
       let _ : Algebra (ZMod (residueChar K)) 𝓀[K] := _root_.ZMod.algebra 𝓀[K] (residueChar K)
       Module.finrank (ZMod (residueChar K)) 𝓀[K]) := rfl

private lemma natCard_residueField_eq_pow_finrank_zmod (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) 𝓀[K]] :
    Nat.card 𝓀[K] = p ^ Module.finrank (ZMod p) 𝓀[K] := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := 𝓀[K]), Nat.card_zmod]

/-- The cardinality of the residue field `𝓀[K]` is `(residueChar K) ^ absoluteInertiaDegree K`. -/
theorem natCard_residueField_eq_pow_absoluteInertiaDegree :
    Nat.card 𝓀[K] = (residueChar K) ^ absoluteInertiaDegree K := by
  rw [absoluteInertiaDegree_def]
  let _ : Fact (residueChar K).Prime := fact_prime_residueChar K
  let _ : Algebra (ZMod (residueChar K)) 𝓀[K] := _root_.ZMod.algebra 𝓀[K] (residueChar K)
  exact natCard_residueField_eq_pow_finrank_zmod K (residueChar K)

/-- `absoluteInertiaDegree K` is strictly positive (`1 ≤ f_K`). -/
theorem absoluteInertiaDegree_pos : 0 < absoluteInertiaDegree K := by
  rw [absoluteInertiaDegree_def]
  let _ : Fact (residueChar K).Prime := fact_prime_residueChar K
  let _ : Algebra (ZMod (residueChar K)) 𝓀[K] := _root_.ZMod.algebra 𝓀[K] (residueChar K)
  exact Module.finrank_pos

/-- For any prime `p` with `CharP 𝓀[K] p` and any `Module (ZMod p) 𝓀[K]` structure,
`Module.finrank (ZMod p) 𝓀[K] = absoluteInertiaDegree K`. -/
@[simp, grind =]
theorem finrank_zmod_residueField_eq_absoluteInertiaDegree (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p]
    [Module (ZMod p) 𝓀[K]] :
    Module.finrank (ZMod p) 𝓀[K] = absoluteInertiaDegree K := by
  have hp : p = residueChar K := eq_residueChar_of_charP_residueField K p
  have h1 := natCard_residueField_eq_pow_finrank_zmod K p
  have h2 := natCard_residueField_eq_pow_absoluteInertiaDegree K
  rw [← hp] at h2
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans h2)

/-- Over `ℚ_[p]`, the relative inertia degree `inertiaDegree ℚ_[p] K` equals
`absoluteInertiaDegree K = [𝓀[K] : 𝔽_p]`. -/
theorem inertiaDegree_padic_eq_absoluteInertiaDegree (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] :
    inertiaDegree ℚ_[p] K = absoluteInertiaDegree K := by
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hp : p = residueChar K := eq_residueChar_of_charP_residueField K p
  have h1 : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
    rw [natCard_residueField ℚ_[p] K, Padic.natCard_residueField p]
  have h2 := natCard_residueField_eq_pow_absoluteInertiaDegree K
  rw [← hp] at h2
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans h2)

/-- The absolute ramification index `absoluteRamificationIndex K p` equals the relative
ramification index `ramificationIndex ℚ_[p] K`. -/
theorem absoluteRamificationIndex_eq_ramificationIndex (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] :
    absoluteRamificationIndex K p = ramificationIndex ℚ_[p] K := by
  let _ : FinitePadicExtension ℚ_[p] p :=
    { algebra := Algebra.id ℚ_[p]
      toModuleFinite := inferInstance
      toValuativeExtension := inferInstance }
  have : IsScalarTower ℚ_[p] ℚ_[p] K := IsScalarTower.left ℚ_[p]
  have h := absoluteRamificationIndex_tower ℚ_[p] p K
  rwa [absoluteRamificationIndex_padic p, mul_one] at h

/-- Fundamental degree identity for any `[FinitePadicExtension K p]`:
`[K : ℚ_[p]] = e(K / ℚ_[p]) * f(K / ℚ_[p]) = absoluteRamificationIndex K p * inertiaDegree ℚ_[p] K`.
-/
theorem finrank_over_padic_eq_ramification_mul_inertia (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] :
    Module.finrank ℚ_[p] K = absoluteRamificationIndex K p * inertiaDegree ℚ_[p] K := by
  rw [absoluteRamificationIndex_eq_ramificationIndex K p,
    ramificationIndex_mul_inertiaDegree ℚ_[p] K]

/-- Fundamental degree identity in characteristic zero: equipped with the canonical
`ℚ_[p]`-extension `finitePadicExtensionOfCharZero K p`, the degree `[K : ℚ_[p]]` is finite and
equals `v_K(p) * f_K`. -/
theorem finrank_over_padic_eq (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] [CharZero K] :
    let _ : FinitePadicExtension K p := finitePadicExtensionOfCharZero K p
    Module.finrank ℚ_[p] K =
      natCastValuation K p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) *
        absoluteInertiaDegree K := by
  intro _
  rw [finrank_over_padic_eq_ramification_mul_inertia K p,
    absoluteRamificationIndex_eq_natCastValuation K p,
    inertiaDegree_padic_eq_absoluteInertiaDegree K p]

/-- Fundamental degree identity written directly with `Module.finrank (ZMod p) 𝓀[K]` for any
`Module (ZMod p) 𝓀[K]` structure (`[Module.Free (ZMod p) 𝓀[K]]` and `[Module.Finite (ZMod p) 𝓀[K]]`
hold automatically since `ZMod p` is a field and `𝓀[K]` is finite). -/
theorem finrank_over_padic_eq_natCastValuation_mul_finrank (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p]
    [CharZero K] [Module (ZMod p) 𝓀[K]] :
    let _ : FinitePadicExtension K p := finitePadicExtensionOfCharZero K p
    Module.finrank ℚ_[p] K =
      natCastValuation K p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) *
        Module.finrank (ZMod p) 𝓀[K] := by
  intro _
  rw [finrank_zmod_residueField_eq_absoluteInertiaDegree K p]
  exact finrank_over_padic_eq K p

end DegreeIdentity

/-! ### 4. Complete classification of nonarchimedean local fields and realization witnesses -/

section Classification

/-- **Complete classification of nonarchimedean local fields**: for every nonarchimedean local field
`K` and `p := residueChar K`:
- `p` is prime, and `Xor (Nonempty (CharZero K)) (CharP K p)` holds;
- **(a) Mixed characteristic**: if `CharZero K`, then equipping `p` with `fact_prime_residueChar K`
  yields a canonical `FinitePadicExtension K p` (`finitePadicExtensionOfCharZero K p`, unique up to
  equality) whose structure map `ℚ_[p] →+* K` is a continuous valuative closed embedding with
  `[K : ℚ_[p]] = v_K(p) * f_K`;
- **(b) Equal characteristic**: if `CharP K p`, then there exists a topological ring isomorphism
  `e : 𝓀[K]⸨X⸩ ≃ₜ+* K` preserving and reflecting the valuative relation (`e f ≤ᵥ e g ↔ f ≤ᵥ g`). -/
theorem classification_dichotomy (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    let p := residueChar K
    p.Prime ∧
      Xor (Nonempty (CharZero K)) (CharP K p) ∧
      (CharZero K →
        let _ : Fact p.Prime := fact_prime_residueChar K
        ∃! ext : FinitePadicExtension K p,
          (let _ := ext
           let _ : CharZero K := FinitePadicExtension.charZero K p
           Continuous (algebraMap ℚ_[p] K) ∧
             (∀ x y : ℚ_[p], algebraMap ℚ_[p] K x ≤ᵥ algebraMap ℚ_[p] K y ↔ x ≤ᵥ y) ∧
             Module.finrank ℚ_[p] K =
               natCastValuation K p (Nat.cast_ne_zero.mpr (prime_residueChar K).ne_zero) *
                 absoluteInertiaDegree K)) ∧
      (CharP K p →
        ∃ e : 𝓀[K]⸨X⸩ ≃ₜ+* K, ∀ f g : 𝓀[K]⸨X⸩, e f ≤ᵥ e g ↔ f ≤ᵥ g) := by
  refine ⟨prime_residueChar K, xor_charZero_charP_residueChar K, ?_, ?_⟩
  · intro hcz
    let _ : CharZero K := hcz
    let _ : Fact (residueChar K).Prime := fact_prime_residueChar K
    refine ⟨finitePadicExtensionOfCharZero K (residueChar K), ?_, fun ext _ ↦
      finitePadicExtension_eq_ofCharZero K (residueChar K) ext⟩
    refine ⟨continuous_padicToLocalField K (residueChar K),
      padicToLocalField_vle_iff K (residueChar K),
      finrank_over_padic_eq K (residueChar K)⟩
  · intro hcp
    let _ : CharP K (residueChar K) := hcp
    let _ : Fact (residueChar K).Prime := fact_prime_residueChar K
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
    exact ⟨laurentSeriesContinuousRingEquiv (p := residueChar K) hϖ, fun f g ↦
      laurentSeriesRingEquiv_vle_iff (p := residueChar K) hϖ f g⟩

/-- Converse realization in mixed characteristic (base case): for every prime `p`, `ℚ_[p]` is a
nonarchimedean local field of characteristic zero with `residueChar ℚ_[p] = p`,
`absoluteRamificationIndex ℚ_[p] p = 1`, and `absoluteInertiaDegree ℚ_[p] = 1`. -/
theorem mixed_char_realization_padic (p : ℕ) [Fact p.Prime] :
    let _ : FinitePadicExtension ℚ_[p] p :=
      { algebra := Algebra.id ℚ_[p]
        toModuleFinite := inferInstance
        toValuativeExtension := inferInstance }
    IsNonarchimedeanLocalField ℚ_[p] ∧
      Nonempty (CharZero ℚ_[p]) ∧
      residueChar ℚ_[p] = p ∧
      absoluteRamificationIndex ℚ_[p] p = 1 ∧
      absoluteInertiaDegree ℚ_[p] = 1 := by
  intro _
  let _ : CharP 𝓀[ℚ_[p]] p := charP_residueField ℚ_[p] p
  have hp : residueChar ℚ_[p] = p :=
    (eq_residueChar_of_charP_residueField ℚ_[p] p).symm
  have hf : absoluteInertiaDegree ℚ_[p] = 1 := by
    rw [← inertiaDegree_padic_eq_absoluteInertiaDegree ℚ_[p] p, inertiaDegree_def]
    exact Module.finrank_self 𝓀[ℚ_[p]]
  exact ⟨inferInstance, ⟨inferInstance⟩, hp, absoluteRamificationIndex_padic p, hf⟩

/-- Converse realization in mixed characteristic (general finite extensions): for every prime `p`
and every finite field extension `L / ℚ_[p]`, there exist a canonical `ValuativeRel L` and
`TopologicalSpace L` making `L` a nonarchimedean local field of characteristic zero carrying
`FinitePadicExtension L p` with `residueChar L = p`. -/
theorem mixed_char_realization_of_finiteExtension (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra ℚ_[p] L] [Module.Finite ℚ_[p] L] :
    ∃ (_ : ValuativeRel L) (_ : TopologicalSpace L) (_ : IsNonarchimedeanLocalField L),
      Nonempty (CharZero L) ∧
      Nonempty (FinitePadicExtension L p) ∧
      residueChar L = p := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  let vL : ValuativeRel L := algebraicExtensionValuativeRel ℚ_[p] L
  let tL : TopologicalSpace L := algebraicExtensionNormedFieldTopology ℚ_[p] L
  have hLF : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have hVE : ValuativeExtension ℚ_[p] L := algebraicExtension_valuativeExtension ℚ_[p] L
  let ext : FinitePadicExtension L p := FinitePadicExtension.ofInstances L p
  have hcz : CharZero L := FinitePadicExtension.charZero L p
  let _ : CharP 𝓀[L] p := charP_residueField L p
  exact ⟨vL, tL, hLF, ⟨hcz⟩, ⟨ext⟩, (eq_residueChar_of_charP_residueField L p).symm⟩

/-- Converse realization in equal characteristic: for every prime `p` and every finite field `k` of
characteristic `p`, the formal Laurent-series field `k⸨X⸩` is a nonarchimedean local field of
characteristic `p` with `residueChar (k⸨X⸩) = p` and `Nat.card 𝓀[k⸨X⸩] = Nat.card k`. -/
theorem equal_char_realization_laurentSeries (p : ℕ) (k : Type*) [Field k]
    [Finite k] [CharP k p] :
    IsNonarchimedeanLocalField (k⸨X⸩) ∧
      CharP (k⸨X⸩) p ∧
      residueChar (k⸨X⸩) = p ∧
      Nat.card 𝓀[k⸨X⸩] = Nat.card k := by
  have hchar : CharP (k⸨X⸩) p :=
    charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := k)) p
  have hres : residueChar (k⸨X⸩) = p := by
    rw [residueChar_def, LaurentSeries.ringChar_residueField k]
    exact ringChar.eq k p
  exact ⟨inferInstance, hchar, hres, LaurentSeries.natCard_residueField k⟩

/-- Concrete `[Nontrivial]` mixed-characteristic witnesses exhibiting both unramified (`e = 1,
f = 2`, on `ℚ₂(ζ₃)`) and totally ramified (`e = 2, f = 1`, on `ℚ₃(√3)`) proper extensions of
`ℚ_[p]`. -/
theorem exists_nontrivial_mixed_char_witnesses :
    (∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
       (_ : IsNonarchimedeanLocalField K) (_ : FinitePadicExtension K 2),
       Nontrivial K ∧
       residueChar K = 2 ∧
       absoluteRamificationIndex K 2 = 1 ∧
       absoluteInertiaDegree K = 2 ∧
       Module.finrank ℚ_[2] K = 2) ∧
    (∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
       (_ : IsNonarchimedeanLocalField L) (_ : FinitePadicExtension L 3),
       Nontrivial L ∧
       residueChar L = 3 ∧
       absoluteRamificationIndex L 3 = 2 ∧
       absoluteInertiaDegree L = 1 ∧
       Module.finrank ℚ_[3] L = 2) := by
  refine ⟨?_, ?_⟩
  · let _ : FinitePadicExtension UnramifiedQuadratic 2 :=
      FinitePadicExtension.ofInstances UnramifiedQuadratic 2
    let _ : CharP 𝓀[UnramifiedQuadratic] 2 := charP_residueField UnramifiedQuadratic 2
    have hres : residueChar UnramifiedQuadratic = 2 :=
      (eq_residueChar_of_charP_residueField UnramifiedQuadratic 2).symm
    have hf : absoluteInertiaDegree UnramifiedQuadratic = 2 := by
      rw [← inertiaDegree_padic_eq_absoluteInertiaDegree UnramifiedQuadratic 2,
        IsUnramified.inertiaDegree_eq_finrank, UnramifiedQuadratic.finrank_eq_two]
    have he : absoluteRamificationIndex UnramifiedQuadratic 2 = 1 := by
      have hmul := finrank_over_padic_eq_ramification_mul_inertia UnramifiedQuadratic 2
      rw [UnramifiedQuadratic.finrank_eq_two,
        inertiaDegree_padic_eq_absoluteInertiaDegree UnramifiedQuadratic 2, hf] at hmul
      omega
    exact ⟨UnramifiedQuadratic, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hres, he, hf, UnramifiedQuadratic.finrank_eq_two⟩
  · let _ : FinitePadicExtension TriadicSqrtThree 3 :=
      FinitePadicExtension.ofInstances TriadicSqrtThree 3
    let _ : CharP 𝓀[TriadicSqrtThree] 3 := charP_residueField TriadicSqrtThree 3
    have hres : residueChar TriadicSqrtThree = 3 :=
      (eq_residueChar_of_charP_residueField TriadicSqrtThree 3).symm
    have he : absoluteRamificationIndex TriadicSqrtThree 3 = 2 := by
      rw [absoluteRamificationIndex_eq_ramificationIndex TriadicSqrtThree 3]
      exact TriadicSqrtThree.ramificationIndex_eq_two
    have hf : absoluteInertiaDegree TriadicSqrtThree = 1 := by
      rw [← inertiaDegree_padic_eq_absoluteInertiaDegree TriadicSqrtThree 3]
      exact TriadicSqrtThree.inertiaDegree_eq_one
    have hdeg : Module.finrank ℚ_[3] TriadicSqrtThree = 2 := by
      rw [finrank_over_padic_eq_ramification_mul_inertia TriadicSqrtThree 3, he,
        TriadicSqrtThree.inertiaDegree_eq_one]
    exact ⟨TriadicSqrtThree, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hres, he, hf, hdeg⟩

/-- Concrete `[Nontrivial]` equal-characteristic witness on `(ZMod p)⸨X⸩` for every prime `p`. -/
theorem exists_nontrivial_equal_char_witness (p : ℕ) [Fact p.Prime] :
    Nontrivial ((ZMod p)⸨X⸩) ∧
      IsNonarchimedeanLocalField ((ZMod p)⸨X⸩) ∧
      residueChar ((ZMod p)⸨X⸩) = p ∧
      ringChar ((ZMod p)⸨X⸩) = p ∧
      ¬ Nonempty (CharZero ((ZMod p)⸨X⸩)) := by
  obtain ⟨hLF, hcp, hres, _⟩ := equal_char_realization_laurentSeries p (ZMod p)
  have hrc : ringChar ((ZMod p)⸨X⸩) = p := @ringChar.eq ((ZMod p)⸨X⸩) _ p hcp
  refine ⟨inferInstance, hLF, hres, hrc, ?_⟩
  rintro ⟨hcz⟩
  have h0 : ringChar ((ZMod p)⸨X⸩) = 0 := @ringChar.eq ((ZMod p)⸨X⸩) _ 0 (CharP.ofCharZero _)
  exact (Fact.out : p.Prime).ne_zero (hrc.symm.trans h0)

/-- Non-isomorphism (in fact, absence of any ring homomorphism in either direction) separating the
mixed-characteristic local field `ℚ_[p]` from any equal-characteristic Laurent-series field `k⸨X⸩`
of characteristic `p`. -/
theorem not_nonempty_ringHom_padic_laurentSeries (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] :
    IsEmpty (ℚ_[p] →+* k⸨X⸩) ∧ IsEmpty (k⸨X⸩ →+* ℚ_[p]) := by
  have _ : CharP (k⸨X⸩) p :=
    charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := k)) p
  refine ⟨⟨fun f ↦ ?_⟩, ⟨fun g ↦ ?_⟩⟩
  · have hcz : CharZero (k⸨X⸩) := charZero_of_injective_ringHom f.injective
    exact (Fact.out : p.Prime).ne_zero
      (CharP.eq (k⸨X⸩) ‹CharP (k⸨X⸩) p› (CharP.ofCharZero (k⸨X⸩)))
  · have hp0 : (p : ℚ_[p]) = 0 := by
      rw [← map_natCast g p, CharP.cast_eq_zero, map_zero]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hp0

end Classification

end TauCeti
