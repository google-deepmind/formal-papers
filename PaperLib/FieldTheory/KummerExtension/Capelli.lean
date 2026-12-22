module

public import Mathlib.FieldTheory.KummerExtension
public import TauCeti.FieldTheory.Kummer.Degree
public import TauCeti.RingTheory.RootsOfUnity.Basic

import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Character
import TauCeti.FieldTheory.Galois.SquareRoot.Decomposition
import TauCeti.FieldTheory.Galois.SquareRoot.Involution
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Capelli
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Separable.PrimeDegree

/-!
# Capelli's Divisor Criterion, Cyclic Extensions of Exponent Dividing `n`, and Quadratic Bridge

Building on `TauCeti.FieldTheory.Kummer.Capelli`, `TauCeti.FieldTheory.Kummer.Cyclic`,
`TauCeti.FieldTheory.Kummer.Degree`, and `TauCeti.FieldTheory.IntermediateField.Quadratic`, this
module establishes:

1. **Divisor-level and characteristic-specialized forms of Capelli's binomial irreducibility
   theorem**: equivalence between prime-divisor and arbitrary nontrivial-divisor formulations for
   `X ^ n - C a`, the two-power binomial irreducibility equivalence for `X ^ (2 ^ k) - C a`,
   characteristic-`2` simplifications where the `-4 * b ^ 4` obstruction vanishes automatically,
   and concrete rational separation witnesses (`X ^ 4 - C (-4)` vs `X ^ 4 - C 2` over `ℚ`).
2. **Characterization of cyclic Galois extensions of degree dividing `n`**: when `K` contains a
   primitive `n`-th root of unity (or `[HasEnoughRootsOfUnity K n]`), a field extension `L / K` is
   finite-dimensional, Galois, and cyclic of degree dividing `n` if and only if `L = K⟮α⟯` for an
   `n`-th root `α` of an element of `K` (or a unit `a : Kˣ`), if and only if `L` is a splitting
   field of `X ^ n - C (a : K)` for some unit `a : Kˣ`.
3. **Degree-`2` Kummer--quadratic extension bridge**: away from characteristic `2`
   (`[NeZero (2 : K)]`), integral domains automatically satisfy `HasEnoughRootsOfUnity R 2`, and
   `Algebra.IsQuadraticExtension K L` is equivalent to `L / K` being finite Galois of automorphism
   group order `2`, to simple generation by a square root of a nonsquare unit in `Kˣ`, and to the
   degree-`2` Kummer radicand presentation `kummerField L 2 Rad₂(L/K) = ⊤` with relative index `2`,
   together with unique Galois conjugation negating every square-root generator.

## Main declarations

* `PaperLib.Polynomial.irreducible_X_pow_sub_C_iff_forall_dvd`,
  `PaperLib.Polynomial.irreducible_X_pow_two_pow_sub_C_iff`,
  `PaperLib.Polynomial.irreducible_X_pow_sub_C_iff_forall_prime_of_charP_two`,
  `PaperLib.Polynomial.irreducible_X_pow_sub_C_iff_forall_dvd_of_charP_two`: Capelli's binomial
  irreducibility equivalences in divisor, two-power, and characteristic-`2` forms.
* `PaperLib.Polynomial.forall_dvd_pow_ne_and_not_irreducible_X_pow_four_sub_C_neg_four_rat`,
  `PaperLib.Polynomial.irreducible_X_pow_four_sub_C_two_rat`: Sophie Germain's reducible quartic
  witness `X ^ 4 - C (-4)` and positive irreducible quartic witness `X ^ 4 - C 2` over `ℚ`.
* `PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq`,
  `PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_pow_eq`,
  `PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_isSplittingField`,
  `PaperLib.IsGalois.isCyclic_finrank_dvd_tfae`: equivalences and four-way `List.TFAE` for cyclic
  Galois extensions of degree dividing `n` (plus `HasEnoughRootsOfUnity` corollaries).
* `PaperLib.Algebra.isQuadraticExtension_iff_isGalois_and_card_aut_eq_two`,
  `PaperLib.Algebra.isQuadraticExtension_iff_exists_sq_eq_not_isSquare`,
  `PaperLib.Algebra.isQuadraticExtension_iff_kummerField_eq_top`,
  `PaperLib.Algebra.isQuadraticExtension_kummer_tfae`,
  `PaperLib.Algebra.IsQuadraticExtension.existsUnique_algEquiv_ne_refl_and_apply_eq_neg`: the
  four-way Kummer--quadratic extension bridge and unique Galois conjugation away from
  characteristic `2`, plus concrete positive and negative field witnesses over `ℚ`.

## References

* V. V. Bavula, *Explicit descriptions of the subfields $(NL)^{pi}$ and $(NL)^{pi}(NL)^{sep}$ of
  $NL$ and new explicit criteria for $NL = (NL)^{pi}(NL)^{sep}$*, arXiv:2606.19962 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open _root_.Polynomial _root_.IntermediateField _root_.Module

/-! ### 1. Divisor Form of Capelli's Theorem and Specializations -/

namespace Polynomial

section ArbitraryField

variable {K : Type*} [Field K]

/-- **Divisor form of Capelli's theorem.** Over an arbitrary field `K`, for `n ≠ 0` and `a : K`,
the binomial `X ^ n - C a` is irreducible in `K[X]` if and only if `a` is not a `d`-th power in
`K` for any divisor `d ∣ n` with `d ≠ 1`, and, whenever `4 ∣ n`, `a` is not of the form
`-4 * b ^ 4` for any `b : K`. -/
theorem irreducible_X_pow_sub_C_iff_forall_dvd {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ n - C a) ↔
      (∀ d, d ∣ n → d ≠ 1 → ∀ b : K, b ^ d ≠ a) ∧ (4 ∣ n → ∀ b : K, -4 * b ^ 4 ≠ a) := by
  rw [TauCeti.X_pow_sub_C_irreducible_iff_forall_prime hn]
  refine and_congr_left' ⟨fun h d hdn hd1 b hbd ↦ ?_, fun h p hp hpn ↦ h p hpn hp.ne_one⟩
  obtain ⟨p, hp, e, rfl⟩ := Nat.exists_prime_and_dvd hd1
  exact h p hp (dvd_trans ⟨e, rfl⟩ hdn) (b ^ e) (by rw [← pow_mul, mul_comm, hbd])

/-- **Two-power specialization of Capelli's theorem.** Over an arbitrary field `K`, for `k ≠ 0`
and `a : K`, the binomial `X ^ 2 ^ k - C a` is irreducible in `K[X]` if and only if `a` is not a
square in `K` and, whenever `2 ≤ k`, `a` is not of the form `-4 * b ^ 4` in `K`. -/
theorem irreducible_X_pow_two_pow_sub_C_iff {k : ℕ} (hk : k ≠ 0) {a : K} :
    Irreducible (X ^ 2 ^ k - C a) ↔
      (∀ b : K, b ^ 2 ≠ a) ∧ (2 ≤ k → ∀ b : K, -4 * b ^ 4 ≠ a) :=
  ⟨fun H ↦ ⟨pow_ne_of_irreducible_X_pow_sub_C H (dvd_pow_self 2 hk) (by decide),
      fun hk2 ↦ TauCeti.neg_four_mul_pow_four_ne_of_irreducible_X_pow_sub_C H
        (dvd_trans (by norm_num : 4 ∣ 2 ^ 2) (pow_dvd_pow 2 hk2))⟩,
    fun ⟨h1, h2⟩ ↦ TauCeti.X_pow_two_pow_sub_C_irreducible k h1 h2⟩

end ArbitraryField

section CharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic `2`, the `4 ∣ n` Sophie Germain obstruction `-4 * b ^ 4 ≠ a` in Capelli's
theorem vanishes automatically (`-4 = 0`, and `a = 0` is already excluded by `0 ^ 2 = 0`), so
`X ^ n - C a` (`n ≠ 0`) is irreducible over `K` if and only if `a` is not a `p`-th power in `K`
for any prime `p ∣ n`. -/
theorem irreducible_X_pow_sub_C_iff_forall_prime_of_charP_two {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ n - C a) ↔ ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a := by
  rw [TauCeti.X_pow_sub_C_irreducible_iff_forall_prime hn, and_iff_left_iff_imp]
  intro h h4 b hb
  have h40 : (-4 : K) = 0 := by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    rw [show (4 : K) = 2 * 2 by norm_num, h2, zero_mul, neg_zero]
  rw [h40, zero_mul] at hb
  exact h 2 Nat.prime_two (dvd_trans (by decide : 2 ∣ 4) h4) 0 (by rw [zero_pow two_ne_zero, hb])

/-- Divisor form of Capelli's theorem in characteristic `2`: for `n ≠ 0`, `X ^ n - C a` is
irreducible in `K[X]` if and only if `a` is not a `d`-th power in `K` for any divisor `d ∣ n`
with `d ≠ 1`. -/
theorem irreducible_X_pow_sub_C_iff_forall_dvd_of_charP_two {n : ℕ} (hn : n ≠ 0) {a : K} :
    Irreducible (X ^ n - C a) ↔ ∀ d, d ∣ n → d ≠ 1 → ∀ b : K, b ^ d ≠ a := by
  rw [irreducible_X_pow_sub_C_iff_forall_prime_of_charP_two hn]
  refine ⟨fun h d hdn hd1 b hbd ↦ ?_, fun h p hp hpn ↦ h p hpn hp.ne_one⟩
  obtain ⟨p, hp, e, rfl⟩ := Nat.exists_prime_and_dvd hd1
  exact h p hp (dvd_trans ⟨e, rfl⟩ hdn) (b ^ e) (by rw [← pow_mul, mul_comm, hbd])

end CharTwo

section RationalWitnesses

/-- **Sophie Germain's counterexample over `ℚ`.** At exponent `n = 4` and radicand `a = -4 : ℚ`,
`-4` is not a `d`-th power in `ℚ` for any nontrivial divisor `d ∣ 4`, yet `X ^ 4 - C (-4 : ℚ)`
(`= X ^ 4 + 4 = (X ^ 2 - 2 X + 2)(X ^ 2 + 2 X + 2)`) is reducible in `ℚ[X]`, demonstrating that
the `4 ∣ n` condition in Capelli's theorem cannot be omitted. -/
theorem forall_dvd_pow_ne_and_not_irreducible_X_pow_four_sub_C_neg_four_rat :
    (∀ d, d ∣ 4 → d ≠ 1 → ∀ b : ℚ, b ^ d ≠ -4) ∧ ¬ Irreducible (X ^ 4 - C (-4 : ℚ)) := by
  refine ⟨fun d hd hd1 b hbd ↦ ?_, fun hirr ↦ ?_⟩
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n := 2) (dvd_trans hpd hd))
    obtain ⟨m, rfl⟩ := hp2 ▸ hpd
    have hnn : 0 ≤ (b ^ m) ^ 2 := sq_nonneg (b ^ m)
    rw [← pow_mul, mul_comm, hbd] at hnn
    norm_num at hnn
  · exact TauCeti.neg_four_mul_pow_four_ne_of_irreducible_X_pow_sub_C hirr dvd_rfl 1 (by norm_num)

/-- Positive quartic witness over `ℚ`: the binomial `X ^ 4 - C (2 : ℚ)` satisfies both conditions
of Capelli's theorem and is irreducible in `ℚ[X]`. -/
theorem irreducible_X_pow_four_sub_C_two_rat : Irreducible (X ^ 4 - C (2 : ℚ)) := by
  rw [show (X ^ 4 - C (2 : ℚ)) = X ^ 2 ^ 2 - C (2 : ℚ) by norm_num]
  refine TauCeti.X_pow_two_pow_sub_C_irreducible 2
    (fun b hb ↦ (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨b, by rw [← sq, hb]⟩) fun _ b hb ↦ ?_
  have hnn : 0 ≤ (b ^ 2) ^ 2 := sq_nonneg (b ^ 2)
  have hneg : (b ^ 2) ^ 2 = (-1 / 2 : ℚ) := by linear_combination -hb / 4
  rw [hneg] at hnn
  norm_num at hnn

end RationalWitnesses

end Polynomial

/-! ### 2. Cyclic Galois Extensions of Degree Dividing `n` -/

namespace IsGalois

section PrimitiveRoots

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

private theorem cyclic_finrank_dvd_imp_exists_units_pow_eq (hζ : (primitiveRoots n K).Nonempty)
    (h : FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n) :
    ∃ (a : Kˣ) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  rcases h with ⟨hfd, hgal, hcyc, hdvd⟩
  obtain ⟨ζ, hζ'⟩ := hζ
  rw [mem_primitiveRoots (NeZero.pos n)] at hζ'
  set d := finrank K L
  have hd_pos : 0 < d := finrank_pos
  obtain ⟨k, hk⟩ := hdvd
  have hKd : (primitiveRoots d K).Nonempty :=
    ⟨ζ ^ k, (mem_primitiveRoots hd_pos).mpr (hζ'.pow (NeZero.pos n) (mul_comm d k ▸ hk))⟩
  obtain ⟨α, ⟨b, hb⟩, hgen⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hKd
  by_cases hb0 : b = 0
  · have hα0 : α = 0 := (pow_eq_zero_iff hd_pos.ne').mp (by rw [← hb, hb0, map_zero])
    have hbot : (⊥ : IntermediateField K L) = ⊤ := by rwa [hα0, adjoin_zero] at hgen
    exact ⟨1, 1, by simp, by rw [← hbot]; simp⟩
  · refine ⟨Units.mk0 b hb0 ^ k, α, ?_, hgen⟩
    rw [hk, pow_mul, ← hb, ← map_pow, Units.val_pow_eq_pow_val, Units.val_mk0]

private theorem exists_isSplittingField_imp_exists_pow_eq (hζ : (primitiveRoots n K).Nonempty)
    (h : ∃ a : Kˣ, IsSplittingField K L (X ^ n - C (a : K))) :
    ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  obtain ⟨a, hsplit⟩ := h
  obtain ⟨ζ, hζ'⟩ := hζ
  rw [mem_primitiveRoots (NeZero.pos n)] at hζ'
  set α := rootOfSplitsXPowSubC (NeZero.pos n) (a : K) L
  have hα : α ^ n = algebraMap K L (a : K) := rootOfSplitsXPowSubC_pow (a : K) L
  refine ⟨a, α, hα, eq_top_iff.mpr ?_⟩
  have htop := hsplit.adjoin_rootSet
  rw [← IntermediateField.top_toSubalgebra] at htop
  have hsub : Algebra.adjoin K ((X ^ n - C (a : K)).rootSet L) ≤ K⟮α⟯.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    have hx' : x ^ n = algebraMap K L a := (Polynomial.mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp hx
    have hζL := hζ'.map_of_injective (algebraMap K L).injective
    have hmem : x ∈ nthRoots n (algebraMap K L a) := (mem_nthRoots (NeZero.pos n)).mpr hx'
    rw [hζL.nthRoots_eq hα] at hmem
    simp only [Multiset.mem_map, Multiset.mem_range] at hmem
    obtain ⟨i, -, rfl⟩ := hmem
    rw [← map_pow]
    exact K⟮α⟯.mul_mem (K⟮α⟯.algebraMap_mem (ζ ^ i)) (IntermediateField.mem_adjoin_simple_self K α)
  rw [htop] at hsub
  exact fun x _ ↦ hsub Algebra.mem_top

private theorem exists_pow_eq_imp_cyclic_finrank_dvd (hζ : (primitiveRoots n K).Nonempty)
    (h : ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤) :
    FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n := by
  obtain ⟨a, α, hα, hgen⟩ := h
  obtain ⟨ζ, hζ'⟩ := hζ
  rw [mem_primitiveRoots (NeZero.pos n)] at hζ'
  have := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ' hα hgen
  obtain ⟨-, -, hdvd, -⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ' hα hgen
  exact ⟨IsSplittingField.finiteDimensional L (X ^ n - C a),
    TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ' hα hgen,
    TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ' hα hgen, hdvd⟩

/-- **Four-way characterization of cyclic Galois extensions of degree dividing `n`.** When `K`
contains a primitive `n`-th root of unity (`n ≠ 0`), the following are equivalent for an arbitrary
field extension `L / K`:
1. `L / K` is finite-dimensional, Galois, and cyclic of degree `finrank K L ∣ n`;
2. `L = K⟮α⟯` for some `a : K` and `α : L` satisfying `α ^ n = algebraMap K L a`;
3. `L = K⟮α⟯` for some unit `a : Kˣ` and `α : L` satisfying `α ^ n = algebraMap K L a`;
4. `L` is a splitting field over `K` of `X ^ n - C (a : K)` for some unit `a : Kˣ`. -/
theorem isCyclic_finrank_dvd_tfae (hζ : (primitiveRoots n K).Nonempty) :
    List.TFAE [
      FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n,
      ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤,
      ∃ (a : Kˣ) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤,
      ∃ a : Kˣ, IsSplittingField K L (X ^ n - C (a : K))] := by
  tfae_have 1 → 3 := cyclic_finrank_dvd_imp_exists_units_pow_eq hζ
  tfae_have 3 → 4
  | ⟨a, α, hα, hgen⟩ => by
    obtain ⟨ζ, hζ'⟩ := hζ
    rw [mem_primitiveRoots (NeZero.pos n)] at hζ'
    exact ⟨a, TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ' hα hgen⟩
  tfae_have 4 → 2 := exists_isSplittingField_imp_exists_pow_eq hζ
  tfae_have 2 → 1 := exists_pow_eq_imp_cyclic_finrank_dvd hζ
  tfae_finish

/-- When `K` contains a primitive `n`-th root of unity (`n ≠ 0`), `L / K` is finite-dimensional,
Galois, and cyclic of degree dividing `n` if and only if `L = K⟮α⟯` for some `a : K` and `α : L`
with `α ^ n = algebraMap K L a`. -/
theorem isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq
    (hζ : (primitiveRoots n K).Nonempty) :
    (FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n) ↔
      ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ :=
  (isCyclic_finrank_dvd_tfae (L := L) hζ).out 1 2

/-- When `K` contains a primitive `n`-th root of unity (`n ≠ 0`), `L / K` is finite-dimensional,
Galois, and cyclic of degree dividing `n` if and only if `L = K⟮α⟯` for some unit `a : Kˣ` and
`α : L` with `α ^ n = algebraMap K L a`. -/
theorem isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_pow_eq
    (hζ : (primitiveRoots n K).Nonempty) :
    (FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n) ↔
      ∃ (a : Kˣ) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ :=
  (isCyclic_finrank_dvd_tfae (L := L) hζ).out 1 3

/-- When `K` contains a primitive `n`-th root of unity (`n ≠ 0`), `L / K` is finite-dimensional,
Galois, and cyclic of degree dividing `n` if and only if `L` is a splitting field over `K` of
`X ^ n - C (a : K)` for some unit `a : Kˣ`. -/
theorem isGalois_and_isCyclic_and_finrank_dvd_iff_exists_isSplittingField
    (hζ : (primitiveRoots n K).Nonempty) :
    (FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n) ↔
      ∃ a : Kˣ, IsSplittingField K L (X ^ n - C (a : K)) :=
  (isCyclic_finrank_dvd_tfae (L := L) hζ).out 1 4

end PrimitiveRoots

section EnoughRootsOfUnity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]
  [HasEnoughRootsOfUnity K n]

/-- Four-way `List.TFAE` characterization of cyclic Galois extensions of degree dividing `n` under
`[HasEnoughRootsOfUnity K n]`. -/
theorem isCyclic_finrank_dvd_tfae_of_hasEnoughRootsOfUnity :
    List.TFAE [
      FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n,
      ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤,
      ∃ (a : Kˣ) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤,
      ∃ a : Kˣ, IsSplittingField K L (X ^ n - C (a : K))] :=
  isCyclic_finrank_dvd_tfae (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)

/-- Under `[HasEnoughRootsOfUnity K n]`, `L / K` is finite-dimensional, Galois, and cyclic of
degree dividing `n` if and only if `L = K⟮α⟯` for some `a : K` and `α : L` with
`α ^ n = algebraMap K L a`. -/
theorem isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq_of_hasEnoughRootsOfUnity :
    (FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n) ↔
      ∃ (a : K) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ :=
  isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)

/-- Under `[HasEnoughRootsOfUnity K n]`, `L / K` is finite-dimensional, Galois, and cyclic of
degree dividing `n` if and only if `L = K⟮α⟯` for some unit `a : Kˣ` and `α : L` with
`α ^ n = algebraMap K L a`. -/
theorem isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_of_hasEnoughRootsOfUnity :
    (FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L ∣ n) ↔
      ∃ (a : Kˣ) (α : L), α ^ n = algebraMap K L a ∧ K⟮α⟯ = ⊤ :=
  isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_pow_eq
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)

end EnoughRootsOfUnity

end IsGalois

/-! ### 3. Degree-2 Kummer--Quadratic Extension Bridge -/

namespace Algebra

section QuadraticBridge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NeZero (2 : K)]

/-- Away from characteristic `2`, a field extension `L / K` is quadratic (`[L : K] = 2`) if and
only if `L / K` is finite-dimensional and Galois with `Nat.card Gal(L/K) = 2`. -/
theorem isQuadraticExtension_iff_isGalois_and_card_aut_eq_two :
    Algebra.IsQuadraticExtension K L ↔
      FiniteDimensional K L ∧ IsGalois K L ∧ Nat.card Gal(L/K) = 2 := by
  constructor
  · intro hq
    have : Algebra.IsSeparable K L :=
      TauCeti.Algebra.isSeparable_of_finrank_eq_two (NeZero.ne (2 : K))
        (Algebra.IsQuadraticExtension.finrank_eq_two K L)
    exact ⟨inferInstance, inferInstance, Algebra.IsQuadraticExtension.card_algEquiv_eq_two K L⟩
  · rintro ⟨hfd, hgal, hcard⟩
    exact ⟨(IsGalois.card_aut_eq_finrank K L).symm.trans hcard⟩

/-- Away from characteristic `2`, a field extension `L / K` is quadratic if and only if there
exist a nonsquare unit `a : Kˣ` (`¬ IsSquare a`) and a generator `α : L` satisfying
`α ^ 2 = algebraMap K L a` and `K⟮α⟯ = ⊤`. -/
theorem isQuadraticExtension_iff_exists_sq_eq_not_isSquare :
    Algebra.IsQuadraticExtension K L ↔
      ∃ (a : Kˣ) (α : L), ¬ IsSquare a ∧ α ^ 2 = algebraMap K L a ∧ K⟮α⟯ = ⊤ := by
  constructor
  · intro hq
    have htop : finrank K (⊤ : IntermediateField K L) = 2 := by
      rw [IntermediateField.finrank_top', Algebra.IsQuadraticExtension.finrank_eq_two K L]
    obtain ⟨α, -, hαbot, ⟨a, hα2⟩, hgen⟩ :=
      TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two htop
    have ha0 : a ≠ 0 := by
      rintro rfl
      have hα0 : α = 0 := (pow_eq_zero_iff two_ne_zero).mp (by rw [hα2, map_zero])
      exact hαbot (hα0 ▸ zero_mem _)
    refine ⟨Units.mk0 a ha0, α, ?_, hα2, hgen⟩
    rintro ⟨u, hu⟩
    have ha_eq : a = (u : K) ^ 2 := by simpa [sq] using congrArg Units.val hu
    have hsq : α ^ 2 = (algebraMap K L u) ^ 2 := by rw [hα2, ha_eq, map_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hαbot (h ▸ IntermediateField.algebraMap_mem _ _)
    · exact hαbot (h ▸ neg_mem (IntermediateField.algebraMap_mem _ _))
  · rintro ⟨a, α, ha, hα2, hgen⟩
    have haK : ¬ IsSquare (a : K) := by
      rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by rintro rfl; exact a.ne_zero (by simp at hb)
      exact ha ⟨Units.mk0 b hb0, Units.ext (by simpa using hb)⟩
    have hfin2 : finrank K K⟮α⟯ = 2 :=
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hα2 haK
    rw [hgen, IntermediateField.finrank_top'] at hfin2
    exact ⟨hfin2⟩

/-- Away from characteristic `2`, a field extension `L / K` is quadratic if and only if `L / K` is
finite-dimensional, equals the degree-`2` Kummer field of its radicand subgroup
`Rad₂(L/K) = ((Lˣ)²).comap (Units.map (algebraMap K L))`, and `[Rad₂(L/K) : (Kˣ)²] = 2`. -/
theorem isQuadraticExtension_iff_kummerField_eq_top :
    Algebra.IsQuadraticExtension K L ↔
      FiniteDimensional K L ∧
        TauCeti.kummerField L 2
          ((powMonoidHom 2 : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L).toMonoidHom)) = ⊤ ∧
        (powMonoidHom 2 : Kˣ →* Kˣ).range.relIndex
          ((powMonoidHom 2 : Lˣ →* Lˣ).range.comap
            (Units.map (algebraMap K L).toMonoidHom)) = 2 := by
  set P := (powMonoidHom 2 : Kˣ →* Kˣ).range
  set Δ := (powMonoidHom 2 : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L).toMonoidHom)
  have hroots : ∀ a ∈ Δ, ∃ x : L, x ^ 2 = algebraMap K L a := by
    rintro a ⟨u, hu⟩
    exact ⟨u, by simpa [powMonoidHom_apply] using congrArg Units.val hu⟩
  constructor
  · intro hq
    have hfd : FiniteDimensional K L := inferInstance
    obtain ⟨a, α, ha, hα2, hgen⟩ := isQuadraticExtension_iff_exists_sq_eq_not_isSquare.mp hq
    have hα0 : α ≠ 0 := TauCeti.ne_zero_of_pow_eq_algebraMap hα2
    have haΔ : a ∈ Δ := ⟨Units.mk0 α hα0, Units.ext (by simpa [powMonoidHom_apply] using hα2)⟩
    have htop : TauCeti.kummerField L 2 Δ = ⊤ :=
      top_le_iff.mp (hgen ▸ IntermediateField.adjoin_simple_le_iff.mpr
        (TauCeti.mem_kummerField_of_pow_eq haΔ hα2))
    have hPΔ : P ≤ Δ := by
      rintro _ ⟨c, rfl⟩
      exact ⟨Units.map (algebraMap K L).toMonoidHom c, by simp⟩
    have hΔ_le : Δ ≤ P ⊔ Subgroup.zpowers a := by
      intro c ⟨u, hu⟩
      have hu2 : (u : L) ^ 2 = algebraMap K L c := by
        simpa [powMonoidHom_apply] using congrArg Units.val hu
      by_cases huK : (u : L) ∈ (⊥ : IntermediateField K L)
      · obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp huK
        have hk0 : k ≠ 0 := by rintro rfl; exact u.ne_zero (by simpa using hk.symm)
        have hcP : c ∈ P := ⟨Units.mk0 k hk0, Units.ext <| (algebraMap K L).injective <| by
          simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hk]
          exact hu2⟩
        exact Subgroup.mem_sup_left hcP
      · have hKu : K⟮(u : L)⟯ = ⊤ := by
          have hfin_u : finrank K K⟮(u : L)⟯ = 2 := by
            have h2mem : (u : L) ^ 2 ∈ (⊥ : IntermediateField K L) := by
              rw [hu2]; exact IntermediateField.algebraMap_mem _ _
            have h := (⊥ : IntermediateField K L).finrank_sup_adjoin_simple_eq_mul_two h2mem huK
            rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h
          exact IntermediateField.eq_of_le_of_finrank_eq le_top
            (by rw [hfin_u, IntermediateField.finrank_top',
              Algebra.IsQuadraticExtension.finrank_eq_two K L])
        obtain ⟨t, ht⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hα2 hu2
          (hgen.trans hKu.symm)
        have ht0 : t ≠ 0 := by
          rintro rfl
          exact mul_ne_zero a.ne_zero c.ne_zero (by simp at ht)
        have hacP : a * c ∈ P :=
          ⟨Units.mk0 t ht0, Units.ext (by simpa [powMonoidHom_apply, sq] using ht.symm)⟩
        rw [show c = a⁻¹ * (a * c) by group]
        exact mul_mem (Subgroup.mem_sup_right (Subgroup.inv_mem _ (Subgroup.mem_zpowers a)))
          (Subgroup.mem_sup_left hacP)
    have hΔ_eq : Δ = P ⊔ Subgroup.zpowers a :=
      le_antisymm hΔ_le (sup_le hPΔ (Subgroup.zpowers_le.mpr haΔ))
    have hsurj : ∀ q : Δ ⧸ P.subgroupOf Δ, q = 1 ∨ q = QuotientGroup.mk ⟨a, haΔ⟩ := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rw [hΔ_eq, Subgroup.mem_sup] at hx
      obtain ⟨p, hp, z, hz, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hp_mk : (QuotientGroup.mk ⟨p, hPΔ hp⟩ : Δ ⧸ P.subgroupOf Δ) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hp)
      have hsplit_mk : (QuotientGroup.mk ⟨p * a ^ k, hx⟩ : Δ ⧸ P.subgroupOf Δ) =
          QuotientGroup.mk ⟨p, hPΔ hp⟩ * (QuotientGroup.mk ⟨a, haΔ⟩) ^ k := by
        rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul]
        rfl
      let _ : Group (Δ ⧸ P.subgroupOf Δ) := inferInstance
      rw [hsplit_mk, hp_mk, one_mul]
      have ha2_mem : (⟨a, haΔ⟩ : Δ) ^ 2 ∈ P.subgroupOf Δ :=
        Subgroup.mem_subgroupOf.mpr ⟨a, by simp [powMonoidHom_apply, sq]⟩
      have hsq_one : (QuotientGroup.mk ⟨a, haΔ⟩ : Δ ⧸ P.subgroupOf Δ) ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr ha2_mem]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [show m + m = 2 * m by ring, zpow_mul, zpow_two, ← sq, hsq_one, one_zpow]
      · right
        rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hsq_one, one_zpow, one_mul]
    have hne1 : (QuotientGroup.mk ⟨a, haΔ⟩ : Δ ⧸ P.subgroupOf Δ) ≠ 1 := by
      rw [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      rintro ⟨c, hc⟩
      exact ha ⟨c, by simpa [powMonoidHom_apply, sq] using hc.symm⟩
    have hidx : P.relIndex Δ = 2 :=
      (Nat.card_eq_two_iff' 1).mpr ⟨QuotientGroup.mk ⟨a, haΔ⟩, hne1,
        fun q hq1 ↦ (hsurj q).resolve_left hq1⟩
    exact ⟨hfd, htop, hidx⟩
  · rintro ⟨_, htop, hidx⟩
    have : P.IsFiniteRelIndex Δ := ⟨by rw [hidx]; decide⟩
    have hfin := TauCeti.finrank_kummerField (E := L) (n := 2) (Δ := Δ) hroots
    rw [htop, IntermediateField.finrank_top', hidx] at hfin
    exact ⟨hfin⟩

/-- **Four-way Kummer--quadratic extension `List.TFAE`.** Over a field `K` with `2 ≠ 0`, the
following are equivalent for any field extension `L / K`:
1. `Algebra.IsQuadraticExtension K L` (`[L : K] = 2`);
2. `L / K` is finite-dimensional and Galois with `Nat.card Gal(L/K) = 2`;
3. there exist a nonsquare unit `a : Kˣ` and `α : L` with `α ^ 2 = algebraMap K L a` and
   `K⟮α⟯ = ⊤`;
4. `L / K` is finite-dimensional, `kummerField L 2 Rad₂(L/K) = ⊤`, and
   `[Rad₂(L/K) : (Kˣ)²] = 2`. -/
theorem isQuadraticExtension_kummer_tfae :
    List.TFAE [
      Algebra.IsQuadraticExtension K L,
      FiniteDimensional K L ∧ IsGalois K L ∧ Nat.card Gal(L/K) = 2,
      ∃ (a : Kˣ) (α : L), ¬ IsSquare a ∧ α ^ 2 = algebraMap K L a ∧ K⟮α⟯ = ⊤,
      FiniteDimensional K L ∧
        TauCeti.kummerField L 2
          ((powMonoidHom 2 : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L).toMonoidHom)) = ⊤ ∧
        (powMonoidHom 2 : Kˣ →* Kˣ).range.relIndex
          ((powMonoidHom 2 : Lˣ →* Lˣ).range.comap
            (Units.map (algebraMap K L).toMonoidHom)) = 2] := by
  tfae_have 1 ↔ 2 := isQuadraticExtension_iff_isGalois_and_card_aut_eq_two
  tfae_have 1 ↔ 3 := isQuadraticExtension_iff_exists_sq_eq_not_isSquare
  tfae_have 1 ↔ 4 := isQuadraticExtension_iff_kummerField_eq_top
  tfae_finish

/-- **Unique Galois conjugation on a quadratic extension away from characteristic `2`.** In any
quadratic extension `L / K` with `2 ≠ 0` in `K`, there exists a unique nontrivial `K`-automorphism
`σ : L ≃ₐ[K] L` (`σ ≠ .refl`), and `σ` negates every element `α ∉ range (algebraMap K L)` whose
square lies in `K`. -/
theorem IsQuadraticExtension.existsUnique_algEquiv_ne_refl_and_apply_eq_neg
    [Algebra.IsQuadraticExtension K L] :
    ∃! σ : L ≃ₐ[K] L, σ ≠ .refl ∧
      ∀ {α : L} {a : K}, α ∉ Set.range (algebraMap K L) → α ^ 2 = algebraMap K L a →
        σ α = -α := by
  have : Algebra.IsSeparable K L :=
    TauCeti.Algebra.isSeparable_of_finrank_eq_two (NeZero.ne (2 : K))
      (_root_.Algebra.IsQuadraticExtension.finrank_eq_two K L)
  obtain ⟨σ, hσ⟩ := _root_.Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  refine ⟨σ, ⟨hσ, fun {α} {a} hαK hα2 ↦ ?_⟩, fun τ ⟨hτ, _⟩ ↦ ?_⟩
  · exact (σ.apply_eq_or_eq_neg_of_sq_eq hα2).resolve_left fun hfix ↦
      hαK ((_root_.Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self K L hσ).mpr
        hfix)
  · exact (_root_.Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ τ).resolve_left hτ

end QuadraticBridge

section QuadraticWitnesses

/-- Concrete positive witness over `ℚ`: the splitting field of the irreducible quadratic binomial
`X ^ 2 - C (2 : ℚ)` is a quadratic field extension of `ℚ`. -/
theorem isQuadraticExtension_splittingField_X_sq_sub_two_rat :
    Algebra.IsQuadraticExtension ℚ (SplittingField (X ^ 2 - C (2 : ℚ))) := by
  have hirr : Irreducible (X ^ 2 - C (2 : ℚ)) :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦
      pow_ne_of_irreducible_X_pow_sub_C Polynomial.irreducible_X_pow_four_sub_C_two_rat
        (by decide : 2 ∣ 4) (by decide) b hb
  have hζ : (primitiveRoots 2 ℚ).Nonempty := HasEnoughRootsOfUnity.primitiveRoots_nonempty ℚ 2
  exact ⟨finrank_of_isSplittingField_X_pow_sub_C hζ hirr (SplittingField (X ^ 2 - C (2 : ℚ)))⟩

/-- Concrete negative witness: no field `K` is a quadratic extension of itself
(`[K : K] = 1 ≠ 2`). -/
theorem not_isQuadraticExtension_self (K : Type*) [Field K] :
    ¬ Algebra.IsQuadraticExtension K K := by
  intro h
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two K K
  rw [Module.finrank_self] at h2
  exact absurd h2 (by decide)

end QuadraticWitnesses

end Algebra

end PaperLib
