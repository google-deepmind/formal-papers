/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Classification
public import TauCeti.NumberTheory.LocalField.SquareClass

import TauCeti.Algebra.Ring.Int.Units
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Symbol
import TauCeti.NumberTheory.LocalField.QuadraticForm.Representation

/-!
# Local Quadratic Form Theory, Springer's Theorem, and Sum-of-Squares Length

Reusable Layer 3 local-field and discrete-valuation quadratic form infrastructure built directly
on canonical `TauCeti` and `PaperLib` carriers:
1. `Ring.sumSqLength`: general semiring/ring/field API and witnesses (`ZMod 3`, `ZMod 5`, `ℤ`).
2. `TauCeti.RegularFormClass`: local anisotropic rank classification (`0`–`4`), odd-residue
   simplifications, and unimodular/even-valuation reductions.
3. Springer's theorem (Lam VI.1.9): `TauCeti.residueUnitForm`, isotropy criterion, Witt-index
   formula, and anisotropic-dimension formula.
4. Local square-class structure, local `sumSqLength` (`≤ 3`, `= 2`, `= 3`), `stufe` /
   `pythagorasNumber`, and `TauCeti.FunctionField` completion bridges.

## Source correspondence

Under:
- `Ring.sumSqLength`, API, and concrete witnesses.
- local anisotropic rank classification (`0`–`4`) and
  odd-residue / unimodular reductions.
- `TauCeti.residueUnitForm`, Springer's isotropy criterion, Witt
  index formula, and anisotropic-dimension formula.
- local square-class uniqueness, Hilbert-symbol bridges,
  local `sumSqLength` classification, and `TauCeti.FunctionField` completion bridges.

## References

* Mawunyo Kofi Darkey-Mensah, *Algorithms for quadratic forms over global function fields of odd
  characteristic*, arXiv:2104.10547 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ValuativeRel WithZero
open IsLocalRing QuadraticMap

/-! ### 1. Sum-of-squares length `Ring.sumSqLength` -/

namespace Ring

/-- The *sum-of-squares length* $\ell(a) \in \mathbb{N} \cup \{\infty\}$ of `a : R`: the infimum
in `ℕ∞` of positive integers $m \ge 1$ with $a \in \Sigma_m(R)$ (`⊤` if not a sum of squares). -/
noncomputable def sumSqLength {R : Type*} [CommSemiring R] (a : R) : ℕ∞ :=
  sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) = n ∧ a ∈ sumSqBounded R m}

/-- Definitional expansion of `Ring.sumSqLength`. -/
theorem sumSqLength_def {R : Type*} [CommSemiring R] (a : R) :
    sumSqLength a =
      sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) = n ∧ a ∈ sumSqBounded R m} := rfl

section SumSqLengthSemiring
variable {R : Type*} [CommSemiring R]

/-- Every element of a commutative semiring satisfies `1 ≤ sumSqLength a`. -/
theorem one_le_sumSqLength (a : R) : 1 ≤ sumSqLength a :=
  le_sInf fun _ ⟨_, hm, h, _⟩ ↦ h ▸ Nat.one_le_cast.mpr hm

/-- The sum-of-squares length of any element is nonzero. -/
@[simp] theorem sumSqLength_ne_zero (a : R) : sumSqLength a ≠ 0 :=
  fun h0 ↦ not_le_of_gt zero_lt_one (h0 ▸ one_le_sumSqLength a)

/-- For $m \ge 1$, $\ell(a) \le m$ if and only if $a \in \Sigma_m(R)$. -/
theorem sumSqLength_le_nat_iff {a : R} {m : ℕ} (hm : 1 ≤ m) :
    sumSqLength a ≤ (m : ℕ∞) ↔ a ∈ sumSqBounded R m := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ sInf_le ⟨m, hm, rfl, hmem⟩⟩
  obtain ⟨_, ⟨k, _, rfl, hk⟩, hk_lt⟩ := sInf_lt_iff.mp
    (lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self m : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞)))
  exact sumSqBounded_mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hk_lt)) hk

/-- Upper-bound characterization of `Ring.sumSqLength` against any `b : ℕ∞`. -/
theorem sumSqLength_le_iff {a : R} {b : ℕ∞} :
    sumSqLength a ≤ b ↔ b = ⊤ ∨ ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) ≤ b ∧ a ∈ sumSqBounded R m := by
  cases b with | top => simp | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun h0 ↦ absurd (nonpos_iff_eq_zero.mp h0 ▸ one_le_sumSqLength a) (by decide), fun h ↦
        h.elim (fun ht ↦ absurd ht (ENat.natCast_ne_top 0))
          fun ⟨_, _, hm0, _⟩ ↦ absurd (Nat.cast_le.mp hm0) (by omega)⟩
    · rw [sumSqLength_le_nat_iff hn]; simp only [ENat.natCast_ne_top, Nat.cast_le, false_or]
      exact ⟨fun h ↦ ⟨n, hn, le_rfl, h⟩, fun ⟨_, _, hmn, hm⟩ ↦ sumSqBounded_mono hmn hm⟩

/-- Exact finite-value characterization of `Ring.sumSqLength` for positive $n \ge 1$. -/
theorem sumSqLength_eq_nat_iff {a : R} {n : ℕ} (hn : 1 ≤ n) :
    sumSqLength a = (n : ℕ∞) ↔
      a ∈ sumSqBounded R n ∧ ∀ m : ℕ, 1 ≤ m → m < n → a ∉ sumSqBounded R m :=
  ⟨fun heq ↦ ⟨(sumSqLength_le_nat_iff hn).mp heq.le, fun _ hm1 hmn hmem ↦
      absurd (Nat.cast_le.mp (heq ▸ (sumSqLength_le_nat_iff hm1).mpr hmem)) (by omega)⟩,
    fun ⟨hmem, hmin⟩ ↦ le_antisymm ((sumSqLength_le_nat_iff hn).mpr hmem)
      (le_sInf fun _ ⟨m, hm1, h, hm⟩ ↦ by
        by_contra! hlt; exact hmin m hm1 (Nat.cast_lt.mp (h ▸ hlt)) hm)⟩

/-- An element has sum-of-squares length `1` if and only if it is a square. -/
theorem sumSqLength_eq_one_iff {a : R} : sumSqLength a = 1 ↔ IsSquare a := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, sumSqLength_eq_nat_iff le_rfl,
    mem_sumSqBounded_one_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ ↦ by omega⟩⟩

/-- An element has sum-of-squares length `⊤` if and only if it is not a sum of squares. -/
theorem sumSqLength_eq_top_iff {a : R} : sumSqLength a = ⊤ ↔ ¬ IsSumSq a := by
  rw [sumSqLength_def, sInf_eq_top]
  exact ⟨fun h hs ↦ let ⟨m, hm1, hm⟩ := exists_pos_mem_sumSqBounded_of_isSumSq hs
      ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, hm1, rfl, hm⟩),
    fun hn _ ⟨_, _, _, hm⟩ ↦ False.elim (hn (isSumSq_of_mem_sumSqBounded hm))⟩

/-- An element has finite sum-of-squares length if and only if it is a sum of squares. -/
theorem sumSqLength_lt_top_iff {a : R} : sumSqLength a < ⊤ ↔ IsSumSq a := by
  rw [lt_top_iff_ne_top, ne_eq, sumSqLength_eq_top_iff, not_not]

/-- Zero is a square, so its sum-of-squares length is `1`. -/
@[simp] theorem sumSqLength_zero : sumSqLength (0 : R) = 1 := sumSqLength_eq_one_iff.mpr .zero

/-- One is a square, so its sum-of-squares length is `1`. -/
@[simp] theorem sumSqLength_one : sumSqLength (1 : R) = 1 := sumSqLength_eq_one_iff.mpr .one

/-- The sum-of-squares length of any sum of squares is bounded above by `Ring.pythagorasNumber`. -/
theorem sumSqLength_le_pythagorasNumber {a : R} (ha : IsSumSq a) :
    sumSqLength a ≤ pythagorasNumber R :=
  pythagorasNumber_def R ▸ le_sInf fun _ ⟨_, hm1, h, hsub⟩ ↦
    h ▸ (sumSqLength_le_nat_iff hm1).mpr (hsub (Subsemiring.mem_sumSq.mpr ha))

/-- Ring homomorphisms cannot increase the sum-of-squares length. -/
theorem sumSqLength_le_of_ringHom {S : Type*} [CommSemiring S] (φ : R →+* S) (a : R) :
    sumSqLength (φ a) ≤ sumSqLength a :=
  le_sInf fun _ ⟨_, hm1, h, hm⟩ ↦ h ▸ (sumSqLength_le_nat_iff hm1).mpr (map_mem_sumSqBounded φ hm)

/-- Ring isomorphisms preserve the sum-of-squares length. -/
theorem sumSqLength_congr {S : Type*} [CommSemiring S] (e : R ≃+* S) (a : R) :
    sumSqLength (e a) = sumSqLength a :=
  le_antisymm (sumSqLength_le_of_ringHom e.toRingHom a)
    (by simpa using sumSqLength_le_of_ringHom e.symm.toRingHom (e a))

/-- Multiplying by a square cannot increase the sum-of-squares length. -/
theorem sumSqLength_mul_sq_le (a c : R) : sumSqLength (a * c ^ 2) ≤ sumSqLength a :=
  le_sInf fun _ ⟨_, hm1, h, hm⟩ ↦
    h ▸ (sumSqLength_le_nat_iff hm1).mpr (mul_sq_mem_sumSqBounded hm c)

end SumSqLengthSemiring

/-- In any commutative ring `R`, the sum-of-squares length of `-1` equals `Ring.stufe R`. -/
theorem sumSqLength_neg_one_eq_stufe (R : Type*) [CommRing R] :
    sumSqLength (-1 : R) = stufe R := by rw [sumSqLength_def, stufe_def]

/-- Over a field `K`, scaling by a nonzero square preserves `Ring.sumSqLength`. -/
theorem sumSqLength_mul_sq_eq {K : Type*} [Field K] (a : K) {c : K} (hc : c ≠ 0) :
    sumSqLength (a * c ^ 2) = sumSqLength a :=
  le_antisymm (sumSqLength_mul_sq_le a c) <| by
    have h := sumSqLength_mul_sq_le (a * c ^ 2) c⁻¹
    rwa [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc), mul_one] at h

/-- Witness: over `ZMod 3`, `2 = 1 ^ 2 + 1 ^ 2` is not a square, so its length is `2`. -/
theorem sumSqLength_two_zmod_three : sumSqLength (2 : ZMod 3) = 2 := by
  rw [show (2 : ZMod 3) = -1 by decide, sumSqLength_neg_one_eq_stufe, stufe_zmod_three]

/-- Witness: over `ZMod 5`, `4 = 2 ^ 2` is a square, so its length is `1`. -/
theorem sumSqLength_four_zmod_five : sumSqLength (4 : ZMod 5) = 1 :=
  sumSqLength_eq_one_iff.mpr ⟨2, by decide⟩

/-- Witness: over `ℤ`, `-1` is not a sum of squares, so its length is `⊤`. -/
theorem sumSqLength_neg_one_int : sumSqLength (-1 : ℤ) = ⊤ :=
  sumSqLength_eq_top_iff.mpr fun h ↦ by have : (0 : ℤ) ≤ -1 := h.nonneg; omega

/-- Witness: over `ℤ`, `2 = 1 ^ 2 + 1 ^ 2` is not a square, so its length is `2`. -/
theorem sumSqLength_two_int : sumSqLength (2 : ℤ) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, sumSqLength_eq_nat_iff (by omega)]
  refine ⟨mem_sumSqBounded_two_iff.mpr ⟨1, 1, by norm_num⟩, fun m hm1 hm2 hm ↦ ?_⟩
  obtain rfl : m = 1 := (by omega); obtain ⟨r, hr⟩ := mem_sumSqBounded_one_iff.mp hm
  rcases (by omega : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r) with h | rfl | rfl | rfl | h <;>
    nlinarith

end Ring

/-! ### 2. Complete Local Anisotropic Dimension Classification & Unimodular Reduction -/

namespace TauCeti

section OddResidueHilbertBase

private lemma unitsMap_subtype_neg_one {L : Type*} [Field L] [ValuativeRel L] :
    Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (-1 : 𝒪[L]ˣ) = (-1 : Lˣ) := Units.ext (by simp)

private lemma unitsMap_residue_neg_one {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) (-1 : 𝒪[L]ˣ) = (-1 : 𝓀[L]ˣ) := Units.ext (by simp)

private lemma even_toAdd_prod {ι : Type*} (s : Finset ι) {f : ι → Multiplicative ℤ}
    (hf : ∀ i ∈ s, Even (f i).toAdd) : Even (∏ i ∈ s, f i).toAdd := by
  induction s using Finset.cons_induction with | empty => exact ⟨0, by simp⟩ | cons a s _ ih =>
    rw [Finset.prod_cons, toAdd_mul]; exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private lemma eq_unit_mul_sq_of_even_val {a : Lˣ} (ha : Even (normalizedValuation L a).toAdd) :
    ∃ (u : 𝒪[L]ˣ) (c : Lˣ), a = Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) u * c ^ 2 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer L; obtain ⟨k, hk⟩ := ha
  refine ⟨unitFiltrationToIntegerUnits 0
    ⟨_, mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def π).mp hπ) a⟩, π ^ k, ?_⟩
  rw [unitsMap_subtype_unitFiltrationToIntegerUnits, mul_assoc, ← zpow_natCast (π ^ k) 2,
    ← zpow_mul, ← zpow_add, show -(normalizedValuation L a).toAdd + k * (2 : ℕ) = 0 by omega,
    zpow_zero, mul_one]

/-- Over a nonarchimedean local field of odd residue characteristic, `(-1, -1)_L = 1`. -/
theorem hilbertSymbol_neg_one_neg_one_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L])) :
    hilbertSymbol (-1 : Lˣ) (-1) = 1 := by
  have h := hilbertSymbol_units_map_eq_one (K := L) h2 (-1 : 𝒪[L]ˣ) (-1 : 𝒪[L]ˣ)
  rwa [show Units.map (algebraMap 𝒪[L] L : 𝒪[L] →* L) (-1 : 𝒪[L]ˣ) = (-1 : Lˣ) from
    Units.ext (by simp)] at h

/-- In odd residue characteristic, two elements of even valuation have trivial Hilbert symbol. -/
theorem hilbertSymbol_eq_one_of_even_valuation (h2 : IsUnit (2 : 𝒪[L])) {a b : Lˣ}
    (ha : Even (normalizedValuation L a).toAdd) (hb : Even (normalizedValuation L b).toAdd) :
    hilbertSymbol a b = 1 := by
  obtain ⟨ua, ca, rfl⟩ := eq_unit_mul_sq_of_even_val ha
  obtain ⟨ub, cb, rfl⟩ := eq_unit_mul_sq_of_even_val hb
  rw [hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]
  exact hilbertSymbol_units_map_eq_one (K := L) h2 ua ub

end OddResidueHilbertBase

namespace RegularFormClass

private lemma choose_two_mod_two : ∀ n : ℕ, n.choose 2 % 2 = (n / 2) % 2
  | 0 | 1 => rfl
  | k + 2 => by
    have h1 : (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 :=
      Nat.choose_succ_succ (k + 1) 1
    have h2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    simp only [Nat.choose_one_right] at h1 h2
    have ih := choose_two_mod_two k; rw [show (k + 2) / 2 = k / 2 + 1 by omega]; omega

private lemma nsmul_eq_of_mod_two_eq {K : Type*} [Field K] (x : SquareClassGroup K)
    {a b : ℕ} (h : a % 2 = b % 2) : a • x = b • x := by
  have step (n : ℕ) : n • x = (n % 2) • x := by
    conv_lhs => rw [← Nat.div_add_mod n 2, add_nsmul, mul_nsmul',
      ZModModule.char_nsmul_eq_zero 2 ((n / 2) • x), zero_add]
  rw [step a, step b, h]

/-- Passing to the anisotropic part preserves the signed discriminant (char ≠ 2). -/
@[simp] theorem signedDiscr_anisotropicPart {K : Type*} [Field K] [Invertible (2 : K)]
    (c : RegularFormClass K) : signedDiscr c.anisotropicPart = signedDiscr c := by
  conv_rhs => rw [wittDecomposition c, signedDiscr_nsmul_hyperbolicClass_add]

section LocalAnisotropicClassification
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Invertible (2 : L)]

private lemma hilbertSymbolOnSquareClasses_nsmul_left (m : ℕ) (x y : SquareClassGroup L) :
    hilbertSymbolOnSquareClasses (m • x) y = hilbertSymbolOnSquareClasses x y ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [succ_nsmul, hilbertSymbolOnSquareClasses_add_left, ih, pow_succ]

/-- Every regular form class over a nonarchimedean local field has anisotropic rank ≤ 4. -/
theorem anisotropicPart_rank_le_four (c : RegularFormClass L) : c.anisotropicPart.rank ≤ 4 := by
  by_contra! hgt; exact not_anisotropic_of_five_le_rank hgt (anisotropic_anisotropicPart c)

/-- Exact local Hasse invariant of `m` hyperbolic planes plus a rank-one form `⟨d⟩`. -/
theorem localHasse_nsmul_hyperbolicClass_add_rankOne (m : ℕ) (d : Lˣ) :
    localHasse (m • hyperbolicClass L + Quotient.mk (regularFormSetoid L) ⟨1, fun _ ↦ d⟩) =
      hilbertSymbol (-1 : Lˣ) (-1) ^ m.choose 2 *
        hilbertSymbolOnSquareClasses (squareClass (-1 : Lˣ)) (squareClass d) ^ m := by
  rw [localHasse_add, localHasse_nsmul_hyperbolicClass, localHasse_mk_rankOne, mul_one,
    discr_nsmul, discr_hyperbolicClass, discr_mk, Fin.prod_univ_one,
    hilbertSymbolOnSquareClasses_nsmul_left]

/-- **Rank `0` anisotropic part (hyperbolicity)** over a nonarchimedean local field. -/
theorem anisotropicPart_rank_eq_zero_iff (c : RegularFormClass L) :
    c.anisotropicPart.rank = 0 ↔
      Even c.rank ∧ c.signedDiscr = 0 ∧
        localHasse c = hilbertSymbol (-1 : Lˣ) (-1) ^ (c.rank / 2).choose 2 := by
  have hrank := rank_eq_two_mul_wittIndex_add c
  refine ⟨fun h0 ↦ ?_, fun ⟨⟨k, hk⟩, hsd, hhasse⟩ ↦ ?_⟩
  · have ha : c.anisotropicPart = 0 := rank_eq_zero_iff.mp h0
    have hc : c = c.wittIndex • hyperbolicClass L := by simpa [ha] using wittDecomposition c
    refine ⟨⟨c.wittIndex, by omega⟩, by rw [← signedDiscr_anisotropicPart, ha, signedDiscr_zero],
      ?_⟩
    rw [show c.rank / 2 = c.wittIndex by omega]; exact (eq_nsmul_hyperbolicClass_iff.mp hc).2.2
  · have hdiv : c.rank / 2 = k := by omega
    rw [hdiv] at hhasse
    have hdiscr : discr c = k • squareClass (-1 : Lˣ) := by
      rw [discr_eq_sign_add_signedDiscr, hsd, add_zero]
      exact nsmul_eq_of_mod_two_eq _ (by rw [choose_two_mod_two, hdiv])
    have hc : c = k • hyperbolicClass L + 0 := by
      rw [add_zero]; exact eq_nsmul_hyperbolicClass_iff.mpr ⟨by omega, hdiscr, hhasse⟩
    rw [anisotropicPart_eq anisotropic_zero hc, rank_zero]

/-- **Rank `1` anisotropic part** over a nonarchimedean local field. -/
theorem anisotropicPart_rank_eq_one_iff (c : RegularFormClass L) :
    c.anisotropicPart.rank = 1 ↔
      Odd c.rank ∧
        localHasse c = hilbertSymbol (-1 : Lˣ) (-1) ^ (c.rank / 2).choose 2 *
          hilbertSymbolOnSquareClasses (squareClass (-1 : Lˣ)) c.signedDiscr ^ (c.rank / 2) := by
  have hrank := rank_eq_two_mul_wittIndex_add c
  refine ⟨fun h1 ↦ ?_, fun ⟨⟨k, hk⟩, hhasse⟩ ↦ ?_⟩
  · obtain ⟨⟨n, w⟩, hp⟩ := Quotient.exists_rep c.anisotropicPart
    obtain rfl : n = 1 := by
      have := congrArg rank hp; rw [rank_mk] at this; exact this.trans h1
    have hsd : c.signedDiscr = squareClass (w 0) := by
      rw [← signedDiscr_anisotropicPart, ← hp, signedDiscr_mk]; simp
    refine ⟨⟨c.wittIndex, by omega⟩, ?_⟩
    conv_lhs => rw [wittDecomposition c, ← hp,
      show w = fun _ ↦ w 0 from funext fun j ↦ congrArg w (Subsingleton.elim j 0)]
    rw [localHasse_nsmul_hyperbolicClass_add_rankOne, show c.rank / 2 = c.wittIndex by omega, hsd]
  · obtain ⟨d, hd⟩ : ∃ d : Lˣ, squareClass d = c.signedDiscr :=
      ⟨_, squareClass_toMul_out c.signedDiscr⟩
    have hceq : c = k • hyperbolicClass L + Quotient.mk (regularFormSetoid L) ⟨1, fun _ ↦ d⟩ :=
      eq_iff_rank_eq_and_signedDiscr_eq_and_localHasse_eq.mpr
        ⟨by rw [rank_add, rank_nsmul_hyperbolicClass, rank_mk]; omega,
         by rw [signedDiscr_nsmul_hyperbolicClass_add, signedDiscr_mk_rankOne, hd],
         by rw [localHasse_nsmul_hyperbolicClass_add_rankOne, hd,
           show k = c.rank / 2 by omega, hhasse]⟩
    rw [anisotropicPart_eq (anisotropic_of_rank_le_one (by rw [rank_mk])) hceq, rank_mk]

/-- **Rank `2` anisotropic part**: `anisotropicPart.rank = 2` iff rank is even and signed
discriminant is nontrivial. -/
theorem anisotropicPart_rank_eq_two_iff (c : RegularFormClass L) :
    c.anisotropicPart.rank = 2 ↔ Even c.rank ∧ c.signedDiscr ≠ 0 := by
  have hrank := rank_eq_two_mul_wittIndex_add c
  have hle := anisotropicPart_rank_le_four c; have hani := anisotropic_anisotropicPart c
  refine ⟨fun h2 ↦ ⟨⟨c.wittIndex + 1, by omega⟩, fun hsd ↦ ?_⟩, fun ⟨⟨k, hk⟩, hsd⟩ ↦ ?_⟩
  · rw [← signedDiscr_anisotropicPart] at hsd
    exact (not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two h2).mpr (by
      rw [discr_eq_sign_add_signedDiscr, hsd, add_zero, h2, show Nat.choose 2 2 = 1 from rfl,
        one_nsmul]) hani
  · rcases (by omega : c.anisotropicPart.rank = 0 ∨ c.anisotropicPart.rank = 2 ∨
        c.anisotropicPart.rank = 4) with h0 | h2 | h4
    · exact absurd ((anisotropicPart_rank_eq_zero_iff c).mp h0).2.1 hsd
    · exact h2
    · exfalso; apply hsd; rw [← signedDiscr_anisotropicPart]
      have hnot := mt (not_anisotropic_iff_discr_ne_zero_or_localHasse_eq_of_rank_eq_four h4).mpr
        (not_not.mpr hani)
      rw [not_or, not_not] at hnot; rw [signedDiscr_eq_sign_add_discr, h4, hnot.1, add_zero]
      exact (nsmul_eq_of_mod_two_eq _ (by rfl : Nat.choose 4 2 % 2 = 0 % 2)).trans (zero_nsmul _)

/-- **Rank `3` anisotropic part** over a nonarchimedean local field. -/
theorem anisotropicPart_rank_eq_three_iff (c : RegularFormClass L) :
    c.anisotropicPart.rank = 3 ↔ Odd c.rank ∧
      localHasse c = -(hilbertSymbol (-1 : Lˣ) (-1) ^ (c.rank / 2).choose 2 *
        hilbertSymbolOnSquareClasses (squareClass (-1 : Lˣ)) c.signedDiscr ^ (c.rank / 2)) := by
  have hrank := rank_eq_two_mul_wittIndex_add c; have hle := anisotropicPart_rank_le_four c
  refine ⟨fun h3 ↦ ⟨⟨c.wittIndex + 1, by omega⟩, Int.units_ne_iff_eq_neg.mp fun heq ↦ by
      have := (anisotropicPart_rank_eq_one_iff c).mpr ⟨⟨c.wittIndex + 1, by omega⟩, heq⟩; omega⟩,
    fun ⟨⟨k, hk⟩, hhasse⟩ ↦ ?_⟩
  rcases (by omega : c.anisotropicPart.rank = 1 ∨ c.anisotropicPart.rank = 3) with h1 | h3
  · exact absurd (((anisotropicPart_rank_eq_one_iff c).mp h1).2.symm.trans hhasse)
      (Int.units_ne_iff_eq_neg.mpr (neg_neg _).symm)
  · exact h3

/-- **Rank `4` anisotropic part** over a nonarchimedean local field. -/
theorem anisotropicPart_rank_eq_four_iff (c : RegularFormClass L) :
    c.anisotropicPart.rank = 4 ↔ Even c.rank ∧ c.signedDiscr = 0 ∧
      localHasse c = -(hilbertSymbol (-1 : Lˣ) (-1) ^ (c.rank / 2).choose 2) := by
  have hrank := rank_eq_two_mul_wittIndex_add c; have hle := anisotropicPart_rank_le_four c
  refine ⟨fun h4 ↦ ?_, fun ⟨⟨k, hk⟩, hsd, hhasse⟩ ↦ ?_⟩
  · have hev : Even c.rank := ⟨c.wittIndex + 2, by omega⟩
    have hsd : c.signedDiscr = 0 := by
      by_contra hne; have := (anisotropicPart_rank_eq_two_iff c).mpr ⟨hev, hne⟩; omega
    exact ⟨hev, hsd, Int.units_ne_iff_eq_neg.mp fun heq ↦ by
      have := (anisotropicPart_rank_eq_zero_iff c).mpr ⟨hev, hsd, heq⟩; omega⟩
  · rcases (by omega : c.anisotropicPart.rank = 0 ∨ c.anisotropicPart.rank = 2 ∨
        c.anisotropicPart.rank = 4) with h0 | h2 | h4
    · exact absurd (((anisotropicPart_rank_eq_zero_iff c).mp h0).2.2.symm.trans hhasse)
        (Int.units_ne_iff_eq_neg.mpr (neg_neg _).symm)
    · exact absurd hsd ((anisotropicPart_rank_eq_two_iff c).mp h2).2
    · exact h4

/-- Simplified odd-residue criterion for `anisotropicPart.rank = 0` (`(-1, -1)_L = 1`). -/
theorem anisotropicPart_rank_eq_zero_iff_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L]))
    (c : RegularFormClass L) :
    c.anisotropicPart.rank = 0 ↔ Even c.rank ∧ c.signedDiscr = 0 ∧ localHasse c = 1 := by
  rw [anisotropicPart_rank_eq_zero_iff, hilbertSymbol_neg_one_neg_one_of_isUnit_two h2, one_pow]

/-- Simplified odd-residue criterion for `anisotropicPart.rank = 1` (`(-1, -1)_L = 1`). -/
theorem anisotropicPart_rank_eq_one_iff_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L]))
    (c : RegularFormClass L) :
    c.anisotropicPart.rank = 1 ↔ Odd c.rank ∧
      localHasse c =
        hilbertSymbolOnSquareClasses (squareClass (-1 : Lˣ)) c.signedDiscr ^ (c.rank / 2) := by
  rw [anisotropicPart_rank_eq_one_iff, hilbertSymbol_neg_one_neg_one_of_isUnit_two h2,
    one_pow, one_mul]

/-- Simplified odd-residue criterion for `anisotropicPart.rank = 3` (`(-1, -1)_L = 1`). -/
theorem anisotropicPart_rank_eq_three_iff_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L]))
    (c : RegularFormClass L) :
    c.anisotropicPart.rank = 3 ↔ Odd c.rank ∧
      localHasse c =
        -(hilbertSymbolOnSquareClasses (squareClass (-1 : Lˣ)) c.signedDiscr ^ (c.rank / 2)) := by
  rw [anisotropicPart_rank_eq_three_iff, hilbertSymbol_neg_one_neg_one_of_isUnit_two h2,
    one_pow, one_mul]

/-- Simplified odd-residue criterion for `anisotropicPart.rank = 4` (`(-1, -1)_L = 1`). -/
theorem anisotropicPart_rank_eq_four_iff_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L]))
    (c : RegularFormClass L) :
    c.anisotropicPart.rank = 4 ↔ Even c.rank ∧ c.signedDiscr = 0 ∧ localHasse c = -1 := by
  rw [anisotropicPart_rank_eq_four_iff, hilbertSymbol_neg_one_neg_one_of_isUnit_two h2, one_pow]

/-- **Unimodular local Hasse reduction**: in odd residue characteristic, a diagonal form with
even-valuation entries has trivial local Hasse invariant `1`. -/
theorem localHasse_eq_one_of_even_valuation (h2 : IsUnit (2 : 𝒪[L])) {n : ℕ} {w : Fin n → Lˣ}
    (hw : ∀ i, Even (normalizedValuation L (w i)).toAdd) :
    localHasse (Quotient.mk (regularFormSetoid L) ⟨n, w⟩) = 1 :=
  (localHasse_mk _).trans <| Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦
    hilbertSymbol_eq_one_of_even_valuation h2 (hw i) (hw j)

/-- **Unimodular odd-rank reduction**: in odd residue characteristic, an odd-rank diagonal form
with even-valuation entries has anisotropic part of rank `1`. -/
theorem anisotropicPart_rank_of_even_valuation_odd (h2 : IsUnit (2 : 𝒪[L])) {n : ℕ} (hn : Odd n)
    {w : Fin n → Lˣ} (hw : ∀ i, Even (normalizedValuation L (w i)).toAdd) :
    (anisotropicPart (Quotient.mk (regularFormSetoid L) ⟨n, w⟩)).rank = 1 := by
  rw [anisotropicPart_rank_eq_one_iff_of_isUnit_two h2]
  refine ⟨by simpa [rank_mk] using hn, ?_⟩
  rw [localHasse_eq_one_of_even_valuation h2 hw, signedDiscr_mk, ← squareClass_pow,
    ← squareClass_mul, hilbertSymbolOnSquareClasses_squareClass]
  have hneg1 : normalizedValuation L (-1 : Lˣ) = 1 := by simp
  have hd : Even (normalizedValuation L ((-1 : Lˣ) ^ n.choose 2 * ∏ i, w i)).toAdd := by
    rw [map_mul, map_pow, hneg1, one_pow, one_mul, map_prod]
    exact even_toAdd_prod Finset.univ fun i _ ↦ hw i
  rw [hilbertSymbol_eq_one_of_even_valuation h2 (by rw [hneg1]; exact ⟨0, by simp⟩) hd, one_pow]

/-- **Unimodular even-rank reduction**: in odd residue characteristic, an even-rank diagonal form
with even-valuation entries is hyperbolic iff its signed discriminant is trivial. -/
theorem anisotropicPart_rank_of_even_valuation_even_eq_zero_iff (h2 : IsUnit (2 : 𝒪[L])) {n : ℕ}
    (hn : Even n) {w : Fin n → Lˣ} (hw : ∀ i, Even (normalizedValuation L (w i)).toAdd) :
    (anisotropicPart (Quotient.mk (regularFormSetoid L) ⟨n, w⟩)).rank = 0 ↔
      signedDiscr (Quotient.mk (regularFormSetoid L) ⟨n, w⟩) = 0 := by
  rw [anisotropicPart_rank_eq_zero_iff_of_isUnit_two h2, rank_mk,
    localHasse_eq_one_of_even_valuation h2 hw]; simp [hn]

/-- **Unimodular even-rank dichotomy**: in odd residue characteristic, an even-rank diagonal form
with even-valuation entries has anisotropic rank `0` (`signedDiscr = 0`) or `2` (`≠ 0`). -/
theorem anisotropicPart_rank_of_even_valuation_even_eq_zero_or_two (h2 : IsUnit (2 : 𝒪[L])) {n : ℕ}
    (hn : Even n) {w : Fin n → Lˣ} (hw : ∀ i, Even (normalizedValuation L (w i)).toAdd) :
    ((anisotropicPart (Quotient.mk (regularFormSetoid L) ⟨n, w⟩)).rank = 0 ∧
        signedDiscr (Quotient.mk (regularFormSetoid L) ⟨n, w⟩) = 0) ∨
      ((anisotropicPart (Quotient.mk (regularFormSetoid L) ⟨n, w⟩)).rank = 2 ∧
        signedDiscr (Quotient.mk (regularFormSetoid L) ⟨n, w⟩) ≠ 0) := by
  by_cases hsd : signedDiscr (Quotient.mk (regularFormSetoid L) ⟨n, w⟩) = 0
  · exact Or.inl ⟨(anisotropicPart_rank_of_even_valuation_even_eq_zero_iff h2 hn hw).mpr hsd, hsd⟩
  · exact Or.inr ⟨(anisotropicPart_rank_eq_two_iff _).mpr ⟨by simpa [rank_mk] using hn, hsd⟩, hsd⟩

end LocalAnisotropicClassification
end RegularFormClass

/-! ### 3. Springer's Theorem (Lam VI.1.9) -/

section SpringerTheorem
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- Diagonal quadratic form over `𝓀[L]` obtained by reducing unit weights `u` mod `𝔪[L]`. -/
noncomputable def residueUnitForm {r : ℕ} (u : Fin r → 𝒪[L]ˣ) :
    QuadraticForm 𝓀[L] (Fin r → 𝓀[L]) :=
  weightedSumSquares 𝓀[L] (fun i ↦ residue 𝒪[L] (u i : 𝒪[L]))

/-- Definitional expansion of `TauCeti.residueUnitForm`. -/
theorem residueUnitForm_def {r : ℕ} (u : Fin r → 𝒪[L]ˣ) :
    residueUnitForm u = weightedSumSquares 𝓀[L] (fun i ↦ residue 𝒪[L] (u i : 𝒪[L])) := rfl

/-- Evaluation formula for `TauCeti.residueUnitForm`. -/
@[simp] theorem residueUnitForm_apply {r : ℕ} (u : Fin r → 𝒪[L]ˣ) (x : Fin r → 𝓀[L]) :
    residueUnitForm u x = ∑ i, residue 𝒪[L] (u i : 𝒪[L]) * (x i * x i) := by
  rw [residueUnitForm_def, weightedSumSquares_apply]; simp only [smul_eq_mul]

/-- `residueUnitForm u` coincides with `presentedForm` for the reduced unit weights. -/
theorem residueUnitForm_eq_presentedForm {r : ℕ} (u : Fin r → 𝒪[L]ˣ) :
    residueUnitForm u =
      presentedForm ⟨r, fun i ↦ Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) (u i)⟩ := by
  ext x; rw [residueUnitForm_apply, presentedForm_apply]
  simp only [Units.coe_map, MonoidHom.coe_ofClass]

/-- In odd residue characteristic, `residueUnitForm u` is nondegenerate. -/
theorem nondegenerate_residueUnitForm [Invertible (2 : 𝓀[L])] {r : ℕ} (u : Fin r → 𝒪[L]ˣ) :
    (residueUnitForm u).Nondegenerate := by
  rw [residueUnitForm_eq_presentedForm]
  exact nondegenerate_presentedForm ⟨r, fun i ↦ Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) (u i)⟩

private lemma isUnit_two_of_invertible_residue [Invertible (2 : 𝓀[L])] : IsUnit (2 : 𝒪[L]) := by
  rw [← residue_ne_zero_iff_isUnit, map_ofNat]; exact Invertible.ne_zero (2 : 𝓀[L])

private lemma lift_not_anisotropic_unitForm (h2 : IsUnit (2 : 𝒪[L])) {r : ℕ} (u : Fin r → 𝒪[L]ˣ)
    (h : ¬ (residueUnitForm u).Anisotropic) :
    ¬ (weightedSumSquares L (fun i ↦ ((u i : 𝒪[L]) : L))).Anisotropic := by
  classical
  rw [not_anisotropic_iff_exists] at h ⊢
  obtain ⟨v, hv_ne, hv_zero⟩ := h; obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
  choose a ha using fun i : Fin r ↦ residue_surjective (v i)
  let rest : 𝒪[L] := ∑ i ∈ Finset.univ.erase k, (u i : 𝒪[L]) * a i ^ 2
  let rhs : 𝒪[L] := -(((u k)⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) * rest
  have hres_eq : residue 𝒪[L] (a k) ^ 2 = residue 𝒪[L] rhs := by
    have hsum : residue 𝒪[L] (u k : 𝒪[L]) * v k ^ 2 +
        ∑ i ∈ Finset.univ.erase k, residue 𝒪[L] (u i : 𝒪[L]) * v i ^ 2 = 0 := by
      rw [residueUnitForm_apply] at hv_zero
      simpa only [pow_two] using (Finset.add_sum_erase Finset.univ
        (fun i ↦ residue 𝒪[L] (u i : 𝒪[L]) * (v i * v i)) (Finset.mem_univ k)).trans hv_zero
    have hinv : residue 𝒪[L] (((u k)⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) * residue 𝒪[L] (u k : 𝒪[L]) = 1 := by
      rw [← map_mul]; simp
    rw [ha k]; simp only [rhs, map_mul, map_neg, show residue 𝒪[L] rest =
      ∑ i ∈ Finset.univ.erase k, residue 𝒪[L] (u i : 𝒪[L]) * v i ^ 2 by simp [rest, ha]]
    linear_combination residue 𝒪[L] (((u k)⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) * hsum - v k ^ 2 * hinv
  obtain ⟨t, ht_sq, ht_res⟩ := HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (R := 𝒪[L])
    (n := 2) (by simpa using h2) ((residue_ne_zero_iff_isUnit (a k)).mp (ha k ▸ hk)) hres_eq
  refine ⟨Function.update (fun i ↦ (a i : L)) k (t : L), fun hx0 ↦
    hk (ha k ▸ ht_res.symm.trans (by
      have ht0 : t = 0 := Subtype.ext (by simpa using congrFun hx0 k)
      simp [ht0])), ?_⟩
  have hsum_O : (u k : 𝒪[L]) * t ^ 2 + rest = 0 := by
    have hmul : (u k : 𝒪[L]) * (((u k)⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) = 1 := by
      exact_mod_cast Units.mul_inv (u k)
    rw [ht_sq]; dsimp only [rhs]; linear_combination -rest * hmul
  rw [weightedSumSquares_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    show ∑ i ∈ Finset.univ.erase k, ((u i : 𝒪[L]) : L) •
        (Function.update (fun i ↦ (a i : L)) k (t : L) i *
          Function.update (fun i ↦ (a i : L)) k (t : L) i) = (rest : L) by
      rw [show (rest : L) = ∑ i ∈ Finset.univ.erase k, (((u i : 𝒪[L]) * a i ^ 2 : 𝒪[L]) : L) by
        simp [rest]]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hi).1, pow_two],
    Function.update_self, show ((u k : 𝒪[L]) : L) • ((t : L) * (t : L)) =
      (((u k : 𝒪[L]) * t ^ 2 : 𝒪[L]) : L) by simp [pow_two], ← Subring.coe_add, hsum_O]; simp

/-- **Springer's Isotropy Criterion** in anisotropic form: over a local field of odd residue
characteristic with uniformizer `π`, `⟨u⟩ ⊥ ⟨π⟩ ⟨w⟩` is anisotropic iff both `residueUnitForm u`
and `residueUnitForm w` are anisotropic over `𝓀[L]`. -/
theorem anisotropic_springer_iff (h2 : IsUnit (2 : 𝒪[L])) {π : Lˣ} (hπ : IsUniformizer L π)
    {r s : ℕ} (u : Fin r → 𝒪[L]ˣ) (w : Fin s → 𝒪[L]ˣ) :
    (weightedSumSquares L (Fin.append (fun i ↦ ((u i : 𝒪[L]) : L))
        (fun j ↦ (π : L) * ((w j : 𝒪[L]) : L)))).Anisotropic ↔
      (residueUnitForm u).Anisotropic ∧ (residueUnitForm w).Anisotropic := by
  classical
  refine ⟨fun hQ ↦ ⟨?_, ?_⟩, fun ⟨hu, hw⟩ z hz ↦ ?_⟩
  · by_contra hu; have hli := lift_not_anisotropic_unitForm h2 u hu
    rw [not_anisotropic_iff_exists] at hli; obtain ⟨x, hx_ne, hx0⟩ := hli
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx_ne
    exact hk (by simpa using congrFun (hQ (Fin.append x 0) (by
      simp only [weightedSumSquares_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        Pi.zero_apply, mul_zero, smul_zero, Finset.sum_const_zero, add_zero]
      simpa [weightedSumSquares_apply] using hx0)) (Fin.castAdd s k))
  · by_contra hw; have hli := lift_not_anisotropic_unitForm h2 w hw
    rw [not_anisotropic_iff_exists] at hli; obtain ⟨y, hy_ne, hy0⟩ := hli
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
    exact hk (by simpa using congrFun (hQ (Fin.append 0 y) (by
      simp only [weightedSumSquares_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, smul_eq_mul]
      rw [show ∑ j : Fin s, (π : L) * ((w j : 𝒪[L]) : L) * (y j * y j) =
          (π : L) * ∑ j : Fin s, ((w j : 𝒪[L]) : L) * (y j * y j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
        (by simpa [weightedSumSquares_apply] using hy0 :
          ∑ j : Fin s, ((w j : 𝒪[L]) : L) * (y j * y j) = 0), mul_zero])) (Fin.natAdd r k))
  · by_contra hz_ne
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hz_ne; have : Nonempty (Fin (r + s)) := ⟨k0⟩
    obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ ValuativeRel.valuation L (z i)) Finset.univ_nonempty
    have hzk_ne : z k ≠ 0 := fun h0 ↦ hk0 ((ValuativeRel.valuation L).zero_iff.mp
      (le_antisymm (by have h := hmax k0 (Finset.mem_univ k0); rwa [h0, map_zero] at h) zero_le))
    have hmem (i : Fin (r + s)) : z i / z k ∈ 𝒪[L] := by
      rw [Valuation.mem_integer_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax i (Finset.mem_univ i)) zero_le
    let x' : Fin r → 𝒪[L] := fun i ↦ ⟨z (Fin.castAdd s i) / z k, hmem _⟩
    let y' : Fin s → 𝒪[L] := fun j ↦ ⟨z (Fin.natAdd r j) / z k, hmem _⟩
    obtain ⟨ϖ, hϖ, hϖ_eq⟩ := (isUniformizer_iff_exists_irreducible L π).mp hπ
    have hϖ_res : residue 𝒪[L] ϖ = 0 :=
      (residue_eq_zero_iff ϖ).mpr ((mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)
    have heq_O : ∑ i : Fin r, (u i : 𝒪[L]) * (x' i * x' i) +
        ϖ * ∑ j : Fin s, (w j : 𝒪[L]) * (y' j * y' j) = 0 := by
      apply Subtype.ext; push_cast; rw [hϖ_eq]
      have hz' : weightedSumSquares L (Fin.append (fun i ↦ ((u i : 𝒪[L]) : L))
          (fun j ↦ (π : L) * ((w j : 𝒪[L]) : L))) (fun i ↦ z i / z k) = 0 := by
        rw [show (fun i ↦ z i / z k) = (z k)⁻¹ • z by ext i; simp [div_eq_inv_mul],
          QuadraticMap.map_smul, hz, smul_zero]
      simp only [weightedSumSquares_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        smul_eq_mul] at hz'
      rw [Finset.mul_sum]; simpa [x', y', mul_assoc] using hz'
    by_cases hx_all : ∀ i : Fin r, residue 𝒪[L] (x' i) = 0
    · choose a ha using fun i : Fin r ↦ by
        have hm := (residue_eq_zero_iff (x' i)).mp (hx_all i)
        rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
      have heq_y : ϖ * ∑ i : Fin r, (u i : 𝒪[L]) * (a i * a i) +
          ∑ j : Fin s, (w j : 𝒪[L]) * (y' j * y' j) = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left hϖ.ne_zero
        rw [mul_add, ← heq_O]; congr 1; rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]; ring
      have hy_zero := hw (fun j ↦ residue 𝒪[L] (y' j)) (by
        have h := congrArg (residue 𝒪[L]) heq_y
        simp only [map_add, map_mul, hϖ_res, zero_mul, zero_add, map_sum, map_zero] at h
        simpa [residueUnitForm_apply] using h)
      refine Fin.addCases (m := r) (n := s) (motive := fun k' ↦ k' = k → False)
        (fun i hi ↦ (one_ne_zero : (1 : 𝓀[L]) ≠ 0) (by
          simpa [show x' i = 1 from Subtype.ext (by simp [x', hi, div_self hzk_ne])]
            using hx_all i))
        (fun j hj ↦ (one_ne_zero : (1 : 𝓀[L]) ≠ 0) (by
          simpa [show y' j = 1 from Subtype.ext (by simp [y', hj, div_self hzk_ne])]
            using congrFun hy_zero j)) k rfl
    · push Not at hx_all; obtain ⟨i0, hi0⟩ := hx_all
      exact hi0 (congrFun (hu (fun i ↦ residue 𝒪[L] (x' i)) (by
        have h := congrArg (residue 𝒪[L]) heq_O
        simp only [map_add, map_mul, hϖ_res, zero_mul, add_zero, map_sum, map_zero] at h
        simpa [residueUnitForm_apply] using h)) i0)

/-- **Springer's Isotropy Criterion** in isotropy form: over a local field of odd residue
characteristic with uniformizer `π`, `⟨u⟩ ⊥ ⟨π⟩ ⟨w⟩` is isotropic iff `residueUnitForm u` or
`residueUnitForm w` is isotropic over `𝓀[L]`. -/
theorem not_anisotropic_springer_iff (h2 : IsUnit (2 : 𝒪[L])) {π : Lˣ} (hπ : IsUniformizer L π)
    {r s : ℕ} (u : Fin r → 𝒪[L]ˣ) (w : Fin s → 𝒪[L]ˣ) :
    ¬ (weightedSumSquares L (Fin.append (fun i ↦ ((u i : 𝒪[L]) : L))
        (fun j ↦ (π : L) * ((w j : 𝒪[L]) : L)))).Anisotropic ↔
      ¬ (residueUnitForm u).Anisotropic ∨ ¬ (residueUnitForm w).Anisotropic := by
  rw [anisotropic_springer_iff h2 hπ u w, not_and_or]

private lemma lift_wittDecomposition_unit [Invertible (2 : L)] [Invertible (2 : 𝓀[L])]
    {r : ℕ} (u : Fin r → 𝒪[L]ˣ) :
    let uL : Fin r → Lˣ := fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u i)
    let cR : RegularFormClass 𝓀[L] := Quotient.mk (regularFormSetoid 𝓀[L])
      ⟨r, fun i ↦ Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) (u i)⟩
    ∃ u' : Fin cR.anisotropicPart.rank → 𝒪[L]ˣ, (residueUnitForm u').Anisotropic ∧
      (Quotient.mk (regularFormSetoid L) ⟨r, uL⟩ : RegularFormClass L) =
        cR.wittIndex • hyperbolicClass L + Quotient.mk (regularFormSetoid L)
          ⟨cR.anisotropicPart.rank,
            fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u' i)⟩ := by
  intro uL cR; have h2 : IsUnit (2 : 𝒪[L]) := isUnit_two_of_invertible_residue
  let mapL := Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L)
  let mapR := Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L])
  obtain ⟨⟨d, v⟩, hp⟩ := Quotient.exists_rep cR.anisotropicPart
  obtain rfl : d = cR.anisotropicPart.rank := by
    have := congrArg RegularFormClass.rank hp; rwa [RegularFormClass.rank_mk] at this
  choose u' hu' using (fun i : Fin cR.anisotropicPart.rank ↦ by
    obtain ⟨a, ha⟩ := residue_surjective (v i : 𝓀[L])
    exact ⟨((residue_ne_zero_iff_isUnit a).mp (ha ▸ (v i).ne_zero)).unit,
      Units.ext (by simpa [mapR] using ha)⟩ :
    ∀ i : Fin cR.anisotropicPart.rank, ∃ u' : 𝒪[L]ˣ, mapR u' = v i)
  refine ⟨u', ?_, ?_⟩
  · rw [residueUnitForm_eq_presentedForm, show (fun i ↦ mapR (u' i)) = v from funext hu',
      ← RegularFormClass.anisotropic_mk, hp]; exact RegularFormClass.anisotropic_anisotropicPart cR
  · have hrank : r = 2 * cR.wittIndex + cR.anisotropicPart.rank := by
      simpa [cR, RegularFormClass.rank_mk, hp] using
        RegularFormClass.rank_eq_two_mul_wittIndex_add cR
    have hdisc_R : cR.discr = cR.wittIndex • squareClass (-1 : 𝓀[L]ˣ) + squareClass (∏ i, v i) := by
      conv_lhs => rw [RegularFormClass.wittDecomposition cR, ← hp]
      rw [RegularFormClass.discr_add, RegularFormClass.discr_nsmul,
        RegularFormClass.discr_hyperbolicClass, RegularFormClass.discr_mk]
    have hsq_R : IsSquare (mapR ((∏ i, u i) * ((-1 : 𝒪[L]ˣ) ^ cR.wittIndex * ∏ i, u' i))) := by
      have h1 : squareClass (∏ i, mapR (u i)) =
          squareClass ((-1 : 𝓀[L]ˣ) ^ cR.wittIndex * ∏ i, v i) := by
        simpa [cR, mapR, RegularFormClass.discr_mk, squareClass_mul, squareClass_pow] using hdisc_R
      simpa [mapR, hu', map_prod, map_mul, map_pow, unitsMap_residue_neg_one] using
        (squareClass_eq_iff_isSquare_mul _ _).mp h1
    have hu_ev {m : ℕ} (f : Fin m → 𝒪[L]ˣ) (i : Fin m) :
        Even (normalizedValuation L (mapL (f i))).toAdd := by
      rw [show mapL (f i) = Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (f i) from rfl,
        normalizedValuation_integerUnits]; exact ⟨0, by simp⟩
    refine RegularFormClass.eq_of_discr_eq_of_localHasse_eq
      (by rw [RegularFormClass.rank_mk, RegularFormClass.rank_add,
        rank_nsmul_hyperbolicClass, RegularFormClass.rank_mk]; exact hrank) ?_ ?_
    · rw [RegularFormClass.discr_mk, RegularFormClass.discr_add, RegularFormClass.discr_nsmul,
        RegularFormClass.discr_hyperbolicClass, RegularFormClass.discr_mk,
        ← squareClass_pow, ← squareClass_mul, squareClass_eq_iff_isSquare_mul]
      simpa [uL, map_prod, map_mul, map_pow, unitsMap_subtype_neg_one] using
        (isSquare_unitsMap_subtype_iff h2 _).mpr hsq_R
    · rw [RegularFormClass.localHasse_eq_one_of_even_valuation h2 (hu_ev u),
        RegularFormClass.localHasse_add, RegularFormClass.localHasse_nsmul_hyperbolicClass,
        hilbertSymbol_neg_one_neg_one_of_isUnit_two h2, one_pow,
        RegularFormClass.localHasse_eq_one_of_even_valuation h2 (hu_ev u'), one_mul, one_mul,
        RegularFormClass.discr_nsmul, RegularFormClass.discr_hyperbolicClass,
        RegularFormClass.discr_mk, ← squareClass_pow, hilbertSymbolOnSquareClasses_squareClass,
        show (-1 : Lˣ) ^ cR.wittIndex = mapL ((-1 : 𝒪[L]ˣ) ^ cR.wittIndex) by
          rw [map_pow]; exact congrArg (· ^ cR.wittIndex) unitsMap_subtype_neg_one.symm,
        show ∏ i, mapL (u' i) = mapL (∏ i, u' i) by rw [map_prod]]
      exact (hilbertSymbol_units_map_eq_one (K := L) h2 _ _).symm

private lemma mk_rankOne_mul_nsmul_hyperbolicClass {K : Type*} [Field K] [Invertible (2 : K)]
    (a : Kˣ) (m : ℕ) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ * (m • hyperbolicClass K) =
      m • hyperbolicClass K := by
  have h1 := RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one
    (K := K) (x := Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ * hyperbolicClass K)
    (by rw [RegularFormClass.rank_mul, RegularFormClass.rank_mk, rank_hyperbolicClass, one_mul])
    (by rw [RegularFormClass.discr_mk_rankOne_mul_of_even a (by simp [rank_hyperbolicClass]),
      RegularFormClass.discr_hyperbolicClass])
  induction m with | zero => simp | succ m ih => rw [succ_nsmul, mul_add, ih, h1, ← succ_nsmul]

/-- **Springer's Witt-index formula**: in odd residue characteristic, the Witt index of
`⟨u⟩ ⊥ ⟨π⟩ ⟨w⟩` equals the sum of the Witt indices of `residueUnitForm u` and
`residueUnitForm w` over `𝓀[L]`. -/
theorem wittIndex_springer [Invertible (2 : L)] [Invertible (2 : 𝓀[L])]
    {π : Lˣ} (hπ : IsUniformizer L π) {r s : ℕ} (u : Fin r → 𝒪[L]ˣ) (w : Fin s → 𝒪[L]ˣ) :
    RegularFormClass.wittIndex (Quotient.mk (regularFormSetoid L)
      ⟨r + s, Fin.append (fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u i))
        (fun j ↦ π * Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (w j))⟩) =
      (formClass (residueUnitForm u) (nondegenerate_residueUnitForm u)).wittIndex +
        (formClass (residueUnitForm w) (nondegenerate_residueUnitForm w)).wittIndex := by
  have h2 : IsUnit (2 : 𝒪[L]) := isUnit_two_of_invertible_residue
  let mkL := Quotient.mk (regularFormSetoid L)
  let uL : Fin r → Lˣ := fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u i)
  let wL : Fin s → Lˣ := fun j ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (w j)
  let uR : Fin r → 𝓀[L]ˣ := fun i ↦ Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) (u i)
  let wR : Fin s → 𝓀[L]ˣ := fun j ↦ Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) (w j)
  let cU : RegularFormClass 𝓀[L] := Quotient.mk (regularFormSetoid 𝓀[L]) ⟨r, uR⟩
  let cW : RegularFormClass 𝓀[L] := Quotient.mk (regularFormSetoid 𝓀[L]) ⟨s, wR⟩
  rw [formClass_mk _ _ ⟨r, uR⟩ (by rw [residueUnitForm_eq_presentedForm]; rfl),
    formClass_mk _ _ ⟨s, wR⟩ (by rw [residueUnitForm_eq_presentedForm]; rfl)]
  obtain ⟨u', hu'_ani, hu_eq⟩ := lift_wittDecomposition_unit u
  obtain ⟨w', hw'_ani, hw_eq⟩ := lift_wittDecomposition_unit w
  let u'L : Fin cU.anisotropicPart.rank → Lˣ :=
    fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u' i)
  let w'L : Fin cW.anisotropicPart.rank → Lˣ :=
    fun j ↦ π * Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (w' j)
  have hani_sum : RegularFormClass.Anisotropic
      (mkL ⟨cU.anisotropicPart.rank + cW.anisotropicPart.rank, Fin.append u'L w'L⟩) := by
    rw [RegularFormClass.anisotropic_mk, presentedForm_eq_weightedSumSquares_coe,
      show (fun k : Fin (cU.anisotropicPart.rank + cW.anisotropicPart.rank) ↦
          ((Fin.append u'L w'L k : Lˣ) : L)) =
        Fin.append (fun i ↦ ((u' i : 𝒪[L]) : L)) (fun j ↦ (π : L) * ((w' j : 𝒪[L]) : L)) by
        ext k; refine Fin.addCases (m := cU.anisotropicPart.rank) (n := cW.anisotropicPart.rank)
          (fun i ↦ by dsimp only [u'L, cU, cW, uR, wR]; rw [Fin.append_left, Fin.append_left]; rfl)
          (fun j ↦ by
            dsimp only [w'L, cU, cW, uR, wR]; rw [Fin.append_right, Fin.append_right]; rfl) k]
    exact (anisotropic_springer_iff h2 hπ u' w').mpr ⟨hu'_ani, hw'_ani⟩
  have hmk_add {a b : ℕ} (f : Fin a → Lˣ) (g : Fin b → Lˣ) :
      (mkL ⟨a + b, Fin.append f (fun j ↦ π * g j)⟩ : RegularFormClass L) =
        mkL ⟨a, f⟩ + mkL ⟨1, fun _ ↦ π⟩ * mkL ⟨b, g⟩ := by
    rw [RegularFormClass.mk_mul_mk, RegularFormPresentation.rankOne_tmul,
      RegularFormClass.mk_add_mk, RegularFormPresentation.append_def]
  exact RegularFormClass.wittIndex_eq hani_sum (by
    change (mkL ⟨r + s, Fin.append uL (fun j ↦ π * wL j)⟩ : RegularFormClass L) = _
    rw [hmk_add uL wL, show (mkL ⟨r, uL⟩ : RegularFormClass L) = _ from hu_eq,
      show (mkL ⟨s, wL⟩ : RegularFormClass L) = _ from hw_eq, mul_add,
      mk_rankOne_mul_nsmul_hyperbolicClass, add_nsmul,
      hmk_add u'L (fun j ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (w' j))]; abel)

/-- **Springer's Anisotropic-Dimension Formula**: in odd residue characteristic, the anisotropic
rank of `⟨u⟩ ⊥ ⟨π⟩ ⟨w⟩` equals the sum of the anisotropic ranks of `residueUnitForm u` and
`residueUnitForm w` over `𝓀[L]`. -/
theorem anisotropicPart_rank_springer [Invertible (2 : L)] [Invertible (2 : 𝓀[L])]
    {π : Lˣ} (hπ : IsUniformizer L π) {r s : ℕ} (u : Fin r → 𝒪[L]ˣ) (w : Fin s → 𝒪[L]ˣ) :
    (RegularFormClass.anisotropicPart (Quotient.mk (regularFormSetoid L)
      ⟨r + s, Fin.append (fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u i))
        (fun j ↦ π * Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (w j))⟩)).rank =
      (formClass (residueUnitForm u) (nondegenerate_residueUnitForm u)).anisotropicPart.rank +
        (formClass (residueUnitForm w) (nondegenerate_residueUnitForm w)).anisotropicPart.rank := by
  have hw := wittIndex_springer hπ u w
  have ht := RegularFormClass.rank_eq_two_mul_wittIndex_add (Quotient.mk (regularFormSetoid L)
    ⟨r + s, Fin.append (fun i ↦ Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (u i))
      (fun j ↦ π * Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) (w j))⟩)
  have hu := RegularFormClass.rank_eq_two_mul_wittIndex_add
    (formClass (residueUnitForm u) (nondegenerate_residueUnitForm u))
  have hv := RegularFormClass.rank_eq_two_mul_wittIndex_add
    (formClass (residueUnitForm w) (nondegenerate_residueUnitForm w))
  rw [RegularFormClass.rank_mk] at ht; dsimp only at ht
  rw [rank_formClass, Module.finrank_fin_fun] at hu hv; omega

end SpringerTheorem

/-! ### 4. Local Square-Class Structure and Local Sum-of-Squares Length -/

section FieldHilbertSumSq
variable {K : Type*} [Field K]

/-- Over any field `K`, `(-1, a)_K = 1` if and only if `a` is a sum of two squares in `K`. -/
theorem hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two (a : Kˣ) :
    hilbertSymbol (-1 : Kˣ) a = 1 ↔ (a : K) ∈ Ring.sumSqBounded K 2 := by
  rw [hilbertSymbol_eq_one_iff, Ring.mem_sumSqBounded_two_iff]
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add]

/-- Over any field `K`, `a : Kˣ` has `Ring.sumSqLength a = 2` iff `a` is not a square and
`(-1, a)_K = 1`. -/
theorem sumSqLength_eq_two_iff_hilbertSymbol (a : Kˣ) :
    Ring.sumSqLength (a : K) = 2 ↔ ¬ IsSquare (a : K) ∧ hilbertSymbol (-1 : Kˣ) a = 1 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_eq_nat_iff (by omega),
    hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two]
  refine ⟨fun ⟨h2, hmin⟩ ↦ ⟨fun hsq ↦ hmin 1 le_rfl (by omega)
      (Ring.mem_sumSqBounded_one_iff.mpr hsq), h2⟩,
    fun ⟨hnsq, h2⟩ ↦ ⟨h2, fun m hm1 hm2 hmem ↦ ?_⟩⟩
  obtain rfl : m = 1 := by omega
  exact hnsq (Ring.mem_sumSqBounded_one_iff.mp hmem)

end FieldHilbertSumSq

section LocalSquareClassesAndLength
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private lemma isSquare_neg_one_iff_residue_unit (h2 : IsUnit (2 : 𝒪[L])) :
    IsSquare (-1 : L) ↔ IsSquare (-1 : 𝓀[L]ˣ) := by
  rw [show IsSquare (-1 : L) ↔ IsSquare (-1 : Lˣ) by
    simpa using Units.isSquare_coe_iff (a := (-1 : Lˣ))]
  have hsq := isSquare_unitsMap_subtype_iff h2 (-1 : 𝒪[L]ˣ)
  rwa [unitsMap_subtype_neg_one, unitsMap_residue_neg_one] at hsq

/-- **Unique four-element local square-class classification**: given a uniformizer `π` and a unit
`u : 𝒪[L]ˣ` with nonsquare residue, every `a : Lˣ` lies in a unique class among `{1, u, π, u*π}`. -/
theorem existsUnique_squareClass_of_integerUnit_residue_not_isSquare
    {π : Lˣ} (hπ : IsUniformizer L π) (u : 𝒪[L]ˣ)
    (hu : ¬ IsSquare (Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) u)) (a : Lˣ) :
    let uL : Lˣ := Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) u
    ∃! i : Fin 4, squareClass a = squareClass (![1, uL, π, uL * π] i) := by
  intro uL
  have h2 : IsUnit (2 : 𝒪[L]) := by
    by_contra h2; refine hu ?_
    have h20 : (2 : 𝓀[L]) = 0 := by
      simpa only [map_ofNat] using (residue_eq_zero_iff (2 : 𝒪[L])).2 ((mem_maximalIdeal _).2 h2)
    have : CharP 𝓀[L] 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h20
    exact Units.isSquare_coe_iff.mp (isSquare_of_charTwo' _)
  have hu_even : Even (normalizedValuation L uL).toAdd := by
    rw [normalizedValuation_integerUnits]; exact ⟨0, by simp⟩
  have hu_nsq : ¬ IsSquare uL := (isSquare_unitsMap_subtype_iff h2 u).not.mpr hu
  obtain ⟨h0u, h0π, h0uπ, huπ, hu_uπ, hπ_uπ⟩ :=
    squareClass_ne_zero_and_ne_of_isUniformizer_of_even_of_not_isSquare hπ hu_even hu_nsq
  have hinj : Function.Injective (fun i : Fin 4 ↦ squareClass (![1, uL, π, uL * π] i)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, squareClass_one] at hij <;>
      first | rfl | exact absurd hij h0u | exact absurd hij h0π | exact absurd hij h0uπ |
        exact absurd hij huπ | exact absurd hij hu_uπ | exact absurd hij hπ_uπ |
        exact absurd hij.symm h0u | exact absurd hij.symm h0π | exact absurd hij.symm h0uπ |
        exact absurd hij.symm huπ | exact absurd hij.symm hu_uπ | exact absurd hij.symm hπ_uπ
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, squareClass a = squareClass (![1, uL, π, uL * π] i) := by
    rcases eq_zero_or_eq_squareClass_of_isUnit_two h2 hπ hu_even hu_nsq (squareClass a) with
      h | h | h | h
    exacts [⟨0, by simpa using h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  exact ⟨i, hi, fun j hj ↦ hinj (hj.symm.trans hi)⟩

/-- In odd residue characteristic, `-1` is a square in `L` iff `|𝓀[L]| ≡ 1 [MOD 4]`. -/
theorem isSquare_neg_one_localField_iff_natCard_residueField_mod_four_eq_one
    (h2 : IsUnit (2 : 𝒪[L])) : IsSquare (-1 : L) ↔ Nat.card 𝓀[L] % 4 = 1 := by
  let _ : Invertible (2 : 𝓀[L]) :=
    invertibleOfNonzero (by exact_mod_cast (h2.map (residue 𝒪[L])).ne_zero)
  have hchar : ringChar 𝓀[L] ≠ 2 := fun h ↦
    not_ringChar_dvd_of_invertible (R := 𝓀[L]) (t := 2) h.dvd
  cases nonempty_fintype 𝓀[L]
  have hodd : Nat.card 𝓀[L] % 2 = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two hchar
  rw [isSquare_neg_one_iff_residue_unit h2, show IsSquare (-1 : 𝓀[L]ˣ) ↔ IsSquare (-1 : 𝓀[L]) by
    simpa using (Units.isSquare_coe_iff (a := (-1 : 𝓀[L]ˣ))).symm,
    TauCeti.FiniteField.isSquare_neg_one_iff_natCard]
  omega

/-- In odd residue characteristic, `-1` is not a square in `L` iff `|𝓀[L]| ≡ 3 [MOD 4]`. -/
theorem not_isSquare_neg_one_localField_iff_natCard_residueField_mod_four_eq_three
    (h2 : IsUnit (2 : 𝒪[L])) : ¬ IsSquare (-1 : L) ↔ Nat.card 𝓀[L] % 4 = 3 := by
  rw [isSquare_neg_one_iff_residue_unit h2, show IsSquare (-1 : 𝓀[L]ˣ) ↔ IsSquare (-1 : 𝓀[L]) by
    simpa using (Units.isSquare_coe_iff (a := (-1 : 𝓀[L]ˣ))).symm,
    TauCeti.FiniteField.isSquare_neg_one_iff_natCard, not_ne_iff]

/-- In odd residue characteristic, `(-1, a)_L = 1` for every `a : Lˣ` of even valuation. -/
theorem hilbertSymbol_neg_one_of_even_val (h2 : IsUnit (2 : 𝒪[L])) {a : Lˣ}
    (ha : Even (normalizedValuation L a).toAdd) : hilbertSymbol (-1 : Lˣ) a = 1 :=
  hilbertSymbol_eq_one_of_even_valuation h2
    (by rw [show normalizedValuation L (-1 : Lˣ) = 1 by simp]; exact ⟨0, by simp⟩) ha

/-- In odd residue characteristic, for odd-valuation `a : Lˣ`, `(-1, a)_L = 1 ↔ IsSquare (-1)`. -/
theorem hilbertSymbol_neg_one_of_odd_val_eq_one_iff (h2 : IsUnit (2 : 𝒪[L])) {a : Lˣ}
    (ha : Odd (normalizedValuation L a).toAdd) :
    hilbertSymbol (-1 : Lˣ) a = 1 ↔ IsSquare (-1 : L) := by
  have h := hilbertSymbol_unit_eq_ite_of_odd h2 (-1 : 𝒪[L]ˣ) ha
  rw [unitsMap_subtype_neg_one, unitsMap_residue_neg_one] at h
  rw [h, isSquare_neg_one_iff_residue_unit h2]; by_cases hs : IsSquare (-1 : 𝓀[L]ˣ) <;> simp [hs]

/-- In odd residue characteristic, `(-1, a)_L = -1` iff `-1` is not a square and `v(a)` is odd. -/
theorem hilbertSymbol_neg_one_eq_neg_one_iff (h2 : IsUnit (2 : 𝒪[L])) (a : Lˣ) :
    hilbertSymbol (-1 : Lˣ) a = -1 ↔ ¬ IsSquare (-1 : L) ∧ Odd (normalizedValuation L a).toAdd := by
  rcases Int.even_or_odd (normalizedValuation L a).toAdd with hev | hodd
  · rw [hilbertSymbol_neg_one_of_even_val h2 hev]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.2 (Int.not_odd_iff_even.mpr hev)⟩
  · rw [← Int.units_ne_iff_eq_neg, ne_eq, hilbertSymbol_neg_one_of_odd_val_eq_one_iff h2 hodd]
    exact ⟨fun h ↦ ⟨h, hodd⟩, fun h ↦ h.1⟩

/-- In odd residue characteristic, every element of `L` is a sum of three squares. -/
theorem mem_sumSqBounded_three_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L])) (x : L) :
    x ∈ Ring.sumSqBounded L 3 := by
  by_cases hx : x = 0
  · exact hx ▸ Ring.zero_mem_sumSqBounded 3
  · let _ : Invertible (2 : L) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2)
    let a : Lˣ := Units.mk0 x hx; let Q := weightedSumSquares L (fun _ : Fin 3 ↦ (1 : L))
    rw [show x = (a : L) from rfl, Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet]
    have hQeq : Q = presentedForm (⟨3, fun _ ↦ (1 : Lˣ)⟩ : RegularFormPresentation L) :=
      (presentedForm_eq_weightedSumSquares_coe (fun _ : Fin 3 ↦ (1 : Lˣ))).symm
    have hQ : Q.Nondegenerate := hQeq ▸ nondegenerate_presentedForm ⟨3, fun _ ↦ (1 : Lˣ)⟩
    refine (QuadraticForm.mem_unitValueSet_iff_squareClass_ne_or_localHasse_eq_of_finrank_eq_three
      Q hQ (by simp) a).mpr (Or.inr ?_)
    rw [formClass_mk Q hQ _ (by rw [hQeq]; exact Equivalent.refl _),
      RegularFormClass.localHasse_mk, RegularFormClass.discr_mk]
    simp [hilbertSymbolOnSquareClasses_squareClass, hilbertSymbol_neg_one_neg_one_of_isUnit_two h2]

/-- In odd residue characteristic, every element of `L` has sum-of-squares length at most `3`. -/
theorem sumSqLength_le_three_of_isUnit_two (h2 : IsUnit (2 : 𝒪[L])) (x : L) :
    Ring.sumSqLength x ≤ 3 :=
  (Ring.sumSqLength_le_nat_iff (m := 3) (by decide)).mpr (mem_sumSqBounded_three_of_isUnit_two h2 x)

/-- In odd residue characteristic, `a : Lˣ` has `Ring.sumSqLength a = 3` iff `(-1, a)_L = -1`. -/
theorem sumSqLength_eq_three_iff_hilbertSymbol_eq_neg_one (h2 : IsUnit (2 : 𝒪[L])) (a : Lˣ) :
    Ring.sumSqLength (a : L) = 3 ↔ hilbertSymbol (-1 : Lˣ) a = -1 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_eq_nat_iff (by omega),
    ← Int.units_ne_iff_eq_neg, ne_eq, hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two]
  exact ⟨fun ⟨_, hmin⟩ ↦ hmin 2 (by omega) (by omega),
    fun hnot2 ↦ ⟨mem_sumSqBounded_three_of_isUnit_two h2 (a : L),
      fun m _ hm3 hmem ↦ hnot2 (Ring.sumSqBounded_mono (by omega : m ≤ 2) hmem)⟩⟩

/-- In odd residue characteristic, `sumSqLength a = 3` iff `-1` is nonsquare and `v(a)` is odd. -/
theorem sumSqLength_eq_three_iff_not_isSquare_neg_one_and_odd_val (h2 : IsUnit (2 : 𝒪[L]))
    (a : Lˣ) :
    Ring.sumSqLength (a : L) = 3 ↔ ¬ IsSquare (-1 : L) ∧ Odd (normalizedValuation L a).toAdd :=
  (sumSqLength_eq_three_iff_hilbertSymbol_eq_neg_one h2 a).trans
    (hilbertSymbol_neg_one_eq_neg_one_iff h2 a)

/-- In odd residue characteristic, `Ring.stufe L = 1` iff `|𝓀[L]| ≡ 1 [MOD 4]`. -/
theorem stufe_localField_eq_one_iff (h2 : IsUnit (2 : 𝒪[L])) :
    Ring.stufe L = 1 ↔ Nat.card 𝓀[L] % 4 = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.trans
    (isSquare_neg_one_localField_iff_natCard_residueField_mod_four_eq_one h2)

/-- In odd residue characteristic, `Ring.stufe L = 2` iff `|𝓀[L]| ≡ 3 [MOD 4]`. -/
theorem stufe_localField_eq_two_iff (h2 : IsUnit (2 : 𝒪[L])) :
    Ring.stufe L = 2 ↔ Nat.card 𝓀[L] % 4 = 3 := by
  rw [← not_isSquare_neg_one_localField_iff_natCard_residueField_mod_four_eq_three h2,
    ← Ring.sumSqLength_neg_one_eq_stufe, show (-1 : L) = ((-1 : Lˣ) : L) by simp,
    sumSqLength_eq_two_iff_hilbertSymbol (-1 : Lˣ)]
  simp [hilbertSymbol_neg_one_neg_one_of_isUnit_two h2]

/-- In odd residue characteristic, `Ring.pythagorasNumber L ≤ 3`. -/
theorem pythagorasNumber_localField_le_three (h2 : IsUnit (2 : 𝒪[L])) :
    Ring.pythagorasNumber L ≤ 3 :=
  (Ring.pythagorasNumber_le_nat_iff (m := 3) (by decide)).mpr fun x _ ↦
    mem_sumSqBounded_three_of_isUnit_two h2 x

end LocalSquareClassesAndLength

/-! ### 5. Specializations to Global Function-Field Completions -/

namespace FunctionField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Over any function field `F / k` with `2 ≠ 0`, `2` is a unit in `𝒪[P.Completion]`. -/
theorem isUnit_two_completion_integers (P : Place k F) (h2 : (2 : F) ≠ 0) :
    IsUnit (2 : 𝒪[P.Completion]) := by
  have h2k : (2 : k) ≠ 0 := fun h ↦ h2 (by rw [← map_ofNat (algebraMap k F) 2, h, map_zero])
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (ValuativeRel.valuation P.Completion))).mpr <|
    (ValuativeRel.isEquiv (ValuativeRel.valuation P.Completion)
      (Valued.v : Valuation P.Completion ℤᵐ⁰)).eq_one_iff_eq_one.mpr
        (by simpa [Place.completionPlace_valuation, map_ofNat] using
          P.completionPlace.isTrivialOn.eq_one (2 : k) h2k)

/-- Bridge between `normalizedValuation` on `P.Completion` and `P.ord` for embedded `x : Fˣ`. -/
theorem toAdd_normalizedValuation_completionEmbedding (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] (x : Fˣ) :
    (normalizedValuation P.Completion (Units.map P.completionEmbedding.toMonoidHom x)).toAdd =
      P.ord (x : F) :=
  (toAdd_normalizedValuation_completion P _).trans (P.ord_completionEmbedding (x : F))

/-- A nonzero function `x : Fˣ` embeds as a uniformizer of `P.Completion` iff `P.ord x = 1`. -/
theorem isUniformizer_map_completionEmbedding_iff (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] (x : Fˣ) :
    IsUniformizer P.Completion (Units.map P.completionEmbedding.toMonoidHom x) ↔
      P.ord (x : F) = 1 := by
  rw [isUniformizer_def, ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd,
    toAdd_normalizedValuation_completionEmbedding]

/-- Over a global function field `F / k` (`2 ≠ 0`), `-1` is a square in `P.Completion` iff
`|k| ^ deg(P) ≡ 1 [MOD 4]`. -/
theorem isSquare_neg_one_completion_iff [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (h2 : (2 : F) ≠ 0) :
    IsSquare (-1 : P.Completion) ↔ (Nat.card k ^ P.degree) % 4 = 1 := by
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  rw [isSquare_neg_one_localField_iff_natCard_residueField_mod_four_eq_one
    (isUnit_two_completion_integers P h2), natCard_residueField_completion hF P]

/-- Over a global function field `F / k` (`2 ≠ 0`), `(-1, x)_P = -1` iff `|k| ^ deg(P) ≡ 3 [MOD 4]`
and `P.ord x` is odd. -/
theorem hilbertSymbol_neg_one_completion_eq_neg_one_iff [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (h2 : (2 : F) ≠ 0) (x : Fˣ) :
    hilbertSymbol (-1 : P.Completionˣ) (Units.map P.completionEmbedding.toMonoidHom x) = -1 ↔
      (Nat.card k ^ P.degree) % 4 = 3 ∧ Odd (P.ord (x : F)) := by
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  rw [hilbertSymbol_neg_one_eq_neg_one_iff (isUnit_two_completion_integers P h2),
    not_isSquare_neg_one_localField_iff_natCard_residueField_mod_four_eq_three
      (isUnit_two_completion_integers P h2),
    natCard_residueField_completion hF P, toAdd_normalizedValuation_completionEmbedding]

/-- Over a global function field `F / k` (`2 ≠ 0`), `Ring.sumSqLength (P.completionEmbedding x) = 3`
iff `|k| ^ deg(P) ≡ 3 [MOD 4]` and `P.ord x` is odd. -/
theorem sumSqLength_completionEmbedding_eq_three_iff [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (h2 : (2 : F) ≠ 0) (x : Fˣ) :
    Ring.sumSqLength (P.completionEmbedding (x : F)) = 3 ↔
      (Nat.card k ^ P.degree) % 4 = 3 ∧ Odd (P.ord (x : F)) := by
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  rw [show P.completionEmbedding (x : F) =
      ((Units.map P.completionEmbedding.toMonoidHom x : P.Completionˣ) : P.Completion) from rfl,
    sumSqLength_eq_three_iff_hilbertSymbol_eq_neg_one (isUnit_two_completion_integers P h2),
    hilbertSymbol_neg_one_completion_eq_neg_one_iff hF P h2 x]

end FunctionField
end TauCeti
