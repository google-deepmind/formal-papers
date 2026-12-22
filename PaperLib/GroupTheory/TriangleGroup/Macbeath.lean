module

public import PaperLib.GroupTheory.Presentation.FuchsianSignature
public import PaperLib.GroupTheory.TriangleGroup.Hurwitz
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Macbeath's Theorem, Arithmetic Classification, Trace-Square Invariants, and Hurwitz Realizations

Extending `PaperLib.GroupTheory.TriangleGroup.Hurwitz`, this module develops the finite
simple-group index-factorial obstruction, Macbeath's arithmetic classification of Hurwitz prime
powers (`q = 7`, primes `q ≡ ±1 (mod 7)`, and prime cubes `q = p ^ 3` with `p ≠ 7`,
`p ≢ ±1 (mod 7)`), exact cardinalities of `PSL(2, F)` in every finite field characteristic,
Riemann--Hurwitz genus formulas `psl2HurwitzGenus q = psl2Order q / 84 + 1`, the
conjugation-invariant `traceSquare` map on `PSL(2, R)`, an algebraic unipotent prime-order
criterion, and Macbeath's two flagship realizations beyond Klein's `PSL(2, 𝔽₇)`:
`PSL(2, 𝔽₈)` (`|G| = 504`, genus `7`) and `PSL(2, 𝔽₂₉)` (`|G| = 12180`, genus `146`) together with
all three pairwise non-conjugate Hurwitz surjections `Δ(2, 3, 7) →* PSL(2, 𝔽₂₉)`.

## Main declarations

* `IsSimpleGroup.natCard_dvd_index_factorial_of_ne_top`: `Nat.card G ∣ (H.index)!` for `H ≠ ⊤`.
* `Matrix.SpecialLinearGroup.sq_eq_trace_smul_sub_one`,
  `Matrix.SpecialLinearGroup.sub_one_sq_eq_zero_of_trace_eq_two`,
  `Matrix.SpecialLinearGroup.coe_pow_of_trace_eq_two`,
  `Matrix.SpecialLinearGroup.pow_char_eq_one_of_trace_eq_two`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_pow_char_eq_one_of_trace_eq_pos_or_neg_two`:
  2×2 Cayley--Hamilton identity and unipotent prime-order criterion when `tr(M) = ±2`.
* `Matrix.ProjectiveSpecialLinearGroup.traceSquare`, `traceSquare_def`, `traceSquare_mk`,
  `traceSquare_inv`, `traceSquare_eq_of_isConj`, `traceSquare_cubic_of_pow_seven_eq_one`:
  well-defined, inversion/conjugation-invariant squared trace on `PSL(2, R)` and its universal
  seventh-root cubic `s ^ 3 - 5 * s ^ 2 + 6 * s - 1 = 0`.
* `Group.MacbeathCase`, `Group.MacbeathCase.Matches`, `Group.IsMacbeathPrime`,
  `Group.IsMacbeathPrimePower`, `Group.isMacbeathPrimePower_iff_exists_case`, `Group.psl2Order`,
  `Group.psl2HurwitzGenus`, `Group.dvd_84_psl2Order_of_isMacbeathPrimePower`,
  `Group.two_le_psl2HurwitzGenus_of_isMacbeathPrimePower`,
  `Group.mul_psl2HurwitzGenus_sub_one_eq_psl2Order`, `Group.satisfiesRiemannHurwitz_macbeath_psl2`.
* `TauCeti.TriangleGroup.natCard_psl2_of_char_two`, `natCard_psl2_of_two_ne_zero`,
  `natCard_psl2_eq_psl2Order`, `natCard_psl2_zmod_prime`, `natCard_psl2_gf8`,
  `natCard_psl2_zmod_thirteen`, `natCard_psl2_zmod_29`.
* `TauCeti.TriangleGroup.instIsHurwitzGroupPSL2GaloisFieldTwoThree`,
  `TauCeti.TriangleGroup.seventhRootTraceSquaresZMod29`,
  `TauCeti.TriangleGroup.traceSquare_mem_of_pow_seven_eq_one`, `psl2ZMod29P`, `psl2ZMod29Q`,
  `psl2ZMod29ClassRep`, `psl2ZMod29ClassRep_surjective`, `traceSquare_psl2ZMod29ClassRep_z`,
  `not_isConj_psl2ZMod29ClassRep_z`, `instIsHurwitzGroupPSL2ZMod29`.
-/

public section

/-! ### Simple-group factorial index obstruction -/

namespace IsSimpleGroup

open scoped Nat

/-- For any proper subgroup `H ≠ ⊤` of a finite simple group `G`, the normal core of `H` is
trivial, so `Nat.card G ∣ (H.index)!`. -/
theorem natCard_dvd_index_factorial_of_ne_top {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {H : Subgroup G} (hH : H ≠ ⊤) :
    Nat.card G ∣ (H.index)! := by
  have hc : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun htop ↦
      hH (top_unique (htop.symm.trans_le H.normalCore_le))
  simpa [hc] using H.index_normalCore_dvd_factorial_index

end IsSimpleGroup

/-! ### Conjugation-invariant `traceSquare`, Cayley--Hamilton, and unipotent order -/

section MatrixTraceAndUnipotent

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- Cayley--Hamilton identity for `2 × 2` matrices of determinant `1`:
`(M : Matrix (Fin 2) (Fin 2) R) ^ 2 = M.trace • M - 1`. -/
theorem sq_eq_trace_smul_sub_one {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    (M : Matrix (Fin 2) (Fin 2) R) ^ 2 =
      (M : Matrix (Fin 2) (Fin 2) R).trace • (M : Matrix (Fin 2) (Fin 2) R) - 1 := by
  rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, M.det_coe, one_smul]

/-- For a matrix `M ∈ SL(2, R)` with `M.trace = 2`, `(M - 1) ^ 2 = 0` in
`Matrix (Fin 2) (Fin 2) R`. -/
theorem sub_one_sq_eq_zero_of_trace_eq_two {R : Type*} [CommRing R]
    (M : SpecialLinearGroup (Fin 2) R) (htr : (M : Matrix (Fin 2) (Fin 2) R).trace = 2) :
    ((M : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0 := by
  set A : Matrix (Fin 2) (Fin 2) R := (M : Matrix (Fin 2) (Fin 2) R)
  calc (A - 1) ^ 2 = A ^ 2 - (2 : R) • A + 1 := by
        rw [sq, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, ← sq, two_smul]; abel
    _ = (A.trace • A - 1) - (2 : R) • A + 1 := by rw [M.sq_eq_trace_smul_sub_one]
    _ = 0 := by rw [htr]; abel

/-- Explicit affine power formula for a trace-two element `M ∈ SL(2, R)`:
`(M ^ k : Matrix (Fin 2) (Fin 2) R) = (k : R) • (M - 1) + 1`. -/
theorem coe_pow_of_trace_eq_two {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R)
    (htr : (M : Matrix (Fin 2) (Fin 2) R).trace = 2) :
    ∀ k : ℕ, ((M ^ k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (k : R) • ((M : Matrix (Fin 2) (Fin 2) R) - 1) + 1
  | 0 => by simp
  | k + 1 => by
    have ih := coe_pow_of_trace_eq_two M htr k
    have hsq := sub_one_sq_eq_zero_of_trace_eq_two M htr
    set N : Matrix (Fin 2) (Fin 2) R := (M : Matrix (Fin 2) (Fin 2) R) - 1
    have hM : (M : Matrix (Fin 2) (Fin 2) R) = N + 1 := (sub_add_cancel _ _).symm
    rw [pow_succ, coe_mul, ih, hM]
    calc ((k : R) • N + 1) * (N + 1)
        = (k : R) • (N * N) + (k : R) • N + N + 1 := by
          simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul]; abel
      _ = (k : R) • 0 + ((k : R) + 1) • N + 1 := by rw [← sq, hsq, add_smul, one_smul]; abel
      _ = ((k + 1 : ℕ) : R) • N + 1 := by push_cast; simp

/-- In characteristic `p`, every `M ∈ SL(2, R)` of trace `2` satisfies `M ^ p = 1`. -/
theorem pow_char_eq_one_of_trace_eq_two {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (M : SpecialLinearGroup (Fin 2) R) (htr : (M : Matrix (Fin 2) (Fin 2) R).trace = 2) :
    M ^ p = 1 := by
  apply Subtype.ext
  rw [coe_pow_of_trace_eq_two M htr p, CharP.cast_eq_zero, zero_smul, zero_add, coe_one]

end Matrix.SpecialLinearGroup

private def chebU {R : Type*} [CommRing R] (t : R) : ℕ → R
  | 0 => 0 | 1 => 1 | n + 2 => t * chebU t (n + 1) - chebU t n

private theorem chebU_seven {R : Type*} [CommRing R] (t : R) :
    chebU t 7 = (t ^ 2) ^ 3 - 5 * (t ^ 2) ^ 2 + 6 * t ^ 2 - 1 := by simp only [chebU]; ring

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The conjugation-invariant squared trace `(tr M) ^ 2` on `PSL(2, R)` over any commutative ring
`R`, well-defined because `Z(SL(2, R)) = {r I | r ^ 2 = 1}` and `(r * tr M) ^ 2 = (tr M) ^ 2`. -/
@[expose]
def traceSquare {R : Type*} [CommRing R] (g : ProjectiveSpecialLinearGroup (Fin 2) R) : R :=
  Quotient.liftOn' g (fun M : SpecialLinearGroup (Fin 2) R ↦
      (M : Matrix (Fin 2) (Fin 2) R).trace ^ 2)
    fun M N hMN ↦ by
      rw [QuotientGroup.leftRel_apply, SpecialLinearGroup.mem_center_iff] at hMN
      obtain ⟨r, hr, hsc⟩ := hMN
      have hN : (N : Matrix (Fin 2) (Fin 2) R) = r • (M : Matrix (Fin 2) (Fin 2) R) := by
        have hmul : ((M * (M⁻¹ * N) : SpecialLinearGroup (Fin 2) R) :
            Matrix (Fin 2) (Fin 2) R) = (N : Matrix (Fin 2) (Fin 2) R) := by
          rw [mul_inv_cancel_left]
        rw [← hmul, SpecialLinearGroup.coe_mul, ← hsc]
        ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
      have hr2 : r ^ 2 = 1 := by simpa using hr
      rw [hN, Matrix.trace_smul, smul_eq_mul, mul_pow, hr2, one_mul]

/-- Definitional formula for `Matrix.ProjectiveSpecialLinearGroup.traceSquare`. -/
theorem traceSquare_def {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    traceSquare (M : ProjectiveSpecialLinearGroup (Fin 2) R) =
      (M : Matrix (Fin 2) (Fin 2) R).trace ^ 2 := rfl

/-- Evaluation of `Matrix.ProjectiveSpecialLinearGroup.traceSquare` on a quotient class. -/
@[simp, grind =]
theorem traceSquare_mk {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    traceSquare (M : ProjectiveSpecialLinearGroup (Fin 2) R) =
      (M : Matrix (Fin 2) (Fin 2) R).trace ^ 2 := rfl

/-- Inversion preserves `traceSquare` on `PSL(2, R)`. -/
@[simp, grind =]
theorem traceSquare_inv {R : Type*} [CommRing R] (g : ProjectiveSpecialLinearGroup (Fin 2) R) :
    traceSquare g⁻¹ = traceSquare g := by
  induction g using QuotientGroup.induction_on with | H M => ?_
  rw [← QuotientGroup.mk_inv, traceSquare_mk, traceSquare_mk]
  simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]; ring

/-- `traceSquare` is a conjugacy invariant on `PSL(2, R)`. -/
theorem traceSquare_eq_of_isConj {R : Type*} [CommRing R]
    {g₁ g₂ : ProjectiveSpecialLinearGroup (Fin 2) R} (h : IsConj g₁ g₂) :
    traceSquare g₁ = traceSquare g₂ := by
  rw [isConj_iff] at h; obtain ⟨c, rfl⟩ := h
  induction c using QuotientGroup.induction_on with | H C => ?_
  induction g₁ using QuotientGroup.induction_on with | H M => ?_
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    traceSquare_mk, traceSquare_mk]
  have htr : ((C * M * C⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (M : Matrix (Fin 2) (Fin 2) R).trace := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]
  rw [htr]

/-- Every nontrivial element `g : PSL(2, F)` satisfying `g ^ 7 = 1` over an arbitrary field `F`
satisfies the universal Chebyshev trace-square cubic `s ^ 3 - 5 * s ^ 2 + 6 * s - 1 = 0`. -/
theorem traceSquare_cubic_of_pow_seven_eq_one {F : Type*} [Field F]
    {g : ProjectiveSpecialLinearGroup (Fin 2) F} (hg7 : g ^ 7 = 1) (hg1 : g ≠ 1) :
    g.traceSquare ^ 3 - 5 * g.traceSquare ^ 2 + 6 * g.traceSquare - 1 = 0 := by
  obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective g
  have hpow : (M₀ ^ 7 : SpecialLinearGroup (Fin 2) F) = 1 ∨
      (M₀ ^ 7 : SpecialLinearGroup (Fin 2) F) = -1 := by
    have hmem : (M₀ ^ 7 : SpecialLinearGroup (Fin 2) F) ∈
        Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hg7
    exact SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem
  obtain ⟨M, hMg, hM7⟩ : ∃ M : SpecialLinearGroup (Fin 2) F,
      (M : ProjectiveSpecialLinearGroup (Fin 2) F) =
        (M₀ : ProjectiveSpecialLinearGroup (Fin 2) F) ∧ M ^ 7 = 1 := by
    rcases hpow with hpos | hneg
    · exact ⟨M₀, rfl, hpos⟩
    · refine ⟨-M₀, mk_neg M₀, ?_⟩; rw [(by decide : Odd 7).neg_pow, hneg, neg_neg]
  rw [← hMg, traceSquare_mk]
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F)
  set t : F := A.trace
  have hpow_u : ∀ n : ℕ, A ^ (n + 1) = chebU t (n + 1) • A - chebU t n • 1 := by
    intro n; induction n with
    | zero => simp [chebU]
    | succ k ih =>
      calc A ^ (k + 2) = A ^ (k + 1) * A := pow_succ A (k + 1)
        _ = (chebU t (k + 1) • A - chebU t k • 1) * A := by rw [ih]
        _ = chebU t (k + 1) • A ^ 2 - chebU t k • A := by
          rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, ← sq, one_mul]
        _ = chebU t (k + 1) • (t • A - 1) - chebU t k • A := by rw [M.sq_eq_trace_smul_sub_one]
        _ = chebU t (k + 2) • A - chebU t (k + 1) • 1 := by
          rw [chebU, smul_sub, smul_smul, mul_comm (chebU t (k + 1)) t, sub_smul]; abel
  have hA7 : A ^ 7 = 1 := by
    simpa [A] using congrArg (fun X : SpecialLinearGroup (Fin 2) F ↦
      (X : Matrix (Fin 2) (Fin 2) F)) hM7
  have hu_eq : chebU t 7 • A = (chebU t 6 + 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have h7 := hpow_u 6; rw [hA7] at h7
    calc chebU t 7 • A = (chebU t 7 • A - chebU t 6 • 1) + chebU t 6 • 1 :=
          (sub_add_cancel _ _).symm
      _ = 1 + chebU t 6 • 1 := by rw [← h7]
      _ = (chebU t 6 + 1) • 1 := by rw [add_smul, one_smul]; abel
  rw [← chebU_seven t]; by_contra hne
  let c : F := (chebU t 7)⁻¹ * (chebU t 6 + 1)
  have hA_scalar : A = c • (1 : Matrix (Fin 2) (Fin 2) F) := by
    calc A = (chebU t 7)⁻¹ • (chebU t 7 • A) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (chebU t 7)⁻¹ • ((chebU t 6 + 1) • (1 : Matrix (Fin 2) (Fin 2) F)) := by rw [hu_eq]
      _ = c • (1 : Matrix (Fin 2) (Fin 2) F) := by rw [smul_smul]
  have hdet : c ^ 2 = 1 := by
    have h1 : A.det = 1 := M.det_coe
    rw [hA_scalar, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h1; exact h1
  rcases sq_eq_one_iff.mp hdet with hc1 | hc1
  · exact hg1 (by
      rw [← hMg, show M = 1 from Subtype.ext (by simpa [hc1] using hA_scalar),
        QuotientGroup.mk_one])
  · have hM1 : M = -1 := by
      apply Subtype.ext; rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
      simpa [hc1] using hA_scalar
    exact hg1 (by rw [← hMg, hM1, mk_neg, QuotientGroup.mk_one])

/-- In characteristic `p`, any matrix `M ∈ SL(2, R)` of trace `2` or `-2` projects to an element of
`PSL(2, R)` satisfying `[M] ^ p = 1`. -/
theorem mk_pow_char_eq_one_of_trace_eq_pos_or_neg_two {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (M : SpecialLinearGroup (Fin 2) R)
    (htr : (M : Matrix (Fin 2) (Fin 2) R).trace = 2 ∨
      (M : Matrix (Fin 2) (Fin 2) R).trace = -2) :
    (M : ProjectiveSpecialLinearGroup (Fin 2) R) ^ p = 1 := by
  rcases htr with hpos | hneg
  · rw [← QuotientGroup.mk_pow,
      SpecialLinearGroup.pow_char_eq_one_of_trace_eq_two p M hpos, QuotientGroup.mk_one]
  · rw [← mk_neg, ← QuotientGroup.mk_pow,
      SpecialLinearGroup.pow_char_eq_one_of_trace_eq_two p (-M) (by
        rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg, hneg, neg_neg]),
      QuotientGroup.mk_one]

end Matrix.ProjectiveSpecialLinearGroup

end MatrixTraceAndUnipotent

/-! ### Macbeath classification, prime/prime-power arithmetic, and Hurwitz genus formulas -/

namespace Group

/-- The three arithmetic cases of Macbeath's theorem for `PSL(2, 𝔽_q)` to be a Hurwitz group:
`q = 7`, a prime `q ≡ ±1 (mod 7)`, or a prime cube `q = p ^ 3` with `p ≠ 7` and `p ≢ ±1 (mod 7)`. -/
inductive MacbeathCase : Type
  | prime_eq_seven | prime_mod_seven_one_six | prime_mod_seven_cube
  deriving DecidableEq, Repr

/-- Arithmetic realization predicate stating that `q : ℕ` falls in a given `MacbeathCase`. -/
@[expose]
def MacbeathCase.Matches (c : MacbeathCase) (q : ℕ) : Prop :=
  match c with
  | .prime_eq_seven => q = 7
  | .prime_mod_seven_one_six => Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6)
  | .prime_mod_seven_cube =>
      ∃ p : ℕ, Nat.Prime p ∧ p ≠ 7 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧ q = p ^ 3

/-- Definitional unfolding of `Group.MacbeathCase.Matches`. -/
theorem MacbeathCase.matches_def (c : MacbeathCase) (q : ℕ) :
    c.Matches q =
      match c with
      | .prime_eq_seven => q = 7
      | .prime_mod_seven_one_six => Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6)
      | .prime_mod_seven_cube =>
          ∃ p : ℕ, Nat.Prime p ∧ p ≠ 7 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧ q = p ^ 3 := rfl

@[simp, grind =] theorem MacbeathCase.matches_prime_eq_seven (q : ℕ) :
    MacbeathCase.prime_eq_seven.Matches q ↔ q = 7 := Iff.rfl

@[simp, grind =] theorem MacbeathCase.matches_prime_mod_seven_one_six (q : ℕ) :
    MacbeathCase.prime_mod_seven_one_six.Matches q ↔ Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6) :=
  Iff.rfl

@[simp, grind =] theorem MacbeathCase.matches_prime_mod_seven_cube (q : ℕ) :
    MacbeathCase.prime_mod_seven_cube.Matches q ↔
      ∃ p : ℕ, Nat.Prime p ∧ p ≠ 7 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧ q = p ^ 3 := Iff.rfl

/-- A natural number `q` is a *Macbeath prime* if `q` is prime and `q ≡ ±1 (mod 7)` (i.e.
`q % 7 = 1 ∨ q % 7 = 6`). -/
@[expose]
def IsMacbeathPrime (q : ℕ) : Prop := Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6)

/-- Definitional unfolding of `Group.IsMacbeathPrime`. -/
theorem isMacbeathPrime_def (q : ℕ) :
    IsMacbeathPrime q = (Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6)) := rfl

@[simp, grind =] theorem isMacbeathPrime_iff (q : ℕ) :
    IsMacbeathPrime q ↔ Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6) := Iff.rfl

/-- Decidability of `Group.IsMacbeathPrime`. -/
@[instance_reducible]
def instDecidableIsMacbeathPrime (q : ℕ) : Decidable (IsMacbeathPrime q) :=
  decidable_of_iff (Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6)) (isMacbeathPrime_iff q).symm

attribute [instance] instDecidableIsMacbeathPrime

/-- Every Macbeath prime satisfies `13 ≤ q`. -/
theorem thirteen_le_of_isMacbeathPrime {q : ℕ} (hq : IsMacbeathPrime q) : 13 ≤ q := by
  by_contra hlt; push Not at hlt; rw [isMacbeathPrime_iff] at hq
  interval_cases q <;> exact absurd hq (by decide)

/-- Every Macbeath prime is strictly greater than `7`. -/
theorem seven_lt_of_isMacbeathPrime {q : ℕ} (hq : IsMacbeathPrime q) : 7 < q := by
  have := thirteen_le_of_isMacbeathPrime hq; omega

/-- Every Macbeath prime is strictly greater than `2`. -/
theorem two_lt_of_isMacbeathPrime {q : ℕ} (hq : IsMacbeathPrime q) : 2 < q := by
  have := thirteen_le_of_isMacbeathPrime hq; omega

/-- A natural number `q` satisfies Macbeath's prime-power criterion (`IsMacbeathPrimePower q`) if
`q = 7`, `q` is a Macbeath prime (`q ≡ ±1 (mod 7)`), or `q = p ^ 3` for a prime `p ≠ 7` with
`p ≢ ±1 (mod 7)`. -/
@[expose]
def IsMacbeathPrimePower (q : ℕ) : Prop :=
  q = 7 ∨ IsMacbeathPrime q ∨
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 7 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧ q = p ^ 3

/-- Definitional unfolding of `Group.IsMacbeathPrimePower`. -/
theorem isMacbeathPrimePower_def (q : ℕ) :
    IsMacbeathPrimePower q = (q = 7 ∨ IsMacbeathPrime q ∨
      ∃ p : ℕ, Nat.Prime p ∧ p ≠ 7 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧ q = p ^ 3) := rfl

@[simp, grind =] theorem isMacbeathPrimePower_iff (q : ℕ) :
    IsMacbeathPrimePower q ↔ q = 7 ∨ IsMacbeathPrime q ∨
      ∃ p : ℕ, Nat.Prime p ∧ p ≠ 7 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧ q = p ^ 3 := Iff.rfl

/-- Case-split characterization of `Group.IsMacbeathPrimePower` via `Group.MacbeathCase`. -/
theorem isMacbeathPrimePower_iff_exists_case (q : ℕ) :
    IsMacbeathPrimePower q ↔ ∃ c : MacbeathCase, c.Matches q := by
  rw [isMacbeathPrimePower_iff, isMacbeathPrime_iff]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rcases h with rfl | h | h
    · exact ⟨.prime_eq_seven, rfl⟩
    · exact ⟨.prime_mod_seven_one_six, h⟩
    · exact ⟨.prime_mod_seven_cube, h⟩
  · cases c
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)

/-- Every Macbeath prime is a Macbeath prime power. -/
theorem IsMacbeathPrime.isMacbeathPrimePower {q : ℕ} (hq : IsMacbeathPrime q) :
    IsMacbeathPrimePower q := Or.inr (Or.inl hq)

/-- Every Macbeath prime power satisfies `7 ≤ q`. -/
theorem seven_le_of_isMacbeathPrimePower {q : ℕ} (hq : IsMacbeathPrimePower q) : 7 ≤ q := by
  rcases (isMacbeathPrimePower_iff q).mp hq with rfl | hp | ⟨p, hp, _, _, _, rfl⟩
  · omega
  · have := thirteen_le_of_isMacbeathPrime hp; omega
  · have hp2 : 2 ≤ p := hp.two_le; nlinarith [sq_nonneg p]

/-- Order formula `psl2Order q` for `PSL(2, 𝔽_q)`: `q * (q ^ 2 - 1)` when `q` is even and
`q * (q ^ 2 - 1) / 2` when `q` is odd. -/
@[expose]
def psl2Order (q : ℕ) : ℕ := if Even q then q * (q ^ 2 - 1) else q * (q ^ 2 - 1) / 2

/-- Definitional unfolding of `Group.psl2Order`. -/
theorem psl2Order_def (q : ℕ) :
    psl2Order q = if Even q then q * (q ^ 2 - 1) else q * (q ^ 2 - 1) / 2 := rfl

@[simp, grind =] theorem psl2Order_of_even {q : ℕ} (hq : Even q) :
    psl2Order q = q * (q ^ 2 - 1) := by simp [psl2Order_def, hq]

@[simp, grind =] theorem psl2Order_of_odd {q : ℕ} (hq : Odd q) :
    psl2Order q = q * (q ^ 2 - 1) / 2 := by simp [psl2Order_def, Nat.not_even_iff_odd.mpr hq]

private theorem eight_dvd_sq_sub_one_of_odd {q : ℕ} (hq : Odd q) : 8 ∣ q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hq
  have hfact : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    have h1 : 1 ≤ 2 * k + 1 := by omega
    have hle : 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
    zify [hle]; ring
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (k + 1), by rw [hfact, hm]; ring⟩
  · exact ⟨k * (m + 1), by rw [hfact, hm]; ring⟩

private theorem three_dvd_mul_sq_sub_one {q : ℕ} (hq : 1 ≤ q) : 3 ∣ q * (q ^ 2 - 1) := by
  have hfact : q * (q ^ 2 - 1) = (q - 1) * q * (q + 1) := by
    have hsq : 1 ≤ q ^ 2 := by nlinarith
    zify [hq, hsq]; ring
  have hr : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hr with h0 | h1 | h2
  · exact dvd_mul_of_dvd_left ⟨q / 3, by omega⟩ _
  · rw [hfact]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨q / 3, by omega⟩ _) _
  · rw [hfact]; exact dvd_mul_of_dvd_right ⟨q / 3 + 1, by omega⟩ _

private theorem dvd_84_psl2Order_of_odd_dvd_seven {q : ℕ} (hq1 : 1 ≤ q) (hodd : Odd q)
    (h7 : 7 ∣ q ^ 2 - 1) : 84 ∣ psl2Order q := by
  have h8m : 8 ∣ q * (q ^ 2 - 1) := dvd_mul_of_dvd_right (eight_dvd_sq_sub_one_of_odd hodd) q
  have h3m : 3 ∣ q * (q ^ 2 - 1) := three_dvd_mul_sq_sub_one hq1
  have h24 : 24 ∣ q * (q ^ 2 - 1) := (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8m h3m
  have h168 : 168 ∣ q * (q ^ 2 - 1) :=
    (by decide : Nat.Coprime 24 7).mul_dvd_of_dvd_of_dvd h24 (dvd_mul_of_dvd_right h7 q)
  obtain ⟨m, hm⟩ := h168; rw [psl2Order_of_odd hodd, hm]; exact ⟨m, by omega⟩

/-- For every Macbeath prime power `q`, `84 ∣ psl2Order q`. -/
theorem dvd_84_psl2Order_of_isMacbeathPrimePower {q : ℕ} (hq : IsMacbeathPrimePower q) :
    84 ∣ psl2Order q := by
  have h7le := seven_le_of_isMacbeathPrimePower hq
  rcases (isMacbeathPrimePower_iff q).mp hq with rfl | hprime | ⟨p, hp, hp7, _, _, rfl⟩
  · rw [psl2Order_def]; decide
  · obtain ⟨hp, hmod7⟩ := (isMacbeathPrime_iff q).mp hprime
    have h13 := thirteen_le_of_isMacbeathPrime hprime
    refine dvd_84_psl2Order_of_odd_dvd_seven (by omega)
      (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))) ?_
    have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hfact]
    rcases hmod7 with h1 | h6
    · exact dvd_mul_of_dvd_left ⟨q / 7, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨q / 7 + 1, by omega⟩ _
  · by_cases hp2 : p = 2
    · subst hp2; rw [psl2Order_def]; decide
    · refine dvd_84_psl2Order_of_odd_dvd_seven (by omega)
        (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)).pow ?_
      have hndvd7 : ¬ 7 ∣ p := fun hd ↦ hp7 ((Nat.Prime.dvd_iff_eq hp (by omega)).mp hd)
      have hz7 : (p : ZMod 7) ≠ 0 := fun hz ↦ hndvd7 ((ZMod.natCast_eq_zero_iff p 7).mp hz)
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hpow6 : (p : ZMod 7) ^ 6 = 1 := by simpa using ZMod.pow_card_sub_one_eq_one hz7
      have hcast : ((p ^ 6 - 1 : ℕ) : ZMod 7) = 0 := by
        have h1le : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp.pos
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, hpow6, sub_self]
      rw [show (p ^ 3) ^ 2 - 1 = p ^ 6 - 1 by ring_nf]
      exact (ZMod.natCast_eq_zero_iff (p ^ 6 - 1) 7).mp hcast

/-- For every Macbeath prime `q`, `84 ∣ psl2Order q`. -/
theorem IsMacbeathPrime.dvd_84_psl2Order {q : ℕ} (hq : IsMacbeathPrime q) :
    84 ∣ psl2Order q := dvd_84_psl2Order_of_isMacbeathPrimePower hq.isMacbeathPrimePower

/-- The Hurwitz surface genus `(psl2Order q) / 84 + 1` associated to `PSL(2, 𝔽_q)`. -/
@[expose]
def psl2HurwitzGenus (q : ℕ) : ℕ := psl2Order q / 84 + 1

/-- Definitional unfolding of `Group.psl2HurwitzGenus`. -/
theorem psl2HurwitzGenus_def (q : ℕ) : psl2HurwitzGenus q = psl2Order q / 84 + 1 := rfl

/-- For every Macbeath prime power `q`, `2 ≤ psl2HurwitzGenus q`. -/
theorem two_le_psl2HurwitzGenus_of_isMacbeathPrimePower {q : ℕ}
    (hq : IsMacbeathPrimePower q) : 2 ≤ psl2HurwitzGenus q := by
  have h7le := seven_le_of_isMacbeathPrimePower hq
  have hpos : 0 < psl2Order q := by
    have hqsq : 49 ≤ q ^ 2 := by nlinarith
    have hsq : 48 ≤ q ^ 2 - 1 := by omega
    have hge : 336 ≤ q * (q ^ 2 - 1) := by nlinarith
    rw [psl2Order_def]; split_ifs <;> omega
  obtain ⟨m, hm⟩ := dvd_84_psl2Order_of_isMacbeathPrimePower hq
  rw [psl2HurwitzGenus_def, hm]; rcases m with _ | m
  · simp [hm] at hpos
  · omega

/-- For every Macbeath prime power `q`, `84 * (psl2HurwitzGenus q - 1) = psl2Order q`. -/
theorem mul_psl2HurwitzGenus_sub_one_eq_psl2Order {q : ℕ} (hq : IsMacbeathPrimePower q) :
    84 * (psl2HurwitzGenus q - 1) = psl2Order q := by
  rw [psl2HurwitzGenus_def, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel' (dvd_84_psl2Order_of_isMacbeathPrimePower hq)

/-- For every Macbeath prime power `q`, `(psl2HurwitzGenus q, psl2Order q)` satisfies the
Riemann--Hurwitz relation for `PaperLib.FuchsianSignature.hurwitz = (0; [2, 3, 7])`. -/
theorem satisfiesRiemannHurwitz_macbeath_psl2 {q : ℕ} (hq : IsMacbeathPrimePower q) :
    PaperLib.FuchsianSignature.hurwitz.SatisfiesRiemannHurwitz (psl2HurwitzGenus q)
      (psl2Order q) := by
  rw [PaperLib.FuchsianSignature.satisfiesRiemannHurwitz_iff,
    PaperLib.FuchsianSignature.eulerMeasure_hurwitz]
  have hg := two_le_psl2HurwitzGenus_of_isMacbeathPrimePower hq
  have hmul : (84 : ℚ) * ((psl2HurwitzGenus q : ℚ) - 1) = (psl2Order q : ℚ) := by
    have hnat := mul_psl2HurwitzGenus_sub_one_eq_psl2Order hq
    have hsub : ((psl2HurwitzGenus q - 1 : ℕ) : ℚ) = (psl2HurwitzGenus q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hsub]; exact_mod_cast hnat
  linarith

/-- Positive witness: `13` is the smallest Macbeath prime. -/
theorem isMacbeathPrime_thirteen : IsMacbeathPrime 13 := by decide

/-- Positive witness: `29` is a Macbeath prime (`29 % 7 = 1`). -/
theorem isMacbeathPrime_twentyNine : IsMacbeathPrime 29 := by decide

/-- Negative witness: `2` is prime but not a Macbeath prime. -/
theorem not_isMacbeathPrime_two : ¬ IsMacbeathPrime 2 := by decide

/-- Negative witness: `3` is prime but not a Macbeath prime. -/
theorem not_isMacbeathPrime_three : ¬ IsMacbeathPrime 3 := by decide

/-- Negative witness: `7` is prime (`7 % 7 = 0`) and not a Macbeath prime. -/
theorem not_isMacbeathPrime_seven : ¬ IsMacbeathPrime 7 := by decide

/-- Negative witness: `8` satisfies `8 % 7 = 1` but is composite, hence not a Macbeath prime. -/
theorem not_isMacbeathPrime_eight : ¬ IsMacbeathPrime 8 := by decide

/-- Positive Macbeath prime-power witness for `q = 7`. -/
theorem isMacbeathPrimePower_seven : IsMacbeathPrimePower 7 := Or.inl rfl

/-- Positive Macbeath prime-power witness for `q = 8 = 2 ^ 3`. -/
theorem isMacbeathPrimePower_eight : IsMacbeathPrimePower 8 := Or.inr (Or.inr ⟨2, by decide⟩)

/-- Positive Macbeath prime-power witness for `q = 13`. -/
theorem isMacbeathPrimePower_thirteen : IsMacbeathPrimePower 13 :=
  isMacbeathPrime_thirteen.isMacbeathPrimePower

/-- Positive Macbeath prime-power witness for `q = 27 = 3 ^ 3`. -/
theorem isMacbeathPrimePower_twentySeven : IsMacbeathPrimePower 27 :=
  Or.inr (Or.inr ⟨3, by decide⟩)

/-- Positive Macbeath prime-power witness for `q = 29`. -/
theorem isMacbeathPrimePower_twentyNine : IsMacbeathPrimePower 29 :=
  isMacbeathPrime_twentyNine.isMacbeathPrimePower

private theorem not_isMacbeathPrimePower_of_lt_seven {q : ℕ} (hq : q < 7) :
    ¬ IsMacbeathPrimePower q := fun h ↦ by have := seven_le_of_isMacbeathPrimePower h; omega

/-- Negative Macbeath prime-power witness: `2` is not a Macbeath prime power. -/
theorem not_isMacbeathPrimePower_two : ¬ IsMacbeathPrimePower 2 :=
  not_isMacbeathPrimePower_of_lt_seven (by decide)

/-- Negative Macbeath prime-power witness: `3` is not a Macbeath prime power. -/
theorem not_isMacbeathPrimePower_three : ¬ IsMacbeathPrimePower 3 :=
  not_isMacbeathPrimePower_of_lt_seven (by decide)

/-- Negative Macbeath prime-power witness: `4 = 2 ^ 2` is not a Macbeath prime power. -/
theorem not_isMacbeathPrimePower_four : ¬ IsMacbeathPrimePower 4 :=
  not_isMacbeathPrimePower_of_lt_seven (by decide)

/-- Negative Macbeath prime-power witness: `9 = 3 ^ 2` is not a Macbeath prime power. -/
theorem not_isMacbeathPrimePower_nine : ¬ IsMacbeathPrimePower 9 := by
  rintro (h7 | hp | ⟨p, hp, _, _, _, hq⟩)
  · omega
  · exact absurd hp (by decide)
  · have hp_le : p < 3 := by
      by_contra! h3; have h27 : 27 ≤ p ^ 3 := by nlinarith [sq_nonneg p]
      omega
    have := hp.two_le; interval_cases p; omega

/-- For `q = 7`, the Hurwitz genus of Klein's `PSL(2, 𝔽₇)` is `3`. -/
theorem psl2HurwitzGenus_seven : psl2HurwitzGenus 7 = 3 := by
  rw [psl2HurwitzGenus_def, psl2Order_def]; decide

/-- For `q = 8`, the Hurwitz genus of `PSL(2, 𝔽₈)` is `7`. -/
theorem psl2HurwitzGenus_eight : psl2HurwitzGenus 8 = 7 := by
  rw [psl2HurwitzGenus_def, psl2Order_def]; decide

/-- For `q = 13`, the Hurwitz genus of `PSL(2, 𝔽₁₃)` is `14`. -/
theorem psl2HurwitzGenus_thirteen : psl2HurwitzGenus 13 = 14 := by
  rw [psl2HurwitzGenus_def, psl2Order_def]; decide

/-- For `q = 29`, the Hurwitz genus of `PSL(2, 𝔽₂₉)` is `146`. -/
theorem psl2HurwitzGenus_twentyNine : psl2HurwitzGenus 29 = 146 := by
  rw [psl2HurwitzGenus_def, psl2Order_def]; decide

end Group

/-! ### Exact `PSL(2, F)` cardinalities, `PSL(2, 𝔽₈)`, and `PSL(2, 𝔽₂₉)` realizations -/

namespace TauCeti.TriangleGroup

open scoped MatrixGroups

section PSL2Cardinalities

private theorem natCard_sl2_field (F : Type*) [Field F] [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = Nat.card F * ((Nat.card F) ^ 2 - 1) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Matrix.card_SL_field 2, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card]
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = (q * (q ^ 2 - 1)) * (q - 1) := by
    zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [hfac, Nat.mul_div_cancel _ (by omega)]

/-- In characteristic two, `SL(2, F)` has trivial center, so
`Nat.card (PSL(2, F)) = Nat.card F * ((Nat.card F) ^ 2 - 1)`. -/
theorem natCard_psl2_of_char_two (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card F * ((Nat.card F) ^ 2 - 1) := by
  have hneg1 : (-1 : F) = 1 := CharTwo.neg_eq 1
  have hSLneg1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hneg1]
  have hcenter : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; intro γ hγ
    rwa [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one, hSLneg1, or_self] at hγ
  have hPSL : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [← Subgroup.index_eq_card, hcenter, Subgroup.index_bot]
  rw [hPSL, natCard_sl2_field F]

/-- Over a finite field `F` with `(2 : F) ≠ 0`, `PSL(2, F)` has cardinality
`Nat.card F * ((Nat.card F) ^ 2 - 1) / 2`. -/
theorem natCard_psl2_of_two_ne_zero (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card F * ((Nat.card F) ^ 2 - 1) / 2 := by
  have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := by
    intro h
    have h00 := congrArg
      (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact h2 (by linear_combination -h00)
  have hZ : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) = 2 :=
    Matrix.SpecialLinearGroup.card_center_eq_two hne
  have hmul := Subgroup.card_mul_index (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  rw [Subgroup.index_eq_card, hZ, natCard_sl2_field F] at hmul
  have hdiv := congrArg (· / 2) hmul
  simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hdiv

/-- Universal cardinality formula for `PSL(2, F)` over any finite field `F`:
`Nat.card (PSL(2, F)) = Group.psl2Order (Nat.card F)`. -/
theorem natCard_psl2_eq_psl2Order (F : Type*) [Field F] [Finite F] :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = Group.psl2Order (Nat.card F) := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hcard_nat : Nat.card F = p ^ (n : ℕ) := (Nat.card_eq_fintype_card).trans hcard
  rw [hcard_nat]
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · have heven : Even (2 ^ (n : ℕ)) := even_two.pow_of_ne_zero n.ne_zero
    rw [Group.psl2Order_of_even heven, ← hcard_nat]
    exact natCard_psl2_of_char_two F
  · have hodd : Odd (p ^ (n : ℕ)) := (Nat.odd_iff.mpr hp_odd).pow
    have h2 : (2 : F) ≠ 0 := fun h2 ↦ by
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
      · exact absurd hp Nat.not_prime_one
      · simp at hp_odd
    rw [Group.psl2Order_of_odd hodd, ← hcard_nat]
    exact natCard_psl2_of_two_ne_zero F h2

/-- For any odd prime `p > 2`, `PSL(2, ZMod p)` has cardinality `p * (p ^ 2 - 1) / 2`. -/
theorem natCard_psl2_zmod_prime (p : ℕ) [hp_prime : Fact p.Prime] (hp : 2 < p) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) / 2 := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp_prime.out.eq_two_or_odd.resolve_left (by omega))
  rw [natCard_psl2_eq_psl2Order, Nat.card_zmod, Group.psl2Order_of_odd hodd]

/-- `PSL(2, 𝔽₈)` (`GaloisField 2 3`) has exact cardinality `504` (Hurwitz genus `7`). -/
theorem natCard_psl2_gf8 :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) = 504 := by
  rw [natCard_psl2_of_char_two, GaloisField.card 2 (n := 3) (by decide)]; norm_num

/-- `PSL(2, 𝔽₁₃)` (`ZMod 13`) has exact cardinality `1092` (Hurwitz genus `14`). -/
theorem natCard_psl2_zmod_thirteen :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 13)) = 1092 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [natCard_psl2_zmod_prime 13 (by decide)]; norm_num

/-- `PSL(2, 𝔽₂₉)` (`ZMod 29`) has exact cardinality `12180` (Hurwitz genus `146`). -/
theorem natCard_psl2_zmod_29 :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) = 12180 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  rw [natCard_psl2_zmod_prime 29 (by decide)]; norm_num

end PSL2Cardinalities

/-! ### Explicit `2 × 2` matrix helpers (`Matrix.of`, no `!![...]`) -/

/-- Explicit `2 × 2` matrix constructor via `Matrix.of`. -/
@[expose]
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional formula for `TauCeti.TriangleGroup.mat2`. -/
theorem mat2_def {R : Type*} (a b c d : R) :
    mat2 a b c d =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

@[simp, grind =] theorem mat2_apply_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl

@[simp, grind =] theorem mat2_apply_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl

@[simp, grind =] theorem mat2_apply_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl

@[simp, grind =] theorem mat2_apply_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

private theorem mat2_det {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by simp [Matrix.det_fin_two]

private theorem mat2_trace {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by simp [Matrix.trace_fin_two]

private theorem mat2_one {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = mat2 1 0 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_neg {R : Type*} [Neg R] (a b c d : R) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_mul {R : Type*} [NonUnitalNonAssocSemiring R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_adjugate {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.adjugate (mat2 a b c d) = mat2 d (-b) (-c) a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private theorem mat2_diag_pow {R : Type*} [Semiring R] (a d : R) :
    ∀ n : ℕ, mat2 a 0 0 d ^ n = mat2 (a ^ n) 0 0 (d ^ n)
  | 0 => by simp [mat2_one]
  | n + 1 => by rw [pow_succ, mat2_diag_pow a d n, mat2_mul]; simp [pow_succ]

private theorem mat2_inj {R : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ := by subst ha hb hc hd; rfl

private theorem mat2_mul_eq {R : Type*} [NonUnitalNonAssocSemiring R]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : R}
    (ha : a₁ * a₂ + b₁ * c₂ = a₃) (hb : a₁ * b₂ + b₁ * d₂ = b₃)
    (hc : c₁ * a₂ + d₁ * c₂ = c₃) (hd : c₁ * b₂ + d₁ * d₂ = d₃) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ = mat2 a₃ b₃ c₃ d₃ := by
  rw [mat2_mul]; exact mat2_inj ha hb hc hd

/-! ### True Hurwitz realization 1: `PSL(2, 𝔽₈)` (`|G| = 504`, genus `7`) -/

section GF8Realization

open scoped Nat

private theorem exists_cube_add_self_add_one_eq_zero_gf8 :
    ∃ ω : GaloisField 2 3, ω ^ 3 + ω + 1 = 0 := by
  let F := GaloisField 2 3
  let ι : ZMod 2 →+* F := algebraMap (ZMod 2) F
  let f : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  let g : Polynomial (ZMod 2) :=
    Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X
  have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← Polynomial.C_ofNat]; change Polynomial.C (2 : ZMod 2) = 0
    rw [show (2 : ZMod 2) = 0 from rfl, Polynomial.C_0]
  have hdiv_poly : (Polynomial.X ^ 8 - Polynomial.X : Polynomial (ZMod 2)) = f * g := by
    have hdiff : f * g - (Polynomial.X ^ 8 - Polynomial.X) =
        2 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) := by dsimp only [f, g]; ring
    rw [htwo, zero_mul, sub_eq_zero] at hdiff; exact hdiff.symm
  have hsplits8 : (Polynomial.map ι (Polynomial.X ^ 8 - Polynomial.X)).Splits := by
    have hcard : Nat.card F = 8 := by
      dsimp only [F]; rw [GaloisField.card 2 (n := 3) (by decide)]; norm_num
    simpa [hcard] using (FiniteField.splits_X_pow_nat_card_sub_X (p := 2) (K := F))
  have hsplits_f : (Polynomial.map ι f).Splits :=
    hsplits8.of_dvd (Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero (by decide : 1 < 8)))
      (Polynomial.map_dvd ι ⟨g, hdiv_poly⟩)
  have hf_eq : Polynomial.map ι f = Polynomial.X ^ 3 + Polynomial.X + 1 := by simp [f]
  have hdeg : (Polynomial.map ι f).degree ≠ 0 := by
    rw [hf_eq]
    have hnat : (Polynomial.X ^ 3 + Polynomial.X + (1 : Polynomial F)).natDegree = 3 := by
      compute_degree!
    exact Polynomial.degree_ne_of_natDegree_ne (by rw [hnat]; decide)
  obtain ⟨ω, hω⟩ := hsplits_f.exists_eval_eq_zero hdeg
  rw [hf_eq, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hω
  exact ⟨ω, hω⟩

private theorem charTwo_cube_eq_add_one {F : Type*} [Field F] [CharP F 2] {ω : F}
    (hω : ω ^ 3 + ω + 1 = 0) : ω ^ 3 = ω + 1 := by
  calc ω ^ 3 = ω ^ 3 + (ω + 1) + (ω + 1) := by
        rw [add_assoc, CharTwo.add_self_eq_zero (ω + 1), add_zero]
    _ = (ω ^ 3 + ω + 1) + (ω + 1) := by ring
    _ = ω + 1 := by rw [hω, zero_add]

private theorem orderOf_sl2_charTwo_trace_root {F : Type*} [Field F] [CharP F 2]
    {ω : F} (hω : ω ^ 3 + ω + 1 = 0) (M : Matrix.SpecialLinearGroup (Fin 2) F)
    (htr : (M : Matrix (Fin 2) (Fin 2) F).trace = ω) : orderOf M = 9 := by
  have h2 (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x
  have hω3 : ω ^ 3 = ω + 1 := charTwo_cube_eq_add_one hω
  let A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F)
  have hA2 : A ^ 2 = ω • A + 1 := by
    rw [show A ^ 2 = A.trace • A - 1 from M.sq_eq_trace_smul_sub_one, htr, sub_eq_add_neg]
    ext i j; simp [Matrix.neg_apply, CharTwo.neg_eq]
  have hA3 : A ^ 3 = (ω ^ 2 + 1) • A + ω • 1 := by
    calc A ^ 3 = (ω • A + 1) * A := by rw [pow_succ, hA2]
      _ = ω • (ω • A + 1) + A := by rw [add_mul, Matrix.smul_mul, one_mul, ← sq, hA2]
      _ = (ω ^ 2 + 1) • A + ω • 1 := by rw [smul_add, smul_smul, ← sq, add_smul, one_smul]; abel
  have hA6 : A ^ 6 = A ^ 3 + 1 := by
    have hcoeff1 : (ω ^ 2 + 1) ^ 2 * ω = ω ^ 2 + 1 := by
      calc (ω ^ 2 + 1) ^ 2 * ω = (ω * ω ^ 3 + (ω ^ 2 + ω ^ 2) + 1) * ω := by ring
        _ = (ω * (ω + 1) + 0 + 1) * ω := by rw [hω3, h2 (ω ^ 2)]
        _ = ω ^ 3 + ω ^ 2 + ω := by ring
        _ = ω ^ 2 + 1 + (ω + ω) := by rw [hω3]; ring
        _ = ω ^ 2 + 1 := by rw [h2 ω, add_zero]
    have hcoeff0 : (ω ^ 2 + 1) ^ 2 + ω ^ 2 = ω + 1 := by
      calc (ω ^ 2 + 1) ^ 2 + ω ^ 2 = ω * ω ^ 3 + ω ^ 2 + (ω ^ 2 + ω ^ 2) + 1 := by ring
        _ = ω * (ω + 1) + ω ^ 2 + 0 + 1 := by rw [hω3, h2 (ω ^ 2)]
        _ = (ω ^ 2 + ω ^ 2) + ω + 1 := by ring
        _ = ω + 1 := by rw [h2 (ω ^ 2), zero_add]
    have hsq_lin (c d : F) : (c • A + d • (1 : Matrix (Fin 2) (Fin 2) F)) *
        (c • A + d • (1 : Matrix (Fin 2) (Fin 2) F)) =
        (c ^ 2) • A ^ 2 + (d ^ 2) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      have hmid : (c * d) • A + (d * c) • A = 0 := by rw [mul_comm d c, ← add_smul, h2, zero_smul]
      calc (c • A + d • 1) * (c • A + d • 1)
          = (c * c) • (A * A) + ((c * d) • A + (d * c) • A) + (d * d) • 1 := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
              mul_one]; abel
        _ = (c ^ 2) • A ^ 2 + (d ^ 2) • 1 := by rw [hmid, add_zero, ← sq, ← sq, ← sq]
    have hω1 : (ω + 1) • (1 : Matrix (Fin 2) (Fin 2) F) = ω • 1 + 1 := by rw [add_smul, one_smul]
    calc A ^ 6 = A ^ 3 * A ^ 3 := by rw [← pow_add]
      _ = ((ω ^ 2 + 1) • A + ω • 1) * ((ω ^ 2 + 1) • A + ω • 1) := by rw [hA3]
      _ = ((ω ^ 2 + 1) ^ 2) • (ω • A + 1) + (ω ^ 2) • 1 := by rw [hsq_lin, hA2]
      _ = ((ω ^ 2 + 1) ^ 2 * ω) • A + ((ω ^ 2 + 1) ^ 2 + ω ^ 2) • 1 := by
          rw [smul_add, smul_smul, add_smul]; abel
      _ = (ω ^ 2 + 1) • A + (ω + 1) • 1 := by rw [hcoeff1, hcoeff0]
      _ = A ^ 3 + 1 := by rw [hω1, ← add_assoc, ← hA3]
  have hM9 : M ^ 9 = 1 := by
    apply Subtype.ext; change A ^ 9 = 1
    have h2A3 : A ^ 3 + A ^ 3 = 0 := by ext i j; simp only [Matrix.add_apply, Matrix.zero_apply, h2]
    calc A ^ 9 = A ^ 3 * A ^ 6 := by rw [← pow_add]
      _ = A ^ 3 * (A ^ 3 + 1) := by rw [hA6]
      _ = (A ^ 3 + 1) + A ^ 3 := by rw [mul_add, ← pow_add, mul_one, hA6]
      _ = (A ^ 3 + A ^ 3) + 1 := by abel
      _ = 1 := by rw [h2A3, zero_add]
  have hM3 : M ^ 3 ≠ 1 := fun h3 ↦ by
    have htr3 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F ↦
      (X : Matrix (Fin 2) (Fin 2) F).trace) h3
    change (A ^ 3).trace = (1 : Matrix (Fin 2) (Fin 2) F).trace at htr3
    rw [hA3, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, CharP.cast_eq_zero F 2, mul_zero,
      add_zero] at htr3
    exact one_ne_zero (by
      calc (1 : F) = (ω ^ 3 + ω + 1) + 1 := by rw [hω, zero_add]
        _ = (ω ^ 2 + 1) * A.trace + (1 + 1) := by rw [htr]; ring
        _ = 0 := by rw [htr3, h2 1, add_zero])
  have hdvd : orderOf M ∣ 9 := orderOf_dvd_of_pow_eq_one hM9
  have hndvd : ¬ orderOf M ∣ 3 := fun h ↦ hM3 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hle : orderOf M ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hord : orderOf M <;> simp_all

private theorem gf8_QP_pow_three_and_seven {F : Type*} [Field F] [CharP F 2] {ω : F}
    (hω : ω ^ 3 + ω + 1 = 0) (hω_ne0 : ω ≠ 0) (QP : Matrix.SpecialLinearGroup (Fin 2) F)
    (hQP : (QP : Matrix (Fin 2) (Fin 2) F) = mat2 ω 0 1 ω⁻¹) :
    ((QP ^ 3 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      mat2 (ω + 1) 0 ω (ω ^ 2 + ω) ∧ QP ^ 7 = 1 := by
  have h2 (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x
  have hω3 : ω ^ 3 = ω + 1 := charTwo_cube_eq_add_one hω
  have hω_inv : ω⁻¹ = ω ^ 2 + 1 := inv_eq_of_mul_eq_one_right (by
    calc ω * (ω ^ 2 + 1) = ω ^ 3 + ω := by ring
      _ = (ω + ω) + 1 := by rw [hω3]; abel
      _ = 1 := by rw [h2 ω, zero_add])
  have hinv2 : (ω⁻¹) ^ 2 = ω ^ 2 + ω + 1 := by
    calc (ω⁻¹) ^ 2 = ω * ω ^ 3 + (ω ^ 2 + ω ^ 2) + 1 := by rw [hω_inv]; ring
      _ = ω ^ 2 + ω + 1 := by rw [hω3, h2 (ω ^ 2)]; ring
  have hinv3 : (ω⁻¹) ^ 3 = ω ^ 2 + ω := by
    calc (ω⁻¹) ^ 3 = (ω ^ 2 + ω + 1) * (ω ^ 2 + 1) := by rw [pow_succ, hinv2, hω_inv]
      _ = ω * ω ^ 3 + ω ^ 3 + (ω ^ 2 + ω ^ 2) + ω + 1 := by ring
      _ = ω ^ 2 + ω + (ω + ω) + (1 + 1) := by rw [hω3, h2 (ω ^ 2)]; ring
      _ = ω ^ 2 + ω := by rw [h2 ω, h2 1, add_zero, add_zero]
  have hQP2 : ((QP ^ 2 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      mat2 (ω ^ 2) 0 (ω ^ 2 + ω + 1) (ω ^ 2 + ω + 1) := by
    rw [Matrix.SpecialLinearGroup.coe_pow, sq, hQP, mat2_mul]
    refine mat2_inj (by simp [sq]) (by simp) (by simp [hω_inv]; ring) (by simp [← sq, hinv2])
  have hQP3 : ((QP ^ 3 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      mat2 (ω + 1) 0 ω (ω ^ 2 + ω) := by
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_succ, ← Matrix.SpecialLinearGroup.coe_pow,
      hQP2, hQP, mat2_mul]
    refine mat2_inj (by simp [← pow_succ, hω3]) (by simp) ?_ ?_
    · calc (ω ^ 2 + ω + 1) * ω + (ω ^ 2 + ω + 1) * 1
          = ω ^ 3 + (ω ^ 2 + ω ^ 2) + (ω + ω) + 1 := by ring
        _ = ω + (1 + 1) := by rw [hω3, h2 (ω ^ 2), h2 ω]; ring
        _ = ω := by rw [h2 1, add_zero]
    · calc (ω ^ 2 + ω + 1) * 0 + (ω ^ 2 + ω + 1) * ω⁻¹ = (ω⁻¹) ^ 2 * ω⁻¹ := by simp [hinv2]
        _ = ω ^ 2 + ω := by rw [← pow_succ, hinv3]
  have hQP4 : ((QP ^ 4 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      mat2 (ω ^ 2 + ω) 0 ω (ω + 1) := by
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_succ, ← Matrix.SpecialLinearGroup.coe_pow,
      hQP3, hQP, mat2_mul]
    refine mat2_inj (by ring) (by simp) ?_ ?_
    · calc ω * ω + (ω ^ 2 + ω) * 1 = (ω ^ 2 + ω ^ 2) + ω := by ring
        _ = ω := by rw [h2 (ω ^ 2), zero_add]
    · calc ω * 0 + (ω ^ 2 + ω) * ω⁻¹ = (ω * ω⁻¹) * (ω + 1) := by ring
        _ = ω + 1 := by rw [mul_inv_cancel₀ hω_ne0, one_mul]
  refine ⟨hQP3, Subtype.ext ?_⟩
  rw [show QP ^ 7 = QP ^ 4 * QP ^ 3 from by rw [← pow_add], Matrix.SpecialLinearGroup.coe_mul,
    hQP4, hQP3, mat2_mul, Matrix.SpecialLinearGroup.coe_one, mat2_one]
  have hmul : (ω ^ 2 + ω) * (ω + 1) = 1 := by
    calc (ω ^ 2 + ω) * (ω + 1) = ω ^ 3 + (ω ^ 2 + ω ^ 2) + ω := by ring
      _ = (ω + ω) + 1 := by rw [hω3, h2 (ω ^ 2)]; ring
      _ = 1 := by rw [h2 ω, zero_add]
  refine mat2_inj (by simpa using hmul) (by simp) ?_ (by simpa [mul_comm] using hmul)
  calc ω * (ω + 1) + (ω + 1) * ω = ω * (ω + 1) + ω * (ω + 1) := by ring
    _ = 0 := h2 _

/-- **Macbeath's first Hurwitz realization**: `PSL(2, 𝔽₈)` (`|G| = 504`, genus `7`) is a
Hurwitz group. -/
instance instIsHurwitzGroupPSL2GaloisFieldTwoThree :
    Group.IsHurwitzGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) := by
  let F := GaloisField 2 3
  obtain ⟨ω, hω⟩ := exists_cube_add_self_add_one_eq_zero_gf8
  have h2 (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x
  have hneg (x : F) : -x = x := CharTwo.neg_eq x
  have hω_ne0 : ω ≠ 0 := by rintro rfl; simp at hω
  let P : Matrix.SpecialLinearGroup (Fin 2) F := ⟨mat2 0 1 1 0, by rw [mat2_det]; simp [hneg]⟩
  let Q : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨mat2 0 ω ω⁻¹ 1, by rw [mat2_det, zero_mul, zero_sub, mul_inv_cancel₀ hω_ne0, hneg]⟩
  have hP2 : P ^ 2 = 1 := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, sq]
    change mat2 (0 : F) 1 1 0 * mat2 0 1 1 0 = 1; rw [mat2_mul, mat2_one]; apply mat2_inj <;> simp)
  have hQ3 : Q ^ 3 = 1 := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, pow_succ, sq]
    change (mat2 (0 : F) ω ω⁻¹ 1 * mat2 0 ω ω⁻¹ 1) * mat2 0 ω ω⁻¹ 1 = 1
    rw [mat2_mul, mat2_mul, mat2_one]
    apply mat2_inj <;> simp [mul_inv_cancel₀ hω_ne0, inv_mul_cancel₀ hω_ne0, h2])
  let QP : Matrix.SpecialLinearGroup (Fin 2) F := Q * P
  have hQP_mat : (QP : Matrix (Fin 2) (Fin 2) F) = mat2 ω 0 1 ω⁻¹ := by
    dsimp only [QP]; rw [Matrix.SpecialLinearGroup.coe_mul]
    change mat2 0 ω ω⁻¹ 1 * mat2 0 1 1 0 = mat2 ω 0 1 ω⁻¹; rw [mat2_mul]; apply mat2_inj <;> simp
  obtain ⟨hQP3_mat, hQP7⟩ := gf8_QP_pow_three_and_seven hω hω_ne0 QP hQP_mat
  let M : Matrix.SpecialLinearGroup (Fin 2) F := P * QP ^ 3
  have hM_ord : orderOf M = 9 := orderOf_sl2_charTwo_trace_root hω M (by
    change (mat2 0 1 1 0 * ((QP ^ 3 : Matrix.SpecialLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F)).trace = ω
    rw [hQP3_mat, mat2_mul, mat2_trace]; simp)
  have hmk_inj : Function.Injective
      (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))) := by
    have hSLneg1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hneg]
    refine (MonoidHom.ker_eq_bot_iff _).mp (by
      rw [QuotientGroup.ker_mk', Subgroup.eq_bot_iff_forall]; intro γ hγ
      rwa [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one, hSLneg1, or_self] at hγ)
  let p : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := P
  let q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := Q
  have hp2 : p ^ 2 = 1 := by rw [← QuotientGroup.mk_pow, hP2, QuotientGroup.mk_one]
  have hq3 : q ^ 3 = 1 := by rw [← QuotientGroup.mk_pow, hQ3, QuotientGroup.mk_one]
  have hqp7 : (q * p) ^ 7 = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, show Q * P = QP from rfl,
      hQP7, QuotientGroup.mk_one]
  have hp_ord : orderOf p = 2 := orderOf_eq_prime hp2 fun h ↦ by
    have hP1 : P = 1 := hmk_inj (by simpa [p] using h)
    have h00 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F ↦
      (X : Matrix (Fin 2) (Fin 2) F) 0 0) hP1
    simp [P] at h00
  have hqp_ord : orderOf (q * p) = 7 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    refine orderOf_eq_prime hqp7 fun h ↦ ?_
    have hQP1 : QP = 1 := hmk_inj (by simpa [p, q, QP] using h)
    have h10 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F ↦
      (X : Matrix (Fin 2) (Fin 2) F) 1 0) hQP1
    simp [hQP_mat, Matrix.SpecialLinearGroup.coe_one] at h10
  have hm_ord : orderOf (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = 9 := by
    rw [← hM_ord]; exact orderOf_injective _ hmk_inj M
  let H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := Subgroup.closure {p, q}
  have hpH : p ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hqH : q ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hqpH : q * p ∈ H := H.mul_mem hqH hpH
  have hmH : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∈ H := by
    change ((P * QP ^ 3 : Matrix.SpecialLinearGroup (Fin 2) F) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∈ H
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow]; exact H.mul_mem hpH (H.pow_mem hqpH 3)
  have hdvd126 : 126 ∣ Nat.card H :=
    (by decide : Nat.Coprime 14 9).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd
        (by simpa [hp_ord] using H.orderOf_dvd_natCard hpH)
        (by simpa [hqp_ord] using H.orderOf_dvd_natCard hqpH))
      (by simpa [hm_ord] using H.orderOf_dvd_natCard hmH)
  have hsimp : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (by
      dsimp only [F]; rw [GaloisField.card 2 (n := 3) (by decide)]; norm_num)
  have htop : H = ⊤ := by
    have hcard : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = 504 := natCard_psl2_gf8
    have hlag : Nat.card H * H.index = 504 := by rw [← hcard]; exact Subgroup.card_mul_index H
    obtain ⟨k, hk⟩ := hdvd126; rw [hk, mul_assoc] at hlag
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlag
    have h4 : k * H.index = 4 := Nat.eq_of_mul_eq_mul_left (by decide) hlag
    have hidx_le : H.index ≤ 4 := by nlinarith
    by_contra hne
    have hdvd_fac := IsSimpleGroup.natCard_dvd_index_factorial_of_ne_top hne
    rw [hcard] at hdvd_fac
    have hle_fac : 504 ≤ (H.index)! := Nat.le_of_dvd (Nat.factorial_pos _) hdvd_fac
    have hfac_le : (H.index)! ≤ 24 := by
      have := Nat.factorial_le hidx_le; norm_num at this; exact this
    omega
  rw [Group.isHurwitzGroup_iff_exists_generators]
  exact ⟨inferInstance, inferInstance, p, q, hp2, hq3, hqp7, htop⟩

end GF8Realization

/-! ### True Hurwitz realization 2: `PSL(2, 𝔽₂₉)` (`|G| = 12180`, genus `146`) and fibers -/

section ZMod29Realization

open scoped Nat
open Matrix (ProjectiveSpecialLinearGroup)

private theorem zmod29_cubic_factorization (s : ZMod 29) :
    s ^ 3 - 5 * s ^ 2 + 6 * s - 1 = (s - 5) * (s - 9) * (s - 20) := by
  have h29 : (34 : ZMod 29) = 5 := by decide
  have h325 : (325 : ZMod 29) = 6 := by decide
  have h900 : (900 : ZMod 29) = 1 := by decide
  calc s ^ 3 - 5 * s ^ 2 + 6 * s - 1
      = s ^ 3 - (34 : ZMod 29) * s ^ 2 + (325 : ZMod 29) * s - (900 : ZMod 29) := by
        rw [h29, h325, h900]
    _ = (s - 5) * (s - 9) * (s - 20) := by ring

/-- Every nontrivial element `g : PSL(2, ZMod 29)` of order dividing `7` satisfies
`g.traceSquare ∈ ({5, 9, 20} : Finset (ZMod 29))`. -/
theorem traceSquare_mem_of_pow_seven_eq_one
    {g : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)} (hg7 : g ^ 7 = 1) (hg1 : g ≠ 1) :
    g.traceSquare ∈ ({5, 9, 20} : Finset (ZMod 29)) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hcub := ProjectiveSpecialLinearGroup.traceSquare_cubic_of_pow_seven_eq_one hg7 hg1
  rw [zmod29_cubic_factorization, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero] at hcub
  rcases hcub with (h5 | h9) | h20 <;> simp [*]

/-- In `ZMod 29`, every primitive seventh root of unity `ω` satisfies
`(ω + ω⁻¹) ^ 2 ∈ ({5, 9, 20} : Finset (ZMod 29))`. -/
theorem seventhRootTraceSquaresZMod29 {ω : ZMod 29} (hω7 : ω ^ 7 = 1) (hω1 : ω ≠ 1) :
    (ω + ω⁻¹) ^ 2 ∈ ({5, 9, 20} : Finset (ZMod 29)) := by
  have hneg_pow : ((-1 : ZMod 29) ^ 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hω0 : ω ≠ 0 := fun h ↦ by simp [h] at hω7
  let M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) :=
    ⟨mat2 ω 0 0 ω⁻¹, by rw [mat2_det, mul_inv_cancel₀ hω0, zero_mul, sub_zero]⟩
  have hM7 : M ^ 7 = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, mat2_one]
    change mat2 ω 0 0 ω⁻¹ ^ 7 = mat2 1 0 0 1; rw [mat2_diag_pow, inv_pow, hω7, inv_one]
  have hg7 : (M : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ^ 7 = 1 := by
    rw [← QuotientGroup.mk_pow, hM7, QuotientGroup.mk_one]
  have hg1 : (M : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ≠ 1 := by
    intro h
    rw [QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with h1 | hneg
    · exact hω1 (by
        simpa [M] using congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) ↦
          (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 0) h1)
    · have hωneg : ω = -1 := by
        simpa [M] using congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) ↦
          (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 0) hneg
      rw [hωneg] at hω7; exact hneg_pow hω7
  have htr : (M : Matrix (Fin 2) (Fin 2) (ZMod 29)).trace = ω + ω⁻¹ := mat2_trace ω 0 0 ω⁻¹
  simpa [ProjectiveSpecialLinearGroup.traceSquare_mk, htr] using
    traceSquare_mem_of_pow_seven_eq_one hg7 hg1

/-- Trace-square witness at `ω = 7` in `ZMod 29`: `7 ^ 7 = 1`, `7 ≠ 1`, `(7 + 7⁻¹) ^ 2 = 9`. -/
theorem seventhRootTraceSquare_seven :
    (7 : ZMod 29) ^ 7 = 1 ∧ (7 : ZMod 29) ≠ 1 ∧ ((7 : ZMod 29) + (7 : ZMod 29)⁻¹) ^ 2 = 9 := by
  rw [ZMod.inv_eq_of_mul_eq_one 29 7 25 (by decide)]; exact ⟨by decide, by decide, by decide⟩

/-- Trace-square witness at `ω = 16` in `ZMod 29`: `16 ^ 7 = 1`, `16 ≠ 1`,
`(16 + 16⁻¹) ^ 2 = 20`. -/
theorem seventhRootTraceSquare_sixteen :
    (16 : ZMod 29) ^ 7 = 1 ∧ (16 : ZMod 29) ≠ 1 ∧
      ((16 : ZMod 29) + (16 : ZMod 29)⁻¹) ^ 2 = 20 := by
  rw [ZMod.inv_eq_of_mul_eq_one 29 16 20 (by decide)]; exact ⟨by decide, by decide, by decide⟩

/-- Trace-square witness at `ω = 23` in `ZMod 29`: `23 ^ 7 = 1`, `23 ≠ 1`,
`(23 + 23⁻¹) ^ 2 = 5`. -/
theorem seventhRootTraceSquare_twentyThree :
    (23 : ZMod 29) ^ 7 = 1 ∧ (23 : ZMod 29) ≠ 1 ∧
      ((23 : ZMod 29) + (23 : ZMod 29)⁻¹) ^ 2 = 5 := by
  rw [ZMod.inv_eq_of_mul_eq_one 29 23 24 (by decide)]; exact ⟨by decide, by decide, by decide⟩

/-- Explicit order-2 lifts `P_i ∈ SL(2, ZMod 29)` (`P_i ^ 2 = -1`) for the three Macbeath
conjugacy classes (`i : Fin 3`). -/
@[expose]
def psl2ZMod29P : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)
  | 0 => ⟨mat2 8 22 1 21, by rw [mat2_det]; decide⟩
  | 1 => ⟨mat2 7 8 1 22, by rw [mat2_det]; decide⟩
  | 2 => ⟨mat2 28 27 1 1, by rw [mat2_det]; decide⟩

/-- Explicit order-3 lifts `Q_i ∈ SL(2, ZMod 29)` (`Q_i ^ 3 = 1`) for the three Macbeath
conjugacy classes (`i : Fin 3`). -/
@[expose]
def psl2ZMod29Q : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)
  | 0 => ⟨mat2 2 20 4 26, by rw [mat2_det]; decide⟩
  | 1 => ⟨mat2 4 17 9 24, by rw [mat2_det]; decide⟩
  | 2 => ⟨mat2 23 17 5 5, by rw [mat2_det]; decide⟩

private theorem psl2ZMod29P_coe (i : Fin 3) :
    (psl2ZMod29P i : Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      match i with | 0 => mat2 8 22 1 21 | 1 => mat2 7 8 1 22 | 2 => mat2 28 27 1 1 := by
  fin_cases i <;> rfl

private theorem psl2ZMod29Q_coe (i : Fin 3) :
    (psl2ZMod29Q i : Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      match i with | 0 => mat2 2 20 4 26 | 1 => mat2 4 17 9 24 | 2 => mat2 23 17 5 5 := by
  fin_cases i <;> rfl

private theorem mat2_mul_dec {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ZMod 29}
    (h : a₁ * a₂ + b₁ * c₂ = a₃ ∧ a₁ * b₂ + b₁ * d₂ = b₃ ∧
      c₁ * a₂ + d₁ * c₂ = c₃ ∧ c₁ * b₂ + d₁ * d₂ = d₃) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ = mat2 a₃ b₃ c₃ d₃ :=
  mat2_mul_eq h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Each `psl2ZMod29P i` squares to `-1` in `SL(2, ZMod 29)`. -/
@[simp, grind =]
theorem psl2ZMod29P_sq (i : Fin 3) : psl2ZMod29P i ^ 2 = -1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, sq, psl2ZMod29P_coe i,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, mat2_one, mat2_neg]
  fin_cases i <;> exact mat2_mul_dec (by decide)

/-- Each `psl2ZMod29Q i` cubes to `1` in `SL(2, ZMod 29)`. -/
@[simp, grind =]
theorem psl2ZMod29Q_cube (i : Fin 3) : psl2ZMod29Q i ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, pow_succ, sq, psl2ZMod29Q_coe i,
    Matrix.SpecialLinearGroup.coe_one, mat2_one]
  fin_cases i
  · rw [mat2_mul_dec (a₃ := 26) (b₃ := 9) (c₃ := 25) (d₃ := 2) (by decide)]
    exact mat2_mul_dec (by decide)
  · rw [mat2_mul_dec (a₃ := 24) (b₃ := 12) (c₃ := 20) (d₃ := 4) (by decide)]
    exact mat2_mul_dec (by decide)
  · rw [mat2_mul_dec (a₃ := 5) (b₃ := 12) (c₃ := 24) (d₃ := 23) (by decide)]
    exact mat2_mul_dec (by decide)

private theorem psl2ZMod29QP_coe (i : Fin 3) :
    ((psl2ZMod29Q i * psl2ZMod29P i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      match i with | 0 => mat2 7 0 0 25 | 1 => mat2 16 0 0 20 | 2 => mat2 23 0 0 24 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, psl2ZMod29Q_coe i, psl2ZMod29P_coe i]
  fin_cases i <;> exact mat2_mul_dec (by decide)

/-- Each `psl2ZMod29Q i * psl2ZMod29P i` has seventh power `1` in `SL(2, ZMod 29)`. -/
@[simp, grind =]
theorem psl2ZMod29QP_pow_seven (i : Fin 3) : (psl2ZMod29Q i * psl2ZMod29P i) ^ 7 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, psl2ZMod29QP_coe i,
    Matrix.SpecialLinearGroup.coe_one, mat2_one]
  fin_cases i <;> dsimp only <;> rw [mat2_diag_pow] <;> apply mat2_inj <;> decide

private noncomputable def psl2ZMod29W (i : Fin 3) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) :=
  let A := psl2ZMod29P i * psl2ZMod29Q i
  let B := psl2ZMod29P i * (psl2ZMod29Q i)⁻¹
  match i with
  | 0 => A ^ 2 * B ^ 2
  | 1 => A ^ 2 * B ^ 2 * A ^ 3 * (B ^ 2) ^ 2
  | 2 => A ^ 2 * B ^ 2 * A ^ 3 * B ^ 3

private theorem psl2ZMod29W_mem (i : Fin 3) :
    (psl2ZMod29W i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ∈
      Subgroup.closure
        {(psl2ZMod29P i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)),
          (psl2ZMod29Q i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))} := by
  set H := Subgroup.closure
    {(psl2ZMod29P i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)),
      (psl2ZMod29Q i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))}
  have hpH : (psl2ZMod29P i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hqH : (psl2ZMod29Q i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hA : ((psl2ZMod29P i * psl2ZMod29Q i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ∈ H := by
    rw [QuotientGroup.mk_mul]; exact H.mul_mem hpH hqH
  have hB : ((psl2ZMod29P i * (psl2ZMod29Q i)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ∈ H := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; exact H.mul_mem hpH (H.inv_mem hqH)
  fin_cases i <;>
    dsimp only [psl2ZMod29W] <;>
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
  · exact H.mul_mem (H.pow_mem hA 2) (H.pow_mem hB 2)
  · exact H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hA 2) (H.pow_mem hB 2)) (H.pow_mem hA 3))
      (H.pow_mem (H.pow_mem hB 2) 2)
  · exact H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hA 2) (H.pow_mem hB 2)) (H.pow_mem hA 3))
      (H.pow_mem hB 3)

private theorem z29_mul {X Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ZMod 29}
    (hX : (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) = mat2 a₁ b₁ c₁ d₁)
    (hY : (Y : Matrix (Fin 2) (Fin 2) (ZMod 29)) = mat2 a₂ b₂ c₂ d₂)
    (h : a₁ * a₂ + b₁ * c₂ = a₃ ∧ a₁ * b₂ + b₁ * d₂ = b₃ ∧
      c₁ * a₂ + d₁ * c₂ = c₃ ∧ c₁ * b₂ + d₁ * d₂ = d₃) :
    ((X * Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) : Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      mat2 a₃ b₃ c₃ d₃ := by
  rw [Matrix.SpecialLinearGroup.coe_mul, hX, hY, mat2_mul_dec h]

private theorem z29_sq {X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)}
    {a₁ b₁ c₁ d₁ a₃ b₃ c₃ d₃ : ZMod 29}
    (hX : (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) = mat2 a₁ b₁ c₁ d₁)
    (h : a₁ * a₁ + b₁ * c₁ = a₃ ∧ a₁ * b₁ + b₁ * d₁ = b₃ ∧
      c₁ * a₁ + d₁ * c₁ = c₃ ∧ c₁ * b₁ + d₁ * d₁ = d₃) :
    ((X ^ 2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) : Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      mat2 a₃ b₃ c₃ d₃ := by
  rw [Matrix.SpecialLinearGroup.coe_pow, sq, hX, mat2_mul_dec h]

private theorem z29_cube {X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ZMod 29}
    (hX : (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) = mat2 a₁ b₁ c₁ d₁)
    (hX2 : ((X ^ 2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      Matrix (Fin 2) (Fin 2) (ZMod 29)) = mat2 a₂ b₂ c₂ d₂)
    (h : a₂ * a₁ + b₂ * c₁ = a₃ ∧ a₂ * b₁ + b₂ * d₁ = b₃ ∧
      c₂ * a₁ + d₂ * c₁ = c₃ ∧ c₂ * b₁ + d₂ * d₁ = d₃) :
    ((X ^ 3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) : Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      mat2 a₃ b₃ c₃ d₃ := by
  rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, hX2, hX, mat2_mul_dec h]

private theorem z29_inv {X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)} {a b c d : ZMod 29}
    (hX : (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) = mat2 a b c d) :
    ((X⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) : Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      mat2 d (-b) (-c) a := by
  rw [Matrix.SpecialLinearGroup.coe_inv, hX, mat2_adjugate]

private theorem psl2ZMod29W_coe (i : Fin 3) :
    ((psl2ZMod29W i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      Matrix (Fin 2) (Fin 2) (ZMod 29)) =
      match i with | 0 => mat2 17 14 10 10 | 1 => mat2 3 21 2 24 | 2 => mat2 2 22 25 0 := by
  fin_cases i <;> dsimp only [psl2ZMod29W]
  · have hA := z29_mul (psl2ZMod29P_coe 0) (psl2ZMod29Q_coe 0) (a₃ := 17) (b₃ := 7) (c₃ := 28)
      (d₃ := 15) (by decide)
    have hB := z29_mul (psl2ZMod29P_coe 0) (z29_inv (psl2ZMod29Q_coe 0)) (a₃ := 4) (b₃ := 0)
      (c₃ := 0) (d₃ := 22) (by decide)
    exact z29_mul (z29_sq hA (a₃ := 21) (b₃ := 21) (c₃ := 26) (d₃ := 15) (by decide))
      (z29_sq hB (a₃ := 16) (b₃ := 0) (c₃ := 0) (d₃ := 20) (by decide)) (by decide)
  · have hA := z29_mul (psl2ZMod29P_coe 1) (psl2ZMod29Q_coe 1) (a₃ := 13) (b₃ := 21) (c₃ := 28)
      (d₃ := 23) (by decide)
    have hB := z29_mul (psl2ZMod29P_coe 1) (z29_inv (psl2ZMod29Q_coe 1)) (a₃ := 9) (b₃ := 0)
      (c₃ := 0) (d₃ := 13) (by decide)
    have hA2 := z29_sq hA (a₃ := 3) (b₃ := 2) (c₃ := 22) (d₃ := 15) (by decide)
    have hB2 := z29_sq hB (a₃ := 23) (b₃ := 0) (c₃ := 0) (d₃ := 24) (by decide)
    have hA3 := z29_cube hA hA2 (a₃ := 8) (b₃ := 22) (c₃ := 10) (d₃ := 24) (by decide)
    have hB4 := z29_sq hB2 (a₃ := 7) (b₃ := 0) (c₃ := 0) (d₃ := 25) (by decide)
    have h1 := z29_mul hA2 hB2 (a₃ := 11) (b₃ := 19) (c₃ := 13) (d₃ := 12) (by decide)
    exact z29_mul (z29_mul h1 hA3 (a₃ := 17) (b₃ := 2) (c₃ := 21) (d₃ := 23) (by decide))
      hB4 (by decide)
  · have hA := z29_mul (psl2ZMod29P_coe 2) (psl2ZMod29Q_coe 2) (a₃ := 25) (b₃ := 2) (c₃ := 28)
      (d₃ := 22) (by decide)
    have hB := z29_mul (psl2ZMod29P_coe 2) (z29_inv (psl2ZMod29Q_coe 2)) (a₃ := 5) (b₃ := 0)
      (c₃ := 0) (d₃ := 6) (by decide)
    have hA2 := z29_sq hA (a₃ := 14) (b₃ := 7) (c₃ := 11) (d₃ := 18) (by decide)
    have hB2 := z29_sq hB (a₃ := 25) (b₃ := 0) (c₃ := 0) (d₃ := 7) (by decide)
    have hA3 := z29_cube hA hA2 (a₃ := 24) (b₃ := 8) (c₃ := 25) (d₃ := 12) (by decide)
    have hB3 := z29_cube hB hB2 (a₃ := 9) (b₃ := 0) (c₃ := 0) (d₃ := 13) (by decide)
    have h1 := z29_mul hA2 hB2 (a₃ := 2) (b₃ := 20) (c₃ := 14) (d₃ := 10) (by decide)
    exact z29_mul (z29_mul h1 hA3 (a₃ := 26) (b₃ := 24) (c₃ := 6) (d₃ := 0) (by decide))
      hB3 (by decide)

private theorem psl2ZMod29_mk_ne_one_of_offdiag {M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)}
    (h01 : (M : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 1 ≠ 0) :
    (M : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) ≠ 1 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  intro h
  rw [QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
  rcases h with h1 | h1 <;> exact h01 (by
    simpa using congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) ↦
      (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 1) h1)

/-- The three explicit Hurwitz surjections `Δ(2, 3, 7) →* PSL(2, 𝔽₂₉)` corresponding to the three
seventh-root trace-square fibers `9, 20, 5` (associated to `ω = 7, 16, 23` in `ZMod 29`). -/
@[expose]
def psl2ZMod29ClassRep (i : Fin 3) :
    TriangleGroup 2 3 7 →* ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29) :=
  lift (psl2ZMod29P i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))
    (psl2ZMod29Q i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))
    (((psl2ZMod29Q i * psl2ZMod29P i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))⁻¹)
    (by rw [← QuotientGroup.mk_pow, psl2ZMod29P_sq, ProjectiveSpecialLinearGroup.mk_neg,
      QuotientGroup.mk_one])
    (by rw [← QuotientGroup.mk_pow, psl2ZMod29Q_cube, QuotientGroup.mk_one])
    (by rw [inv_pow, ← QuotientGroup.mk_pow, psl2ZMod29QP_pow_seven,
      QuotientGroup.mk_one, inv_one])
    (by rw [mul_assoc, ← QuotientGroup.mk_mul, inv_mul_cancel])

/-- Definitional formula for `TauCeti.TriangleGroup.psl2ZMod29ClassRep`. -/
theorem psl2ZMod29ClassRep_def (i : Fin 3) :
    psl2ZMod29ClassRep i =
      lift (psl2ZMod29P i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))
        (psl2ZMod29Q i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))
        (((psl2ZMod29Q i * psl2ZMod29P i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
          ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))⁻¹)
        (by rw [← QuotientGroup.mk_pow, psl2ZMod29P_sq, ProjectiveSpecialLinearGroup.mk_neg,
          QuotientGroup.mk_one])
        (by rw [← QuotientGroup.mk_pow, psl2ZMod29Q_cube, QuotientGroup.mk_one])
        (by rw [inv_pow, ← QuotientGroup.mk_pow, psl2ZMod29QP_pow_seven,
          QuotientGroup.mk_one, inv_one])
        (by rw [mul_assoc, ← QuotientGroup.mk_mul, inv_mul_cancel]) := rfl

@[simp, grind =] theorem psl2ZMod29ClassRep_x (i : Fin 3) :
    psl2ZMod29ClassRep i (x 2 3 7) =
      (psl2ZMod29P i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) := lift_x ..

@[simp, grind =] theorem psl2ZMod29ClassRep_y (i : Fin 3) :
    psl2ZMod29ClassRep i (y 2 3 7) =
      (psl2ZMod29Q i : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) := lift_y ..

@[simp, grind =] theorem psl2ZMod29ClassRep_z (i : Fin 3) :
    psl2ZMod29ClassRep i (z 2 3 7) =
      (((psl2ZMod29Q i * psl2ZMod29P i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
        ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29))⁻¹) := lift_z ..

/-- Each of the three homomorphisms `psl2ZMod29ClassRep i` (`i : Fin 3`) is surjective onto
`PSL(2, ZMod 29)`. -/
theorem psl2ZMod29ClassRep_surjective (i : Fin 3) :
    Function.Surjective (psl2ZMod29ClassRep i) := by
  have hP01 : (psl2ZMod29P i : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 1 ≠ 0 := by
    rw [psl2ZMod29P_coe i]; fin_cases i <;> decide
  have hQ01 : (psl2ZMod29Q i : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 1 ≠ 0 := by
    rw [psl2ZMod29Q_coe i]; fin_cases i <;> decide
  have hQP00 : ((psl2ZMod29Q i * psl2ZMod29P i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
      Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 0 ≠ 1 ∧
      ((psl2ZMod29Q i * psl2ZMod29P i : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) :
        Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 0 ≠ -1 := by
    rw [psl2ZMod29QP_coe i]; fin_cases i <;> decide
  have hW_tr : (psl2ZMod29W i : Matrix (Fin 2) (Fin 2) (ZMod 29)).trace = 2 ∨
      (psl2ZMod29W i : Matrix (Fin 2) (Fin 2) (ZMod 29)).trace = -2 := by
    rw [psl2ZMod29W_coe i]; fin_cases i
    · right; rw [mat2_trace]; decide
    · right; rw [mat2_trace]; decide
    · left; rw [mat2_trace]; decide
  have hW01 : (psl2ZMod29W i : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 1 ≠ 0 := by
    rw [psl2ZMod29W_coe i]; fin_cases i <;> decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let p : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29) := psl2ZMod29P i
  let q : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29) := psl2ZMod29Q i
  let w : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29) := psl2ZMod29W i
  let H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) := Subgroup.closure {p, q}
  have hp_ord : orderOf p = 2 := orderOf_eq_prime
    (by rw [← QuotientGroup.mk_pow, psl2ZMod29P_sq, ProjectiveSpecialLinearGroup.mk_neg,
      QuotientGroup.mk_one]) (psl2ZMod29_mk_ne_one_of_offdiag hP01)
  have hq_ord : orderOf q = 3 := orderOf_eq_prime
    (by rw [← QuotientGroup.mk_pow, psl2ZMod29Q_cube, QuotientGroup.mk_one])
    (psl2ZMod29_mk_ne_one_of_offdiag hQ01)
  have hqp_ord : orderOf (q * p) = 7 := orderOf_eq_prime
    (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, psl2ZMod29QP_pow_seven,
      QuotientGroup.mk_one]) fun h ↦ by
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
      rcases h with h1 | h1
      · exact hQP00.1 (by
          simpa using congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) ↦
            (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 0) h1)
      · exact hQP00.2 (by
          simpa using congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 29) ↦
            (X : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 0) h1)
  have hw_ord : orderOf w = 29 := orderOf_eq_prime
    (ProjectiveSpecialLinearGroup.mk_pow_char_eq_one_of_trace_eq_pos_or_neg_two 29 _ hW_tr)
    (psl2ZMod29_mk_ne_one_of_offdiag hW01)
  have hpH : p ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hqH : q ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hdvd1218 : 1218 ∣ Nat.card H :=
    (by decide : Nat.Coprime 42 29).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd
        ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
          (by simpa [hp_ord] using H.orderOf_dvd_natCard hpH)
          (by simpa [hq_ord] using H.orderOf_dvd_natCard hqH))
        (by simpa [hqp_ord] using H.orderOf_dvd_natCard (H.mul_mem hqH hpH)))
      (by have hwH : w ∈ H := psl2ZMod29W_mem i; simpa [hw_ord] using H.orderOf_dvd_natCard hwH)
  have hsimp : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) :=
    ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (by rw [Nat.card_zmod]; decide)
  have htop : H = ⊤ := by
    have hcard : Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) = 12180 :=
      natCard_psl2_zmod_29
    have hlag : Nat.card H * H.index = 12180 := by rw [← hcard]; exact Subgroup.card_mul_index H
    obtain ⟨k, hk⟩ := hdvd1218; rw [hk, mul_assoc] at hlag
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlag
    have h10 : k * H.index = 10 := Nat.eq_of_mul_eq_mul_left (by decide) hlag
    have hidx_le : H.index ≤ 10 := by nlinarith
    by_contra hne
    have hdvd_fac := IsSimpleGroup.natCard_dvd_index_factorial_of_ne_top hne
    rw [hcard] at hdvd_fac
    have h29_le : 29 ≤ H.index :=
      (Nat.Prime.dvd_factorial (by decide)).mp (dvd_trans (by decide : 29 ∣ 12180) hdvd_fac)
    omega
  rw [← MonoidHom.range_eq_top, range_eq_closure, psl2ZMod29ClassRep_x, psl2ZMod29ClassRep_y]
  exact htop

/-- Exact `traceSquare` evaluation on the image of `z 2 3 7` under `psl2ZMod29ClassRep i`:
`(9, 20, 5)` in `ZMod 29`. -/
@[grind =]
theorem traceSquare_psl2ZMod29ClassRep_z (i : Fin 3) :
    ProjectiveSpecialLinearGroup.traceSquare (psl2ZMod29ClassRep i (z 2 3 7)) =
      match i with | 0 => 9 | 1 => 20 | 2 => 5 := by
  rw [psl2ZMod29ClassRep_z, ProjectiveSpecialLinearGroup.traceSquare_inv,
    ProjectiveSpecialLinearGroup.traceSquare_mk, psl2ZMod29QP_coe i]
  fin_cases i <;> dsimp only <;> rw [mat2_trace] <;> decide

/-- The images of `z 2 3 7` under the three Macbeath surjections `psl2ZMod29ClassRep` are
pairwise non-conjugate in `PSL(2, ZMod 29)`. -/
theorem not_isConj_psl2ZMod29ClassRep_z {i j : Fin 3} (hij : i ≠ j) :
    ¬ IsConj (psl2ZMod29ClassRep i (z 2 3 7)) (psl2ZMod29ClassRep j (z 2 3 7)) := by
  intro hconj
  have hsq := ProjectiveSpecialLinearGroup.traceSquare_eq_of_isConj hconj
  rw [traceSquare_psl2ZMod29ClassRep_z, traceSquare_psl2ZMod29ClassRep_z] at hsq
  fin_cases i <;> fin_cases j <;> simp at hij <;> exact absurd hsq (by decide)

/-- **Macbeath's second Hurwitz realization**: `PSL(2, 𝔽₂₉)` (`|G| = 12180`, genus `146`) is a
Hurwitz group. -/
instance instIsHurwitzGroupPSL2ZMod29 :
    Group.IsHurwitzGroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)) where
  finite := inferInstance
  nontrivial := by
    refine ⟨1, (psl2ZMod29P 0 : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 29)), ?_⟩
    have h01 : (psl2ZMod29P 0 : Matrix (Fin 2) (Fin 2) (ZMod 29)) 0 1 ≠ 0 := by
      rw [psl2ZMod29P_coe 0]; decide
    exact (psl2ZMod29_mk_ne_one_of_offdiag h01).symm
  exists_surjective := ⟨psl2ZMod29ClassRep 0, psl2ZMod29ClassRep_surjective 0⟩

end ZMod29Realization

end TauCeti.TriangleGroup

end
