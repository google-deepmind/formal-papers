module

public import PaperLib.FieldTheory.FunctionField.GoppaCodeAut

import PaperLib.FieldTheory.FunctionField.WeightedMonomialCurve
import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Wesemeyer's Automorphism Theorem for One-Point Goppa Evaluation Codes

This module formalizes weighted monomial bases at a rational place, Wesemeyer's bijectivity
theorem for the permutation automorphism group of one-point algebraic-geometry Goppa codes
(S. Wesemeyer, *On the automorphism group of various Goppa codes*, IEEE Trans. Inform. Theory 44
(1998), no. 2, 630–643, Theorem 5.12), its group-isomorphism corollary, and positive base-case
and hypothesis-sharpness theorems, all proved unconditionally under standard Lean axioms.

## Main declarations

- `TauCeti.Place.HasWeightedMonomialBasis`, `TauCeti.Place.hasWeightedMonomialBasis_def`,
  `TauCeti.Place.hasWeightedMonomialBasis_iff`, `TauCeti.Place.HasWeightedMonomialBasis.basis`,
  `TauCeti.Place.HasWeightedMonomialBasis.coprime`: predicate asserting that for every `m : ℕ`,
  `{x ^ j * y ^ ℓ | ℓ < A, j * A + ℓ * B ≤ m}` forms a `k`-basis of `L(m P₀)`, its induced
  `Module.Basis`, and coprimality `Nat.Coprime A B` over an exact constant field.
- `TauCeti.Divisor.two_le_of_poles_eq_zsmul_ofPoint_of_genus_pos`,
  `TauCeti.Divisor.pow_mem_riemannRochSpace_zsmul_ofPoint_iff`,
  `TauCeti.Divisor.sSup_pow_mem_riemannRochSpace_eq_div`: arithmetic non-degeneracy (`2 ≤ A` when
  `0 < genus k F`) and identification `sSup {r : ℕ | y ^ r ∈ L(m P₀)} = m / B` under standard
  Lean axioms.
- `TauCeti.Divisor.goppaCodeAutHom_bijective_of_wesemeyer`,
  `TauCeti.Divisor.goppaCodePermutationAutEquivOfWesemeyer`,
  `TauCeti.Divisor.goppaCodePermutationAutEquivOfWesemeyer_symm_apply`: unconditional proof of
  Wesemeyer's bijectivity theorem for `goppaCodeAutHom` and its induced group isomorphism
  `TauCeti.permutationAut (goppaEvalCode hP hG) ≃* autStabilizer (goppaEvalDivisor P) (m • P₀)`
  under standard Lean axioms.
- `TauCeti.Divisor.goppaCodeAutHom_bijective_ratFuncReedSolomon`,
  `TauCeti.Divisor.ratFuncReedSolomonPermutationAutEquiv`,
  `TauCeti.Divisor.not_bijective_goppaCodeAutHom_zero`,
  `TauCeti.Divisor.ratFuncReedSolomon_aut_dichotomy`: genus-0 full-length Reed–Solomon bijectivity
  base case, `m = 0` hypothesis-sharpness counterexample refuting bijectivity when `B ≤ m` is
  dropped, and finite-field `m = 1` vs `m = 0` dichotomy under standard Lean axioms.

## References

* S. Wesemeyer, *On the automorphism group of various Goppa codes*, IEEE Trans. Inform. Theory 44
  (1998), no. 2, 630–643.
* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

universe u v w

open scoped IntermediateField WithZero
open TauCeti.AlgebraicGeometry

/-! ### Weighted monomial bases of one-point Riemann–Roch spaces -/

namespace TauCeti.Place

section WeightedBasis

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- `P₀.HasWeightedMonomialBasis A B x y` states that for every `m : ℕ`, the weighted monomial
family `(x ^ j * y ^ ℓ)` indexed by `{p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m}` is
`k`-linearly independent and spans `riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)`. -/
def HasWeightedMonomialBasis (P₀ : Place k F) (A B : ℕ) (x y : F) : Prop :=
  ∀ m : ℕ,
    LinearIndependent k
      (fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦ x ^ p.val.1 * y ^ p.val.2) ∧
    Submodule.span k
      (Set.range fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦
        x ^ p.val.1 * y ^ p.val.2) =
      riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)

/-- Definitional formula for `TauCeti.Place.HasWeightedMonomialBasis`. -/
theorem hasWeightedMonomialBasis_def (P₀ : Place k F) (A B : ℕ) (x y : F) :
    P₀.HasWeightedMonomialBasis A B x y =
      ∀ m : ℕ,
        LinearIndependent k
          (fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦ x ^ p.val.1 * y ^ p.val.2) ∧
        Submodule.span k
          (Set.range fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦
            x ^ p.val.1 * y ^ p.val.2) =
          riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by rfl

/-- Characterization of `P₀.HasWeightedMonomialBasis A B x y`. -/
@[simp, grind =]
theorem hasWeightedMonomialBasis_iff {P₀ : Place k F} {A B : ℕ} {x y : F} :
    P₀.HasWeightedMonomialBasis A B x y ↔
      ∀ m : ℕ,
        LinearIndependent k
          (fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦ x ^ p.val.1 * y ^ p.val.2) ∧
        Submodule.span k
          (Set.range fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦
            x ^ p.val.1 * y ^ p.val.2) =
          riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := Iff.rfl

/-- Linear independence of the `m`-th weighted monomial family from `HasWeightedMonomialBasis`. -/
theorem HasWeightedMonomialBasis.linearIndependent {P₀ : Place k F} {A B : ℕ} {x y : F}
    (h : P₀.HasWeightedMonomialBasis A B x y) (m : ℕ) :
    LinearIndependent k
      (fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦ x ^ p.val.1 * y ^ p.val.2) :=
  (h m).1

/-- Span identity for `riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)` from
`HasWeightedMonomialBasis`. -/
theorem HasWeightedMonomialBasis.span_eq {P₀ : Place k F} {A B : ℕ} {x y : F}
    (h : P₀.HasWeightedMonomialBasis A B x y) (m : ℕ) :
    Submodule.span k
      (Set.range fun p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} ↦
        x ^ p.val.1 * y ^ p.val.2) =
      riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) :=
  (h m).2

/-- Canonical `k`-basis of `riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)` induced by
`P₀.HasWeightedMonomialBasis A B x y`. -/
noncomputable def HasWeightedMonomialBasis.basis {P₀ : Place k F} {A B : ℕ} {x y : F}
    (h : P₀.HasWeightedMonomialBasis A B x y) (m : ℕ) :
    Module.Basis {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m} k
      ↥(riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) :=
  (Module.Basis.span (h.linearIndependent m)).map (LinearEquiv.ofEq _ _ (h.span_eq m))

/-- Evaluation of `HasWeightedMonomialBasis.basis` at index `p` equals `x ^ p.1.1 * y ^ p.1.2`. -/
@[simp, grind =]
theorem HasWeightedMonomialBasis.coe_basis_apply {P₀ : Place k F} {A B : ℕ} {x y : F}
    (h : P₀.HasWeightedMonomialBasis A B x y) (m : ℕ)
    (p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m}) :
    ((h.basis m p : ↥(riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))) : F) =
      x ^ p.val.1 * y ^ p.val.2 := by
  simp [HasWeightedMonomialBasis.basis]

/-- Over an algebraic function field with exact constant field `k`, a weighted monomial basis at a
rational place `P₀` with `0 < A` forces `Nat.Coprime A B`. -/
theorem HasWeightedMonomialBasis.coprime (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) {A B : ℕ} (hA : 0 < A) {x y : F}
    (hbasis : P₀.HasWeightedMonomialBasis A B x y) :
    Nat.Coprime A B := by
  let I (m : ℕ) := {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m}
  have hfin (m : ℕ) : Finite (I m) := by
    refine Finite.of_injective
      (fun p : I m ↦
        (⟨p.val.1, Nat.lt_succ_of_le
            ((Nat.le_div_iff_mul_le hA).mpr (le_trans (Nat.le_add_right _ _) p.property.2))⟩,
          ⟨p.val.2, p.property.1⟩) :
        I m → Fin (m / A + 1) × Fin A)
      fun p q hpq ↦ Subtype.ext <| Prod.ext
        (congrArg Fin.val (congrArg Prod.fst hpq))
        (congrArg Fin.val (congrArg Prod.snd hpq))
  let d := Nat.gcd A B
  have hd : 0 < d := Nat.gcd_pos_of_pos_left B hA
  let m₀ := 2 * genus k F * d
  have hm₀_ge : 2 * genus k F ≤ m₀ := Nat.le_mul_of_pos_right _ hd
  let _ : Fintype (I m₀) := Fintype.ofFinite (I m₀)
  let _ : Fintype (I (m₀ + 1)) := Fintype.ofFinite (I (m₀ + 1))
  have hdim₀ : (Fintype.card (I m₀) : ℤ) = (m₀ : ℤ) + 1 - genus k F := by
    rw [← Module.finrank_eq_card_basis (hbasis.basis m₀), ← Divisor.dim_def,
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀]; omega),
      Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one]
  have hdim₁ : (Fintype.card (I (m₀ + 1)) : ℤ) = (m₀ : ℤ) + 2 - genus k F := by
    rw [← Module.finrank_eq_card_basis (hbasis.basis (m₀ + 1)), ← Divisor.dim_def,
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀]; omega),
      Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one]
    push_cast; ring
  have hlt : Fintype.card (I m₀) < Fintype.card (I (m₀ + 1)) := by omega
  have hex_eq : ∃ p : I (m₀ + 1), p.val.1 * A + p.val.2 * B = m₀ + 1 := by
    by_contra! hne
    have hinj : Function.Injective (fun p : I (m₀ + 1) ↦
        (⟨p.val, p.property.1, Nat.lt_succ_iff.mp (lt_of_le_of_ne p.property.2 (hne p))⟩ : I m₀)) :=
      fun p q hpq ↦ Subtype.ext (congrArg (fun z : I m₀ ↦ z.val) hpq)
    exact absurd (Fintype.card_le_of_injective _ hinj) (not_le.mpr hlt)
  obtain ⟨p, hp⟩ := hex_eq
  have hdvd_lhs : d ∣ p.val.1 * A + p.val.2 * B :=
    dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) _)
  rw [hp] at hdvd_lhs
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_left d (2 * genus k F))).mp hdvd_lhs)

end WeightedBasis

end TauCeti.Place

/-! ### Arithmetic well-posedness, Wesemeyer's theorem, and witnesses -/

namespace TauCeti.Divisor

section ArithmeticPrelim

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint (hF : IsFunctionField k F)
    {P₀ : Place k F} {z : Fˣ} {N : ℕ} (hN : 0 < N)
    (hz : Divisor.poles hF z = (N : ℤ) • WeilDivisor.ofPoint P₀) :
    P₀.ord (z : F) = -(N : ℤ) ∧ ∀ Q : Place k F, Q ≠ P₀ → 0 ≤ Q.ord (z : F) := by
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · have hc := Divisor.coeff_poles hF z P₀
    rw [hz, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hc
    omega
  · have hc := Divisor.coeff_poles hF z Q
    rw [hz, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero] at hc
    omega

/-- In a function field of positive genus `0 < genus k F`, any unit `x : Fˣ` whose pole divisor at
a rational place `P₀` is `A • P₀` with `0 < A` satisfies `2 ≤ A`. -/
theorem two_le_of_poles_eq_zsmul_ofPoint_of_genus_pos (hF : IsFunctionField k F)
    (hg : 0 < genus k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x : Fˣ} {A : ℕ} (hA : 0 < A)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀) :
    2 ≤ A := by
  by_contra hlt
  have hA1 : A = 1 := by omega
  subst hA1
  have hord := (ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint hF Nat.one_pos hx).1
  have htr : Transcendental k (x : F) :=
    P₀.transcendental_of_ord_ne_zero (by rw [hord]; norm_num)
  have hdeg := Divisor.degree_poles hF x htr
  rw [hx, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one] at hdeg
  have htop : k⟮(x : F)⟯ = ⊤ :=
    IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast hdeg.symm)
  have hg0 := genus_eq_zero_of_adjoin_eq_top htop
  omega

/-- When `Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀` with `0 < B`, the `r`-th power
`(y : F) ^ r` belongs to `riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)` iff `r ≤ m / B`. -/
theorem pow_mem_riemannRochSpace_zsmul_ofPoint_iff (hF : IsFunctionField k F)
    {P₀ : Place k F} {y : Fˣ} {B : ℕ} (hB : 0 < B)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀) (m r : ℕ) :
    (y : F) ^ r ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) ↔ r ≤ m / B := by
  obtain ⟨hordP, hordQ⟩ := ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint hF hB hy
  have hvalP : P₀.valuation ((y : F) ^ r) = WithZero.exp ((r : ℤ) * (B : ℤ)) := by
    rw [map_pow, P₀.valuation_eq_exp_neg_ord y.ne_zero, hordP, neg_neg, ← WithZero.exp_nsmul,
      nsmul_eq_mul]
  rw [mem_riemannRochSpace_iff, Nat.le_div_iff_mul_le hB]
  refine ⟨fun h ↦ ?_, fun hle Q ↦ ?_⟩
  · have hP := h P₀
    rw [hvalP, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
      WithZero.exp_le_exp] at hP
    exact_mod_cast hP
  · rcases eq_or_ne Q P₀ with rfl | hQ
    · rw [hvalP, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        WithZero.exp_le_exp]
      exact_mod_cast hle
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, WithZero.exp_zero,
        map_pow]
      exact pow_le_one₀ zero_le
        (Q.mem_integers_iff.mp (Q.mem_integers_iff_ord_nonneg.mpr (hordQ Q hQ)))

/-- When `Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀` with `0 < B`, the supremum
`sSup {r : ℕ | (y : F) ^ r ∈ L(m P₀)}` equals `m / B`. -/
theorem sSup_pow_mem_riemannRochSpace_eq_div (hF : IsFunctionField k F)
    {P₀ : Place k F} {y : Fˣ} {B : ℕ} (hB : 0 < B)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀) (m : ℕ) :
    sSup {r : ℕ | (y : F) ^ r ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)} =
      m / B := by
  have hset : {r : ℕ | (y : F) ^ r ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)} =
      Set.Iic (m / B) := by
    ext r
    rw [Set.mem_ofPred_eq, Set.mem_Iic, pow_mem_riemannRochSpace_zsmul_ofPoint_iff hF hB hy m r]
  rw [hset, csSup_Iic]

end ArithmeticPrelim

section WesemeyerTheorem

private lemma zsmul_ofPoint_mono_natCast {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P₀ : Place k F) {a b : ℕ} (hab : a ≤ b) :
    (a : ℤ) • WeilDivisor.ofPoint P₀ ≤ (b : ℤ) • WeilDivisor.ofPoint P₀ := by
  intro Q
  change ((a : ℤ) • WeilDivisor.ofPoint P₀).coeff Q ≤
    ((b : ℤ) • WeilDivisor.ofPoint P₀).coeff Q
  simp only [WeilDivisor.coeff_zsmul]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hab)
    (WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P₀) Q)

private lemma monomial_mem_riemannRochSpace {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P₀ : Place k F} {x y : Fˣ} {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    {n j l : ℕ} (hjl : j * A + l * B ≤ n) :
    (x : F) ^ j * (y : F) ^ l ∈ riemannRochSpace ((n : ℤ) • WeilDivisor.ofPoint P₀) := by
  have hx_ord := ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint hF hA hx
  have hy_ord := ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint hF hB hy
  have hx_mem : (x : F) ∈ riemannRochSpace ((A : ℤ) • WeilDivisor.ofPoint P₀) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff x.ne_zero).mpr ⟨le_of_eq hx_ord.1.symm, hx_ord.2⟩
  have hy_mem : (y : F) ∈ riemannRochSpace ((B : ℤ) • WeilDivisor.ofPoint P₀) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff y.ne_zero).mpr ⟨le_of_eq hy_ord.1.symm, hy_ord.2⟩
  have hmul : (x : F) ^ j * (y : F) ^ l ∈ riemannRochSpace
      ((j : ℤ) • ((A : ℤ) • WeilDivisor.ofPoint P₀) +
        (l : ℤ) • ((B : ℤ) • WeilDivisor.ofPoint P₀)) :=
    mul_mem_riemannRochSpace_add
      (pow_mem_riemannRochSpace_zsmul hx_mem j) (pow_mem_riemannRochSpace_zsmul hy_mem l)
  have heq : (j : ℤ) • ((A : ℤ) • WeilDivisor.ofPoint P₀) +
      (l : ℤ) • ((B : ℤ) • WeilDivisor.ofPoint P₀) =
      ((j * A + l * B : ℕ) : ℤ) • WeilDivisor.ofPoint P₀ := by
    rw [smul_smul, smul_smul, ← add_smul]
    push_cast
    rfl
  rw [heq] at hmul
  exact riemannRochSpace_mono (zsmul_ofPoint_mono_natCast P₀ hjl) hmul

private lemma mem_integers_of_poles_eq_zsmul_ofPoint {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {P₀ Q : Place k F} (hQ : Q ≠ P₀)
    {z : Fˣ} {N : ℕ} (hN : 0 < N)
    (hz : Divisor.poles hF z = (N : ℤ) • WeilDivisor.ofPoint P₀) :
    (z : F) ∈ Q.integers :=
  Q.mem_integers_iff_ord_nonneg.mpr
    ((ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint hF hN hz).2 Q hQ)

private noncomputable def wesemeyerEvEquiv {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {m : ℕ} {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι) :
    riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) ≃ₗ[k] goppaEvalCode hP hG :=
  let G : Divisor k F := (m : ℤ) • WeilDivisor.ofPoint P₀
  let hdeg : Divisor.degree G < Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one]
    exact_mod_cast hm_lt
  (LinearEquiv.ofInjective (goppaEvalLinearMap hP hG)
      (goppaEvalLinearMap_injective_of_degree_lt hF hPinj hP hG hdeg)).trans
    (LinearEquiv.ofEq _ _ (goppaEvalCode_def hP hG).symm)

private lemma wesemeyerEvEquiv_apply {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {m : ℕ} {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι)
    (f : riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) :
    (wesemeyerEvEquiv hF hP₀ hPinj hP hG hm_lt f : ι → k) = goppaEvalLinearMap hP hG f :=
  rfl

private noncomputable def wesemeyerInducedAut {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {m : ℕ} {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG)) :
    riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) ≃ₗ[k]
      riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) :=
  let evEquiv := wesemeyerEvEquiv hF hP₀ hPinj hP hG hm_lt
  let gC : goppaEvalCode hP hG ≃ₗ[k] goppaEvalCode hP hG :=
    (g.val : (ι → k) ≃ₗ[k] (ι → k)).ofSubmodules (goppaEvalCode hP hG) (goppaEvalCode hP hG)
      (TauCeti.mem_permutationAut.mp g.property).2
  (evEquiv.trans gC).trans evEquiv.symm

private lemma wesemeyerInducedAut_eval {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {m : ℕ} {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    (f : riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) (i : ι) :
    goppaEvalLinearMap hP hG (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g f)
        ((LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g : Equiv.Perm ι) i) =
      goppaEvalLinearMap hP hG f i := by
  have h1 : goppaEvalLinearMap hP hG
      (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g f) =
      (g : (ι → k) ≃ₗ[k] (ι → k)) (goppaEvalLinearMap hP hG f) := by
    rw [← wesemeyerEvEquiv_apply hF hP₀ hPinj hP hG hm_lt]
    dsimp only [wesemeyerInducedAut]
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
      LinearEquiv.ofSubmodules_apply, wesemeyerEvEquiv_apply]
  rw [h1, LinearCode.permutationAutEquivPerm_apply_fun (goppaEvalCode hP hG) g,
    Equiv.symm_apply_apply]

private lemma wesemeyerInducedAut_one {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {m : ℕ} {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    (h1_mem : (1 : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) :
    wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨1, h1_mem⟩ = ⟨1, h1_mem⟩ := by
  have hdeg : Divisor.degree ((m : ℤ) • WeilDivisor.ofPoint P₀) < Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one]
    exact_mod_cast hm_lt
  apply goppaEvalLinearMap_injective_of_degree_lt hF hPinj hP hG hdeg
  ext j
  set e : Equiv.Perm ι :=
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g : Equiv.Perm ι)
  have hev := wesemeyerInducedAut_eval hF hP₀ hPinj hP hG hm_lt g ⟨1, h1_mem⟩ (e.symm j)
  rw [Equiv.apply_symm_apply] at hev
  rw [hev, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  have hsub₁ : (⟨(1 : F), mem_integers_of_mem_riemannRochSpace (hG (e.symm j)) h1_mem⟩ :
      (P (e.symm j)).integers) = 1 := rfl
  have hsub₂ : (⟨(1 : F), mem_integers_of_mem_riemannRochSpace (hG j) h1_mem⟩ :
      (P j).integers) = 1 := rfl
  rw [hsub₁, hsub₂, map_one, map_one]

private lemma wesemeyerInducedAut_mul_eq {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {m : ℕ} {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_deg : 2 * m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    {f₁ f₂ g₁ g₂ : riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)}
    (heq : (f₁ : F) * (f₂ : F) = (g₁ : F) * (g₂ : F)) :
    let φ := wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
    (φ f₁ : F) * (φ f₂ : F) = (φ g₁ : F) * (φ g₂ : F) := by
  intro φ
  let G : Divisor k F := (m : ℤ) • WeilDivisor.ofPoint P₀
  let G2 : Divisor k F := G + G
  have hG2 : ∀ i, G2.coeff (P i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, hG i, add_zero]
  let diff : F := (φ f₁ : F) * (φ f₂ : F) - (φ g₁ : F) * (φ g₂ : F)
  have hdiff_mem : diff ∈ riemannRochSpace G2 :=
    sub_mem (mul_mem_riemannRochSpace_add (φ f₁).property (φ f₂).property)
      (mul_mem_riemannRochSpace_add (φ g₁).property (φ g₂).property)
  set e : Equiv.Perm ι :=
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g : Equiv.Perm ι)
  have hzero : goppaEvalLinearMap hP hG2 ⟨diff, hdiff_mem⟩ = 0 := by
    ext j
    let i := e.symm j
    have hev (u : riemannRochSpace G) :
        (P j).evalAtRational (hP j)
            ⟨(φ u : F), mem_integers_of_mem_riemannRochSpace (hG j) (φ u).property⟩ =
          (P i).evalAtRational (hP i)
            ⟨(u : F), mem_integers_of_mem_riemannRochSpace (hG i) u.property⟩ := by
      have h := wesemeyerInducedAut_eval hF hP₀ hPinj hP hG (by omega) g u i
      simpa only [i, e, Equiv.apply_symm_apply, goppaEvalLinearMap_apply] using h
    rw [Pi.zero_apply, goppaEvalLinearMap_apply]
    have hsub : (⟨diff, mem_integers_of_mem_riemannRochSpace (hG2 j) hdiff_mem⟩ :
        (P j).integers) =
        ⟨(φ f₁ : F), mem_integers_of_mem_riemannRochSpace (hG j) (φ f₁).property⟩ *
          ⟨(φ f₂ : F), mem_integers_of_mem_riemannRochSpace (hG j) (φ f₂).property⟩ -
        ⟨(φ g₁ : F), mem_integers_of_mem_riemannRochSpace (hG j) (φ g₁).property⟩ *
          ⟨(φ g₂ : F), mem_integers_of_mem_riemannRochSpace (hG j) (φ g₂).property⟩ := rfl
    rw [hsub, map_sub, map_mul, map_mul, hev f₁, hev f₂, hev g₁, hev g₂]
    have hsub' : (⟨(f₁ : F), mem_integers_of_mem_riemannRochSpace (hG i) f₁.property⟩ :
        (P i).integers) *
          ⟨(f₂ : F), mem_integers_of_mem_riemannRochSpace (hG i) f₂.property⟩ -
        ⟨(g₁ : F), mem_integers_of_mem_riemannRochSpace (hG i) g₁.property⟩ *
          ⟨(g₂ : F), mem_integers_of_mem_riemannRochSpace (hG i) g₂.property⟩ = 0 :=
      Subtype.ext (by change (f₁ : F) * (f₂ : F) - (g₁ : F) * (g₂ : F) = 0; rw [heq, sub_self])
    rw [← map_mul, ← map_mul, ← map_sub, hsub', map_zero]
  have hker := (goppaEvalLinearMap_eq_zero_iff hPinj hP hG2 ⟨diff, hdiff_mem⟩).mp hzero
  have hneg : Divisor.degree (G2 - goppaEvalDivisor P) < 0 := by
    rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      hP₀, Nat.cast_one, mul_one, degree_goppaEvalDivisor hP]
    omega
  rw [riemannRochSpace_eq_bot_of_degree_neg hF hneg] at hker
  exact sub_eq_zero.mp hker

private lemma wesemeyerInducedAut_monomial {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ} (hA : 0 < A) (hAB : A < B)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_deg : 2 * m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    {j l : ℕ} (hjl : j * A + l * B ≤ m)
    (hx_mem : (x : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hy_mem : (y : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hxy_mem : (x : F) ^ j * (y : F) ^ l ∈
      riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) :
    let φ := wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
    (φ ⟨(x : F) ^ j * (y : F) ^ l, hxy_mem⟩ : F) =
      (φ ⟨(x : F), hx_mem⟩ : F) ^ j * (φ ⟨(y : F), hy_mem⟩ : F) ^ l := by
  intro φ
  have hB : 0 < B := lt_trans hA hAB
  have h1_mem : (1 : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) :=
    one_mem_riemannRochSpace_iff.mpr (zsmul_nonneg (WeilDivisor.ofPoint_nonneg P₀) (by omega))
  have hφ1 : (φ ⟨1, h1_mem⟩ : F) = 1 :=
    congrArg Subtype.val (wesemeyerInducedAut_one hF hP₀ hPinj hP hG (by omega) g h1_mem)
  have hxpow : ∀ j' : ℕ, j' * A ≤ m →
      ∀ hxj : (x : F) ^ j' ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀),
      (φ ⟨(x : F) ^ j', hxj⟩ : F) = (φ ⟨(x : F), hx_mem⟩ : F) ^ j' := by
    intro j' hj' hxj
    induction j' with
    | zero =>
      have : (⟨(x : F) ^ 0, hxj⟩ : riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) =
          ⟨1, h1_mem⟩ := Subtype.ext (pow_zero _)
      rw [this, hφ1, pow_zero]
    | succ j' ih =>
      have hj'_le : j' * A ≤ m := le_trans (Nat.mul_le_mul_right A (Nat.le_succ j')) hj'
      have hxj' : (x : F) ^ j' ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
        simpa using monomial_mem_riemannRochSpace hF hA hB hx hy (n := m) (j := j') (l := 0)
          (by simpa using hj'_le)
      have hmul := wesemeyerInducedAut_mul_eq hF hP₀ hPinj hP hG hn_deg g
        (f₁ := ⟨(x : F) ^ (j' + 1), hxj⟩) (f₂ := ⟨1, h1_mem⟩)
        (g₁ := ⟨(x : F) ^ j', hxj'⟩) (g₂ := ⟨(x : F), hx_mem⟩)
        (by dsimp; rw [mul_one, pow_succ])
      dsimp only at hmul
      rw [hφ1, mul_one, ih hj'_le hxj'] at hmul
      rw [hmul, pow_succ]
  suffices h : ∀ l' : ℕ, j * A + l' * B ≤ m →
      ∀ hxy' : (x : F) ^ j * (y : F) ^ l' ∈
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀),
      (φ ⟨(x : F) ^ j * (y : F) ^ l', hxy'⟩ : F) =
        (φ ⟨(x : F), hx_mem⟩ : F) ^ j * (φ ⟨(y : F), hy_mem⟩ : F) ^ l' from
    h l hjl hxy_mem
  intro l'
  induction l' with
  | zero =>
    intro hl' hxy'
    have hxj : (x : F) ^ j ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
      simpa using hxy'
    have : (⟨(x : F) ^ j * (y : F) ^ 0, hxy'⟩ :
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) = ⟨(x : F) ^ j, hxj⟩ :=
      Subtype.ext (by simp)
    rw [this, hxpow j (by simpa using hl') hxj, pow_zero, mul_one]
  | succ l' ih =>
    intro hl' hxy'
    have hprev_le : j * A + l' * B ≤ m :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.le_succ l')) _) hl'
    have hprev_mem := monomial_mem_riemannRochSpace hF hA hB hx hy hprev_le
    have hmul := wesemeyerInducedAut_mul_eq hF hP₀ hPinj hP hG hn_deg g
      (f₁ := ⟨(x : F) ^ j * (y : F) ^ (l' + 1), hxy'⟩) (f₂ := ⟨1, h1_mem⟩)
      (g₁ := ⟨(x : F) ^ j * (y : F) ^ l', hprev_mem⟩) (g₂ := ⟨(y : F), hy_mem⟩)
      (by dsimp; rw [mul_one, pow_succ]; ring)
    dsimp only at hmul
    rw [hφ1, mul_one, ih hprev_le hprev_mem] at hmul
    rw [hmul, pow_succ, mul_assoc]

private lemma wesemeyer_ord_lt_zero {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) {z : Fˣ} {N m : ℕ} (hN : 0 < N)
    (hz : Divisor.poles hF z = (N : ℤ) • WeilDivisor.ofPoint P₀)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    (hz_mem : (z : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) :
    let φ := wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g
    let z' : F := (φ ⟨(z : F), hz_mem⟩ : F)
    z' ≠ 0 ∧ P₀.ord z' < 0 ∧ (-P₀.ord z').toNat ≤ m ∧ ∀ Q : Place k F, Q ≠ P₀ → 0 ≤ Q.ord z' := by
  intro φ z'
  have hz'0 : z' ≠ 0 := by
    intro h0
    have hsub : φ ⟨(z : F), hz_mem⟩ = 0 := Subtype.ext h0
    have hz0 : (⟨(z : F), hz_mem⟩ :
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀)) = 0 := by
      apply φ.injective
      rw [hsub, map_zero]
    exact z.ne_zero (congrArg Subtype.val hz0)
  have hQ_nonneg : ∀ Q : Place k F, Q ≠ P₀ → 0 ≤ Q.ord z' := fun Q hQ ↦ by
    have hmem := (mem_riemannRochSpace_zsmul_ofPoint_iff hz'0).mp (φ ⟨(z : F), hz_mem⟩).property
    exact hmem.2 Q hQ
  have hP₀_neg : P₀.ord z' < 0 := by
    by_contra! hnonneg
    have hz'0_mem : z' ∈ riemannRochSpace (0 : Divisor k F) :=
      (mem_riemannRochSpace_iff_neg_le_ord hz'0).mpr fun Q ↦ by
        rcases eq_or_ne Q P₀ with rfl | hQ
        · simp [hnonneg]
        · simp [hQ_nonneg Q hQ]
    rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hF hex, LinearMap.mem_range] at hz'0_mem
    obtain ⟨c, hc⟩ := hz'0_mem
    have h1_mem : (1 : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) :=
      one_mem_riemannRochSpace_iff.mpr (zsmul_nonneg (WeilDivisor.ofPoint_nonneg P₀) (by omega))
    have hφ1 := wesemeyerInducedAut_one hF hP₀ hPinj hP hG hm_lt g h1_mem
    have hφ_eq : φ ⟨(z : F), hz_mem⟩ = φ (c • ⟨1, h1_mem⟩) := by
      rw [map_smul, hφ1]
      exact Subtype.ext (by change z' = c • (1 : F); rw [Algebra.smul_def, mul_one]; exact hc.symm)
    have hz_eq : (z : F) = algebraMap k F c := by
      have := congrArg Subtype.val (φ.injective hφ_eq)
      simpa [Algebra.smul_def] using this
    have hord := (ord_eq_neg_and_nonneg_of_poles_eq_zsmul_ofPoint hF hN hz).1
    rw [hz_eq, Place.ord_algebraMap] at hord
    omega
  have hle_m : (-P₀.ord z').toNat ≤ m := by
    have hmem := ((mem_riemannRochSpace_zsmul_ofPoint_iff hz'0).mp (φ ⟨(z : F), hz_mem⟩).property).1
    omega
  exact ⟨hz'0, hP₀_neg, hle_m, hQ_nonneg⟩

private lemma wesemeyer_le_dx {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P₀ : Place k F} {x y : Fˣ} {A B : ℕ} (hAB : A < B)
    (hbasis : P₀.HasWeightedMonomialBasis A B (x : F) (y : F))
    {x' : F} (hx'0 : x' ≠ 0) (hx'_ord : P₀.ord x' < 0)
    (hx'_other : ∀ Q : Place k F, Q ≠ P₀ → 0 ≤ Q.ord x') :
    A ≤ (-P₀.ord x').toNat := by
  by_contra! hlt
  set dx : ℕ := (-P₀.ord x').toNat
  have hdx_mem : x' ∈ riemannRochSpace ((dx : ℤ) • WeilDivisor.ofPoint P₀) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff hx'0).mpr ⟨by omega, hx'_other⟩
  rw [← hbasis.span_eq dx] at hdx_mem
  have hsub : Submodule.span k (Set.range fun
      p : {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ dx} ↦ (x : F) ^ p.val.1 * (y : F) ^ p.val.2) ≤
      LinearMap.range (Algebra.linearMap k F) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    have hp1 : p.val.1 = 0 := by
      by_contra hne
      have h1 : A ≤ p.val.1 * A := Nat.le_mul_of_pos_left A (Nat.pos_of_ne_zero hne)
      have h2 := p.property.2
      omega
    have hp2 : p.val.2 = 0 := by
      by_contra hne
      have h1 : B ≤ p.val.2 * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hne)
      have h2 := p.property.2
      omega
    dsimp only
    rw [hp1, hp2, pow_zero, pow_zero, mul_one]
    exact ⟨1, by simp⟩
  obtain ⟨c, hc⟩ := hsub hdx_mem
  change algebraMap k F c = x' at hc
  rw [← hc, Place.ord_algebraMap] at hx'_ord
  exact (lt_irrefl 0) hx'_ord

private lemma wesemeyer_dx_bounds {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ} (hA : 0 < A) (hAB : A < B) (hBm : B ≤ m)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_deg : 2 * m < Fintype.card ι)
    (hn_ab : (A : ℚ) * (B : ℚ) * (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    (hx_mem : (x : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hy_mem : (y : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hx'0 : (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g ⟨(x : F), hx_mem⟩ : F) ≠ 0)
    (hx'_ord :
      P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g ⟨(x : F), hx_mem⟩ : F) < 0) :
    let dx := (-P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
      ⟨(x : F), hx_mem⟩ : F)).toNat
    dx < 2 * A ∧ B * dx < Fintype.card ι := by
  intro dx
  set φ := wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
  set x' : F := (φ ⟨(x : F), hx_mem⟩ : F)
  have hB : 0 < B := lt_trans hA hAB
  set α : ℕ := m / A
  have hα_pos : 1 ≤ α := Nat.div_pos (le_trans (le_of_lt hAB) hBm) hA
  have hαA : α * A ≤ m := Nat.div_mul_le_self m A
  have hpow_mem := monomial_mem_riemannRochSpace hF hA hB hx hy (n := m) (j := α) (l := 0)
    (by simpa using hαA)
  have hpow_eq := wesemeyerInducedAut_monomial hF hP₀ hA hAB hx hy hPinj hP hG hn_deg g
    (j := α) (l := 0) (by simpa using hαA) hx_mem hy_mem hpow_mem
  simp only [pow_zero, mul_one] at hpow_mem hpow_eq
  have hx'pow_mem : x' ^ α ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
    rw [← hpow_eq]
    exact (φ ⟨(x : F) ^ α, hpow_mem⟩).property
  have hord_pow : P₀.ord (x' ^ α) = -((α * dx : ℕ) : ℤ) := by
    rw [P₀.ord_pow]
    have hlt_x' : P₀.ord x' < 0 := hx'_ord
    have hdx_ord : P₀.ord x' = -(dx : ℤ) := by
      change P₀.ord x' = -((-P₀.ord x').toNat : ℤ)
      omega
    rw [hdx_ord]
    push_cast
    ring
  have hαdx : α * dx ≤ m := by
    have hle := ((mem_riemannRochSpace_zsmul_ofPoint_iff (pow_ne_zero α hx'0)).mp
      hx'pow_mem).1
    rw [hord_pow] at hle
    omega
  have hdivmod : m = α * A + m % A := by
    simpa only [α, mul_comm] using (Nat.div_add_mod m A).symm
  have hmod_lt : m % A < A := Nat.mod_lt m hA
  have hdx_lt : dx < 2 * A := by
    have hlt_mul : α * dx < α * (2 * A) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hBdx_lt : B * dx < Fintype.card ι := by
    have hmA_nat : m + 1 - A ≤ A * α := by
      have hcomm : α * A = A * α := mul_comm α A
      omega
    have hmA_pos_nat : 1 ≤ m + 1 - A := by omega
    have hq_lhs : (B : ℚ) * (dx : ℚ) * ((m + 1 - A : ℕ) : ℚ) ≤
        (A : ℚ) * (B : ℚ) * (m : ℚ) := by
      have hmA_q : ((m + 1 - A : ℕ) : ℚ) ≤ (A : ℚ) * (α : ℚ) := by exact_mod_cast hmA_nat
      have hαdx_q : (α : ℚ) * (dx : ℚ) ≤ (m : ℚ) := by exact_mod_cast hαdx
      calc (B : ℚ) * (dx : ℚ) * ((m + 1 - A : ℕ) : ℚ)
          ≤ (B : ℚ) * (dx : ℚ) * ((A : ℚ) * (α : ℚ)) := by gcongr
        _ = (A : ℚ) * (B : ℚ) * ((α : ℚ) * (dx : ℚ)) := by ring
        _ ≤ (A : ℚ) * (B : ℚ) * (m : ℚ) := by gcongr
    have hmA_pos_q : (0 : ℚ) < ((m + 1 - A : ℕ) : ℚ) := by exact_mod_cast hmA_pos_nat
    have hsum_q : ((m + 1 - A : ℕ) : ℚ) + ((A - 1 : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast (by omega : m + 1 - A + (A - 1) = m)
    have hrhs_eq : (A : ℚ) * (B : ℚ) *
        (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) * ((m + 1 - A : ℕ) : ℚ) =
        (A : ℚ) * (B : ℚ) * (m : ℚ) := by
      have hne : ((m + 1 - A : ℕ) : ℚ) ≠ 0 := hmA_pos_q.ne'
      field_simp [hne]
      rw [← hsum_q]
    have hq_strict : (B : ℚ) * (dx : ℚ) * ((m + 1 - A : ℕ) : ℚ) <
        (Fintype.card ι : ℚ) * ((m + 1 - A : ℕ) : ℚ) := by
      calc (B : ℚ) * (dx : ℚ) * ((m + 1 - A : ℕ) : ℚ)
          ≤ (A : ℚ) * (B : ℚ) * (m : ℚ) := hq_lhs
        _ = (A : ℚ) * (B : ℚ) *
            (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) * ((m + 1 - A : ℕ) : ℚ) :=
          hrhs_eq.symm
        _ < (Fintype.card ι : ℚ) * ((m + 1 - A : ℕ) : ℚ) := by gcongr
    have hq_final : (B : ℚ) * (dx : ℚ) < (Fintype.card ι : ℚ) :=
      lt_of_mul_lt_mul_right hq_strict hmA_pos_q.le
    exact_mod_cast hq_final
  exact ⟨hdx_lt, hBdx_lt⟩

private lemma wesemeyer_dy_bound {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) (hg : 0 < genus k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ} (hA : 0 < A) (hAB : A < B) (hBm : B ≤ m)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_deg : 2 * m < Fintype.card ι)
    (hn_beta : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    (hx_mem : (x : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hy_mem : (y : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hx'0 : (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g ⟨(x : F), hx_mem⟩ : F) ≠ 0)
    (hx'_ord :
      P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g ⟨(x : F), hx_mem⟩ : F) < 0)
    (hy'0 : (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g ⟨(y : F), hy_mem⟩ : F) ≠ 0)
    (hy'_ord :
      P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g ⟨(y : F), hy_mem⟩ : F) < 0)
    (hAdx : A ≤ (-P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
      ⟨(x : F), hx_mem⟩ : F)).toNat) :
    A * (-P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
      ⟨(y : F), hy_mem⟩ : F)).toNat < Fintype.card ι := by
  set φ := wesemeyerInducedAut hF hP₀ hPinj hP hG (by omega) g
  set x' : F := (φ ⟨(x : F), hx_mem⟩ : F)
  set y' : F := (φ ⟨(y : F), hy_mem⟩ : F)
  set dx : ℕ := (-P₀.ord x').toNat
  set dy : ℕ := (-P₀.ord y').toNat
  have hB : 0 < B := lt_trans hA hAB
  have hA2 : 2 ≤ A := two_le_of_poles_eq_zsmul_ofPoint_of_genus_pos hF hg hP₀ hA hx
  set β : ℕ := min (A - 1) (m / B)
  have hβ_pos : 1 ≤ β := le_min (by omega) (Nat.div_pos hBm hB)
  have hβB : β * B ≤ m := (Nat.le_div_iff_mul_le hB).mp (min_le_right _ _)
  set j₀ : ℕ := (m - β * B) / A
  have hj₀A : j₀ * A ≤ m - β * B := Nat.div_mul_le_self (m - β * B) A
  have hj₀_le : j₀ * A + β * B ≤ m := by omega
  have hmon_mem := monomial_mem_riemannRochSpace hF hA hB hx hy hj₀_le
  have hmon_eq := wesemeyerInducedAut_monomial hF hP₀ hA hAB hx hy hPinj hP hG hn_deg g
    hj₀_le hx_mem hy_mem hmon_mem
  have hx'y'_mem : x' ^ j₀ * y' ^ β ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
    rw [← hmon_eq]
    exact (φ ⟨(x : F) ^ j₀ * (y : F) ^ β, hmon_mem⟩).property
  have hx'y'_ne : x' ^ j₀ * y' ^ β ≠ 0 :=
    mul_ne_zero (pow_ne_zero j₀ hx'0) (pow_ne_zero β hy'0)
  have hord_mon : P₀.ord (x' ^ j₀ * y' ^ β) = -((j₀ * dx + β * dy : ℕ) : ℤ) := by
    rw [P₀.ord_mul (pow_ne_zero j₀ hx'0) (pow_ne_zero β hy'0), P₀.ord_pow, P₀.ord_pow]
    have hlt_x' : P₀.ord x' < 0 := hx'_ord
    have hlt_y' : P₀.ord y' < 0 := hy'_ord
    have hdx_ord : P₀.ord x' = -(dx : ℤ) := by dsimp only [dx]; omega
    have hdy_ord : P₀.ord y' = -(dy : ℤ) := by dsimp only [dy]; omega
    rw [hdx_ord, hdy_ord]
    push_cast
    ring
  have hsum_le : j₀ * dx + β * dy ≤ m := by
    have hle := ((mem_riemannRochSpace_zsmul_ofPoint_iff hx'y'_ne).mp hx'y'_mem).1
    rw [hord_mon] at hle
    omega
  have hdivmod : m - β * B = j₀ * A + (m - β * B) % A := by
    simpa only [j₀, mul_comm] using (Nat.div_add_mod (m - β * B) A).symm
  have hmod_lt : (m - β * B) % A < A := Nat.mod_lt (m - β * B) hA
  have hj₀_mul : j₀ * A ≤ j₀ * dx := Nat.mul_le_mul_left j₀ hAdx
  have hβdy : β * dy ≤ β * B + (A - 1) := by omega
  have hβ_pos_q : (0 : ℚ) < (β : ℚ) := by exact_mod_cast hβ_pos
  have hq_lhs : (A : ℚ) * (dy : ℚ) * (β : ℚ) ≤
      (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / (β : ℚ)) * (β : ℚ) := by
    have hβdy_q : (β : ℚ) * (dy : ℚ) ≤ (β : ℚ) * (B : ℚ) + ((A - 1 : ℕ) : ℚ) := by
      exact_mod_cast hβdy
    have hβ_ne : (β : ℚ) ≠ 0 := hβ_pos_q.ne'
    calc (A : ℚ) * (dy : ℚ) * (β : ℚ)
        = (A : ℚ) * ((β : ℚ) * (dy : ℚ)) := by ring
      _ ≤ (A : ℚ) * ((β : ℚ) * (B : ℚ) + ((A - 1 : ℕ) : ℚ)) := by gcongr
      _ = (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / (β : ℚ)) * (β : ℚ) := by
        field_simp [hβ_ne]
  have hq_strict : (A : ℚ) * (dy : ℚ) * (β : ℚ) < (Fintype.card ι : ℚ) * (β : ℚ) :=
    lt_of_le_of_lt hq_lhs (by gcongr)
  exact_mod_cast lt_of_mul_lt_mul_right hq_strict hβ_pos_q.le

private lemma aeval_bivariate_sub_sum {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (A : ℕ) (c : ι → k) (j l : ι → ℕ) (u v : F) :
    Polynomial.aeval v
        ((Polynomial.X ^ A - ∑ p : ι,
          Polynomial.C (Polynomial.C (c p) * Polynomial.X ^ j p) * Polynomial.X ^ l p).map
          (Polynomial.aeval u).toRingHom) =
      v ^ A - ∑ p : ι, algebraMap k F (c p) * u ^ j p * v ^ l p := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma coe_sum_integers {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (s : Finset ι) (f : ι → Q.integers) :
    ((∑ i ∈ s, f i : Q.integers) : F) = ∑ i ∈ s, (f i : F) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma coe_pow_integers {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (a : Q.integers) (n : ℕ) : ((a ^ n : Q.integers) : F) = (a : F) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

private lemma wesemeyer_exists_algEquiv {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) {x y : Fˣ} {A B m : ℕ}
    (hA : 0 < A) (hAB : A < B)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    (hbasis : P₀.HasWeightedMonomialBasis A B (x : F) (y : F))
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ P₀)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hm_lt : m < Fintype.card ι)
    (g : TauCeti.permutationAut (goppaEvalCode hP hG))
    (hx_mem : (x : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hy_mem : (y : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hx'_ord :
      P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(x : F), hx_mem⟩ : F) < 0)
    (hx'_other : ∀ Q : Place k F, Q ≠ P₀ →
      0 ≤ Q.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(x : F), hx_mem⟩ : F))
    (hy'0 : (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(y : F), hy_mem⟩ : F) ≠ 0)
    (hy'_ord :
      P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(y : F), hy_mem⟩ : F) < 0)
    (hy'_other : ∀ Q : Place k F, Q ≠ P₀ →
      0 ≤ Q.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(y : F), hy_mem⟩ : F))
    (hdx_lt : (-P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g
      ⟨(x : F), hx_mem⟩ : F)).toNat < 2 * A)
    (hBdx : B * (-P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g
      ⟨(x : F), hx_mem⟩ : F)).toNat < Fintype.card ι)
    (hAdy : A * (-P₀.ord (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g
      ⟨(y : F), hy_mem⟩ : F)).toNat < Fintype.card ι) :
    ∃ σ : F ≃ₐ[k] F,
      σ (x : F) = (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(x : F), hx_mem⟩ : F) ∧
      σ (y : F) = (wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g ⟨(y : F), hy_mem⟩ : F) ∧
      σ • P₀ = P₀ := by
  classical
  set φ := wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g
  set x' : F := (φ ⟨(x : F), hx_mem⟩ : F)
  set y' : F := (φ ⟨(y : F), hy_mem⟩ : F)
  set dx : ℕ := (-P₀.ord x').toNat
  set dy : ℕ := (-P₀.ord y').toNat
  have hB : 0 < B := lt_trans hA hAB
  let I_AB := {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ A * B}
  have hfin_I : Finite I_AB := by
    refine Finite.of_injective
      (fun p : I_AB ↦
        (⟨p.val.1, Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right
            (by rw [mul_comm B A]; exact le_trans (Nat.le_add_right _ _) p.property.2) hA)⟩,
          ⟨p.val.2, p.property.1⟩) : I_AB → Fin (B + 1) × Fin A)
      fun p q hpq ↦ Subtype.ext <| Prod.ext
        (congrArg Fin.val (congrArg Prod.fst hpq))
        (congrArg Fin.val (congrArg Prod.snd hpq))
  let _ : Fintype I_AB := Fintype.ofFinite I_AB
  have hyA : (y : F) ^ A ∈ riemannRochSpace (((A * B : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
    simpa using monomial_mem_riemannRochSpace hF hA hB hx hy (n := A * B) (j := 0) (l := A)
      (by simp)
  let b := hbasis.basis (A * B)
  let c : I_AB → k := fun p ↦ b.repr ⟨(y : F) ^ A, hyA⟩ p
  have hyA_eq : (y : F) ^ A =
    ∑ p : I_AB, algebraMap k F (c p) * (x : F) ^ p.val.1 * (y : F) ^ p.val.2 := by
    have hsum := congrArg Subtype.val (b.sum_repr ⟨(y : F) ^ A, hyA⟩)
    rw [Submodule.coe_sum] at hsum
    dsimp only at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [SetLike.val_smul, Algebra.smul_def, mul_assoc]
    dsimp only [b]
    rw [hbasis.coe_basis_apply]
  let Q_poly : Polynomial (Polynomial k) :=
    ∑ p : I_AB, Polynomial.C (Polynomial.C (c p) * Polynomial.X ^ p.val.1) * Polynomial.X ^ p.val.2
  let P_poly : Polynomial (Polynomial k) := Polynomial.X ^ A - Q_poly
  have hQ_deg : Q_poly.degree < (A : WithBot ℕ) := by
    dsimp only [Q_poly]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
    rw [Finset.sup_lt_iff]
    · intro p _
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_lt.mpr p.property.1)
    · exact WithBot.bot_lt_coe A
  have hPmon : P_poly.Monic := Polynomial.monic_X_pow_sub hQ_deg
  have hQ_natDeg : Q_poly.natDegree < A := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := A - 1)
      (fun p : I_AB ↦ Polynomial.C (Polynomial.C (c p) * Polynomial.X ^ p.val.1) *
        Polynomial.X ^ p.val.2)
      fun p _ ↦ ?_) (by omega)
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_pred_of_lt p.property.1)
  have hPdeg : P_poly.natDegree = A := by
    have hlt : Q_poly.natDegree < (Polynomial.X ^ A : Polynomial (Polynomial k)).natDegree := by
      rw [Polynomial.natDegree_X_pow]; exact hQ_natDeg
    dsimp only [P_poly]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hPxy : Polynomial.aeval (y : F) (P_poly.map (Polynomial.aeval (x : F)).toRingHom) = 0 := by
    rw [aeval_bivariate_sub_sum, hyA_eq, sub_self]
  let z : F := Polynomial.aeval y' (P_poly.map (Polynomial.aeval x').toRingHom)
  have hz_eq : z = y' ^ A - ∑ p : I_AB, algebraMap k F (c p) * x' ^ p.val.1 * y' ^ p.val.2 :=
    aeval_bivariate_sub_sum A c (fun p ↦ p.val.1) (fun p ↦ p.val.2) x' y'
  let N : ℕ := Fintype.card ι - 1
  have hcard_pos : 1 ≤ Fintype.card ι := Nat.one_le_of_lt hAdy
  have hN_add : N + 1 = Fintype.card ι := Nat.sub_add_cancel hcard_pos
  have hx'0 : x' ≠ 0 := fun h0 ↦ by
    rw [h0, Place.ord_zero] at hx'_ord
    exact (lt_irrefl 0) hx'_ord
  have hlt_x' : P₀.ord x' < 0 := hx'_ord
  have hlt_y' : P₀.ord y' < 0 := hy'_ord
  have hdx_ord : P₀.ord x' = -(dx : ℤ) := by dsimp only [dx]; omega
  have hdy_ord : P₀.ord y' = -(dy : ℤ) := by dsimp only [dy]; omega
  have hx'dx : x' ∈ riemannRochSpace ((dx : ℤ) • WeilDivisor.ofPoint P₀) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff hx'0).mpr ⟨by omega, hx'_other⟩
  have hy'dy : y' ∈ riemannRochSpace ((dy : ℤ) • WeilDivisor.ofPoint P₀) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff hy'0).mpr ⟨by omega, hy'_other⟩
  have hz_mem : z ∈ riemannRochSpace ((N : ℤ) • WeilDivisor.ofPoint P₀) := by
    rw [hz_eq]
    refine sub_mem ?_ (Submodule.sum_mem _ fun p _ ↦ ?_)
    · have hy'A : y' ^ A ∈ riemannRochSpace (((A * dy : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
        have h := pow_mem_riemannRochSpace_zsmul hy'dy A
        rwa [smul_smul, show (A : ℤ) * (dy : ℤ) = ((A * dy : ℕ) : ℤ) by push_cast; rfl] at h
      exact riemannRochSpace_mono (zsmul_ofPoint_mono_natCast P₀ (by omega : A * dy ≤ N)) hy'A
    · have hprod : x' ^ p.val.1 * y' ^ p.val.2 ∈
          riemannRochSpace (((p.val.1 * dx + p.val.2 * dy : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
        have h := mul_mem_riemannRochSpace_add
          (pow_mem_riemannRochSpace_zsmul hx'dx p.val.1)
          (pow_mem_riemannRochSpace_zsmul hy'dy p.val.2)
        rwa [smul_smul, smul_smul, ← add_smul,
          show (p.val.1 : ℤ) * (dx : ℤ) + (p.val.2 : ℤ) * (dy : ℤ) =
            ((p.val.1 * dx + p.val.2 * dy : ℕ) : ℤ) by push_cast; rfl] at h
      have hterm : algebraMap k F (c p) * x' ^ p.val.1 * y' ^ p.val.2 ∈
          riemannRochSpace (((p.val.1 * dx + p.val.2 * dy : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
        rw [mul_assoc, ← Algebra.smul_def]
        exact Submodule.smul_mem _ (c p) hprod
      have hle_N : p.val.1 * dx + p.val.2 * dy ≤ N := by
        have hmul_le : (A * B) * (p.val.1 * dx + p.val.2 * dy) ≤ (A * B) * N := by
          calc (A * B) * (p.val.1 * dx + p.val.2 * dy)
              = (p.val.1 * A) * (B * dx) + (p.val.2 * B) * (A * dy) := by ring
            _ ≤ (p.val.1 * A) * N + (p.val.2 * B) * N := by
                have hBdx_le : B * dx ≤ N := by omega
                have hAdy_le : A * dy ≤ N := by omega
                exact Nat.add_le_add (Nat.mul_le_mul_left _ hBdx_le)
                  (Nat.mul_le_mul_left _ hAdy_le)
            _ = (p.val.1 * A + p.val.2 * B) * N := by ring
            _ ≤ (A * B) * N := Nat.mul_le_mul_right N p.property.2
        exact Nat.le_of_mul_le_mul_left hmul_le (Nat.mul_pos hA hB)
      exact riemannRochSpace_mono (zsmul_ofPoint_mono_natCast P₀ hle_N) hterm
  let GN : Divisor k F := (N : ℤ) • WeilDivisor.ofPoint P₀
  have hGN : ∀ i, GN.coeff (P i) = 0 := fun i ↦ by
    simp [GN, WeilDivisor.coeff_ofPoint_of_ne (hPne i)]
  set e : Equiv.Perm ι :=
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g : Equiv.Perm ι)
  have hz_eval : goppaEvalLinearMap hP hGN ⟨z, hz_mem⟩ = 0 := by
    ext r
    let i := e.symm r
    rw [Pi.zero_apply, goppaEvalLinearMap_apply]
    have hx'_Q : x' ∈ (P r).integers := mem_integers_of_mem_riemannRochSpace (hG r)
      (φ ⟨(x : F), hx_mem⟩).property
    have hy'_Q : y' ∈ (P r).integers := mem_integers_of_mem_riemannRochSpace (hG r)
      (φ ⟨(y : F), hy_mem⟩).property
    have hx_P : (x : F) ∈ (P i).integers := mem_integers_of_mem_riemannRochSpace (hG i) hx_mem
    have hy_P : (y : F) ∈ (P i).integers := mem_integers_of_mem_riemannRochSpace (hG i) hy_mem
    have hev_x : (P r).evalAtRational (hP r) ⟨x', hx'_Q⟩ =
        (P i).evalAtRational (hP i) ⟨(x : F), hx_P⟩ := by
      have h := wesemeyerInducedAut_eval hF hP₀ hPinj hP hG hm_lt g ⟨(x : F), hx_mem⟩ i
      simpa only [i, e, Equiv.apply_symm_apply, goppaEvalLinearMap_apply] using h
    have hev_y : (P r).evalAtRational (hP r) ⟨y', hy'_Q⟩ =
        (P i).evalAtRational (hP i) ⟨(y : F), hy_P⟩ := by
      have h := wesemeyerInducedAut_eval hF hP₀ hPinj hP hG hm_lt g ⟨(y : F), hy_mem⟩ i
      simpa only [i, e, Equiv.apply_symm_apply, goppaEvalLinearMap_apply] using h
    let zQ : (P r).integers := ⟨y', hy'_Q⟩ ^ A -
      ∑ p : I_AB, algebraMap k (P r).integers (c p) * ⟨x', hx'_Q⟩ ^ p.val.1 * ⟨y', hy'_Q⟩ ^ p.val.2
    have hzQ_eq : (⟨z, mem_integers_of_mem_riemannRochSpace (hGN r) hz_mem⟩ : (P r).integers) =
        zQ := Subtype.ext <| by
      change z = (zQ : F)
      dsimp only [zQ]
      rw [AddSubgroupClass.coe_sub, coe_sum_integers (P r), coe_pow_integers]
      have hsum_eq : (∑ p : I_AB,
          ((algebraMap k (P r).integers (c p) * ⟨x', hx'_Q⟩ ^ p.val.1 * ⟨y', hy'_Q⟩ ^ p.val.2 :
            (P r).integers) : F)) =
          ∑ p : I_AB, algebraMap k F (c p) * x' ^ p.val.1 * y' ^ p.val.2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change ((algebraMap k (P r).integers (c p) : (P r).integers) : F) *
            ((⟨x', hx'_Q⟩ ^ p.val.1 : (P r).integers) : F) *
            ((⟨y', hy'_Q⟩ ^ p.val.2 : (P r).integers) : F) = _
        rw [Place.coe_algebraMap_constants, coe_pow_integers, coe_pow_integers]
      rw [hsum_eq]
      exact hz_eq
    let zP : (P i).integers := ⟨(y : F), hy_P⟩ ^ A -
      ∑ p : I_AB, algebraMap k (P i).integers (c p) * ⟨(x : F), hx_P⟩ ^ p.val.1 * ⟨(y : F),
        hy_P⟩ ^ p.val.2
    have hzP_eq : zP = 0 := Subtype.ext <| by
      change (zP : F) = 0
      dsimp only [zP]
      rw [AddSubgroupClass.coe_sub, coe_sum_integers (P i), coe_pow_integers]
      have hsum_eq : (∑ p : I_AB,
          ((algebraMap k (P i).integers (c p) * ⟨(x : F), hx_P⟩ ^ p.val.1 *
            ⟨(y : F), hy_P⟩ ^ p.val.2 : (P i).integers) : F)) =
          ∑ p : I_AB, algebraMap k F (c p) * (x : F) ^ p.val.1 * (y : F) ^ p.val.2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change ((algebraMap k (P i).integers (c p) : (P i).integers) : F) *
            ((⟨(x : F), hx_P⟩ ^ p.val.1 : (P i).integers) : F) *
            ((⟨(y : F), hy_P⟩ ^ p.val.2 : (P i).integers) : F) = _
        rw [Place.coe_algebraMap_constants, coe_pow_integers, coe_pow_integers]
      rw [hsum_eq, ← hyA_eq, sub_self]
    rw [hzQ_eq]
    simp only [zQ, map_sub, map_pow, map_sum, map_mul, Place.evalAtRational_algebraMap,
      hev_x, hev_y]
    calc ((P i).evalAtRational (hP i) ⟨(y : F), hy_P⟩) ^ A -
          ∑ p : I_AB, c p * ((P i).evalAtRational (hP i) ⟨(x : F), hx_P⟩) ^ p.val.1 *
            ((P i).evalAtRational (hP i) ⟨(y : F), hy_P⟩) ^ p.val.2
        = (P i).evalAtRational (hP i) zP := by
          simp only [zP, map_sub, map_pow, map_sum, map_mul, Place.evalAtRational_algebraMap]
      _ = (P i).evalAtRational (hP i) 0 := by rw [hzP_eq]
      _ = 0 := map_zero _
  have hz_ker := (goppaEvalLinearMap_eq_zero_iff hPinj hP hGN ⟨z, hz_mem⟩).mp hz_eval
  have hneg : Divisor.degree (GN - goppaEvalDivisor P) < 0 := by
    rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀,
      Nat.cast_one, mul_one, degree_goppaEvalDivisor hP]
    omega
  rw [riemannRochSpace_eq_bot_of_degree_neg hF hneg] at hz_ker
  have hz0 : z = 0 := hz_ker
  exact PaperLib.FunctionField.exists_algEquiv_of_bivariate_poly_eq_zero hF hP₀ hA
    (hbasis.coprime hF hex hP₀ hA) hx hy hPmon hPdeg hPxy
    (φ ⟨(x : F), hx_mem⟩).property hx'_ord hdx_lt hz0

/-- **Wesemeyer's Automorphism Theorem for One-Point Goppa Codes**
(S. Wesemeyer, *On the automorphism group of various Goppa codes*, IEEE Trans. Inform. Theory 44
(1998), no. 2, 630–643, Theorem 5.12):
Let `F / k` be a non-rational (`0 < genus k F`) algebraic function field over a finite exact
constant field `k`, let `P₀` be a rational place, and let `x, y : Fˣ` have pole divisors
`(x)_∞ = A • P₀` and `(y)_∞ = B • P₀` (`0 < A < B ≤ m`) such that `(x ^ j * y ^ ℓ)` forms a
weighted monomial `k`-basis of `L(m' P₀)` for every `m' : ℕ`. For any injective family
`P : ι → Place k F` of `n = Fintype.card ι` rational places outside `{P₀}`, if
`n > max {2g + 2, 2m, A * (B + (A - 1) / β), A * B * (1 + (A - 1) / (m - A + 1))}` where
`β = min (A - 1) (m / B)`, the canonical homomorphism `goppaCodeAutHom` from
`autStabilizer (goppaEvalDivisor P) (m • P₀)` to `TauCeti.permutationAut (goppaEvalCode hP hG)`
is bijective. -/
@[nolint unusedArguments]
theorem goppaCodeAutHom_bijective_of_wesemeyer
    {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Finite k] [Field F] [Algebra k F] [Fintype ι]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ}
    (hA : 0 < A) (hAB : A < B) (hBm : B ≤ m)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    (hbasis : P₀.HasWeightedMonomialBasis A B (x : F) (y : F))
    {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ P₀)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_genus : 2 * genus k F + 2 < Fintype.card ι)
    (hn_deg : 2 * m < Fintype.card ι)
    (hn_beta : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (hn_ab : (A : ℚ) * (B : ℚ) *
        (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ)) :
    Function.Bijective (goppaCodeAutHom hPinj hP hG) := by
  refine ⟨goppaCodeAutHom_injective hF hex hPinj hP hG hn_genus, fun g ↦ ?_⟩
  have hB : 0 < B := lt_trans hA hAB
  have hm_lt : m < Fintype.card ι := by omega
  have hx_mem : (x : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
    simpa using monomial_mem_riemannRochSpace hF hA hB hx hy (n := m) (j := 1) (l := 0) (by omega)
  have hy_mem : (y : F) ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
    simpa using monomial_mem_riemannRochSpace hF hA hB hx hy (n := m) (j := 0) (l := 1) (by omega)
  obtain ⟨hx'0, hx'_ord, _, hx'_other⟩ :=
    wesemeyer_ord_lt_zero hF hex hP₀ hA hx hPinj hP hG hm_lt g hx_mem
  obtain ⟨hy'0, hy'_ord, _, hy'_other⟩ :=
    wesemeyer_ord_lt_zero hF hex hP₀ hB hy hPinj hP hG hm_lt g hy_mem
  have hAdx := wesemeyer_le_dx hAB hbasis hx'0 hx'_ord hx'_other
  obtain ⟨hdx_lt, hBdx⟩ :=
    wesemeyer_dx_bounds hF hP₀ hA hAB hBm hx hy hPinj hP hG hn_deg hn_ab g hx_mem hy_mem
      hx'0 hx'_ord
  have hAdy :=
    wesemeyer_dy_bound hF hg hP₀ hA hAB hBm hx hy hPinj hP hG hn_deg hn_beta g hx_mem hy_mem
      hx'0 hx'_ord hy'0 hy'_ord hAdx
  obtain ⟨σ, hσ_x, hσ_y, hσ_P₀⟩ :=
    wesemeyer_exists_algEquiv hF hex hP₀ hA hAB hx hy hbasis hPinj hP hPne hG hm_lt g
      hx_mem hy_mem hx'_ord hx'_other hy'0 hy'_ord hy'_other hdx_lt hBdx hAdy
  set φ := wesemeyerInducedAut hF hP₀ hPinj hP hG hm_lt g
  set e : Equiv.Perm ι :=
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g : Equiv.Perm ι)
  have hσ_apply (i : ι) : σ • P i = P (e i) := by
    let Q₁ : Place k F := P i
    let Q₂ : Place k F := σ⁻¹ • P (e i)
    have hQ₁ : Q₁.degree = 1 := hP i
    have hQ₂ : Q₂.degree = 1 := by rw [Place.degree_smul]; exact hP (e i)
    have hQ₁ne : Q₁ ≠ P₀ := hPne i
    have hQ₂ne : Q₂ ≠ P₀ := fun h0 ↦ hPne (e i) <| by
      calc P (e i) = σ • Q₂ := (smul_inv_smul σ (P (e i))).symm
        _ = σ • P₀ := by rw [h0]
        _ = P₀ := hσ_P₀
    have hxQ₁ : (x : F) ∈ Q₁.integers := mem_integers_of_poles_eq_zsmul_ofPoint hF hQ₁ne hA hx
    have hyQ₁ : (y : F) ∈ Q₁.integers := mem_integers_of_poles_eq_zsmul_ofPoint hF hQ₁ne hB hy
    have hxQ₂ : (x : F) ∈ Q₂.integers := mem_integers_of_poles_eq_zsmul_ofPoint hF hQ₂ne hA hx
    have hyQ₂ : (y : F) ∈ Q₂.integers := mem_integers_of_poles_eq_zsmul_ofPoint hF hQ₂ne hB hy
    have hσQ₂ : σ • Q₂ = P (e i) := smul_inv_smul σ (P (e i))
    have hx_ev : Q₁.evalAtRational hQ₁ ⟨(x : F), hxQ₁⟩ =
        Q₂.evalAtRational hQ₂ ⟨(x : F), hxQ₂⟩ := by
      have hφx_int : (φ ⟨(x : F), hx_mem⟩ : F) ∈ (P (e i)).integers :=
        mem_integers_of_mem_riemannRochSpace (hG (e i)) (φ ⟨(x : F), hx_mem⟩).property
      have hσx_int : σ (x : F) ∈ (σ • Q₂).integers := by rw [hσQ₂, hσ_x]; exact hφx_int
      have hσx_int' : σ (x : F) ∈ (P (e i)).integers := by rw [hσ_x]; exact hφx_int
      have h1 := Place.evalAtRational_smul σ hQ₂ (by rw [hσQ₂]; exact hP (e i)) hxQ₂ hσx_int
      have h2 := Place.evalAtRational_congr hσQ₂ (by rw [hσQ₂]; exact hP (e i)) (hP (e i))
        hσx_int hσx_int'
      have h3 := wesemeyerInducedAut_eval hF hP₀ hPinj hP hG hm_lt g ⟨(x : F), hx_mem⟩ i
      simp only [goppaEvalLinearMap_apply] at h3
      have h4 : (P (e i)).evalAtRational (hP (e i)) ⟨σ (x : F), hσx_int'⟩ =
          (P (e i)).evalAtRational (hP (e i)) ⟨(φ ⟨(x : F), hx_mem⟩ : F), hφx_int⟩ :=
        congrArg ((P (e i)).evalAtRational (hP (e i))) (Subtype.ext hσ_x)
      calc Q₁.evalAtRational hQ₁ ⟨(x : F), hxQ₁⟩
          = (P (e i)).evalAtRational (hP (e i)) ⟨(φ ⟨(x : F), hx_mem⟩ : F), hφx_int⟩ := h3.symm
        _ = (P (e i)).evalAtRational (hP (e i)) ⟨σ (x : F), hσx_int'⟩ := h4.symm
        _ = (σ • Q₂).evalAtRational (by rw [hσQ₂]; exact hP (e i)) ⟨σ (x : F), hσx_int⟩ := h2.symm
        _ = Q₂.evalAtRational hQ₂ ⟨(x : F), hxQ₂⟩ := h1
    have hy_ev : Q₁.evalAtRational hQ₁ ⟨(y : F), hyQ₁⟩ =
        Q₂.evalAtRational hQ₂ ⟨(y : F), hyQ₂⟩ := by
      have hφy_int : (φ ⟨(y : F), hy_mem⟩ : F) ∈ (P (e i)).integers :=
        mem_integers_of_mem_riemannRochSpace (hG (e i)) (φ ⟨(y : F), hy_mem⟩).property
      have hσy_int : σ (y : F) ∈ (σ • Q₂).integers := by rw [hσQ₂, hσ_y]; exact hφy_int
      have hσy_int' : σ (y : F) ∈ (P (e i)).integers := by rw [hσ_y]; exact hφy_int
      have h1 := Place.evalAtRational_smul σ hQ₂ (by rw [hσQ₂]; exact hP (e i)) hyQ₂ hσy_int
      have h2 := Place.evalAtRational_congr hσQ₂ (by rw [hσQ₂]; exact hP (e i)) (hP (e i))
        hσy_int hσy_int'
      have h3 := wesemeyerInducedAut_eval hF hP₀ hPinj hP hG hm_lt g ⟨(y : F), hy_mem⟩ i
      simp only [goppaEvalLinearMap_apply] at h3
      have h4 : (P (e i)).evalAtRational (hP (e i)) ⟨σ (y : F), hσy_int'⟩ =
          (P (e i)).evalAtRational (hP (e i)) ⟨(φ ⟨(y : F), hy_mem⟩ : F), hφy_int⟩ :=
        congrArg ((P (e i)).evalAtRational (hP (e i))) (Subtype.ext hσ_y)
      calc Q₁.evalAtRational hQ₁ ⟨(y : F), hyQ₁⟩
          = (P (e i)).evalAtRational (hP (e i)) ⟨(φ ⟨(y : F), hy_mem⟩ : F), hφy_int⟩ := h3.symm
        _ = (P (e i)).evalAtRational (hP (e i)) ⟨σ (y : F), hσy_int'⟩ := h4.symm
        _ = (σ • Q₂).evalAtRational (by rw [hσQ₂]; exact hP (e i)) ⟨σ (y : F), hσy_int⟩ := h2.symm
        _ = Q₂.evalAtRational hQ₂ ⟨(y : F), hyQ₂⟩ := h1
    let m' := 2 * genus k F + 1
    let G' : Divisor k F := (m' : ℤ) • WeilDivisor.ofPoint P₀
    have hG'₁ : G'.coeff Q₁ = 0 := by simp [G', WeilDivisor.coeff_ofPoint_of_ne hQ₁ne]
    have hG'₂ : G'.coeff Q₂ = 0 := by simp [G', WeilDivisor.coeff_ofPoint_of_ne hQ₂ne]
    have hQ₁_sep : Q₁ = Q₂ := by
      refine PaperLib.FunctionField.eq_of_forall_evalAtRational_riemannRochSpace_eq hF hex hP₀
        hQ₁ hQ₂ hQ₁ne hQ₂ne ?_
      let L₁ : riemannRochSpace G' →ₗ[k] k :=
        { toFun := fun f ↦ Q₁.evalAtRational hQ₁ ⟨f.val, mem_integers_of_mem_riemannRochSpace
            hG'₁ f.property⟩
          map_add' := fun a b ↦ by
            have hadd : (⟨(a + b).val, mem_integers_of_mem_riemannRochSpace hG'₁ (a + b).property⟩ :
                Q₁.integers) = ⟨a.val, mem_integers_of_mem_riemannRochSpace hG'₁ a.property⟩ +
                  ⟨b.val, mem_integers_of_mem_riemannRochSpace hG'₁ b.property⟩ := rfl
            rw [hadd, map_add]
          map_smul' := fun c a ↦ by
            have hsmul : (⟨(c • a).val, mem_integers_of_mem_riemannRochSpace hG'₁
                (c • a).property⟩ :
                Q₁.integers) = c • ⟨a.val, mem_integers_of_mem_riemannRochSpace hG'₁ a.property⟩ :=
              Subtype.ext (by simp [Algebra.smul_def])
            rw [RingHom.id_apply, hsmul, AlgHom.map_smul_of_tower] }
      let L₂ : riemannRochSpace G' →ₗ[k] k :=
        { toFun := fun f ↦ Q₂.evalAtRational hQ₂ ⟨f.val, mem_integers_of_mem_riemannRochSpace
            hG'₂ f.property⟩
          map_add' := fun a b ↦ by
            have hadd : (⟨(a + b).val, mem_integers_of_mem_riemannRochSpace hG'₂ (a + b).property⟩ :
                Q₂.integers) = ⟨a.val, mem_integers_of_mem_riemannRochSpace hG'₂ a.property⟩ +
                  ⟨b.val, mem_integers_of_mem_riemannRochSpace hG'₂ b.property⟩ := rfl
            rw [hadd, map_add]
          map_smul' := fun c a ↦ by
            have hsmul : (⟨(c • a).val, mem_integers_of_mem_riemannRochSpace hG'₂
                (c • a).property⟩ :
                Q₂.integers) = c • ⟨a.val, mem_integers_of_mem_riemannRochSpace hG'₂ a.property⟩ :=
              Subtype.ext (by simp [Algebra.smul_def])
            rw [RingHom.id_apply, hsmul, AlgHom.map_smul_of_tower] }
      have hL : L₁ = L₂ := by
        apply (hbasis.basis m').ext
        intro p
        have hbp : ((hbasis.basis m' p : riemannRochSpace G') : F) =
            (x : F) ^ p.val.1 * (y : F) ^ p.val.2 := hbasis.coe_basis_apply m' p
        have hsub₁ : (⟨(hbasis.basis m' p : F), mem_integers_of_mem_riemannRochSpace hG'₁
            (hbasis.basis m' p).property⟩ : Q₁.integers) =
            ⟨(x : F), hxQ₁⟩ ^ p.val.1 * ⟨(y : F), hyQ₁⟩ ^ p.val.2 := Subtype.ext hbp
        have hsub₂ : (⟨(hbasis.basis m' p : F), mem_integers_of_mem_riemannRochSpace hG'₂
            (hbasis.basis m' p).property⟩ : Q₂.integers) =
            ⟨(x : F), hxQ₂⟩ ^ p.val.1 * ⟨(y : F), hyQ₂⟩ ^ p.val.2 := Subtype.ext hbp
        change Q₁.evalAtRational hQ₁ ⟨(hbasis.basis m' p : F),
            mem_integers_of_mem_riemannRochSpace hG'₁ (hbasis.basis m' p).property⟩ =
          Q₂.evalAtRational hQ₂ ⟨(hbasis.basis m' p : F),
            mem_integers_of_mem_riemannRochSpace hG'₂ (hbasis.basis m' p).property⟩
        rw [hsub₁, hsub₂, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hx_ev, hy_ev]
      intro f
      exact LinearMap.congr_fun hL f
    change σ • Q₁ = P (e i)
    rw [hQ₁_sep]
    exact smul_inv_smul σ (P (e i))
  have hσ_stab : σ ∈ autStabilizer (goppaEvalDivisor P)
      ((m : ℤ) • WeilDivisor.ofPoint P₀) := by
    refine mem_autStabilizer_iff.mpr ⟨?_, ?_⟩
    · rw [goppaEvalDivisor_def, Finset.smul_sum]
      simp_rw [WeilDivisor.smul_ofPoint, hσ_apply]
      exact Equiv.sum_comp e fun j ↦ WeilDivisor.ofPoint (P j)
    · rw [smul_comm, WeilDivisor.smul_ofPoint, hσ_P₀]
  refine ⟨⟨σ, hσ_stab⟩,
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)).injective <| Subtype.ext <|
      Equiv.ext fun j ↦ hPinj ?_⟩
  rw [goppaCodeAutHom_apply_place hPinj hP hG ⟨σ, hσ_stab⟩ j, hσ_apply]

/-- Group isomorphism `permutationAut (goppaEvalCode hP hG) ≃* Aut_{D_P, m P₀}(F / k)` induced by
Wesemeyer's theorem. -/
noncomputable def goppaCodePermutationAutEquivOfWesemeyer
    {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Finite k] [Field F] [Algebra k F] [Fintype ι]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ}
    (hA : 0 < A) (hAB : A < B) (hBm : B ≤ m)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    (hbasis : P₀.HasWeightedMonomialBasis A B (x : F) (y : F))
    {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ P₀)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_genus : 2 * genus k F + 2 < Fintype.card ι)
    (hn_deg : 2 * m < Fintype.card ι)
    (hn_beta : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (hn_ab : (A : ℚ) * (B : ℚ) *
        (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ)) :
    TauCeti.permutationAut (goppaEvalCode hP hG) ≃*
      autStabilizer (goppaEvalDivisor P) ((m : ℤ) • WeilDivisor.ofPoint P₀) :=
  (MulEquiv.ofBijective (goppaCodeAutHom hPinj hP hG)
    (goppaCodeAutHom_bijective_of_wesemeyer hF hex hg hP₀ hA hAB hBm hx hy hbasis
      hPinj hP hPne hG hn_genus hn_deg hn_beta hn_ab)).symm

/-- Inverse of `goppaCodePermutationAutEquivOfWesemeyer` is `goppaCodeAutHom hPinj hP hG`. -/
@[simp]
theorem goppaCodePermutationAutEquivOfWesemeyer_symm_apply
    {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Finite k] [Field F] [Algebra k F] [Fintype ι]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B m : ℕ}
    (hA : 0 < A) (hAB : A < B) (hBm : B ≤ m)
    (hx : Divisor.poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : Divisor.poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    (hbasis : P₀.HasWeightedMonomialBasis A B (x : F) (y : F))
    {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ P₀)
    (hG : ∀ i, (((m : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hn_genus : 2 * genus k F + 2 < Fintype.card ι)
    (hn_deg : 2 * m < Fintype.card ι)
    (hn_beta : (A : ℚ) * ((B : ℚ) + ((A - 1 : ℕ) : ℚ) / ((min (A - 1) (m / B) : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (hn_ab : (A : ℚ) * (B : ℚ) *
        (1 + ((A - 1 : ℕ) : ℚ) / ((m + 1 - A : ℕ) : ℚ)) <
      (Fintype.card ι : ℚ))
    (σ : autStabilizer (goppaEvalDivisor P) ((m : ℤ) • WeilDivisor.ofPoint P₀)) :
    (goppaCodePermutationAutEquivOfWesemeyer hF hex hg hP₀ hA hAB hBm hx hy hbasis
        hPinj hP hPne hG hn_genus hn_deg hn_beta hn_ab).symm σ =
      goppaCodeAutHom hPinj hP hG σ := by
  rw [goppaCodePermutationAutEquivOfWesemeyer, MulEquiv.symm_symm, MulEquiv.ofBijective_apply]

end WesemeyerTheorem

/-! ### Genus-0 base case and `m = 0` sharpness counterexample under standard Lean axioms -/

section StandardAxiomWitnesses

/-- **Genus-0 Reed–Solomon base case** (proved under standard Lean axioms): when `x : ι ≃ k`
enumerates all finite rational places of `RatFunc k` and `1 ≤ m` with `(m : ℤ) ≤ |ι| - 3`, the
homomorphism `goppaCodeAutHom` for `C_L(P_x, m P_∞)` is bijective. -/
theorem goppaCodeAutHom_bijective_ratFuncReedSolomon {k ι : Type*} [Field k] [Fintype ι]
    (x : ι ≃ k) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℤ) ≤ (Fintype.card ι : ℤ) - 3) :
    Function.Bijective
      (goppaCodeAutHom (ratFuncReedSolomonPlace_injective x.injective)
        (degree_ratFuncReedSolomonPlace x)
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x (m : ℤ))) := by
  set P := ratFuncReedSolomonPlace x
  set hPinj := ratFuncReedSolomonPlace_injective x.injective
  set hP := degree_ratFuncReedSolomonPlace x
  set hG := coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x (m : ℤ)
  refine ⟨goppaCodeAutHom_injective (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc
    hPinj hP hG (by rw [genus_ratFunc]; omega), fun g ↦ ?_⟩
  set e : Equiv.Perm ι :=
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g : Equiv.Perm ι)
  have he_mem : e ∈ LinearCode.codePermSubgroup (goppaEvalCode hP hG) :=
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG) g).property
  have hcode : goppaEvalCode (fun i ↦ hP (e.symm i)) (fun i ↦ hG (e.symm i)) =
      goppaEvalCode hP hG := by
    rw [goppaEvalCode_comp_symm hP hG e, (LinearCode.mem_codePermSubgroup_iff _ e).mp he_mem]
  obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq
    (P := fun i ↦ P (e.symm i)) (P' := P)
    (fun a b hab ↦ e.symm.injective (hPinj hab)) hPinj (fun i ↦ hP (e.symm i)) hP
    (fun i ↦ hG (e.symm i)) hG
    (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; omega) rfl
    (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; simpa using hm2)
    hcode
  have hσ_apply (j : ι) : σ • P j = P (e j) := by
    simpa only [Equiv.symm_apply_apply] using hσ (e j)
  have hσ_inf : σ • Place.infty k = Place.infty k := by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (P := σ • Place.infty k)
        (by rw [Place.degree_smul, Place.degree_infty]) with h | ⟨c, hc⟩
    · exact h
    · exfalso
      have hPi : P (x.symm c) = σ • Place.infty k := by
        dsimp only [P]; rw [ratFuncReedSolomonPlace_def, hc]; simp
      have hinf : P (e.symm (x.symm c)) = Place.infty k := by
        rw [← inv_smul_smul σ (P (e.symm (x.symm c))),
          (hσ (x.symm c)).trans hPi, inv_smul_smul]
      dsimp only [P] at hinf; rw [ratFuncReedSolomonPlace_def] at hinf
      exact Place.adicOfIrreducible_ne_infty _ hinf
  have hσ_stab : σ ∈ autStabilizer (goppaEvalDivisor P)
      ((m : ℤ) • WeilDivisor.ofPoint (Place.infty k)) := by
    refine mem_autStabilizer_iff.mpr ⟨?_, ?_⟩
    · rw [goppaEvalDivisor_def, Finset.smul_sum]
      simp_rw [WeilDivisor.smul_ofPoint, hσ_apply]
      exact Equiv.sum_comp e fun j ↦ WeilDivisor.ofPoint (P j)
    · rw [smul_comm, WeilDivisor.smul_ofPoint, hσ_inf]
  refine ⟨⟨σ, hσ_stab⟩,
    (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)).injective <| Subtype.ext <|
      Equiv.ext fun j ↦ hPinj ?_⟩
  rw [goppaCodeAutHom_apply_place hPinj hP hG ⟨σ, hσ_stab⟩ j, hσ_apply]

/-- Unconditional group isomorphism `permutationAut (ratFuncReedSolomonCode x m) ≃*
Aut_{D_P, m P_∞}` for full-length Reed–Solomon codes with `1 ≤ m ≤ |ι| - 3` under standard Lean
axioms. -/
noncomputable def ratFuncReedSolomonPermutationAutEquiv {k ι : Type*} [Field k] [Fintype ι]
    (x : ι ≃ k) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℤ) ≤ (Fintype.card ι : ℤ) - 3) :
    TauCeti.permutationAut (ratFuncReedSolomonCode x m) ≃*
      autStabilizer (goppaEvalDivisor (ratFuncReedSolomonPlace x))
        ((m : ℤ) • WeilDivisor.ofPoint (Place.infty k)) :=
  (MulEquiv.subgroupCongr (congrArg TauCeti.permutationAut (ratFuncReedSolomonCode_def x m))).trans
    (MulEquiv.ofBijective _ (goppaCodeAutHom_bijective_ratFuncReedSolomon x hm1 hm2)).symm

/-- **Hypothesis-sharpness counterexample (`m = 0`, dropping `B ≤ m`)**: on any algebraic function
field `F / k` with exact constant field `k` and `2 * genus k F + 5 ≤ Fintype.card ι` distinct
rational places `P : ι → Place k F` avoiding `0 • P₀`, the homomorphism `goppaCodeAutHom` at
`m = 0` is NOT bijective. -/
theorem not_bijective_goppaCodeAutHom_zero {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P₀ : Place k F} {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1)
    (hG : ∀ i, ((((0 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) : Divisor k F).coeff (P i) = 0)
    (hcard : 2 * genus k F + 5 ≤ Fintype.card ι) :
    ¬ Function.Bijective (goppaCodeAutHom hPinj hP hG) := by
  classical
  intro hbij
  obtain ⟨i₁, i₂, hi12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hconst : ∀ v ∈ goppaEvalCode hP hG, ∃ c : k, v = fun _ ↦ c := by
    intro v hv
    obtain ⟨f, rfl⟩ := mem_goppaEvalCode_iff.mp hv
    have hf0 : f.val ∈ riemannRochSpace (0 : Divisor k F) := by simpa using f.property
    rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hF hex, LinearMap.mem_range] at hf0
    obtain ⟨c, hc⟩ := hf0
    refine ⟨c, funext fun i ↦ ?_⟩
    rw [goppaEvalLinearMap_apply]
    have hsub : (⟨f.val, mem_integers_of_mem_riemannRochSpace (hG i) f.property⟩ : (P i).integers) =
        algebraMap k (P i).integers c := Subtype.ext <| by
      rw [Place.coe_algebraMap_constants]; exact hc.symm
    rw [hsub, Place.evalAtRational_algebraMap]
  have hswap_mem : Equiv.swap i₁ i₂ ∈ LinearCode.codePermSubgroup (goppaEvalCode hP hG) :=
    LinearCode.mem_codePermSubgroup_of_forall_mem _ _ fun v hv ↦ by
      obtain ⟨c, rfl⟩ := hconst v hv; exact hv
  let g := (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)).symm
    ⟨Equiv.swap i₁ i₂, hswap_mem⟩
  obtain ⟨σ, hσ⟩ := hbij.2 g
  have hperm : (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)
      (goppaCodeAutHom hPinj hP hG σ) : Equiv.Perm ι) = Equiv.swap i₁ i₂ := by
    rw [hσ, MulEquiv.apply_symm_apply]
  let T : Finset ι := Finset.univ.filter fun j ↦ j ≠ i₁ ∧ j ≠ i₂
  have hTcard : 2 * genus k F + 3 ≤ T.card := by
    have hsub : Finset.univ \ {i₁, i₂} ⊆ T := fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1, hj.2⟩
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset ι) {i₁, i₂}
    have hinter : (Finset.univ ∩ ({i₁, i₂} : Finset ι)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [Finset.card_univ] at hle
    exact (by omega : 2 * genus k F + 3 ≤ Fintype.card ι - 2).trans
      (le_trans (by omega) (Finset.card_le_card hsub))
  have hσ1 : σ.val = 1 :=
    TauCeti.eq_one_of_two_mul_genus_add_three_le_card hF hex (S := T.image P)
      (fun Q hQ ↦ by
        obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hQ
        obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.mp hjT
        have hfix := goppaCodeAutHom_apply_place hPinj hP hG σ j
        rw [hperm, Equiv.swap_apply_of_ne_of_ne hj1 hj2] at hfix
        exact ⟨hP j, hfix.symm⟩)
      (by rw [Finset.card_image_of_injective _ hPinj]; exact hTcard)
  have hmove := goppaCodeAutHom_apply_place hPinj hP hG σ i₁
  rw [hperm, Equiv.swap_apply_left, hσ1, one_smul] at hmove
  exact hi12 (hPinj hmove).symm

/-- Dichotomy on `RatFunc k` over all finite rational places (`x : ι ≃ k`, `5 ≤ Fintype.card ι`):
`goppaCodeAutHom` is bijective at `m = 1` (`1 ≤ 1 ≤ |ι| - 3`) and fails to be bijective at
`m = 0` (`2 * 0 + 5 ≤ |ι|`). -/
theorem ratFuncReedSolomon_aut_dichotomy {k ι : Type*} [Field k] [Fintype ι]
    (x : ι ≃ k) (hcard : 5 ≤ Fintype.card ι) :
    Function.Bijective
      (goppaCodeAutHom (ratFuncReedSolomonPlace_injective x.injective)
        (degree_ratFuncReedSolomonPlace x)
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x (1 : ℤ))) ∧
    ¬ Function.Bijective
      (goppaCodeAutHom (ratFuncReedSolomonPlace_injective x.injective)
        (degree_ratFuncReedSolomonPlace x)
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x ((0 : ℕ) : ℤ))) :=
  ⟨goppaCodeAutHom_bijective_ratFuncReedSolomon (m := 1) x (le_refl 1) (by push_cast; omega),
    not_bijective_goppaCodeAutHom_zero (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc
      (ratFuncReedSolomonPlace_injective x.injective) (degree_ratFuncReedSolomonPlace x)
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x ((0 : ℕ) : ℤ))
      (by rw [genus_ratFunc]; omega)⟩

end StandardAxiomWitnesses

end TauCeti.Divisor
