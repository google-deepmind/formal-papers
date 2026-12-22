module

public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.NumberTheory.Kloosterman.LaurentStepanov.EvenBound
import PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity
import Mathlib.FieldTheory.Finite.Extension

/-!
# Archimedean Riemann Hypothesis and Weil's Sharp Kloosterman Bound

This module combines Carlitz's extension identity
(`PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity`) with Stepanov's even-extension
estimate (`PaperLib.NumberTheory.Kloosterman.LaurentStepanov.EvenBound`) to establish the
exact Frobenius-root modulus $|\alpha| = |\beta| = \sqrt{|F|}$, Weil's sharp $2\sqrt{|F|}$ bound
over arbitrary finite fields, and the prime-modulus Weil bound
$\|S(a, b; p)\| \le 2\sqrt{\gcd(\gcd(a, b), p)}\,\sqrt{p}$.

## Main declarations

- `AddChar.exists_kloostermanSum_roots`, `AddChar.norm_eq_sqrt_card_of_kloostermanSum_roots`:
  existence and exact modulus $\sqrt{|F|}$ of the Frobenius inverse roots $\alpha, \beta$.
- `AddChar.norm_kloostermanSum_le_two_mul_sqrt_card`: Weil's bound
  $\|K(\psi; a, b)\| \le 2\sqrt{|F|}$ over finite fields.
- `Int.norm_kloostermanSum_prime_le_two_mul_sqrt_gcd`,
  `Int.norm_kloostermanSum_prime_le_of_not_dvd`: Weil's prime-modulus Kloosterman bounds.

## References

* Alex Iosevich, Gail Jardine, Brian McDonald, *Cycles of arbitrary length in distance graphs on
  $\mathbb{F}_q^d$*, arXiv:2101.00748 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### Archimedean Riemann hypothesis and Weil's sharp Kloosterman bound -/

section WeilBound

namespace AddChar

/-- Existence of complex inverse roots $\alpha, \beta \in \mathbb{C}$ satisfying
$\alpha + \beta = -K(\psi; a, b)$ and $\alpha \beta = |F|$ over a finite field $F$. -/
theorem exists_kloostermanSum_roots {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (ψ : AddChar F ℂ) (a b : F) :
    ∃ α β : ℂ, α + β = -kloostermanSum ψ a b ∧ α * β = Fintype.card F := by
  let f : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (kloostermanSum ψ a b) * Polynomial.X +
    Polynomial.C (Fintype.card F : ℂ)
  have hf_deg : 0 < f.degree := by
    have hlt : (Polynomial.C (kloostermanSum ψ a b) * Polynomial.X +
        Polynomial.C (Fintype.card F : ℂ)).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num))
        (Polynomial.degree_C_le.trans_lt (by norm_num)))
    rw [show f = Polynomial.X ^ 2 + (Polynomial.C (kloostermanSum ψ a b) * Polynomial.X +
        Polynomial.C (Fintype.card F : ℂ)) from add_assoc _ _ _,
      Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    norm_num
  obtain ⟨α, hα⟩ := Complex.exists_root hf_deg
  refine ⟨α, -kloostermanSum ψ a b - α, by ring, ?_⟩
  simp only [Polynomial.IsRoot.def, f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hα
  linear_combination -hα

private lemma norm_le_sqrt_card_of_kloostermanSum_roots {F : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {α β : ℂ} (hsum : α + β = -kloostermanSum ψ a b) (hmul : α * β = Fintype.card F) :
    ‖α‖ ≤ Real.sqrt (Fintype.card F) := by
  by_contra! hgt
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hprod_norm : ‖α‖ * ‖β‖ = q := by rw [← norm_mul, hmul, Complex.norm_natCast]
  have hβ_lt : ‖β‖ < Real.sqrt q := by nlinarith [Real.mul_self_sqrt hq_pos.le]
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨d, _, hq_pow⟩ := FiniteField.card F p
  have hstep (m : ℕ) (hm : 1 ≤ m) :
      ‖α‖ ^ (2 * m) - q ^ m ≤ 8 * (p : ℝ) ^ 4 * q ^ m := by
    have : NeZero (2 * m) := ⟨by omega⟩
    let E := FiniteField.Extension F p (2 * m)
    let _ : Fintype E := Fintype.ofFinite E
    let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
    have hchar_E : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    have hcard_E : Fintype.card E = p ^ (2 * ((d : ℕ) * m)) := by
      rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card,
        hq_pow, ← pow_mul, show (d : ℕ) * (2 * m) = 2 * ((d : ℕ) * m) by ring]
    have hcard_Eq : (Fintype.card E : ℝ) = q ^ (2 * m) := by
      rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
      push_cast; rfl
    have hψ_E : ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom ≠ 1 := by
      obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp hψ
      obtain ⟨x, hx⟩ := Algebra.trace_surjective F E y
      exact AddChar.ne_one_iff.mpr ⟨x, by simpa [hx] using hy⟩
    have hcarlitz := kloostermanSum_comp_trace_eq_neg_pow_add_pow (E := E) hψ ha hb hsum hmul
      (by omega : 1 ≤ 2 * m) (FiniteField.finrank_extension F p (2 * m))
    have hstepanov := FiniteField.norm_sum_kloosterman_addChar_even_le p ((d : ℕ) * m) hcard_E
      hψ_E (b := algebraMap F E b) (Or.inl ((map_ne_zero (algebraMap F E)).mpr ha))
    rw [← kloostermanSum_def, hcarlitz, norm_neg, hcard_Eq,
      show Real.sqrt (q ^ (2 * m)) = q ^ m by
        rw [mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)]] at hstepanov
    have hβ_pow : ‖β ^ (2 * m)‖ ≤ q ^ m := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hβ_lt.le _).trans_eq
        (by rw [pow_mul (Real.sqrt q) 2 m, Real.sq_sqrt hq_pos.le])
    have htri : ‖α‖ ^ (2 * m) - q ^ m ≤ ‖α ^ (2 * m) + β ^ (2 * m)‖ := by
      have h1 := norm_sub_norm_le (α ^ (2 * m)) (-(β ^ (2 * m)))
      rw [sub_neg_eq_add, norm_neg, norm_pow] at h1; linarith
    exact htri.trans hstepanov
  set r : ℝ := ‖α‖ / Real.sqrt q
  have hr1 : 1 < r := (one_lt_div hsq_pos).mpr hgt
  set δ : ℝ := r ^ 2 - 1
  have hδ : 0 < δ := by nlinarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((8 * (p : ℝ) ^ 4 + 1) / δ)
  have hm_ge : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp only [Nat.cast_zero] at hm_gt
    have hpos : 0 < (8 * (p : ℝ) ^ 4 + 1) / δ := by positivity
    linarith
  have hbern : 1 + (m : ℝ) * δ ≤ r ^ (2 * m) := by
    rw [pow_mul r 2 m, show r ^ 2 = 1 + δ by dsimp [δ]; ring]
    exact one_add_mul_le_pow (by linarith) m
  have hr_pow : r ^ (2 * m) ≤ 8 * (p : ℝ) ^ 4 + 1 := by
    have hsm := hstep m hm_ge
    rw [show r ^ (2 * m) = ‖α‖ ^ (2 * m) / q ^ m by
      rw [div_pow, pow_mul (Real.sqrt q) 2 m, Real.sq_sqrt hq_pos.le]]
    exact (div_le_iff₀ (pow_pos hq_pos m)).mpr (by linarith)
  linarith [(div_lt_iff₀ hδ).mp hm_gt]

/-- **Archimedean Riemann hypothesis for Kloosterman sums**: for any nontrivial additive
character $\psi \neq 1$ over a finite field $F$ and $a, b \in F^\times$, any complex inverse
roots $\alpha, \beta \in \mathbb{C}$ satisfying $\alpha + \beta = -K(\psi; a, b)$ and
$\alpha \beta = |F|$ satisfy $|\alpha| = |\beta| = \sqrt{|F|}$ and $\beta = \bar{\alpha}$. -/
theorem norm_eq_sqrt_card_of_kloostermanSum_roots {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {α β : ℂ} (hsum : α + β = -kloostermanSum ψ a b) (hmul : α * β = Fintype.card F) :
    ‖α‖ = Real.sqrt (Fintype.card F) ∧ ‖β‖ = Real.sqrt (Fintype.card F) ∧ β = star α := by
  have hα_le := norm_le_sqrt_card_of_kloostermanSum_roots hψ ha hb hsum hmul
  have hβ_le := norm_le_sqrt_card_of_kloostermanSum_roots hψ ha hb (by rw [add_comm, hsum])
    (by rw [mul_comm, hmul])
  have hprod : ‖α‖ * ‖β‖ = Real.sqrt (Fintype.card F) * Real.sqrt (Fintype.card F) := by
    rw [← norm_mul, hmul, Complex.norm_natCast, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsq_pos : 0 < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  have hα_eq : ‖α‖ = Real.sqrt (Fintype.card F) := by
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hβ_eq : ‖β‖ = Real.sqrt (Fintype.card F) := by
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hα_ne : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hα_eq; linarith
  have hconj : α * star α = α * β := by
    rw [RCLike.star_def, Complex.mul_conj', hα_eq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, hmul]
  exact ⟨hα_eq, hβ_eq, (mul_left_cancel₀ hα_ne hconj).symm⟩

/-- **Weil's bound for finite-field Kloosterman sums**: for any finite field $F$, nontrivial
additive character $\psi : F \to \mathbb{C}^\times$, and $(a, b) \neq (0, 0)$ in $F \times F$,
$\|K(\psi; a, b)\| \le 2\sqrt{|F|}$. -/
theorem norm_kloostermanSum_le_two_mul_sqrt_card {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
  by_cases ha : a = 0
  · subst ha; rw [kloostermanSum_zero_left hψ (hab.resolve_left (not_not.mpr rfl)),
      norm_neg, norm_one]; linarith
  · by_cases hb : b = 0
    · subst hb; rw [kloostermanSum_zero_right hψ ha, norm_neg, norm_one]; linarith
    · obtain ⟨α, β, hsum, hmul⟩ := exists_kloostermanSum_roots ψ a b
      obtain ⟨hα, hβ, _⟩ := norm_eq_sqrt_card_of_kloostermanSum_roots hψ ha hb hsum hmul
      calc ‖kloostermanSum ψ a b‖ = ‖-(α + β)‖ := by rw [← neg_eq_iff_eq_neg.mpr hsum]
        _ = ‖α + β‖ := norm_neg _
        _ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
        _ = 2 * Real.sqrt (Fintype.card F) := by rw [hα, hβ]; ring

end AddChar

namespace Int

/-- **Weil's bound for prime-modulus Kloosterman sums**: for every prime $p$ and all
$a, b \in \mathbb{Z}$, $\|S(a, b; p)\| \le 2\sqrt{\gcd(\gcd(a, b), p)}\,\sqrt{p}$. -/
theorem norm_kloostermanSum_prime_le_two_mul_sqrt_gcd {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    ‖kloostermanSum a b p‖ ≤ 2 * Real.sqrt (Nat.gcd (Int.gcd a b) p) * Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum p a b]
  by_cases hab : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
  · have hg : Nat.gcd (Int.gcd a b) p = p := Nat.gcd_eq_right (Int.dvd_gcd hab.1 hab.2)
    rw [hg, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg p)]
    exact (AddChar.norm_kloostermanSum_le_card_units ZMod.stdAddChar _ _).trans
      (by rw [ZMod.card_units]; exact_mod_cast (by omega : p - 1 ≤ 2 * p))
  · have hndvd : ¬ p ∣ Int.gcd a b := fun hd ↦ by
      have hd' : (p : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr hd
      exact hab ⟨hd'.trans (Int.gcd_dvd_left a b), hd'.trans (Int.gcd_dvd_right a b)⟩
    rw [(hp.coprime_iff_not_dvd.mpr hndvd).symm, Nat.cast_one, Real.sqrt_one, mul_one]
    have hψ : (ZMod.stdAddChar (N := p) : AddChar (ZMod p) ℂ) ≠ 1 := fun h ↦ by
      have h1 := ZMod.isPrimitive_stdAddChar p one_ne_zero
      rw [h, AddChar.mulShift_one] at h1; exact h1 rfl
    have hab' : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
      by_contra! h0
      exact hab ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0.1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0.2⟩
    simpa [ZMod.card] using AddChar.norm_kloostermanSum_le_two_mul_sqrt_card hψ hab'

/-- **Weil's prime-modulus Kloosterman bound (non-degenerate form)**: for every prime $p$ and all
integers $a, b \in \mathbb{Z}$ not both divisible by $p$, $\|S(a, b; p)\| \le 2\sqrt{p}$. -/
theorem norm_kloostermanSum_prime_le_of_not_dvd {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ‖kloostermanSum a b p‖ ≤ 2 * Real.sqrt p := by
  have hndvd : ¬ p ∣ Int.gcd a b := fun hd ↦ by
    have hd' : (p : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr hd
    exact hab ⟨hd'.trans (Int.gcd_dvd_left a b), hd'.trans (Int.gcd_dvd_right a b)⟩
  have hcop : Nat.gcd (Int.gcd a b) p = 1 := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  simpa [hcop] using norm_kloostermanSum_prime_le_two_mul_sqrt_gcd hp a b

end Int

end WeilBound

end
