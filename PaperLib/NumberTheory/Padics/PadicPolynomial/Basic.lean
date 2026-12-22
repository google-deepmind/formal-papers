module

public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.DyadicUnits

/-!
# Extended Rational $p$-adic Valuations, Congruential Hensel's Lemma, and Dyadic Squares

Reusable infrastructure for $p$-adic valuations of polynomials over $\mathbb{Z}$ and $\mathbb{Z}_p$:
extended-integer $p$-adic valuations on $\mathbb{Q}$ (`PaperLib.Padic.ratVal`), congruential
Hensel's lemma expressed in terms of `PadicInt.enatVal`, and the classification of dyadic squares
modulo $8$ in $\mathbb{Z}_2$.

## Main definitions

- `PaperLib.Padic.ratVal`: extended-integer $p$-adic valuation
  $v_p : \mathbb{Q} \to \mathbb{Z} \cup \{\infty\}$, sending $0$ to $\top$ and nonzero rationals to
  `padicValRat p q`.

## Main results

- Valuation laws: `PaperLib.Padic.ratVal_def`, `PaperLib.Padic.ratVal_zero`,
  `PaperLib.Padic.ratVal_one`, `PaperLib.Padic.ratVal_neg`, `PaperLib.Padic.ratVal_eq_top_iff`,
  `PaperLib.Padic.ratVal_of_ne_zero`, `PaperLib.Padic.ratVal_intCast`,
  `PaperLib.Padic.ratVal_natCast`, `PaperLib.Padic.ratVal_intCast_eq_enatVal`,
  `PaperLib.Padic.ratVal_mul`, `PaperLib.Padic.ratVal_pow`, `PaperLib.Padic.ratVal_inv`.
- Congruential Hensel's lemma: `PaperLib.PadicInt.existsUnique_root_of_le_enatVal`,
  `PaperLib.PadicInt.existsUnique_root_aeval_of_le_enatVal`.
- Dyadic squares modulo $8$: `PaperLib.PadicInt.exists_unit_sq_sub_eq_zero_iff`,
  `PaperLib.PadicInt.not_exists_sq_sub_eq_zero_of_modEq_eight`.
- Concrete witnesses: `PaperLib.Padic.ratVal_two_zero_mul`,
  `PaperLib.PadicInt.existsUnique_root_sq_sub_seventeen`,
  `PaperLib.PadicInt.not_exists_sq_sub_three_two`.

## References

- Alain M. Robert, *A Course in $p$-adic Analysis*, Graduate Texts in Mathematics, Springer, 2000,
  doi:10.1007/978-1-4757-3254-2.
- Fernando Q. Gouvêa, *$p$-adic Numbers: An Introduction*, Universitext, Springer, 1997,
  doi:10.1007/978-3-642-59058-0.
- Neal Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Graduate Texts in
  Mathematics, Springer, 1984, doi:10.1007/978-1-4612-1112-9.
* Will Boultinghouse, Jane Long, Olena Kozhushkina, Justin Trulen, *2-adic Valuations of
  Quadratic Sequences*, arXiv:2012.10332 (2020) (source licensed under CC BY 4.0).
-/

public section

open Polynomial PadicInt

namespace PaperLib

namespace Padic

section RatVal

/-- Extended-integer $p$-adic valuation $v_p : \mathbb{Q} \to \mathbb{Z} \cup \{\infty\}$, sending
$0$ to $\top$ and every nonzero $q \in \mathbb{Q}$ to `padicValRat p q`. -/
noncomputable def ratVal (p : ℕ) (q : ℚ) : WithTop ℤ :=
  if q = 0 then ⊤ else (padicValRat p q : WithTop ℤ)

theorem ratVal_def (p : ℕ) (q : ℚ) :
    ratVal p q = if q = 0 then ⊤ else (padicValRat p q : WithTop ℤ) := by
  rw [ratVal]

/-- `PaperLib.Padic.ratVal` maps $0$ to $\infty$. -/
@[simp, grind =]
theorem ratVal_zero (p : ℕ) : ratVal p 0 = ⊤ := by
  simp [ratVal_def]

/-- `PaperLib.Padic.ratVal` maps $1$ to $0$. -/
@[simp, grind =]
theorem ratVal_one (p : ℕ) : ratVal p 1 = 0 := by
  simp [ratVal_def]

/-- `PaperLib.Padic.ratVal` is invariant under negation. -/
@[simp, grind =]
theorem ratVal_neg (p : ℕ) (q : ℚ) : ratVal p (-q) = ratVal p q := by
  by_cases hq : q = 0
  · simp [hq]
  · simp [ratVal_def, hq]

/-- `PaperLib.Padic.ratVal p q = ⊤` if and only if $q = 0$. -/
@[simp, grind =]
theorem ratVal_eq_top_iff (p : ℕ) (q : ℚ) : ratVal p q = ⊤ ↔ q = 0 := by
  rw [ratVal_def]
  split_ifs with hq <;> simp [hq]

/-- On nonzero rationals, `PaperLib.Padic.ratVal` agrees with `padicValRat`. -/
theorem ratVal_of_ne_zero {p : ℕ} {q : ℚ} (hq : q ≠ 0) :
    ratVal p q = (padicValRat p q : WithTop ℤ) := by
  simp [ratVal_def, hq]

/-- Formula for `PaperLib.Padic.ratVal` on rational integers. -/
theorem ratVal_intCast (p : ℕ) (n : ℤ) :
    ratVal p (n : ℚ) = if n = 0 then ⊤ else ((padicValInt p n : ℤ) : WithTop ℤ) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [ratVal_def, hn]

/-- Formula for `PaperLib.Padic.ratVal` on natural numbers. -/
theorem ratVal_natCast (p : ℕ) (n : ℕ) :
    ratVal p (n : ℚ) = if n = 0 then ⊤ else ((multiplicity p n : ℤ) : WithTop ℤ) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [ratVal_def, hn]

/-- On integers, `PaperLib.Padic.ratVal` coincides with `PadicInt.enatVal` mapped into `WithTop ℤ`.
-/
theorem ratVal_intCast_eq_enatVal {p : ℕ} [Fact p.Prime] (n : ℤ) :
    ratVal p (n : ℚ) = (PadicInt.enatVal (n : ℤ_[p])).map Nat.cast := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ratVal_intCast, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
      PadicInt.enatVal_intCast_eq_padicValInt hn]
    simp

/-- `PaperLib.Padic.ratVal` turns multiplication into addition in `WithTop ℤ` for all rationals.
-/
theorem ratVal_mul {p : ℕ} [Fact p.Prime] (x y : ℚ) :
    ratVal p (x * y) = ratVal p x + ratVal p y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [ratVal_of_ne_zero (mul_ne_zero hx hy), ratVal_of_ne_zero hx, ratVal_of_ne_zero hy,
    padicValRat.mul hx hy, WithTop.coe_add]

/-- `PaperLib.Padic.ratVal` satisfies $v_p(q^k) = k \cdot v_p(q)$ in `WithTop ℤ`. -/
theorem ratVal_pow {p : ℕ} [Fact p.Prime] (q : ℚ) (k : ℕ) :
    ratVal p (q ^ k) = k • ratVal p q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ratVal_mul, ih, succ_nsmul]

/-- For nonzero $q \in \mathbb{Q}$, $v_p(q^{-1}) = -v_p(q)$ in `WithTop ℤ`. -/
theorem ratVal_inv {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ratVal p q⁻¹ = ((-padicValRat p q : ℤ) : WithTop ℤ) := by
  rw [ratVal_of_ne_zero (inv_ne_zero hq), padicValRat.inv]

/-- Concrete witness for `PaperLib.Padic.ratVal_mul` with a zero factor:
$v_2(0 \cdot 6) = v_2(0) + v_2(6)$. -/
theorem ratVal_two_zero_mul : ratVal 2 (0 * 6) = ratVal 2 0 + ratVal 2 6 :=
  ratVal_mul 0 6

end RatVal

end Padic

namespace PadicInt

section CongruentialHensel

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Congruential Hensel's lemma** over $\mathbb{Z}_p$ in terms of `PadicInt.enatVal`:
if $v_p(P(x_0)) \ge n > 2 v_p(P'(x_0))$, then $P$ has a unique root $\xi \in \mathbb{Z}_p$ with
$v_p(\xi - x_0) \ge n - v_p(P'(x_0))$, and moreover $v_p(P'(\xi)) = v_p(P'(x_0))$. -/
theorem existsUnique_root_of_le_enatVal (P : ℤ_[p][X]) (x₀ : ℤ_[p]) (n : ℕ)
    (hval : (n : ℕ∞) ≤ enatVal (P.eval x₀))
    (hderiv : 2 * enatVal (P.derivative.eval x₀) < (n : ℕ∞)) :
    ∃ ξ : ℤ_[p], P.eval ξ = 0 ∧
      ((n - (P.derivative.eval x₀).valuation : ℕ) : ℕ∞) ≤ enatVal (ξ - x₀) ∧
      enatVal (P.derivative.eval ξ) = enatVal (P.derivative.eval x₀) ∧
      ∀ ξ' : ℤ_[p], P.eval ξ' = 0 →
        ((n - (P.derivative.eval x₀).valuation : ℕ) : ℕ∞) ≤ enatVal (ξ' - x₀) → ξ' = ξ := by
  set d := (P.derivative.eval x₀).valuation
  have hd_ne : P.derivative.eval x₀ ≠ 0 := by
    intro h0
    rw [h0, enatVal_zero] at hderiv
    have htop : (2 : ℕ∞) * (⊤ : ℕ∞) = ⊤ := ENat.mul_top (by decide)
    rw [htop] at hderiv
    exact lt_irrefl _ (hderiv.trans_le le_top)
  have hd_enat : enatVal (P.derivative.eval x₀) = (d : ℕ∞) := enatVal_of_ne_zero hd_ne
  have h2d_lt : 2 * d < n := by
    rw [hd_enat] at hderiv
    exact_mod_cast hderiv
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hnorm_d : ‖P.derivative.eval x₀‖ = (p : ℝ) ^ (-(d : ℤ)) :=
    norm_eq_zpow_neg_valuation hd_ne
  have hnorm_P : ‖P.eval x₀‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    (le_enatVal_iff_norm_le _ n).mp hval
  have haeval_id : ∀ (Q : ℤ_[p][X]) (x : ℤ_[p]), Q.aeval x = Q.eval x := fun Q x ↦ by
    simp
  have hnorm_lt : ‖P.aeval x₀‖ < ‖P.derivative.aeval x₀‖ ^ 2 := by
    rw [haeval_id, haeval_id, hnorm_d, ← zpow_natCast, ← zpow_mul]
    refine hnorm_P.trans_lt (zpow_lt_zpow_right₀ hp1 ?_)
    omega
  obtain ⟨ξ, hξ_eval, hξ_lt, hξ_deriv_norm, hξ_uniq⟩ := hensels_lemma hnorm_lt
  rw [haeval_id] at hξ_eval hξ_lt
  rw [haeval_id, haeval_id] at hξ_deriv_norm
  have hξ_deriv_ne : P.derivative.eval ξ ≠ 0 :=
    norm_pos_iff.mp (hξ_deriv_norm.symm ▸ norm_pos_iff.mpr hd_ne)
  have hξ_deriv_val : enatVal (P.derivative.eval ξ) = enatVal (P.derivative.eval x₀) := by
    rw [enatVal_of_ne_zero hξ_deriv_ne, hd_enat]
    rw [norm_eq_zpow_neg_valuation hξ_deriv_ne, hnorm_d] at hξ_deriv_norm
    have hneg := (zpow_right_inj₀ hp0 hp1.ne').mp hξ_deriv_norm
    exact congrArg Nat.cast (by omega)
  have hξ_close : ((n - d : ℕ) : ℕ∞) ≤ enatVal (ξ - x₀) := by
    rw [le_enatVal_iff_norm_le]
    by_cases hdiff : ξ - x₀ = 0
    · rw [hdiff, norm_zero]
      exact (zpow_pos hp0 _).le
    · obtain ⟨q, hq⟩ := P.binom_expansion x₀ (ξ - x₀)
      rw [add_sub_cancel, hξ_eval] at hq
      have hsum : P.eval x₀ = -(P.derivative.eval x₀ * (ξ - x₀) + q * (ξ - x₀) ^ 2) := by
        linear_combination -hq
      have hterm2_lt : ‖q * (ξ - x₀) ^ 2‖ < ‖P.derivative.eval x₀ * (ξ - x₀)‖ := by
        rw [norm_mul, norm_pow, sq, norm_mul, ← mul_assoc]
        have hpos : 0 < ‖ξ - x₀‖ := norm_pos_iff.mpr hdiff
        have hq1 : ‖q‖ * ‖ξ - x₀‖ < ‖P.derivative.eval x₀‖ := by
          calc
            ‖q‖ * ‖ξ - x₀‖ ≤ 1 * ‖ξ - x₀‖ := by gcongr; exact norm_le_one q
            _ = ‖ξ - x₀‖ := one_mul _
            _ < ‖P.derivative.eval x₀‖ := hξ_lt
        exact mul_lt_mul_of_pos_right hq1 hpos
      have hP_eq : ‖P.eval x₀‖ = ‖P.derivative.eval x₀‖ * ‖ξ - x₀‖ := by
        rw [hsum, norm_neg, norm_add_eq_max_of_ne hterm2_lt.ne', max_eq_left hterm2_lt.le, norm_mul]
      have hle_div : ‖ξ - x₀‖ ≤ (p : ℝ) ^ (-(n : ℤ)) / (p : ℝ) ^ (-(d : ℤ)) := by
        rw [le_div_iff₀ (zpow_pos hp0 _), mul_comm, ← hnorm_d, ← hP_eq]
        exact hnorm_P
      rw [← zpow_sub₀ hp0.ne'] at hle_div
      have hexp : -(n : ℤ) - -(d : ℤ) = -((n - d : ℕ) : ℤ) := by omega
      rwa [hexp] at hle_div
  refine ⟨ξ, hξ_eval, hξ_close, hξ_deriv_val, fun ξ' hξ'_eval hξ'_close ↦ ?_⟩
  refine hξ_uniq ξ' (by rwa [haeval_id]) ?_
  rw [haeval_id, hnorm_d]
  have hξ'_norm : ‖ξ' - x₀‖ ≤ (p : ℝ) ^ (-((n - d : ℕ) : ℤ)) :=
    (le_enatVal_iff_norm_le _ _).mp hξ'_close
  refine hξ'_norm.trans_lt (zpow_lt_zpow_right₀ hp1 ?_)
  omega

/-- Congruential Hensel's lemma for an integer polynomial $P \in \mathbb{Z}[X]$ evaluated via
`Polynomial.aeval` in $\mathbb{Z}_p$. -/
theorem existsUnique_root_aeval_of_le_enatVal (P : ℤ[X]) (x₀ : ℤ_[p]) (n : ℕ)
    (hval : (n : ℕ∞) ≤ enatVal (P.aeval x₀))
    (hderiv : 2 * enatVal (P.derivative.aeval x₀) < (n : ℕ∞)) :
    ∃ ξ : ℤ_[p], P.aeval ξ = 0 ∧
      ((n - (P.derivative.aeval x₀).valuation : ℕ) : ℕ∞) ≤ enatVal (ξ - x₀) ∧
      enatVal (P.derivative.aeval ξ) = enatVal (P.derivative.aeval x₀) ∧
      ∀ ξ' : ℤ_[p], P.aeval ξ' = 0 →
        ((n - (P.derivative.aeval x₀).valuation : ℕ) : ℕ∞) ≤ enatVal (ξ' - x₀) → ξ' = ξ := by
  let Q : ℤ_[p][X] := P.map (Int.castRingHom ℤ_[p])
  have hQ_eval : ∀ x : ℤ_[p], Q.eval x = P.aeval x := fun x ↦ by
    simp [Q, aeval_def, eval_map]
  have hQ_deriv : ∀ x : ℤ_[p], Q.derivative.eval x = P.derivative.aeval x := fun x ↦ by
    simp [Q, derivative_map, aeval_def, eval_map]
  simpa only [hQ_eval, hQ_deriv] using
    existsUnique_root_of_le_enatVal Q x₀ n
      (by rwa [hQ_eval]) (by rwa [hQ_deriv])

end CongruentialHensel

section DyadicSquares

/-- An integer $a \in \mathbb{Z}$ is the square of a $2$-adic unit $x \in \mathbb{Z}_2^\times$ if
and only if $a \equiv 1 \pmod{8}$. -/
theorem exists_unit_sq_sub_eq_zero_iff (a : ℤ) :
    (∃ x : ℤ_[2]ˣ, (x : ℤ_[2]) ^ 2 - (a : ℤ_[2]) = 0) ↔ a ≡ 1 [ZMOD 8] := by
  constructor
  · rintro ⟨x, hx⟩
    have ha_eq : (a : ℤ_[2]) = (x : ℤ_[2]) ^ 2 := (sub_eq_zero.mp hx).symm
    have hsq_mem : x ^ 2 ∈ TauCeti.unitsPrincipal 2 3 := by
      rw [TauCeti.unitsPrincipal_three_eq_range_powMonoidHom_two]
      exact ⟨x, rfl⟩
    have hdvd : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ (a : ℤ_[2]) - 1 := by
      have hmem := TauCeti.mem_unitsPrincipal_iff.mp hsq_mem
      simpa only [Units.val_pow_eq_pow_val, ha_eq] using hmem
    have hint : ((2 : ℕ) ^ 3 : ℤ) ∣ a - 1 := by
      rw [← pow_p_dvd_int_iff (p := 2)]
      simpa only [Int.cast_sub, Int.cast_one] using hdvd
    exact (Int.modEq_iff_dvd.mpr
      (by simpa [show ((2 : ℕ) ^ 3 : ℤ) = 8 by norm_num] using hint)).symm
  · intro hmod
    have hdvd_int : (8 : ℤ) ∣ a - 1 := Int.modEq_iff_dvd.mp hmod.symm
    have hdvd : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ (a : ℤ_[2]) - 1 := by
      have hcast : ((2 : ℕ) ^ 3 : ℤ) ∣ a - 1 := by
        simpa [show ((2 : ℕ) ^ 3 : ℤ) = 8 by norm_num] using hdvd_int
      simpa only [Int.cast_sub, Int.cast_one] using (pow_p_dvd_int_iff (p := 2) 3 (a - 1)).mpr hcast
    let u := TauCeti.unitsPrincipalMk (p := 2) (f := 3) (by decide) hdvd
    have hmem : u.val ∈ (powMonoidHom (α := ℤ_[2]ˣ) 2).range := by
      rw [← TauCeti.unitsPrincipal_three_eq_range_powMonoidHom_two]
      exact u.property
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, ?_⟩
    have hx_val : (x : ℤ_[2]) ^ 2 = (a : ℤ_[2]) := by
      have h1 : ((x ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) = ((u : ℤ_[2]ˣ) : ℤ_[2]) :=
        congrArg (fun v : ℤ_[2]ˣ ↦ (v : ℤ_[2])) hx
      rw [Units.val_pow_eq_pow_val, TauCeti.coe_unitsPrincipalMk] at h1
      exact h1
    exact sub_eq_zero.mpr hx_val

/-- If $a \equiv m \pmod{8}$ for $m \in \{2, 3, 5, 6, 7\}$, then $x^2 - a$ has no root in
$\mathbb{Z}_2$. -/
theorem not_exists_sq_sub_eq_zero_of_modEq_eight {a m : ℤ}
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (ha : a ≡ m [ZMOD 8]) :
    ∀ x : ℤ_[2], x ^ 2 - (a : ℤ_[2]) ≠ 0 := by
  intro x hx
  have hsq : x ^ 2 = (a : ℤ_[2]) := sub_eq_zero.mp hx
  have hmod8 : toZModPow 3 (a : ℤ_[2]) = (m : ZMod (2 ^ 3)) := by
    rw [map_intCast]
    exact (ZMod.intCast_eq_intCast_iff a m (2 ^ 3)).mpr ha
  have hsq_zmod : (toZModPow 3 x) ^ 2 = (m : ZMod (2 ^ 3)) := by
    rw [← map_pow, hsq, hmod8]
  have key : ∀ y : ZMod (2 ^ 3), y ^ 2 ≠ 2 ∧ y ^ 2 ≠ 3 ∧ y ^ 2 ≠ 5 ∧ y ^ 2 ≠ 6 ∧ y ^ 2 ≠ 7 := by
    decide
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (key (toZModPow 3 x)).1 (by simpa using hsq_zmod)
  · exact (key (toZModPow 3 x)).2.1 (by simpa using hsq_zmod)
  · exact (key (toZModPow 3 x)).2.2.1 (by simpa using hsq_zmod)
  · exact (key (toZModPow 3 x)).2.2.2.1 (by simpa using hsq_zmod)
  · exact (key (toZModPow 3 x)).2.2.2.2 (by simpa using hsq_zmod)

end DyadicSquares

section Witnesses

/-- Concrete witness for congruential Hensel's lemma: $x^2 - 17$ has a unique $2$-adic root
congruent to $1$ modulo $8$. -/
theorem existsUnique_root_sq_sub_seventeen :
    ∃ ξ : ℤ_[2], ξ ^ 2 - 17 = 0 ∧ (3 : ℕ∞) ≤ enatVal (ξ - 1) ∧
      ∀ ξ' : ℤ_[2], ξ' ^ 2 - 17 = 0 → (3 : ℕ∞) ≤ enatVal (ξ' - 1) → ξ' = ξ := by
  let P : ℤ[X] := X ^ 2 - C 17
  have hP_eval : ∀ x : ℤ_[2], P.aeval x = x ^ 2 - 17 := fun x ↦ by
    simp [P, map_ofNat]
  have hP_deriv : P.derivative = 2 * X := by
    simp [P]
  have hd_val : enatVal (P.derivative.aeval (1 : ℤ_[2])) = 1 := by
    rw [hP_deriv]
    simp only [map_mul, map_ofNat, aeval_X, mul_one]
    simpa [show ((2 : ℕ) : ℤ_[2]) = 2 by norm_num] using enatVal_p (p := 2)
  have hd_valuation : (P.derivative.aeval (1 : ℤ_[2])).valuation = 1 := by
    have hne : P.derivative.aeval (1 : ℤ_[2]) ≠ 0 := by
      rw [← enatVal_ne_top_iff, hd_val]
      decide
    rw [enatVal_of_ne_zero hne] at hd_val
    exact_mod_cast hd_val
  have hval4 : (4 : ℕ∞) ≤ enatVal (P.aeval (1 : ℤ_[2])) := by
    rw [hP_eval, show (1 : ℤ_[2]) ^ 2 - 17 = -(((2 : ℕ) : ℤ_[2]) ^ 4) by norm_num,
      enatVal_neg, enatVal_pow, enatVal_p, mul_one]
    exact le_rfl
  have hderiv4 : 2 * enatVal (P.derivative.aeval (1 : ℤ_[2])) < (4 : ℕ∞) := by
    rw [hd_val]
    decide
  obtain ⟨ξ, hξ_eval, hξ_close, -, hξ_uniq⟩ :=
    existsUnique_root_aeval_of_le_enatVal P 1 4 hval4 hderiv4
  rw [hd_valuation] at hξ_close hξ_uniq
  exact ⟨ξ, by simpa [hP_eval] using hξ_eval, by simpa using hξ_close,
    fun ξ' h1 h2 ↦ hξ_uniq ξ' (by simpa [hP_eval] using h1) (by simpa using h2)⟩

/-- Concrete witness for dyadic non-squares: $x^2 - 3$ has no root in $\mathbb{Z}_2$. -/
theorem not_exists_sq_sub_three_two : ∀ x : ℤ_[2], x ^ 2 - 3 ≠ 0 := by
  simpa using not_exists_sq_sub_eq_zero_of_modEq_eight (a := 3) (m := 3)
    (by simp) Int.ModEq.rfl

end Witnesses

end PadicInt

end PaperLib
