module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Analysis.Interpolation.SequenceCouple

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Hitczenko's `L^p` Rademacher Sum Inequality

Building on `PaperLib.Analysis.BanachLocalTheory.Kahane` and
`PaperLib.Analysis.Interpolation.SequenceCouple`, this module establishes Hitczenko's
dimension-free, exponent-uniform two-sided `L^p` Rademacher sum equivalence (`1 ≤ p < ∞`)
between the Rademacher `p`-th moment `rademacherMomentKhintchine p a` and Peetre's `K`-functional
`seqKFunctional 1 2 (Real.sqrt p) a` (equivalently Holmstedt's head-`ℓ¹` plus tail-`ℓ²` formula
`holmstedtOneTwoExpr p a`).

## Main declarations

- `TauCeti.hitczenkoLowerConst`, `TauCeti.hitczenkoLowerConst_def`,
  `TauCeti.hitczenkoLowerConst_pos`, `TauCeti.hitczenkoUpperConst`,
  `TauCeti.hitczenkoUpperConst_def`, `TauCeti.hitczenkoUpperConst_pos`: universal positive
  Hitczenko constants `1 / 218` and `√2`.
- `TauCeti.rademacherMoment_add_le_hitczenko`, `TauCeti.rademacherMoment_smul_units`,
  `TauCeti.rademacherMoment_neg_hitczenko`, `TauCeti.rademacherMoment_abs`,
  `TauCeti.rademacherMoment_absDescSort`, `TauCeti.cosh_ge_exp_sq_div_three`: subadditivity of
  Rademacher `p`-th moments (`1 ≤ p`), sign-flip and decreasing-rearrangement invariance, and the
  hyperbolic cosine lower bound `exp (u ^ 2 / 3) ≤ cosh u` for `|u| ≤ 1`.
- `TauCeti.rademacherMoment_le_norm_toLp_one`,
  `TauCeti.khintchineUpperConst_le_sqrt_two_mul_sqrt`, `TauCeti.rademacherMoment_le_hitczenko`:
  universal upper bound `R_p(a) ≤ √2 * seqKFunctional 1 2 (√p) a`.
- `TauCeti.hitczenkoLowerConst_mul_seqKFunctional_le_rademacherMoment`,
  `TauCeti.hitczenko_rademacherMoment_bounds`, `TauCeti.hitczenko_rademacherMoment_fintype`:
  universal lower bound and two-sided Hitczenko equivalence on `Fin m → ℝ` and arbitrary
  `[Fintype ι]` index types.
- `TauCeti.rademacherMoment_fin_succ_cons`,
  `TauCeti.expect_abs_add_rademacher_rpow_eq_rademacherMoment`,
  `TauCeti.expect_abs_add_mul_rademacher_rpow_eq_rademacherMoment`: symmetric sign-splitting and
  constant-shift equivalence for `a₀ + ∑ i, ε_i a_i`.
- `TauCeti.hitczenko_fin4_witness_p2`, `TauCeti.hitczenko_fin4_witness_p4`,
  `TauCeti.not_exists_const_norm_toLp_one_le_mul_rademacherMoment_two`,
  `TauCeti.rademacherMoment_zero_zero`, `TauCeti.not_rademacherMoment_le_hitczenko_at_zero`:
  active `Fin 4 → ℝ` non-vacuity witnesses and sharpness counterexamples.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### 1. Universal constants, moment calculus, and hyperbolic cosine helpers -/

/-- Universal Hitczenko lower constant `1 / 218`. -/
def hitczenkoLowerConst : ℝ :=
  1 / 218

/-- Definitional formula for `TauCeti.hitczenkoLowerConst`. -/
theorem hitczenkoLowerConst_def : hitczenkoLowerConst = 1 / 218 :=
  rfl

/-- `TauCeti.hitczenkoLowerConst` is strictly positive. -/
theorem hitczenkoLowerConst_pos : 0 < hitczenkoLowerConst := by
  rw [hitczenkoLowerConst_def]
  norm_num

/-- Universal Hitczenko upper constant `√2`. -/
def hitczenkoUpperConst : ℝ :=
  Real.sqrt 2

/-- Definitional formula for `TauCeti.hitczenkoUpperConst`. -/
theorem hitczenkoUpperConst_def : hitczenkoUpperConst = Real.sqrt 2 :=
  rfl

/-- `TauCeti.hitczenkoUpperConst` is strictly positive. -/
theorem hitczenkoUpperConst_pos : 0 < hitczenkoUpperConst := by
  rw [hitczenkoUpperConst_def]
  positivity

section MomentCalculus

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]

/-- **Triangle inequality for Rademacher `p`-th moments (`1 ≤ p`).** For any finite family
`y, z : ι → E` in a seminormed additive commutative group, `rademacherMomentKhintchine p (y + z) ≤`
`rademacherMomentKhintchine p y + rademacherMomentKhintchine p z`. -/
theorem rademacherMoment_add_le_hitczenko {p : ℝ} (hp : 1 ≤ p) (y z : ι → E) :
    rademacherMomentKhintchine p (y + z) ≤
      rademacherMomentKhintchine p y + rademacherMomentKhintchine p z := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : (ι → ℤˣ) → ℝ := fun ε ↦ ‖∑ i, ε i • y i‖
  let g : (ι → ℤˣ) → ℝ := fun ε ↦ ‖∑ i, ε i • z i‖
  have hfg (ε : ι → ℤˣ) : ‖∑ i, ε i • (y + z) i‖ ≤ f ε + g ε := by
    have hsum : ∑ i, ε i • (y + z) i = (∑ i, ε i • y i) + ∑ i, ε i • z i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ smul_add (ε i) (y i) (z i)
    rw [hsum]
    exact norm_add_le _ _
  have hmink := Real.Lp_add_le_of_nonneg (s := (univ : Finset (ι → ℤˣ))) (f := f) (g := g) hp
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
  change (∑ ε : ι → ℤˣ, (f ε + g ε) ^ p) ^ (1 / p) ≤
      (∑ ε : ι → ℤˣ, f ε ^ p) ^ (1 / p) + (∑ ε : ι → ℤˣ, g ε ^ p) ^ (1 / p) at hmink
  have hcard : (0 : ℝ) < Fintype.card (ι → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have hcard_rpow : (0 : ℝ) < (Fintype.card (ι → ℤˣ) : ℝ) ^ (1 / p) := by positivity
  have hexp_le : (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (y + z) i‖ ^ p) ≤
      𝔼 ε : ι → ℤˣ, (f ε + g ε) ^ p :=
    expect_le_expect fun ε _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hfg ε) hp0.le
  have havg_add : (𝔼 ε : ι → ℤˣ, (f ε + g ε) ^ p) ^ p⁻¹ ≤
      (𝔼 ε : ι → ℤˣ, f ε ^ p) ^ p⁻¹ + (𝔼 ε : ι → ℤˣ, g ε ^ p) ^ p⁻¹ := by
    simp_rw [Fintype.expect_eq_sum_div_card, inv_eq_one_div]
    rw [Real.div_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hcard.le,
      Real.div_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcard.le,
      Real.div_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcard.le,
      ← add_div]
    exact div_le_div_of_nonneg_right hmink hcard_rpow.le
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine,
    rademacherMoment_def_khintchine]
  exact (Real.rpow_le_rpow (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hexp_le (inv_nonneg.2 hp0.le)).trans havg_add

/-- Coordinatewise sign-flip invariance of `rademacherMomentKhintchine`. -/
theorem rademacherMoment_smul_units (p : ℝ) (η : ι → ℤˣ) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ η i • y i) = rademacherMomentKhintchine p y := by
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine]
  congr 1
  refine Fintype.expect_equiv (Equiv.mulRight η) _ _ fun ε ↦ ?_
  have hsum : ∑ i, ε i • (η i • y i) = ∑ i, (ε * η) i • y i :=
    sum_congr rfl fun i _ ↦ smul_smul (ε i) (η i) (y i)
  rw [hsum]
  rfl

/-- Negating a family preserves its Rademacher `p`-th moment. -/
@[simp, grind =]
theorem rademacherMoment_neg_hitczenko (p : ℝ) (y : ι → E) :
    rademacherMomentKhintchine p (-y) = rademacherMomentKhintchine p y := by
  have hneg : (-y) = fun i ↦ (-1 : ℤˣ) • y i := by
    ext i
    simp [Units.smul_def]
  rw [hneg]
  exact rademacherMoment_smul_units p (fun _ ↦ -1) y

end MomentCalculus

/-- Sign-removal invariance
`rademacherMomentKhintchine p (fun i ↦ |a i|) = rademacherMomentKhintchine p a` for real
families. -/
theorem rademacherMoment_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (a : ι → ℝ) :
    rademacherMomentKhintchine p (fun i ↦ |a i|) = rademacherMomentKhintchine p a := by
  let η : ι → ℤˣ := fun i ↦ if 0 ≤ a i then 1 else -1
  have habs : (fun i ↦ |a i|) = fun i ↦ η i • a i := by
    ext i
    dsimp [η]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h), Units.smul_def]
  rw [habs]
  exact rademacherMoment_smul_units p η a

/-- Decreasing-rearrangement invariance
`rademacherMomentKhintchine p (absDescSort a) = rademacherMomentKhintchine p a`. -/
theorem rademacherMoment_absDescSort {m : ℕ} (p : ℝ) (a : Fin m → ℝ) :
    rademacherMomentKhintchine p (absDescSort a) = rademacherMomentKhintchine p a := by
  rw [absDescSort_def, rademacherMoment_comp_equiv_khintchine, rademacherMoment_abs]

private lemma one_add_sq_div_two_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have hnn : ∀ n : ℕ, 0 ≤ u ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := fun n ↦ by
    have hpow : 0 ≤ u ^ (2 * n) := (Even.mul_right even_two n).pow_nonneg u
    positivity
  have hle : ∑ n ∈ Finset.range 2, u ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) ≤ Real.cosh u :=
    sum_le_hasSum (Finset.range 2) (fun n _ ↦ hnn n) (Real.hasSum_cosh u)
  have hsum : ∑ n ∈ Finset.range 2, u ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) = 1 + u ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  exact hsum ▸ hle

private lemma exp_div_three_le_one_add_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 3) ≤ 1 + x / 2 := by
  have hexp_third : Real.exp (1 / 3) ≤ 3 / 2 := by
    have h3 : Real.exp (1 / 3) ^ 3 < (3 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      exact Real.exp_one_lt_three.trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 3 ≠ 0)).1 h3 |>.le
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 3 : ℝ))
    (sub_nonneg.2 hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one_div, Real.exp_zero, mul_one] at hconv
  calc Real.exp (x / 3)
      ≤ (1 - x) + x * Real.exp (1 / 3) := hconv
    _ ≤ (1 - x) + x * (3 / 2) := by gcongr
    _ = 1 + x / 2 := by ring

/-- Hyperbolic cosine lower bound `Real.exp (u ^ 2 / 3) ≤ Real.cosh u` for `|u| ≤ 1`. -/
theorem cosh_ge_exp_sq_div_three {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp (u ^ 2 / 3) ≤ Real.cosh u := by
  have hu2_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
  have hu2_le : u ^ 2 ≤ 1 := by
    have h := sq_le_sq' (by linarith [abs_le.1 hu]) (abs_le.1 hu).2
    simpa using h
  exact (exp_div_three_le_one_add_div_two hu2_nonneg hu2_le).trans (one_add_sq_div_two_le_cosh u)

/-! ### 2. Hitczenko upper bound (`R_p(a) ≤ √2 * seqKFunctional 1 2 (√p) a`) -/

/-- Every Rademacher `p`-th moment (`0 < p`) is bounded above by the `ℓ¹` norm of the family. -/
theorem rademacherMoment_le_norm_toLp_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherMomentKhintchine p y ≤ ‖WithLp.toLp 1 y‖ := by
  have hpt (ε : ι → ℤˣ) : ‖∑ i, ε i • y i‖ ≤ ‖WithLp.toLp 1 y‖ := by
    rw [PiLp.norm_eq_of_L1]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ by
      rw [PiLp.toLp_apply, norm_units_zsmul])
  have hpow : (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ≤ ‖WithLp.toLp 1 y‖ ^ p := by
    calc (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p)
        ≤ 𝔼 _ε : ι → ℤˣ, ‖WithLp.toLp 1 y‖ ^ p :=
          expect_le_expect fun ε _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt ε) hp.le
      _ = ‖WithLp.toLp 1 y‖ ^ p := expect_const univ_nonempty _
  rw [rademacherMoment_def_khintchine]
  calc (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ p⁻¹
      ≤ (‖WithLp.toLp 1 y‖ ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hpow (inv_nonneg.2 hp.le)
    _ = ‖WithLp.toLp 1 y‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- For `1 ≤ p`, the Khintchine upper constant satisfies `khintchineUpperConst p ≤ √2 * √p`. -/
theorem khintchineUpperConst_le_sqrt_two_mul_sqrt {p : ℝ} (hp : 1 ≤ p) :
    khintchineUpperConst p ≤ Real.sqrt 2 * Real.sqrt p := by
  rw [khintchineUpperConst_def]
  split_ifs with hp2
  · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.sqrt p := Real.one_le_sqrt.2 hp
    nlinarith
  · push Not at hp2
    have hceil : (⌈p / 2⌉₊ : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hbound : 2 * (⌈p / 2⌉₊ : ℝ) - 1 ≤ 2 * p := by linarith
    calc Real.sqrt (2 * (⌈p / 2⌉₊ : ℝ) - 1)
        ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt 2 * Real.sqrt p := Real.sqrt_mul zero_le_two p

/-- **Hitczenko upper bound:** for `1 ≤ p` and `a : Fin m → ℝ`,
`rademacherMomentKhintchine p a ≤ √2 * seqKFunctional 1 2 (√p) a`. -/
theorem rademacherMoment_le_hitczenko {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (a : Fin m → ℝ) :
    rademacherMomentKhintchine p a ≤ Real.sqrt 2 * seqKFunctional 1 2 (Real.sqrt p) a := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  rw [mul_comm, ← div_le_iff₀ hsqrt2_pos]
  refine (le_seqKFunctional_iff (Real.sqrt_nonneg p)).2 fun b c hbc ↦ ?_
  rw [div_le_iff₀ hsqrt2_pos]
  have htri : rademacherMomentKhintchine p a ≤
      rademacherMomentKhintchine p b + rademacherMomentKhintchine p c := by
    simpa [hbc] using rademacherMoment_add_le_hitczenko hp b c
  have hb : rademacherMomentKhintchine p b ≤ ‖WithLp.toLp 1 b‖ :=
    rademacherMoment_le_norm_toLp_one hp0 b
  have hc : rademacherMomentKhintchine p c ≤ Real.sqrt 2 * Real.sqrt p * ‖WithLp.toLp 2 c‖ :=
    (rademacherMoment_le_khintchineUpperConst_mul_norm_toLp_two hp c).trans
      (mul_le_mul_of_nonneg_right (khintchineUpperConst_le_sqrt_two_mul_sqrt hp) (norm_nonneg _))
  calc rademacherMomentKhintchine p a
      ≤ rademacherMomentKhintchine p b + rademacherMomentKhintchine p c := htri
    _ ≤ ‖WithLp.toLp 1 b‖ + Real.sqrt 2 * Real.sqrt p * ‖WithLp.toLp 2 c‖ := add_le_add hb hc
    _ ≤ Real.sqrt 2 * ‖WithLp.toLp 1 b‖ + Real.sqrt 2 * (Real.sqrt p * ‖WithLp.toLp 2 c‖) := by
        refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) hsqrt2_ge) ?_
        rw [mul_assoc]
    _ = (‖WithLp.toLp 1 b‖ + Real.sqrt p * ‖WithLp.toLp 2 c‖) * Real.sqrt 2 := by ring

/-! ### 3. Hitczenko lower bound via head splitting and exponential Paley--Zygmund -/

private lemma abs_rpow_le_half_add_sub {p : ℝ} (hp : 1 ≤ p) (A B : ℝ) :
    |A| ^ p ≤ (|A + B| ^ p + |A - B| ^ p) / 2 := by
  have htri : |A| ≤ (1 / 2 : ℝ) * |A + B| + (1 / 2 : ℝ) * |A - B| := by
    have h2A : 2 * |A| ≤ |A + B| + |A - B| := by
      calc 2 * |A| = |2 * A| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ = |(A + B) + (A - B)| := by congr 1; ring
        _ ≤ |A + B| + |A - B| := abs_add_le _ _
    linarith
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.2 (abs_nonneg (A + B)))
    (Set.mem_Ici.2 (abs_nonneg (A - B))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  calc |A| ^ p
      ≤ ((1 / 2 : ℝ) * |A + B| + (1 / 2 : ℝ) * |A - B|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg A) htri hp0
    _ ≤ (1 / 2 : ℝ) * |A + B| ^ p + (1 / 2 : ℝ) * |A - B| ^ p := hconv
    _ = (|A + B| ^ p + |A - B| ^ p) / 2 := by ring

private lemma head_sum_le_two_mul_rademacherMoment {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (a : Fin m → ℝ) (ha0 : ∀ i, 0 ≤ a i) :
    (∑ i : Fin m, if (i : ℕ) < Nat.floor p then a i else 0) ≤
      2 * rademacherMomentKhintchine p a := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set k : ℕ := Nat.floor p
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k
  let A : ℝ := ∑ i : Fin m, if (i : ℕ) < k then a i else 0
  have hA_eq : A = ∑ i ∈ s, a i := by
    dsimp [A, s]
    rw [Finset.sum_filter]
  have hA_nonneg : 0 ≤ A := sum_nonneg fun i _ ↦ by split_ifs; exacts [ha0 i, le_rfl]
  let flipTail : (Fin m → ℤˣ) ≃ (Fin m → ℤˣ) :=
    { toFun := fun ε i ↦ if (i : ℕ) < k then ε i else -ε i
      invFun := fun ε i ↦ if (i : ℕ) < k then ε i else -ε i
      left_inv := fun ε ↦ by ext i; dsimp; split_ifs <;> simp
      right_inv := fun ε ↦ by ext i; dsimp; split_ifs <;> simp }
  let E : Finset (Fin m → ℤˣ) := Finset.univ.filter fun ε ↦ ∀ i ∈ s, ε i = 1
  have hE_ne : E.Nonempty := ⟨fun _ ↦ 1, Finset.mem_filter.2 ⟨mem_univ _, fun _ _ ↦ rfl⟩⟩
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.2 hE_ne.card_pos
  have hflip_mem {ε : Fin m → ℤˣ} (hε : ε ∈ E) : flipTail ε ∈ E := by
    refine Finset.mem_filter.2 ⟨mem_univ _, fun i hi ↦ ?_⟩
    have hik : (i : ℕ) < k := (Finset.mem_filter.1 hi).2
    simp [flipTail, hik, (Finset.mem_filter.1 hε).2 i hi]
  have hflip_invol (ε : Fin m → ℤˣ) : flipTail (flipTail ε) = ε := by
    ext i; dsimp [flipTail]; split_ifs <;> simp
  let S : (Fin m → ℤˣ) → ℝ := fun ε ↦ ∑ i : Fin m, (ε i : ℝ) * a i
  have hflip_sum : ∑ ε ∈ E, |S ε| ^ p = ∑ ε ∈ E, |S (flipTail ε)| ^ p := by
    refine Finset.sum_bij (fun ε _ ↦ flipTail ε) (fun _ h ↦ hflip_mem h) ?_ ?_ ?_
    · intro ε₁ _ ε₂ _ h; exact flipTail.injective h
    · intro ε hε
      refine ⟨flipTail ε, hflip_mem hε, hflip_invol ε⟩
    · intro ε _; rw [hflip_invol]
  have hpoint {ε : Fin m → ℤˣ} (hε : ε ∈ E) :
      A ^ p ≤ (|S ε| ^ p + |S (flipTail ε)| ^ p) / 2 := by
    let B : ℝ := ∑ i ∈ sᶜ, (ε i : ℝ) * a i
    have hS1 : S ε = A + B := by
      dsimp [S, B]
      rw [← Finset.sum_add_sum_compl s (fun i ↦ (ε i : ℝ) * a i), hA_eq]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hε).2 i hi, Units.val_one, Int.cast_one, one_mul]
    have hS2 : S (flipTail ε) = A - B := by
      dsimp [S, B]
      rw [← Finset.sum_add_sum_compl s (fun i ↦ (flipTail ε i : ℝ) * a i), hA_eq, sub_eq_add_neg]
      congr 1
      · refine sum_congr rfl fun i hi ↦ ?_
        have hmem : flipTail ε i = 1 := (Finset.mem_filter.1 (hflip_mem hε)).2 i hi
        rw [hmem, Units.val_one, Int.cast_one, one_mul]
      · rw [← sum_neg_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        have hnot : ¬ ((i : ℕ) < k) := fun h ↦ by
          have : i ∈ s := Finset.mem_filter.2 ⟨mem_univ i, h⟩
          exact (Finset.mem_compl.1 hi) this
        have hft : flipTail ε i = -ε i := by
          dsimp [flipTail]
          exact ite_eq_right_iff.2 fun h ↦ absurd h hnot
        rw [hft, Units.val_neg, Int.cast_neg, neg_mul]
    calc A ^ p = |A| ^ p := by rw [abs_of_nonneg hA_nonneg]
      _ ≤ (|A + B| ^ p + |A - B| ^ p) / 2 := abs_rpow_le_half_add_sub hp A B
      _ = (|S ε| ^ p + |S (flipTail ε)| ^ p) / 2 := by rw [hS1, hS2]
  have hsum_E_ge : (E.card : ℝ) * A ^ p ≤ ∑ ε ∈ E, |S ε| ^ p := by
    have havg : (E.card : ℝ) * A ^ p ≤ ∑ ε ∈ E, (|S ε| ^ p + |S (flipTail ε)| ^ p) / 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun ε hε ↦ hpoint hε
    have hrhs_eq : ∑ ε ∈ E, (|S ε| ^ p + |S (flipTail ε)| ^ p) / 2 = ∑ ε ∈ E, |S ε| ^ p := by
      simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← hflip_sum]
      ring
    linarith
  have hsum_all_ge : (E.card : ℝ) * A ^ p ≤ ∑ ε : Fin m → ℤˣ, |S ε| ^ p :=
    hsum_E_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hs_card : s.card ≤ k := by
    have hinj :
        Function.Injective (fun x : s ↦ (⟨(x.val : ℕ),
            (Finset.mem_filter.1 x.property).2⟩ : Fin k)) :=
      fun x y h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hcard_le : Fintype.card (Fin m → ℤˣ) ≤ 2 ^ s.card * E.card := by
    let g : (s → ℤˣ) × E → (Fin m → ℤˣ) :=
      fun ⟨η, ε⟩ i ↦ if hi : i ∈ s then η ⟨i, hi⟩ else ε.val i
    have hsurj : Function.Surjective g := by
      intro ω
      refine ⟨(fun x ↦ ω x.val, ⟨fun i ↦ if i ∈ s then 1 else ω i,
        Finset.mem_filter.2 ⟨mem_univ _, fun i hi ↦ ite_eq_left_iff.2 fun h ↦ absurd hi h⟩⟩), ?_⟩
      ext i
      dsimp [g]
      split_ifs <;> rfl
    have hle := Fintype.card_le_of_surjective g hsurj
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      show Fintype.card ℤˣ = 2 by decide] using hle
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have hexp_ge : A ^ p / (2 : ℝ) ^ s.card ≤ rademacherMomentKhintchine p a ^ p := by
    rw [rademacherMoment_rpow_khintchine hp0.ne', Fintype.expect_eq_sum_div_card]
    have hrw : (∑ ε : Fin m → ℤˣ, ‖∑ i, ε i • a i‖ ^ p) = ∑ ε : Fin m → ℤˣ, |S ε| ^ p :=
      sum_congr rfl fun ε _ ↦ by simp [S, Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul]
    rw [hrw]
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s.card := by positivity
    have hdenom : (Fintype.card (Fin m → ℤˣ) : ℝ) ≤ (2 : ℝ) ^ s.card * E.card := by
      exact_mod_cast hcard_le
    calc A ^ p / (2 : ℝ) ^ s.card
        = (E.card : ℝ) * A ^ p / ((2 : ℝ) ^ s.card * E.card) := by
            field_simp [hE_pos.ne', h2s_pos.ne']
      _ ≤ (E.card : ℝ) * A ^ p / (Fintype.card (Fin m → ℤˣ) : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hA_nonneg _))
            hcard_pos hdenom
      _ ≤ (∑ ε : Fin m → ℤˣ, |S ε| ^ p) / (Fintype.card (Fin m → ℤˣ) : ℝ) :=
          div_le_div_of_nonneg_right hsum_all_ge hcard_pos.le
  have h2_le : (2 : ℝ) ^ s.card ≤ (2 : ℝ) ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      ((Nat.cast_le.2 hs_card).trans (Nat.floor_le hp0.le))
  have hpow_le : (A / 2) ^ p ≤ rademacherMomentKhintchine p a ^ p := by
    calc (A / 2) ^ p
        = A ^ p / (2 : ℝ) ^ p := Real.div_rpow hA_nonneg zero_le_two p
      _ ≤ A ^ p / (2 : ℝ) ^ s.card :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hA_nonneg p) (by positivity) h2_le
      _ ≤ rademacherMomentKhintchine p a ^ p := hexp_ge
  have hdiv : A / 2 ≤ rademacherMomentKhintchine p a :=
    (Real.rpow_le_rpow_iff (div_nonneg hA_nonneg zero_le_two)
      (rademacherMoment_nonneg_khintchine p a) hp0).1 hpow_le
  linarith

private lemma rademacherMoment_tail_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (k : ℕ) (a : Fin m → ℝ) :
    rademacherMomentKhintchine p (fun i : Fin m ↦ if k ≤ (i : ℕ) then a i else 0) ≤
      rademacherMomentKhintchine p a := by
  let aTail : Fin m → ℝ := fun i ↦ if k ≤ (i : ℕ) then a i else 0
  let η : Fin m → ℤˣ := fun i ↦ if k ≤ (i : ℕ) then 1 else -1
  let aFlip : Fin m → ℝ := fun i ↦ η i • a i
  have hhalf : aTail = fun i ↦ (1 / 2 : ℝ) • (a + aFlip) i := by
    ext i
    dsimp [aTail, aFlip, η]
    split_ifs with h
    · simp; ring
    · simp [Units.smul_def]
  have hsmul : rademacherMomentKhintchine p aTail =
      (1 / 2 : ℝ) * rademacherMomentKhintchine p (a + aFlip) := by
    rw [hhalf, rademacherMoment_smul_khintchine (zero_lt_one.trans_le hp) (1 / 2 : ℝ) (a + aFlip),
      Real.norm_of_nonneg (by norm_num)]
  have hadd : rademacherMomentKhintchine p (a + aFlip) ≤
      rademacherMomentKhintchine p a + rademacherMomentKhintchine p aFlip :=
    rademacherMoment_add_le_hitczenko hp a aFlip
  have hflip : rademacherMomentKhintchine p aFlip = rademacherMomentKhintchine p a :=
    rademacherMoment_smul_units p η a
  linarith

private lemma expect_prod_units_int {m : ℕ} (g : Fin m → ℤˣ → ℝ) :
    (𝔼 ε : Fin m → ℤˣ, ∏ i : Fin m, g i (ε i)) = ∏ i : Fin m, 𝔼 u : ℤˣ, g i u := by
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum g]
  have hcard : (Fintype.card (Fin m → ℤˣ) : ℝ) = ∏ _i : Fin m, (Fintype.card ℤˣ : ℝ) := by
    rw [Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← Finset.prod_div_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card]

private lemma expect_exp_mul_sum_units_eq_prod_cosh {m : ℕ} (t : ℝ) (b : Fin m → ℝ) :
    (𝔼 ε : Fin m → ℤˣ, Real.exp (t * ∑ i, (ε i : ℝ) * b i)) =
      ∏ i : Fin m, Real.cosh (t * b i) := by
  have hexp (ε : Fin m → ℤˣ) :
      Real.exp (t * ∑ i, (ε i : ℝ) * b i) = ∏ i : Fin m, Real.exp ((ε i : ℝ) * (t * b i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ by ring_nf
  rw [expect_congr rfl fun ε _ ↦ hexp ε,
    expect_prod_units_int (fun i u ↦ Real.exp ((u : ℝ) * (t * b i)))]
  refine prod_congr rfl fun i _ ↦ ?_
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [Fintype.expect_eq_sum_div_card, show Fintype.card ℤˣ = 2 by decide, univ_units_int,
    sum_pair hne, Real.cosh_eq]
  have h1 : (((1 : ℤˣ) : ℤ) : ℝ) = 1 := by norm_num
  have hm1 : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by norm_num
  rw [h1, hm1, one_mul, neg_one_mul]
  rfl

private lemma paley_zygmund_lower_tail_of_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Y : Ω → ℝ) {μ M : ℝ} (hμ_pos : 0 < μ) (hμ : μ ≤ 𝔼 ω, Y ω)
    (hM : (𝔼 ω, Y ω ^ 2) ≤ M) :
    (1 / 4 : ℝ) * (μ ^ 2 / M) ≤ 𝔼 ω, if μ / 2 ≤ Y ω then (1 : ℝ) else 0 := by
  let ind : Ω → ℝ := fun ω ↦ if μ / 2 ≤ Y ω then (1 : ℝ) else 0
  have hind_nn (ω : Ω) : 0 ≤ ind ω := by dsimp [ind]; split_ifs <;> norm_num
  have hind_sq (ω : Ω) : ind ω ^ 2 = ind ω := by dsimp [ind]; split_ifs <;> norm_num
  have hpt (ω : Ω) : Y ω ≤ μ / 2 + Y ω * ind ω := by
    dsimp [ind]
    split_ifs with h
    · linarith
    · linarith [not_le.1 h]
  have hsplit : (𝔼 ω, Y ω) ≤ μ / 2 + 𝔼 ω, Y ω * ind ω := by
    calc (𝔼 ω, Y ω) ≤ 𝔼 ω, (μ / 2 + Y ω * ind ω) := expect_le_expect fun ω _ ↦ hpt ω
      _ = μ / 2 + 𝔼 ω, Y ω * ind ω := by rw [expect_add_distrib, expect_const univ_nonempty]
  have hhalf : μ / 2 ≤ 𝔼 ω, Y ω * ind ω := by linarith
  have hcs_sum := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) Y ind
  have hcs : (𝔼 ω, Y ω * ind ω) ^ 2 ≤ (𝔼 ω, Y ω ^ 2) * (𝔼 ω, ind ω) := by
    have hsq_ind : (𝔼 ω, ind ω ^ 2) = 𝔼 ω, ind ω := expect_congr rfl fun ω _ ↦ hind_sq ω
    rw [← hsq_ind, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
  have hEind_nn : 0 ≤ 𝔼 ω, ind ω := expect_nonneg fun ω _ ↦ hind_nn ω
  have hprod : (μ / 2) ^ 2 ≤ M * (𝔼 ω, ind ω) := by
    calc (μ / 2) ^ 2 ≤ (𝔼 ω, Y ω * ind ω) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhalf 2
      _ ≤ (𝔼 ω, Y ω ^ 2) * (𝔼 ω, ind ω) := hcs
      _ ≤ M * (𝔼 ω, ind ω) := mul_le_mul_of_nonneg_right hM hEind_nn
  have hM_pos : 0 < M := by
    by_contra! hM0
    have hle0 : M * (𝔼 ω, ind ω) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0 hEind_nn
    have hpos : 0 < (μ / 2) ^ 2 := by positivity
    linarith
  calc (1 / 4 : ℝ) * (μ ^ 2 / M) = (μ / 2) ^ 2 / M := by ring
    _ ≤ 𝔼 ω, ind ω := (div_le_iff₀ hM_pos).2 (by linarith)

private lemma exp_tail_mgf_bounds {m : ℕ} {p σ : ℝ} (hp : 0 < p) (hσ_pos : 0 < σ)
    {b : Fin m → ℝ} (hb_sq : ∑ i : Fin m, b i ^ 2 = σ ^ 2)
    (hb_bound : ∀ i : Fin m, |(Real.sqrt p / σ) * b i| ≤ 1) :
    let t : ℝ := Real.sqrt p / σ
    let S : (Fin m → ℤˣ) → ℝ := fun ε ↦ ∑ i : Fin m, (ε i : ℝ) * b i
    Real.exp (p / 3) ≤ (𝔼 ε : Fin m → ℤˣ, Real.exp (t * S ε)) ∧
      (𝔼 ε : Fin m → ℤˣ, Real.exp (t * S ε) ^ 2) ≤ Real.exp (2 * p) := by
  intro t S
  refine ⟨?_, ?_⟩
  · have hsum_eq : ∑ i : Fin m, (t * b i) ^ 2 / 3 = p / 3 := by
      calc ∑ i : Fin m, (t * b i) ^ 2 / 3
          = (t ^ 2 / 3) * ∑ i : Fin m, b i ^ 2 := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
        _ = (t ^ 2 / 3) * σ ^ 2 := by rw [hb_sq]
        _ = p / 3 := by
            dsimp [t]; rw [div_pow, Real.sq_sqrt hp.le]; field_simp [hσ_pos.ne']
    calc Real.exp (p / 3)
        = Real.exp (∑ i : Fin m, (t * b i) ^ 2 / 3) := by rw [hsum_eq]
      _ = ∏ i : Fin m, Real.exp ((t * b i) ^ 2 / 3) := Real.exp_sum _ _
      _ ≤ ∏ i : Fin m, Real.cosh (t * b i) :=
          prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
            cosh_ge_exp_sq_div_three (hb_bound i)
      _ = 𝔼 ε : Fin m → ℤˣ, Real.exp (t * S ε) :=
          (expect_exp_mul_sum_units_eq_prod_cosh t b).symm
  · have hsq_exp (ε : Fin m → ℤˣ) : Real.exp (t * S ε) ^ 2 = Real.exp ((2 * t) * S ε) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hsum_eq : ∑ i : Fin m, (2 * t * b i) ^ 2 / 2 = 2 * p := by
      calc ∑ i : Fin m, (2 * t * b i) ^ 2 / 2
          = (2 * t ^ 2) * ∑ i : Fin m, b i ^ 2 := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
        _ = (2 * t ^ 2) * σ ^ 2 := by rw [hb_sq]
        _ = 2 * p := by
            dsimp [t]; rw [div_pow, Real.sq_sqrt hp.le]; field_simp [hσ_pos.ne']
    simp_rw [hsq_exp]
    rw [expect_exp_mul_sum_units_eq_prod_cosh (2 * t) b]
    calc ∏ i : Fin m, Real.cosh (2 * t * b i)
        ≤ ∏ i : Fin m, Real.exp ((2 * t * b i) ^ 2 / 2) :=
          prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun i _ ↦
            Real.cosh_le_exp_half_sq _
      _ = Real.exp (∑ i : Fin m, (2 * t * b i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * p) := by rw [hsum_eq]

private lemma exp_tail_paleyZygmund_lower {m : ℕ} {p σ : ℝ} (hp5 : 5 < p) (hσ_pos : 0 < σ)
    {aTail : Fin m → ℝ} (haTail_sq : ∑ i : Fin m, aTail i ^ 2 = σ ^ 2)
    (hta_abs : ∀ i : Fin m, |(Real.sqrt p / σ) * aTail i| ≤ 1) :
    Real.sqrt p * σ ≤ 216 * rademacherMomentKhintchine p aTail := by
  have hp : 1 ≤ p := by linarith
  set t : ℝ := Real.sqrt p / σ
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.2 (by linarith)) hσ_pos
  let S : (Fin m → ℤˣ) → ℝ := fun ε ↦ ∑ i : Fin m, (ε i : ℝ) * aTail i
  obtain ⟨hmgf_lo, hmgf_hi⟩ := exp_tail_mgf_bounds (by linarith) hσ_pos haTail_sq hta_abs
  have hpz := paley_zygmund_lower_tail_of_nonneg (fun ε ↦ Real.exp (t * S ε))
    (Real.exp_pos (p / 3)) hmgf_lo hmgf_hi
  have hprob_eq : (1 / 4 : ℝ) * (Real.exp (p / 3) ^ 2 / Real.exp (2 * p)) =
      (1 / 4 : ℝ) * Real.exp (-4 * p / 3) := by
    congr 1; rw [← Real.exp_natCast_mul, ← Real.exp_sub]; congr 1; push_cast; ring
  rw [hprob_eq] at hpz
  have hlog2 : Real.log 2 < p / 6 := by have h := Real.log_two_lt_d9; linarith
  have hevent (ε : Fin m → ℤˣ) (hε : Real.exp (p / 3) / 2 ≤ Real.exp (t * S ε)) :
      Real.sqrt p * σ / 6 ≤ |S ε| := by
    have hlog_eq : Real.exp (p / 3) / 2 = Real.exp (p / 3 - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log zero_lt_two]
    rw [hlog_eq, Real.exp_le_exp] at hε
    have htS : p / 6 ≤ t * S ε := by linarith
    have hS_ge : (p / 6) / t ≤ S ε := (div_le_iff₀' ht_pos).2 htS
    have hrhs : (p / 6) / t = Real.sqrt p * σ / 6 := by
      dsimp [t]
      have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      field_simp [hsp, hσ_pos.ne']
      rw [Real.sq_sqrt (by linarith)]
    exact (hrhs ▸ hS_ge).trans (le_abs_self _)
  have hmom_p :
      (Real.sqrt p * σ / 6) ^ p * (𝔼 ε : Fin m → ℤˣ,
          if Real.exp (p / 3) / 2 ≤ Real.exp (t * S ε) then (1 : ℝ) else 0) ≤
        rademacherMomentKhintchine p aTail ^ p := by
    rw [rademacherMoment_rpow_khintchine (by linarith : p ≠ 0), mul_expect]
    refine expect_le_expect fun ε _ ↦ ?_
    have hnorm : ‖∑ i : Fin m, ε i • aTail i‖ = |S ε| := by
      simp [S, Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul]
    rw [hnorm]
    split_ifs with hε
    · rw [mul_one]; exact Real.rpow_le_rpow (by positivity) (hevent ε hε) (by linarith)
    · rw [mul_zero]; exact Real.rpow_nonneg (abs_nonneg _) p
  have hpow_tail :
      ((1 / 4 : ℝ) * Real.exp (-4 / 3) * (Real.sqrt p * σ / 6)) ^ p ≤
        rademacherMomentKhintchine p aTail ^ p := by
    have h14 : (1 / 4 : ℝ) ^ p ≤ 1 / 4 :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp |>.trans_eq
        (Real.rpow_one _)
    have hexp_mul : Real.exp (-4 / 3) ^ p = Real.exp (-4 * p / 3) := by
      rw [← Real.exp_mul]; congr 1; ring
    calc ((1 / 4 : ℝ) * Real.exp (-4 / 3) * (Real.sqrt p * σ / 6)) ^ p
        = ((1 / 4 : ℝ) ^ p * Real.exp (-4 / 3) ^ p) * (Real.sqrt p * σ / 6) ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (Real.exp_pos _).le]
      _ ≤ ((1 / 4 : ℝ) * Real.exp (-4 * p / 3)) * (Real.sqrt p * σ / 6) ^ p := by
          rw [hexp_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h14 (Real.exp_pos _).le) (by positivity)
      _ ≤ (𝔼 ε : Fin m → ℤˣ,
            if Real.exp (p / 3) / 2 ≤ Real.exp (t * S ε) then (1 : ℝ) else 0) *
          (Real.sqrt p * σ / 6) ^ p :=
          mul_le_mul_of_nonneg_right hpz (by positivity)
      _ = (Real.sqrt p * σ / 6) ^ p * (𝔼 ε : Fin m → ℤˣ,
            if Real.exp (p / 3) / 2 ≤ Real.exp (t * S ε) then (1 : ℝ) else 0) :=
          mul_comm _ _
      _ ≤ rademacherMomentKhintchine p aTail ^ p := hmom_p
  have hlin_tail :
      (1 / 4 : ℝ) * Real.exp (-4 / 3) * (Real.sqrt p * σ / 6) ≤
        rademacherMomentKhintchine p aTail :=
    (Real.rpow_le_rpow_iff (by positivity) (rademacherMoment_nonneg_khintchine p aTail)
      (by linarith)).1 hpow_tail
  have hexp_inv : (1 / 9 : ℝ) ≤ Real.exp (-4 / 3) := by
    have h9 : Real.exp (4 / 3) ≤ 9 := by
      calc Real.exp (4 / 3) ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
        _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
            (Real.exp_pos _).le (by norm_num)
        _ = 9 := by norm_num
    rw [show (-4 / 3 : ℝ) = -(4 / 3) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) h9
  calc Real.sqrt p * σ
      = 216 * ((1 / 4 : ℝ) * (1 / 9) * (Real.sqrt p * σ / 6)) := by ring
    _ ≤ 216 * ((1 / 4 : ℝ) * Real.exp (-4 / 3) * (Real.sqrt p * σ / 6)) := by gcongr
    _ ≤ 216 * rademacherMomentKhintchine p aTail := by gcongr

private lemma sqrt_p_mul_tail_l2_le_of_five_lt {m : ℕ} {p : ℝ} (hp5 : 5 < p)
    {a : Fin m → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    Real.sqrt p * Real.sqrt (∑ i : Fin m, if Nat.floor p ≤ (i : ℕ) then a i ^ 2 else 0) ≤
      216 * rademacherMomentKhintchine p a := by
  have hp : 1 ≤ p := by linarith
  set k : ℕ := Nat.floor p
  let aTail : Fin m → ℝ := fun i ↦ if k ≤ (i : ℕ) then a i else 0
  set σ : ℝ := Real.sqrt (∑ i : Fin m, aTail i ^ 2)
  have hσ_eq : σ = Real.sqrt (∑ i : Fin m, if k ≤ (i : ℕ) then a i ^ 2 else 0) := by
    simp only [σ, aTail, ite_pow, zero_pow two_ne_zero]
  have haTail_sq : ∑ i : Fin m, aTail i ^ 2 = σ ^ 2 :=
    (Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hR_tail : rademacherMomentKhintchine p aTail ≤ rademacherMomentKhintchine p a :=
    rademacherMoment_tail_le hp k a
  rw [← hσ_eq]
  by_cases h4R : Real.sqrt p * σ ≤ 4 * rademacherMomentKhintchine p a
  · exact h4R.trans (by linarith [rademacherMoment_nonneg_khintchine p a])
  · push Not at h4R
    have hσ_pos : 0 < σ := by
      by_contra! hσ0
      have hle0 : Real.sqrt p * σ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg p) hσ0
      linarith [rademacherMoment_nonneg_khintchine p a]
    have hk_pos : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hk_lt_m : k < m := by
      by_contra! hm_le
      have hzero : ∑ i : Fin m, aTail i ^ 2 = 0 := sum_eq_zero fun i _ ↦ by
        have : ¬ (k ≤ (i : ℕ)) := fun hki ↦ by omega
        simp [aTail, this]
      have hσz : σ = 0 := by dsimp [σ]; rw [hzero, Real.sqrt_zero]
      linarith
    have hhead : (∑ i : Fin m, if (i : ℕ) < k then a i else 0) ≤
        2 * rademacherMomentKhintchine p a :=
      head_sum_le_two_mul_rademacherMoment hp a ha0
    let sHead : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k
    have hsHead_card : sHead.card = k := by
      have heq : sHead = Finset.univ.map (Fin.castLEEmb hk_lt_m.le) := by
        ext j
        simp only [sHead, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have ha_tail_le (i : Fin m) : aTail i ≤ 2 * rademacherMomentKhintchine p a / k := by
      dsimp [aTail]
      split_ifs with hi
      · rw [le_div_iff₀ hk_real_pos, mul_comm]
        calc (k : ℝ) * a i
            = ∑ _j ∈ sHead, a i := by rw [Finset.sum_const, hsHead_card, nsmul_eq_mul]
          _ ≤ ∑ j ∈ sHead, a j :=
              sum_le_sum fun j hj ↦ ha (Fin.le_def.2 ((Finset.mem_filter.1 hj).2.le.trans hi))
          _ = ∑ j : Fin m, if (j : ℕ) < k then a j else 0 := by rw [Finset.sum_filter]
          _ ≤ 2 * rademacherMomentKhintchine p a := hhead
      · exact div_nonneg
          (mul_nonneg zero_le_two (rademacherMoment_nonneg_khintchine p a)) hk_real_pos.le
    set t : ℝ := Real.sqrt p / σ
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.2 (by linarith)) hσ_pos
    have hta_abs (i : Fin m) : |t * aTail i| ≤ 1 := by
      have hnn : 0 ≤ t * aTail i :=
        mul_nonneg ht_pos.le (by dsimp [aTail]; split_ifs; exacts [ha0 i, le_rfl])
      rw [abs_of_nonneg hnn]
      have hp_lt_2k : p < 2 * (k : ℝ) := by
        have hp_lt : p < (k : ℝ) + 1 := Nat.lt_floor_add_one p
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        linarith
      exact (calc t * aTail i ≤ t * (2 * rademacherMomentKhintchine p a / k) :=
            mul_le_mul_of_nonneg_left (ha_tail_le i) ht_pos.le
        _ < t * ((Real.sqrt p * σ / 2) / k) := by gcongr; linarith
        _ = p / (2 * (k : ℝ)) := by
            dsimp [t]
            calc (Real.sqrt p / σ) * (Real.sqrt p * σ / 2 / ↑k)
                = (Real.sqrt p * Real.sqrt p) * σ / (2 * σ * ↑k) := by ring
              _ = p / (2 * (k : ℝ)) := by
                  rw [Real.mul_self_sqrt (by linarith)]
                  field_simp [hσ_pos.ne', hk_real_pos.ne']
        _ < 1 := (div_lt_one (by positivity)).2 hp_lt_2k).le
    exact (exp_tail_paleyZygmund_lower hp5 hσ_pos haTail_sq hta_abs).trans
      (mul_le_mul_of_nonneg_left hR_tail (by norm_num))

private lemma sqrt_p_mul_tail_l2_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {a : Fin m → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    Real.sqrt p * Real.sqrt (∑ i : Fin m, if Nat.floor p ≤ (i : ℕ) then a i ^ 2 else 0) ≤
      216 * rademacherMomentKhintchine p a := by
  by_cases hp5 : p ≤ 5
  · set k : ℕ := Nat.floor p
    let aTail : Fin m → ℝ := fun i ↦ if k ≤ (i : ℕ) then a i else 0
    set σ : ℝ := Real.sqrt (∑ i : Fin m, aTail i ^ 2)
    have hσ_eq : σ = Real.sqrt (∑ i : Fin m, if k ≤ (i : ℕ) then a i ^ 2 else 0) := by
      simp only [σ, aTail, ite_pow, zero_pow two_ne_zero]
    have hR_tail : rademacherMomentKhintchine p aTail ≤ rademacherMomentKhintchine p a :=
      rademacherMoment_tail_le hp k a
    have hσ_eq_R2 : rademacherSecondMoment aTail = σ := by
      rw [rademacherSecondMoment_eq_norm_toLp_two ℝ, PiLp.norm_eq_of_L2]
      congr 1; exact sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    have hσ_le : σ ≤ Real.sqrt 2 * rademacherMomentKhintchine p a := by
      have h1 := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one aTail
      rw [hσ_eq_R2, one_div, inv_mul_le_iff₀ (Real.sqrt_pos.2 two_pos)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((rademacherMoment_mono zero_lt_one hp aTail).trans hR_tail)
        (Real.sqrt_nonneg 2))
    have hsqrt_le : Real.sqrt p * Real.sqrt 2 ≤ 216 := by
      rw [← Real.sqrt_mul (zero_le_one.trans hp)]
      refine (Real.sqrt_le_sqrt (show p * 2 ≤ 10 by linarith)).trans ?_
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 216)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [← hσ_eq]
    calc Real.sqrt p * σ ≤ Real.sqrt p * (Real.sqrt 2 * rademacherMomentKhintchine p a) :=
          mul_le_mul_of_nonneg_left hσ_le (Real.sqrt_nonneg p)
      _ = (Real.sqrt p * Real.sqrt 2) * rademacherMomentKhintchine p a := by ring
      _ ≤ 216 * rademacherMomentKhintchine p a :=
          mul_le_mul_of_nonneg_right hsqrt_le (rademacherMoment_nonneg_khintchine p a)
  · exact sqrt_p_mul_tail_l2_le_of_five_lt (not_le.1 hp5) ha ha0

/-- **Hitczenko lower bound:** for `1 ≤ p` and `a : Fin m → ℝ`,
`hitczenkoLowerConst * seqKFunctional 1 2 (√p) a ≤ rademacherMomentKhintchine p a`. -/
theorem hitczenkoLowerConst_mul_seqKFunctional_le_rademacherMoment {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (a : Fin m → ℝ) :
    hitczenkoLowerConst * seqKFunctional 1 2 (Real.sqrt p) a ≤ rademacherMomentKhintchine p a := by
  let a' : Fin m → ℝ := absDescSort a
  have ha' : Antitone a' := antitone_absDescSort a
  have ha'0 : ∀ i, 0 ≤ a' i := absDescSort_nonneg a
  have hhead : (∑ i : Fin m, if (i : ℕ) < Nat.floor p then a' i else 0) ≤
      2 * rademacherMomentKhintchine p a' :=
    head_sum_le_two_mul_rademacherMoment hp a' ha'0
  have htail : Real.sqrt p *
      Real.sqrt (∑ i : Fin m, if Nat.floor p ≤ (i : ℕ) then a' i ^ 2 else 0) ≤
      216 * rademacherMomentKhintchine p a' :=
    sqrt_p_mul_tail_l2_le hp ha' ha'0
  have hK : seqKFunctional 1 2 (Real.sqrt p) a ≤ 218 * rademacherMomentKhintchine p a := by
    calc seqKFunctional 1 2 (Real.sqrt p) a
        ≤ holmstedtOneTwoExpr p a := (seqKFunctional_one_two_equiv hp a).1
      _ = (∑ i : Fin m, if (i : ℕ) < Nat.floor p then a' i else 0) +
            Real.sqrt p *
              Real.sqrt (∑ i : Fin m, if Nat.floor p ≤ (i : ℕ) then a' i ^ 2 else 0) :=
          holmstedtOneTwoExpr_def p a
      _ ≤ 2 * rademacherMomentKhintchine p a' + 216 * rademacherMomentKhintchine p a' :=
          add_le_add hhead htail
      _ = 218 * rademacherMomentKhintchine p a := by rw [rademacherMoment_absDescSort]; ring
  rw [hitczenkoLowerConst_def]
  linarith

/-! ### 4. Main Hitczenko theorems, `[Fintype ι]` generalization, and shift symmetry -/

/-- **Hitczenko's `L^p` Rademacher sum inequality (`Fin m → ℝ`).** For every `p ≥ 1` and every
`a : Fin m → ℝ`, `rademacherMomentKhintchine p a` is equivalent to `seqKFunctional 1 2 (√p) a` up to
universal constants `0 < hitczenkoLowerConst` and `√2`. -/
theorem hitczenko_rademacherMoment_bounds {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (a : Fin m → ℝ) :
    0 < hitczenkoLowerConst ∧
      hitczenkoLowerConst * seqKFunctional 1 2 (Real.sqrt p) a ≤ rademacherMomentKhintchine p a ∧
      rademacherMomentKhintchine p a ≤ Real.sqrt 2 * seqKFunctional 1 2 (Real.sqrt p) a :=
  ⟨hitczenkoLowerConst_pos,
    hitczenkoLowerConst_mul_seqKFunctional_le_rademacherMoment hp a,
    rademacherMoment_le_hitczenko hp a⟩

/-- **Hitczenko's `L^p` Rademacher sum inequality (`[Fintype ι]`).** For every finite index type
`ι`, `p ≥ 1`, and `a : ι → ℝ`, `rademacherMomentKhintchine p a` is equivalent to
`seqKFunctional 1 2 (√p) (a ∘ (Fintype.equivFin ι).symm)` up to universal constants
`0 < hitczenkoLowerConst` and `√2`. -/
theorem hitczenko_rademacherMoment_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 ≤ p) (a : ι → ℝ) :
    0 < hitczenkoLowerConst ∧
      hitczenkoLowerConst *
          seqKFunctional 1 2 (Real.sqrt p) (a ∘ (Fintype.equivFin ι).symm) ≤
        rademacherMomentKhintchine p a ∧
      rademacherMomentKhintchine p a ≤
        Real.sqrt 2 *
          seqKFunctional 1 2 (Real.sqrt p) (a ∘ (Fintype.equivFin ι).symm) := by
  have h := hitczenko_rademacherMoment_bounds hp (a ∘ (Fintype.equivFin ι).symm)
  rwa [rademacherMoment_comp_equiv_khintchine] at h

/-- Splitting the `0`-th coordinate off `rademacherMomentKhintchine p (Fin.cons a₀ a)` averages the
`+` and `-` shifts by `a₀`. -/
theorem rademacherMoment_fin_succ_cons {n : ℕ} (p : ℝ) (a₀ : ℝ) (a : Fin n → ℝ) :
    rademacherMomentKhintchine p (Fin.cons a₀ a) =
      (𝔼 ε : Fin n → ℤˣ,
        (|a₀ + ∑ i, (ε i : ℝ) * a i| ^ p + |a₀ - ∑ i, (ε i : ℝ) * a i| ^ p) / 2) ^
        (1 / p) := by
  let y : Fin (n + 1) → ℝ := Fin.cons a₀ a
  rw [rademacherMoment_def_khintchine, expect_fin_succ_units y (fun s : ℝ ↦ ‖s‖ ^ p),
    inv_eq_one_div]
  congr 1
  refine expect_congr rfl fun ε _ ↦ ?_
  have htail : ∑ i : Fin n, ε i • y i.succ = ∑ i : Fin n, (ε i : ℝ) * a i :=
    sum_congr rfl fun i _ ↦ by simp [y, Units.smul_def, zsmul_eq_mul]
  have hy0 : y 0 = a₀ := by simp [y]
  rw [htail, hy0, Real.norm_eq_abs, Real.norm_eq_abs, add_comm _ a₀, abs_sub_comm _ a₀]

/-- **Constant-shift Rademacher symmetry.** In any seminormed additive commutative group `E`,
the `p`-th moment of `a₀ + ∑ i, ε_i a_i` over `Fin n → ℤˣ` equals the homogeneous Rademacher
`p`-th moment `rademacherMomentKhintchine p (Fin.cons a₀ a)` of the `(n + 1)`-tuple `(a₀, a)`. -/
theorem expect_abs_add_rademacher_rpow_eq_rademacherMoment {E : Type*}
    [SeminormedAddCommGroup E] {n : ℕ} (p : ℝ) (a₀ : E) (a : Fin n → E) :
    (𝔼 ε : Fin n → ℤˣ, ‖a₀ + ∑ i, ε i • a i‖ ^ p) ^ (1 / p) =
      rademacherMomentKhintchine p (Fin.cons a₀ a) := by
  have hneg : (𝔼 ε : Fin n → ℤˣ, ‖a₀ + ∑ i, ε i • a i‖ ^ p) =
      𝔼 ε : Fin n → ℤˣ, ‖a₀ - ∑ i, ε i • a i‖ ^ p := by
    refine Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun ε ↦ ?_
    simp [sub_eq_add_neg]
  have havg : (𝔼 ε : Fin n → ℤˣ, ‖a₀ + ∑ i, ε i • a i‖ ^ p) =
      𝔼 ε : Fin n → ℤˣ, (‖a₀ + ∑ i, ε i • a i‖ ^ p + ‖a₀ - ∑ i, ε i • a i‖ ^ p) / 2 := by
    have hsum : (𝔼 ε : Fin n → ℤˣ, ‖a₀ + ∑ i, ε i • a i‖ ^ p) =
        ((𝔼 ε : Fin n → ℤˣ, ‖a₀ + ∑ i, ε i • a i‖ ^ p) +
          (𝔼 ε : Fin n → ℤˣ, ‖a₀ - ∑ i, ε i • a i‖ ^ p)) / 2 := by
      rw [← hneg]; ring
    rw [hsum]
    simp_rw [div_eq_mul_inv, ← expect_mul, expect_add_distrib]
  let y : Fin (n + 1) → E := Fin.cons a₀ a
  rw [havg, rademacherMoment_def_khintchine, inv_eq_one_div,
    expect_fin_succ_units y (fun s : E ↦ ‖s‖ ^ p)]
  congr 1
  refine expect_congr rfl fun ε _ ↦ ?_
  have htail : ∑ i : Fin n, ε i • y i.succ = ∑ i : Fin n, ε i • a i :=
    sum_congr rfl fun i _ ↦ by simp [y]
  have hy0 : y 0 = a₀ := by simp [y]
  rw [htail, hy0, add_comm _ a₀, norm_sub_rev _ a₀]

/-- **Constant-shift Rademacher symmetry over `ℝ`.** Scalar specialization of
`TauCeti.expect_abs_add_rademacher_rpow_eq_rademacherMoment` written with `|a₀ + ∑ i, ε_i a_i|`.
-/
theorem expect_abs_add_mul_rademacher_rpow_eq_rademacherMoment {n : ℕ} (p : ℝ) (a₀ : ℝ)
    (a : Fin n → ℝ) :
    (𝔼 ε : Fin n → ℤˣ, |a₀ + ∑ i, (ε i : ℝ) * a i| ^ p) ^ (1 / p) =
      rademacherMomentKhintchine p (Fin.cons a₀ a) := by
  have h := expect_abs_add_rademacher_rpow_eq_rademacherMoment p a₀ a
  simpa [Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul] using h

/-! ### 5. Active non-vacuity and sharpness witnesses -/

/-- Active non-vacuity witness on `Fin 4 → ℝ` at `p = 2` for `a = ![4, 1, 1, 1]`:
`R_2(a) = √19 > 0`, `holmstedtOneTwoExpr 2 a = 7`, `(7 / 4) ≤ seqKFunctional 1 2 (√2) a ≤ 7`,
and Hitczenko's two-sided bounds hold actively. -/
theorem hitczenko_fin4_witness_p2 :
    let a : Fin 4 → ℝ := ![4, 1, 1, 1]
    rademacherMomentKhintchine 2 a = Real.sqrt 19 ∧
      holmstedtOneTwoExpr 2 a = 7 ∧
      (1 / 4 : ℝ) * 7 ≤ seqKFunctional 1 2 (Real.sqrt 2) a ∧
      seqKFunctional 1 2 (Real.sqrt 2) a ≤ 7 ∧
      hitczenkoLowerConst * seqKFunctional 1 2 (Real.sqrt 2) a ≤ rademacherMomentKhintchine 2 a ∧
      rademacherMomentKhintchine 2 a ≤ Real.sqrt 2 * seqKFunctional 1 2 (Real.sqrt 2) a := by
  let a : Fin 4 → ℝ := ![4, 1, 1, 1]
  have ha_sort : absDescSort a = a := by
    have h1 : Antitone (fun i ↦ |a i|) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [a]
    have h2 : (fun i ↦ |a i|) ∘ (Equiv.refl (Fin 4)) = absDescSort a :=
      Tuple.unique_antitone h1 (Tuple.antitone_sortDesc _)
    ext i
    have hi := congr_fun h2.symm i
    fin_cases i <;> simp [a] at hi ⊢ <;> linarith
  have hR2 : rademacherMomentKhintchine 2 a = Real.sqrt 19 := by
    rw [rademacherMoment_two_eq_rademacherSecondMoment, rademacherSecondMoment_eq_norm_toLp_two ℝ,
      PiLp.norm_eq_of_L2, Fin.sum_univ_four]
    norm_num [a, Real.norm_eq_abs]
  have hholm : holmstedtOneTwoExpr 2 a = 7 := by
    rw [holmstedtOneTwoExpr_def, ha_sort, Fin.sum_univ_four, Fin.sum_univ_four,
      show Nat.floor (2 : ℝ) = 2 by norm_num]
    norm_num [a]
  have hequiv := seqKFunctional_one_two_equiv (by norm_num : (1 : ℝ) ≤ 2) a
  rw [hholm] at hequiv
  have hhit := hitczenko_rademacherMoment_bounds (by norm_num : (1 : ℝ) ≤ 2) a
  exact ⟨hR2, hholm, hequiv.2, hequiv.1, hhit.2.1, hhit.2.2⟩

/-- Active non-vacuity witness on `Fin 4 → ℝ` at `p = 4` for `a = ![4, 1, 1, 1]`:
`R_4(a) = 565 ^ (1 / 4) > 0`, `seqKFunctional 1 2 (√4) a = 7`, and Hitczenko's two-sided bounds
hold actively. -/
theorem hitczenko_fin4_witness_p4 :
    let a : Fin 4 → ℝ := ![4, 1, 1, 1]
    rademacherMomentKhintchine 4 a = (565 : ℝ) ^ (1 / 4 : ℝ) ∧
      seqKFunctional 1 2 (Real.sqrt 4) a = 7 ∧
      hitczenkoLowerConst * seqKFunctional 1 2 (Real.sqrt 4) a ≤ rademacherMomentKhintchine 4 a ∧
      rademacherMomentKhintchine 4 a ≤ Real.sqrt 2 * seqKFunctional 1 2 (Real.sqrt 4) a := by
  let a : Fin 4 → ℝ := ![4, 1, 1, 1]
  have hR4 : rademacherMomentKhintchine 4 a = (565 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [rademacherMoment_def_khintchine, inv_eq_one_div]
    have hpow (ε : Fin 4 → ℤˣ) :
        ‖∑ i, ε i • a i‖ ^ (4 : ℝ) = (∑ i, (ε i : ℝ) * a i) ^ 4 := by
      have hrpow (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by norm_cast
      have hsq2 (x : ℝ) : x ^ (4 : ℕ) = (x ^ 2) ^ 2 := by ring
      rw [hrpow, Real.norm_eq_abs, hsq2, sq_abs, ← hsq2]
      congr 1; exact sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    simp_rw [hpow, expect_sum_units_smul_pow_four, Fin.sum_univ_four]
    norm_num [a]
  have hK4 : seqKFunctional 1 2 (Real.sqrt 4) a = 7 := by
    refine le_antisymm ?_ ((le_seqKFunctional_iff (Real.sqrt_nonneg 4)).2 fun b c hbc ↦ ?_)
    · refine (seqKFunctional_le_fst (Real.sqrt_nonneg 4) a).trans_eq ?_
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_four]
      norm_num [a, Real.norm_eq_abs]
    · have hsum_a : ∑ i : Fin 4, a i = 7 := by rw [Fin.sum_univ_four]; norm_num [a]
      have hsum_le : ∑ i : Fin 4, a i ≤ (∑ i : Fin 4, |b i|) + ∑ i : Fin 4, |c i| := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        have hi : b i + c i = a i := congr_fun hbc i
        rw [← hi]
        exact (le_abs_self _).trans (abs_add_le _ _)
      have hb_eq : ∑ i : Fin 4, |b i| = ‖WithLp.toLp 1 b‖ := by
        rw [PiLp.norm_eq_of_L1]
        exact sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      have hc_le : ∑ i : Fin 4, |c i| ≤ Real.sqrt 4 * ‖WithLp.toLp 2 c‖ := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 4))
          (fun _ ↦ 1) (fun i ↦ |c i|)
        simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Nat.cast_ofNat] at hcs
        refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 4))
        rw [PiLp.norm_eq_of_L2]
        exact le_of_eq (congrArg Real.sqrt (sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]))
      linarith
  have hhit := hitczenko_rademacherMoment_bounds (by norm_num : (1 : ℝ) ≤ 4) a
  exact ⟨hR4, hK4, hhit.2.1, hhit.2.2⟩

/-- Sharpness obstruction: no dimension-free constant `C` bounds
`‖a‖_1 ≤ C * rademacherMomentKhintchine 2 a` for all `m : ℕ` and `a : Fin m → ℝ`, as witnessed by
the constant family `fun _ : Fin m ↦ 1` (which has `‖a‖_1 = m` and
`rademacherMomentKhintchine 2 a = √m`). -/
theorem not_exists_const_norm_toLp_one_le_mul_rademacherMoment_two :
    ¬ ∃ C : ℝ, ∀ (m : ℕ) (a : Fin m → ℝ),
      ‖WithLp.toLp 1 a‖ ≤ C * rademacherMomentKhintchine 2 a := by
  rintro ⟨C, hC⟩
  set k : ℕ := Nat.ceil (max C 0) + 1
  set m : ℕ := k ^ 2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_eq : (m : ℝ) = (k : ℝ) ^ 2 := by push_cast [m]; rfl
  let a : Fin m → ℝ := fun _ ↦ 1
  have h1 : ‖WithLp.toLp 1 a‖ = m := by
    rw [PiLp.norm_eq_of_L1]
    simp [a]
  have h2 : rademacherMomentKhintchine 2 a = Real.sqrt m := by
    rw [rademacherMoment_two_eq_rademacherSecondMoment, rademacherSecondMoment_const]
    simp
  have hm_le := hC m a
  rw [h1, h2, hm_eq, Real.sqrt_sq hk_pos.le] at hm_le
  have hsq : (k : ℝ) ≤ C := by
    nlinarith [hk_pos]
  have hk_gt : C < k := by
    have hceil : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
    have hk_def : (k : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by push_cast [k]; rfl
    linarith [le_max_left C 0]
  linarith

/-- Boundary failure at `p = 0`: `rademacherMomentKhintchine 0 (0 : Fin m → ℝ) = 1` by the
totalized real power `0 ^ 0 = 1`. -/
theorem rademacherMoment_zero_zero (m : ℕ) :
    rademacherMomentKhintchine 0 (0 : Fin m → ℝ) = 1 := by
  rw [rademacherMoment_def_khintchine, inv_zero, Real.rpow_zero]

/-- Sharpness witness for the `1 ≤ p` hypothesis: at `p = 0` and `a = 0 : Fin m → ℝ`,
`rademacherMomentKhintchine 0 0 = 1 > 0 = √2 * seqKFunctional 1 2 (√0) 0`, so the Hitczenko upper
bound fails at `p = 0`. -/
theorem not_rademacherMoment_le_hitczenko_at_zero (m : ℕ) :
    ¬ rademacherMomentKhintchine 0 (0 : Fin m → ℝ) ≤
      Real.sqrt 2 * seqKFunctional 1 2 (Real.sqrt 0) (0 : Fin m → ℝ) := by
  rw [rademacherMoment_zero_zero, Real.sqrt_zero, seqKFunctional_zero le_rfl, mul_zero]
  norm_num

end TauCeti

end
