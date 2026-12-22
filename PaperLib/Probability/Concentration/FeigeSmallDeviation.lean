module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Feige's Small-Deviation Inequality for Sums of Nonnegative Random Variables

This module proves Feige's universal small-deviation lower bound `1/13` for the probability that a
sum of independent nonnegative integrable random variables with expectations at most `1` does not
exceed its expectation plus one under standard Lean axioms, together with elementary base cases and
sharpness counterexamples showing the necessity of both nonnegativity and the unit-expectation
bound.

## Main declarations

* `ProbabilityTheory.feige_sum_nonneg_le_mean_add_one`: for independent measurable nonnegative
  integrable random variables `Y_0, …, Y_{n-1}` on a probability space `(Ω, P)` satisfying
  `𝔼[Y_k] ≤ 1` for every `k < n`,
  `P(∑_{k < n} Y_k ≤ ∑_{k < n} 𝔼[Y_k] + 1) ≥ 1/13`.
* `ProbabilityTheory.feige_sum_nonneg_of_card_eq_zero`,
  `ProbabilityTheory.feige_single_nonneg_of_integral_le_one`: elementary base cases proved under
  standard Lean axioms.
* `ProbabilityTheory.not_feige_without_nonneg`,
  `ProbabilityTheory.not_feige_without_mean_le_one`: sharpness counterexamples under standard Lean
  axioms showing that `1/13` fails when either `0 ≤ Y_k` or `𝔼[Y_k] ≤ 1` is omitted.

## References

* U. Feige, *On sums of independent random variables with unbounded variance and estimating the
  average degree in a graph*, SIAM J. Comput. **35** (2006), no. 4, 964–984, Theorem 1,
  DOI: `10.1137/S0097539704447304`.
* B. Garnett, *Small deviations of sums of independent random variables*, J. Combin. Theory Ser. A
  **169** (2020), 105119, Theorem 1.1, DOI: `10.1016/j.jcta.2019.105119`.
* Pavel Yaskov, *Marchenko-Pastur law for a random tensor model*, arXiv:2111.04296 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Private finite scaled-Bernoulli machinery -/

private def bernWeight {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then p i else 1 - p i

private def bernExpect {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω, bernWeight p ω * f ω

private def bernCenteredSum {n : ℕ} (d q : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∑ i, ((if ω i then d i else 0) - q i * d i)

private def bernVar {n : ℕ} (d q : Fin n → ℝ) : ℝ :=
  ∑ i, q i * (1 - q i) * (d i) ^ 2

private lemma bernWeight_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : Fin n → Bool) :
    0 ≤ bernWeight p ω := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases ω i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hp i]

private lemma bernWeight_cons {n : ℕ} (p : Fin (n + 1) → ℝ) (b : Bool) (ω : Fin n → Bool) :
    bernWeight p (Fin.cons b ω) =
      (if b then p 0 else 1 - p 0) * bernWeight (p ∘ Fin.succ) ω := by
  simp [bernWeight, Fin.prod_univ_succ]

private lemma bernExpect_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    bernExpect p f =
      p 0 * bernExpect (p ∘ Fin.succ) (fun ω ↦ f (Fin.cons true ω)) +
        (1 - p 0) * bernExpect (p ∘ Fin.succ) (fun ω ↦ f (Fin.cons false ω)) := by
  unfold bernExpect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv_apply, bernWeight_cons, ↓reduceIte,
    Bool.false_eq_true, mul_assoc, ← Finset.mul_sum]

private lemma bernExpect_succ_mul {n : ℕ} (p : Fin (n + 1) → ℝ) (g : Bool → ℝ)
    (h : (Fin n → Bool) → ℝ) :
    bernExpect p (fun ω ↦ g (ω 0) * h (ω ∘ Fin.succ)) =
      (p 0 * g true + (1 - p 0) * g false) * bernExpect (p ∘ Fin.succ) h := by
  rw [bernExpect_succ]
  have hcomp : ∀ b (ω : Fin n → Bool), Fin.cons b ω ∘ Fin.succ = ω := fun b ω ↦ by
    ext i; simp
  simp only [Fin.cons_zero, hcomp, bernExpect, ← Finset.mul_sum, mul_left_comm]
  ring

private lemma bernExpect_const {n : ℕ} (p : Fin n → ℝ) (c : ℝ) :
    bernExpect p (fun _ ↦ c) = c := by
  induction n with
  | zero =>
    simp [bernExpect, bernWeight]
  | succ n ih =>
    rw [bernExpect_succ, ih]
    ring

private lemma bernExpect_add {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bernExpect p (fun ω ↦ f ω + g ω) = bernExpect p f + bernExpect p g := by
  simp [bernExpect, mul_add, Finset.sum_add_distrib]

private lemma bernExpect_sub {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bernExpect p (fun ω ↦ f ω - g ω) = bernExpect p f - bernExpect p g := by
  simp [bernExpect, mul_sub, Finset.sum_sub_distrib]

private lemma bernExpect_const_mul {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bernExpect p (fun ω ↦ c * f ω) = c * bernExpect p f := by
  simp [bernExpect, mul_left_comm, ← Finset.mul_sum]

private lemma bernExpect_div_const {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bernExpect p (fun ω ↦ f ω / c) = bernExpect p f / c := by
  rw [bernExpect, bernExpect, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

private lemma bernExpect_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f g : (Fin n → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    bernExpect p f ≤ bernExpect p g :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hfg ω) (bernWeight_nonneg hp ω)

private lemma bernVar_nonneg {n : ℕ} {d q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ bernVar d q := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 0 ≤ q i := (hq i).1
  have h2 : 0 ≤ 1 - q i := by linarith [(hq i).2]
  positivity

private lemma bernCenteredSum_moments {n : ℕ} {d q : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 4) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hmean : ∀ i, q i * d i ≤ 1) :
    bernExpect q (fun ω ↦ bernCenteredSum d q ω) = 0 ∧
    bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 2) = bernVar d q ∧
    -bernVar d q ≤ bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 3) ∧
    bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 4) ≤
      3 * (bernVar d q) ^ 2 + 16 * bernVar d q := by
  induction n with
  | zero =>
    simp [bernExpect, bernWeight, bernCenteredSum, bernVar]
  | succ n ih =>
    set d' : Fin n → ℝ := d ∘ Fin.succ
    set q' : Fin n → ℝ := q ∘ Fin.succ
    set S : (Fin n → Bool) → ℝ := bernCenteredSum d' q'
    set V' : ℝ := bernVar d' q'
    set Z0 : Bool → ℝ := fun b ↦ (if b then d 0 else 0) - q 0 * d 0
    set v0 : ℝ := q 0 * (1 - q 0) * (d 0) ^ 2
    obtain ⟨h1, h2, h3, h4⟩ :=
      ih (d := d') (q := q') (fun i ↦ hd i.succ) (fun i ↦ hq i.succ) (fun i ↦ hmean i.succ)
    change bernExpect q' S = 0 at h1
    change bernExpect q' (fun ω ↦ (S ω) ^ 2) = V' at h2
    change -V' ≤ bernExpect q' (fun ω ↦ (S ω) ^ 3) at h3
    change bernExpect q' (fun ω ↦ (S ω) ^ 4) ≤ 3 * V' ^ 2 + 16 * V' at h4
    have hsplit : ∀ ω : Fin (n + 1) → Bool,
        bernCenteredSum d q ω = Z0 (ω 0) + S (ω ∘ Fin.succ) := fun ω ↦ by
      simp [bernCenteredSum, Z0, S, d', q', Fin.sum_univ_succ]; ring
    have hV : bernVar d q = v0 + V' := by
      simp [bernVar, v0, V', d', q', Fin.sum_univ_succ]
    have hz1 : q 0 * Z0 true + (1 - q 0) * Z0 false = 0 := by simp [Z0]; ring
    have hz2 : q 0 * (Z0 true) ^ 2 + (1 - q 0) * (Z0 false) ^ 2 = v0 := by
      simp [Z0, v0]; ring
    have hz3 : q 0 * (Z0 true) ^ 3 + (1 - q 0) * (Z0 false) ^ 3 =
        v0 * (d 0 - 2 * (q 0 * d 0)) := by
      simp [Z0, v0]; ring
    have hz4 : q 0 * (Z0 true) ^ 4 + (1 - q 0) * (Z0 false) ^ 4 =
        v0 * (1 - 3 * q 0 + 3 * (q 0) ^ 2) * (d 0) ^ 2 := by
      simp [Z0, v0]; ring
    have hv0_nn : 0 ≤ v0 := by
      have hq0 : 0 ≤ q 0 := (hq 0).1
      have hq1 : 0 ≤ 1 - q 0 := by linarith [(hq 0).2]
      dsimp only [v0]
      positivity
    have hV'_nn : 0 ≤ V' := bernVar_nonneg (fun i ↦ hq i.succ)
    have hE1 : bernExpect q (fun ω ↦ bernCenteredSum d q ω) = 0 := by
      have heq : (fun ω ↦ bernCenteredSum d q ω) =
          fun ω ↦ Z0 (ω 0) * 1 + 1 * S (ω ∘ Fin.succ) := by
        ext ω; rw [hsplit ω]; ring
      rw [heq, bernExpect_add,
        bernExpect_succ_mul q Z0 (fun _ ↦ 1),
        bernExpect_succ_mul q (fun _ ↦ 1) S,
        hz1, bernExpect_const, h1]
      ring
    have hE2 : bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 2) = v0 + V' := by
      have heq : (fun ω ↦ (bernCenteredSum d q ω) ^ 2) =
          fun ω ↦ ((Z0 (ω 0)) ^ 2 * 1 + (2 * Z0 (ω 0)) * S (ω ∘ Fin.succ)) +
            1 * (S (ω ∘ Fin.succ)) ^ 2 := by
        ext ω; rw [hsplit ω]; ring
      rw [heq, bernExpect_add, bernExpect_add,
        bernExpect_succ_mul q (fun b ↦ (Z0 b) ^ 2) (fun _ ↦ 1),
        bernExpect_succ_mul q (fun b ↦ 2 * Z0 b) S,
        bernExpect_succ_mul q (fun _ ↦ 1) (fun ω ↦ (S ω) ^ 2),
        bernExpect_const, hz2, h1, h2]
      ring
    have hE3_eq : bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 3) =
        v0 * (d 0 - 2 * (q 0 * d 0)) + bernExpect q' (fun ω ↦ (S ω) ^ 3) := by
      have heq : (fun ω ↦ (bernCenteredSum d q ω) ^ 3) =
          fun ω ↦ (((Z0 (ω 0)) ^ 3 * 1 + (3 * (Z0 (ω 0)) ^ 2) * S (ω ∘ Fin.succ)) +
            (3 * Z0 (ω 0)) * (S (ω ∘ Fin.succ)) ^ 2) + 1 * (S (ω ∘ Fin.succ)) ^ 3 := by
        ext ω; rw [hsplit ω]; ring
      rw [heq, bernExpect_add, bernExpect_add, bernExpect_add,
        bernExpect_succ_mul q (fun b ↦ (Z0 b) ^ 3) (fun _ ↦ 1),
        bernExpect_succ_mul q (fun b ↦ 3 * (Z0 b) ^ 2) S,
        bernExpect_succ_mul q (fun b ↦ 3 * Z0 b) (fun ω ↦ (S ω) ^ 2),
        bernExpect_succ_mul q (fun _ ↦ 1) (fun ω ↦ (S ω) ^ 3),
        bernExpect_const, hz3, h1, h2]
      have hz1' : q 0 * (3 * Z0 true) + (1 - q 0) * (3 * Z0 false) = 0 := by
        linarith only [hz1]
      rw [hz1']
      ring
    have hE3 : -(v0 + V') ≤ bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 3) := by
      rw [hE3_eq]
      have hdm : -1 ≤ d 0 - 2 * (q 0 * d 0) := by
        have hqd : q 0 * d 0 ≤ d 0 := by nlinarith only [(hd 0).1, (hq 0).2]
        linarith only [hqd, hmean 0]
      nlinarith only [hv0_nn, hdm, h3]
    have hE4_eq : bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 4) =
        v0 * (1 - 3 * q 0 + 3 * (q 0) ^ 2) * (d 0) ^ 2 +
          6 * v0 * V' + bernExpect q' (fun ω ↦ (S ω) ^ 4) := by
      have heq : (fun ω ↦ (bernCenteredSum d q ω) ^ 4) =
          fun ω ↦ ((((Z0 (ω 0)) ^ 4 * 1 + (4 * (Z0 (ω 0)) ^ 3) * S (ω ∘ Fin.succ)) +
            (6 * (Z0 (ω 0)) ^ 2) * (S (ω ∘ Fin.succ)) ^ 2) +
            (4 * Z0 (ω 0)) * (S (ω ∘ Fin.succ)) ^ 3) + 1 * (S (ω ∘ Fin.succ)) ^ 4 := by
        ext ω; rw [hsplit ω]; ring
      rw [heq, bernExpect_add, bernExpect_add, bernExpect_add, bernExpect_add,
        bernExpect_succ_mul q (fun b ↦ (Z0 b) ^ 4) (fun _ ↦ 1),
        bernExpect_succ_mul q (fun b ↦ 4 * (Z0 b) ^ 3) S,
        bernExpect_succ_mul q (fun b ↦ 6 * (Z0 b) ^ 2) (fun ω ↦ (S ω) ^ 2),
        bernExpect_succ_mul q (fun b ↦ 4 * Z0 b) (fun ω ↦ (S ω) ^ 3),
        bernExpect_succ_mul q (fun _ ↦ 1) (fun ω ↦ (S ω) ^ 4),
        bernExpect_const, hz4, h1, h2]
      have hz2' : q 0 * (6 * (Z0 true) ^ 2) + (1 - q 0) * (6 * (Z0 false) ^ 2) = 6 * v0 := by
        linarith only [hz2]
      have hz1' : q 0 * (4 * Z0 true) + (1 - q 0) * (4 * Z0 false) = 0 := by
        linarith only [hz1]
      rw [hz2', hz1']
      ring
    have hE4 : bernExpect q (fun ω ↦ (bernCenteredSum d q ω) ^ 4) ≤
        3 * (v0 + V') ^ 2 + 16 * (v0 + V') := by
      rw [hE4_eq]
      have hq3 : 1 - 3 * q 0 + 3 * (q 0) ^ 2 ≤ 1 := by
        nlinarith only [(hq 0).1, (hq 0).2]
      have hd2 : (d 0) ^ 2 ≤ 16 := by nlinarith only [(hd 0).1, (hd 0).2]
      have hterm : v0 * (1 - 3 * q 0 + 3 * (q 0) ^ 2) * (d 0) ^ 2 ≤ 16 * v0 := by
        have h1' : v0 * (1 - 3 * q 0 + 3 * (q 0) ^ 2) ≤ v0 := by nlinarith only [hv0_nn, hq3]
        nlinarith only [h1', hd2, hv0_nn, sq_nonneg (d 0)]
      nlinarith only [hterm, h4, sq_nonneg v0]
    rw [hV]
    exact ⟨hE1, hE2, hE3, hE4⟩

private lemma feige_bernoulli_bounded {m : ℕ} {d q : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 4) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hmean : ∀ i, q i * d i ≤ 1) :
    (4 / 39 : ℝ) ≤
      bernExpect q (fun ω ↦ if bernCenteredSum d q ω ≤ 1 then 1 else 0) := by
  obtain ⟨hE1, hE2, hE3, hE4⟩ := bernCenteredSum_moments hd hq hmean
  set V : ℝ := bernVar d q
  have hV_nn : 0 ≤ V := bernVar_nonneg hq
  by_cases hV_le : V ≤ 35 / 4
  · -- Cantelli's inequality with shift `s = V`
    have hpos : 0 < 1 + V := by linarith
    have hpt : ∀ ω : Fin m → Bool,
        1 - (bernCenteredSum d q ω + V) ^ 2 / (1 + V) ^ 2 ≤
          if bernCenteredSum d q ω ≤ 1 then 1 else 0 := fun ω ↦ by
      set y := bernCenteredSum d q ω
      split_ifs with hy
      · have hsq : 0 ≤ (y + V) ^ 2 / (1 + V) ^ 2 := by positivity
        linarith
      · push Not at hy
        have hlt : 1 + V < y + V := by linarith
        have hsq : (1 + V) ^ 2 < (y + V) ^ 2 := by nlinarith
        have hgt : 1 ≤ (y + V) ^ 2 / (1 + V) ^ 2 := (one_le_div (by positivity)).2 hsq.le
        linarith
    have hE_le := bernExpect_mono hq hpt
    have hE_calc : bernExpect q (fun ω ↦ 1 - (bernCenteredSum d q ω + V) ^ 2 / (1 + V) ^ 2) =
        1 / (1 + V) := by
      have hexp : (fun ω ↦ (bernCenteredSum d q ω + V) ^ 2) =
          fun ω ↦ ((bernCenteredSum d q ω) ^ 2 + (2 * V) * bernCenteredSum d q ω) + V ^ 2 := by
        ext ω; ring
      rw [bernExpect_sub, bernExpect_const, bernExpect_div_const, hexp, bernExpect_add,
        bernExpect_add, bernExpect_const_mul, bernExpect_const, hE2, hE1]
      field_simp
      ring
    rw [hE_calc] at hE_le
    have hbound : (4 / 39 : ℝ) ≤ 1 / (1 + V) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith
    exact hbound.trans hE_le
  · -- Shifted quartic polynomial bound with `y₀ = √(3 V)`
    push Not at hV_le
    set y0 : ℝ := Real.sqrt (3 * V)
    have hy0_sq : y0 ^ 2 = 3 * V := Real.sq_sqrt (by linarith)
    have hy0_ge5 : 5 ≤ y0 :=
      (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
    have hy0_pos : 0 < y0 := by linarith
    have hy0_4 : y0 ^ 4 = 9 * V ^ 2 := by
      calc y0 ^ 4 = (y0 ^ 2) ^ 2 := by ring
        _ = (3 * V) ^ 2 := by rw [hy0_sq]
        _ = 9 * V ^ 2 := by ring
    have hy0_3 : 15 * V ≤ y0 ^ 3 := by
      calc 15 * V = 5 * (3 * V) := by ring
        _ = 5 * y0 ^ 2 := by rw [hy0_sq]
        _ ≤ y0 * y0 ^ 2 := by nlinarith [sq_nonneg y0]
        _ = y0 ^ 3 := by ring
    have hpt : ∀ ω : Fin m → Bool,
        (-(bernCenteredSum d q ω - 1) ^ 4 + 3 * y0 ^ 2 * (bernCenteredSum d q ω - 1) ^ 2 -
            2 * y0 ^ 3 * (bernCenteredSum d q ω - 1)) / (5 * y0 ^ 4) ≤
          if bernCenteredSum d q ω ≤ 1 then 1 else 0 := fun ω ↦ by
      set z := bernCenteredSum d q ω - 1
      have hden : 0 < 5 * y0 ^ 4 := by positivity
      split_ifs with hy
      · rw [div_le_one hden]
        have hident : 5 * y0 ^ 4 - (-z ^ 4 + 3 * y0 ^ 2 * z ^ 2 - 2 * y0 ^ 3 * z) =
            (z ^ 2 - 2 * y0 ^ 2) ^ 2 + y0 ^ 2 * (z + y0) ^ 2 := by ring
        nlinarith [sq_nonneg (z ^ 2 - 2 * y0 ^ 2), sq_nonneg (y0 * (z + y0))]
      · push Not at hy
        have hz : 0 < z := by linarith
        rw [div_nonpos_iff]
        right
        refine ⟨?_, hden.le⟩
        have hfac : -z ^ 4 + 3 * y0 ^ 2 * z ^ 2 - 2 * y0 ^ 3 * z =
            -z * (z - y0) ^ 2 * (z + 2 * y0) := by ring
        rw [hfac]
        have h1 : 0 ≤ z * (z - y0) ^ 2 := by positivity
        have h2 : 0 ≤ z + 2 * y0 := by linarith
        nlinarith
    have hE_le := bernExpect_mono hq hpt
    have hEz1 : bernExpect q (fun ω ↦ bernCenteredSum d q ω - 1) = -1 := by
      rw [bernExpect_sub, hE1, bernExpect_const]; ring
    have hEz2 : bernExpect q (fun ω ↦ (bernCenteredSum d q ω - 1) ^ 2) = V + 1 := by
      have hexp : (fun ω ↦ (bernCenteredSum d q ω - 1) ^ 2) =
          fun ω ↦ ((bernCenteredSum d q ω) ^ 2 - 2 * bernCenteredSum d q ω) + 1 := by
        ext ω; ring
      rw [hexp, bernExpect_add, bernExpect_sub, bernExpect_const_mul, bernExpect_const, hE2, hE1]
      ring
    have hEz4 : bernExpect q (fun ω ↦ (bernCenteredSum d q ω - 1) ^ 4) ≤
        3 * V ^ 2 + 26 * V + 1 := by
      have hexp : (fun ω ↦ (bernCenteredSum d q ω - 1) ^ 4) =
          fun ω ↦ ((((bernCenteredSum d q ω) ^ 4 - 4 * (bernCenteredSum d q ω) ^ 3) +
            6 * (bernCenteredSum d q ω) ^ 2) - 4 * bernCenteredSum d q ω) + 1 := by
        ext ω; ring
      rw [hexp, bernExpect_add, bernExpect_sub, bernExpect_add, bernExpect_sub,
        bernExpect_const_mul, bernExpect_const_mul, bernExpect_const_mul,
        bernExpect_const, hE2, hE1]
      linarith
    have hnum : 6 * V ^ 2 ≤
        bernExpect q (fun ω ↦ -(bernCenteredSum d q ω - 1) ^ 4 +
          3 * y0 ^ 2 * (bernCenteredSum d q ω - 1) ^ 2 -
          2 * y0 ^ 3 * (bernCenteredSum d q ω - 1)) := by
      rw [bernExpect_sub, bernExpect_add,
        show (fun ω ↦ -(bernCenteredSum d q ω - 1) ^ 4) =
          fun ω ↦ (-1 : ℝ) * (bernCenteredSum d q ω - 1) ^ 4 by ext ω; ring,
        bernExpect_const_mul, bernExpect_const_mul, bernExpect_const_mul, hEz2, hEz1]
      rw [hy0_sq]
      nlinarith
    have hE_ge : (4 / 39 : ℝ) ≤
        bernExpect q (fun ω ↦ (-(bernCenteredSum d q ω - 1) ^ 4 +
          3 * y0 ^ 2 * (bernCenteredSum d q ω - 1) ^ 2 -
          2 * y0 ^ 3 * (bernCenteredSum d q ω - 1)) / (5 * y0 ^ 4)) := by
      rw [bernExpect_div_const, hy0_4]
      have hV2_pos : 0 < 5 * (9 * V ^ 2) := by positivity
      calc (4 / 39 : ℝ) ≤ 6 * V ^ 2 / (5 * (9 * V ^ 2)) := by
            rw [div_le_div_iff₀ (by norm_num) hV2_pos]
            nlinarith
        _ ≤ _ := div_le_div_of_nonneg_right hnum hV2_pos.le
    exact hE_ge.trans hE_le

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  have haux : (1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)) ∧ (∏ i ∈ s, (1 - a i) ≤ 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have hx_b := ha x (Finset.mem_insert_self x s)
      obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hnn : 0 ≤ ∏ i ∈ s, (1 - a i) :=
        Finset.prod_nonneg fun i hi ↦ by linarith [(ha i (Finset.mem_insert_of_mem hi)).2]
      exact ⟨by nlinarith, by nlinarith⟩
  exact haux.1

private lemma feige_bernoulli_antitone {n : ℕ} {c p : Fin n → ℝ}
    (hanti : Antitone c)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hmean : ∀ i, p i * c i ≤ 1) :
    (1 / 13 : ℝ) ≤
      bernExpect p (fun ω ↦
        if ∑ i, (if ω i then c i else 0) ≤ (∑ i, p i * c i) + 1 then 1 else 0) := by
  classical
  set μ : Fin n → ℝ := fun i ↦ p i * c i
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ mul_nonneg (hp i).1 (hc i)
  let P : Fin n → Prop := fun i ↦ 4 * ((∑ j ∈ Finset.univ.filter (· < i), μ j) + 1) < c i
  have hP_down : ∀ {i j : Fin n}, i ≤ j → P j → P i := fun {i j} hij hPj ↦ by
    have hsum_le : ∑ l ∈ Finset.univ.filter (· < i), μ l ≤
        ∑ l ∈ Finset.univ.filter (· < j), μ l := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun l _ _ ↦ hμ_nn l)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact lt_of_lt_of_le hl hij
    have hcij : c j ≤ c i := hanti hij
    dsimp only [P] at hPj ⊢
    linarith
  set S_P := Finset.univ.filter P
  set k : ℕ := S_P.card
  have hk_le : k ≤ n := by
    calc k = S_P.card := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hP_iff : ∀ i : Fin n, P i ↔ i.val < k := by
    have hS_eq : S_P = Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
      by_contra hne
      have hcard_eq : S_P.card = (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card := by
        have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card =
            (Finset.univ : Finset (Fin k)).card :=
          Finset.card_bij (fun i hi ↦ (⟨i.val, by simpa using hi⟩ : Fin k))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
            (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩, by simp, Fin.ext rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hex : ∃ i ∈ S_P, ¬ (i.val < k) := by
        by_contra hsub
        push Not at hsub
        exact hne (Finset.eq_of_subset_of_card_le (fun i hi ↦ by simp [hsub i hi]) hcard_eq.ge)
      obtain ⟨i₀, hi₀, hi₀_ge⟩ := hex
      have hsub' : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i₀.val) ⊆ S_P := fun j hj ↦ by
        simp only [S_P, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hP_down hj (by simpa [S_P] using hi₀)
      have hcard_le := Finset.card_le_card hsub'
      have hcard_ge : k + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i₀.val)).card := by
        have hbij : (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i₀.val)).card =
            (Finset.univ : Finset (Fin (i₀.val + 1))).card :=
          Finset.card_bij (fun j hj ↦ (⟨j.val, Nat.lt_succ_of_le (by simpa using hj)⟩ :
              Fin (i₀.val + 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (i₀.val + 1) → ℕ) h))
            (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt i₀.isLt⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩, Fin.ext rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
        omega
      omega
    intro i
    have hmem : i ∈ S_P ↔ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
      rw [hS_eq]
    simpa [S_P] using hmem
  set m : ℕ := n - k
  have hkm : k + m = n := Nat.add_sub_of_le hk_le
  -- Factor `Fin n` into `Fin k ⊕ Fin m`
  let eFin : Fin k ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hkm)
  let cL : Fin k → ℝ := fun j ↦ c (eFin (Sum.inl j))
  let pL : Fin k → ℝ := fun j ↦ p (eFin (Sum.inl j))
  let cR : Fin m → ℝ := fun j ↦ c (eFin (Sum.inr j))
  let pR : Fin m → ℝ := fun j ↦ p (eFin (Sum.inr j))
  have hμL_eq : ∑ j : Fin k, pL j * cL j = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
      μ i := by
    refine Finset.sum_bij (fun j _ ↦ eFin (Sum.inl j)) ?_ ?_ ?_ ?_
    · intro j _
      simp [eFin]
    · intro j1 _ j2 _ h
      exact Sum.inl.inj (eFin.injective h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [eFin]
    · intro j _
      rfl
  set μL : ℝ := ∑ j : Fin k, pL j * cL j
  set t : ℝ := μL + 1
  have hμL_nn : 0 ≤ μL := Finset.sum_nonneg fun j _ ↦ hμ_nn _
  have ht_ge1 : 1 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  -- Bound `∏ j : Fin k, (1 - pL j) ≥ 3/4`
  have hprodL : (3 / 4 : ℝ) ≤ ∏ j : Fin k, (1 - pL j) := by
    by_cases hk0 : k = 0
    · rw [Finset.prod_eq_one fun j _ ↦ (by have := j.isLt; omega : False).elim]
      norm_num
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      let lastL : Fin k := ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩
      have hlast_val : (eFin (Sum.inl lastL)).val = k - 1 := by
        simp [eFin, lastL]
      have hPlast : P (eFin (Sum.inl lastL)) := (hP_iff _).2 (by omega)
      have hsum_prev : ∑ l ∈ Finset.univ.filter (· < eFin (Sum.inl lastL)), μ l +
          μ (eFin (Sum.inl lastL)) = μL := by
        rw [hμL_eq]
        have hpart : Finset.univ.filter (fun i : Fin n ↦ i.val < k) =
            insert (eFin (Sum.inl lastL))
              (Finset.univ.filter (· < eFin (Sum.inl lastL))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, hlast_val, Fin.ext_iff]
          omega
        rw [hpart, Finset.sum_insert]
        · ring
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
      have hc_last_gt : 4 * μL < cL lastL := by
        dsimp only [P] at hPlast
        have hml : μ (eFin (Sum.inl lastL)) ≤ 1 := hmean _
        dsimp only [cL]
        linarith
      have hc_last_pos : 0 < cL lastL := by linarith
      have hsum_pL : ∑ j : Fin k, pL j ≤ 1 / 4 := by
        have hterm : ∀ j : Fin k, pL j ≤ pL j * cL j / cL lastL := fun j ↦ by
          have hcj : cL lastL ≤ cL j := by
            apply hanti
            change (eFin (Sum.inl j)).val ≤ (eFin (Sum.inl lastL)).val
            simp only [eFin, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
              Fin.val_cast, Fin.val_castAdd, lastL]
            omega
          rw [le_div_iff₀ hc_last_pos]
          exact mul_le_mul_of_nonneg_left hcj (hp _).1
        calc ∑ j : Fin k, pL j ≤ ∑ j : Fin k, pL j * cL j / cL lastL :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = μL / cL lastL := by rw [← Finset.sum_div]
          _ ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hc_last_pos (by norm_num)]
              linarith
      have hweier := one_sub_sum_le_prod_one_sub Finset.univ pL (fun j _ ↦ hp _)
      linarith
  -- Bound `cR j ≤ 4 * t` for all `j : Fin m`
  have hcR_le : ∀ j : Fin m, cR j ≤ 4 * t := fun j ↦ by
    let firstR : Fin m := ⟨0, Nat.pos_of_ne_zero (Fin.pos j).ne'⟩
    have hnotP : ¬ P (eFin (Sum.inr firstR)) := by
      rw [hP_iff]
      simp [eFin, firstR]
    have hflt_eq : Finset.univ.filter (· < eFin (Sum.inr firstR)) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
      ext i
      simp [Fin.lt_def, eFin, firstR]
    have hc_first : cR firstR ≤ 4 * t := by
      dsimp only [P] at hnotP
      push Not at hnotP
      rw [hflt_eq, ← hμL_eq] at hnotP
      exact hnotP
    have hcj_le : cR j ≤ cR firstR := by
      apply hanti
      change (eFin (Sum.inr firstR)).val ≤ (eFin (Sum.inr j)).val
      simp [eFin, firstR]
    exact hcj_le.trans hc_first
  -- Apply `feige_bernoulli_bounded` to `d j := cR j / t` and `q := pR`
  let d : Fin m → ℝ := fun j ↦ cR j / t
  have hd_b : ∀ j : Fin m, 0 ≤ d j ∧ d j ≤ 4 := fun j ↦
    ⟨div_nonneg (hc _) ht_pos.le, (div_le_iff₀ ht_pos).2 (hcR_le j)⟩
  have hmean_d : ∀ j : Fin m, pR j * d j ≤ 1 := fun j ↦ by
    dsimp only [d]
    rw [mul_div_assoc', div_le_one ht_pos]
    exact (hmean _).trans ht_ge1
  have hR_bound := feige_bernoulli_bounded hd_b (fun j ↦ hp _) hmean_d
  -- Relate the bounded event on `Fin m → Bool` to the original event on `Fin n → Bool`
  let eBool : (Fin k → Bool) × (Fin m → Bool) ≃ (Fin n → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) Bool).symm.trans
      (Equiv.arrowCongr eFin (Equiv.refl Bool))
  have heBool_L : ∀ (ωL : Fin k → Bool) (ωR : Fin m → Bool) (j : Fin k),
      eBool (ωL, ωR) (eFin (Sum.inl j)) = ωL j := fun ωL ωR j ↦ by
    simp [eBool]
  have heBool_R : ∀ (ωL : Fin k → Bool) (ωR : Fin m → Bool) (j : Fin m),
      eBool (ωL, ωR) (eFin (Sum.inr j)) = ωR j := fun ωL ωR j ↦ by
    simp [eBool]
  have hweight_factor : ∀ (ωL : Fin k → Bool) (ωR : Fin m → Bool),
      bernWeight p (eBool (ωL, ωR)) = bernWeight pL ωL * bernWeight pR ωR := fun ωL ωR ↦ by
    unfold bernWeight
    rw [← eFin.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ by rw [heBool_L]
    · refine Finset.prod_congr rfl fun j _ ↦ by rw [heBool_R]
  have hmean_split : (∑ i : Fin n, p i * c i) = μL + ∑ j : Fin m, pR j * cR j := by
    rw [← eFin.sum_comp, Fintype.sum_sum_type]
  -- Restrict outer sum to `ωL = fun _ ↦ false`
  have htotal : (∏ j : Fin k, (1 - pL j)) *
      bernExpect pR (fun ωR ↦ if bernCenteredSum d pR ωR ≤ 1 then 1 else 0) ≤
      bernExpect p (fun ω ↦
        if ∑ i, (if ω i then c i else 0) ≤ (∑ i, p i * c i) + 1 then 1 else 0) := by
    let falseL : Fin k → Bool := fun _ ↦ false
    unfold bernExpect
    rw [← eBool.sum_comp, Fintype.sum_prod_type]
    calc (∏ j : Fin k, (1 - pL j)) *
          ∑ ωR : Fin m → Bool,
            bernWeight pR ωR * (if bernCenteredSum d pR ωR ≤ 1 then 1 else 0)
        = ∑ ωR : Fin m → Bool,
            bernWeight p (eBool (falseL, ωR)) *
              (if bernCenteredSum d pR ωR ≤ 1 then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ωR _ ↦ ?_
          rw [hweight_factor]
          have hwL : bernWeight pL falseL = ∏ j : Fin k, (1 - pL j) := by
            simp [bernWeight, falseL]
          rw [hwL, mul_assoc]
      _ ≤ ∑ ωR : Fin m → Bool,
            bernWeight p (eBool (falseL, ωR)) *
              (if ∑ i, (if eBool (falseL, ωR) i then c i else 0) ≤
                  (∑ i, p i * c i) + 1 then 1 else 0) := by
          refine Finset.sum_le_sum fun ωR _ ↦
            mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp _)
          split_ifs with h1 h2
          · rfl
          · exfalso
            apply h2
            rw [← eFin.sum_comp, Fintype.sum_sum_type, hmean_split]
            have hL0 : ∑ j : Fin k,
                (if eBool (falseL, ωR) (eFin (Sum.inl j)) then cL j else 0) = 0 := by
              simp [heBool_L, falseL]
            have hR_eq : ∑ j : Fin m,
                (if eBool (falseL, ωR) (eFin (Sum.inr j)) then cR j else 0) =
                ∑ j : Fin m, (if ωR j then cR j else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [heBool_R]
            change (∑ j : Fin k,
                if eBool (falseL, ωR) (eFin (Sum.inl j)) then cL j else 0) +
                (∑ j : Fin m,
                if eBool (falseL, ωR) (eFin (Sum.inr j)) then cR j else 0) ≤ _
            rw [hL0, zero_add, hR_eq]
            have h1' : (∑ j : Fin m, ((if ωR j then cR j else 0) - pR j * cR j)) / t ≤ 1 := by
              convert h1 using 1
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [d]
              split_ifs <;> ring
            have h1'' := (div_le_one ht_pos).1 h1'
            rw [Finset.sum_sub_distrib] at h1''
            linarith
          · norm_num
          · rfl
      _ ≤ ∑ ωL : Fin k → Bool, ∑ ωR : Fin m → Bool,
            bernWeight p (eBool (ωL, ωR)) *
              (if ∑ i, (if eBool (ωL, ωR) i then c i else 0) ≤
                  (∑ i, p i * c i) + 1 then 1 else 0) := by
          refine Finset.single_le_sum
            (f := fun ωL : Fin k → Bool ↦ ∑ ωR : Fin m → Bool,
              bernWeight p (eBool (ωL, ωR)) *
                (if ∑ i, (if eBool (ωL, ωR) i then c i else 0) ≤
                    (∑ i, p i * c i) + 1 then 1 else 0))
            (fun ωL _ ↦ Finset.sum_nonneg fun ωR _ ↦ ?_)
            (Finset.mem_univ falseL)
          refine mul_nonneg (bernWeight_nonneg hp _) ?_
          split_ifs <;> norm_num
  have hprod_ge : (1 / 13 : ℝ) ≤ (∏ j : Fin k, (1 - pL j)) *
      bernExpect pR (fun ωR ↦ if bernCenteredSum d pR ωR ≤ 1 then 1 else 0) := by
    calc (1 / 13 : ℝ) = (3 / 4 : ℝ) * (4 / 39 : ℝ) := by norm_num
      _ ≤ (∏ j : Fin k, (1 - pL j)) *
          bernExpect pR (fun ωR ↦ if bernCenteredSum d pR ωR ≤ 1 then 1 else 0) :=
        mul_le_mul hprodL hR_bound (by norm_num) (by linarith)
  exact hprod_ge.trans htotal

private lemma feige_bernoulli {n : ℕ} {c p : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hmean : ∀ i, p i * c i ≤ 1) :
    (1 / 13 : ℝ) ≤
      bernExpect p (fun ω ↦
        if ∑ i, (if ω i then c i else 0) ≤ (∑ i, p i * c i) + 1 then 1 else 0) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc c
  have hanti : Antitone (c ∘ σ) := Tuple.antitone_sortDesc c
  have hsorted := feige_bernoulli_antitone hanti (fun i ↦ hc (σ i)) (fun i ↦ hp (σ i))
    (fun i ↦ hmean (σ i))
  let ePerm : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  convert hsorted using 1
  unfold bernExpect
  rw [← ePerm.sum_comp]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hw : bernWeight p (ePerm ω) = bernWeight (p ∘ σ) ω := by
    unfold bernWeight
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [ePerm]
  have hs1 : ∑ i, (if ePerm ω i then c i else 0) = ∑ i, (if ω i then (c ∘ σ) i else 0) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ePerm]
  have hs2 : ∑ i, p i * c i = ∑ i, (p ∘ σ) i * (c ∘ σ) i := by
    rw [← Equiv.sum_comp σ]; rfl
  dsimp only
  rw [hw, hs1, hs2]
  rfl

private lemma feige_two_point_finite {n : ℕ} {a b p : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hmean : ∀ i, (1 - p i) * a i + p i * b i ≤ 1) :
    (1 / 13 : ℝ) ≤
      bernExpect p (fun ω ↦
        if ∑ i, (if ω i then b i else a i) ≤
            (∑ i, ((1 - p i) * a i + p i * b i)) + 1 then 1 else 0) := by
  let c : Fin n → ℝ := fun i ↦ b i - a i
  have hc : ∀ i, 0 ≤ c i := fun i ↦ sub_nonneg.2 (hab i)
  have hmean' : ∀ i, p i * c i ≤ 1 := fun i ↦ by
    dsimp only [c]; linarith [ha i, hmean i]
  convert feige_bernoulli hc hp hmean' using 1
  unfold bernExpect
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  have hiff : (∑ i, (if ω i then b i else a i) ≤ (∑ i, ((1 - p i) * a i + p i * b i)) + 1) ↔
      (∑ i, (if ω i then c i else 0) ≤ (∑ i, p i * c i) + 1) := by
    have hL : ∑ i, (if ω i then b i else a i) =
        (∑ i, a i) + ∑ i, (if ω i then c i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; split_ifs <;> ring
    have hR : ∑ i, ((1 - p i) * a i + p i * b i) = (∑ i, a i) + ∑ i, p i * c i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; ring
    rw [hL, hR]
    constructor <;> intro h <;> linarith
  simp [hiff]

/-! ### Private two-point reduction for general product measures -/

private def twoPointMeasure (a b p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

private lemma isProbabilityMeasure_twoPointMeasure {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure a b p) := by
  constructor
  simp only [twoPointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - p) hp0]
  norm_num

private lemma ae_nonneg_twoPointMeasure {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ x ∂(twoPointMeasure a b p), 0 ≤ x := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : ℝ | ¬ (0 ≤ x)} :=
    (measurableSet_Ici (a := (0 : ℝ))).compl
  simp only [twoPointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hmeas, Set.indicator_apply, Set.mem_ofPred_eq, ha, hb,
    not_true_eq_false, ↓reduceIte, smul_zero, add_zero]

private lemma integrable_id_twoPointMeasure (a b p : ℝ) :
    Integrable (fun x : ℝ ↦ x) (twoPointMeasure a b p) := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac a) := ⟨by simp⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac b) := ⟨by simp⟩
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_twoPointMeasure {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(twoPointMeasure a b p) = (1 - p) * f a + p * f b := by
  have h1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal p • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p), ENNReal.toReal_ofReal hp0]

private lemma exists_two_point_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable (fun x : ℝ ↦ x) ν)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b p : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ p ∧ p ≤ 1 ∧
      (1 - p) * a + p * b = ∫ x, x ∂ν ∧
      (1 - p) * f a + p * f b ≤ (∫ x, f x ∂ν) + ε := by
  set μ : ℝ := ∫ x, x ∂ν
  have hμ_nn : 0 ≤ μ := integral_nonneg_of_ae hnonneg
  set c : ℝ := (∫ x, f x ∂ν) + ε
  by_cases hμ_le : f μ ≤ c
  · exact ⟨μ, μ, 0, hμ_nn, le_rfl, le_rfl, by norm_num, by ring, by simpa using hμ_le⟩
  · push Not at hμ_le
    have hμ_pos : 0 < μ := by
      rcases hμ_nn.eq_or_lt with h0 | hpos
      · exfalso
        have hae0 : (fun x : ℝ ↦ x) =ᵐ[ν] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 h0.symm
        have hfeq : ∫ x, f x ∂ν = f 0 := by
          have haef : f =ᵐ[ν] fun _ ↦ f 0 := hae0.mono fun x hx ↦ by simp [hx]
          rw [integral_congr_ae haef, integral_const, probReal_univ, one_smul]
        rw [← h0] at hμ_le
        dsimp only [c] at hμ_le
        rw [hfeq] at hμ_le
        linarith
      · exact hpos
    by_contra hnone
    push Not at hnone
    have hpair : ∀ a b : ℝ, 0 ≤ a → a < μ → μ < b →
        (c - f b) / (b - μ) < (f a - c) / (μ - a) := fun a b ha haμ hμb ↦ by
      set p := (μ - a) / (b - a)
      have hba : 0 < b - a := by linarith
      have hp0 : 0 ≤ p := div_nonneg (by linarith) hba.le
      have hp1 : p ≤ 1 := (div_le_one hba).2 (by linarith)
      have hmean : (1 - p) * a + p * b = μ := by
        dsimp only [p]; field_simp; ring
      have hgt : c < (1 - p) * f a + p * f b := hnone a b p ha (by linarith) hp0 hp1 hmean
      have hgt' : c * (b - a) < (b - μ) * f a + (μ - a) * f b := by
        have h1 : (1 - p) * f a + p * f b = ((b - μ) * f a + (μ - a) * f b) / (b - a) := by
          dsimp only [p]; field_simp; ring
        rw [h1, lt_div_iff₀ hba] at hgt
        exact hgt
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    set S : Set ℝ := (fun b ↦ (c - f b) / (b - μ)) '' Set.Ioi μ
    have hS_ne : S.Nonempty := ⟨(c - f (μ + 1)) / ((μ + 1) - μ), μ + 1, by simp, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨(f 0 - c) / μ, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      have hlt := hpair 0 b le_rfl hμ_pos hb
      simpa using hlt.le
    set m : ℝ := sSup S
    have hlb : ∀ x : ℝ, 0 ≤ x → c - m * (x - μ) ≤ f x := fun x hx ↦ by
      rcases lt_trichotomy x μ with hlt | rfl | hgt
      · have hm_le : m ≤ (f x - c) / (μ - x) := by
          refine csSup_le hS_ne ?_
          rintro _ ⟨b, hb, rfl⟩
          exact (hpair x b hx hlt hb).le
        have hmul := (le_div_iff₀ (by linarith : 0 < μ - x)).1 hm_le
        linarith
      · linarith
      · have hmem : (c - f x) / (x - μ) ∈ S := ⟨x, hgt, rfl⟩
        have hle := le_csSup hS_bdd hmem
        have hmul := (div_le_iff₀ (by linarith : 0 < x - μ)).1 hle
        linarith
    have hf_int : Integrable f ν :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    have hlin_int : Integrable (fun x : ℝ ↦ c - m * (x - μ)) ν :=
      (integrable_const c).sub ((hint.sub (integrable_const μ)).const_mul m)
    have hint_le : ∫ x, (c - m * (x - μ)) ∂ν ≤ ∫ x, f x ∂ν :=
      integral_mono_ae hlin_int hf_int (hnonneg.mono fun x hx ↦ hlb x hx)
    have hint_lin : ∫ x, (c - m * (x - μ)) ∂ν = c := by
      have h1 : ∫ x, (c - m * (x - μ)) ∂ν =
          (∫ _ : ℝ, c ∂ν) - ∫ x, m * (x - μ) ∂ν :=
        integral_sub (integrable_const c) ((hint.sub (integrable_const μ)).const_mul m)
      have h2 : ∫ x, m * (x - μ) ∂ν = m * ∫ x, (x - μ) ∂ν := integral_const_mul m _
      have h3 : ∫ x, (x - μ) ∂ν = (∫ x, x ∂ν) - ∫ _ : ℝ, μ ∂ν :=
        integral_sub hint (integrable_const μ)
      rw [h1, h2, h3, integral_const, integral_const, probReal_univ, one_smul, one_smul]
      change c - m * (μ - μ) = c
      ring
    rw [hint_lin] at hint_le
    linarith

private lemma pi_real_sum_le_eq_integral {n : ℕ} (ν : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin (n + 1)) (M : ℝ) :
    (Measure.pi ν).real {x : Fin (n + 1) → ℝ | ∑ j, x j ≤ M} =
      ∫ y, (Measure.pi (ν ∘ i.succAbove)).real
        {z : Fin n → ℝ | ∑ j, z j ≤ M - y} ∂(ν i) := by
  have : ∀ j : Fin n, IsProbabilityMeasure ((ν ∘ i.succAbove) j) :=
    fun j ↦ (inferInstance : IsProbabilityMeasure (ν (i.succAbove j)))
  have hmeas_set : MeasurableSet {x : Fin (n + 1) → ℝ | ∑ j, x j ≤ M} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const
  have hmp := measurePreserving_piFinSuccAbove ν i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hpre : e.symm ⁻¹' {x : Fin (n + 1) → ℝ | ∑ j, x j ≤ M} =
      {p : ℝ × (Fin n → ℝ) | ∑ j, p.2 j ≤ M - p.1} := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum : ∑ j : Fin (n + 1), e.symm (y, z) j = y + ∑ j : Fin n, z j := by
      rw [Fin.sum_univ_succAbove _ i]
      congr 1
      · change (e (e.symm (y, z))).1 = y
        simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (e (e.symm (y, z))).2 j = z j
        simp
    rw [hsum]
    constructor <;> intro h <;> linarith
  have hmeas_prod : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∑ j, p.2 j ≤ M - p.1} :=
    measurableSet_le
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd)
      (measurable_const.sub measurable_fst)
  have hmeas_eq : Measure.pi ν {x : Fin (n + 1) → ℝ | ∑ j, x j ≤ M} =
      ((ν i).prod (Measure.pi (ν ∘ i.succAbove)))
        {p : ℝ × (Fin n → ℝ) | ∑ j, p.2 j ≤ M - p.1} := by
    rw [← hpre, ← Measure.map_apply e.symm.measurable hmeas_set]
    have hsymm : ((ν i).prod (Measure.pi (ν ∘ i.succAbove))).map e.symm = Measure.pi ν :=
      hmp.symm.map_eq
    rw [hsymm]
  rw [measureReal_def, hmeas_eq, Measure.prod_apply hmeas_prod]
  have hsec : ∀ y : ℝ,
      Prod.mk y ⁻¹' {p : ℝ × (Fin n → ℝ) | ∑ j, p.2 j ≤ M - p.1} =
        {z : Fin n → ℝ | ∑ j, z j ≤ M - y} := fun y ↦ rfl
  simp_rw [hsec]
  have hanti : Antitone (fun y : ℝ ↦
      Measure.pi (ν ∘ i.succAbove) {z : Fin n → ℝ | ∑ j, z j ≤ M - y}) := fun y1 y2 hy ↦
    measure_mono fun z hz ↦ by
      change ∑ j, z j ≤ M - y1
      change ∑ j, z j ≤ M - y2 at hz
      linarith
  have hfin : ∀ᵐ y ∂(ν i),
      Measure.pi (ν ∘ i.succAbove) {z : Fin n → ℝ | ∑ j, z j ≤ M - y} < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  rw [← integral_toReal hanti.measurable.aemeasurable hfin]
  simp [measureReal_def]

private lemma pi_real_twoPointMeasure_eq_bernExpect {n : ℕ} {a b p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (M : ℝ) :
    (Measure.pi (fun i ↦ twoPointMeasure (a i) (b i) (p i))).real
        {x : Fin n → ℝ | ∑ j, x j ≤ M} =
      bernExpect p (fun ω ↦ if ∑ j, (if ω j then b j else a j) ≤ M then 1 else 0) := by
  induction n generalizing M with
  | zero =>
    have : ∀ i : Fin 0, IsProbabilityMeasure (twoPointMeasure (a i) (b i) (p i)) :=
      fun i ↦ i.elim0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, bernExpect, bernWeight, Finset.prod_empty,
      one_mul, Fintype.sum_unique]
    split_ifs with h0
    · have huniv : {x : Fin 0 → ℝ | (0 : ℝ) ≤ M} = Set.univ := by ext; simp [h0]
      rw [huniv, probReal_univ]
    · have hempty : {x : Fin 0 → ℝ | (0 : ℝ) ≤ M} = ∅ := by ext; simp [h0]
      rw [hempty, measureReal_empty]
  | succ n ih =>
    have : ∀ i : Fin (n + 1), IsProbabilityMeasure (twoPointMeasure (a i) (b i) (p i)) :=
      fun i ↦ isProbabilityMeasure_twoPointMeasure (hp i).1 (hp i).2
    have : ∀ j : Fin n, IsProbabilityMeasure (twoPointMeasure (a j.succ) (b j.succ) (p j.succ)) :=
      fun j ↦ isProbabilityMeasure_twoPointMeasure (hp j.succ).1 (hp j.succ).2
    rw [pi_real_sum_le_eq_integral (fun i ↦ twoPointMeasure (a i) (b i) (p i)) 0 M]
    have hanti : Antitone (fun y : ℝ ↦
        (Measure.pi (fun j : Fin n ↦
          twoPointMeasure (a j.succ) (b j.succ) (p j.succ))).real
          {z : Fin n → ℝ | ∑ j, z j ≤ M - y}) := fun y1 y2 hy ↦
      measureReal_mono fun z hz ↦ by
        change ∑ j, z j ≤ M - y1
        change ∑ j, z j ≤ M - y2 at hz
        linarith
    change ∫ y, (Measure.pi (fun j : Fin n ↦
        twoPointMeasure (a j.succ) (b j.succ) (p j.succ))).real
        {z : Fin n → ℝ | ∑ j, z j ≤ M - y} ∂(twoPointMeasure (a 0) (b 0) (p 0)) = _
    rw [integral_twoPointMeasure (hp 0).1 (hp 0).2 hanti.measurable,
      ih (fun j ↦ hp j.succ) (M - a 0), ih (fun j ↦ hp j.succ) (M - b 0),
      bernExpect_succ]
    rw [add_comm]
    congr 1
    · congr 1; unfold bernExpect
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1
      let ω' : Fin (n + 1) → Bool := Fin.cons true ω
      have hiff : (∑ j : Fin n, (if ω j then b j.succ else a j.succ) ≤ M - b 0) ↔
          (∑ j : Fin (n + 1), (if ω' j then b j else a j) ≤ M) := by
        rw [Fin.sum_univ_succ]
        simp only [ω', Fin.cons_zero, ↓reduceIte, Fin.cons_succ]
        constructor <;> intro h <;> linarith
      simp [ω', hiff]
    · congr 1; unfold bernExpect
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1
      let ω' : Fin (n + 1) → Bool := Fin.cons false ω
      have hiff : (∑ j : Fin n, (if ω j then b j.succ else a j.succ) ≤ M - a 0) ↔
          (∑ j : Fin (n + 1), (if ω' j then b j else a j) ≤ M) := by
        rw [Fin.sum_univ_succ]
        simp only [ω', Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ]
        constructor <;> intro h <;> linarith
      simp [ω', hiff]

private lemma pi_replace_prefix {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hnonneg : ∀ i, ∀ᵐ x ∂(ν i), 0 ≤ x) (hint : ∀ i, Integrable (fun x : ℝ ↦ x) (ν i))
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b p : Fin n → ℝ) (ν' : Fin n → Measure ℝ),
      (∀ i, IsProbabilityMeasure (ν' i)) ∧
      (∀ i, ∀ᵐ x ∂(ν' i), 0 ≤ x) ∧
      (∀ i, Integrable (fun x : ℝ ↦ x) (ν' i)) ∧
      (∀ i, ∫ x, x ∂(ν' i) = ∫ x, x ∂(ν i)) ∧
      (∀ i : Fin n, i.val < k →
        0 ≤ a i ∧ a i ≤ b i ∧ 0 ≤ p i ∧ p i ≤ 1 ∧
        (1 - p i) * a i + p i * b i = ∫ x, x ∂(ν i) ∧
        ν' i = twoPointMeasure (a i) (b i) (p i)) ∧
      (Measure.pi ν').real {x : Fin n → ℝ | ∑ j, x j ≤ M} ≤
        (Measure.pi ν).real {x : Fin n → ℝ | ∑ j, x j ≤ M} + k * ε := by
  induction k with
  | zero =>
    refine ⟨0, 0, 0, ν, inferInstance, hnonneg, hint, fun _ ↦ rfl, fun i hi ↦ by omega, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨a, b, p, ν1, hprob1, hnn1, hint1, hmean1, hpref1, hle1⟩ := ih (Nat.le_of_succ_le hk)
    cases n with
    | zero => omega
    | succ m =>
      have : ∀ i, IsProbabilityMeasure (ν1 i) := hprob1
      let idx : Fin (m + 1) := ⟨k, hk⟩
      have : ∀ j : Fin m, IsProbabilityMeasure ((ν1 ∘ idx.succAbove) j) :=
        fun j ↦ hprob1 (idx.succAbove j)
      let f : ℝ → ℝ := fun y ↦
        (Measure.pi (ν1 ∘ idx.succAbove)).real {z : Fin m → ℝ | ∑ j, z j ≤ M - y}
      have hf_anti : Antitone f := fun y1 y2 hy ↦
        measureReal_mono fun z hz ↦ by
          change ∑ j, z j ≤ M - y1
          change ∑ j, z j ≤ M - y2 at hz
          linarith
      have hf0 : ∀ y, 0 ≤ f y := fun y ↦ measureReal_nonneg
      have hf1 : ∀ y, f y ≤ 1 := fun y ↦ by
        calc f y ≤ (Measure.pi (ν1 ∘ idx.succAbove)).real Set.univ :=
              measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      obtain ⟨a0, b0, p0, ha0, hab0, hp0, hp1, hmean0, hf_le⟩ :=
        exists_two_point_le (hnn1 idx) (hint1 idx) hf_anti.measurable hf0 hf1 hε
      let ν2 : Fin (m + 1) → Measure ℝ := Function.update ν1 idx (twoPointMeasure a0 b0 p0)
      have hprob2 : ∀ i, IsProbabilityMeasure (ν2 i) := fun i ↦ by
        by_cases hi : i = idx
        · subst hi
          simp only [ν2, Function.update_self]
          exact isProbabilityMeasure_twoPointMeasure hp0 hp1
        · simp only [ν2, Function.update_of_ne hi]
          exact hprob1 i
      have : ∀ i, IsProbabilityMeasure (ν2 i) := hprob2
      have hnn2 : ∀ i, ∀ᵐ x ∂(ν2 i), 0 ≤ x := fun i ↦ by
        by_cases hi : i = idx
        · subst hi
          simp only [ν2, Function.update_self]
          exact ae_nonneg_twoPointMeasure ha0 (ha0.trans hab0)
        · simp only [ν2, Function.update_of_ne hi]
          exact hnn1 i
      have hint2 : ∀ i, Integrable (fun x : ℝ ↦ x) (ν2 i) := fun i ↦ by
        by_cases hi : i = idx
        · subst hi
          simp only [ν2, Function.update_self]
          exact integrable_id_twoPointMeasure a0 b0 p0
        · simp only [ν2, Function.update_of_ne hi]
          exact hint1 i
      have hmean2 : ∀ i, ∫ x, x ∂(ν2 i) = ∫ x, x ∂(ν i) := fun i ↦ by
        by_cases hi : i = idx
        · subst hi
          simp only [ν2, Function.update_self]
          have hI := integral_twoPointMeasure (a := a0) (b := b0) hp0 hp1 (f := fun x : ℝ ↦ x)
            measurable_id
          rw [hI, hmean0, hmean1]
        · simp [ν2, hi, hmean1]
      have hsucc_eq : ν2 ∘ idx.succAbove = ν1 ∘ idx.succAbove := by
        ext j; simp [ν2, Fin.succAbove_ne]
      have hstep : (Measure.pi ν2).real {x : Fin (m + 1) → ℝ | ∑ j, x j ≤ M} ≤
          (Measure.pi ν1).real {x : Fin (m + 1) → ℝ | ∑ j, x j ≤ M} + ε := by
        rw [pi_real_sum_le_eq_integral ν2 idx M, pi_real_sum_le_eq_integral ν1 idx M, hsucc_eq]
        change ∫ y, f y ∂(ν2 idx) ≤ (∫ y, f y ∂(ν1 idx)) + ε
        simp only [ν2, Function.update_self]
        rw [integral_twoPointMeasure hp0 hp1 hf_anti.measurable]
        exact hf_le
      refine ⟨Function.update a idx a0, Function.update b idx b0, Function.update p idx p0, ν2,
        hprob2, hnn2, hint2, hmean2, ?_, ?_⟩
      · intro i hi
        by_cases hEq : i = idx
        · subst hEq
          simp only [Function.update_self, ν2]
          exact ⟨ha0, hab0, hp0, hp1, hmean0.trans (hmean1 idx), trivial⟩
        · have hik : i.val < k := by
            have hne : i.val ≠ k := fun h ↦ hEq (Fin.ext h)
            omega
          simp only [Function.update_of_ne hEq, ν2]
          exact hpref1 i hik
      · push_cast
        linarith

private lemma feige_pi_measure {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hnonneg : ∀ i, ∀ᵐ x ∂(ν i), 0 ≤ x)
    (hint : ∀ i, Integrable (fun x : ℝ ↦ x) (ν i))
    (hmean_le : ∀ i, ∫ x, x ∂(ν i) ≤ 1) :
    (1 / 13 : ℝ) ≤
      (Measure.pi ν).real {x : Fin n → ℝ | ∑ i, x i ≤ (∑ i, ∫ t, t ∂(ν i)) + 1} := by
  set M : ℝ := (∑ i, ∫ t, t ∂(ν i)) + 1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε : 0 < δ / ((n : ℝ) + 1) := div_pos hδ (by positivity)
  obtain ⟨a, b, p, ν', _, _, _, _, hpref, hle⟩ :=
    pi_replace_prefix n le_rfl ν hnonneg hint M hε
  have hν'_eq : ν' = fun i ↦ twoPointMeasure (a i) (b i) (p i) := by
    ext i : 1; exact (hpref i i.isLt).2.2.2.2.2
  have ha : ∀ i, 0 ≤ a i := fun i ↦ (hpref i i.isLt).1
  have hab : ∀ i, a i ≤ b i := fun i ↦ (hpref i i.isLt).2.1
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ ⟨(hpref i i.isLt).2.2.1, (hpref i i.isLt).2.2.2.1⟩
  have hmean_eq : ∀ i, (1 - p i) * a i + p i * b i = ∫ t, t ∂(ν i) :=
    fun i ↦ (hpref i i.isLt).2.2.2.2.1
  have hmean_le' : ∀ i, (1 - p i) * a i + p i * b i ≤ 1 := fun i ↦
    (hmean_eq i).le.trans (hmean_le i)
  have hbern := feige_two_point_finite ha hab hp hmean_le'
  rw [hν'_eq, pi_real_twoPointMeasure_eq_bernExpect hp M] at hle
  have hM_eq : M = (∑ i, ((1 - p i) * a i + p i * b i)) + 1 := by
    simp only [M, hmean_eq]
  rw [hM_eq] at hle ⊢
  have hnδ : (n : ℝ) * (δ / ((n : ℝ) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Public theorem, base cases, and sharpness counterexamples -/

/-- **Feige's small-deviation inequality** (Feige 2006, *SIAM J. Comput.* 35, 964–984, Theorem 1;
Garnett 2020, *J. Comb. Theory Ser. A* 169, 105119, Theorem 1.1): if `Y 0, …, Y (n - 1)` are
independent measurable almost-surely nonnegative integrable random variables on a probability space
`(Ω, P)` with `𝔼[Y k] ≤ 1` for each `k < n`, then
`P(∑_{k < n} Y_k ≤ ∑_{k < n} 𝔼[Y_k] + 1) ≥ 1/13`. -/
theorem feige_sum_nonneg_le_mean_add_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P)
    (h_meas : ∀ k ∈ Finset.range n, Measurable (Y k))
    (h_nonneg : ∀ k ∈ Finset.range n, ∀ᵐ ω ∂P, 0 ≤ Y k ω)
    (h_int : ∀ k ∈ Finset.range n, Integrable (Y k) P)
    (h_mean_le : ∀ k ∈ Finset.range n, ∫ x, Y k x ∂P ≤ 1) :
    (1 / 13 : ℝ) ≤
      P.real {ω | ∑ k ∈ Finset.range n, Y k ω ≤ (∑ k ∈ Finset.range n, ∫ x, Y k x ∂P) + 1} := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ Y i.val ω
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦ h_meas i.val (Finset.mem_range.2 i.isLt)
  have hZ_indep : iIndepFun Z P := h_indep.precomp Fin.val_injective
  have hmap_eq : P.map (fun ω (i : Fin n) ↦ Z i ω) = Measure.pi (fun i ↦ P.map (Z i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ_meas i).aemeasurable)).1 hZ_indep
  let ν : Fin n → Measure ℝ := fun i ↦ P.map (Z i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hZ_meas i).aemeasurable).2 inferInstance
  have hν_nonneg : ∀ i, ∀ᵐ x ∂(ν i), 0 ≤ x := fun i ↦ by
    dsimp only [ν]
    exact (ae_map_iff (hZ_meas i).aemeasurable (measurableSet_Ici (a := (0 : ℝ)))).2
      (h_nonneg i.val (Finset.mem_range.2 i.isLt))
  have hν_int : ∀ i, Integrable (fun x : ℝ ↦ x) (ν i) := fun i ↦ by
    dsimp only [ν]
    exact (integrable_map_measure (g := id) (f := Z i) aestronglyMeasurable_id
      (hZ_meas i).aemeasurable).2 (h_int i.val (Finset.mem_range.2 i.isLt))
  have hν_mean_eq : ∀ i, ∫ t, t ∂(ν i) = ∫ ω, Z i ω ∂P := fun i ↦
    integral_map (hZ_meas i).aemeasurable aestronglyMeasurable_id
  have hν_mean_le : ∀ i, ∫ t, t ∂(ν i) ≤ 1 := fun i ↦ by
    rw [hν_mean_eq i]
    exact h_mean_le i.val (Finset.mem_range.2 i.isLt)
  have hpi := feige_pi_measure ν hν_nonneg hν_int hν_mean_le
  have hmeas_set : MeasurableSet {x : Fin n → ℝ | ∑ i, x i ≤ (∑ i, ∫ t, t ∂(ν i)) + 1} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hmeas_fun : Measurable (fun ω (i : Fin n) ↦ Z i ω) := measurable_pi_iff.2 hZ_meas
  have hmap_real : (Measure.pi ν).real {x : Fin n → ℝ | ∑ i, x i ≤ (∑ i, ∫ t, t ∂(ν i)) + 1} =
      P.real {ω | ∑ k ∈ Finset.range n, Y k ω ≤ (∑ k ∈ Finset.range n, ∫ x, Y k x ∂P) + 1} := by
    rw [← hmap_eq, measureReal_def, Measure.map_apply hmeas_fun hmeas_set, ← measureReal_def]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hν_mean_eq, Z]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω),
      Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x, Y k x ∂P)]
  rwa [hmap_real] at hpi

/-- Empty-sum base case of Feige's inequality under standard Lean axioms (`n = 0` gives probability
`1 ≥ 1/13`). -/
theorem feige_sum_nonneg_of_card_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) :
    (1 / 13 : ℝ) ≤
      P.real {ω | ∑ k ∈ Finset.range 0, Y k ω ≤ (∑ k ∈ Finset.range 0, ∫ x, Y k x ∂P) + 1} := by
  have huniv :
      {ω : Ω | ∑ k ∈ Finset.range 0, Y k ω ≤ (∑ k ∈ Finset.range 0, ∫ x, Y k x ∂P) + 1} =
        Set.univ := by
    ext ω
    simp
  rw [huniv, probReal_univ]
  norm_num

/-- Single-variable Markov base case of Feige's inequality under standard Lean axioms: when `n = 1`
and `𝔼[Y 0] ≤ 1`, Markov's inequality yields `P(Y 0 ≤ 𝔼[Y 0] + 1) ≥ 1/2 ≥ 1/13`. -/
theorem feige_single_nonneg_of_integral_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_meas : Measurable (Y 0)) (h_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y 0 ω)
    (h_int : Integrable (Y 0) P) (h_le : ∫ x, Y 0 x ∂P ≤ 1) :
    (1 / 13 : ℝ) ≤
      P.real {ω | ∑ k ∈ Finset.range 1, Y k ω ≤ (∑ k ∈ Finset.range 1, ∫ x, Y k x ∂P) + 1} := by
  simp only [Finset.range_one, Finset.sum_singleton]
  set μ := ∫ x, Y 0 x ∂P
  have hμ0 : 0 ≤ μ := integral_nonneg_of_ae h_nonneg
  have hpos : 0 < μ + 1 := by linarith
  have hmarkov : (μ + 1) * P.real {ω | μ + 1 ≤ Y 0 ω} ≤ μ :=
    mul_meas_ge_le_integral_of_nonneg h_nonneg h_int (μ + 1)
  have hgt_le : P.real {ω | μ + 1 < Y 0 ω} ≤ P.real {ω | μ + 1 ≤ Y 0 ω} :=
    measureReal_mono fun _ h ↦ le_of_lt (by simpa using h)
  have hcompl : {ω | Y 0 ω ≤ μ + 1} = {ω | μ + 1 < Y 0 ω}ᶜ := by
    ext ω
    simp [not_lt]
  have hmeas_lt : MeasurableSet {ω | μ + 1 < Y 0 ω} := measurableSet_lt measurable_const h_meas
  rw [hcompl, measureReal_compl hmeas_lt, probReal_univ]
  have hdiv : P.real {ω | μ + 1 ≤ Y 0 ω} ≤ μ / (μ + 1) :=
    (le_div_iff₀' hpos).2 hmarkov
  have hbound : μ / (μ + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  linarith

/-- Without the nonnegativity hypothesis, Feige's `1/13` lower bound fails even when `𝔼[Y 0] ≤ 1`:
taking `Y 0` equal to `-13` with probability `1/14` and `2` with probability `13/14` gives
`𝔼[Y 0] = 13/14 ≤ 1` and `P(Y 0 ≤ 𝔼[Y 0] + 1) = 1/14 < 1/13`. -/
theorem not_feige_without_nonneg :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Y : ℕ → Bool → ℝ),
      (∀ k, Measurable (Y k)) ∧
      (∀ k, Integrable (Y k) P) ∧
      (∀ k, ∫ x, Y k x ∂P ≤ 1) ∧
      P.real {ω | ∑ k ∈ Finset.range 1, Y k ω ≤ (∑ k ∈ Finset.range 1, ∫ x, Y k x ∂P) + 1} <
        (1 / 13 : ℝ) := by
  let P1 : Measure Bool := ENNReal.ofReal (1 / 14) • Measure.dirac true
  let P2 : Measure Bool := ENNReal.ofReal (13 / 14) • Measure.dirac false
  let P : Measure Bool := P1 + P2
  have hP1 : IsFiniteMeasure P1 := ⟨by simp [P1]⟩
  have hP2 : IsFiniteMeasure P2 := ⟨by simp [P2]⟩
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, P1, P2, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num : (0 : ℝ) ≤ 13 / 14)]
    norm_num
  let Y : ℕ → Bool → ℝ := fun _ b ↦ if b then -13 else 2
  have hint_eq : ∀ k, ∫ x, Y k x ∂P = 13 / 14 := fun k ↦ by
    simp only [P, P1, P2]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure]
    simp [Y]
    norm_num
  refine ⟨P, hP, Y, fun _ ↦ measurable_of_finite _, fun _ ↦ Integrable.of_finite,
    fun k ↦ by rw [hint_eq k]; norm_num, ?_⟩
  simp only [Finset.range_one, Finset.sum_singleton, hint_eq 0]
  have hset : {b : Bool | Y 0 b ≤ 13 / 14 + 1} = {true} := by
    ext b
    cases b <;> simp [Y] <;> norm_num
  rw [hset]
  have hmeas : P.real {true} = 1 / 14 := by
    simp [P, P1, P2, measureReal_def]
  rw [hmeas]
  norm_num

/-- Without the expectation bound `𝔼[Y k] ≤ 1`, Feige's `1/13` lower bound fails for nonnegative
variables: taking `Y 0` equal to `0` with probability `1/14` and `28` with probability `13/14`
gives `0 ≤ Y 0` everywhere, `𝔼[Y 0] = 26`, and `P(Y 0 ≤ 𝔼[Y 0] + 1) = 1/14 < 1/13`. -/
theorem not_feige_without_mean_le_one :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Y : ℕ → Bool → ℝ),
      iIndepFun Y P ∧
      (∀ k, Measurable (Y k)) ∧
      (∀ k b, 0 ≤ Y k b) ∧
      (∀ k, Integrable (Y k) P) ∧
      P.real {ω | ∑ k ∈ Finset.range 1, Y k ω ≤ (∑ k ∈ Finset.range 1, ∫ x, Y k x ∂P) + 1} <
        (1 / 13 : ℝ) := by
  let P1 : Measure Bool := ENNReal.ofReal (1 / 14) • Measure.dirac true
  let P2 : Measure Bool := ENNReal.ofReal (13 / 14) • Measure.dirac false
  let P : Measure Bool := P1 + P2
  have hP1 : IsFiniteMeasure P1 := ⟨by simp [P1]⟩
  have hP2 : IsFiniteMeasure P2 := ⟨by simp [P2]⟩
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, P1, P2, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num : (0 : ℝ) ≤ 13 / 14)]
    norm_num
  let Y : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then (if b then 0 else 28) else 0
  have h_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    have hconst_mem : ∀ k : ℕ, k ≠ 0 → ∀ s : Set ℝ, (0 : ℝ) ∈ s → Y k ⁻¹' s = Set.univ :=
      fun k hk s hs ↦ by ext b; simp [Y, hk, hs]
    have hconst_notMem : ∀ k : ℕ, k ≠ 0 → ∀ s : Set ℝ, (0 : ℝ) ∉ s → Y k ⁻¹' s = ∅ :=
      fun k hk s hs ↦ by ext b; simp [Y, hk, hs]
    by_cases h0 : (0 : ℕ) ∈ S
    · rw [← Finset.insert_erase h0, Finset.set_biInter_insert, Finset.prod_insert
        (Finset.notMem_erase 0 S)]
      by_cases hempty : ∃ k ∈ S.erase 0, (0 : ℝ) ∉ sets k
      · obtain ⟨k₀, hk₀, hnot0⟩ := hempty
        have hI : (⋂ i ∈ S.erase 0, Y i ⁻¹' sets i) = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun b hb ↦ by
            have hb0 := (Set.mem_iInter₂.1 hb) k₀ hk₀
            rwa [hconst_notMem k₀ (Finset.ne_of_mem_erase hk₀) _ hnot0] at hb0
        have hP0 : P (Y k₀ ⁻¹' sets k₀) = 0 := by
          rw [hconst_notMem k₀ (Finset.ne_of_mem_erase hk₀) _ hnot0, measure_empty]
        rw [hI, Set.inter_empty, measure_empty, Finset.prod_eq_zero hk₀ hP0, mul_zero]
      · push Not at hempty
        have hI : (⋂ i ∈ S.erase 0, Y i ⁻¹' sets i) = Set.univ :=
          Set.eq_univ_iff_forall.2 fun b ↦ Set.mem_iInter₂.2 fun k hk ↦ by
            rw [hconst_mem k (Finset.ne_of_mem_erase hk) _ (hempty k hk)]; trivial
        have hP1_prod : ∏ i ∈ S.erase 0, P (Y i ⁻¹' sets i) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            rw [hconst_mem k (Finset.ne_of_mem_erase hk) _ (hempty k hk), measure_univ]
        rw [hI, Set.inter_univ, hP1_prod, mul_one]
    · by_cases hempty : ∃ k ∈ S, (0 : ℝ) ∉ sets k
      · obtain ⟨k₀, hk₀, hnot0⟩ := hempty
        have hne0 : k₀ ≠ 0 := fun hEq ↦ h0 (hEq ▸ hk₀)
        have hI : (⋂ i ∈ S, Y i ⁻¹' sets i) = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun b hb ↦ by
            have hb0 := (Set.mem_iInter₂.1 hb) k₀ hk₀
            rwa [hconst_notMem k₀ hne0 _ hnot0] at hb0
        have hP0 : P (Y k₀ ⁻¹' sets k₀) = 0 := by
          rw [hconst_notMem k₀ hne0 _ hnot0, measure_empty]
        rw [hI, measure_empty, Finset.prod_eq_zero hk₀ hP0]
      · push Not at hempty
        have hI : (⋂ i ∈ S, Y i ⁻¹' sets i) = Set.univ :=
          Set.eq_univ_iff_forall.2 fun b ↦ Set.mem_iInter₂.2 fun k hk ↦ by
            rw [hconst_mem k (fun hEq ↦ h0 (hEq ▸ hk)) _ (hempty k hk)]; trivial
        have hP1_prod : ∏ i ∈ S, P (Y i ⁻¹' sets i) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            rw [hconst_mem k (fun hEq ↦ h0 (hEq ▸ hk)) _ (hempty k hk), measure_univ]
        rw [hI, measure_univ, hP1_prod]
  refine ⟨P, hP, Y, h_indep, fun _ ↦ measurable_of_finite _,
    fun k b ↦ by dsimp only [Y]; split_ifs <;> norm_num,
    fun _ ↦ Integrable.of_finite, ?_⟩
  simp only [Finset.range_one, Finset.sum_singleton]
  have hint : ∫ x, Y 0 x ∂P = 26 := by
    simp only [P, P1, P2]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure]
    simp [Y]
    norm_num
  rw [hint]
  have hset : {b : Bool | Y 0 b ≤ 26 + 1} = {true} := by
    ext b
    cases b <;> simp [Y] <;> norm_num
  rw [hset]
  have hmeas : P.real {true} = 1 / 14 := by
    simp [P, P1, P2, measureReal_def]
  rw [hmeas]
  norm_num

end ProbabilityTheory
