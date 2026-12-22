module

public import PaperLib.NumberTheory.Diophantine.Shlapentokh.PellChebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Unified Shlapentokh–Denef–Pheidas Integer Predicate over Rings of Algebraic Integers

This module constructs the unified Davis–Denef–Pheidas–Shlapentokh existential predicate
`NumberField.ShlapentokhIntPred` relative to an infinite place `w₀` whose complement consists
entirely of real places (`∀ w ≠ w₀, w.IsReal`), working uniformly for both totally real number
fields (`r₂ = 0`, `r₁ ≥ 2`) and number fields with one complex place (`r₂ = 1`, `r₁ ≥ 1`).

Every algebraic integer `z ∈ 𝓞 K` satisfying `ShlapentokhIntPred w₀ hreal z` lies in
`Set.range (Int.cast : ℤ → 𝓞 K)` (`ShlapentokhIntPred.mem_range_intCast`), and conversely every
rational integer `z = 4 * t + 1` (`t ≥ 1`) satisfies `ShlapentokhIntPred w₀ hreal z`
(`shlapentokhIntPred_four_mul_add_one`).

## References

* J. Denef, *Diophantine sets over algebraic integer rings. II*, Trans. Amer. Math. Soc. **257**
  (1980), no. 1, 227–236.
* T. Pheidas, *Hilbert's tenth problem for a class of rings of algebraic integers*, Proc. Amer.
  Math. Soc. **104** (1988), no. 2, 611–620.
* A. Shlapentokh, *Extension of Hilbert's tenth problem to some algebraic number fields*, Comm.
  Pure Appl. Math. **42** (1989), no. 7, 939–962.
* A. Shlapentokh, *Hilbert's Tenth Problem: Diophantine Classes and Extensions to Global Fields*,
  New Mathematical Monographs **7**, Cambridge University Press, 2007, Ch. 7, §7.2.
* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Shlapentokh

open NumberField

/-- Explicit threshold constant `2 ^ (10 * [K : ℚ] + 10)` used in `ShlapentokhIntPred`. -/
noncomputable def shlapentokhBound (K : Type*) [Field K] [NumberField K] : ℕ :=
  2 ^ (10 * Module.finrank ℚ K + 10)

section UnifiedPredicate

variable {K : Type*} [Field K] [NumberField K]

/-- **Unified Davis–Denef–Pheidas–Shlapentokh predicate** relative to an infinite place `w₀`
whose complement consists entirely of real places (`∀ w ≠ w₀, w.IsReal`). Every `z ∈ 𝓞 K`
satisfying `ShlapentokhIntPred w₀ hreal z` is a rational integer (`z ∈ ℤ`), and conversely every
rational integer `z = 4 * t + 1` (`t ≥ 1`) satisfies `ShlapentokhIntPred w₀ hreal z`. -/
def ShlapentokhIntPred (w₀ : InfinitePlace K)
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (z : 𝓞 K) : Prop :=
  let B : ℕ := shlapentokhBound K
  ∃ b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅ : 𝓞 K,
    z ≠ 0 ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((z - 1 : 𝓞 K) : K)) ∧
    b ≠ 0 ∧
    b = z * c ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 - (B : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K) ∧
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 + (B : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K)) ∧
    x₁ ^ 2 - (b ^ 2 - 1) * y₁ ^ 2 = 1 ∧
    y₁ ≠ 0 ∧ y₁ - 1 ≠ 0 ∧ y₁ + 1 ≠ 0 ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * y₁ - 1 : 𝓞 K) : K)) ∧
    X_L ^ 2 - (b ^ 2 - 1) * Y_L ^ 2 = 1 ∧
    Y_L ≠ 0 ∧
    Y_L = y₁ ^ 2 * t₁ ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * X_L - 1 : 𝓞 K) : K)) ∧
    a ≠ 0 ∧
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 - (B : 𝓞 K) * a : 𝓞 K) : K) ∧
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((1 + (B : 𝓞 K) * a : 𝓞 K) : K)) ∧
    a - b = X_L * t₂ ∧
    a - 1 = y₁ * t₃ ∧
    u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 ∧
    v - y₁ = X_L * t₄ ∧
    v - z = y₁ * t₅

/-- Unfolding characterization of `ShlapentokhIntPred` for cross-module callers. -/
theorem shlapentokhIntPred_iff (w₀ : InfinitePlace K)
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (z : 𝓞 K) :
    ShlapentokhIntPred w₀ hreal z ↔
      ∃ b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅ : 𝓞 K,
        z ≠ 0 ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((z - 1 : 𝓞 K) : K)) ∧
        b ≠ 0 ∧
        b = z * c ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 - (shlapentokhBound K : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K) ∧
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 + (shlapentokhBound K : 𝓞 K) * z ^ 2 * b : 𝓞 K) : K)) ∧
        x₁ ^ 2 - (b ^ 2 - 1) * y₁ ^ 2 = 1 ∧
        y₁ ≠ 0 ∧ y₁ - 1 ≠ 0 ∧ y₁ + 1 ≠ 0 ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * y₁ - 1 : 𝓞 K) : K)) ∧
        X_L ^ 2 - (b ^ 2 - 1) * Y_L ^ 2 = 1 ∧
        Y_L ≠ 0 ∧
        Y_L = y₁ ^ 2 * t₁ ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * X_L - 1 : 𝓞 K) : K)) ∧
        a ≠ 0 ∧
        (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 - (shlapentokhBound K : 𝓞 K) * a : 𝓞 K) : K) ∧
          0 < InfinitePlace.embedding_of_isReal (hreal w hw)
            ((1 + (shlapentokhBound K : 𝓞 K) * a : 𝓞 K) : K)) ∧
        a - b = X_L * t₂ ∧
        a - 1 = y₁ * t₃ ∧
        u ^ 2 - (a ^ 2 - 1) * v ^ 2 = 1 ∧
        v - y₁ = X_L * t₄ ∧
        v - z = y₁ * t₅ := by rfl

private lemma sixteen_pow_ge_sq {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) + 1) ^ 2 ≤ (16 : ℝ) ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => norm_num
      | succ l =>
        have hih := ih (by omega)
        have h1 : ((l + 2 : ℕ) : ℝ) + 1 = (l : ℝ) + 3 := by push_cast; ring
        have h2 : ((l + 3 : ℕ) : ℝ) + 1 = (l : ℝ) + 4 := by push_cast; ring
        have hpow : (16 : ℝ) ^ (l + 2) = 16 * (16 : ℝ) ^ (l + 1) := by rw [pow_succ']
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [h1] at hih
        rw [h2, hpow]
        nlinarith [sq_nonneg ((l : ℝ))]

private lemma erase_nonempty_of_nrRealPlaces_pos [DecidableEq (InfinitePlace K)]
    {w₀ : InfinitePlace K}
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K) :
    (Finset.univ.erase w₀).Nonempty := by
  have hcard : 2 ≤ Fintype.card (InfinitePlace K) := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have herase : 1 ≤ (Finset.univ.erase w₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]
    omega
  exact Finset.card_pos.mp herase

omit [NumberField K] in
private lemma infPlace_sub_le (w : InfinitePlace K) (x y : K) :
    w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField K] in
private lemma infPlace_mul_sign (w : InfinitePlace K) (r : 𝓞 K) {e : ℤ} (he : e ^ 2 = 1) :
    w (((e : 𝓞 K) * r : 𝓞 K) : K) = w (r : K) := by
  rcases sq_eq_one_iff.mp he with rfl | rfl
  · simp
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, map_neg,
      ← InfinitePlace.norm_embedding_eq, norm_neg]

omit [NumberField K] in
private lemma infPlace_pellY_le_two_of_isReal {w : InfinitePlace K} (hr : w.IsReal)
    {b : 𝓞 K} (hb : w (b : K) ≤ 1 / 2) (k : ℕ) :
    w ((pellY b k : 𝓞 K) : K) ≤ 2 := by
  let σ := InfinitePlace.embedding_of_isReal hr
  have hσ_abs : ∀ x : K, |σ x| = w x := fun x => by
    rw [← Real.norm_eq_abs]
    exact InfinitePlace.norm_embedding_of_isReal hr x
  have ha_le : |σ (b : K)| ≤ 1 / 2 := by rw [hσ_abs]; exact hb
  have hmap : σ ((pellY b k : 𝓞 K) : K) = pellY (σ (b : K)) k :=
    map_pellY (σ.comp (algebraMap (𝓞 K) K)) b k
  rw [← hσ_abs, hmap]
  exact abs_pellY_le_two_of_abs_le_half ha_le k

private lemma sq_cast_eq_one {R : Type*} [CommRing R] {e : ℤ} (he : e ^ 2 = 1) :
    (e : R) ^ 2 = 1 := by
  rw [← Int.cast_pow, he, Int.cast_one]

private lemma two_le_norm_emb_of_pow_le {w₀ : InfinitePlace K} {b : 𝓞 K}
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K)) :
    2 ≤ ‖w₀.embedding (b : K)‖ := by
  rw [InfinitePlace.norm_embedding_eq]
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ w₀ (b : K) := hw₀b_ge

/-- Step 3a of soundness: `m ∣ L`. -/
private lemma shlapentokh_m_dvd_L {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {b y₁ Y_L t₁ : 𝓞 K} {m L : ℕ} {ε₂ δ₂ : ℤ}
    (hm_ge2 : 2 ≤ m)
    (hε₂ : ε₂ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1)
    (hy₁_eq : y₁ = (ε₂ : 𝓞 K) * pellY b m)
    (hYL_eq : Y_L = (δ₂ : 𝓞 K) * pellY b L)
    (hYL_dvd : Y_L = y₁ ^ 2 * t₁)
    (hb_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) ≤ 1 / 2)
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K))
    (hy₁_real_gt : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 / 2 < w (y₁ : K)) :
    m ∣ L := by
  classical
  set n := Module.finrank ℚ K
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ r : 𝓞 K, ‖φ₀ r‖ = w₀ (r : K) := fun r =>
    InfinitePlace.norm_embedding_eq w₀ (r : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := two_le_norm_emb_of_pow_le hw₀b_ge
  let q := L / m
  let r := L % m
  have hL_eq : m * q + r = L := Nat.div_add_mod L m
  have hr_lt : r < m := Nat.mod_lt L (by omega)
  have hpell_dvd : pellY b m ∣ pellY b L := by
    refine ⟨(ε₂ : 𝓞 K) * (δ₂ : 𝓞 K) * y₁ * t₁, ?_⟩
    have h1 : (δ₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hδ₂
    have h3 : (δ₂ : 𝓞 K) * pellY b L = (ε₂ : 𝓞 K) * pellY b m * y₁ * t₁ := by
      rw [← hYL_eq, ← hy₁_eq, hYL_dvd]; ring
    linear_combination (δ₂ : 𝓞 K) * h3 - pellY b L * h1
  have hpell_r : pellY b m ∣ pellY b r := by
    have hadd := pellY_add b (m * q) r
    rw [hL_eq] at hadd
    have hmq := pellY_dvd_pellY_mul b m q
    have hdiv_prod : pellY b m ∣ pellX b (m * q) * pellY b r := by
      obtain ⟨d₁, hd₁⟩ := hpell_dvd
      obtain ⟨d₂, hd₂⟩ := hmq
      refine ⟨d₁ - d₂ * pellX b r, ?_⟩
      linear_combination hd₁ - hadd - pellX b r * hd₂
    obtain ⟨d₃, hd₃⟩ := hdiv_prod
    obtain ⟨d₂, hd₂⟩ := hmq
    refine ⟨pellX b (m * q) * d₃ - (b ^ 2 - 1) * d₂ * pellY b (m * q) * pellY b r, ?_⟩
    linear_combination pellX b (m * q) * hd₃ - pellY b r * pell_eq b (m * q) -
      (b ^ 2 - 1) * pellY b (m * q) * pellY b r * hd₂
  by_contra hnot
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hnot (Nat.dvd_of_mod_eq_zero hr0)
  obtain ⟨w_quot, hw_quot⟩ := hpell_r
  have hwq0 : w_quot ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw_quot
    have hpos := norm_pellY_pos hφ₀b_ge2 hr_pos
    have hmap0 : pellY (φ₀ b) r = 0 := by rw [← map_pellY φ₀, hw_quot, map_zero]
    rw [hmap0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hprod := one_le_prod_infinitePlace_of_ne_zero hwq0
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
  have hrest : ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult ≤ (4 : ℝ) ^ n := by
    calc ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult
        ≤ ∏ _w ∈ Finset.univ.erase w₀, (4 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
          have hne := Finset.ne_of_mem_erase hw
          rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
          have hmul : w ((pellY b r : 𝓞 K) : K) = w ((pellY b m : 𝓞 K) : K) * w (w_quot : K) := by
            have hK : ((pellY b r : 𝓞 K) : K) = ((pellY b m : 𝓞 K) : K) * (w_quot : K) := by
              rw [hw_quot]; push_cast; rfl
            rw [hK, map_mul]
          have hnum_le : w ((pellY b r : 𝓞 K) : K) ≤ 2 :=
            infPlace_pellY_le_two_of_isReal (hreal w hne) (hb_le_half w hne) r
          have hden_gt : (1 : ℝ) / 2 < w ((pellY b m : 𝓞 K) : K) := by
            have h1 := hy₁_real_gt w hne
            rw [hy₁_eq, infPlace_mul_sign w _ hε₂] at h1
            exact h1
          nlinarith [apply_nonneg w (w_quot : K)]
      _ = (4 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const _
      _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀)
  have hw₀_lt : w₀ (w_quot : K) < ((2 : ℝ) ^ (5 * n + 5))⁻¹ := by
    have hmul : w₀ ((pellY b r : 𝓞 K) : K) = w₀ ((pellY b m : 𝓞 K) : K) * w₀ (w_quot : K) := by
      have hK : ((pellY b r : 𝓞 K) : K) = ((pellY b m : 𝓞 K) : K) * (w_quot : K) := by
        rw [hw_quot]; push_cast; rfl
      rw [hK, map_mul]
    have hYm_ge :
        (2 * w₀ (b : K) - 1) * w₀ ((pellY b r : 𝓞 K) : K) ≤ w₀ ((pellY b m : 𝓞 K) : K) := by
      have hstep := norm_pellY_succ_ge hφ₀b_ge2 r
      have hmono : ‖pellY (φ₀ b) (r + 1)‖ ≤ ‖pellY (φ₀ b) m‖ :=
        (norm_pellY_strictMono hφ₀b_ge2).monotone hr_lt
      have h1 : (2 * ‖φ₀ b‖ - 1) * ‖pellY (φ₀ b) r‖ ≤ ‖pellY (φ₀ b) m‖ := hstep.trans hmono
      rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm, hφ₀_norm] at h1
      exact h1
    have hYm_pos : 0 < w₀ ((pellY b m : 𝓞 K) : K) := by
      have h1 := norm_pellY_pos hφ₀b_ge2 (by omega : 1 ≤ m)
      rw [← map_pellY φ₀, hφ₀_norm] at h1
      exact h1
    have hYr_pos : 0 < w₀ ((pellY b r : 𝓞 K) : K) := by
      have h1 := norm_pellY_pos hφ₀b_ge2 hr_pos
      rw [← map_pellY φ₀, hφ₀_norm] at h1
      exact h1
    have h2b : (2 : ℝ) ^ (5 * n + 5) < 2 * w₀ (b : K) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (5 * n + 5) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hlt1 : (2 : ℝ) ^ (5 * n + 5) * w₀ ((pellY b r : 𝓞 K) : K) < w₀ ((pellY b m : 𝓞 K) : K) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h2b hYr_pos) hYm_ge
    rw [hmul] at hlt1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 * n + 5) := by positivity
    have hmul_pos : (2 : ℝ) ^ (5 * n + 5) * w₀ (w_quot : K) < 1 := by nlinarith [hYm_pos]
    rw [inv_eq_one_div, lt_div_iff₀' hpos]
    exact hmul_pos
  have hw₀_pow_lt : w₀ (w_quot : K) ^ w₀.mult < ((2 : ℝ) ^ (5 * n + 5))⁻¹ := by
    have hlt1 : w₀ (w_quot : K) < 1 :=
      lt_of_lt_of_le hw₀_lt (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have hle := pow_le_of_le_one (apply_nonneg _ _) hlt1.le
      (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
    exact lt_of_le_of_lt hle hw₀_lt
  have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hlt_one :
      w₀ (w_quot : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult < 1 := by
    calc w₀ (w_quot : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (w_quot : K) ^ w.mult
        ≤ w₀ (w_quot : K) ^ w₀.mult * (4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _)
      _ < ((2 : ℝ) ^ (5 * n + 5))⁻¹ * (4 : ℝ) ^ n :=
          mul_lt_mul_of_pos_right hw₀_pow_lt (by positivity)
      _ < 1 := by
          rw [h4n, inv_mul_lt_iff₀ (by positivity), mul_one]
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

omit [NumberField K] in
/-- Step 3b of soundness: `y₁ ∣ L` once `L = m * q`. -/
private lemma shlapentokh_y₁_dvd_L {b y₁ Y_L t₁ : 𝓞 K} {m L q : ℕ} {ε₂ δ₂ : ℤ}
    (hLq : L = m * q) (hy₁0 : y₁ ≠ 0)
    (hε₂ : ε₂ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1)
    (hy₁_eq : y₁ = (ε₂ : 𝓞 K) * pellY b m)
    (hYL_eq : Y_L = (δ₂ : 𝓞 K) * pellY b L)
    (hYL_dvd : Y_L = y₁ ^ 2 * t₁) :
    y₁ ∣ (L : 𝓞 K) := by
  obtain ⟨C, hC⟩ := pellY_mul_mod_cube b m q
  have hdiv : pellY b m ∣ (q : 𝓞 K) * pellX b m ^ (q - 1) := by
    have h1 : pellY b m * ((q : 𝓞 K) * pellX b m ^ (q - 1)) =
        pellY b m * ((δ₂ : 𝓞 K) * pellY b m * t₁ - C * pellY b m ^ 2) := by
      have hY : pellY b (m * q) = (δ₂ : 𝓞 K) * pellY b m ^ 2 * t₁ := by
        have hδ2 : (δ₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hδ₂
        have hε2 : (ε₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hε₂
        have hYL' : (δ₂ : 𝓞 K) * pellY b (m * q) = (ε₂ : 𝓞 K) ^ 2 * pellY b m ^ 2 * t₁ := by
          rw [← hLq, ← hYL_eq, hYL_dvd, hy₁_eq]; ring
        linear_combination (δ₂ : 𝓞 K) * hYL' - pellY b (m * q) * hδ2 +
          (δ₂ : 𝓞 K) * pellY b m ^ 2 * t₁ * hε2
      linear_combination hY - hC
    have hpell_ne : pellY b m ≠ 0 := by
      intro h0; apply hy₁0; rw [hy₁_eq, h0, mul_zero]
    have h2 := mul_left_cancel₀ hpell_ne h1
    exact ⟨(δ₂ : 𝓞 K) * t₁ - C * pellY b m, by linear_combination h2⟩
  have hcop : ∀ j : ℕ, pellY b m ∣ (q : 𝓞 K) * pellX b m ^ j → pellY b m ∣ (q : 𝓞 K) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply ih
      obtain ⟨d, hd⟩ := hj
      refine ⟨pellX b m * d - (b ^ 2 - 1) * pellY b m * (q : 𝓞 K) * pellX b m ^ j, ?_⟩
      have hpow : pellX b m ^ (j + 1) = pellX b m * pellX b m ^ j := pow_succ' _ _
      rw [hpow] at hd
      linear_combination pellX b m * hd - (q : 𝓞 K) * pellX b m ^ j * pell_eq b m
  have hy_dvd_q : y₁ ∣ (q : 𝓞 K) := by
    obtain ⟨d, hd⟩ := hcop (q - 1) hdiv
    refine ⟨(ε₂ : 𝓞 K) * d, ?_⟩
    have hε2 : (ε₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hε₂
    rw [hy₁_eq]
    linear_combination hd - pellY b m * d * hε2
  obtain ⟨d, hd⟩ := hy_dvd_q
  refine ⟨(m : 𝓞 K) * d, ?_⟩
  rw [hLq, Nat.cast_mul, hd]; ring

/-- Step 4 of soundness: step-down congruence modulo `X_L` forces `r = m`. -/
private lemma shlapentokh_r_eq_m {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {b X_L : 𝓞 K} {m L r : ℕ} {δ₁ e : ℤ}
    (hL_pos : 1 ≤ L) (hr_le : r ≤ L) (hm_le_L : m ≤ L)
    (hδ₁ : δ₁ ^ 2 = 1) (he : e ^ 2 = 1)
    (hXL_eq : X_L = (δ₁ : 𝓞 K) * pellX b L)
    (hb_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) ≤ 1 / 2)
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K))
    (hXL_real_gt : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 / 2 < w (X_L : K))
    (hXL_dvd_diff : pellX b L ∣ pellY b r - (e : 𝓞 K) * pellY b m) :
    r = m := by
  classical
  set n := Module.finrank ℚ K
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ x : 𝓞 K, ‖φ₀ x‖ = w₀ (x : K) := fun x =>
    InfinitePlace.norm_embedding_eq w₀ (x : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := two_le_norm_emb_of_pow_le hw₀b_ge
  obtain ⟨w_diff, hw_diff⟩ := hXL_dvd_diff
  have hw_zero : w_diff = 0 := by
    by_contra hne
    have hprod := one_le_prod_infinitePlace_of_ne_zero hne
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult ≤ (8 : ℝ) ^ n := by
      calc ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, (8 : ℝ) := by
            refine Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne_w := Finset.ne_of_mem_erase hw
            rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
            have hmul : w ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
                w ((pellX b L : 𝓞 K) : K) * w (w_diff : K) := by
              have hK : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
                  ((pellX b L : 𝓞 K) : K) * (w_diff : K) := by rw [hw_diff]; push_cast; rfl
              rw [hK, map_mul]
            have hnum_le : w ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) ≤ 4 := by
              have hr2 : w ((pellY b r : 𝓞 K) : K) ≤ 2 :=
                infPlace_pellY_le_two_of_isReal (hreal w hne_w) (hb_le_half w hne_w) r
              have hm2 : w ((pellY b m : 𝓞 K) : K) ≤ 2 :=
                infPlace_pellY_le_two_of_isReal (hreal w hne_w) (hb_le_half w hne_w) m
              have htri :=
                infPlace_sub_le w ((pellY b r : 𝓞 K) : K) (((e : 𝓞 K) * pellY b m : 𝓞 K) : K)
              rw [infPlace_mul_sign w _ he] at htri
              have hcast : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
                  ((pellY b r : 𝓞 K) : K) - (((e : 𝓞 K) * pellY b m : 𝓞 K) : K) := by
                push_cast; rfl
              rw [hcast]
              linarith
            have hden_gt : (1 : ℝ) / 2 < w ((pellX b L : 𝓞 K) : K) := by
              have h1 := hXL_real_gt w hne_w
              rw [hXL_eq, infPlace_mul_sign w _ hδ₁] at h1
              exact h1
            nlinarith [apply_nonneg w (w_diff : K)]
        _ = (8 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const _
        _ ≤ (8 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀)
    have hw₀_lt : w₀ (w_diff : K) < ((2 : ℝ) ^ (5 * n + 3))⁻¹ := by
      have hmul : w₀ ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
          w₀ ((pellX b L : 𝓞 K) : K) * w₀ (w_diff : K) := by
        have hK : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
            ((pellX b L : 𝓞 K) : K) * (w_diff : K) := by rw [hw_diff]; push_cast; rfl
        rw [hK, map_mul]
      have hnum_le : w₀ ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) ≤
          2 * w₀ ((pellY b L : 𝓞 K) : K) := by
        have hrL : w₀ ((pellY b r : 𝓞 K) : K) ≤ w₀ ((pellY b L : 𝓞 K) : K) := by
          have h1 := (norm_pellY_strictMono hφ₀b_ge2).monotone hr_le
          rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm] at h1
          exact h1
        have hmL : w₀ ((pellY b m : 𝓞 K) : K) ≤ w₀ ((pellY b L : 𝓞 K) : K) := by
          have h1 := (norm_pellY_strictMono hφ₀b_ge2).monotone hm_le_L
          rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm] at h1
          exact h1
        have htri := infPlace_sub_le w₀ ((pellY b r : 𝓞 K) : K) (((e : 𝓞 K) * pellY b m : 𝓞 K) : K)
        rw [infPlace_mul_sign w₀ _ he] at htri
        have hcast : ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) =
            ((pellY b r : 𝓞 K) : K) - (((e : 𝓞 K) * pellY b m : 𝓞 K) : K) := by
          push_cast; rfl
        rw [hcast]; linarith
      have hXL_ge : (w₀ (b : K) - 1) * w₀ ((pellY b L : 𝓞 K) : K) ≤ w₀ ((pellX b L : 𝓞 K) : K) := by
        have h1 := norm_pellX_ge_mul_norm_pellY hφ₀b_ge2 hL_pos
        rw [← map_pellX φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm, hφ₀_norm] at h1
        exact h1
      have hYL_pos : 0 < w₀ ((pellY b L : 𝓞 K) : K) := by
        have h1 := norm_pellY_pos hφ₀b_ge2 hL_pos
        rw [← map_pellY φ₀, hφ₀_norm] at h1
        exact h1
      have h2b : 2 * (2 : ℝ) ^ (5 * n + 3) < w₀ (b : K) - 1 := by
        have h1 : 2 * (2 : ℝ) ^ (5 * n + 3) = (2 : ℝ) ^ (5 * n + 4) := by rw [← pow_succ']
        have h2 : (2 : ℝ) ^ (5 * n + 4) + 1 < (2 : ℝ) ^ (5 * n + 5) := by
          have hpow5 : (2 : ℝ) ^ (5 * n + 5) = 2 * (2 : ℝ) ^ (5 * n + 4) := by
            rw [show 5 * n + 5 = (5 * n + 4) + 1 by omega, pow_succ']
          have : (1 : ℝ) < (2 : ℝ) ^ (5 * n + 4) := one_lt_pow₀ (by norm_num) (by omega)
          linarith
        linarith
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 * n + 3) := by positivity
      have hw₀_pos : 0 < w₀ (w_diff : K) := InfinitePlace.pos_iff.mpr (by exact_mod_cast hne)
      have hmul_lt : (2 : ℝ) ^ (5 * n + 3) * w₀ (w_diff : K) < 1 := by
        have h1 : (w₀ (b : K) - 1) * w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K) ≤
            2 * w₀ ((pellY b L : 𝓞 K) : K) := by
          calc (w₀ (b : K) - 1) * w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K)
              ≤ w₀ ((pellX b L : 𝓞 K) : K) * w₀ (w_diff : K) :=
                mul_le_mul_of_nonneg_right hXL_ge hw₀_pos.le
            _ = w₀ ((pellY b r - (e : 𝓞 K) * pellY b m : 𝓞 K) : K) := hmul.symm
            _ ≤ 2 * w₀ ((pellY b L : 𝓞 K) : K) := hnum_le
        have h2 : 2 * (2 : ℝ) ^ (5 * n + 3) * (w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K)) <
            (w₀ (b : K) - 1) * (w₀ ((pellY b L : 𝓞 K) : K) * w₀ (w_diff : K)) :=
          mul_lt_mul_of_pos_right h2b (mul_pos hYL_pos hw₀_pos)
        have h3 : 2 * ((2 : ℝ) ^ (5 * n + 3) * w₀ (w_diff : K)) * w₀ ((pellY b L : 𝓞 K) : K) <
            2 * 1 * w₀ ((pellY b L : 𝓞 K) : K) := by linarith
        nlinarith [hYL_pos]
      rw [inv_eq_one_div, lt_div_iff₀' hpos]
      exact hmul_lt
    have hw₀_pow_lt : w₀ (w_diff : K) ^ w₀.mult < ((2 : ℝ) ^ (5 * n + 3))⁻¹ := by
      have hlt1 : w₀ (w_diff : K) < 1 :=
        lt_of_lt_of_le hw₀_lt (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      have hle := pow_le_of_le_one (apply_nonneg _ _) hlt1.le
        (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
      exact lt_of_le_of_lt hle hw₀_lt
    have h8n : (8 : ℝ) ^ n = (2 : ℝ) ^ (3 * n) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    have hlt_one : w₀ (w_diff : K) ^ w₀.mult *
        ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult < 1 := by
      calc w₀ (w_diff : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (w_diff : K) ^ w.mult
          ≤ w₀ (w_diff : K) ^ w₀.mult * (8 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _)
        _ < ((2 : ℝ) ^ (5 * n + 3))⁻¹ * (8 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hw₀_pow_lt (by positivity)
        _ < 1 := by
            rw [h8n, inv_mul_lt_iff₀ (by positivity), mul_one]
            exact pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [hw_zero, mul_zero] at hw_diff
  have heq : pellY b r = (e : 𝓞 K) * pellY b m := sub_eq_zero.mp hw_diff
  have hnorm_eq : ‖pellY (φ₀ b) r‖ = ‖pellY (φ₀ b) m‖ := by
    have h1 := congrArg (fun t : 𝓞 K => w₀ (t : K)) heq
    rw [infPlace_mul_sign w₀ _ he] at h1
    rw [← map_pellY φ₀, ← map_pellY φ₀, hφ₀_norm, hφ₀_norm]
    exact h1
  exact (norm_pellY_strictMono hφ₀b_ge2).injective hnorm_eq

/-- Step 5 of soundness: norm comparison forces `z = s₀ * m`. -/
private lemma shlapentokh_norm_forces_eq [DecidableEq (InfinitePlace K)]
    (hdeg : 2 ≤ Module.finrank ℚ K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {z b y₁ : 𝓞 K} {m : ℕ} {ε₂ s₀ : ℤ}
    (hm_ge2 : 2 ≤ m) (hε₂ : ε₂ ^ 2 = 1) (hs₀ : s₀ ^ 2 = 1)
    (hy₁_eq : y₁ = (ε₂ : 𝓞 K) * pellY b m)
    (hz_w_gt1 : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 < w (z : K))
    (hy₁_real_gt : ∀ (w : InfinitePlace K), w ≠ w₀ → 1 / 2 < w (y₁ : K))
    (hw₀b_ge : (2 : ℝ) ^ (5 * Module.finrank ℚ K + 5) ≤ w₀ (b : K))
    (hw₀b_pow_ge1 : (shlapentokhBound K : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤
      w₀ (b : K) ^ w₀.mult)
    (hw₀b_pow_ge2 : (shlapentokhBound K : ℝ) * w₀ (z : K) ^ w₀.mult *
      ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤ w₀ (b : K) ^ w₀.mult)
    (hy₁_dvd_zm : y₁ ∣ z - (s₀ : 𝓞 K) * (m : 𝓞 K)) :
    z = (s₀ : 𝓞 K) * (m : 𝓞 K) := by
  set n := Module.finrank ℚ K
  set B : ℕ := shlapentokhBound K
  have hB_def : (B : ℝ) = (2 : ℝ) ^ (10 * n + 10) := by
    simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat, n]
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by rw [hB_def]; exact one_le_pow₀ (by norm_num)
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ r : 𝓞 K, ‖φ₀ r‖ = w₀ (r : K) := fun r =>
    InfinitePlace.norm_embedding_eq w₀ (r : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := two_le_norm_emb_of_pow_le hw₀b_ge
  obtain ⟨w_final, hw_final⟩ := hy₁_dvd_zm
  have hw_final0 : w_final = 0 := by
    by_contra hne
    have hprod_ge := one_le_prod_infinitePlace_of_ne_zero hne
    have hprod_mul : ∏ w : InfinitePlace K, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult =
        (∏ w : InfinitePlace K, w (y₁ : K) ^ w.mult) *
          (∏ w : InfinitePlace K, w (w_final : K) ^ w.mult) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hK : ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) = (y₁ : K) * (w_final : K) := by
        rw [hw_final]; push_cast; rfl
      rw [hK, map_mul, mul_pow]
    have hnorm_le : ∏ w : InfinitePlace K, w (y₁ : K) ^ w.mult ≤
        ∏ w : InfinitePlace K, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult := by
      rw [hprod_mul]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg _ _) _) hprod_ge
    have h16n_le : (16 : ℝ) ^ n ≤ w₀ (b : K) := by
      have h16 : (16 : ℝ) ^ n = (2 : ℝ) ^ (4 * n) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      rw [h16]
      exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hw₀b_ge
    have hw₀y₁_ge : (w₀ (b : K) / (16 : ℝ) ^ n) * ((m : ℝ) + 1) ^ (2 * n) ≤ w₀ (y₁ : K) := by
      have h1 : (2 * w₀ (b : K) - 1) ^ (m - 1) ≤ w₀ (y₁ : K) := by
        have hpow := norm_pellY_ge_pow hφ₀b_ge2 (by omega : 1 ≤ m)
        rw [← map_pellY φ₀, hφ₀_norm, hφ₀_norm] at hpow
        rw [hy₁_eq, infPlace_mul_sign w₀ _ hε₂]
        exact hpow
      have h2 : w₀ (b : K) ^ (m - 1) ≤ (2 * w₀ (b : K) - 1) ^ (m - 1) := by
        refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
        have : (1 : ℝ) ≤ w₀ (b : K) := (one_le_pow₀ (by norm_num)).trans hw₀b_ge
        linarith
      have h3 : (w₀ (b : K) / (16 : ℝ) ^ n) * ((16 : ℝ) ^ n) ^ (m - 1) ≤ w₀ (b : K) ^ (m - 1) := by
        have hm1 : m - 1 = 1 + (m - 2) := by omega
        have hpos16 : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
        rw [hm1, pow_add, pow_add, pow_one, pow_one]
        have heq : (w₀ (b : K) / (16 : ℝ) ^ n) * ((16 : ℝ) ^ n * ((16 : ℝ) ^ n) ^ (m - 2)) =
            w₀ (b : K) * ((16 : ℝ) ^ n) ^ (m - 2) := by field_simp [hpos16.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hpos16.le h16n_le _) (apply_nonneg _ _)
      have h4 : ((m : ℝ) + 1) ^ (2 * n) ≤ ((16 : ℝ) ^ n) ^ (m - 1) := by
        have hpow_eq : ((16 : ℝ) ^ n) ^ (m - 1) = ((16 : ℝ) ^ (m - 1)) ^ n := by
          rw [← pow_mul, mul_comm n (m - 1), pow_mul]
        rw [pow_mul, hpow_eq]
        exact pow_le_pow_left₀ (by positivity) (sixteen_pow_ge_sq hm_ge2) n
      calc (w₀ (b : K) / (16 : ℝ) ^ n) * ((m : ℝ) + 1) ^ (2 * n)
          ≤ (w₀ (b : K) / (16 : ℝ) ^ n) * ((16 : ℝ) ^ n) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ w₀ (b : K) ^ (m - 1) := h3
        _ ≤ (2 * w₀ (b : K) - 1) ^ (m - 1) := h2
        _ ≤ w₀ (y₁ : K) := h1
    have hnorm_y₁_ge : ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) ≤
        ∏ w : InfinitePlace K, w (y₁ : K) ^ w.mult := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
      have hrest : ((2 : ℝ) ^ n)⁻¹ ≤ ∏ w ∈ Finset.univ.erase w₀, w (y₁ : K) ^ w.mult := by
        calc ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ :=
              inv_anti₀ (by positivity)
                (pow_le_pow_right₀ (by norm_num) (card_infinitePlace_erase_le w₀))
          _ = ∏ _w ∈ Finset.univ.erase w₀, ((1 : ℝ) / 2) := by
              simp [one_div, Finset.prod_const]
          _ ≤ ∏ w ∈ Finset.univ.erase w₀, w (y₁ : K) ^ w.mult := by
              refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun w hw => ?_
              have hne_w := Finset.ne_of_mem_erase hw
              rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
              exact (hy₁_real_gt w hne_w).le
      have hw₀_pow : ((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) ≤
          w₀ (y₁ : K) ^ w₀.mult := by
        have h1 : (w₀ (b : K) / (16 : ℝ) ^ n) ^ w₀.mult * (((m : ℝ) + 1) ^ (2 * n)) ^ w₀.mult ≤
            w₀ (y₁ : K) ^ w₀.mult := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hw₀y₁_ge _
        have h2 : ((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult ≤
            (w₀ (b : K) / (16 : ℝ) ^ n) ^ w₀.mult := by
          rw [div_pow, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (apply_nonneg _ _) _)
          have h16 : ((16 : ℝ) ^ n) ^ w₀.mult ≤ (2 : ℝ) ^ (8 * n) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by
              have := (mult_pos_and_le_two w₀).2; nlinarith)
          exact inv_anti₀ (by positivity) h16
        have h3 : ((m : ℝ) + 1) ^ (2 * n) ≤ (((m : ℝ) + 1) ^ (2 * n)) ^ w₀.mult :=
          le_self_pow₀ (one_le_pow₀ (by linarith))
            (Nat.one_le_iff_ne_zero.mp (mult_pos_and_le_two w₀).1)
        calc ((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n)
            ≤ (w₀ (b : K) / (16 : ℝ) ^ n) ^ w₀.mult * (((m : ℝ) + 1) ^ (2 * n)) ^ w₀.mult :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ ≤ w₀ (y₁ : K) ^ w₀.mult := h1
      have h9n : ((2 : ℝ) ^ (9 * n))⁻¹ = ((2 : ℝ) ^ (8 * n))⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
        rw [← mul_inv, ← pow_add, show 8 * n + n = 9 * n by omega]
      calc ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n)
          = (((2 : ℝ) ^ (8 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n)) *
              ((2 : ℝ) ^ n)⁻¹ := by rw [h9n]; ring
        _ ≤ w₀ (y₁ : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (y₁ : K) ^ w.mult :=
            mul_le_mul hw₀_pow hrest (by positivity) (pow_nonneg (apply_nonneg _ _) _)
    have hnorm_zm_le :
        ∏ w : InfinitePlace K, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult ≤
          4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
            ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
      have hw₀_le : w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w₀.mult ≤
          4 * ((m : ℝ) + 1) ^ 2 * (max (w₀ (z : K)) 1) ^ w₀.mult := by
        have htri : w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ≤ w₀ (z : K) + (m : ℝ) := by
          have h1 := infPlace_sub_le w₀ (z : K) (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K)
          have hm_w : w₀ (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) = (m : ℝ) := by
            rw [infPlace_mul_sign w₀ _ hs₀, ← InfinitePlace.norm_embedding_eq]; simp
          have hcast : ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) =
              (z : K) - (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) := by push_cast; rfl
          rw [hcast]; linarith
        have hstep : w₀ (z : K) + (m : ℝ) ≤ 2 * ((m : ℝ) + 1) * max (w₀ (z : K)) 1 := by
          have h1 : w₀ (z : K) ≤ max (w₀ (z : K)) 1 := le_max_left _ _
          have h2 : (1 : ℝ) ≤ max (w₀ (z : K)) 1 := le_max_right _ _
          nlinarith
        have hpow_le : (2 * ((m : ℝ) + 1)) ^ w₀.mult ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
          have hm2 := (mult_pos_and_le_two w₀).2
          calc (2 * ((m : ℝ) + 1)) ^ w₀.mult
              ≤ (2 * ((m : ℝ) + 1)) ^ 2 := pow_le_pow_right₀ (by linarith) hm2
            _ = 4 * ((m : ℝ) + 1) ^ 2 := by ring
        calc w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w₀.mult
            ≤ (2 * ((m : ℝ) + 1) * max (w₀ (z : K)) 1) ^ w₀.mult :=
              pow_le_pow_left₀ (apply_nonneg _ _) (htri.trans hstep) _
          _ = (2 * ((m : ℝ) + 1)) ^ w₀.mult * (max (w₀ (z : K)) 1) ^ w₀.mult := mul_pow _ _ _
          _ ≤ 4 * ((m : ℝ) + 1) ^ 2 * (max (w₀ (z : K)) 1) ^ w₀.mult :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
      have hrest_le :
          ∏ w ∈ Finset.univ.erase w₀, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult ≤
            ((m : ℝ) + 1) ^ n * ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
        calc ∏ w ∈ Finset.univ.erase w₀, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult
            ≤ ∏ w ∈ Finset.univ.erase w₀, (((m : ℝ) + 1) * w (z : K)) := by
              refine Finset.prod_le_prod₀
                (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
              have hne_w := Finset.ne_of_mem_erase hw
              rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
              have htri : w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ≤ w (z : K) + (m : ℝ) := by
                have h1 := infPlace_sub_le w (z : K) (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K)
                have hm_w : w (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) = (m : ℝ) := by
                  rw [infPlace_mul_sign w _ hs₀, ← InfinitePlace.norm_embedding_eq]; simp
                have hcast : ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) =
                    (z : K) - (((s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) := by push_cast; rfl
                rw [hcast]; linarith
              have hz1 := hz_w_gt1 w hne_w
              nlinarith
          _ = ((m : ℝ) + 1) ^ (Finset.univ.erase w₀).card *
                ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ ((m : ℝ) + 1) ^ n * ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
              refine mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by linarith) (card_infinitePlace_erase_le w₀))
                (Finset.prod_nonneg fun w _ => apply_nonneg _ _)
      calc w₀ ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w ((z - (s₀ : 𝓞 K) * (m : 𝓞 K) : 𝓞 K) : K) ^ w.mult
          ≤ (4 * ((m : ℝ) + 1) ^ 2 * (max (w₀ (z : K)) 1) ^ w₀.mult) *
              (((m : ℝ) + 1) ^ n * ∏ w ∈ Finset.univ.erase w₀, w (z : K)) :=
            mul_le_mul hw₀_le hrest_le
              (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg _ _) _) (by positivity)
        _ = 4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
            rw [pow_add]; ring
    have hw₀b_max : (B : ℝ) * (max (w₀ (z : K)) 1) ^ w₀.mult *
        ∏ w ∈ Finset.univ.erase w₀, w (z : K) ≤ w₀ (b : K) ^ w₀.mult := by
      have hprod_le : ∏ w ∈ Finset.univ.erase w₀, w (z : K) ≤
          ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun w _ => apply_nonneg _ _) fun w hw => ?_
        have := hz_w_gt1 w (Finset.ne_of_mem_erase hw)
        nlinarith
      by_cases hzm : w₀ (z : K) ≤ 1
      · rw [max_eq_right hzm, one_pow, mul_one]
        exact (mul_le_mul_of_nonneg_left hprod_le (by linarith)).trans hw₀b_pow_ge1
      · push Not at hzm
        rw [max_eq_left hzm.le]
        exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans hw₀b_pow_ge2
    have hcoeff_gt : (4 : ℝ) < ((2 : ℝ) ^ (9 * n))⁻¹ * (B : ℝ) := by
      rw [hB_def, lt_inv_mul_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (9 * n) * 4 = (2 : ℝ) ^ (9 * n + 2) := by
            rw [pow_add]; norm_num
        _ < (2 : ℝ) ^ (10 * n + 10) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hmpow : ((m : ℝ) + 1) ^ (n + 2) ≤ ((m : ℝ) + 1) ^ (2 * n) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hpos_rhs : 0 < (max (w₀ (z : K)) 1) ^ w₀.mult *
        ∏ w ∈ Finset.univ.erase w₀, w (z : K) := by
      refine mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
        (Finset.prod_pos fun w hw => lt_trans zero_lt_one (hz_w_gt1 w (Finset.ne_of_mem_erase hw)))
    have hstrict :
        4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
          ∏ w ∈ Finset.univ.erase w₀, w (z : K) <
        ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) := by
      calc 4 * ((m : ℝ) + 1) ^ (n + 2) * (max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K)
          ≤ 4 * ((m : ℝ) + 1) ^ (2 * n) * ((max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K)) := by
            rw [mul_assoc (4 * _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmpow (by norm_num)) hpos_rhs.le
        _ < (((2 : ℝ) ^ (9 * n))⁻¹ * (B : ℝ)) * ((m : ℝ) + 1) ^ (2 * n) *
              ((max (w₀ (z : K)) 1) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (z : K)) := by
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right hcoeff_gt (by positivity)) hpos_rhs
        _ = ((2 : ℝ) ^ (9 * n))⁻¹ * ((B : ℝ) * (max (w₀ (z : K)) 1) ^ w₀.mult *
              ∏ w ∈ Finset.univ.erase w₀, w (z : K)) * ((m : ℝ) + 1) ^ (2 * n) := by ring
        _ ≤ ((2 : ℝ) ^ (9 * n))⁻¹ * w₀ (b : K) ^ w₀.mult * ((m : ℝ) + 1) ^ (2 * n) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw₀b_max (by positivity)) (by positivity)
    linarith
  rw [hw_final0, mul_zero] at hw_final
  exact sub_eq_zero.mp hw_final

/-- **Soundness (backward direction)**: for ANY infinite place `w₀` whose complement consists of
real places (assuming `[K : ℚ] ≥ 2` and `nrRealPlaces K ≥ 1`), `ShlapentokhIntPred w₀ hreal z`
forces `z ∈ Set.range (Int.cast : ℤ → 𝓞 K)`. -/
theorem ShlapentokhIntPred.mem_range_intCast
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {z : 𝓞 K} (hz : ShlapentokhIntPred w₀ hreal z) :
    z ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  classical
  set n := Module.finrank ℚ K
  set B : ℕ := shlapentokhBound K
  have hB_def : (B : ℝ) = (2 : ℝ) ^ (10 * n + 10) := by
    simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat, n]
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by rw [hB_def]; exact one_le_pow₀ (by norm_num)
  have herase_ne : (Finset.univ.erase w₀).Nonempty :=
    erase_nonempty_of_nrRealPlaces_pos hdeg hr1
  rcases hz with ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v, t₄, t₅,
    _hz0, hz_gt1, hb0, hbc, hb_small, hxy₁, hy₁0, hy₁_ne1, hy₁_nem1, hy₁_gt,
    hXLYL, hYL0, hYL_dvd, hXL_gt, ha0, ha_small, hab_dvd, ha1_dvd, huv, hvy₁_dvd, hvz_dvd⟩
  -- 1. Real-place inequalities on z, b, c, y₁, X_L, a
  have hz_real : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      1 < InfinitePlace.embedding_of_isReal (hreal w hw) (z : K) := by
    intro w hw
    have h := hz_gt1 w hw
    simpa [map_sub, map_one] using h
  have hz_w_gt1 : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), 1 < w (z : K) := by
    intro w hw
    have h := hz_real w hw
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact h
  have hb_w_lt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      w (b : K) < 1 / ((B : ℝ) * w (z : K) ^ 2) := by
    intro w hw
    have ⟨h1, h2⟩ := hb_small w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1' : (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) < 1 := by
      have : 0 < 1 - (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) := by
        simpa [σ, map_sub, map_mul, map_pow, map_one, map_natCast] using h1
      linarith
    have h2' : -1 < (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) := by
      have : 0 < 1 + (B : ℝ) * (σ (z : K)) ^ 2 * σ (b : K) := by
        simpa [σ, map_add, map_mul, map_pow, map_one, map_natCast] using h2
      linarith
    have hzw : σ (z : K) = w (z : K) := by
      rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
        abs_of_pos (by linarith [hz_real w hw])]
    have hbw : |σ (b : K)| = w (b : K) := by
      rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal (hreal w hw) (b : K)
    rw [hzw] at h1' h2'
    have hpos : 0 < (B : ℝ) * w (z : K) ^ 2 := by
      have := hz_w_gt1 w hw; positivity
    rw [lt_div_iff₀' hpos, ← hbw]
    have habs : |(B : ℝ) * w (z : K) ^ 2 * σ (b : K)| < 1 := abs_lt.mpr ⟨h2', h1'⟩
    rwa [abs_mul, abs_of_pos hpos] at habs
  have hb_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (b : K) ≤ 1 / 2 := by
    intro w hw
    have hlt := hb_w_lt w hw
    have h1 : (2 : ℝ) ≤ (B : ℝ) * w (z : K) ^ 2 := by
      have hz1 := hz_w_gt1 w hw
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by
        rw [hB_def]
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (10 * n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    calc w (b : K) ≤ 1 / ((B : ℝ) * w (z : K) ^ 2) := hlt.le
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
  have ha_w_lt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), w (a : K) < 1 / (B : ℝ) := by
    intro w hw
    have ⟨h1, h2⟩ := ha_small w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1' : (B : ℝ) * σ (a : K) < 1 := by
      have : 0 < 1 - (B : ℝ) * σ (a : K) := by
        simpa [σ, map_sub, map_mul, map_one, map_natCast] using h1
      linarith
    have h2' : -1 < (B : ℝ) * σ (a : K) := by
      have : 0 < 1 + (B : ℝ) * σ (a : K) := by
        simpa [σ, map_add, map_mul, map_one, map_natCast] using h2
      linarith
    have haw : |σ (a : K)| = w (a : K) := by
      rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal (hreal w hw) (a : K)
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    rw [lt_div_iff₀' hBpos, ← haw]
    have habs : |(B : ℝ) * σ (a : K)| < 1 := abs_lt.mpr ⟨h2', h1'⟩
    rwa [abs_mul, abs_of_pos hBpos] at habs
  have ha_le_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (a : K) ≤ 1 / 2 := by
    intro w hw
    have hB2 : (2 : ℝ) ≤ (B : ℝ) := by
      rw [hB_def]
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (10 * n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (ha_w_lt w hw).le.trans (one_div_le_one_div_of_le (by norm_num) hB2)
  have hc0 : c ≠ 0 := by
    intro h0; apply hb0; rw [hbc, h0, mul_zero]
  have hw₀b_pow_ge1 : (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤
      w₀ (b : K) ^ w₀.mult := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero hb0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult ≤
        (B : ℝ)⁻¹ * (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
      have h1 : ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult ≤
          ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
        have hne := Finset.ne_of_mem_erase hw
        rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
        exact (hb_w_lt w hne).le
      have h2 : ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) =
          ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ *
            (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
        simp only [one_div, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_inv_distrib, inv_pow]
      have hBpow : ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ ≤ (B : ℝ)⁻¹ := by
        have hcard1 : 1 ≤ (Finset.univ.erase w₀).card := Finset.Nonempty.card_pos herase_ne
        exact inv_anti₀ (by linarith) (le_self_pow₀ hB_ge1 (by omega))
      rw [h2] at h1
      have hzp : 0 ≤ (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ :=
        inv_nonneg.mpr (Finset.prod_nonneg fun w _ => sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right hBpow hzp)
    have hpos : 0 < (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
      refine mul_pos (by linarith) (Finset.prod_pos fun w hw => ?_)
      have := hz_w_gt1 w (Finset.ne_of_mem_erase hw)
      positivity
    have hle1 : 1 ≤ w₀ (b : K) ^ w₀.mult *
        ((B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
      rw [mul_inv]
      exact hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
    have hmul := mul_le_mul_of_nonneg_left hle1 hpos.le
    rw [mul_one, mul_comm (w₀ (b : K) ^ w₀.mult), ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul] at hmul
    exact hmul
  have hw₀b_pow_ge2 : (B : ℝ) * w₀ (z : K) ^ w₀.mult *
      ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤ w₀ (b : K) ^ w₀.mult := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero hc0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hc_lt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        w (c : K) ≤ 1 / ((B : ℝ) * w (z : K) ^ 2) := by
      intro w hw
      have hmul : w (b : K) = w (z : K) * w (c : K) := by
        have hK : (b : K) = (z : K) * (c : K) := by rw [hbc]; push_cast; rfl
        rw [hK, map_mul]
      have hz1 := hz_w_gt1 w hw
      have hbw := hb_w_lt w hw
      have hcw_le : w (c : K) ≤ w (b : K) := by
        rw [hmul]; exact le_mul_of_one_le_left (apply_nonneg _ _) hz1.le
      exact hcw_le.trans hbw.le
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (c : K) ^ w.mult ≤
        (B : ℝ)⁻¹ * (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
      have h1 : ∏ w ∈ Finset.univ.erase w₀, w (c : K) ^ w.mult ≤
          ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
        have hne := Finset.ne_of_mem_erase hw
        rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
        exact hc_lt w hne
      have h2 : ∏ w ∈ Finset.univ.erase w₀, (1 / ((B : ℝ) * w (z : K) ^ 2)) =
          ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ *
            (∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
        simp only [one_div, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_inv_distrib, inv_pow]
      have hBpow : ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ ≤ (B : ℝ)⁻¹ := by
        have hcard1 : 1 ≤ (Finset.univ.erase w₀).card := Finset.Nonempty.card_pos herase_ne
        exact inv_anti₀ (by linarith) (le_self_pow₀ hB_ge1 (by omega))
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hBpow
        (inv_nonneg.mpr (Finset.prod_nonneg fun w _ => sq_nonneg _)))
    have hw₀c : (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 ≤ w₀ (c : K) ^ w₀.mult := by
      have hpos : 0 < (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
        refine mul_pos (by linarith) (Finset.prod_pos fun w hw => ?_)
        have := hz_w_gt1 w (Finset.ne_of_mem_erase hw); positivity
      have hle1 : 1 ≤ w₀ (c : K) ^ w₀.mult *
          ((B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2)⁻¹ := by
        rw [mul_inv]
        exact hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
      have hmul := mul_le_mul_of_nonneg_left hle1 hpos.le
      rw [mul_one, mul_comm (w₀ (c : K) ^ w₀.mult), ← mul_assoc, mul_inv_cancel₀ hpos.ne',
        one_mul] at hmul
      exact hmul
    have hbmul : w₀ (b : K) ^ w₀.mult = w₀ (z : K) ^ w₀.mult * w₀ (c : K) ^ w₀.mult := by
      have hK : (b : K) = (z : K) * (c : K) := by rw [hbc]; push_cast; rfl
      rw [hK, map_mul, mul_pow]
    rw [hbmul]
    calc (B : ℝ) * w₀ (z : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2
        = w₀ (z : K) ^ w₀.mult * ((B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2) := by ring
      _ ≤ w₀ (z : K) ^ w₀.mult * w₀ (c : K) ^ w₀.mult :=
          mul_le_mul_of_nonneg_left hw₀c (pow_nonneg (apply_nonneg _ _) _)
  have hprod_z_ge1 : (1 : ℝ) ≤ ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 := by
    calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase w₀, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w hw =>
            one_le_pow₀ (hz_w_gt1 w (Finset.ne_of_mem_erase hw)).le
  have hw₀b_ge : (2 : ℝ) ^ (5 * n + 5) ≤ w₀ (b : K) := by
    have hpow : (2 : ℝ) ^ (10 * n + 10) ≤ w₀ (b : K) ^ w₀.mult := by
      calc (2 : ℝ) ^ (10 * n + 10) = (B : ℝ) * 1 := by rw [hB_def, mul_one]
        _ ≤ (B : ℝ) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) ^ 2 :=
            mul_le_mul_of_nonneg_left hprod_z_ge1 (by linarith)
        _ ≤ w₀ (b : K) ^ w₀.mult := hw₀b_pow_ge1
    have hsq : ((2 : ℝ) ^ (5 * n + 5)) ^ 2 = (2 : ℝ) ^ (10 * n + 10) := by
      rw [← pow_mul]; ring_nf
    by_contra hlt
    push Not at hlt
    have h1 : w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ 2 := by
      have hm := mult_pos_and_le_two w₀
      calc w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ w₀.mult :=
            pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
        _ ≤ (max (w₀ (b : K)) 1) ^ 2 := pow_le_pow_right₀ (le_max_right _ _) hm.2
    have h2 : max (w₀ (b : K)) 1 < (2 : ℝ) ^ (5 * n + 5) :=
      max_lt hlt (one_lt_pow₀ (by norm_num) (by omega))
    have h3 : (max (w₀ (b : K)) 1) ^ 2 < ((2 : ℝ) ^ (5 * n + 5)) ^ 2 :=
      sq_lt_sq' (by linarith [le_max_right (w₀ (b : K)) 1]) h2
    linarith
  have hw₀b_big : (2 : ℝ) ^ (2 * n + 2) < w₀ (b : K) := by
    calc (2 : ℝ) ^ (2 * n + 2) < (2 : ℝ) ^ (5 * n + 5) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ w₀ (b : K) := hw₀b_ge
  have hw₀a_ge : (2 : ℝ) ^ (5 * n + 5) ≤ w₀ (a : K) := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero ha0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (a : K) ^ w.mult ≤ (B : ℝ)⁻¹ := by
      calc ∏ w ∈ Finset.univ.erase w₀, w (a : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, (1 / (B : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne := Finset.ne_of_mem_erase hw
            rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne], pow_one]
            exact (ha_w_lt w hne).le
        _ = ((B : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ := by
            simp [one_div, Finset.prod_const]
        _ ≤ (B : ℝ)⁻¹ := inv_anti₀ (by linarith)
            (le_self_pow₀ hB_ge1 (Finset.Nonempty.card_pos herase_ne).ne')
    have hpow : (2 : ℝ) ^ (10 * n + 10) ≤ w₀ (a : K) ^ w₀.mult := by
      rw [← hB_def]
      have hle1 : 1 ≤ w₀ (a : K) ^ w₀.mult * (B : ℝ)⁻¹ :=
        hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
      have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 hBpos.le
      rw [mul_one, mul_comm (w₀ (a : K) ^ w₀.mult), ← mul_assoc, mul_inv_cancel₀ hBpos.ne',
        one_mul] at hmul
      exact hmul
    have hsq : ((2 : ℝ) ^ (5 * n + 5)) ^ 2 = (2 : ℝ) ^ (10 * n + 10) := by
      rw [← pow_mul]; ring_nf
    by_contra hlt
    push Not at hlt
    have h1 : w₀ (a : K) ^ w₀.mult ≤ (max (w₀ (a : K)) 1) ^ 2 := by
      have hm := mult_pos_and_le_two w₀
      calc w₀ (a : K) ^ w₀.mult ≤ (max (w₀ (a : K)) 1) ^ w₀.mult :=
            pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
        _ ≤ (max (w₀ (a : K)) 1) ^ 2 := pow_le_pow_right₀ (le_max_right _ _) hm.2
    have h2 : max (w₀ (a : K)) 1 < (2 : ℝ) ^ (5 * n + 5) :=
      max_lt hlt (one_lt_pow₀ (by norm_num) (by omega))
    have h3 : (max (w₀ (a : K)) 1) ^ 2 < ((2 : ℝ) ^ (5 * n + 5)) ^ 2 :=
      sq_lt_sq' (by linarith [le_max_right (w₀ (a : K)) 1]) h2
    linarith
  have hw₀a_big : (2 : ℝ) ^ (2 * n + 2) < w₀ (a : K) := by
    calc (2 : ℝ) ^ (2 * n + 2) < (2 : ℝ) ^ (5 * n + 5) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ w₀ (a : K) := hw₀a_ge
  -- 2. Apply Denef's Fundamental Unit Lemma to (x₁, y₁), (X_L, Y_L), and (u, v)
  obtain ⟨m, _ε₁, ε₂, _hε₁, hε₂, _hx₁_eq, hy₁_eq⟩ :=
    denef_fundamental_unit hreal hb_le_half hw₀b_big hxy₁
  obtain ⟨L, δ₁, δ₂, hδ₁, hδ₂, hXL_eq, hYL_eq⟩ :=
    denef_fundamental_unit hreal hb_le_half hw₀b_big hXLYL
  obtain ⟨k, _η₁, η₂, _hη₁, hη₂, _hu_eq, hv_eq⟩ :=
    denef_fundamental_unit hreal ha_le_half hw₀a_big huv
  have hm_ge2 : 2 ≤ m := by
    by_contra hm
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · apply hy₁0; simp [hy₁_eq]
    · rcases sq_eq_one_iff.mp hε₂ with rfl | rfl
      · apply hy₁_ne1; simp [hy₁_eq]
      · apply hy₁_nem1; simp [hy₁_eq]
  have hL_pos : 1 ≤ L := by
    by_contra hL0
    have hL : L = 0 := by omega
    apply hYL0; simp [hYL_eq, hL]
  have hy₁_real_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), 1 / 2 < w (y₁ : K) := by
    intro w hw
    have h := hy₁_gt w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1 : (1 : ℝ) / 2 < σ (y₁ : K) := by
      have : 0 < 2 * σ (y₁ : K) - 1 := by
        simpa [σ, map_sub, map_mul, map_ofNat, map_one] using h
      linarith
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact h1
  have hXL_real_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), 1 / 2 < w (X_L : K) := by
    intro w hw
    have h := hXL_gt w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h1 : (1 : ℝ) / 2 < σ (X_L : K) := by
      have : 0 < 2 * σ (X_L : K) - 1 := by
        simpa [σ, map_sub, map_mul, map_ofNat, map_one] using h
      linarith
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact h1
  -- 3. Deduce m ∣ L and y₁ ∣ L
  have hm_dvd_L : m ∣ L :=
    shlapentokh_m_dvd_L hreal hm_ge2 hε₂ hδ₂ hy₁_eq hYL_eq hYL_dvd hb_le_half hw₀b_ge hy₁_real_gt
  obtain ⟨q, hLq⟩ := hm_dvd_L
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hLq; omega
  have hy₁_dvd_L : y₁ ∣ (L : 𝓞 K) :=
    shlapentokh_y₁_dvd_L hLq hy₁0 hε₂ hδ₂ hy₁_eq hYL_eq hYL_dvd
  -- 4. Step-down modulo X_L to get r = m and y₁ ∣ z - s₀ * m
  obtain ⟨r, s, hr_le, hs_sq, hL_dvd_kr, hXL_step⟩ := pellY_stepDown_mod_pellX b hL_pos k
  have hXL_dvd_diff : pellX b L ∣ pellY b r - ((s * η₂ * ε₂ : ℤ) : 𝓞 K) * pellY b m := by
    have h1 : X_L ∣ pellY a k - pellY b k := pellY_sub_dvd_of_dvd ⟨t₂, hab_dvd⟩ k
    have h2 : X_L ∣ (η₂ : 𝓞 K) * pellY a k - (ε₂ : 𝓞 K) * pellY b m := by
      rw [← hv_eq, ← hy₁_eq]; exact ⟨t₄, hvy₁_dvd⟩
    have h3 : pellX b L ∣ pellY b k - ((η₂ * ε₂ : ℤ) : 𝓞 K) * pellY b m := by
      obtain ⟨d₁, hd₁⟩ := h1
      obtain ⟨d₂, hd₂⟩ := h2
      have hη2 : (η₂ : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hη₂
      refine ⟨(δ₁ : 𝓞 K) * ((η₂ : 𝓞 K) * d₂ - d₁), ?_⟩
      rw [hXL_eq] at hd₁ hd₂
      push_cast
      linear_combination (η₂ : 𝓞 K) * hd₂ - hd₁ - pellY a k * hη2
    obtain ⟨d₃, hd₃⟩ := h3
    obtain ⟨d₄, hd₄⟩ := hXL_step
    have hsO : (s : 𝓞 K) ^ 2 = 1 := sq_cast_eq_one hs_sq
    refine ⟨(s : 𝓞 K) * (d₃ - d₄), ?_⟩
    push_cast at hd₃ ⊢
    linear_combination (s : 𝓞 K) * (hd₃ - hd₄) - pellY b r * hsO
  have hsign_sq : (s * η₂ * ε₂) ^ 2 = 1 := by
    calc (s * η₂ * ε₂) ^ 2 = s ^ 2 * η₂ ^ 2 * ε₂ ^ 2 := by ring
      _ = 1 := by rw [hs_sq, hη₂, hε₂]; ring
  have hm_le_L : m ≤ L := by rw [hLq]; exact Nat.le_mul_of_pos_right m hq_pos
  have hr_eq_m : r = m :=
    shlapentokh_r_eq_m hreal hL_pos hr_le hm_le_L hδ₁ hsign_sq hXL_eq hb_le_half hw₀b_ge
      hXL_real_gt hXL_dvd_diff
  rw [hr_eq_m] at hL_dvd_kr
  have hy₁_dvd_zm : ∃ s₀ : ℤ, s₀ ^ 2 = 1 ∧ y₁ ∣ z - (s₀ : 𝓞 K) * (m : 𝓞 K) := by
    have h1 : y₁ ∣ pellY a k - (k : 𝓞 K) := by
      simpa [pellY_one_arg] using pellY_sub_dvd_of_dvd ⟨t₃, ha1_dvd⟩ k
    have h2 : y₁ ∣ (η₂ : 𝓞 K) * (k : 𝓞 K) - z := by
      obtain ⟨d₁, hd₁⟩ := h1
      refine ⟨t₅ - (η₂ : 𝓞 K) * d₁, ?_⟩
      rw [hv_eq] at hvz_dvd
      linear_combination hvz_dvd - (η₂ : 𝓞 K) * hd₁
    rcases hL_dvd_kr with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨η₂, hη₂, ?_⟩
      obtain ⟨e, he⟩ := hy₁_dvd_L
      obtain ⟨f, hf⟩ := h2
      have hdO : (k : 𝓞 K) - (m : 𝓞 K) = (L : 𝓞 K) * (d : 𝓞 K) := by exact_mod_cast hd
      refine ⟨(η₂ : 𝓞 K) * e * (d : 𝓞 K) - f, ?_⟩
      linear_combination (η₂ : 𝓞 K) * hdO - hf + (η₂ : 𝓞 K) * (d : 𝓞 K) * he
    · refine ⟨-η₂, by simpa using hη₂, ?_⟩
      obtain ⟨e, he⟩ := hy₁_dvd_L
      obtain ⟨f, hf⟩ := h2
      have hdO : (k : 𝓞 K) + (m : 𝓞 K) = (L : 𝓞 K) * (d : 𝓞 K) := by exact_mod_cast hd
      refine ⟨(η₂ : 𝓞 K) * e * (d : 𝓞 K) - f, ?_⟩
      push_cast
      linear_combination (η₂ : 𝓞 K) * hdO - hf + (η₂ : 𝓞 K) * (d : 𝓞 K) * he
  -- 5. Norm comparison forces z = s₀ * m ∈ ℤ
  obtain ⟨s₀, hs₀, hdvd_zm⟩ := hy₁_dvd_zm
  have hzeq : z = (s₀ : 𝓞 K) * (m : 𝓞 K) :=
    shlapentokh_norm_forces_eq hdeg hreal hm_ge2 hε₂ hs₀ hy₁_eq hz_w_gt1 hy₁_real_gt hw₀b_ge
      hw₀b_pow_ge1 hw₀b_pow_ge2 hdvd_zm
  refine ⟨s₀ * (m : ℤ), ?_⟩
  push_cast
  exact hzeq.symm

/-- **Completeness (forward direction)**: every rational integer of the form `z = 4 * t + 1`
with `t ≥ 1` satisfies `ShlapentokhIntPred w₀ hreal (z : 𝓞 K)`. -/
theorem shlapentokhIntPred_four_mul_add_one
    (hdeg : 2 ≤ Module.finrank ℚ K) (hr1 : 1 ≤ InfinitePlace.nrRealPlaces K)
    {w₀ : InfinitePlace K} (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal)
    {t : ℕ} (ht : 1 ≤ t) :
    ShlapentokhIntPred w₀ hreal (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) := by
  classical
  set n := Module.finrank ℚ K
  set B : ℕ := shlapentokhBound K
  let m : ℕ := 4 * t + 1
  have hm_ge5 : 5 ≤ m := by omega
  let z : 𝓞 K := (m : 𝓞 K)
  have hz_cast : (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) = z := by simp [z, m]
  rw [hz_cast]
  have hz0 : z ≠ 0 := by
    intro h0
    have hm0 : m = 0 := Nat.cast_eq_zero.mp h0
    omega
  have herase_ne : (Finset.univ.erase w₀).Nonempty :=
    erase_nonempty_of_nrRealPlaces_pos hdeg hr1
  have ⟨w₁, hw₁_mem⟩ := herase_ne
  have hw₁_ne : w₁ ≠ w₀ := Finset.ne_of_mem_erase hw₁_mem
  have hcont : Continuous (fun x : ℝ => pellY x m) := by
    have hpair : ∀ k : ℕ, Continuous (fun x : ℝ => pellX x k) ∧
        Continuous (fun x : ℝ => pellY x k) := by
      intro k
      induction k with
      | zero =>
        simp only [pellX_zero, pellY_zero]
        exact ⟨continuous_const, continuous_const⟩
      | succ k ih =>
        constructor
        · simp only [pellX_succ]
          exact (continuous_id.mul ih.1).add
            (((continuous_id.pow 2).sub continuous_const).mul ih.2)
        · simp only [pellY_succ]
          exact ih.1.add (continuous_id.mul ih.2)
    exact (hpair m).2
  have hval0 : pellY (0 : ℝ) m = 1 := pellY_zero_four_mul_add_one t
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt ((1 : ℝ) / 2) (by norm_num)
  let δ : ℝ := min δ₀ (1 / ((B : ℝ) * (m : ℝ) ^ 2))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat]; positivity
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  obtain ⟨c, hc⟩ := exists_mul_approx_at_realPlaces hreal hz0 (fun _ => δ / 2)
    (by linarith : (0 : ℝ) < δ / 2)
  let b : 𝓞 K := z * c
  have hb_real_bounds : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) (b : K) ∧
      InfinitePlace.embedding_of_isReal (hreal w hw) (b : K) < δ := by
    intro w hw
    have h := hc w hw
    rw [abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  have hb0 : b ≠ 0 := by
    intro h0
    have h := (hb_real_bounds w₁ hw₁_ne).1
    simp [h0] at h
  have hb_small_w : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      w (b : K) < 1 / ((B : ℝ) * (m : ℝ) ^ 2) := by
    intro w hw
    have ⟨hpos, hlt⟩ := hb_real_bounds w hw
    rw [← InfinitePlace.norm_embedding_of_isReal (hreal w hw), Real.norm_eq_abs, abs_of_pos hpos]
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  have hb_le_half : ∀ (w : InfinitePlace K) (hw : w ≠ w₀), w (b : K) ≤ 1 / 2 := by
    intro w hw
    have hB2 : (2 : ℝ) ≤ (B : ℝ) * (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (B : ℝ) := by
        simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat]
        exact one_le_pow₀ (by norm_num)
      have hm2 : (2 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge5
        nlinarith
      nlinarith
    exact (hb_small_w w hw).le.trans (one_div_le_one_div_of_le (by norm_num) hB2)
  have hw₀b_ge2 : (2 : ℝ) ≤ w₀ (b : K) := by
    have hprod := one_le_prod_infinitePlace_of_ne_zero hb0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)] at hprod
    have hrest : ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult ≤ (4 : ℝ)⁻¹ := by
      have hB4 : (4 : ℝ) ≤ (B : ℝ) * (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (B : ℝ) := by
          simp only [B, shlapentokhBound, Nat.cast_pow, Nat.cast_ofNat]
          exact one_le_pow₀ (by norm_num)
        have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge5
          nlinarith
        nlinarith
      calc ∏ w ∈ Finset.univ.erase w₀, w (b : K) ^ w.mult
          ≤ ∏ _w ∈ Finset.univ.erase w₀, ((4 : ℝ)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
            have hne_w := Finset.ne_of_mem_erase hw
            rw [show w.mult = 1 by simp [InfinitePlace.mult, hreal w hne_w], pow_one]
            exact (hb_small_w w hne_w).le.trans
              (by simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hB4)
        _ = ((4 : ℝ) ^ (Finset.univ.erase w₀).card)⁻¹ := by simp [Finset.prod_const]
        _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num)
            (le_self_pow₀ (by norm_num) (Finset.Nonempty.card_pos herase_ne).ne')
    have h4 : (4 : ℝ) ≤ w₀ (b : K) ^ w₀.mult := by
      have h1 : 1 ≤ w₀ (b : K) ^ w₀.mult * (4 : ℝ)⁻¹ :=
        hprod.trans (mul_le_mul_of_nonneg_left hrest (pow_nonneg (apply_nonneg _ _) _))
      linarith
    by_contra hlt
    push Not at hlt
    have h1 : w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ 2 := by
      calc w₀ (b : K) ^ w₀.mult ≤ (max (w₀ (b : K)) 1) ^ w₀.mult :=
            pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
        _ ≤ (max (w₀ (b : K)) 1) ^ 2 :=
            pow_le_pow_right₀ (le_max_right _ _) (mult_pos_and_le_two w₀).2
    have h2 : max (w₀ (b : K)) 1 < 2 := max_lt hlt (by norm_num)
    have h3 : (max (w₀ (b : K)) 1) ^ 2 < 4 := by
      have : (0 : ℝ) ≤ max (w₀ (b : K)) 1 := le_trans zero_le_one (le_max_right _ _)
      nlinarith
    linarith
  let x₁ : 𝓞 K := pellX b m
  let y₁ : 𝓞 K := pellY b m
  let φ₀ : 𝓞 K →+* ℂ := w₀.embedding.comp (algebraMap (𝓞 K) K)
  have hφ₀_norm : ∀ r : 𝓞 K, ‖φ₀ r‖ = w₀ (r : K) := fun r =>
    InfinitePlace.norm_embedding_eq w₀ (r : K)
  have hφ₀b_ge2 : 2 ≤ ‖φ₀ b‖ := by rw [hφ₀_norm]; exact hw₀b_ge2
  have hw₀y₁_gt1 : 1 < w₀ (y₁ : K) := by
    have h1 : (2 * ‖φ₀ b‖ - 1) ^ (m - 1) ≤ ‖pellY (φ₀ b) m‖ :=
      norm_pellY_ge_pow hφ₀b_ge2 (by omega)
    have h2 : (3 : ℝ) ≤ (2 * ‖φ₀ b‖ - 1) ^ (m - 1) := by
      calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (2 * ‖φ₀ b‖ - 1) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : ‖pellY (φ₀ b) m‖ = w₀ (y₁ : K) := by
      rw [← map_pellY φ₀, hφ₀_norm]
    linarith
  have hy₁0 : y₁ ≠ 0 := by
    intro h0; simp [h0] at hw₀y₁_gt1; linarith
  have hy₁_ne1 : y₁ - 1 ≠ 0 := by
    intro h0
    have h1 : y₁ = 1 := sub_eq_zero.mp h0
    simp [h1] at hw₀y₁_gt1
  have hy₁_nem1 : y₁ + 1 ≠ 0 := by
    intro h0
    have h1 : y₁ = -1 := eq_neg_of_add_eq_zero_left h0
    have h2 : w₀ (y₁ : K) = 1 := by
      rw [h1, ← InfinitePlace.norm_embedding_eq]
      simp
    linarith
  have hy₁_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * y₁ - 1 : 𝓞 K) : K) := by
    intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have ⟨hpos, hlt⟩ := hb_real_bounds w hw
    have hdist : dist (σ (b : K)) 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hnear := hδ₀ hdist
    rw [hval0, Real.dist_eq] at hnear
    have hmap : σ (y₁ : K) = pellY (σ (b : K)) m :=
      map_pellY (σ.comp (algebraMap (𝓞 K) K)) b m
    have hygt : (1 : ℝ) / 2 < σ (y₁ : K) := by
      rw [hmap]; linarith [(abs_lt.mp hnear).1]
    have : (0 : ℝ) < 2 * σ (y₁ : K) - 1 := by linarith
    simpa [σ, map_sub, map_mul, map_ofNat, map_one] using this
  have hN₁_ex : ∃ N₁ : ℕ, 0 < N₁ ∧ y₁ ∣ (N₁ : 𝓞 K) := by
    let p := minpoly ℤ y₁
    have hp_irred : Irreducible p :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℤ) y₁)
    have hcoeff_ne : p.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
      rcases hp_irred.isUnit_or_isUnit hq with hXu | hqu
      · exact Polynomial.not_isUnit_X hXu
      · have hev : Polynomial.aeval y₁ p = 0 := minpoly.aeval ℤ y₁
        rw [hq, map_mul, Polynomial.aeval_X] at hev
        rcases mul_eq_zero.mp hev with hy | hqy
        · exact hy₁0 hy
        · exact (hqu.map (Polynomial.aeval y₁)).ne_zero hqy
    refine ⟨(p.coeff 0).natAbs, Int.natAbs_pos.mpr hcoeff_ne, ?_⟩
    have hdivX : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
      simpa [add_comm] using (Polynomial.X_mul_divX_add p).symm
    have hev : Polynomial.aeval y₁ p = 0 := minpoly.aeval ℤ y₁
    rw [hdivX, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at hev
    have hy_dvd_c0 : y₁ ∣ (p.coeff 0 : 𝓞 K) :=
      ⟨-Polynomial.aeval y₁ p.divX, by linear_combination hev⟩
    obtain ⟨d, hd⟩ := hy_dvd_c0
    rcases Int.natAbs_eq (p.coeff 0) with hpos | hneg
    · refine ⟨d, ?_⟩
      have h1 : ((p.coeff 0).natAbs : 𝓞 K) = (p.coeff 0 : 𝓞 K) := by
        rw [← Int.cast_natCast, hpos.symm]
      rw [h1, hd]
    · refine ⟨-d, ?_⟩
      have h1 : ((p.coeff 0).natAbs : 𝓞 K) = -(p.coeff 0 : 𝓞 K) := by
        have hZ : ((p.coeff 0).natAbs : ℤ) = -p.coeff 0 := by omega
        rw [← Int.cast_natCast, hZ, Int.cast_neg]
      rw [h1, hd]; ring
  obtain ⟨N₁, hN₁_pos, hN₁_dvd⟩ := hN₁_ex
  let φ : {w : InfinitePlace K // w ≠ w₀} → ℝ := fun w =>
    (m : ℝ) * (N₁ : ℝ) * Real.arccos (InfinitePlace.embedding_of_isReal (hreal w.val w.property)
        (b : K))
  obtain ⟨s, hs_pos, hs_cos⟩ := exists_pos_nat_cos_gt_half φ
  let L : ℕ := m * (N₁ * s)
  let X_L : 𝓞 K := pellX b L
  let Y_L : 𝓞 K := pellY b L
  have hL_pos : 1 ≤ L := Nat.mul_pos (by omega) (Nat.mul_pos hN₁_pos hs_pos)
  have hYL0 : Y_L ≠ 0 := by
    intro h0
    have hpos := norm_pellY_pos hφ₀b_ge2 hL_pos
    have hmap0 : pellY (φ₀ b) L = 0 := by rw [← map_pellY φ₀]; change φ₀ Y_L = 0; rw [h0, map_zero]
    rw [hmap0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hYL_dvd : ∃ t₁ : 𝓞 K, Y_L = y₁ ^ 2 * t₁ := by
    obtain ⟨C, hC⟩ := pellY_mul_mod_cube b m (N₁ * s)
    obtain ⟨d, hd⟩ := hN₁_dvd
    refine ⟨d * (s : 𝓞 K) * pellX b m ^ (N₁ * s - 1) + C * y₁, ?_⟩
    change pellY b (m * (N₁ * s)) = _
    rw [hC, Nat.cast_mul, hd]
    simp only [y₁]; ring
  obtain ⟨t₁, ht₁⟩ := hYL_dvd
  have hXL_gt : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) ((2 * X_L - 1 : 𝓞 K) : K) := by
    intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have hbw : |σ (b : K)| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal (hreal w hw)]
      exact hb_le_half w hw
    have hb1 : -1 ≤ σ (b : K) ∧ σ (b : K) ≤ 1 := by
      have := abs_le.mp hbw; exact ⟨by linarith, by linarith⟩
    have hmap : σ (X_L : K) = pellX (σ (b : K)) L :=
      map_pellX (σ.comp (algebraMap (𝓞 K) K)) b L
    have hcos : pellX (σ (b : K)) L = Real.cos ((s : ℝ) * φ ⟨w, hw⟩) := by
      rw [← Real.cos_arccos hb1.1 hb1.2, pellX_cos]
      congr 1
      simp only [L, φ, Nat.cast_mul]
      ring
    have hgt : (1 : ℝ) / 2 < σ (X_L : K) := by
      rw [hmap, hcos]; exact hs_cos ⟨w, hw⟩
    have : (0 : ℝ) < 2 * σ (X_L : K) - 1 := by linarith
    simpa [σ, map_sub, map_mul, map_ofNat, map_one] using this
  have hXL0 : X_L ≠ 0 := by
    intro h0
    have h := hXL_gt w₁ hw₁_ne
    simp [h0] at h
    linarith
  let β : 𝓞 K := (b ^ 2 - 1) * y₁ * t₁ * Y_L
  have hbez : X_L ^ 2 - y₁ * β = 1 := by
    have hpe := pell_eq b L
    change X_L ^ 2 - (b ^ 2 - 1) * Y_L ^ 2 = 1 at hpe
    rw [show y₁ * β = (b ^ 2 - 1) * (y₁ ^ 2 * t₁) * Y_L by simp [β]; ring, ← ht₁]
    linear_combination hpe
  let a₀ : 𝓞 K := X_L ^ 2 - b * y₁ * β
  have hD0 : X_L * y₁ ≠ 0 := mul_ne_zero hXL0 hy₁0
  obtain ⟨c₂, hc₂⟩ := exists_mul_approx_at_realPlaces hreal hD0
    (fun w => 1 / (2 * (B : ℝ)) -
        InfinitePlace.embedding_of_isReal (hreal w.val w.property) (a₀ : K))
    (by positivity : (0 : ℝ) < 1 / (2 * (B : ℝ)))
  let a : 𝓞 K := a₀ + (X_L * y₁) * c₂
  have ha_real_bounds : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < InfinitePlace.embedding_of_isReal (hreal w hw) (a : K) ∧
      InfinitePlace.embedding_of_isReal (hreal w hw) (a : K) < 1 / (B : ℝ) := by
    intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have h := hc₂ w hw
    have ha_eq : σ (a : K) = σ (a₀ : K) + σ (((X_L * y₁) * c₂ : 𝓞 K) : K) := by
      simp [a, σ, map_add]
    rw [abs_lt] at h
    have hB2 : 1 / (2 * (B : ℝ)) + 1 / (2 * (B : ℝ)) = 1 / (B : ℝ) := by field_simp; ring
    exact ⟨by rw [ha_eq]; linarith, by rw [ha_eq]; linarith⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have h := (ha_real_bounds w₁ hw₁_ne).1
    simp [h0] at h
  let t₂ : 𝓞 K := X_L - b * X_L + y₁ * c₂
  have hab_dvd : a - b = X_L * t₂ := by
    simp only [a, a₀, t₂]
    linear_combination b * hbez
  let t₃ : 𝓞 K := β * (1 - b) + X_L * c₂
  have ha1_dvd : a - 1 = y₁ * t₃ := by
    simp only [a, a₀, t₃]
    linear_combination hbez
  let u : 𝓞 K := pellX a m
  let v : 𝓞 K := pellY a m
  obtain ⟨t₄, ht₄⟩ := pellY_sub_dvd_of_dvd ⟨t₂, hab_dvd⟩ m
  obtain ⟨t₅, ht₅⟩ := pellY_sub_dvd_of_dvd ⟨t₃, ha1_dvd⟩ m
  rw [pellY_one_arg] at ht₅
  refine ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v, t₄, t₅,
    hz0, ?_, hb0, rfl, ?_, pell_eq b m, hy₁0, hy₁_ne1, hy₁_nem1, hy₁_gt,
    pell_eq b L, hYL0, ht₁, hXL_gt, ha0, ?_, hab_dvd, ha1_dvd, pell_eq a m, ht₄, ht₅⟩
  · intro w hw
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    simpa [z, map_sub, map_natCast, map_one] using this
  · intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have ⟨hpos, hlt⟩ := hb_real_bounds w hw
    have hbm : σ (b : K) < 1 / ((B : ℝ) * (m : ℝ) ^ 2) := lt_of_lt_of_le hlt (min_le_right _ _)
    have hprod_lt : (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) < 1 := by
      rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < (B : ℝ) * (m : ℝ) ^ 2)] at hbm
    have hprod_pos : 0 < (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) := by positivity
    constructor
    · have : (0 : ℝ) < 1 - (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) := by linarith
      simpa [σ, z, map_sub, map_mul, map_pow, map_natCast, map_one] using this
    · have : (0 : ℝ) < 1 + (B : ℝ) * (m : ℝ) ^ 2 * σ (b : K) := by linarith
      simpa [σ, z, map_add, map_mul, map_pow, map_natCast, map_one] using this
  · intro w hw
    let σ := InfinitePlace.embedding_of_isReal (hreal w hw)
    have ⟨hpos, hlt⟩ := ha_real_bounds w hw
    have hBa_lt : (B : ℝ) * σ (a : K) < 1 := by
      rwa [lt_div_iff₀' hB_pos] at hlt
    have hBa_pos : 0 < (B : ℝ) * σ (a : K) := mul_pos hB_pos hpos
    constructor
    · have : (0 : ℝ) < 1 - (B : ℝ) * σ (a : K) := by linarith
      simpa [σ, map_sub, map_mul, map_natCast, map_one] using this
    · have : (0 : ℝ) < 1 + (B : ℝ) * σ (a : K) := by linarith
      simpa [σ, map_add, map_mul, map_natCast, map_one] using this

end UnifiedPredicate

end PaperLib.Shlapentokh

end
