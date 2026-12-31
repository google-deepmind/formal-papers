/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.IwaniecAux

/-!
# Iwaniec's Appendix to Zaharescu (1995)

Elementary proof of the quadratic residue existence theorem in arithmetic progressions
(Appendix by H. Iwaniec, *Invent. math.* 121 (1995), 386–387):

For every `ε > 0`, there exists `B₀` such that for all coprime `1 ≤ b₁ < b₂` with `B₀ ≤ b₂`,
there exist `1 ≤ a, m < b₂ ^ ε` and `c : ℕ` such that `b = b₁ * m + b₂` is odd,
`Nat.Coprime a b`, and `a * b₁ ≡ c ^ 2 [ZMOD b]`.
-/

public section

open scoped BigOperators

namespace Zaharescu

/-! ### Small squarefree divisors in the sieve -/

private def sfDivs (b : ℕ) : Finset ℕ := b.divisors.filter Squarefree

private def copA (A b : ℕ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) A).filter (fun a => Nat.Coprime a b)

private noncomputable def term (A b₁ b d : ℕ) : ℝ :=
  (jacobiSym (b₁ : ℤ) d : ℝ) * ∑ a ∈ copA A b, (jacobiSym (a : ℤ) d : ℝ)

private lemma iwaniec_coprime_main (A : ℕ) {b₁ : ℕ} {Bset : Finset ℕ} {B C4 η : ℝ}
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) :
    let mainTerm : ℝ := (A : ℝ) * (Bset.card : ℝ) / (C4 * B ^ η)
    mainTerm - (Bset.card : ℝ) * (C4 * B ^ η) ≤
      ∑ b ∈ Bset, ((copA A b).card : ℝ) := by
  intro mainTerm
  have hper : ∀ b ∈ Bset,
      (A : ℝ) / (C4 * B ^ η) - C4 * B ^ η ≤ ((copA A b).card : ℝ) := by
    intro b hb
    have ⟨hb1, _, _, hbB⟩ := hB_mem_props b hb
    have h1 := abs_coprime_Icc_sub_le hb1 A
    have h2 : (A : ℝ) * ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) -
        (2 : ℝ) ^ b.primeFactors.card ≤ ((copA A b).card : ℝ) := by
      unfold copA
      linarith [(abs_le.mp h1).1]
    have hpf_b : (2 : ℝ) ^ b.primeFactors.card ≤ C4 * B ^ η := by
      calc
        (2 : ℝ) ^ b.primeFactors.card ≤ C4 * (b : ℝ) ^ η := hpf2 b hb1
        _ ≤ C4 * B ^ η := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hbB hη.le) hC4.le
    have hprod_ge : (1 : ℝ) / (C4 * B ^ η) ≤ ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) := by
      calc
        (1 : ℝ) / (C4 * B ^ η) ≤ 1 / (2 : ℝ) ^ b.primeFactors.card :=
          one_div_le_one_div_of_le (by positivity) hpf_b
        _ ≤ ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_ge b
    have hA_mul : (A : ℝ) / (C4 * B ^ η) ≤ (A : ℝ) * ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    linarith
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  dsimp only [mainTerm]
  have heq : (Bset.card : ℝ) * ((A : ℝ) / (C4 * B ^ η) - C4 * B ^ η) =
      (A : ℝ) * (Bset.card : ℝ) / (C4 * B ^ η) - (Bset.card : ℝ) * (C4 * B ^ η) := by ring
  linarith

private lemma iwaniec_small_error (A D : ℕ) {b₁ : ℕ} {Bset : Finset ℕ} {B C4 η : ℝ}
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf4 : ∀ n : ℕ, 1 ≤ n → (4 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) :
    |∑ b ∈ Bset, ∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d| ≤
      (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) := by
  have hper : ∀ b ∈ Bset,
      |∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d| ≤
        (D : ℝ) * (C4 * B ^ η) := by
    intro b hb
    have ⟨hb1, hb_odd, _, hbB⟩ := hB_mem_props b hb
    calc
      |∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d|
        ≤ ∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, |term A b₁ b d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1,
            ((2 : ℝ) ^ b.primeFactors.card * (D : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
        have hd_filt := (Finset.mem_erase.mp hd).2
        have hd_sf := (Finset.mem_filter.mp hd_filt).1
        have hd_leD : d ≤ D := (Finset.mem_filter.mp hd_filt).2
        have hd_dvd : d ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_sf).1).1
        have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd_sf).2
        have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sqf.ne_zero
        have hd_gt1 : 1 < d := by omega
        have hd_odd : Odd d := hb_odd.of_dvd_nat hd_dvd
        dsimp only [term]
        rw [abs_mul]
        have hj1 : |(jacobiSym (b₁ : ℤ) d : ℝ)| ≤ 1 := abs_jacobiSym_le_one _ _
        have hsum_b := abs_sum_coprime_jacobiSym_le hb1 hd_gt1 hd_sqf hd_odd hd_dvd A
        have hdR : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd_leD
        calc
          |(jacobiSym (b₁ : ℤ) d : ℝ)| * |∑ a ∈ copA A b, (jacobiSym (a : ℤ) d : ℝ)|
            ≤ 1 * ((2 : ℝ) ^ b.primeFactors.card * (d : ℝ)) :=
            mul_le_mul hj1 hsum_b (abs_nonneg _) (by norm_num)
          _ ≤ (2 : ℝ) ^ b.primeFactors.card * (D : ℝ) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hdR (by positivity)
      _ ≤ (2 : ℝ) ^ b.primeFactors.card * ((2 : ℝ) ^ b.primeFactors.card * (D : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((sfDivs b).filter (fun d => d ≤ D)).erase 1).card ≤
            2 ^ b.primeFactors.card := by
          calc
            (((sfDivs b).filter (fun d => d ≤ D)).erase 1).card
              ≤ ((sfDivs b).filter (fun d => d ≤ D)).card := Finset.card_erase_le
            _ ≤ (sfDivs b).card := Finset.card_filter_le _ _
            _ = 2 ^ b.primeFactors.card := card_sfDivs_eq hb1
        have hcardR : ((((sfDivs b).filter (fun d => d ≤ D)).erase 1).card : ℝ) ≤
            (2 : ℝ) ^ b.primeFactors.card := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (D : ℝ) * (4 : ℝ) ^ b.primeFactors.card := by
        have h4 : (2 : ℝ) ^ b.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card =
            (4 : ℝ) ^ b.primeFactors.card := by
          rw [← mul_pow]; norm_num
        nlinarith
      _ ≤ (D : ℝ) * (C4 * B ^ η) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          (4 : ℝ) ^ b.primeFactors.card ≤ C4 * (b : ℝ) ^ η := hpf4 b hb1
          _ ≤ C4 * B ^ η := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hbB hη.le) hC4.le
  calc
    |∑ b ∈ Bset, ∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d|
      ≤ ∑ b ∈ Bset, |∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Bset, ((D : ℝ) * (C4 * B ^ η)) := Finset.sum_le_sum hper
    _ = (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma iwaniec_error_absorption (Bset : Finset ℕ) {A D b₂ k : ℕ} {B C4 η δ : ℝ}
    (hD_ge16 : 16 ≤ D) (hB_pos : 0 < B) (hC4 : 0 < C4)
    (hk_pos : 1 ≤ k) (hδ : 0 < δ) (hδ_le_1 : δ ≤ 1)
    (hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ)) (hb₂_pos : (0 : ℝ) < (b₂ : ℝ))
    (hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2))
    (hη_eq : η = δ / (64 * (k : ℝ) + 64))
    (hA_lo : (b₂ : ℝ) ^ (δ / 2) / 2 ≤ (A : ℝ))
    (hD_up : (D : ℝ) ≤ (b₂ : ℝ) ^ (δ / 4))
    (hN2_b₂ : 8 * C4 ^ 2 * (2 : ℝ) ^ (2 * η) ≤ (b₂ : ℝ) ^ (δ / 8)) :
    let mainTerm : ℝ := (A : ℝ) * (Bset.card : ℝ) / (C4 * B ^ η)
    (Bset.card : ℝ) * (C4 * B ^ η) +
      (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) ≤ mainTerm / 2 := by
  intro mainTerm
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hB_pow : B ^ (2 * η) ≤ (2 : ℝ) ^ (2 * η) * (b₂ : ℝ) ^ (δ / 8) := by
    rw [hB_eq]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hb₂_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_exponent_le hb₂R1 ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    rw [hη_eq]
    have hden : (0 : ℝ) < 64 * (k : ℝ) + 64 := by positivity
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have hA_ge : 4 * C4 ^ 2 * (D : ℝ) * B ^ (2 * η) ≤ (A : ℝ) := by
    have hprod : (b₂ : ℝ) ^ (δ / 8) * (b₂ : ℝ) ^ (δ / 4) * (b₂ : ℝ) ^ (δ / 8) =
        (b₂ : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_add hb₂_pos, ← Real.rpow_add hb₂_pos]; congr 1; ring
    have hstep : 8 * C4 ^ 2 * (D : ℝ) * B ^ (2 * η) ≤ (b₂ : ℝ) ^ (δ / 2) := by
      calc
        8 * C4 ^ 2 * (D : ℝ) * B ^ (2 * η)
          ≤ 8 * C4 ^ 2 * (b₂ : ℝ) ^ (δ / 4) * ((2 : ℝ) ^ (2 * η) * (b₂ : ℝ) ^ (δ / 8)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hD_up (by positivity))
            hB_pow (by positivity) (by positivity)
        _ = (8 * C4 ^ 2 * (2 : ℝ) ^ (2 * η)) * (b₂ : ℝ) ^ (δ / 4) * (b₂ : ℝ) ^ (δ / 8) := by
          ring
        _ ≤ (b₂ : ℝ) ^ (δ / 8) * (b₂ : ℝ) ^ (δ / 4) * (b₂ : ℝ) ^ (δ / 8) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN2_b₂ (by positivity)) (by positivity)
        _ = (b₂ : ℝ) ^ (δ / 2) := hprod
    linarith
  have hden_pos : 0 < C4 * B ^ η := by positivity
  have hBsq : B ^ η * B ^ η = B ^ (2 * η) := by
    rw [← Real.rpow_add hB_pos]; congr 1; ring
  have h1 : (Bset.card : ℝ) * (C4 * B ^ η) + (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) ≤
      2 * (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) := by
    have h0 : 0 ≤ (Bset.card : ℝ) * (C4 * B ^ η) := by positivity
    nlinarith
  have h2 : 2 * (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) ≤ mainTerm / 2 := by
    dsimp only [mainTerm]
    rw [div_div, le_div_iff₀ (by positivity : 0 < C4 * B ^ η * 2)]
    calc
      2 * (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) * (C4 * B ^ η * 2)
        = (Bset.card : ℝ) * (4 * C4 ^ 2 * (D : ℝ) * (B ^ η * B ^ η)) := by ring
      _ = (Bset.card : ℝ) * (4 * C4 ^ 2 * (D : ℝ) * B ^ (2 * η)) := by rw [hBsq]
      _ ≤ (Bset.card : ℝ) * (A : ℝ) := mul_le_mul_of_nonneg_left hA_ge (by positivity)
      _ = (A : ℝ) * (Bset.card : ℝ) := by ring
  linarith

private lemma iwaniec_small_divisors {A D b₁ b₂ k : ℕ} {Bset : Finset ℕ} {B C4 η δ : ℝ}
    (hD_ge16 : 16 ≤ D) (hB_pos : 0 < B)
    (hk_pos : 1 ≤ k) (hδ : 0 < δ) (hδ_le_1 : δ ≤ 1)
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hpf4 : ∀ n : ℕ, 1 ≤ n → (4 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B)
    (hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ)) (hb₂_pos : (0 : ℝ) < (b₂ : ℝ))
    (hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2))
    (hη_eq : η = δ / (64 * (k : ℝ) + 64))
    (hA_lo : (b₂ : ℝ) ^ (δ / 2) / 2 ≤ (A : ℝ))
    (hD_up : (D : ℝ) ≤ (b₂ : ℝ) ^ (δ / 4))
    (hN2_b₂ : 8 * C4 ^ 2 * (2 : ℝ) ^ (2 * η) ≤ (b₂ : ℝ) ^ (δ / 8)) :
    let S₁ : ℝ := ∑ b ∈ Bset, ∑ d ∈ (sfDivs b).filter (fun d => d ≤ D), term A b₁ b d
    let mainTerm : ℝ := (A : ℝ) * (Bset.card : ℝ) / (C4 * B ^ η)
    mainTerm / 2 ≤ S₁ := by
  intro S₁ mainTerm
  have hS₁_rewrite : S₁ =
      (∑ b ∈ Bset, ((copA A b).card : ℝ)) +
      (∑ b ∈ Bset, ∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d) := by
    dsimp only [S₁]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb1 : 1 ≤ b := (hB_mem_props b hb).1
    have h1_mem : 1 ∈ (sfDivs b).filter (fun d => d ≤ D) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega),
        squarefree_one⟩, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    congr 1
    dsimp only [term]
    simp [jacobiSym.one_right]
  have hmain_sum : mainTerm - (Bset.card : ℝ) * (C4 * B ^ η) ≤
      ∑ b ∈ Bset, ((copA A b).card : ℝ) :=
    iwaniec_coprime_main A hη hC4 hpf2 hB_mem_props
  have herr_sum : |∑ b ∈ Bset, ∑ d ∈ ((sfDivs b).filter (fun d => d ≤ D)).erase 1, term A b₁ b d| ≤
      (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) :=
    iwaniec_small_error A D hη hC4 hpf4 hB_mem_props
  have herr_small : (Bset.card : ℝ) * (C4 * B ^ η) +
      (Bset.card : ℝ) * (D : ℝ) * (C4 * B ^ η) ≤ mainTerm / 2 :=
    iwaniec_error_absorption Bset hD_ge16 hB_pos hC4 hk_pos hδ hδ_le_1 hb₂R1 hb₂_pos
      hB_eq hη_eq hA_lo hD_up hN2_b₂
  rw [hS₁_rewrite]
  linarith [(abs_le.mp herr_sum).1]

/-! ### Moments of the large-divisor sum -/

private lemma iwaniec_large_card (D : ℕ) {b₁ : ℕ} {Bset : Finset ℕ} {B C4 η : ℝ}
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) :
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    (I.card : ℝ) ≤ (Bset.card : ℝ) * (C4 * B ^ η) := by
  intro I
  have h1 : I.card = ∑ b ∈ Bset, ((sfDivs b).filter (fun d => ¬ d ≤ D)).card :=
    Finset.card_sigma _ _
  rw [h1]
  push_cast
  calc
    ∑ b ∈ Bset, ((((sfDivs b).filter (fun d => ¬ d ≤ D)).card : ℕ) : ℝ)
      ≤ ∑ _b ∈ Bset, (C4 * B ^ η) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have ⟨hb1, _, _, hbB⟩ := hB_mem_props b hb
      have hc : ((sfDivs b).filter (fun d => ¬ d ≤ D)).card ≤ 2 ^ b.primeFactors.card :=
        (Finset.card_filter_le _ _).trans (card_sfDivs_eq hb1).le
      have hcR : ((((sfDivs b).filter (fun d => ¬ d ≤ D)).card : ℕ) : ℝ) ≤
          (2 : ℝ) ^ b.primeFactors.card := by exact_mod_cast hc
      exact hcR.trans ((hpf2 b hb1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hbB hη.le) hC4.le))
    _ = (Bset.card : ℝ) * (C4 * B ^ η) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma iwaniec_large_moment (A D b₁ : ℕ) (Bset : Finset ℕ) {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_even : Even k) :
    let S₂ : ℝ := ∑ b ∈ Bset, ∑ d ∈ (sfDivs b).filter (fun d => ¬ d ≤ D), term A b₁ b d
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    let innerSum : ℝ := ∑ x ∈ I, (∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)) ^ k
    |S₂| ^ k ≤ (I.card : ℝ) ^ (k - 1) * innerSum := by
  intro S₂ I innerSum
  -- Apply triangle inequality and power-mean (Hölder) of order k
  have hS₂_tri : |S₂| ≤ ∑ x ∈ I, |∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)| := by
    have hsig : S₂ = ∑ x ∈ I, term A b₁ x.1 x.2 := by
      dsimp only [S₂, I]
      rw [Finset.sum_sigma']
    rw [hsig]
    calc
      |∑ x ∈ I, term A b₁ x.1 x.2| ≤ ∑ x ∈ I, |term A b₁ x.1 x.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ I, |∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)| := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [term]
        rw [abs_mul]
        have hj1 := abs_jacobiSym_le_one (b₁ : ℤ) x.2
        nlinarith [abs_nonneg (∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ))]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hS₂_tri k
  have h2 := pow_sum_le_card_pow_mul_sum_pow I
    (fun x => |∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)|)
    (fun _ _ => abs_nonneg _) k hk_pos
  have h3 : ∑ x ∈ I, |∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)| ^ k = innerSum := by
    dsimp only [innerSum]
    refine Finset.sum_congr rfl fun x _ => hk_even.pow_abs _
  rw [h3] at h2
  exact h1.trans h2

private lemma iwaniec_tuple_product (A k : ℕ) :
    let Tuples : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) A)
    let prodOf (f : Fin k → ℕ) : ℕ := ∏ i : Fin k, f i
    ∀ f ∈ Tuples, prodOf f ∈ Finset.Icc (1 : ℕ) (A ^ k) := by
  intro Tuples prodOf f hf
  have hf' : ∀ i : Fin k, 1 ≤ f i ∧ f i ≤ A := fun i =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact Finset.one_le_prod fun i _ => (hf' i).1
  · calc
      ∏ i : Fin k, f i ≤ ∏ _i : Fin k, A := Finset.prod_le_prod fun i _ => (hf' i).2
      _ = A ^ k := by simp

private lemma iwaniec_group_moment (A k : ℕ) (I : Finset (Σ _ : ℕ, ℕ)) :
    let innerSum : ℝ := ∑ x ∈ I, (∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)) ^ k
    let Tuples : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) A)
    let prodOf (f : Fin k → ℕ) : ℕ := ∏ i : Fin k, f i
    let lam (n : ℕ) : ℕ := (Tuples.filter (fun f => prodOf f = n)).card
    innerSum =
      ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) *
        ∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ) := by
  intro innerSum Tuples prodOf lam
  have hprod_mem : ∀ f ∈ Tuples, prodOf f ∈ Finset.Icc (1 : ℕ) (A ^ k) :=
    iwaniec_tuple_product A k
  have hper : ∀ x ∈ I,
      (∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)) ^ k =
      ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) *
        (if Nat.Coprime n x.1 then (jacobiSym (n : ℤ) x.2 : ℝ) else 0) := by
    intro x _
    have hpow : (∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)) ^ k =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin k => copA A x.1),
          ∏ i : Fin k, (jacobiSym (f i : ℤ) x.2 : ℝ) := by
      rw [Finset.sum_pow']
    rw [hpow]
    have hsub : Fintype.piFinset (fun _ : Fin k => copA A x.1) =
        Tuples.filter (fun f => Nat.Coprime (prodOf f) x.1) := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Tuples, copA, prodOf,
        Nat.coprime_prod_left_iff]
      constructor
      · intro h
        exact ⟨fun i => (h i).1, fun i _ => (h i).2⟩
      · intro ⟨h1, h2⟩ i
        exact ⟨h1 i, h2 i (Finset.mem_univ i)⟩
    rw [hsub, Finset.sum_filter]
    have hj_prod : ∀ f : Fin k → ℕ,
        ∏ i : Fin k, (jacobiSym (f i : ℤ) x.2 : ℝ) = (jacobiSym (prodOf f : ℤ) x.2 : ℝ) := by
      intro f
      dsimp only [prodOf]
      have haux : ∀ s : Finset (Fin k),
          ∏ i ∈ s, (jacobiSym (f i : ℤ) x.2 : ℝ) =
            (jacobiSym ((∏ i ∈ s, f i : ℕ) : ℤ) x.2 : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul, jacobiSym.mul_left,
            Int.cast_mul, ih]
      exact haux Finset.univ
    have hrew : ∑ f ∈ Tuples,
        (if Nat.Coprime (prodOf f) x.1 then ∏ i : Fin k, (jacobiSym (f i : ℤ) x.2 : ℝ) else 0) =
        ∑ f ∈ Tuples,
        (if Nat.Coprime (prodOf f) x.1 then (jacobiSym (prodOf f : ℤ) x.2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun f _ => by rw [hj_prod f]
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to hprod_mem]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hconst : ∑ f ∈ Tuples.filter (fun f => prodOf f = n),
        (if Nat.Coprime (prodOf f) x.1 then (jacobiSym (prodOf f : ℤ) x.2 : ℝ) else 0) =
        ∑ _f ∈ Tuples.filter (fun f => prodOf f = n),
        (if Nat.Coprime n x.1 then (jacobiSym (n : ℤ) x.2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  dsimp only [innerSum]
  rw [Finset.sum_congr rfl hper, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter]

private lemma iwaniec_multiplicity (A : ℕ) {k : ℕ} {η Cτ : ℝ}
    (hk_pos : 1 ≤ k) (hη : 0 < η) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (η / (k : ℝ))) :
    let Tuples : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) A)
    let prodOf (f : Fin k → ℕ) : ℕ := ∏ i : Fin k, f i
    let lam (n : ℕ) : ℕ := (Tuples.filter (fun f => prodOf f = n)).card
    ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) ^ 2 ≤
      Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k := by
  intro Tuples prodOf lam
  have hprod_mem : ∀ f ∈ Tuples, prodOf f ∈ Finset.Icc (1 : ℕ) (A ^ k) :=
    iwaniec_tuple_product A k
  have hlam_le : ∀ n ∈ Finset.Icc (1 : ℕ) (A ^ k),
      (lam n : ℝ) ≤ Cτ ^ k * ((A : ℝ) ^ k) ^ η := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ A ^ k := (Finset.mem_Icc.mp hn).2
    have hsub : Tuples.filter (fun f => prodOf f = n) ⊆
        Fintype.piFinset (fun _ : Fin k => n.divisors) := by
      intro f hf
      have hfeq : prodOf f = n := (Finset.mem_filter.mp hf).2
      refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rw [← hfeq]
      exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    have hcard : lam n ≤ n.divisors.card ^ k := by
      calc
        lam n ≤ (Fintype.piFinset (fun _ : Fin k => n.divisors)).card :=
          Finset.card_le_card hsub
        _ = n.divisors.card ^ k := by simp [Fintype.card_piFinset]
    have hcardR : (lam n : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ k := by exact_mod_cast hcard
    have hτn := hτ n hn1
    have hpow_n : ((n.divisors.card : ℕ) : ℝ) ^ k ≤ (Cτ * (n : ℝ) ^ (η / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hτn k
    have hsimp : (Cτ * (n : ℝ) ^ (η / (k : ℝ))) ^ k = Cτ ^ k * (n : ℝ) ^ η := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hk_ne]
    have hnR : (n : ℝ) ≤ (A : ℝ) ^ k := by exact_mod_cast hn_le
    calc
      (lam n : ℝ) ≤ Cτ ^ k * (n : ℝ) ^ η := hcardR.trans (hpow_n.trans hsimp.le)
      _ ≤ Cτ ^ k * ((A : ℝ) ^ k) ^ η := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hnR hη.le) (by positivity)
  have hlam_sum : ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) = (A : ℝ) ^ k := by
    have hN : ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), lam n = Tuples.card := by
      dsimp only [lam]
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
        rw [Finset.filter_true_of_mem hprod_mem])
    have hT : Tuples.card = A ^ k := by
      dsimp only [Tuples]
      simp [Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hN.trans hT
  calc
    ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (Cτ ^ k * ((A : ℝ) ^ k) ^ η) * (lam n : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hlam_le n hn) (by positivity)
    _ = Cτ ^ k * ((A : ℝ) ^ k) ^ η * ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) := by
      rw [← Finset.mul_sum]
    _ = Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k := by rw [hlam_sum]

/-! ### Diagonal and off-diagonal bounds for the second moment -/

private lemma iwaniec_expand_quadratic_form (A k : ℕ) (I : Finset (Σ _ : ℕ, ℕ)) :
    let Q : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k),
      (∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ)) ^ 2
    Q = ∑ x₁ ∈ I, ∑ x₂ ∈ I,
      ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
        (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) := by
  intro Q
  dsimp only [Q]
  have h1 : ∀ n ∈ Finset.Icc (1 : ℕ) (A ^ k),
      (∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ)) ^ 2 =
      ∑ x₁ ∈ I, ∑ x₂ ∈ I,
        if Nat.Coprime n (x₁.1 * x₂.1) then
          (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ)
        else 0 := by
    intro n _
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    split_ifs with h1
    · refine Finset.sum_congr rfl fun x₂ _ => ?_
      split_ifs with h2 h12 h12
      · rfl
      · exact absurd (Nat.coprime_mul_iff_right.mpr ⟨h1, h2⟩) h12
      · exact absurd (Nat.coprime_mul_iff_right.mp h12).2 h2
      · rfl
    · symm
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      split_ifs with h12
      · exact absurd (Nat.coprime_mul_iff_right.mp h12).1 h1
      · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_filter]

private lemma iwaniec_diagonal_count {A b₁ b₂ : ℕ} {Bset : Finset ℕ} (D : ℕ)
    (hcop : Nat.Coprime b₁ b₂)
    (hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂))
    (x₁ : Σ _ : ℕ, ℕ) (hx₁_gtD : D < x₁.2) :
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    (I.filter (fun x₂ => x₂.2 = x₁.2)).card ≤ A / x₁.2 + 1 := by
  intro I
  have hle1 : (I.filter (fun x₂ => x₂.2 = x₁.2)).card ≤
      (Bset.filter (fun b => x₁.2 ∣ b)).card := by
    refine Finset.card_le_card_of_injOn (fun x₂ => x₂.1) ?_ ?_
    · intro x₂ hx₂
      have hx₂I := (Finset.mem_filter.mp hx₂).1
      have heq := (Finset.mem_filter.mp hx₂).2
      have hb₂ := (Finset.mem_sigma.mp hx₂I).1
      have hd₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂I).2).1).1).1
      exact Finset.mem_filter.mpr ⟨hb₂, heq ▸ hd₂⟩
    · intro x₂ hx₂ y₂ hy₂ hfst
      have heq1 := (Finset.mem_filter.mp hx₂).2
      have heq2 := (Finset.mem_filter.mp hy₂).2
      cases x₂; cases y₂
      dsimp only at hfst heq1 heq2
      subst hfst; rw [heq1, heq2]
  have hle2 : (Bset.filter (fun b => x₁.2 ∣ b)).card ≤
      ((Finset.Icc (1 : ℕ) A).filter (fun m => x₁.2 ∣ b₁ * m + b₂)).card := by
    have hsub : Bset.filter (fun b => x₁.2 ∣ b) ⊆
        ((Finset.Icc (1 : ℕ) A).filter (fun m => x₁.2 ∣ b₁ * m + b₂)).image
          (fun m => b₁ * m + b₂) := by
      intro b hb
      rw [hBset_eq] at hb
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
      exact Finset.mem_image.mpr ⟨m,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hb).2⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact hle1.trans (hle2.trans (card_ap_dvd_le hcop (by omega)))

private lemma iwaniec_diagonal {A D b₁ b₂ : ℕ} {Bset : Finset ℕ} (k : ℕ)
    (hcop : Nat.Coprime b₁ b₂) (hD_ge16 : 16 ≤ D) (hA_ge_D : D ≤ A)
    (hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂))
    (hBset_card_lo : (A : ℝ) / 3 ≤ (Bset.card : ℝ))
    (x₁ : Σ _ : ℕ, ℕ) (hx₁_gtD : D < x₁.2) :
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    ∑ x₂ ∈ I.filter (fun x₂ => x₂.2 = x₁.2),
      ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
        (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) ≤
        (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k := by
  intro I
  have hdiag_each : ∀ x₂ ∈ I.filter (fun x₂ => x₂.2 = x₁.2),
      ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
        (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) ≤ (A : ℝ) ^ k := by
    intro x₂ _
    calc
      ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
          (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ)
        ≤ ∑ _n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
            (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 := abs_le.mp (abs_jacobiSym_le_one (n : ℤ) x₁.2)
        have h2 := abs_le.mp (abs_jacobiSym_le_one (n : ℤ) x₂.2)
        nlinarith
      _ ≤ (A : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : ((Finset.Icc (1 : ℕ) (A ^ k)).filter
            (fun n => Nat.Coprime n (x₁.1 * x₂.1))).card ≤ A ^ k :=
          (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
        have hcR : (((Finset.Icc (1 : ℕ) (A ^ k)).filter
            (fun n => Nat.Coprime n (x₁.1 * x₂.1))).card : ℝ) ≤ ((A ^ k : ℕ) : ℝ) :=
          by exact_mod_cast hc
        simpa using hcR
  have hdiag_card : (I.filter (fun x₂ => x₂.2 = x₁.2)).card ≤ A / x₁.2 + 1 :=
    iwaniec_diagonal_count D hcop hBset_eq x₁ hx₁_gtD
  calc
    ∑ x₂ ∈ I.filter (fun x₂ => x₂.2 = x₁.2), _
      ≤ ((I.filter (fun x₂ => x₂.2 = x₁.2)).card : ℝ) * (A : ℝ) ^ k := by
      exact (Finset.sum_le_sum hdiag_each).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((A / x₁.2 + 1 : ℕ) : ℝ) * (A : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_card) (by positivity)
    _ ≤ (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hdiv_le : ((A / x₁.2 : ℕ) : ℝ) ≤ (A : ℝ) / (D : ℝ) := by
        have h1 : A / x₁.2 ≤ A / D := Nat.div_le_div_left hx₁_gtD.le (by omega)
        have h2 : ((A / D : ℕ) : ℝ) ≤ (A : ℝ) / (D : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (D : ℝ))]
          exact_mod_cast Nat.div_mul_le_self A D
        exact (by exact_mod_cast h1 : ((A / x₁.2 : ℕ) : ℝ) ≤ ((A / D : ℕ) : ℝ)).trans h2
      have h1_le : (1 : ℝ) ≤ (A : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (D : ℝ)), one_mul]
        exact_mod_cast hA_ge_D
      push_cast
      have hA3 : (A : ℝ) ≤ 3 * (Bset.card : ℝ) := by linarith
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      calc
        ((A / x₁.2 : ℕ) : ℝ) + 1 ≤ 2 * ((A : ℝ) / (D : ℝ)) := by linarith
        _ = 2 * (A : ℝ) / (D : ℝ) := by ring
        _ ≤ 2 * (3 * (Bset.card : ℝ)) / (D : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hD_pos.le
        _ = 6 * (Bset.card : ℝ) / (D : ℝ) := by ring

private lemma iwaniec_off_diagonal (A k D : ℕ) {b₁ : ℕ} {Bset : Finset ℕ} {B C4 η : ℝ}
    (hB_pos : 0 < B)
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) :
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    ∀ x₁ ∈ I,
      ∑ x₂ ∈ I.filter (fun x₂ => ¬ x₂.2 = x₁.2),
        ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
          (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) ≤
          (I.card : ℝ) * ((C4 * B ^ η) ^ 2 * B ^ 2) := by
  intro I x₁ hx₁
  have hx₁_B : x₁.1 ∈ Bset := (Finset.mem_sigma.mp hx₁).1
  have hx₁_filt := (Finset.mem_sigma.mp hx₁).2
  have hx₁_sf := (Finset.mem_filter.mp hx₁_filt).1
  have ⟨hx₁_b1, hx₁_bodd, _, hx₁_bB⟩ := hB_mem_props x₁.1 hx₁_B
  have hx₁_dvd : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx₁_sf).1).1
  have hx₁_sqf : Squarefree x₁.2 := (Finset.mem_filter.mp hx₁_sf).2
  have hx₁_odd : Odd x₁.2 := hx₁_bodd.of_dvd_nat hx₁_dvd
  have hoff_each : ∀ x₂ ∈ I.filter (fun x₂ => ¬ x₂.2 = x₁.2),
      ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
        (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) ≤
      (C4 * B ^ η) ^ 2 * B ^ 2 := by
    intro x₂ hx₂
    have hx₂I := (Finset.mem_filter.mp hx₂).1
    have hne : x₁.2 ≠ x₂.2 := Ne.symm (Finset.mem_filter.mp hx₂).2
    have hx₂_B : x₂.1 ∈ Bset := (Finset.mem_sigma.mp hx₂I).1
    have hx₂_sf := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂I).2).1
    have ⟨hx₂_b1, hx₂_bodd, _, hx₂_bB⟩ := hB_mem_props x₂.1 hx₂_B
    have hx₂_dvd : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx₂_sf).1).1
    have hx₂_sqf : Squarefree x₂.2 := (Finset.mem_filter.mp hx₂_sf).2
    have hx₂_odd : Odd x₂.2 := hx₂_bodd.of_dvd_nat hx₂_dvd
    have hred := jacobiSym_mul_sf_reduce hx₁_sqf hx₂_sqf hx₁_odd hx₂_odd hx₁_dvd hx₂_dvd
    rcases hred with ⟨hdStar_sqf, hdStar_odd, hdStar_dvd, hgt1, hJeq⟩
    let dStar := (x₁.2 / Nat.gcd x₁.2 x₂.2) * (x₂.2 / Nat.gcd x₁.2 x₂.2)
    have hsum_eq :
        ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
          (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) =
        ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
          (jacobiSym (n : ℤ) dStar : ℝ) :=
      Finset.sum_congr rfl fun n hn => hJeq n (Finset.mem_filter.mp hn).2
    rw [hsum_eq]
    have h1 := (le_abs_self _).trans
      (abs_sum_coprime_jacobiSym_le (Nat.mul_pos hx₁_b1 hx₂_b1)
        (hgt1 hne) hdStar_sqf hdStar_odd hdStar_dvd (A ^ k))
    have hpf_mul : (x₁.1 * x₂.1).primeFactors.card ≤
        x₁.1.primeFactors.card + x₂.1.primeFactors.card := by
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      exact Finset.card_union_le _ _
    have h2pow : (2 : ℝ) ^ (x₁.1 * x₂.1).primeFactors.card ≤ (C4 * B ^ η) ^ 2 := by
      calc
        (2 : ℝ) ^ (x₁.1 * x₂.1).primeFactors.card
          ≤ (2 : ℝ) ^ (x₁.1.primeFactors.card + x₂.1.primeFactors.card) :=
          pow_le_pow_right₀ (by norm_num) hpf_mul
        _ = (2 : ℝ) ^ x₁.1.primeFactors.card * (2 : ℝ) ^ x₂.1.primeFactors.card :=
          pow_add _ _ _
        _ ≤ (C4 * B ^ η) * (C4 * B ^ η) := by
          have h1' := (hpf2 x₁.1 hx₁_b1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hx₁_bB hη.le) hC4.le)
          have h2' := (hpf2 x₂.1 hx₂_b1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hx₂_bB hη.le) hC4.le)
          exact mul_le_mul h1' h2' (by positivity) (by positivity)
        _ = (C4 * B ^ η) ^ 2 := (sq _).symm
    have hdStar_le : (dStar : ℝ) ≤ B ^ 2 := by
      have hdle : dStar ≤ x₁.1 * x₂.1 := Nat.le_of_dvd (Nat.mul_pos hx₁_b1 hx₂_b1) hdStar_dvd
      calc
        (dStar : ℝ) ≤ ((x₁.1 * x₂.1 : ℕ) : ℝ) := by exact_mod_cast hdle
        _ = (x₁.1 : ℝ) * (x₂.1 : ℝ) := by push_cast; rfl
        _ ≤ B * B := mul_le_mul hx₁_bB hx₂_bB (by positivity) hB_pos.le
        _ = B ^ 2 := (sq _).symm
    exact h1.trans (mul_le_mul h2pow hdStar_le (by positivity) (by positivity))
  calc
    ∑ x₂ ∈ I.filter (fun x₂ => ¬ x₂.2 = x₁.2), _
      ≤ ((I.filter (fun x₂ => ¬ x₂.2 = x₁.2)).card : ℝ) * ((C4 * B ^ η) ^ 2 * B ^ 2) :=
      (Finset.sum_le_sum hoff_each).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (I.card : ℝ) * ((C4 * B ^ η) ^ 2 * B ^ 2) :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

private lemma iwaniec_quadratic_form {A D b₁ b₂ : ℕ} (k : ℕ) {Bset : Finset ℕ} {B C4 η : ℝ}
    (hcop : Nat.Coprime b₁ b₂) (hD_ge16 : 16 ≤ D) (hA_ge_D : D ≤ A)
    (hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂))
    (hBset_card_lo : (A : ℝ) / 3 ≤ (Bset.card : ℝ))
    (hB_pos : 0 < B)
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) :
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    let Q : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k),
      (∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ)) ^ 2
    Q ≤
      (I.card : ℝ) * (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
      (I.card : ℝ) ^ 2 * (C4 * B ^ η) ^ 2 * B ^ 2 := by
  intro I Q
  have hQ_expand : Q = ∑ x₁ ∈ I, ∑ x₂ ∈ I,
      ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
        (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) :=
    iwaniec_expand_quadratic_form A k I
  rw [hQ_expand]
  -- Split each inner sum over x₂ ∈ I into x₂.2 = x₁.2 (diag) and x₂.2 ≠ x₁.2 (offdiag)
  have hsplit : ∀ x₁ ∈ I,
      ∑ x₂ ∈ I,
        ∑ n ∈ (Finset.Icc (1 : ℕ) (A ^ k)).filter (fun n => Nat.Coprime n (x₁.1 * x₂.1)),
          (jacobiSym (n : ℤ) x₁.2 : ℝ) * (jacobiSym (n : ℤ) x₂.2 : ℝ) ≤
      (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
        (I.card : ℝ) * ((C4 * B ^ η) ^ 2 * B ^ 2) := by
    intro x₁ hx₁
    have hx₁_filt := (Finset.mem_sigma.mp hx₁).2
    have hx₁_gtD : D < x₁.2 := Nat.lt_of_not_le (Finset.mem_filter.mp hx₁_filt).2
    rw [← Finset.sum_filter_add_sum_filter_not I (fun x₂ => x₂.2 = x₁.2)]
    exact add_le_add
      (iwaniec_diagonal k hcop hD_ge16 hA_ge_D hBset_eq hBset_card_lo x₁ hx₁_gtD)
      (iwaniec_off_diagonal A k D hB_pos hη hC4 hpf2 hB_mem_props x₁ hx₁)
  calc
    ∑ x₁ ∈ I, ∑ x₂ ∈ I, _
      ≤ ∑ _x₁ ∈ I, ((6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
          (I.card : ℝ) * ((C4 * B ^ η) ^ 2 * B ^ 2)) := Finset.sum_le_sum hsplit
    _ = (I.card : ℝ) * (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
        (I.card : ℝ) ^ 2 * (C4 * B ^ η) ^ 2 * B ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### The choice of exponents and the final estimate on the large divisors -/

private lemma iwaniec_bracket {A D b₂ k : ℕ} {B δ : ℝ}
    (hδ : 0 < δ) (hD_R : (0 : ℝ) < (D : ℝ))
    (hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ)) (hb₂_pos : (0 : ℝ) < (b₂ : ℝ))
    (hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2))
    (hk_bound : 2 + 2 * δ ≤ (k : ℝ) * (δ / 2))
    (hA_lo : (b₂ : ℝ) ^ (δ / 2) / 2 ≤ (A : ℝ))
    (hD_lo : (b₂ : ℝ) ^ (δ / 4) / 2 ≤ (D : ℝ)) :
    6 / (D : ℝ) + B ^ 2 / (A : ℝ) ^ k ≤
      (12 + 4 * (2 : ℝ) ^ k) * (b₂ : ℝ) ^ (-(δ / 4)) := by
  have h6D : 6 / (D : ℝ) ≤ 12 * (b₂ : ℝ) ^ (-(δ / 4)) := by
    rw [Real.rpow_neg hb₂_pos.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hBA : B ^ 2 / (A : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ k * (b₂ : ℝ) ^ (-(δ / 4)) := by
    have hB2 : B ^ 2 = 4 * (b₂ : ℝ) ^ (2 + δ) := by
      rw [hB_eq]
      rw [mul_pow, ← Real.rpow_natCast ((b₂ : ℝ) ^ _), ← Real.rpow_mul hb₂_pos.le]
      congr 1
      · norm_num
      · congr 1; ring
    have hAk_lo : (b₂ : ℝ) ^ ((k : ℝ) * (δ / 2)) / (2 : ℝ) ^ k ≤ (A : ℝ) ^ k := by
      have h1 := pow_le_pow_left₀ (by positivity) hA_lo k
      rw [div_pow, ← Real.rpow_natCast ((b₂ : ℝ) ^ _), ← Real.rpow_mul hb₂_pos.le] at h1
      simpa [mul_comm] using h1
    have hsub : (b₂ : ℝ) ^ (2 + δ) / (b₂ : ℝ) ^ ((k : ℝ) * (δ / 2)) ≤
        (b₂ : ℝ) ^ (-(δ / 4)) := by
      rw [← Real.rpow_sub hb₂_pos]
      exact Real.rpow_le_rpow_of_exponent_le hb₂R1 (by linarith)
    rw [hB2]
    calc
      4 * (b₂ : ℝ) ^ (2 + δ) / (A : ℝ) ^ k
        ≤ 4 * (b₂ : ℝ) ^ (2 + δ) / ((b₂ : ℝ) ^ ((k : ℝ) * (δ / 2)) / (2 : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hAk_lo
      _ = 4 * (2 : ℝ) ^ k * ((b₂ : ℝ) ^ (2 + δ) / (b₂ : ℝ) ^ ((k : ℝ) * (δ / 2))) := by
        field_simp
      _ ≤ 4 * (2 : ℝ) ^ k * (b₂ : ℝ) ^ (-(δ / 4)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
  linarith

private lemma iwaniec_exponent_loss {A b₂ k : ℕ} {B η δ : ℝ}
    (hδ : 0 < δ) (hδ_le_1 : δ ≤ 1) (hk_pos : 1 ≤ k) (hη : 0 < η) (hB_pos : 0 < B)
    (hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ)) (hb₂_pos : (0 : ℝ) < (b₂ : ℝ))
    (hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2))
    (hη_eq : η = δ / (64 * (k : ℝ) + 64))
    (hA_up : (A : ℝ) ≤ (b₂ : ℝ) ^ (δ / 2)) :
    (B ^ η) ^ (4 * k + 2) * ((A : ℝ) ^ k) ^ η ≤
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * η) * (b₂ : ℝ) ^ (δ / 8) := by
  have hBpow : (B ^ η) ^ (4 * k + 2) = B ^ ((4 * (k : ℝ) + 2) * η) := by
    rw [← Real.rpow_natCast (B ^ η), ← Real.rpow_mul hB_pos.le]
    congr 1; push_cast; ring
  have hBexp : B ^ ((4 * (k : ℝ) + 2) * η) =
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * η) *
        (b₂ : ℝ) ^ ((1 + δ / 2) * ((4 * (k : ℝ) + 2) * η)) := by
    rw [hB_eq]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hb₂_pos.le]
  have hAexp : ((A : ℝ) ^ k) ^ η ≤ (b₂ : ℝ) ^ ((k : ℝ) * (δ / 2) * η) := by
    have h1 : (A : ℝ) ^ k ≤ (b₂ : ℝ) ^ ((k : ℝ) * (δ / 2)) := by
      have := pow_le_pow_left₀ (by positivity) hA_up k
      rw [← Real.rpow_natCast ((b₂ : ℝ) ^ _), ← Real.rpow_mul hb₂_pos.le] at this
      simpa [mul_comm] using this
    have h2 := Real.rpow_le_rpow (by positivity) h1 hη.le
    rwa [← Real.rpow_mul hb₂_pos.le] at h2
  rw [hBpow, hBexp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (b₂ : ℝ) ^ ((1 + δ / 2) * ((4 * (k : ℝ) + 2) * η)) * ((A : ℝ) ^ k) ^ η
      ≤ (b₂ : ℝ) ^ ((1 + δ / 2) * ((4 * (k : ℝ) + 2) * η)) *
          (b₂ : ℝ) ^ ((k : ℝ) * (δ / 2) * η) :=
      mul_le_mul_of_nonneg_left hAexp (by positivity)
    _ = (b₂ : ℝ) ^ (((1 + δ / 2) * (4 * (k : ℝ) + 2) + (k : ℝ) * (δ / 2)) * η) := by
      rw [← Real.rpow_add hb₂_pos]; congr 1; ring
    _ ≤ (b₂ : ℝ) ^ (δ / 8) := by
      refine Real.rpow_le_rpow_of_exponent_le hb₂R1 ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      rw [hη_eq]
      have hden : (0 : ℝ) < 64 * (k : ℝ) + 64 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hden]
      have h1 : (1 + δ / 2) * (4 * (k : ℝ) + 2) + (k : ℝ) * (δ / 2) ≤ 8 * (k : ℝ) + 8 := by
        nlinarith only [hδ, hδ_le_1, hk1]
      have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
      linarith

private lemma iwaniec_bilinear_bound {A D b₁ b₂ k : ℕ} {Bset : Finset ℕ} {B C4 Cτ η : ℝ}
    (hcop : Nat.Coprime b₁ b₂) (hD_ge16 : 16 ≤ D) (hA_ge_D : D ≤ A)
    (hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂))
    (hBset_card_lo : (A : ℝ) / 3 ≤ (Bset.card : ℝ))
    (hk_pos : 1 ≤ k) (hk_even : Even k) (hB_pos : 0 < B) (hCτ : 0 < Cτ)
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (η / (k : ℝ)))
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) :
    let S₂ : ℝ := ∑ b ∈ Bset, ∑ d ∈ (sfDivs b).filter (fun d => ¬ d ≤ D), term A b₁ b d
    let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
    (|S₂| ^ k) ^ 2 ≤
      ((I.card : ℝ) ^ (k - 1)) ^ 2 * (Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k) *
        ((I.card : ℝ) * (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
          (I.card : ℝ) ^ 2 * (C4 * B ^ η) ^ 2 * B ^ 2) := by
  intro S₂ I
  let innerSum : ℝ := ∑ x ∈ I, (∑ a ∈ copA A x.1, (jacobiSym (a : ℤ) x.2 : ℝ)) ^ k
  have hS₂_pow_k : |S₂| ^ k ≤ (I.card : ℝ) ^ (k - 1) * innerSum :=
    iwaniec_large_moment A D b₁ Bset hk_pos hk_even
  -- Rewrite innerSum by expanding the k-th power and grouping by product n ∈ [1, A^k]
  let Tuples : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) A)
  let prodOf (f : Fin k → ℕ) : ℕ := ∏ i : Fin k, f i
  let lam (n : ℕ) : ℕ := (Tuples.filter (fun f => prodOf f = n)).card
  have hinner_eq : innerSum =
      ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) *
        ∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ) :=
    iwaniec_group_moment A k I
  -- Apply Cauchy-Schwarz in n ∈ [1, A^k]
  have hCS : innerSum ^ 2 ≤
      (∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) ^ 2) *
      (∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k),
        (∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ)) ^ 2) := by
    rw [hinner_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- Bound ∑ lam(n)^2
  have hlam_sq : ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k), (lam n : ℝ) ^ 2 ≤
      Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k :=
    iwaniec_multiplicity A hk_pos hη hCτ hτ
  -- Bound the quadratic form Q = ∑ n, (∑ x ∈ I, ...)^2
  let Q : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) (A ^ k),
    (∑ x ∈ I.filter (fun x => Nat.Coprime n x.1), (jacobiSym (n : ℤ) x.2 : ℝ)) ^ 2
  have hQ_le : Q ≤
      (I.card : ℝ) * (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
      (I.card : ℝ) ^ 2 * (C4 * B ^ η) ^ 2 * B ^ 2 :=
    iwaniec_quadratic_form k hcop hD_ge16 hA_ge_D hBset_eq hBset_card_lo hB_pos hη hC4
      hpf2 hB_mem_props
  calc
    (|S₂| ^ k) ^ 2 ≤ ((I.card : ℝ) ^ (k - 1) * innerSum) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS₂_pow_k 2
    _ = ((I.card : ℝ) ^ (k - 1)) ^ 2 * innerSum ^ 2 := by rw [mul_pow]
    _ ≤ ((I.card : ℝ) ^ (k - 1)) ^ 2 *
          ((Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k) * Q) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hCS.trans (mul_le_mul_of_nonneg_right hlam_sq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ ((I.card : ℝ) ^ (k - 1)) ^ 2 *
          ((Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k) *
            ((I.card : ℝ) * (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
              (I.card : ℝ) ^ 2 * (C4 * B ^ η) ^ 2 * B ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_le (by positivity))
        (by positivity)
    _ = _ := by ring

private lemma iwaniec_large_divisors {A D b₁ b₂ k : ℕ} {Bset : Finset ℕ} {B C4 Cτ η δ : ℝ}
    (hcop : Nat.Coprime b₁ b₂) (hD_ge16 : 16 ≤ D) (hA_ge_D : D ≤ A)
    (hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂))
    (hBset_card_lo : (A : ℝ) / 3 ≤ (Bset.card : ℝ))
    (hBset_pos : 1 ≤ Bset.card) (hB_ge1 : 1 ≤ B) (hC4_ge1 : 1 ≤ C4)
    (hk_pos : 1 ≤ k) (hk_even : Even k) (hB_pos : 0 < B) (hCτ : 0 < Cτ)
    (hδ : 0 < δ) (hδ_le_1 : δ ≤ 1)
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (η / (k : ℝ)))
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B)
    (hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ)) (hb₂_pos : (0 : ℝ) < (b₂ : ℝ))
    (hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2))
    (hη_eq : η = δ / (64 * (k : ℝ) + 64))
    (hk_bound : 2 + 2 * δ ≤ (k : ℝ) * (δ / 2))
    (hA_lo : (b₂ : ℝ) ^ (δ / 2) / 2 ≤ (A : ℝ))
    (hD_lo : (b₂ : ℝ) ^ (δ / 4) / 2 ≤ (D : ℝ))
    (hA_up : (A : ℝ) ≤ (b₂ : ℝ) ^ (δ / 2))
    (hN3_b₂ : 2 * ((2 * C4) ^ (2 * k) * Cτ ^ k * C4 ^ (2 * k + 2) *
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * η) * (12 + 4 * (2 : ℝ) ^ k)) ≤ (b₂ : ℝ) ^ (δ / 8)) :
    let S₂ : ℝ := ∑ b ∈ Bset, ∑ d ∈ (sfDivs b).filter (fun d => ¬ d ≤ D), term A b₁ b d
    let mainTerm : ℝ := (A : ℝ) * (Bset.card : ℝ) / (C4 * B ^ η)
    |S₂| < mainTerm / 2 := by
  intro S₂ mainTerm
  have hA_ge16 : 16 ≤ A := hD_ge16.trans hA_ge_D
  have hmainTerm_pos : 0 < mainTerm := by positivity
  let I : Finset (Σ _ : ℕ, ℕ) := Bset.sigma (fun b => (sfDivs b).filter (fun d => ¬ d ≤ D))
  have hI_card_le : (I.card : ℝ) ≤ (Bset.card : ℝ) * (C4 * B ^ η) :=
    iwaniec_large_card D hη hC4 hpf2 hB_mem_props
  -- Combine into |S₂|^(2k) < (mainTerm / 2)^(2k)
  have hS₂_pow_2k : |S₂| ^ (2 * k) < (mainTerm / 2) ^ (2 * k) := by
    have hsq : (|S₂| ^ k) ^ 2 ≤
        ((I.card : ℝ) ^ (k - 1)) ^ 2 * (Cτ ^ k * ((A : ℝ) ^ k) ^ η * (A : ℝ) ^ k) *
          ((I.card : ℝ) * (6 * (Bset.card : ℝ) / (D : ℝ)) * (A : ℝ) ^ k +
            (I.card : ℝ) ^ 2 * (C4 * B ^ η) ^ 2 * B ^ 2) :=
      iwaniec_bilinear_bound hcop hD_ge16 hA_ge_D hBset_eq hBset_card_lo hk_pos hk_even
        hB_pos hCτ hη hC4 hpf2 hτ hB_mem_props
    have hBset_R : (0 : ℝ) < (Bset.card : ℝ) := by exact_mod_cast hBset_pos
    have hA_R : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hCB_ge1 : (1 : ℝ) ≤ C4 * B ^ η := by
      have : (1 : ℝ) ≤ B ^ η := Real.one_le_rpow hB_ge1 hη.le
      nlinarith
    have hbracket := iwaniec_bracket hδ hD_R hb₂R1 hb₂_pos hB_eq hk_bound hA_lo hD_lo
    have hextra :=
      iwaniec_exponent_loss hδ hδ_le_1 hk_pos hη hB_pos hb₂R1 hb₂_pos hB_eq hη_eq hA_up
    exact iwaniec_S2_final_step hk_pos hBset_R hA_R hD_R hB_pos hC4 hCτ hb₂_pos hδ
      hCB_ge1 hI_card_le (Nat.cast_nonneg _) rfl rfl hN3_b₂ hbracket hextra hsq
  by_contra hge
  push Not at hge
  have hpow_ge : (mainTerm / 2) ^ (2 * k) ≤ |S₂| ^ (2 * k) :=
    pow_le_pow_left₀ (div_nonneg hmainTerm_pos.le (by norm_num)) hge (2 * k)
  exact not_lt_of_ge hpow_ge hS₂_pow_2k

/-! ### Extracting a square root from the positive sieve sum -/

private lemma iwaniec_witness {A b₁ b₂ : ℕ} {Bset : Finset ℕ} {B ε : ℝ}
    (hb₂_ge16 : 16 ≤ b₂) (hA_lt_eps : (A : ℝ) < (b₂ : ℝ) ^ ε)
    (hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂))
    (hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B)
    (hS_pos : 0 < ∑ b ∈ Bset, ∑ d ∈ sfDivs b, term A b₁ b d) :
    ∃ a m c : ℕ, 1 ≤ a ∧ (a : ℝ) < (b₂ : ℝ) ^ ε ∧ 1 ≤ m ∧ (m : ℝ) < (b₂ : ℝ) ^ ε ∧
      Odd (b₁ * m + b₂) ∧ Nat.Coprime a (b₁ * m + b₂) ∧
      (a : ℤ) * (b₁ : ℤ) ≡ (c : ℤ) ^ 2 [ZMOD (b₁ * m + b₂ : ℕ)] := by
  have hS_prod : (∑ b ∈ Bset, ∑ d ∈ sfDivs b, term A b₁ b d) =
      ∑ b ∈ Bset, ∑ a ∈ copA A b,
      ∏ p ∈ b.primeFactors, (1 + (jacobiSym ((a : ℤ) * (b₁ : ℤ)) p : ℝ)) := by
    dsimp only [term]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb1 : 1 ≤ b := (hB_mem_props b hb).1
    have hswap :
        ∑ d ∈ sfDivs b, (jacobiSym (b₁ : ℤ) d : ℝ) * ∑ a ∈ copA A b, (jacobiSym (a : ℤ) d : ℝ) =
        ∑ a ∈ copA A b, ∑ d ∈ sfDivs b, (jacobiSym ((a : ℤ) * (b₁ : ℤ)) d : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      rw [jacobiSym.mul_left]
      push_cast; ring
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ => (prod_one_add_jacobiSym_eq_sum_sfDivs hb1 _).symm
  rw [hS_prod] at hS_pos
  have hex_b : ∃ b ∈ Bset,
      0 < ∑ a ∈ copA A b, ∏ p ∈ b.primeFactors, (1 + (jacobiSym ((a : ℤ) * (b₁ : ℤ)) p : ℝ)) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  obtain ⟨b, hb_mem, hb_pos⟩ := hex_b
  have hex_a : ∃ a ∈ copA A b,
      0 < ∏ p ∈ b.primeFactors, (1 + (jacobiSym ((a : ℤ) * (b₁ : ℤ)) p : ℝ)) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  obtain ⟨a, ha_mem, ha_pos⟩ := hex_a
  have hb_image := hb_mem
  rw [hBset_eq] at hb_image
  obtain ⟨m, hm_mem, rfl⟩ := Finset.mem_image.mp hb_image
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
  have hmA : m ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
  have hodd_b : Odd (b₁ * m + b₂) := (Finset.mem_filter.mp hm_mem).2
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).1
  have haA : a ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).2
  have hcop_ab : Nat.Coprime a (b₁ * m + b₂) := (Finset.mem_filter.mp ha_mem).2
  have hcop_b₁b : Nat.Coprime b₁ (b₁ * m + b₂) := (hB_mem_props _ hb_mem).2.2.1.symm
  have hsq : ∃ c0 : ℤ, c0 ^ 2 ≡ (a : ℤ) * (b₁ : ℤ) [ZMOD ((b₁ * m + b₂ : ℕ) : ℤ)] := by
    refine exists_sq_modEq_of_all_primes (by omega) ?_ ?_
    · intro hev
      exact absurd hev (Nat.not_even_iff_odd.mpr hodd_b)
    · intro p hp _
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_b : p ∣ b₁ * m + b₂ := Nat.dvd_of_mem_primeFactors hp
      have hne_neg1 : jacobiSym ((a : ℤ) * (b₁ : ℤ)) p ≠ -1 := by
        intro hneg1
        have hprod0 : ∏ q ∈ (b₁ * m + b₂).primeFactors,
            (1 + (jacobiSym ((a : ℤ) * (b₁ : ℤ)) q : ℝ)) = 0 :=
          Finset.prod_eq_zero hp (by rw [hneg1]; norm_num)
        linarith
      have hne_zero : jacobiSym ((a : ℤ) * (b₁ : ℤ)) p ≠ 0 := by
        intro h0
        have hcop_prod : Nat.Coprime (a * b₁) (b₁ * m + b₂) := hcop_ab.mul_left hcop_b₁b
        have hcop_p : Nat.Coprime (a * b₁) p := hcop_prod.coprime_dvd_right hp_dvd_b
        have hne1 := (jacobiSym.eq_zero_iff.mp h0).2
        apply hne1
        have : Int.gcd ((a : ℤ) * (b₁ : ℤ)) p = Nat.gcd (a * b₁) p := by
          rw [← Nat.cast_mul]; rfl
        rw [this]; exact hcop_p
      rcases jacobiSym.trichotomy ((a : ℤ) * (b₁ : ℤ)) p with h | h | h
      · exact absurd h hne_zero
      · exact h
      · exact absurd h hne_neg1
  obtain ⟨c0, hc0⟩ := hsq
  let bval := b₁ * m + b₂
  have hbval_pos : (0 : ℤ) < (bval : ℤ) := by exact_mod_cast (by omega : 0 < bval)
  let c : ℕ := Int.toNat (c0 % (bval : ℤ))
  have hc_mod : (c : ℤ) ≡ c0 [ZMOD (bval : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg c0 (ne_of_gt hbval_pos))]
    exact Int.mod_modEq c0 (bval : ℤ)
  have ha_lt : (a : ℝ) < (b₂ : ℝ) ^ ε :=
    (by exact_mod_cast haA : (a : ℝ) ≤ (A : ℝ)).trans_lt hA_lt_eps
  have hm_lt : (m : ℝ) < (b₂ : ℝ) ^ ε :=
    (by exact_mod_cast hmA : (m : ℝ) ≤ (A : ℝ)).trans_lt hA_lt_eps
  exact ⟨a, m, c, ha1, ha_lt, hm1, hm_lt, hodd_b, hcop_ab, ((hc_mod.pow 2).trans hc0).symm⟩

private lemma iwaniec_progression {A b₁ b₂ : ℕ} {B δ : ℝ}
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ < b₂) (hcop : Nat.Coprime b₁ b₂) (hA_ge16 : 16 ≤ A)
    (hδ : 0 < δ)
    (hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ)) (hb₂_pos : (0 : ℝ) < (b₂ : ℝ))
    (hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2))
    (hA_up : (A : ℝ) ≤ (b₂ : ℝ) ^ (δ / 2)) :
    let Mset : Finset ℕ := (Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))
    let Bset : Finset ℕ := Mset.image (fun m => b₁ * m + b₂)
    1 ≤ Bset.card ∧ (A : ℝ) / 3 ≤ (Bset.card : ℝ) ∧
      (∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B) := by
  intro Mset Bset
  have hinj_ap : Set.InjOn (fun m => b₁ * m + b₂) (Mset : Set ℕ) := by
    intro m₁ _ m₂ _ h
    dsimp only at h
    have h1 : b₁ * m₁ = b₁ * m₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b₁) h1
  have hBset_card_eq : Bset.card = Mset.card := Finset.card_image_of_injOn hinj_ap
  have hBset_card_ge : A / 2 ≤ Bset.card := by
    rw [hBset_card_eq]; exact card_ap_odd_ge hcop
  have hBset_pos : 1 ≤ Bset.card := by omega
  have hBset_card_lo : (A : ℝ) / 3 ≤ (Bset.card : ℝ) := by
    have h1 : (A / 2 : ℕ) ≤ Bset.card := hBset_card_ge
    have h2 : (A : ℝ) / 3 ≤ ((A / 2 : ℕ) : ℝ) := by
      have : A ≤ 2 * (A / 2) + 1 := by omega
      have hA_r : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge16
      have h2' : (A : ℝ) ≤ 2 * ((A / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    exact h2.trans (by exact_mod_cast h1)
  have hB_mem_props : ∀ b ∈ Bset, 1 ≤ b ∧ Odd b ∧ Nat.Coprime b b₁ ∧ (b : ℝ) ≤ B := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    have hmA : m ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hodd : Odd (b₁ * m + b₂) := (Finset.mem_filter.mp hm).2
    have hcop_b : Nat.Coprime (b₁ * m + b₂) b₁ := by
      rw [add_comm, mul_comm b₁ m, Nat.coprime_add_mul_right_left]
      exact hcop.symm
    have hb_le_B : ((b₁ * m + b₂ : ℕ) : ℝ) ≤ B := by
      have hb₁_le : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb₁₂.le
      have hm_le : (m : ℝ) ≤ (b₂ : ℝ) ^ (δ / 2) :=
        (by exact_mod_cast hmA : (m : ℝ) ≤ (A : ℝ)).trans hA_up
      have hpow1 : (1 : ℝ) ≤ (b₂ : ℝ) ^ (δ / 2) := Real.one_le_rpow hb₂R1 (by positivity)
      have hmul_eq : (b₂ : ℝ) * (b₂ : ℝ) ^ (δ / 2) = (b₂ : ℝ) ^ (1 + δ / 2) := by
        rw [Real.rpow_add hb₂_pos, Real.rpow_one]
      push_cast
      have h1 : (b₁ : ℝ) * (m : ℝ) ≤ (b₂ : ℝ) * (b₂ : ℝ) ^ (δ / 2) :=
        mul_le_mul hb₁_le hm_le (by positivity) (by positivity)
      have h2 : (b₂ : ℝ) ≤ (b₂ : ℝ) * (b₂ : ℝ) ^ (δ / 2) := by nlinarith
      rw [hB_eq]; linarith
    exact ⟨by omega, hodd, hcop_b, hb_le_B⟩
  exact ⟨hBset_pos, hBset_card_lo, hB_mem_props⟩

private lemma iwaniec_threshold {b₁ b₂ k : ℕ} {ε C4 Cτ η δ : ℝ}
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ < b₂) (hcop : Nat.Coprime b₁ b₂) (hb₂_ge16 : 16 ≤ b₂)
    (hk_pos : 1 ≤ k) (hk_even : Even k) (hC4_ge1 : 1 ≤ C4) (hCτ : 0 < Cτ)
    (hδ : 0 < δ) (hδ_le_1 : δ ≤ 1) (hδ_le_ε : δ ≤ ε)
    (hη : 0 < η) (hC4 : 0 < C4)
    (hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hpf4 : ∀ n : ℕ, 1 ≤ n → (4 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (η / (k : ℝ)))
    (hη_eq : η = δ / (64 * (k : ℝ) + 64))
    (hk_bound : 2 + 2 * δ ≤ (k : ℝ) * (δ / 2))
    (hN1_b₂ : (16 : ℝ) ≤ (b₂ : ℝ) ^ (δ / 4))
    (hN2_b₂ : 8 * C4 ^ 2 * (2 : ℝ) ^ (2 * η) ≤ (b₂ : ℝ) ^ (δ / 8))
    (hN3_b₂ : 2 * ((2 * C4) ^ (2 * k) * Cτ ^ k * C4 ^ (2 * k + 2) *
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * η) * (12 + 4 * (2 : ℝ) ^ k)) ≤ (b₂ : ℝ) ^ (δ / 8)) :
    ∃ a m c : ℕ, 1 ≤ a ∧ (a : ℝ) < (b₂ : ℝ) ^ ε ∧ 1 ≤ m ∧ (m : ℝ) < (b₂ : ℝ) ^ ε ∧
      Odd (b₁ * m + b₂) ∧ Nat.Coprime a (b₁ * m + b₂) ∧
      (a : ℤ) * (b₁ : ℤ) ≡ (c : ℤ) ^ 2 [ZMOD (b₁ * m + b₂ : ℕ)] := by
  have hb₂R1 : (1 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ b₂)
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := by linarith
  let A : ℕ := Nat.floor ((b₂ : ℝ) ^ (δ / 2))
  let D : ℕ := Nat.floor ((b₂ : ℝ) ^ (δ / 4))
  have hD_ge16 : 16 ≤ D := Nat.le_floor hN1_b₂
  have hA_ge_D : D ≤ A := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hb₂R1 (by linarith))
  have hA_ge16 : 16 ≤ A := le_trans hD_ge16 hA_ge_D
  have hA_up : (A : ℝ) ≤ (b₂ : ℝ) ^ (δ / 2) := Nat.floor_le (by positivity)
  have hA_lo : (b₂ : ℝ) ^ (δ / 2) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((b₂ : ℝ) ^ (δ / 2))
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
    linarith
  have hD_up : (D : ℝ) ≤ (b₂ : ℝ) ^ (δ / 4) := Nat.floor_le (by positivity)
  have hD_lo : (b₂ : ℝ) ^ (δ / 4) / 2 ≤ (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((b₂ : ℝ) ^ (δ / 4))
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    linarith
  have hA_lt_eps : (A : ℝ) < (b₂ : ℝ) ^ ε := by
    have h1 : (b₂ : ℝ) ^ (δ / 2) < (b₂ : ℝ) ^ δ :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < b₂)) (by linarith)
    have h2 : (b₂ : ℝ) ^ δ ≤ (b₂ : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hb₂R1 hδ_le_ε
    linarith
  let Mset : Finset ℕ := (Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))
  let Bset : Finset ℕ := Mset.image (fun m => b₁ * m + b₂)
  let B : ℝ := 2 * (b₂ : ℝ) ^ (1 + δ / 2)
  have hB_pos : 0 < B := by positivity
  have hB_ge1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (b₂ : ℝ) ^ (1 + δ / 2) := Real.one_le_rpow hb₂R1 (by positivity)
    dsimp only [B]; linarith
  have hBset_eq : Bset = ((Finset.Icc (1 : ℕ) A).filter (fun m => Odd (b₁ * m + b₂))).image
      (fun m => b₁ * m + b₂) := rfl
  have hB_eq : B = 2 * (b₂ : ℝ) ^ (1 + δ / 2) := rfl
  obtain ⟨hBset_pos, hBset_card_lo, hB_mem_props⟩ :=
    iwaniec_progression hb₁ hb₁₂ hcop hA_ge16 hδ hb₂R1 hb₂_pos hB_eq hA_up
  let S_total : ℝ := ∑ b ∈ Bset, ∑ d ∈ sfDivs b, term A b₁ b d
  let S₁ : ℝ := ∑ b ∈ Bset, ∑ d ∈ (sfDivs b).filter (fun d => d ≤ D), term A b₁ b d
  let S₂ : ℝ := ∑ b ∈ Bset, ∑ d ∈ (sfDivs b).filter (fun d => ¬ d ≤ D), term A b₁ b d
  have hS_split : S_total = S₁ + S₂ := by
    dsimp only [S_total, S₁, S₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not (sfDivs b) (fun d => d ≤ D) (term A b₁ b)).symm
  -- Step 1: Lower bound S₁
  let mainTerm : ℝ := (A : ℝ) * (Bset.card : ℝ) / (C4 * B ^ η)
  have hS₁_ge : mainTerm / 2 ≤ S₁ :=
    iwaniec_small_divisors hD_ge16 hB_pos hk_pos hδ hδ_le_1 hη hC4 hpf2 hpf4 hB_mem_props
      hb₂R1 hb₂_pos hB_eq hη_eq hA_lo hD_up hN2_b₂
  have hS₂_lt : |S₂| < mainTerm / 2 :=
    iwaniec_large_divisors hcop hD_ge16 hA_ge_D hBset_eq hBset_card_lo hBset_pos hB_ge1 hC4_ge1
      hk_pos hk_even hB_pos hCτ hδ hδ_le_1 hη hC4 hpf2 hτ hB_mem_props hb₂R1 hb₂_pos hB_eq hη_eq
      hk_bound hA_lo hD_lo hA_up hN3_b₂
  -- Step 3: Conclude S_total > 0 and extract (a, m, c)
  have hS_pos : 0 < S_total := by
    have h1 : -(mainTerm / 2) < S₂ := by linarith [(abs_lt.mp hS₂_lt).1]
    linarith
  exact iwaniec_witness hb₂_ge16 hA_lt_eps hBset_eq hB_mem_props hS_pos

/-- **Iwaniec's Appendix Corollary** (Zaharescu 1995, *Invent. math.* 121, pp. 386–387):
For every `ε > 0`, there exists `B₀` such that for all coprime `1 ≤ b₁ < b₂` with `B₀ ≤ b₂`,
there exist `1 ≤ a, m < b₂ ^ ε` and `c : ℕ` with `Odd (b₁ * m + b₂)`, `Nat.Coprime a (b₁ * m + b₂)`,
and `a * b₁ ≡ c ^ 2 [ZMOD (b₁ * m + b₂)]`. -/
theorem iwaniec_appendix_corollary {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ (b₁ b₂ : ℕ), 1 ≤ b₁ → b₁ < b₂ → B₀ ≤ b₂ → Nat.Coprime b₁ b₂ →
      ∃ a m c : ℕ, 1 ≤ a ∧ (a : ℝ) < (b₂ : ℝ) ^ ε ∧ 1 ≤ m ∧ (m : ℝ) < (b₂ : ℝ) ^ ε ∧
        Odd (b₁ * m + b₂) ∧ Nat.Coprime a (b₁ * m + b₂) ∧
        (a : ℤ) * (b₁ : ℤ) ≡ (c : ℤ) ^ 2 [ZMOD (b₁ * m + b₂ : ℕ)] := by
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 := min_le_right _ _
  let k₀ : ℕ := Nat.ceil ((2 + 2 * δ) / δ) + 1
  let k : ℕ := 2 * k₀
  have hk₀_pos : 1 ≤ k₀ := by dsimp only [k₀]; omega
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hk_even : Even k := ⟨k₀, by dsimp only [k]; ring⟩
  have hk_bound : 2 + 2 * δ ≤ (k : ℝ) * (δ / 2) := by
    have h1 : (2 + 2 * δ) / δ ≤ (k₀ : ℝ) := by
      have := Nat.le_ceil ((2 + 2 * δ) / δ)
      dsimp only [k₀]; push_cast; linarith
    have h2 : 2 + 2 * δ ≤ (k₀ : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    have h3 : (k : ℝ) * (δ / 2) = (k₀ : ℝ) * δ := by dsimp only [k]; push_cast; ring
    linarith
  let η : ℝ := δ / (64 * (k : ℝ) + 64)
  have hη : 0 < η := by positivity
  obtain ⟨C4, hC4, hpf4⟩ := primeFactors_pow_le 4 (by norm_num) hη
  have hC4_ge1 : 1 ≤ C4 := by simpa using hpf4 1 le_rfl
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow (ε := η / (k : ℝ)) (by positivity)
  have hpf2 : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C4 * (n : ℝ) ^ η := by
    intro n hn
    have h24 : (2 : ℝ) ^ n.primeFactors.card ≤ (4 : ℝ) ^ n.primeFactors.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact h24.trans (hpf4 n hn)
  -- Thresholds for b₂ ≥ B₀
  obtain ⟨N1, _, hN1⟩ := eventually_le_rpow (C := (16 : ℝ)) (α := δ / 4) (by positivity)
  obtain ⟨N2, _, hN2⟩ := eventually_le_rpow (C := 8 * C4 ^ 2 * (2 : ℝ) ^ (2 * η))
    (α := δ / 8) (by positivity)
  let K_S2 : ℝ :=
    (2 * C4) ^ (2 * k) * Cτ ^ k * C4 ^ (2 * k + 2) *
      (2 : ℝ) ^ ((4 * (k : ℝ) + 2) * η) * (12 + 4 * (2 : ℝ) ^ k)
  have hK_S2_pos : 0 < K_S2 := by positivity
  obtain ⟨N3, _, hN3⟩ := eventually_le_rpow (C := 2 * K_S2) (α := δ / 8) (by positivity)
  let B₀ : ℕ := max (max N1 N2) (max N3 16)
  refine ⟨B₀, fun b₁ b₂ hb₁ hb₁₂ hb₂ hcop => ?_⟩
  have hb₂_ge16 : 16 ≤ b₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb₂
  have hN1_b₂ : (16 : ℝ) ≤ (b₂ : ℝ) ^ (δ / 4) :=
    hN1 b₂ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb₂)
  have hN2_b₂ : 8 * C4 ^ 2 * (2 : ℝ) ^ (2 * η) ≤ (b₂ : ℝ) ^ (δ / 8) :=
    hN2 b₂ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb₂)
  have hN3_b₂ : 2 * K_S2 ≤ (b₂ : ℝ) ^ (δ / 8) :=
    hN3 b₂ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb₂)
  exact iwaniec_threshold hb₁ hb₁₂ hcop hb₂_ge16 hk_pos hk_even hC4_ge1 hCτ hδ hδ_le_1
    hδ_le_ε hη hC4 hpf2 hpf4 hτ rfl hk_bound hN1_b₂ hN2_b₂ hN3_b₂

end Zaharescu

end
