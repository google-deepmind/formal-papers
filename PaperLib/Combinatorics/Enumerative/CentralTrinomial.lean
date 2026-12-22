module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Central Trinomial Coefficients, Ternary Walks, and Gaussian Asymptotics

This module develops the combinatorial, algebraic, and analytic theory of the central trinomial
coefficients $C_n = [X^n](1 + X + X^2)^n$ (OEIS A002426), together with the ternary digit-sum
absolute-deviation recurrence, the reflection-principle enumeration of nonnegative-prefix ternary
walks, the Fourier--trigonometric integral representation, and Gaussian and Stolz--Cesàro
asymptotics.

## Main declarations

- `Nat.centralTrinomial`, `Nat.centralTrinomial_def`, `Nat.centralTrinomial_zero`,
  `Nat.centralTrinomial_one`, `Nat.centralTrinomial_two`, `Nat.centralTrinomial_three`,
  `Nat.centralTrinomial_four`: definition and initial evaluations $1, 1, 3, 7, 19$.
- `Nat.coeff_one_add_X_add_X_sq_pow`, `Nat.centralTrinomial_eq_card_fin_three`,
  `Nat.centralTrinomial_eq_card_digits_three`, `Nat.centralTrinomial_eq_sum_choose`,
  `Nat.centralTrinomial_pos`, `Nat.centralTrinomial_ne_zero`, `Nat.centralTrinomial_le_three_pow`,
  `Nat.centralTrinomial_le_succ`, `Nat.centralTrinomial_lt_succ`: combinatorial equivalences with
  balanced ternary words and base-$3$ digit sums, the binomial-sum formula
  $C_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k}\binom{2k}{k}$, positivity, and monotonicity.
- `Nat.ternaryDeviationSum`, `Nat.ternaryDeviationSum_def`, `Nat.ternaryDeviationSum_zero`,
  `Nat.ternaryDeviationSum_one`, `Nat.ternaryDeviationSum_two`, `Nat.ternaryDeviationSum_succ`,
  `Nat.ternaryDeviationSum_div_three_pow`: absolute-deviation sum
  $A_n = \sum_{m=0}^{3^n-1} |n - s_3(m)|$, the recurrence $A_{n+1} = 3 A_n + 2 C_n$, and the
  normalized partial-sum identity $A_n / 3^n = \frac{2}{3} \sum_{j=0}^{n-1} C_j / 3^j$.
- `Nat.nonnegTernaryWalkCount`, `Nat.nonnegTernaryWalkCount_def`,
  `Nat.nonnegTernaryWalkCount_zero`, `Nat.nonnegTernaryWalkCount_one`,
  `Nat.nonnegTernaryWalkCount_two`, `Nat.two_mul_nonnegTernaryWalkCount`,
  `Nat.nonnegTernaryWalkCount_pos`, `Nat.strictMono_nonnegTernaryWalkCount`: nonnegative-prefix
  ternary walk counts $P(k)$ and the reflection identity $2 P(k) = C_k + C_{k+1}$.
- `Nat.centralTrinomial_div_three_pow_eq_integral`,
  `Nat.tendsto_sqrt_mul_centralTrinomial_div_three_pow`, `Nat.tendsto_centralTrinomial_succ_div`,
  `Nat.tendsto_sum_centralTrinomial_div_three_pow_div_sqrt`,
  `Nat.tendsto_ternaryDeviationSum_div_three_pow_mul_sqrt`,
  `Nat.tendsto_nonnegTernaryWalkCount_asymptotic`: trigonometric integral representation, Gaussian
  asymptotic $\sqrt{n}\, C_n / 3^n \to \sqrt{3} / (2 \sqrt{\pi})$, ratio limit
  $C_{n+1} / C_n \to 3$, and Stolz--Cesàro consequences for normalized partial sums and double
  weighted sums of $P(k)$.
- `Nat.centralTrinomial_witnesses`: concrete small-$n$ evaluations and non-vacuity witnesses.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Topology

namespace Nat

/-! ### Central trinomial coefficients and combinatorial equivalences -/

/-- The `n`-th central trinomial coefficient $C_n = [X^n](1 + X + X^2)^n$. -/
noncomputable def centralTrinomial (n : ℕ) : ℕ :=
  ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff n

/-- Definitional expansion of `Nat.centralTrinomial`. -/
theorem centralTrinomial_def (n : ℕ) :
    centralTrinomial n = ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff n :=
  rfl

@[simp, grind =]
theorem centralTrinomial_zero : centralTrinomial 0 = 1 := by
  simp [centralTrinomial_def]

@[simp, grind =]
theorem centralTrinomial_one : centralTrinomial 1 = 1 := by
  simp [centralTrinomial_def, Polynomial.coeff_one]

@[simp, grind =]
theorem centralTrinomial_two : centralTrinomial 2 = 3 := by
  rw [centralTrinomial_def, show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2 =
    1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 by ring]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

@[simp, grind =]
theorem centralTrinomial_three : centralTrinomial 3 = 7 := by
  rw [centralTrinomial_def, show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 3 =
    1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 +
      3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 by ring]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

@[simp, grind =]
theorem centralTrinomial_four : centralTrinomial 4 = 19 := by
  rw [centralTrinomial_def, show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 4 =
    1 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 16 * Polynomial.X ^ 3 +
      19 * Polynomial.X ^ 4 + 16 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 6 +
      4 * Polynomial.X ^ 7 + Polynomial.X ^ 8 by ring]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma coeff_mul_one_add_X_add_X_sq (p : Polynomial ℕ) (k : ℕ) :
    (p * (1 + Polynomial.X + Polynomial.X ^ 2)).coeff k =
      p.coeff k + (if 1 ≤ k then p.coeff (k - 1) else 0) +
        (if 2 ≤ k then p.coeff (k - 2) else 0) := by
  have h : p * (1 + Polynomial.X + Polynomial.X ^ 2) =
      p + p * Polynomial.X + p * Polynomial.X ^ 2 := by ring
  rw [h, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
    show p * Polynomial.X = p * Polynomial.X ^ 1 by rw [pow_one],
    Polynomial.coeff_mul_X_pow']

/-- The coefficient of $X^k$ in $(1 + X + X^2)^n$ counts ternary words of length $n$ whose digit
sum equals $k$. -/
theorem coeff_one_add_X_add_X_sq_pow (n k : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k =
      (Finset.univ.filter fun w : Fin n → Fin 3 ↦ ∑ i : Fin n, (w i : ℕ) = k).card := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk, Ne.symm hk]
  | succ n ih =>
    rw [pow_succ, coeff_mul_one_add_X_add_X_sq]
    let S : Finset (Fin (n + 1) → Fin 3) :=
      Finset.univ.filter fun w : Fin (n + 1) → Fin 3 ↦ ∑ i : Fin (n + 1), (w i : ℕ) = k
    let S_d (d : Fin 3) := S.filter fun w ↦ w (Fin.last n) = d
    have hdisj : ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ → Disjoint (S_d d₁) (S_d d₂) := fun d₁ d₂ hne ↦
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne <|
        (Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2
    have hunion : S = (S_d 0 ∪ S_d 1) ∪ S_d 2 := by
      ext w; simp only [Finset.mem_union, S_d, Finset.mem_filter]
      constructor
      · intro hw
        rcases (by omega : (w (Fin.last n) : ℕ) = 0 ∨ (w (Fin.last n) : ℕ) = 1 ∨
            (w (Fin.last n) : ℕ) = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hw, Fin.ext h⟩)
        · exact Or.inl (Or.inr ⟨hw, Fin.ext h⟩)
        · exact Or.inr ⟨hw, Fin.ext h⟩
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hcard_split : S.card = (S_d 0).card + (S_d 1).card + (S_d 2).card := by
      rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hdisj 0 1 (by decide))]
    have hcard_d : ∀ d : Fin 3, (S_d d).card =
        if (d : ℕ) ≤ k then
          ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (k - (d : ℕ))
        else 0 := by
      intro d; split_ifs with hd
      · rw [ih (k - (d : ℕ))]
        refine Finset.card_bij (fun w _ ↦ Fin.init w)
          (fun w hw ↦ by
            simp only [S_d, Finset.mem_filter, Finset.mem_univ, true_and, S] at hw ⊢
            have hsum := Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ (w i : ℕ))
            rw [hw.2] at hsum
            have : ∑ i : Fin n, (Fin.init w i : ℕ) + (d : ℕ) = k := by
              simpa [Fin.init] using hsum.symm.trans hw.1
            omega)
          (fun w₁ hw₁ w₂ hw₂ hinit ↦ by
            simp only [S_d, Finset.mem_filter, S] at hw₁ hw₂
            ext i; refine Fin.lastCases (by rw [hw₁.2, hw₂.2])
              (fun j ↦ congrArg (fun f : Fin n → Fin 3 ↦ (f j : ℕ)) hinit) i)
          (fun v hv ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            refine ⟨Fin.snoc v d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega⟩,
              Fin.snoc_last d (α := fun _ ↦ Fin 3) v⟩, Fin.init_snoc d (α := fun _ ↦ Fin 3) v⟩)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hlast; simp only [S, Finset.mem_filter] at hw
        have hsum := Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ (w i : ℕ))
        rw [hlast] at hsum; omega
    have h0 := hcard_d 0; have h1 := hcard_d 1; have h2 := hcard_d 2
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
    simp only [Fin.val_one] at h1; simp only [Fin.val_two] at h2
    rw [hcard_split, h0, h1, h2]

/-- Combinatorial interpretation: `Nat.centralTrinomial n` counts ternary tuples
`w : Fin n → Fin 3` whose coordinate sum equals `n`. -/
theorem centralTrinomial_eq_card_fin_three (n : ℕ) :
    centralTrinomial n =
      (Finset.univ.filter fun w : Fin n → Fin 3 ↦ ∑ i : Fin n, (w i : ℕ) = n).card :=
  coeff_one_add_X_add_X_sq_pow n n

/-- Every central trinomial coefficient is strictly positive. -/
theorem centralTrinomial_pos (n : ℕ) : 0 < centralTrinomial n := by
  rw [centralTrinomial_eq_card_fin_three, Finset.card_pos]
  exact ⟨fun _ ↦ 1, by simp⟩

/-- Every central trinomial coefficient is nonzero. -/
theorem centralTrinomial_ne_zero (n : ℕ) : centralTrinomial n ≠ 0 :=
  (centralTrinomial_pos n).ne'

/-- Upper bound `Nat.centralTrinomial n ≤ 3 ^ n`. -/
theorem centralTrinomial_le_three_pow (n : ℕ) : centralTrinomial n ≤ 3 ^ n := by
  rw [centralTrinomial_eq_card_fin_three]
  calc
    (Finset.univ.filter fun w : Fin n → Fin 3 ↦ ∑ i : Fin n, (w i : ℕ) = n).card
        ≤ (Finset.univ : Finset (Fin n → Fin 3)).card := Finset.card_filter_le _ _
    _ = 3 ^ n := by simp

private def ternaryToNat {n : ℕ} (w : Fin n → Fin 3) : ℕ :=
  ∑ i : Fin n, (w i : ℕ) * 3 ^ (i : ℕ)

private lemma ternaryToNat_succ {n : ℕ} (w : Fin (n + 1) → Fin 3) :
    ternaryToNat w = (w 0 : ℕ) + 3 * ternaryToNat (fun x : Fin n ↦ w x.succ) := by
  unfold ternaryToNat
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fin.val_succ, pow_succ']; ring

private lemma ternaryToNat_lt {n : ℕ} (w : Fin n → Fin 3) : ternaryToNat w < 3 ^ n := by
  induction n with
  | zero => simp [ternaryToNat]
  | succ n ih =>
    rw [ternaryToNat_succ, pow_succ']
    have h0 : (w 0 : ℕ) < 3 := (w 0).isLt
    have h1 := ih (fun x ↦ w x.succ); omega

private lemma digits_three_sum_add_mul (d q : ℕ) (hd : d < 3) :
    (Nat.digits 3 (d + 3 * q)).sum = d + (Nat.digits 3 q).sum := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [Nat.digits_add 3 (by decide) 0 q (by decide) (Or.inr hq0), List.sum_cons]
  · rw [Nat.digits_add 3 (by decide) d q hd (Or.inl hd0), List.sum_cons]

private lemma digits_three_sum_ternaryToNat {n : ℕ} (w : Fin n → Fin 3) :
    (Nat.digits 3 (ternaryToNat w)).sum = ∑ i : Fin n, (w i : ℕ) := by
  induction n with
  | zero => simp [ternaryToNat]
  | succ n ih =>
    rw [ternaryToNat_succ, digits_three_sum_add_mul _ _ (w 0).isLt, ih, Fin.sum_univ_succ]

private lemma ternaryToNat_inj {n : ℕ} : Function.Injective (@ternaryToNat n) := by
  induction n with
  | zero => intro w₁ w₂ _; ext i; exact Fin.elim0 i
  | succ n ih =>
    intro w₁ w₂ h
    rw [ternaryToNat_succ w₁, ternaryToNat_succ w₂] at h
    have h0 : (w₁ 0 : ℕ) = (w₂ 0 : ℕ) := by
      have h1 := (w₁ 0).isLt; have h2 := (w₂ 0).isLt; omega
    have hsucc := ih (by omega : ternaryToNat (fun x : Fin n ↦ w₁ x.succ) =
      ternaryToNat (fun x : Fin n ↦ w₂ x.succ))
    ext i; exact Fin.cases h0 (fun j ↦ congrArg (fun f : Fin n → Fin 3 ↦ (f j : ℕ)) hsucc) i

private lemma ternaryToNat_surj {n : ℕ} {m : ℕ} (hm : m < 3 ^ n) :
    ∃ w : Fin n → Fin 3, ternaryToNat w = m := by
  induction n generalizing m with
  | zero => exact ⟨Fin.elim0, by simp [ternaryToNat, show m = 0 by simpa using hm]⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (by rw [pow_succ'] at hm; omega : m / 3 < 3 ^ n)
    let d0 : Fin 3 := ⟨m % 3, Nat.mod_lt m (by decide)⟩
    refine ⟨Fin.cons (α := fun _ ↦ Fin 3) d0 v, ?_⟩
    unfold ternaryToNat
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one]
    have htail : ∑ x : Fin n,
        ((Fin.cons (α := fun _ ↦ Fin 3) d0 v x.succ : Fin 3) : ℕ) * 3 ^ (x.succ : ℕ) =
        3 * ternaryToNat v := by
      unfold ternaryToNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.cons_succ, Fin.val_succ, pow_succ']; ring
    rw [htail, hv]; change (d0 : ℕ) + 3 * (m / 3) = m
    have hd0 : (d0 : ℕ) = m % 3 := rfl
    rw [hd0]; omega

/-- Combinatorial interpretation in base `3`: `Nat.centralTrinomial n` counts integers
`m < 3 ^ n` whose base-`3` digit sum equals `n`. -/
theorem centralTrinomial_eq_card_digits_three (n : ℕ) :
    centralTrinomial n =
      ((Finset.range (3 ^ n)).filter fun m ↦ (Nat.digits 3 m).sum = n).card := by
  rw [centralTrinomial_eq_card_fin_three]
  refine Finset.card_bij (fun w _ ↦ ternaryToNat w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw ⊢
    exact ⟨ternaryToNat_lt w, by rw [digits_three_sum_ternaryToNat, hw]⟩
  · intro w₁ _ w₂ _ h; exact ternaryToNat_inj h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨w, rfl⟩ := ternaryToNat_surj hm.1
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← digits_three_sum_ternaryToNat]; exact hm.2

/-- Binomial-sum expansion of the central trinomial coefficient:
$C_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \binom{2k}{k}$. -/
theorem centralTrinomial_eq_sum_choose (n : ℕ) :
    centralTrinomial n =
      ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k := by
  rw [centralTrinomial_def]
  have hpoly : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((1 + Polynomial.X ^ 2 : Polynomial ℕ) ^ j * Polynomial.X ^ (n - j)) *
          Polynomial.C (n.choose j) := by
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
      (1 + Polynomial.X ^ 2) + Polynomial.X by ring, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hpoly, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (((1 + Polynomial.X ^ 2 : Polynomial ℕ) ^ j * Polynomial.X ^ (n - j)) *
        Polynomial.C (n.choose j)).coeff n =
        if Even j then n.choose j * j.choose (j / 2) else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    simp only [Nat.sub_le n j, ↓reduceIte, Nat.sub_sub_self hjn]
    have hexp : (1 + Polynomial.X ^ 2 : Polynomial ℕ) ^ j =
        ∑ r ∈ Finset.range (j + 1), Polynomial.C (j.choose r) * Polynomial.X ^ (2 * r) := by
      rw [add_comm (1 : Polynomial ℕ), add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, ← pow_mul, mul_comm]; simp
    rw [hexp, Polynomial.finsetSum_coeff]
    have hinner : ∑ r ∈ Finset.range (j + 1),
        (Polynomial.C (j.choose r) * Polynomial.X ^ (2 * r)).coeff j =
        if Even j then j.choose (j / 2) else 0 := by
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hev
      · obtain ⟨k, rfl⟩ := hev
        rw [Finset.sum_eq_single k]
        · simp [show 2 * k = k + k by omega, show (k + k) / 2 = k by omega]
        · intro r _ hr; simp [show ¬ k + k = 2 * r by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · exact Finset.sum_eq_zero fun r _ ↦ by
          simp [show ¬ j = 2 * r by rintro rfl; exact hev ⟨r, by omega⟩]
    rw [hinner]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j / 2)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ hdiv ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      obtain ⟨k₁, rfl⟩ := hj₁.2; obtain ⟨k₂, rfl⟩ := hj₂.2; omega)
    (fun k hk ↦ ⟨2 * k, by
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨by omega, ⟨k, by omega⟩⟩,
      by omega⟩)
    (fun j hj ↦ by
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2
      rw [show (k + k) / 2 = k by omega, show 2 * k = k + k by omega])

/-! ### Absolute-deviation sum recurrence -/

/-- The sum of absolute deviations of base-`3` digit sums from `n` over `{0, ..., 3 ^ n - 1}`:
$A_n = \sum_{m=0}^{3^n - 1} |n - s_3(m)|$. -/
def ternaryDeviationSum (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (3 ^ n), Int.natAbs ((n : ℤ) - ((Nat.digits 3 m).sum : ℤ))

/-- Definitional expansion of `Nat.ternaryDeviationSum`. -/
theorem ternaryDeviationSum_def (n : ℕ) :
    ternaryDeviationSum n =
      ∑ m ∈ Finset.range (3 ^ n), Int.natAbs ((n : ℤ) - ((Nat.digits 3 m).sum : ℤ)) :=
  rfl

@[simp, grind =]
theorem ternaryDeviationSum_zero : ternaryDeviationSum 0 = 0 := by simp [ternaryDeviationSum_def]

@[simp, grind =]
theorem ternaryDeviationSum_one : ternaryDeviationSum 1 = 2 := by
  rw [ternaryDeviationSum_def]; decide

@[simp, grind =]
theorem ternaryDeviationSum_two : ternaryDeviationSum 2 = 8 := by
  rw [ternaryDeviationSum_def]; decide

private lemma ternaryDeviationSum_eq_sum_fin_three (n : ℕ) :
    ternaryDeviationSum n =
      ∑ w : Fin n → Fin 3, Int.natAbs (∑ i : Fin n, ((1 : ℤ) - (w i : ℤ))) := by
  rw [ternaryDeviationSum_def]; symm
  refine Finset.sum_bij (fun w _ ↦ ternaryToNat w)
    (fun w _ ↦ Finset.mem_range.mpr (ternaryToNat_lt w))
    (fun _ _ _ _ h ↦ ternaryToNat_inj h)
    (fun m hm ↦ let ⟨w, hw⟩ := ternaryToNat_surj (Finset.mem_range.mp hm)
      ⟨w, Finset.mem_univ w, hw⟩)
    (fun w _ ↦ by
      rw [digits_three_sum_ternaryToNat]; congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sum])

/-- Recurrence for the ternary digit-sum absolute deviation:
$A_{n+1} = 3 A_n + 2 C_n$ for all $n \in \mathbb{N}$. -/
theorem ternaryDeviationSum_succ (n : ℕ) :
    ternaryDeviationSum (n + 1) = 3 * ternaryDeviationSum n + 2 * centralTrinomial n := by
  rw [ternaryDeviationSum_eq_sum_fin_three (n + 1), ternaryDeviationSum_eq_sum_fin_three n,
    centralTrinomial_eq_card_fin_three]
  let e : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n + 1) → Fin 3) :=
    Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin 3)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  have hinner : ∀ v : Fin n → Fin 3,
      ∑ d : Fin 3, Int.natAbs (∑ i : Fin (n + 1), ((1 : ℤ) - (e (d, v) i : ℤ))) =
        3 * Int.natAbs (∑ i : Fin n, ((1 : ℤ) - (v i : ℤ))) +
          if ∑ i : Fin n, (v i : ℕ) = n then 2 else 0 := fun v ↦ by
    have hsplit : ∀ d : Fin 3, ∑ i : Fin (n + 1), ((1 : ℤ) - (e (d, v) i : ℤ)) =
        (∑ i : Fin n, ((1 : ℤ) - (v i : ℤ))) + ((1 : ℤ) - (d : ℤ)) := fun d ↦ by
      rw [Fin.sum_univ_castSucc]; simp [e, Fin.snocEquiv]
    simp_rw [hsplit]; rw [Fin.sum_univ_three]
    set S : ℤ := ∑ i : Fin n, ((1 : ℤ) - (v i : ℤ))
    have hS0 : S = 0 ↔ ∑ i : Fin n, (v i : ℕ) = n := by
      have : S = (n : ℤ) - ((∑ i : Fin n, (v i : ℕ) : ℕ) : ℤ) := by
        dsimp only [S]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sum]
      rw [this]; omega
    have hstep : Int.natAbs (S + (1 - (0 : ℕ))) + Int.natAbs (S + (1 - (1 : ℕ))) +
        Int.natAbs (S + (1 - (2 : ℕ))) = 3 * Int.natAbs S + if S = 0 then 2 else 0 := by
      split_ifs <;> omega
    simpa [hS0] using hstep
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; simp [Finset.sum_ite, mul_comm]

/-- Normalized ternary absolute deviation as a partial sum of $C_j / 3^j$:
$A_n / 3^n = \frac{2}{3} \sum_{j=0}^{n-1} C_j / 3^j$. -/
theorem ternaryDeviationSum_div_three_pow (n : ℕ) :
    (ternaryDeviationSum n : ℝ) / (3 : ℝ) ^ n =
      (2 / 3 : ℝ) * ∑ j ∈ Finset.range n, (centralTrinomial j : ℝ) / (3 : ℝ) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ternaryDeviationSum_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_ofNat, pow_succ, Finset.sum_range_succ, mul_add, ← ih]
    have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h3]

/-! ### Nonnegative-prefix ternary walks and the reflection identity -/

/-- The number $P(k)$ of length-`k` ternary words `w : Fin k → Fin 3` whose partial sums of
`1 - w_i ∈ {-1, 0, 1}` remain nonnegative at every prefix. -/
def nonnegTernaryWalkCount (k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin k → Fin 3 ↦
    ∀ j : Fin k, 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), ((1 : ℤ) - (w i : ℤ))).card

/-- Definitional expansion of `Nat.nonnegTernaryWalkCount`. -/
theorem nonnegTernaryWalkCount_def (k : ℕ) :
    nonnegTernaryWalkCount k =
      (Finset.univ.filter fun w : Fin k → Fin 3 ↦
        ∀ j : Fin k, 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), ((1 : ℤ) - (w i : ℤ))).card :=
  rfl

@[simp, grind =]
theorem nonnegTernaryWalkCount_zero : nonnegTernaryWalkCount 0 = 1 := by
  simp [nonnegTernaryWalkCount_def]

@[simp, grind =]
theorem nonnegTernaryWalkCount_one : nonnegTernaryWalkCount 1 = 2 := by
  rw [nonnegTernaryWalkCount_def]; decide

@[simp, grind =]
theorem nonnegTernaryWalkCount_two : nonnegTernaryWalkCount 2 = 5 := by
  rw [nonnegTernaryWalkCount_def]; decide

private def flipLetter (d : Fin 3) : Fin 3 := ⟨2 - (d : ℕ), by omega⟩

private lemma flipLetter_involutive (d : Fin 3) : flipLetter (flipLetter d) = d := by
  ext; simp only [flipLetter]; omega

private lemma one_sub_flipLetter (d : Fin 3) :
    (1 : ℤ) - (flipLetter d : ℤ) = -((1 : ℤ) - (d : ℤ)) := by
  simp only [flipLetter]; have hd : (d : ℕ) < 3 := d.isLt; omega

private def walkPref {k : ℕ} (w : Fin k → Fin 3) (j : Fin k) : ℤ :=
  ∑ i ∈ Finset.univ.filter (· ≤ j), ((1 : ℤ) - (w i : ℤ))

private def walkTot {k : ℕ} (w : Fin k → Fin 3) : ℤ :=
  ∑ i : Fin k, ((1 : ℤ) - (w i : ℤ))

private lemma walkTot_flip {k : ℕ} (w : Fin k → Fin 3) :
    walkTot (fun i ↦ flipLetter (w i)) = -walkTot w := by
  simp only [walkTot, one_sub_flipLetter, Finset.sum_neg_distrib]

private lemma walkTot_eq {k : ℕ} (w : Fin k → Fin 3) :
    walkTot w = (k : ℤ) - ((∑ i : Fin k, (w i : ℕ) : ℕ) : ℤ) := by
  simp only [walkTot, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]

private lemma walkTot_eq_zero_iff {k : ℕ} (w : Fin k → Fin 3) :
    walkTot w = 0 ↔ ∑ i : Fin k, (w i : ℕ) = k := by rw [walkTot_eq]; omega

private lemma walkTot_eq_neg_one_iff {k : ℕ} (w : Fin k → Fin 3) :
    walkTot w = -1 ↔ ∑ i : Fin k, (w i : ℕ) = k + 1 := by rw [walkTot_eq]; omega

private lemma centralTrinomial_succ_eq_add_two_mul (k : ℕ) :
    centralTrinomial (k + 1) =
      centralTrinomial k +
        2 * (Finset.univ.filter fun w : Fin k → Fin 3 ↦ walkTot w = -1).card := by
  rw [centralTrinomial_def, pow_succ, coeff_mul_one_add_X_add_X_sq]
  simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
    coeff_one_add_X_add_X_sq_pow k (k + 1), ← centralTrinomial_def]
  have hcard_neg :
      (Finset.univ.filter fun w : Fin k → Fin 3 ↦ ∑ i : Fin k, (w i : ℕ) = k + 1).card =
        (Finset.univ.filter fun w : Fin k → Fin 3 ↦ walkTot w = -1).card := by
    congr 1; ext w; simp [walkTot_eq_neg_one_iff]
  rw [hcard_neg]
  by_cases hk : 2 ≤ k + 1
  · simp only [hk, ↓reduceIte, coeff_one_add_X_add_X_sq_pow]
    have hsymm :
        (Finset.univ.filter fun w : Fin k → Fin 3 ↦ ∑ i : Fin k, (w i : ℕ) = k + 1 - 2).card =
          (Finset.univ.filter fun w : Fin k → Fin 3 ↦ walkTot w = -1).card := by
      refine Finset.card_bij (fun w _ i ↦ flipLetter (w i))
        (fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [walkTot_flip, walkTot_eq w]; omega)
        (fun w₁ _ w₂ _ h ↦ funext fun i ↦ by
          simpa [flipLetter_involutive] using congrArg flipLetter (congrFun h i))
        (fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨fun i ↦ flipLetter (v i), ?_, funext fun i ↦ flipLetter_involutive _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have htot : walkTot (fun i ↦ flipLetter (v i)) = 1 := by rw [walkTot_flip, hv]; norm_num
          rw [walkTot_eq] at htot; omega)
    rw [hsymm]; omega
  · have hk0 : k = 0 := by omega
    subst hk0; simp [walkTot]

/-- Central trinomial coefficients are nondecreasing: $C_n \le C_{n+1}$ for every
$n \in \mathbb{N}$. -/
theorem centralTrinomial_le_succ (n : ℕ) : centralTrinomial n ≤ centralTrinomial (n + 1) := by
  rw [centralTrinomial_succ_eq_add_two_mul]; omega

/-- Central trinomial coefficients are strictly increasing for $n \ge 1$:
$C_n < C_{n+1}$. -/
theorem centralTrinomial_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    centralTrinomial n < centralTrinomial (n + 1) := by
  rw [centralTrinomial_succ_eq_add_two_mul]
  have hpos : 0 < (Finset.univ.filter fun w : Fin n → Fin 3 ↦ walkTot w = -1).card := by
    rw [Finset.card_pos]
    let w : Fin n → Fin 3 := fun i ↦ if i.val = 0 then 2 else 1
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [walkTot_eq_neg_one_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have hsum : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (w i : ℕ) = n - 1 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun i hi ↦ by
          simp [w, show i.val ≠ 0 from fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsum]; simp only [w, ↓reduceIte, Fin.val_two]; omega
  omega

private lemma walkPref_min_eq_neg_one {k : ℕ} {w : Fin k → Fin 3}
    (hne : (Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).Nonempty) :
    walkPref w ((Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).min' hne) = -1 := by
  set S := Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0
  set j₀ := S.min' hne
  have hj₀_neg : walkPref w j₀ < 0 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  by_cases h0 : j₀.val = 0
  · have hfilt : Finset.univ.filter (· ≤ j₀) = {j₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; omega
    have hval : walkPref w j₀ = (1 : ℤ) - (w j₀ : ℤ) := by simp [walkPref, hfilt]
    have hlt := (w j₀).isLt; omega
  · let j₁ : Fin k := ⟨j₀.val - 1, by omega⟩
    have hj₁_lt : j₁ < j₀ := by simp [Fin.lt_def, j₁]; omega
    have hj₁_nn : 0 ≤ walkPref w j₁ := by
      have : ¬ walkPref w j₁ < 0 := fun h ↦
        not_le_of_gt hj₁_lt (Finset.min'_le S j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      omega
    have hsplit : Finset.univ.filter (· ≤ j₀) = insert j₀ (Finset.univ.filter (· ≤ j₁)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, j₁]; omega
    have hj₀_not_mem : j₀ ∉ Finset.univ.filter (· ≤ j₁) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j₁]; omega
    have hstep : walkPref w j₀ = walkPref w j₁ + ((1 : ℤ) - (w j₀ : ℤ)) := by
      unfold walkPref; rw [hsplit, Finset.sum_insert hj₀_not_mem, add_comm]
    have hlt := (w j₀).isLt; omega

private lemma walkPref_last_eq_walkTot {k : ℕ} {w : Fin k → Fin 3} (hk : 0 < k) :
    walkPref w ⟨k - 1, by omega⟩ = walkTot w := by
  unfold walkPref walkTot
  rw [show Finset.univ.filter (· ≤ (⟨k - 1, by omega⟩ : Fin k)) = Finset.univ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
    exact Nat.le_pred_of_lt i.isLt]

private def reflectWord {k : ℕ} (w : Fin k → Fin 3) (j₀ : Fin k) : Fin k → Fin 3 :=
  fun i ↦ if i ≤ j₀ then w i else flipLetter (w i)

private lemma reflectWord_involutive {k : ℕ} (w : Fin k → Fin 3) (j₀ : Fin k) :
    reflectWord (reflectWord w j₀) j₀ = w := by
  ext i; by_cases h : i ≤ j₀ <;> simp [reflectWord, h, flipLetter_involutive]

private lemma walkPref_reflectWord_of_le {k : ℕ} (w : Fin k → Fin 3) {j₀ j : Fin k} (hj : j ≤ j₀) :
    walkPref (reflectWord w j₀) j = walkPref w j :=
  Finset.sum_congr rfl fun i hi ↦ by simp [reflectWord, (Finset.mem_filter.mp hi).2.trans hj]

private lemma walkTot_reflectWord {k : ℕ} (w : Fin k → Fin 3) (j₀ : Fin k) :
    walkTot (reflectWord w j₀) = 2 * walkPref w j₀ - walkTot w := by
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ j₀)
    (fun i ↦ (1 : ℤ) - (reflectWord w j₀ i : ℤ))).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ j₀)
    (fun i ↦ (1 : ℤ) - (w i : ℤ))).symm
  have hleft : ∑ i ∈ Finset.univ.filter (· ≤ j₀), ((1 : ℤ) - (reflectWord w j₀ i : ℤ)) =
      walkPref w j₀ :=
    Finset.sum_congr rfl fun i hi ↦ by simp [reflectWord, (Finset.mem_filter.mp hi).2]
  have hright : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ≤ j₀), ((1 : ℤ) - (reflectWord w j₀ i : ℤ)) =
      -(∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ≤ j₀), ((1 : ℤ) - (w i : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [reflectWord, (Finset.mem_filter.mp hi).2, one_sub_flipLetter]
  unfold walkTot walkPref at *; linarith

/-- **Reflection-principle identity for nonnegative-prefix ternary walks.**
For every $k \in \mathbb{N}$, $2 P(k) = C_k + C_{k+1}$. -/
theorem two_mul_nonnegTernaryWalkCount (k : ℕ) :
    2 * nonnegTernaryWalkCount k = centralTrinomial k + centralTrinomial (k + 1) := by
  let Bad : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ ∃ j : Fin k, walkPref w j < 0
  let Good : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ ∀ j : Fin k, 0 ≤ walkPref w j
  have hgood_bad : Good.card + Bad.card = 3 ^ k := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Fin 3))) (fun w ↦ ∀ j : Fin k, 0 ≤ walkPref w j)
    have hbad : Bad = Finset.univ.filter (fun w ↦ ¬ ∀ j : Fin k, 0 ≤ walkPref w j) := by
      ext w; simp [Bad]
    rw [← hbad] at hpart; simpa [Good] using hpart
  let Neg : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ walkTot w < 0
  let Pos : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ 0 < walkTot w
  let Zero : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ walkTot w = 0
  have hzero_eq : Zero.card = centralTrinomial k := by
    rw [centralTrinomial_eq_card_fin_three]; congr 1; ext w; simp [Zero, walkTot_eq_zero_iff]
  have hneg_pos : Neg.card = Pos.card := by
    refine Finset.card_bij (fun w _ i ↦ flipLetter (w i))
      (fun w hw ↦ by
        simp only [Neg, Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [walkTot_flip]; omega)
      (fun w₁ _ w₂ _ h ↦ funext fun i ↦ by
        have := congrArg flipLetter (congrFun h i)
        simpa [flipLetter_involutive] using this)
      (fun v hv ↦ by
        simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨fun i ↦ flipLetter (v i), ?_, funext fun i ↦ flipLetter_involutive _⟩
        simp only [Neg, Finset.mem_filter, Finset.mem_univ, true_and]; rw [walkTot_flip]; omega)
  have htot_split : 2 * Neg.card + centralTrinomial k = 3 ^ k := by
    have hdisj1 : Disjoint Neg Zero := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [Neg, Zero, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (Neg ∪ Zero) Pos := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [Neg, Zero, Pos, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have hunion : (Neg ∪ Zero) ∪ Pos = Finset.univ := by
      ext w; simp only [Neg, Zero, Pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have hcard : ((Neg ∪ Zero) ∪ Pos).card = 3 ^ k := by rw [hunion]; simp
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hzero_eq, ← hneg_pos] at hcard; omega
  have hneg_sub_bad : ∀ w ∈ Neg, w ∈ Bad := fun w hw ↦ by
    simp only [Neg, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hk : 0 < k := by
      by_contra h; have hk0 : k = 0 := by omega
      subst hk0; simp [walkTot] at hw
    exact ⟨⟨k - 1, by omega⟩, by rwa [walkPref_last_eq_walkTot hk]⟩
  let BadNonneg : Finset (Fin k → Fin 3) := Bad.filter fun w ↦ 0 ≤ walkTot w
  let LeNegTwo : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ walkTot w ≤ -2
  let EqNegOne : Finset (Fin k → Fin 3) := Finset.univ.filter fun w ↦ walkTot w = -1
  have hbad_split : Bad.card = Neg.card + BadNonneg.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Bad) (fun w ↦ 0 ≤ walkTot w)
    have hneg_eq : Bad.filter (fun w ↦ ¬ 0 ≤ walkTot w) = Neg := by
      ext w; simp only [Neg, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by omega, fun h ↦
        ⟨hneg_sub_bad w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), by omega⟩⟩
    rw [hneg_eq] at hpart; dsimp only [BadNonneg]; omega
  have hneg_decomp : Neg.card = LeNegTwo.card + EqNegOne.card := by
    have hdisj : Disjoint LeNegTwo EqNegOne := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [LeNegTwo, EqNegOne, Finset.mem_filter] at h1 h2; omega
    have hunion : LeNegTwo ∪ EqNegOne = Neg := by
      ext w; simp only [LeNegTwo, EqNegOne, Neg, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hrefl_min : ∀ (w : Fin k → Fin 3)
      (hw : (Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).Nonempty),
      let j₀ := (Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).min' hw
      ∃ hw' : (Finset.univ.filter fun j : Fin k ↦ walkPref (reflectWord w j₀) j < 0).Nonempty,
        (Finset.univ.filter fun j : Fin k ↦ walkPref (reflectWord w j₀) j < 0).min' hw' = j₀ := by
    intro w hw
    set S := Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0
    set j₀ := S.min' hw
    set S' := Finset.univ.filter fun j : Fin k ↦ walkPref (reflectWord w j₀) j < 0
    have hj₀_in : j₀ ∈ S' := by
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [walkPref_reflectWord_of_le w le_rfl]
      exact (Finset.mem_filter.mp (Finset.min'_mem S hw)).2
    refine ⟨⟨j₀, hj₀_in⟩, le_antisymm (Finset.min'_le S' j₀ hj₀_in) ?_⟩
    set j₁ := S'.min' ⟨j₀, hj₀_in⟩
    have hj₁_neg : walkPref w j₁ < 0 := by
      rw [← walkPref_reflectWord_of_le w (Finset.min'_le S' j₀ hj₀_in)]
      exact (Finset.mem_filter.mp (Finset.min'_mem S' ⟨j₀, hj₀_in⟩)).2
    exact Finset.min'_le S j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_neg⟩)
  have hne_of_bad : ∀ {w : Fin k → Fin 3}, w ∈ Bad →
      (Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).Nonempty := fun hw ↦
    let ⟨j, hj⟩ := (Finset.mem_filter.mp hw).2; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hbad_nonneg_eq : BadNonneg.card = LeNegTwo.card := by
    refine Finset.card_bij
      (fun w hw ↦ reflectWord w
        ((Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).min'
          (hne_of_bad (Finset.mem_filter.mp hw).1)))
      (fun w hw ↦ by
        simp only [LeNegTwo, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := (Finset.mem_filter.mp hw).1; have h2 := (Finset.mem_filter.mp hw).2
        rw [walkTot_reflectWord, walkPref_min_eq_neg_one (hne_of_bad h1)]; omega)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        have hne₁ := hne_of_bad (Finset.mem_filter.mp hw₁).1
        have hne₂ := hne_of_bad (Finset.mem_filter.mp hw₂).1
        obtain ⟨_, hmin₁⟩ := hrefl_min w₁ hne₁; obtain ⟨_, hmin₂⟩ := hrefl_min w₂ hne₂
        have hj_eq : (Finset.univ.filter fun j : Fin k ↦ walkPref w₁ j < 0).min' hne₁ =
            (Finset.univ.filter fun j : Fin k ↦ walkPref w₂ j < 0).min' hne₂ := by
          rw [← hmin₁, ← hmin₂]; congr 1; ext j; simp [h]
        have h' := congrArg (fun u ↦ reflectWord u
          ((Finset.univ.filter fun j : Fin k ↦ walkPref w₁ j < 0).min' hne₁)) h
        simpa [hj_eq, reflectWord_involutive] using h')
      (fun v hv ↦ by
        have hv_le : walkTot v ≤ -2 := (Finset.mem_filter.mp hv).2
        have hne := hne_of_bad
          (hneg_sub_bad v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
        set j₀ := (Finset.univ.filter fun j : Fin k ↦ walkPref v j < 0).min' hne
        obtain ⟨hne', hmin'⟩ := hrefl_min v hne
        let w := reflectWord v j₀
        have hw_bad : w ∈ Bad := by
          obtain ⟨j, hj⟩ := hne'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, (Finset.mem_filter.mp hj).2⟩⟩
        have hw_nn : 0 ≤ walkTot w := by
          dsimp only [w]; rw [walkTot_reflectWord, walkPref_min_eq_neg_one hne]; omega
        refine ⟨w, Finset.mem_filter.mpr ⟨hw_bad, hw_nn⟩, ?_⟩
        rw [show (Finset.univ.filter fun j : Fin k ↦ walkPref w j < 0).min' (hne_of_bad hw_bad) =
          j₀ from hmin']; exact reflectWord_involutive v j₀)
  have hsucc := centralTrinomial_succ_eq_add_two_mul k
  change centralTrinomial (k + 1) = centralTrinomial k + 2 * EqNegOne.card at hsucc
  have hgood_eq : Good.card = nonnegTernaryWalkCount k := rfl
  omega

/-- For every $k \in \mathbb{N}$, `Nat.nonnegTernaryWalkCount k` is strictly positive. -/
theorem nonnegTernaryWalkCount_pos (k : ℕ) : 0 < nonnegTernaryWalkCount k := by
  have h := two_mul_nonnegTernaryWalkCount k; have h1 := centralTrinomial_pos k; omega

/-- `Nat.nonnegTernaryWalkCount` is strictly increasing on all of $\mathbb{N}$. -/
theorem strictMono_nonnegTernaryWalkCount : StrictMono nonnegTernaryWalkCount := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := two_mul_nonnegTernaryWalkCount k
  have h2 := two_mul_nonnegTernaryWalkCount (k + 1)
  have hle := centralTrinomial_le_succ k
  have hlt := centralTrinomial_lt_succ (n := k + 1) (by omega)
  omega

/-! ### Trigonometric integral representation and Gaussian asymptotic -/

private lemma integral_exp_int_mul_I (m : ℤ) :
    (∫ θ in -Real.pi..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp [two_mul]
  · have hm_ne : ((m : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (m : ℂ) * (x : ℂ) * Complex.I)
          ((m : ℂ) * Complex.I) θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
      convert hlin.cexp.div_const ((m : ℂ) * Complex.I) using 1; field_simp [hm_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F]
    have hpi : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show (m : ℂ) * (Real.pi : ℂ) * Complex.I =
        (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hpi, sub_self]

/-- Fourier--trigonometric integral representation of the normalized central trinomial coefficient:
$C_n / 3^n = \frac{1}{2\pi} \int_{-\pi}^{\pi} \left(\frac{1 + 2 \cos \theta}{3}\right)^n d\theta$.
-/
theorem centralTrinomial_div_three_pow_eq_integral (n : ℕ) :
    (centralTrinomial n : ℝ) / (3 : ℝ) ^ n =
      (1 / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, ((1 + 2 * Real.cos θ) / 3) ^ n := by
  let P : Polynomial ℕ := (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n
  have hdeg : P.natDegree ≤ 2 * n := by
    calc
      P.natDegree ≤ n * (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ n * 2 := Nat.mul_le_mul_left n (by compute_degree!)
      _ = 2 * n := mul_comm n 2
  have hpt : ∀ θ : ℝ,
      (((1 + 2 * Real.cos θ : ℝ) : ℂ) ^ n) =
        ∑ k ∈ Finset.range (2 * n + 1),
          (P.coeff k : ℂ) * Complex.exp ((((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hcos : ((1 + 2 * Real.cos θ : ℝ) : ℂ) = z⁻¹ * (1 + z + z ^ 2) := by
      have h2cos : (2 * Complex.cos (θ : ℂ)) = z + z⁻¹ := by
        rw [Complex.cos]; simp only [z, ← Complex.exp_neg]; ring_nf
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_cos, h2cos]; field_simp [hz_ne]; ring
    rw [hcos, mul_pow]
    have heval : (1 + z + z ^ 2) ^ n =
        ∑ k ∈ Finset.range (2 * n + 1), (P.coeff k : ℂ) * z ^ k := by
      rw [show (1 + z + z ^ 2) ^ n = Polynomial.eval₂ (Nat.castRingHom ℂ) z P by
          simp [P, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
            Polynomial.eval₂_X],
        Polynomial.eval₂_eq_sum_range' (Nat.castRingHom ℂ)
          (lt_of_le_of_lt hdeg (Nat.lt_succ_self _))]
      simp
    rw [heval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzpow : z⁻¹ ^ n * z ^ k =
        Complex.exp ((((k : ℤ) - (n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
      simp only [z, ← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← mul_assoc, mul_comm (z⁻¹ ^ n), mul_assoc, hzpow]
  have hint_c : (∫ θ in -Real.pi..Real.pi, (((1 + 2 * Real.cos θ : ℝ) : ℂ) ^ n)) =
      (centralTrinomial n : ℂ) * (2 * Real.pi : ℂ) := by
    simp_rw [hpt]; rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single n]
      · rw [intervalIntegral.integral_const_mul, show (∫ θ in -Real.pi..Real.pi,
          Complex.exp ((((n : ℤ) : ℂ) - (n : ℤ)) * (θ : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) by
            simpa using integral_exp_int_mul_I 0]
        simp [centralTrinomial_def, P]
      · intro k _ hkn
        rw [intervalIntegral.integral_const_mul]
        have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
        have hi := integral_exp_int_mul_I ((k : ℤ) - (n : ℤ))
        simp only [hne, ↓reduceIte] at hi; push_cast at hi ⊢; rw [hi, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_r : (∫ θ in -Real.pi..Real.pi, (1 + 2 * Real.cos θ) ^ n) =
      (centralTrinomial n : ℝ) * (2 * Real.pi) := by
    have hre := congrArg Complex.re hint_c
    have hof : (∫ θ in -Real.pi..Real.pi, (((1 + 2 * Real.cos θ : ℝ) ^ n : ℝ) : ℂ)) =
        ((∫ θ in -Real.pi..Real.pi, (1 + 2 * Real.cos θ) ^ n : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    push_cast at hre hof; rw [hof] at hre; simpa using hre
  rw [show (∫ θ in -Real.pi..Real.pi, ((1 + 2 * Real.cos θ) / 3) ^ n) =
    (∫ θ in -Real.pi..Real.pi, (1 + 2 * Real.cos θ) ^ n) / (3 : ℝ) ^ n by
      simp_rw [div_pow, div_eq_inv_mul, intervalIntegral.integral_const_mul], hint_r]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpi, h3]

private noncomputable def trigKernel (θ : ℝ) : ℝ := (1 + 2 * Real.cos θ) / 3

private lemma trigKernel_eq_one_sub_sin_sq (θ : ℝ) :
    trigKernel θ = 1 - (4 / 3 : ℝ) * Real.sin (θ / 2) ^ 2 := by
  unfold trigKernel
  have h := Real.cos_two_mul' (θ / 2); have hsq := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  rw [show Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 by linarith]; ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma trigKernel_nonneg_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 2 * Real.pi / 3) :
    0 ≤ trigKernel θ := by
  unfold trigKernel
  have hcos : -(1 / 2 : ℝ) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ, ← cos_two_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, hθ.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ
  linarith

private lemma trigKernel_le_exp_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 2 * Real.pi / 3) :
    trigKernel θ ≤ Real.exp (-(4 / (3 * Real.pi ^ 2)) * θ ^ 2) := by
  rw [trigKernel_eq_one_sub_sin_sq]
  have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin (abs_nonneg (θ / 2)) hhalf_le
  have hsin_abs : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hhalf_le.trans (by linarith [Real.pi_pos]))]
    have h1 : (2 / Real.pi) * |θ / 2| = |θ| / Real.pi := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    linarith
  have hsq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    simpa [div_pow, sq_abs] using
      pow_le_pow_left₀ (div_nonneg (abs_nonneg θ) Real.pi_pos.le) hsin_abs 2
  have hlin : 1 - (4 / 3 : ℝ) * Real.sin (θ / 2) ^ 2 ≤
      1 - (4 / (3 * Real.pi ^ 2)) * θ ^ 2 := by
    linarith [show (4 / (3 * Real.pi ^ 2)) * θ ^ 2 = (4 / 3 : ℝ) * (θ ^ 2 / Real.pi ^ 2) by ring]
  exact hlin.trans (by linarith [Real.add_one_le_exp (-(4 / (3 * Real.pi ^ 2)) * θ ^ 2)])

private lemma abs_trigKernel_le_third {θ : ℝ} (h1 : 2 * Real.pi / 3 ≤ |θ|) (h2 : |θ| ≤ Real.pi) :
    |trigKernel θ| ≤ 1 / 3 := by
  unfold trigKernel
  have hcos_le : Real.cos θ ≤ -(1 / 2 : ℝ) := by
    rw [← Real.cos_abs θ, ← cos_two_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨abs_nonneg θ, h2⟩ h1
  rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos θ]

private lemma tendsto_trigKernel_pow_gaussian (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ trigKernel (t / Real.sqrt (n : ℝ)) ^ n)
      Filter.atTop (𝓝 (Real.exp (-(1 / 3 : ℝ) * t ^ 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num [trigKernel]
  · have hsqrt_top : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    let u : ℕ → ℝ := fun n ↦ t / (2 * Real.sqrt (n : ℝ))
    have hu_zero : Filter.Tendsto u Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hu_ne : ∀ᶠ n : ℕ in Filter.atTop, u n ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      dsimp only [u]; exact div_ne_zero ht (by positivity)
    have hsin_slope : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ x⁻¹ • (Real.sin x - Real.sin 0)) (𝓝[≠] 0) (𝓝 1) := by
        simpa using (Real.hasDerivAt_sin 0).tendsto_slope_zero
      exact h0.congr fun x ↦ by simp [div_eq_inv_mul]
    have hsin_ratio : Filter.Tendsto (fun n ↦ Real.sin (u n) / u n) Filter.atTop (𝓝 1) :=
      hsin_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_zero, hu_ne⟩)
    let v : ℕ → ℝ := fun n ↦ -(4 / 3 : ℝ) * Real.sin (u n) ^ 2
    have hv_zero : Filter.Tendsto v Filter.atTop (𝓝 0) := by
      have hcomp : Filter.Tendsto (Real.sin ∘ u) Filter.atTop (𝓝 (Real.sin 0)) :=
        (Real.continuous_sin.tendsto 0).comp hu_zero
      rw [Real.sin_zero] at hcomp
      simpa [v] using (hcomp.pow 2).const_mul (-(4 / 3 : ℝ))
    have hv_ne : ∀ᶠ n : ℕ in Filter.atTop, v n ≠ 0 := by
      have hu_lt : ∀ᶠ n : ℕ in Filter.atTop, |u n| < Real.pi :=
        (hu_zero.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)).mono
          fun _ hn ↦ abs_lt.mpr hn
      filter_upwards [hu_ne, hu_lt] with n hne hlt
      dsimp only [v]
      have hsin_ne : Real.sin (u n) ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hpos' := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
            (by rwa [abs_of_neg hneg] at hlt)
          rw [Real.sin_neg] at hpos'; linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by rwa [abs_of_pos hpos] at hlt)).ne'
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin_ne)
    have hlog_ratio : Filter.Tendsto (fun n ↦ Real.log (1 + v n) / v n) Filter.atTop (𝓝 1) := by
      have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
      have hslope : Filter.Tendsto (fun x : ℝ ↦ x⁻¹ • (Real.log (1 + x) - Real.log (1 + 0)))
          (𝓝[≠] 0) (𝓝 1) := by simpa using hderiv.tendsto_slope_zero
      have hlog_s : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) :=
        hslope.congr fun x ↦ by simp [div_eq_inv_mul]
      exact hlog_s.comp (tendsto_nhdsWithin_iff.mpr ⟨hv_zero, hv_ne⟩)
    have hexp_arg : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + v n))
        Filter.atTop (𝓝 (-(1 / 3 : ℝ) * t ^ 2)) := by
      have hprod : Filter.Tendsto
          (fun n : ℕ ↦ (Real.log (1 + v n) / v n) * (-(4 / 3 : ℝ)) *
            (Real.sin (u n) / u n) ^ 2 * (t ^ 2 / 4))
          Filter.atTop (𝓝 (1 * (-(4 / 3 : ℝ)) * 1 ^ 2 * (t ^ 2 / 4))) :=
        (((hlog_ratio.mul_const (-(4 / 3 : ℝ))).mul (hsin_ratio.pow 2)).mul_const (t ^ 2 / 4))
      rw [show 1 * (-(4 / 3 : ℝ)) * (1 : ℝ) ^ 2 * (t ^ 2 / 4) = -(1 / 3 : ℝ) * t ^ 2 by ring]
        at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hu_ne, hv_ne] with n hn hun hvn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hnu : (n : ℝ) * u n ^ 2 = t ^ 2 / 4 := by
        dsimp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']; ring
      have hv_eq : v n = -(4 / 3 : ℝ) * (Real.sin (u n) / u n) ^ 2 * u n ^ 2 := by
        dsimp only [v]; field_simp [hun]
      calc
        (Real.log (1 + v n) / v n) * (-(4 / 3 : ℝ)) * (Real.sin (u n) / u n) ^ 2 * (t ^ 2 / 4)
            = (Real.log (1 + v n) / v n) * (-(4 / 3 : ℝ) * (Real.sin (u n) / u n) ^ 2 *
                ((n : ℝ) * u n ^ 2)) := by rw [hnu]; ring
        _ = (Real.log (1 + v n) / v n) * ((n : ℝ) * v n) := by rw [hv_eq]; ring
        _ = (n : ℝ) * Real.log (1 + v n) := by field_simp [hvn]
    refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
    filter_upwards [hv_zero.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hvn
    have htrig : trigKernel (t / Real.sqrt (n : ℝ)) = 1 + v n := by
      rw [trigKernel_eq_one_sub_sin_sq]; dsimp only [v, u]
      rw [show t / Real.sqrt (n : ℝ) / 2 = t / (2 * Real.sqrt (n : ℝ)) by ring]; ring
    rw [htrig]; change Real.exp ((n : ℝ) * Real.log (1 + v n)) = (1 + v n) ^ n
    rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) n)]

private lemma tendsto_sqrt_mul_integral_main :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ∫ θ in -(2 * Real.pi / 3)..(2 * Real.pi / 3),
        trigKernel θ ^ n)
      Filter.atTop (𝓝 (Real.sqrt (3 * Real.pi))) := by
  let a : ℕ → ℝ := fun n ↦ (2 * Real.pi / 3) * Real.sqrt (n : ℝ)
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (Set.Ioc (-a n) (a n)).indicator (fun x ↦ trigKernel (x / Real.sqrt (n : ℝ)) ^ n) t
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-(4 / (3 * Real.pi ^ 2)) * t ^ 2)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hcont : Continuous (fun x : ℝ ↦ trigKernel (x / Real.sqrt (n : ℝ)) ^ n) := by
      unfold trigKernel; fun_prop
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
  have hint_bound : Integrable bound volume := integrable_exp_neg_mul_sq (by positivity)
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := fun n ↦
    Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Ioc (-a n) (a n)
      · rw [show F n t = trigKernel (t / Real.sqrt (n : ℝ)) ^ n by simp [F, ht]]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [a] at ht
        · have hs_pos : 0 < Real.sqrt (n : ℝ) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          have habs : |t / Real.sqrt (n : ℝ)| ≤ 2 * Real.pi / 3 := by
            rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos, abs_le]; exact ⟨ht.1.le, ht.2⟩
          have hnn : 0 ≤ trigKernel (t / Real.sqrt (n : ℝ)) := trigKernel_nonneg_of_abs_le habs
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn n)]
          calc
            trigKernel (t / Real.sqrt (n : ℝ)) ^ n
                ≤ Real.exp (-(4 / (3 * Real.pi ^ 2)) * (t / Real.sqrt (n : ℝ)) ^ 2) ^ n :=
                  pow_le_pow_left₀ hnn (trigKernel_le_exp_of_abs_le habs) n
            _ = bound t := by
                  rw [← Real.exp_natCast_mul]; dsimp only [bound]; congr 1
                  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp [hn_ne]
      · simp only [F, Set.indicator_of_notMem ht, norm_zero]; exact (Real.exp_pos _).le
  have hlim : ∀ᵐ t ∂volume,
      Filter.Tendsto (fun n ↦ F n t) Filter.atTop (𝓝 (Real.exp (-(1 / 3 : ℝ) * t ^ 2))) :=
    Filter.Eventually.of_forall fun t ↦ by
      have ha_top : Filter.Tendsto a Filter.atTop Filter.atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity : 0 < 2 * Real.pi / 3)
      refine (tendsto_trigKernel_pow_gaussian t).congr' ?_
      filter_upwards [ha_top.eventually_gt_atTop |t|] with n hn
      have h1 := abs_lt.mp hn; simp [F, Set.mem_Ioc, h1.1, h1.2.le]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas hint_bound
    hbound hlim
  have hgauss : (∫ t : ℝ, Real.exp (-(1 / 3 : ℝ) * t ^ 2)) = Real.sqrt (3 * Real.pi) := by
    have hg := integral_gaussian (1 / 3 : ℝ)
    rw [show Real.pi / (1 / 3 : ℝ) = 3 * Real.pi by ring] at hg; simpa [div_eq_mul_inv] using hg
  rw [hgauss] at hdct
  refine hdct.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have ha_nonneg : 0 ≤ a n := by dsimp only [a]; positivity
  have hind : (∫ t : ℝ, F n t) =
      ∫ t in (-a n)..(a n), trigKernel (t / Real.sqrt (n : ℝ)) ^ n := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    simpa [F] using MeasureTheory.integral_indicator measurableSet_Ioc
  rw [hind, intervalIntegral.integral_comp_div hs_pos.ne' (f := fun θ : ℝ ↦ trigKernel θ ^ n),
    show -a n / Real.sqrt (n : ℝ) = -(2 * Real.pi / 3) by dsimp only [a]; field_simp [hs_pos.ne'],
    show a n / Real.sqrt (n : ℝ) = 2 * Real.pi / 3 by dsimp only [a]; field_simp [hs_pos.ne'],
    smul_eq_mul]

/-- **Gaussian asymptotic of central trinomial coefficients.**
As $n \to \infty$, $\sqrt{n}\, C_n / 3^n \to \sqrt{3} / (2 \sqrt{\pi})$. -/
theorem tendsto_sqrt_mul_centralTrinomial_div_three_pow :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ((centralTrinomial n : ℝ) / (3 : ℝ) ^ n))
      Filter.atTop (𝓝 (Real.sqrt 3 / (2 * Real.sqrt Real.pi))) := by
  have hsplit : ∀ n : ℕ,
      (∫ θ in -Real.pi..Real.pi, trigKernel θ ^ n) =
        (∫ θ in -Real.pi..-(2 * Real.pi / 3), trigKernel θ ^ n) +
          (∫ θ in -(2 * Real.pi / 3)..(2 * Real.pi / 3), trigKernel θ ^ n) +
          (∫ θ in (2 * Real.pi / 3)..Real.pi, trigKernel θ ^ n) := fun n ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ trigKernel θ ^ n) := by unfold trigKernel; fun_prop
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-(2 * Real.pi / 3)) (μ := volume))
      (hcont.intervalIntegrable (-(2 * Real.pi / 3)) (2 * Real.pi / 3) (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (2 * Real.pi / 3) (μ := volume))
      (hcont.intervalIntegrable (2 * Real.pi / 3) Real.pi (μ := volume))
    linarith
  have hsqrt_pow_zero : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (1 / 3 : ℝ) ^ n)
      Filter.atTop (𝓝 0) := by
    have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (3 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlin
    have hs : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg n) hsq
    calc
      Real.sqrt (n : ℝ) * (1 / 3 : ℝ) ^ n ≤ (n : ℝ) * (1 / 3 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (n : ℝ) / (3 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
  have htail_tendsto : ∀ {a b : ℝ}, a ≤ b → |b - a| = Real.pi / 3 →
      (∀ θ ∈ Set.uIoc a b, 2 * Real.pi / 3 ≤ |θ| ∧ |θ| ≤ Real.pi) →
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ∫ θ in a..b, trigKernel θ ^ n)
        Filter.atTop (𝓝 0) := by
    intro a b _ hlen hθ
    have hdom : Filter.Tendsto
        (fun n : ℕ ↦ (Real.pi / 3) * (Real.sqrt (n : ℝ) * (1 / 3 : ℝ) ^ n))
        Filter.atTop (𝓝 0) := by simpa using hsqrt_pow_zero.const_mul (Real.pi / 3)
    refine squeeze_zero_norm (fun n ↦ ?_) hdom
    have hnorm : ‖∫ θ in a..b, trigKernel θ ^ n‖ ≤ (1 / 3 : ℝ) ^ n * (Real.pi / 3) := by
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 3 : ℝ) ^ n) fun θ h ↦ ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_trigKernel_le_third (hθ θ h).1 (hθ θ h).2) n
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (n : ℝ) * ‖∫ θ in a..b, trigKernel θ ^ n‖
          ≤ Real.sqrt (n : ℝ) * ((1 / 3 : ℝ) ^ n * (Real.pi / 3)) :=
            mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
      _ = (Real.pi / 3) * (Real.sqrt (n : ℝ) * (1 / 3 : ℝ) ^ n) := by ring
  have htail_right := htail_tendsto (a := 2 * Real.pi / 3) (b := Real.pi)
    (by linarith [Real.pi_pos])
    (by rw [show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)])
    (fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      rw [abs_of_pos (by linarith [hθ.1, Real.pi_pos])]; exact ⟨hθ.1.le, hθ.2⟩)
  have htail_left := htail_tendsto (a := -Real.pi) (b := -(2 * Real.pi / 3))
    (by linarith [Real.pi_pos])
    (by rw [show -(2 * Real.pi / 3) - -Real.pi = Real.pi / 3 by ring,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)])
    (fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      rw [abs_of_neg (lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos]))]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  have hsum := ((htail_left.add tendsto_sqrt_mul_integral_main).add htail_right).const_mul
    (1 / (2 * Real.pi))
  have hlim : (1 / (2 * Real.pi)) * (0 + Real.sqrt (3 * Real.pi) + 0) =
      Real.sqrt 3 / (2 * Real.sqrt Real.pi) := by
    rw [zero_add, add_zero, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]; rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hlim] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [centralTrinomial_div_three_pow_eq_integral]
  change _ = Real.sqrt (n : ℝ) * ((1 / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, trigKernel θ ^ n)
  rw [hsplit n]; ring

private lemma tendsto_sqrt_div_add_one :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at h0
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 1) :=
    h0.congr fun n ↦ by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]; ring
  exact (((Real.continuous_sqrt.tendsto 1).comp hdiv).congr fun _ ↦ rfl).trans_eq
    (congrArg 𝓝 Real.sqrt_one)

/-- Consecutive ratio limit for central trinomial coefficients:
$C_{n+1} / C_n \to 3$ as $n \to \infty$. -/
theorem tendsto_centralTrinomial_succ_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (centralTrinomial (n + 1) : ℝ) / (centralTrinomial n : ℝ))
      Filter.atTop (𝓝 3) := by
  set L : ℝ := Real.sqrt 3 / (2 * Real.sqrt Real.pi)
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have h1 := tendsto_sqrt_mul_centralTrinomial_div_three_pow
  have hratio := ((tendsto_add_atTop_iff_nat 1).mpr h1).div h1 hL_pos.ne'
  rw [div_self hL_pos.ne'] at hratio
  have hprod := (hratio.mul tendsto_sqrt_div_add_one).const_mul (3 : ℝ)
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hC_ne : (centralTrinomial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (centralTrinomial_ne_zero n)
  have h3_ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hs1_ne : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [Pi.div_apply]; rw [Real.sqrt_div hn_pos.le, pow_succ]
  field_simp [hC_ne, h3_ne, hs_ne, hs1_ne]

/-! ### Stolz--Cesàro asymptotics for partial sums and ternary walk counts -/

/-- Normalized partial-sum asymptotic for central trinomial coefficients via Stolz--Cesàro:
$\frac{1}{\sqrt{n}} \sum_{j=0}^{n-1} \frac{C_j}{3^j} \to \frac{\sqrt{3}}{\sqrt{\pi}}$. -/
theorem tendsto_sum_centralTrinomial_div_three_pow_div_sqrt :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (centralTrinomial j : ℝ) / (3 : ℝ) ^ j) /
        Real.sqrt (n : ℝ))
      Filter.atTop (𝓝 (Real.sqrt 3 / Real.sqrt Real.pi)) := by
  let a : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (centralTrinomial j : ℝ) / (3 : ℝ) ^ j
  let b : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
  have hb_mono : StrictMono b := fun m n hmn ↦
    Real.sqrt_lt_sqrt (Nat.cast_nonneg m) (Nat.cast_lt.mpr hmn)
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsq_sum : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ)) + 1)
      Filter.atTop (𝓝 2) := by
    have hinv := (tendsto_sqrt_div_add_one.inv₀ one_ne_zero).congr fun n ↦ by
      rw [← Real.sqrt_inv, inv_div]
    simpa [one_add_one_eq_two] using hinv.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hab : Filter.Tendsto (fun n : ℕ ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n))
      Filter.atTop (𝓝 (Real.sqrt 3 / Real.sqrt Real.pi)) := by
    have hprod := tendsto_sqrt_mul_centralTrinomial_div_three_pow.mul hsq_sum
    rw [show (Real.sqrt 3 / (2 * Real.sqrt Real.pi)) * 2 = Real.sqrt 3 / Real.sqrt Real.pi by ring]
      at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hconj : (b (n + 1) - b n) * (b (n + 1) + b n) = 1 := by
      dsimp only [b]; have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      linarith
    rw [smul_eq_mul, show a (n + 1) - a n = (centralTrinomial n : ℝ) / (3 : ℝ) ^ n by
        simp [a, Finset.sum_range_succ],
      inv_eq_of_mul_eq_one_right hconj]
    dsimp only [b]; rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hs_ne]
  exact (Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hab).congr fun n ↦ by
    simp only [smul_eq_mul, div_eq_inv_mul, a, b]

/-- Asymptotic of the normalized ternary digit-sum absolute deviation:
$A_n / (3^n \sqrt{n}) \to 2 / \sqrt{3\pi}$ as $n \to \infty$. -/
theorem tendsto_ternaryDeviationSum_div_three_pow_mul_sqrt :
    Filter.Tendsto
      (fun n : ℕ ↦ (ternaryDeviationSum n : ℝ) / ((3 : ℝ) ^ n * Real.sqrt (n : ℝ)))
      Filter.atTop (𝓝 (2 / Real.sqrt (3 * Real.pi))) := by
  have h := tendsto_sum_centralTrinomial_div_three_pow_div_sqrt.const_mul (2 / 3 : ℝ)
  have hlim : (2 / 3 : ℝ) * (Real.sqrt 3 / Real.sqrt Real.pi) = 2 / Real.sqrt (3 * Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hs3, hsp]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hlim] at h
  exact h.congr fun n ↦ by rw [← div_div, ternaryDeviationSum_div_three_pow]; ring

private lemma tendsto_partial_sum_div_of_ratio_three {a : ℕ → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_mono : StrictMono a)
    (ha_top : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun k ↦ a (k + 1) / a k) Filter.atTop (𝓝 3)) :
    Filter.Tendsto (fun m ↦ (∑ k ∈ Finset.range (m + 1), a k) / a m) Filter.atTop (𝓝 (3 / 2)) ∧
      Filter.Tendsto
        (fun m ↦ (∑ k ∈ Finset.range (m + 2), a k) / (∑ k ∈ Finset.range (m + 1), a k))
        Filter.atTop (𝓝 3) := by
  let A : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), a k
  have hinv_ratio : Filter.Tendsto (fun k ↦ a k / a (k + 1)) Filter.atTop (𝓝 (1 / 3)) := by
    have h := hratio.inv₀ (by norm_num : (3 : ℝ) ≠ 0)
    rw [← one_div] at h; exact h.congr fun k ↦ inv_div (a (k + 1)) (a k)
  have hab : Filter.Tendsto (fun k ↦ (a (k + 1) - a k)⁻¹ • (A (k + 1) - A k))
      Filter.atTop (𝓝 (3 / 2)) := by
    have h1 := (tendsto_const_nhds.sub hinv_ratio).inv₀ (by norm_num : (1 : ℝ) - 1 / 3 ≠ 0)
    rw [show ((1 : ℝ) - 1 / 3)⁻¹ = 3 / 2 by norm_num] at h1
    refine h1.congr fun k ↦ ?_
    have hdiff_A : A (k + 1) - A k = a (k + 1) := by simp [A, Finset.sum_range_succ]
    have ha1_ne : a (k + 1) ≠ 0 := (ha_pos (k + 1)).ne'
    have hdiff_ne : a (k + 1) - a k ≠ 0 := (sub_pos.mpr (ha_mono (Nat.lt_succ_self k))).ne'
    rw [smul_eq_mul, hdiff_A]; field_simp [ha1_ne, hdiff_ne]
  have hsc : Filter.Tendsto (fun m ↦ A m / a m) Filter.atTop (𝓝 (3 / 2)) :=
    (Filter.tendsto_stolz_cesaro_atTop ha_mono ha_top hab).congr fun m ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  refine ⟨hsc, ?_⟩
  have hA_inv : Filter.Tendsto (fun m ↦ a m / A m) Filter.atTop (𝓝 (2 / 3)) := by
    have h := hsc.inv₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)
    rw [show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num] at h; exact h.congr fun m ↦ inv_div (A m) (a m)
  have hstep := (tendsto_const_nhds (x := (1 : ℝ))).add (hratio.mul hA_inv)
  rw [show (1 : ℝ) + 3 * (2 / 3) = 3 by norm_num] at hstep
  refine hstep.congr fun m ↦ ?_
  have hA_pos : 0 < A m := Finset.sum_pos (fun k _ ↦ ha_pos k)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  have ha_ne : a m ≠ 0 := (ha_pos m).ne'
  have hA_succ : A (m + 1) = A m + a (m + 1) := Finset.sum_range_succ a (m + 1)
  change (1 : ℝ) + (a (m + 1) / a m) * (a m / A m) = A (m + 1) / A m
  rw [hA_succ]; field_simp [ha_ne, hA_pos.ne']

private lemma sum_weighted_eq_double_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * f k =
      ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i ↦ ∑ k ∈ Finset.range (i + 1), f k),
      ← ih, show m + 1 - m = 1 by omega, Nat.cast_one, one_mul, Finset.sum_range_succ]
    have hsplit : ∑ x ∈ Finset.range m, ((m + 1 - x : ℕ) : ℝ) * f x =
        (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * f k) + ∑ x ∈ Finset.range m, f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    rw [hsplit]; ring

private lemma tendsto_nonnegTernaryWalkCount_ratio :
    Filter.Tendsto
      (fun k : ℕ ↦ (nonnegTernaryWalkCount (k + 1) : ℝ) / (nonnegTernaryWalkCount k : ℝ))
      Filter.atTop (𝓝 3) := by
  have hP_div_C : Filter.Tendsto
      (fun k : ℕ ↦ (nonnegTernaryWalkCount k : ℝ) / (centralTrinomial k : ℝ))
      Filter.atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add tendsto_centralTrinomial_succ_div).div_const 2
    rw [show ((1 : ℝ) + 3) / 2 = 2 by norm_num] at h
    refine h.congr fun k ↦ ?_
    have h2P : (2 : ℝ) * (nonnegTernaryWalkCount k : ℝ) =
        (centralTrinomial k : ℝ) + (centralTrinomial (k + 1) : ℝ) := by
      exact_mod_cast two_mul_nonnegTernaryWalkCount k
    have hC : (centralTrinomial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (centralTrinomial_ne_zero k)
    field_simp [hC]; linarith
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr hP_div_C
  have h2 := (h1.mul tendsto_centralTrinomial_succ_div).div hP_div_C (by norm_num : (2 : ℝ) ≠ 0)
  rw [show (2 * 3 : ℝ) / 2 = 3 by norm_num] at h2
  refine h2.congr fun k ↦ ?_
  have hC0 : (centralTrinomial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (centralTrinomial_ne_zero k)
  have hC1 : (centralTrinomial (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (centralTrinomial_ne_zero (k + 1))
  have hPk : (nonnegTernaryWalkCount k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nonnegTernaryWalkCount_pos k).ne'
  dsimp only [Pi.div_apply]; field_simp [hC0, hC1, hPk]

private lemma tendsto_nonnegTernaryWalkCount_asymp :
    Filter.Tendsto
      (fun m : ℕ ↦ (nonnegTernaryWalkCount (m + 1) : ℝ) *
        Real.sqrt (Real.pi * ((m + 2 : ℕ) : ℝ)) / (3 : ℝ) ^ (m + 2))
      Filter.atTop (𝓝 (Real.sqrt 3 / 3)) := by
  have hC1 := (tendsto_add_atTop_iff_nat 1).mpr tendsto_sqrt_mul_centralTrinomial_div_three_pow
  have hC2 := (tendsto_add_atTop_iff_nat 2).mpr tendsto_sqrt_mul_centralTrinomial_div_three_pow
  have hsq_inv : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) Filter.atTop (𝓝 1) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sqrt_div_add_one.inv₀ one_ne_zero)
    rw [inv_one] at h; exact h.congr fun m ↦ by rw [← Real.sqrt_inv, inv_div]
  have hcomb := (((hC1.mul hsq_inv).const_mul (1 / 3 : ℝ)).add hC2).const_mul
    (Real.sqrt Real.pi / 2)
  have hlim : (Real.sqrt Real.pi / 2) *
      ((1 / 3 : ℝ) * (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * 1) +
        Real.sqrt 3 / (2 * Real.sqrt Real.pi)) = Real.sqrt 3 / 3 := by
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]; ring
  rw [hlim] at hcomb
  refine hcomb.congr fun m ↦ ?_
  have h2P : (2 : ℝ) * (nonnegTernaryWalkCount (m + 1) : ℝ) =
      (centralTrinomial (m + 1) : ℝ) + (centralTrinomial (m + 2) : ℝ) := by
    exact_mod_cast two_mul_nonnegTernaryWalkCount (m + 1)
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div (Nat.cast_nonneg _), pow_succ (3 : ℝ) (m + 1)]
  have hs1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : (3 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  field_simp [hs1, h3]; linarith

private lemma tendsto_add_two_div_nonnegTernaryWalkCount :
    Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / (nonnegTernaryWalkCount (m + 1) : ℝ))
      Filter.atTop (𝓝 0) := by
  set c : ℝ := Real.sqrt 3 / (4 * Real.sqrt Real.pi)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hdom : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ 2 / (c * (3 : ℝ) ^ (m + 1)))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ 2 / (3 : ℝ) ^ (m + 2))
        Filter.atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 2).mpr
        (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 3))
    have h2 := h1.const_mul (3 / c); rw [mul_zero] at h2
    exact h2.congr fun m ↦ by rw [pow_succ (3 : ℝ) (m + 1)]; field_simp [hc_pos.ne']
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_ hdom
  have hlt_c : c < Real.sqrt 3 / (2 * Real.sqrt Real.pi) := by
    dsimp only [c]; have hpos_r : 0 < Real.sqrt 3 / (4 * Real.sqrt Real.pi) := by positivity
    linarith [show Real.sqrt 3 / (2 * Real.sqrt Real.pi) =
      2 * (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) by ring]
  have hC_ev := ((tendsto_add_atTop_iff_nat 1).mpr
    tendsto_sqrt_mul_centralTrinomial_div_three_pow).eventually (Ioi_mem_nhds hlt_c)
  filter_upwards [hC_ev] with m hm
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
  have h1 : c * (3 : ℝ) ^ (m + 1) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
      (centralTrinomial (m + 1) : ℝ) := by
    rw [div_le_iff₀ hs]
    have hm' := mul_lt_mul_of_pos_right hm h3
    rw [mul_assoc, div_mul_cancel₀ _ h3.ne'] at hm'; linarith
  have hP_ge : (centralTrinomial (m + 1) : ℝ) ≤ (nonnegTernaryWalkCount (m + 1) : ℝ) := by
    have h2P : (2 : ℝ) * (nonnegTernaryWalkCount (m + 1) : ℝ) =
        (centralTrinomial (m + 1) : ℝ) + (centralTrinomial (m + 2) : ℝ) := by
      exact_mod_cast two_mul_nonnegTernaryWalkCount (m + 1)
    have hle : (centralTrinomial (m + 1) : ℝ) ≤ (centralTrinomial (m + 2) : ℝ) := by
      exact_mod_cast centralTrinomial_le_succ (m + 1)
    linarith
  have hs_le_m : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _) hsq
  have hP_lb : c * (3 : ℝ) ^ (m + 1) / ((m + 2 : ℕ) : ℝ) ≤
      (nonnegTernaryWalkCount (m + 1) : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) hs hs_le_m).trans (h1.trans hP_ge)
  calc
    ((m + 2 : ℕ) : ℝ) / (nonnegTernaryWalkCount (m + 1) : ℝ)
        ≤ ((m + 2 : ℕ) : ℝ) / (c * (3 : ℝ) ^ (m + 1) / ((m + 2 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hP_lb
    _ = ((m + 2 : ℕ) : ℝ) ^ 2 / (c * (3 : ℝ) ^ (m + 1)) := by field_simp [hc_pos.ne']

/-- **Weighted double-sum asymptotic for nonnegative-prefix ternary walks.**
As $n \to \infty$,
\[
  \frac{\left(n + 2 \sum_{k=0}^{n-2} (n - 1 - k)\, P(k)\right) \sqrt{\pi n}}{3^n}
    \longrightarrow \frac{\sqrt{3}}{2}.
\] -/
theorem tendsto_nonnegTernaryWalkCount_asymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) +
          2 * ∑ k ∈ Finset.range (n - 1),
            ((n - 1 - k : ℕ) : ℝ) * (nonnegTernaryWalkCount k : ℝ)) *
          Real.sqrt (Real.pi * (n : ℝ)) / (3 : ℝ) ^ n)
      Filter.atTop (𝓝 (Real.sqrt 3 / 2)) := by
  let P : ℕ → ℝ := fun k ↦ (nonnegTernaryWalkCount k : ℝ)
  have hP_pos : ∀ k, 0 < P k := fun k ↦ Nat.cast_pos.mpr (nonnegTernaryWalkCount_pos k)
  have hP_mono : StrictMono P := fun m n hmn ↦
    Nat.cast_lt.mpr (strictMono_nonnegTernaryWalkCount hmn)
  have hP_top : Filter.Tendsto P Filter.atTop Filter.atTop := by
    have hmono : ∀ k : ℕ, (k : ℝ) + 1 ≤ P k := fun k ↦ by
      induction k with
      | zero => simp [P]
      | succ k ih =>
        have hlt : P k < P (k + 1) := hP_mono (Nat.lt_succ_self k)
        have hlt' : nonnegTernaryWalkCount k < nonnegTernaryWalkCount (k + 1) :=
          strictMono_nonnegTernaryWalkCount (Nat.lt_succ_self k)
        have hle : P k + 1 ≤ P (k + 1) := by dsimp only [P]; exact_mod_cast hlt'
        push_cast; linarith
    exact Filter.tendsto_atTop_mono hmono (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨hA_div_P, hA_ratio⟩ := tendsto_partial_sum_div_of_ratio_three hP_pos hP_mono hP_top
    tendsto_nonnegTernaryWalkCount_ratio
  let A : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), P k
  let B : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range (m + 1), A i
  have hA_pos : ∀ m, 0 < A m := fun m ↦
    Finset.sum_pos (fun k _ ↦ hP_pos k) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  have hA_mono : StrictMono A := strictMono_nat_of_lt_succ fun m ↦ by
    change ∑ k ∈ Finset.range (m + 1), P k < ∑ k ∈ Finset.range ((m + 1) + 1), P k
    rw [Finset.sum_range_succ (f := P) (m + 1)]; linarith [hP_pos (m + 1)]
  have hA_top : Filter.Tendsto A Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ Finset.single_le_sum (fun k _ ↦ (hP_pos k).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))) hP_top
  obtain ⟨hB_div_A, _⟩ :=
    tendsto_partial_sum_div_of_ratio_three hA_pos hA_mono hA_top hA_ratio
  have hB_div_P_succ : Filter.Tendsto (fun m ↦ B m / P (m + 1)) Filter.atTop (𝓝 (3 / 4)) := by
    have h := (hB_div_A.mul hA_div_P).div tendsto_nonnegTernaryWalkCount_ratio
      (by norm_num : (3 : ℝ) ≠ 0)
    rw [show ((3 / 2 : ℝ) * (3 / 2)) / 3 = 3 / 4 by norm_num] at h
    refine h.congr fun m ↦ ?_
    have hAm : A m ≠ 0 := (hA_pos m).ne'
    have hPm : P m ≠ 0 := (hP_pos m).ne'; have hPm1 : P (m + 1) ≠ 0 := (hP_pos (m + 1)).ne'
    change ((B m / A m) * (A m / P m)) / (P (m + 1) / P m) = B m / P (m + 1)
    field_simp [hAm, hPm, hPm1]
  have hN_div_P : Filter.Tendsto (fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ) + 2 * B m) / P (m + 1))
      Filter.atTop (𝓝 (3 / 2)) := by
    have h := tendsto_add_two_div_nonnegTernaryWalkCount.add (hB_div_P_succ.const_mul (2 : ℝ))
    rw [show (0 : ℝ) + 2 * (3 / 4) = 3 / 2 by norm_num] at h
    exact h.congr fun m ↦ by ring
  have hshift_prod : Filter.Tendsto
      (fun m : ℕ ↦
        (((m + 2 : ℕ) : ℝ) +
          2 * ∑ k ∈ Finset.range (m + 2 - 1),
            ((m + 2 - 1 - k : ℕ) : ℝ) * (nonnegTernaryWalkCount k : ℝ)) *
          Real.sqrt (Real.pi * ((m + 2 : ℕ) : ℝ)) / (3 : ℝ) ^ (m + 2))
      Filter.atTop (𝓝 (Real.sqrt 3 / 2)) := by
    have h := hN_div_P.mul tendsto_nonnegTernaryWalkCount_asymp
    rw [show (3 / 2 : ℝ) * (Real.sqrt 3 / 3) = Real.sqrt 3 / 2 by ring] at h
    refine h.congr fun m ↦ ?_
    have hsum : ∑ k ∈ Finset.range (m + 2 - 1),
        ((m + 2 - 1 - k : ℕ) : ℝ) * (nonnegTernaryWalkCount k : ℝ) = B m := by
      rw [show m + 2 - 1 = m + 1 by omega]; exact sum_weighted_eq_double_sum P (m + 1)
    rw [hsum]
    have hPm1 : P (m + 1) ≠ 0 := (hP_pos (m + 1)).ne'
    have h3 : (3 : ℝ) ^ (m + 2) ≠ 0 := by positivity
    dsimp only [P] at hPm1 ⊢; field_simp [hPm1, h3]
  exact (tendsto_add_atTop_iff_nat 2).mp hshift_prod

/-! ### Concrete small-index evaluations and witnesses -/

/-- Concrete small-$n$ evaluations and non-vacuity witnesses for central trinomial coefficients,
ternary deviation sums, and nonnegative-prefix ternary walk counts. -/
theorem centralTrinomial_witnesses :
    centralTrinomial 0 = 1 ∧ centralTrinomial 1 = 1 ∧ centralTrinomial 2 = 3 ∧
      centralTrinomial 3 = 7 ∧ centralTrinomial 4 = 19 ∧
      ternaryDeviationSum 0 = 0 ∧ ternaryDeviationSum 1 = 2 ∧ ternaryDeviationSum 2 = 8 ∧
      ternaryDeviationSum 3 = 30 ∧
      nonnegTernaryWalkCount 0 = 1 ∧ nonnegTernaryWalkCount 1 = 2 ∧
      nonnegTernaryWalkCount 2 = 5 ∧ nonnegTernaryWalkCount 3 = 13 := by
  refine ⟨centralTrinomial_zero, centralTrinomial_one, centralTrinomial_two,
    centralTrinomial_three, centralTrinomial_four,
    ternaryDeviationSum_zero, ternaryDeviationSum_one, ternaryDeviationSum_two, ?_,
    nonnegTernaryWalkCount_zero, nonnegTernaryWalkCount_one, nonnegTernaryWalkCount_two, ?_⟩
  · rw [ternaryDeviationSum_succ, ternaryDeviationSum_two, centralTrinomial_two]
  · have h := two_mul_nonnegTernaryWalkCount 3
    rw [centralTrinomial_three, centralTrinomial_four] at h; omega

end Nat
