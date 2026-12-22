module

public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi

/-!
# Monic Shifted Jacobi Polynomials and Monomial-to-Jacobi Inversion

This module constructs the monic shifted Jacobi polynomials `Polynomial.monicUnitJacobi` on `[0, 1]`
and establishes their degree, monicity, Gamma-ratio scaling, closed-form coefficient expansion, and
exact monomial-to-Jacobi inversion `Polynomial.X_pow_eq_sum_monicUnitJacobi`.

## Main declarations

- `Polynomial.monicUnitJacobi`, `Polynomial.monicUnitJacobi_def`,
  `Polynomial.natDegree_monicUnitJacobi`, `Polynomial.monic_monicUnitJacobi`,
  `Polynomial.monicUnitJacobi_eq_mul_shiftedJacobiPoly`,
  `Polynomial.coeff_monicUnitJacobi`, `Polynomial.X_pow_eq_sum_monicUnitJacobi`.

## References

* Bhargavi Jonnadula, Jonathan P. Keating, Francesco Mezzadri, *On the moments of characteristic
  polynomials*, arXiv:2106.11743 (2021) (source licensed under CC BY 4.0).
-/

open Finset
open scoped Polynomial

public section

namespace Polynomial

section Jacobi

private lemma prod_range_add_mul_Gamma_of_ne_zero {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) (n : ℕ) :
    (∏ t ∈ range n, (x + t)) * Real.Gamma x = Real.Gamma (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : x + n ≠ 0 := by
      cases n with
      | zero => simpa using hx0
      | succ m => have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; push_cast; linarith
    rw [prod_range_succ, mul_assoc, mul_left_comm, ih, ← Real.Gamma_add_one hxn, Nat.cast_succ,
      add_assoc]

private lemma ringChoose_eq_gamma_div_real {r x : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) (n : ℕ)
    (hx : x = r + n - 1) :
    Ring.choose x n = Real.Gamma (r + n) / ((Nat.factorial n : ℝ) * Real.Gamma r) := by
  subst hx
  have h1 : (Nat.factorial n : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
    have h' : (Nat.factorial n : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h'
  have hpoch : (ascPochhammer ℝ n).eval r = ∏ t ∈ range n, (r + t) := by
    clear h1; induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_right, ih, prod_range_succ]
  rw [hpoch] at h1
  have hgr : Real.Gamma r ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
    cases m with
    | zero => exact hr0 (by simpa using hm)
    | succ m => push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hgr, hfn]
  rw [← prod_range_add_mul_Gamma_of_ne_zero hr hr0 n]
  linear_combination h1 * Real.Gamma r

private lemma ascPochhammer_eval_eq_prod_field {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    (ascPochhammer R n).eval x = ∏ k ∈ range n, (x + k) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_right, ih, prod_range_succ]

/-- **Monic shifted Jacobi polynomial** on `[0, 1]` with weight $x^{\gamma_1} (1 - x)^{\gamma_2}$
(`a = γ₁ + 1`, `b = γ₂ + 1`). -/
noncomputable def monicUnitJacobi (γ₁ γ₂ : ℝ) (n : ℕ) : ℝ[X] :=
  monicShiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) n

/-- Definitional expansion of `Polynomial.monicUnitJacobi`. -/
theorem monicUnitJacobi_def (γ₁ γ₂ : ℝ) (n : ℕ) :
    monicUnitJacobi γ₁ γ₂ n = monicShiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) n := (rfl)

private lemma coeff_shiftedJacobiPoly_self_pos {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    (n : ℕ) : 0 < (shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) n).coeff n := by
  rw [coeff_shiftedJacobiPoly_self]
  cases n with
  | zero => simp
  | succ k =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _; have hr : 0 < γ₁ + γ₂ + 2 + k := by linarith
    have h1 : (Nat.factorial (k + 1) : ℝ) *
        Ring.choose (γ₁ + γ₂ + 2 + 2 * (k + 1 : ℕ) - 2) (k + 1) =
        (ascPochhammer ℝ (k + 1)).eval (γ₁ + γ₂ + 2 + k) := by
      have h' : (Nat.factorial (k + 1) : ℝ) *
          Ring.multichoose (γ₁ + γ₂ + 2 + k : ℝ) (k + 1) =
          (ascPochhammer ℕ (k + 1)).smeval (γ₁ + γ₂ + 2 + k) := by
        simpa [nsmul_eq_mul] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer (γ₁ + γ₂ + 2 + k : ℝ) (k + 1)
      rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
        show γ₁ + γ₂ + 2 + (k : ℝ) + (k + 1 : ℕ) - 1 =
          γ₁ + γ₂ + 2 + 2 * (k + 1 : ℕ) - 2 by push_cast; ring] at h'
    have hpos : 0 < (ascPochhammer ℝ (k + 1)).eval (γ₁ + γ₂ + 2 + k) := by
      rw [ascPochhammer_eval_eq_prod_field]
      exact prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [show γ₁ + 1 + (γ₂ + 1) + 2 * (k + 1 : ℕ) - 2 =
        γ₁ + γ₂ + 2 + 2 * (k + 1 : ℕ) - 2 by ring]
    nlinarith [show (0 : ℝ) < Nat.factorial (k + 1) by positivity]

@[simp]
theorem natDegree_monicUnitJacobi {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (n : ℕ) :
    (monicUnitJacobi γ₁ γ₂ n).natDegree = n :=
  natDegree_monicShiftedJacobiPoly ℝ (coeff_shiftedJacobiPoly_self_pos hγ₁ hγ₂ n).ne'

theorem monic_monicUnitJacobi {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (n : ℕ) :
    (monicUnitJacobi γ₁ γ₂ n).Monic :=
  monic_monicShiftedJacobiPoly ℝ (coeff_shiftedJacobiPoly_self_pos hγ₁ hγ₂ n).ne'

/-- Explicit Gamma-ratio scaling relating `monicUnitJacobi γ₁ γ₂ n` and `shiftedJacobiPoly`.
Note the guard `1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0` avoiding the pole `Γ(0) = 0` at `n = 0, γ₁ + γ₂ = -1`. -/
theorem monicUnitJacobi_eq_mul_shiftedJacobiPoly {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {n : ℕ} (hn : 1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0) :
    monicUnitJacobi γ₁ γ₂ n =
      C ((Nat.factorial n : ℝ) * Real.Gamma (n + γ₁ + γ₂ + 1) /
          Real.Gamma (2 * n + γ₁ + γ₂ + 1)) *
        shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) n := by
  rw [monicUnitJacobi_def, monicShiftedJacobiPoly_def, coeff_shiftedJacobiPoly_self]
  have hgt : -1 < (n : ℝ) + γ₁ + γ₂ + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hne : (n : ℝ) + γ₁ + γ₂ + 1 ≠ 0 := by
    rcases hn with h1 | hne
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      exact ne_of_gt (by linarith)
    · cases n with
      | zero => simpa using hne
      | succ k =>
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; push_cast; exact ne_of_gt (by linarith)
  have hch := ringChoose_eq_gamma_div_real hgt hne n (r := (n : ℝ) + γ₁ + γ₂ + 1)
    (x := γ₁ + 1 + (γ₂ + 1) + 2 * (n : ℝ) - 2) (by ring)
  rw [hch, show (n : ℝ) + γ₁ + γ₂ + 1 + n = 2 * n + γ₁ + γ₂ + 1 by ring, inv_div]

/-- Closed-form coefficient `[X^r] monicUnitJacobi γ₁ γ₂ n` for `-1 < γ₁, -1 < γ₂`, `r ≤ n`,
and `1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0`. -/
theorem coeff_monicUnitJacobi {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {n r : ℕ}
    (hrn : r ≤ n) (hn : 1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0) :
    (monicUnitJacobi γ₁ γ₂ n).coeff r =
      (-1 : ℝ) ^ (n - r) *
        ((Real.Gamma (n + γ₁ + 1) * (Nat.factorial n : ℝ)) /
          (Real.Gamma (r + γ₁ + 1) * (Nat.factorial r : ℝ))) *
        (Real.Gamma (n + r + γ₁ + γ₂ + 1) /
          ((Nat.factorial (n - r) : ℝ) * Real.Gamma (2 * n + γ₁ + γ₂ + 1))) := by
  rw [monicUnitJacobi_eq_mul_shiftedJacobiPoly hγ₁ hγ₂ hn, coeff_C_mul,
    shiftedJacobiPoly_eq_sum_pow_X, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_eq_single r (fun j _ hjr ↦ ite_eq_right hjr.symm)
    (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hrn)) hnot), ite_eq_left rfl]
  have hpos_r : 0 < (r : ℝ) + γ₁ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hgt_n : -1 < (n : ℝ) + γ₁ + γ₂ + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hne_n : (n : ℝ) + γ₁ + γ₂ + 1 ≠ 0 := by
    rcases hn with h1 | hne
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      exact ne_of_gt (by linarith)
    · cases n with
      | zero => simpa using hne
      | succ k =>
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; push_cast; exact ne_of_gt (by linarith)
  have h1 := ringChoose_eq_gamma_div_real (by linarith) hpos_r.ne' (n - r)
    (r := (r : ℝ) + γ₁ + 1) (x := γ₁ + 1 + (n : ℝ) - 1) (by rw [Nat.cast_sub hrn]; ring)
  rw [show (r : ℝ) + γ₁ + 1 + ↑(n - r) = n + γ₁ + 1 by rw [Nat.cast_sub hrn]; ring] at h1
  have h2 := ringChoose_eq_gamma_div_real hgt_n hne_n r
    (r := (n : ℝ) + γ₁ + γ₂ + 1) (x := γ₁ + 1 + (γ₂ + 1) + (n : ℝ) + r - 2) (by ring)
  rw [show (n : ℝ) + γ₁ + γ₂ + 1 + r = n + r + γ₁ + γ₂ + 1 by ring] at h2
  have hg_n : Real.Gamma ((n : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
    cases m with
    | zero => exact hne_n (by simpa using hm)
    | succ m => push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hg_2n : Real.Gamma (2 * (n : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
    cases m with
    | zero =>
      cases n with
      | zero => exact hne_n (by simpa using hm)
      | succ k =>
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; push_cast at hm; linarith
    | succ m =>
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [h1, h2]
  field_simp [(Real.Gamma_pos_of_pos hpos_r).ne', hg_n, hg_2n,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

private lemma prod_range_one_add (d : ℕ) :
    ∏ t ∈ range d, ((1 : ℝ) + t) = (Nat.factorial d : ℝ) := by
  induction d with
  | zero => simp
  | succ k ih => rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma sum_range_jacobi_cancel (A : ℝ) (hA : -1 < A) (d : ℕ) (hd : 0 < d) :
    (∑ i ∈ range (d + 1),
      ((-1 : ℝ) ^ i * (d.choose i : ℝ)) *
        (if A + 2 * i = 0 then (Nat.factorial d : ℝ)⁻¹
         else (A + 2 * i) / ∏ t ∈ range (d + 1), (A + i + t))) = 0 := by
  let H (i : ℕ) : ℝ :=
    if i = 0 then 0
    else (-1 : ℝ) ^ i * ((d - 1).choose (i - 1) : ℝ) / ∏ t ∈ range d, (A + i + t)
  have htel : ∀ i ∈ range (d + 1),
      (-1 : ℝ) ^ i * (d.choose i : ℝ) *
        (if A + 2 * i = 0 then (Nat.factorial d : ℝ)⁻¹
         else (A + 2 * i) / ∏ t ∈ range (d + 1), (A + i + t)) = H i - H (i + 1) := by
    intro i hi; have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hprod_ne (m : ℕ) (hm : 1 ≤ m ∨ A ≠ 0) : ∏ t ∈ range d, (A + m + t) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun t _ ↦ ?_
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      rcases hm with hm1 | hAne
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        exact ne_of_gt (by linarith)
      · cases m with
        | zero =>
          cases t with
          | zero => simpa using hAne
          | succ t =>
            have : (1 : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast Nat.succ_pos t
            push_cast; exact ne_of_gt (by linarith)
        | succ m =>
          have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          push_cast; exact ne_of_gt (by linarith)
    by_cases h0 : A + 2 * i = 0
    · have hi0 : i = 0 := by
        by_contra hne; have : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith
      subst hi0
      have hA0 : A = 0 := by simpa using h0
      subst hA0
      simp only [H, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero, pow_zero, pow_one,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self, zero_add]
      rw [show (∏ x ∈ range d, ((1 : ℝ) + x)) = (Nat.factorial d : ℝ) from prod_range_one_add d,
        ite_eq_right (by omega : ¬ (1 : ℕ) = 0)]; ring
    · have hnonzero : 1 ≤ i ∨ A ≠ 0 := by
        rcases eq_or_ne i 0 with rfl | hne
        · exact Or.inr (by intro h; apply h0; rw [h]; norm_num)
        · exact Or.inl (Nat.pos_of_ne_zero hne)
      rw [ite_eq_right h0]
      have hH_next : H (i + 1) =
          (-1 : ℝ) ^ (i + 1) * ((d - 1).choose i : ℝ) / ∏ t ∈ range d, (A + (i + 1) + t) := by
        simp [H]
      have hprod_split1 : ∏ t ∈ range (d + 1), (A + i + t) =
          (∏ t ∈ range d, (A + i + t)) * (A + i + d) := prod_range_succ _ d
      have hprod_split2 : ∏ t ∈ range (d + 1), (A + i + t) =
          (A + i) * ∏ t ∈ range d, (A + (i + 1) + t) := by
        rw [prod_range_succ']
        refine (mul_comm _ _).trans (congrArg₂ (· * ·) (by simp) (prod_congr rfl fun t _ ↦ ?_))
        push_cast; ring
      rcases eq_or_ne i 0 with rfl | hipos
      · simp only [H, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero, pow_zero,
          Nat.choose_zero_right, Nat.cast_one, one_mul, zero_sub]
        have hne1 : ∏ t ∈ range d, (A + 1 + t) ≠ 0 := by simpa using hprod_ne 1 (Or.inl le_rfl)
        have hneA : A ≠ 0 := by intro h; apply h0; rw [h]; norm_num
        rw [show (∏ x ∈ range (d + 1), (A + (x : ℝ))) =
            ∏ t ∈ range (d + 1), (A + (0 : ℕ) + t) by simp, hprod_split2]
        simp only [Nat.cast_zero, add_zero, zero_add, ite_eq_right (by omega : ¬ (1 : ℕ) = 0),
          Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_one, mul_one]
        field_simp [hne1, hneA]
      · have hip1 : 1 ≤ i := Nat.pos_of_ne_zero hipos
        have hne_i := hprod_ne i hnonzero
        have hne_i1 : ∏ t ∈ range d, (A + (i + 1 : ℝ) + t) ≠ 0 := by
          have h := hprod_ne (i + 1) (Or.inl (by omega)); push_cast at h; exact h
        have hAi_ne : A + i ≠ 0 := by
          have : (1 : ℝ) ≤ i := by exact_mod_cast hip1
          exact ne_of_gt (by linarith)
        have hprod_d1_ne : ∏ t ∈ range (d + 1), (A + i + t) ≠ 0 := by
          rw [hprod_split2]; exact mul_ne_zero hAi_ne hne_i1
        have hch_id1 : (i : ℝ) * (d.choose i : ℝ) = (d : ℝ) * ((d - 1).choose (i - 1) : ℝ) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hid
          have h2 := Nat.choose_mul_factorial_mul_factorial (show i - 1 ≤ d - 1 by omega)
          rw [show d - 1 - (i - 1) = d - i by omega] at h2
          have hnat : i * d.choose i * (Nat.factorial (i - 1) * Nat.factorial (d - i)) =
              d * (d - 1).choose (i - 1) * (Nat.factorial (i - 1) * Nat.factorial (d - i)) := by
            calc i * d.choose i * (Nat.factorial (i - 1) * Nat.factorial (d - i))
                = d.choose i * (i * Nat.factorial (i - 1)) * Nat.factorial (d - i) := by ring
              _ = d.choose i * Nat.factorial i * Nat.factorial (d - i) := by
                  rw [Nat.mul_factorial_pred hipos]
              _ = Nat.factorial d := h1
              _ = d * Nat.factorial (d - 1) := (Nat.mul_factorial_pred hd.ne').symm
              _ = d * ((d - 1).choose (i - 1) * Nat.factorial (i - 1) *
                  Nat.factorial (d - i)) := by rw [h2]
              _ = _ := by ring
          exact_mod_cast Nat.mul_right_cancel
            (Nat.pos_of_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _)
              (Nat.factorial_ne_zero _))) hnat
        have hsum_d : ((d - 1).choose (i - 1) : ℝ) + ((d - 1).choose i : ℝ) = (d.choose i : ℝ) := by
          have h' := Nat.choose_succ_succ (d - 1) (i - 1)
          simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd, Nat.sub_add_cancel hip1] at h'
          exact_mod_cast h'.symm
        refine mul_right_cancel₀ hprod_d1_ne ?_
        rw [mul_assoc, div_mul_cancel₀ _ hprod_d1_ne]
        have hH_curr : H i =
            (-1 : ℝ) ^ i * ((d - 1).choose (i - 1) : ℝ) / ∏ t ∈ range d, (A + i + t) :=
          ite_eq_right hipos
        rw [hH_curr, hH_next, sub_mul]; nth_rw 1 [hprod_split1]; rw [hprod_split2]
        field_simp [hne_i, hne_i1]; rw [pow_succ (-1 : ℝ) i]
        calc (-1 : ℝ) ^ i * (d.choose i : ℝ) * (A + 2 * i)
            = (-1 : ℝ) ^ i * ((A + i) * (d.choose i : ℝ) + (i : ℝ) * (d.choose i : ℝ)) := by ring
          _ = (-1 : ℝ) ^ i * ((A + i) * (((d - 1).choose (i - 1) : ℝ) +
                ((d - 1).choose i : ℝ)) + d * ((d - 1).choose (i - 1) : ℝ)) := by
              rw [hsum_d, hch_id1]
          _ = _ := by ring
  rw [sum_congr rfl htel, sum_range_sub' H (d + 1)]
  have hH0 : H 0 = 0 := by simp [H]
  have hHd : H (d + 1) = 0 := by
    simp [H, Nat.choose_eq_zero_of_lt (Nat.sub_lt hd Nat.zero_lt_one)]
  rw [hH0, hHd, sub_zero]

/-- Exact monomial-to-Jacobi expansion of `X ^ m` for `-1 < γ₁, -1 < γ₂`. -/
theorem X_pow_eq_sum_monicUnitJacobi {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (m : ℕ) :
    (X : ℝ[X]) ^ m =
      ∑ r ∈ range (m + 1),
        C (((Real.Gamma (m + γ₁ + 1) * (Nat.factorial m : ℝ)) /
              (Real.Gamma (r + γ₁ + 1) * (Nat.factorial r : ℝ))) *
            Real.Gamma (2 * r + γ₁ + γ₂ + 2) /
            ((Nat.factorial (m - r) : ℝ) * Real.Gamma (m + r + γ₁ + γ₂ + 2))) *
          monicUnitJacobi γ₁ γ₂ r := by
  ext k; rw [coeff_X_pow, finsetSum_coeff]; simp_rw [coeff_C_mul]
  by_cases hkm : k ≤ m
  · rcases eq_or_ne k m with rfl | hlt
    · rw [ite_eq_left rfl, sum_eq_single k]
      · have hg1 : Real.Gamma (k + γ₁ + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
        have hg2 : Real.Gamma (2 * k + γ₁ + γ₂ + 2) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
        have hlead : (monicUnitJacobi γ₁ γ₂ k).coeff k = 1 := by
          simpa [leadingCoeff, natDegree_monicUnitJacobi hγ₁ hγ₂ k] using
            (monic_monicUnitJacobi hγ₁ hγ₂ k).leadingCoeff
        rw [hlead, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
          show (k : ℝ) + k + γ₁ + γ₂ + 2 = 2 * k + γ₁ + γ₂ + 2 by ring]
        field_simp [hg1, hg2, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
        rw [mul_comm (k : ℝ) 2, div_self hg2]
      · intro r hr hrk
        have hrk' : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hr)) hrk
        rw [coeff_eq_zero_of_natDegree_lt
            ((natDegree_monicUnitJacobi hγ₁ hγ₂ r).trans_lt hrk'), mul_zero]
      · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self k)) hnot
    · obtain ⟨d, hm_eq⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hkm hlt)
      have hm_eq' : m = k + (d + 1) := by omega
      rw [hm_eq', ite_eq_right (by omega)]
      have hsub_zero :
          (∑ r ∈ range (k + (d + 1) + 1),
              ((Real.Gamma (↑(k + (d + 1)) + γ₁ + 1) * ↑(Nat.factorial (k + (d + 1)))) /
                (Real.Gamma (↑r + γ₁ + 1) * ↑(Nat.factorial r)) *
                Real.Gamma (2 * ↑r + γ₁ + γ₂ + 2) /
                (↑(Nat.factorial (k + (d + 1) - r)) *
                  Real.Gamma (↑(k + (d + 1)) + ↑r + γ₁ + γ₂ + 2))) *
              (monicUnitJacobi γ₁ γ₂ r).coeff k) =
            ∑ i ∈ range (d + 1 + 1),
              ((Real.Gamma (↑(k + (d + 1)) + γ₁ + 1) * ↑(Nat.factorial (k + (d + 1)))) /
                (Real.Gamma (↑k + γ₁ + 1) * ↑(Nat.factorial k) * ↑(Nat.factorial (d + 1)))) *
                ((-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) *
                  (if (2 * (k : ℝ) + γ₁ + γ₂ + 1) + 2 * i = 0 then (Nat.factorial (d + 1) : ℝ)⁻¹
                   else ((2 * (k : ℝ) + γ₁ + γ₂ + 1) + 2 * i) /
                     ∏ t ∈ range (d + 1 + 1), ((2 * (k : ℝ) + γ₁ + γ₂ + 1) + i + t))) := by
        rw [← sum_filter_of_ne (p := fun r ↦ k ≤ r) fun r _ hne ↦ by
          by_contra hle; apply hne
          rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicUnitJacobi hγ₁ hγ₂ r).trans_lt
            (Nat.lt_of_not_le hle)), mul_zero]]
        refine sum_bij (fun r _ ↦ r - k) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
          (fun i hi ↦ ?_) (fun r hr ↦ ?_)
        · simp only [mem_filter, mem_range] at hr ⊢; omega
        · simp only [mem_filter, mem_range] at hr₁ hr₂; omega
        · have hi' := mem_range.mp hi
          exact ⟨k + i, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.le_add_right _ _⟩, by omega⟩
        · simp only [mem_filter, mem_range] at hr
          have hrk : k ≤ r := hr.2; have hid : r - k ≤ d + 1 := by omega
          have hr_eq : (r : ℝ) = k + ((r - k : ℕ) : ℝ) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hrk]
          have hbc : ((d + 1).choose (r - k) : ℝ) * (Nat.factorial (r - k) : ℝ) *
              (Nat.factorial (d + 1 - (r - k)) : ℝ) = (Nat.factorial (d + 1) : ℝ) := by
            exact_mod_cast (by linarith [Nat.choose_mul_factorial_mul_factorial hid] :
              (d + 1).choose (r - k) * Nat.factorial (r - k) *
                Nat.factorial (d + 1 - (r - k)) = Nat.factorial (d + 1))
          have hg1 : Real.Gamma (↑k + γ₁ + 1) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
          have hg_r : Real.Gamma (↑r + γ₁ + 1) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
          have hg_2r : Real.Gamma (2 * ↑r + γ₁ + γ₂ + 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
          have hg_mr : Real.Gamma (↑(k + (d + 1)) + ↑r + γ₁ + γ₂ + 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by
              have : (0 : ℝ) ≤ (k + (d + 1) : ℕ) := Nat.cast_nonneg _
              have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith)).ne'
          by_cases h0 : (2 * (k : ℝ) + γ₁ + γ₂ + 1) + 2 * ↑(r - k) = 0
          · have hr0 : r = 0 := by
              by_contra hne
              have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hne
              have : ((r - k : ℕ) : ℝ) = r - k := Nat.cast_sub hrk; linarith
            have hk0 : k = 0 := by omega
            subst hr0 hk0
            have hm0 : monicUnitJacobi γ₁ γ₂ 0 = 1 := by
              simp [monicUnitJacobi_def, monicShiftedJacobiPoly_def]
            rw [hm0, AddMonoidAlgebra.coeff_one_zero, mul_one, h0, ite_eq_left rfl,
              show (0 + (d + 1) : ℕ) = d + 1 from Nat.zero_add _, Nat.cast_zero, mul_zero,
              add_zero, tsub_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
              Nat.choose_zero_right, Nat.cast_one,
              show ↑(d + 1) + γ₁ + γ₂ + 2 = ((d + 1 : ℕ) : ℝ) + 1 by linarith,
              show (0 : ℝ) + γ₁ + γ₂ + 2 = 1 by linarith, Real.Gamma_one,
              Real.Gamma_nat_eq_factorial]
            field_simp [hg1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
          · have hr_pos : 1 ≤ r ∨ γ₁ + γ₂ + 1 ≠ 0 := by
              rcases eq_or_ne r 0 with rfl | hne
              · right; intro h; apply h0; simp [show k = 0 by omega, h]
              · exact Or.inl (Nat.pos_of_ne_zero hne)
            have hc := coeff_monicUnitJacobi hγ₁ hγ₂ hrk hr_pos
            have hrk_gt : -1 < (r + k : ℝ) + γ₁ + γ₂ + 1 := by
              have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
              have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
            have hrk_ne : (r + k : ℝ) + γ₁ + γ₂ + 1 ≠ 0 := by
              rcases hr_pos with h1 | hne
              · have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
              · rcases eq_or_ne r 0 with rfl | hne_r
                · have hk0 : k = 0 := by omega
                  subst hk0; simpa using hne
                · have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hne_r
                  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
            have hgam_prod : Real.Gamma (↑(k + (d + 1)) + ↑r + γ₁ + γ₂ + 2) =
                (∏ t ∈ range (d + 1 + 1), ((2 * ↑k + γ₁ + γ₂ + 1) + ↑(r - k) + ↑t)) *
                  Real.Gamma (↑r + ↑k + γ₁ + γ₂ + 1) := by
              have hpr := prod_range_add_mul_Gamma_of_ne_zero hrk_gt hrk_ne (d + 1 + 1)
              rw [show (r + k : ℝ) + γ₁ + γ₂ + 1 + ↑(d + 1 + 1) =
                  ↑(k + (d + 1)) + ↑r + γ₁ + γ₂ + 2 by push_cast; ring] at hpr
              rw [← hpr, show (r : ℝ) + k + γ₁ + γ₂ + 1 = (2 * ↑k + γ₁ + γ₂ + 1) + ↑(r - k) by
                rw [hr_eq]; ring]
            have h2r_ne : 2 * (r : ℝ) + γ₁ + γ₂ + 1 ≠ 0 := by
              intro h; apply h0; rw [← h, hr_eq]; ring
            have hgam_2r : Real.Gamma (2 * ↑r + γ₁ + γ₂ + 2) =
                ((2 * ↑k + γ₁ + γ₂ + 1) + 2 * ↑(r - k)) * Real.Gamma (2 * ↑r + γ₁ + γ₂ + 1) := by
              rw [show 2 * (r : ℝ) + γ₁ + γ₂ + 2 = (2 * ↑r + γ₁ + γ₂ + 1) + 1 by ring,
                Real.Gamma_add_one h2r_ne]; congr 1; rw [hr_eq]; ring
            have hg_2r1 : Real.Gamma (2 * ↑r + γ₁ + γ₂ + 1) ≠ 0 := by
              rcases hr_pos with h1 | hne
              · have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                exact (Real.Gamma_pos_of_pos (by linarith)).ne'
              · rcases eq_or_ne r 0 with rfl | hne_r
                · exact Real.Gamma_ne_zero fun m hm ↦ by
                    cases m with
                    | zero => exact hne (by simpa using hm)
                    | succ m => push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
                · have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hne_r
                  exact (Real.Gamma_pos_of_pos (by linarith)).ne'
            have hg_rk : Real.Gamma (↑r + ↑k + γ₁ + γ₂ + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
              cases m with
              | zero => exact hrk_ne (by simpa using hm)
              | succ m =>
                have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
                have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
                push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
            have hprod_ne : ∏ t ∈ range (d + 1 + 1),
                ((2 * ↑k + γ₁ + γ₂ + 1) + ↑(r - k) + ↑t) ≠ 0 := by
              intro hz; apply hg_mr; rw [hgam_prod, hz, zero_mul]
            rw [hc, ite_eq_right h0, hgam_prod, hgam_2r,
              show k + (d + 1) - r = d + 1 - (r - k) by omega]
            field_simp [hg1, hg_r, hg_2r1, hg_rk, hprod_ne,
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
            have hg_2r1' : Real.Gamma ((r : ℝ) * 2 + γ₁ + γ₂ + 1) ≠ 0 := by
              rwa [mul_comm (r : ℝ) 2]
            field_simp [hg_2r1']; rw [← hbc]; ring
      rw [hsub_zero, ← mul_sum, sum_range_jacobi_cancel (2 * (k : ℝ) + γ₁ + γ₂ + 1)
          (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith) (d + 1) (Nat.succ_pos d),
        mul_zero]
  · rw [ite_eq_right (fun h ↦ hkm (by omega))]
    symm; exact sum_eq_zero fun r hr ↦ by
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicUnitJacobi hγ₁ hγ₂ r).trans_lt (by omega)),
        mul_zero]

end Jacobi

end Polynomial

end
