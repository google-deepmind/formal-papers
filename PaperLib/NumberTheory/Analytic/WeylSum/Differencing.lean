module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Iterated Weyl Differencing and Weyl's Inequality

This module establishes the $j$-fold Weyl differencing inequality for general integer-phase
exponential sums and deduces Weyl's dyadic-exponent minor-arc bound for degree-$k$ Weyl sums
$f_k(\alpha; P)$ together with the resulting power-saving estimate for complete modular sums
$S_k(q, a)$.

## Main declarations

- `CircleMethod.weyl_differencing_bound`: $j$-fold Weyl differencing inequality bounding
  $|T(\Phi; J)|^{2^j}$ by $(2P)^{2^j - j - 1}$ times the real part of the $j$-fold differenced
  exponential sum over $|h_r| < P$.
- `CircleMethod.exists_weyl_inequality`: Weyl's inequality for degree-$k$ polynomial exponential
  sums $f_k(\alpha; P)$ ($k \ge 2$) at reduced rational approximations $|\alpha - a/q| \le q^{-2}$,
  together with the consequent bound on complete modular sums $S_k(q, a)$.
-/

public section

namespace CircleMethod

/-! ### Iterated Weyl differencing and Weyl's inequality -/

private lemma shiftedInter_subset {j : ℕ} (J : Finset ℤ) (h : Fin j → ℤ) :
    shiftedInter J h ⊆ J := by rw [shiftedInter_def]; exact Finset.filter_subset _ J

private lemma shiftedInter_cons {j : ℕ} (J : Finset ℤ) (h₀ : ℤ) (h' : Fin j → ℤ) :
    shiftedInter (shiftedInter J (fun _ : Fin 1 ↦ h₀)) h' = shiftedInter J (Fin.cons h₀ h') := by
  ext m
  simp only [mem_shiftedInter_iff, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  constructor
  · intro hm ε
    have hsum : (∑ r : Fin (j + 1), if ε r then Fin.cons (α := fun _ ↦ ℤ) h₀ h' r else 0) =
        (∑ r : Fin j, if ε r.succ then h' r else 0) + (if ε 0 then h₀ else 0) := by
      rw [Fin.sum_univ_succ, add_comm]; simp
    rw [hsum, ← add_assoc]; exact hm (Fin.tail ε) (fun _ ↦ ε 0)
  · intro hm ε' ε₀
    let ε₁ : Fin (j + 1) → Bool := Fin.cons (α := fun _ ↦ Bool) (ε₀ 0) ε'
    let h₁ : Fin (j + 1) → ℤ := Fin.cons (α := fun _ ↦ ℤ) h₀ h'
    have hsum : m + (∑ r : Fin j, if ε' r then h' r else 0) + (if ε₀ 0 then h₀ else 0) =
        m + ∑ r : Fin (j + 1), if ε₁ r then h₁ r else 0 := by
      rw [Fin.sum_univ_succ]; simp only [ε₁, h₁, Fin.cons_zero, Fin.cons_succ]; ring
    rw [hsum]; exact hm ε₁

private lemma norm_phaseExpSum_sq_eq {P : ℕ} {J : Finset ℤ}
    (hJ : J ⊆ Finset.Icc 1 (P : ℤ)) (Φ : ℤ → ℝ) :
    ((‖phaseExpSum Φ J‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
        phaseExpSum (fwdDiff h₀ Φ) (shiftedInter J (fun _ : Fin 1 ↦ h₀)) := by
  have hnorm_sq : ((‖phaseExpSum Φ J‖ ^ 2 : ℝ) : ℂ) = star (phaseExpSum Φ J) * phaseExpSum Φ J := by
    rw [Complex.ofReal_pow, Complex.star_def, mul_comm, Complex.mul_conj']
  rw [hnorm_sq, phaseExpSum_def, star_sum, Finset.sum_mul]
  have hpair : ∀ m₁ ∈ J, star (stdExp (Φ m₁)) * (∑ m₂ ∈ J, stdExp (Φ m₂)) =
      ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
        if m₁ + h₀ ∈ J then stdExp (fwdDiff h₀ Φ m₁) else 0 := fun m₁ hm₁ ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_nbij (fun m₂ ↦ m₂ - m₁) ?_ ?_ ?_ ?_
    · intro m₂ hm₂
      have h₁ := Finset.mem_Icc.mp (hJ hm₁); have h₂ := Finset.mem_Icc.mp (hJ hm₂)
      rw [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by omega, by omega⟩, by simpa using hm₂⟩
    · intro a _ b _ heq; dsimp only at heq; omega
    · intro h₀ hh₀
      rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_filter] at hh₀
      exact ⟨m₁ + h₀, Finset.mem_coe.mpr hh₀.2, by omega⟩
    · intro m₂ _; rw [star_stdExp, ← stdExp_add, fwdDiff]
      exact congrArg stdExp (by rw [add_comm m₁, sub_add_cancel]; ring)
  rw [Finset.sum_congr rfl hpair, Finset.sum_comm]; refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  rw [← Finset.sum_filter, phaseExpSum_def]
  refine Finset.sum_congr (by
    ext m₁
    simp only [Finset.mem_filter, mem_shiftedInter_iff, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    exact ⟨fun ⟨hm₁, hadd⟩ ε ↦ by cases ε 0 <;> simp [hm₁, hadd],
      fun hall ↦ ⟨by simpa using hall (fun _ ↦ false), by simpa using hall (fun _ ↦ true)⟩⟩)
    fun _ _ ↦ rfl

private lemma pow_two_pow_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (j : ℕ) :
    (∑ x ∈ S, f x) ^ (2 ^ j) ≤ (S.card : ℝ) ^ (2 ^ j - 1) * ∑ x ∈ S, f x ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hcs : (∑ x ∈ S, f x ^ (2 ^ j)) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x ^ (2 ^ j)) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ f x ^ (2 ^ j))
    have hexp2 : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have hexp_eq : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by omega
    rw [hexp2, pow_mul]
    calc ((∑ x ∈ S, f x) ^ (2 ^ j)) ^ 2
        ≤ ((S.card : ℝ) ^ (2 ^ j - 1) * ∑ x ∈ S, f x ^ (2 ^ j)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg hf) _) ih 2
      _ = (S.card : ℝ) ^ (2 * (2 ^ j - 1)) * (∑ x ∈ S, f x ^ (2 ^ j)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ j - 1) 2]
      _ ≤ (S.card : ℝ) ^ (2 * (2 ^ j - 1)) * ((S.card : ℝ) * ∑ x ∈ S, (f x ^ (2 ^ j)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (S.card : ℝ) ^ (2 ^ (j + 1) - 1) * ∑ x ∈ S, f x ^ (2 ^ j * 2) := by
          rw [← mul_assoc, ← pow_succ, hexp_eq]
          congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [← pow_mul]

private lemma two_pow_ge_succ (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow; have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    omega

/-- Iterated Weyl differencing bound: for $j \ge 1$ and $J \subseteq \{1, \dots, P\}$, the
$2^j$-th power of $|T(\Phi; J)|$ is bounded by $(2P)^{2^j - j - 1}$ times the real part of the
$j$-fold differenced exponential sums over $|h_r| < P$. -/
theorem weyl_differencing_bound {P j : ℕ} (hj : 1 ≤ j) {J : Finset ℤ}
    (hJ : J ⊆ Finset.Icc 1 (P : ℤ)) (Φ : ℤ → ℝ) :
    ‖phaseExpSum Φ J‖ ^ (2 ^ j) ≤
      ((2 * P : ℝ) ^ (2 ^ j - j - 1)) *
        (∑ h ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P),
          ∑ m ∈ shiftedInter J h, stdExp (iterFwdDiff h Φ m)).re := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d generalizing J Φ with
  | zero =>
    simp only [Nat.add_zero]; have hre := congrArg Complex.re (norm_phaseExpSum_sq_eq hJ Φ)
    simp only [Complex.ofReal_re] at hre
    change ‖phaseExpSum Φ J‖ ^ 2 ≤
      ((2 * P : ℝ) ^ 0) *
        (∑ h ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Ioo (-(P : ℤ)) P),
          ∑ m ∈ shiftedInter J h, stdExp (iterFwdDiff h Φ m)).re
    rw [pow_zero, one_mul, hre]; refine le_of_eq (congrArg Complex.re ?_)
    refine Finset.sum_nbij (fun h₀ _ ↦ h₀) (fun h₀ hh₀ ↦ by simp [hh₀])
      (fun a _ b _ heq ↦ congrFun heq 0) ?_ fun _ _ ↦ by rw [phaseExpSum_def]; simp
    intro h hh; rw [Set.mem_image]; rw [Finset.mem_coe, Fintype.mem_piFinset] at hh
    exact ⟨h 0, Finset.mem_coe.mpr (hh 0), by ext i; rw [Subsingleton.elim i 0]⟩
  | succ d ih =>
    set j₀ : ℕ := 1 + d; have hj₀ : 1 ≤ j₀ := Nat.le_add_right 1 d
    have hsq_norm : ‖phaseExpSum Φ J‖ ^ 2 ≤ ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
        ‖phaseExpSum (fwdDiff h₀ Φ) (shiftedInter J (fun _ : Fin 1 ↦ h₀))‖ := by
      have h := congrArg norm (norm_phaseExpSum_sq_eq hJ Φ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      exact h.trans_le (norm_sum_le _ _)
    have hcard_le : ((Finset.Ioo (-(P : ℤ)) (P : ℤ)).card : ℝ) ≤ 2 * P := by
      rw [Int.card_Ioo]
      exact_mod_cast (show ((P : ℤ) - -(P : ℤ) - 1).toNat ≤ 2 * P by omega)
    have hpow_step : ‖phaseExpSum Φ J‖ ^ (2 ^ (j₀ + 1)) ≤ (2 * (P : ℝ)) ^ (2 ^ j₀ - 1) *
        ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
          ‖phaseExpSum (fwdDiff h₀ Φ) (shiftedInter J (fun _ : Fin 1 ↦ h₀))‖ ^ (2 ^ j₀) := by
      rw [show 2 ^ (j₀ + 1) = 2 * 2 ^ j₀ by ring, pow_mul]
      calc (‖phaseExpSum Φ J‖ ^ 2) ^ (2 ^ j₀)
          ≤ ((Finset.Ioo (-(P : ℤ)) (P : ℤ)).card : ℝ) ^ (2 ^ j₀ - 1) *
              ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
                ‖phaseExpSum (fwdDiff h₀ Φ) (shiftedInter J (fun _ : Fin 1 ↦ h₀))‖ ^ (2 ^ j₀) :=
            (pow_le_pow_left₀ (by positivity) hsq_norm _).trans
              (pow_two_pow_sum_le _ _ (fun _ _ ↦ norm_nonneg _) j₀)
        _ ≤ (2 * (P : ℝ)) ^ (2 ^ j₀ - 1) * ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
              ‖phaseExpSum (fwdDiff h₀ Φ) (shiftedInter J (fun _ : Fin 1 ↦ h₀))‖ ^ (2 ^ j₀) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le _)
              (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hsum_ih : ∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
          ‖phaseExpSum (fwdDiff h₀ Φ) (shiftedInter J (fun _ : Fin 1 ↦ h₀))‖ ^ (2 ^ j₀) ≤
        ((2 * (P : ℝ)) ^ (2 ^ j₀ - j₀ - 1)) * (∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
          ∑ h' ∈ Fintype.piFinset (fun _ : Fin j₀ ↦ Finset.Ioo (-(P : ℤ)) P),
            ∑ m ∈ shiftedInter J (Fin.cons h₀ h'),
              stdExp (iterFwdDiff (Fin.cons h₀ h') Φ m)).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h₀ _ ↦
        (ih ((shiftedInter_subset J _).trans hJ) (fwdDiff h₀ Φ) hj₀).trans (le_of_eq ?_)
      congr 2
      exact Finset.sum_congr rfl fun h' _ ↦ by rw [shiftedInter_cons, iterFwdDiff_succ]; simp
    have hpi_reindex : (∑ h₀ ∈ Finset.Ioo (-(P : ℤ)) P,
        ∑ h' ∈ Fintype.piFinset (fun _ : Fin j₀ ↦ Finset.Ioo (-(P : ℤ)) P),
          ∑ m ∈ shiftedInter J (Fin.cons h₀ h'), stdExp (iterFwdDiff (Fin.cons h₀ h') Φ m)) =
        ∑ h ∈ Fintype.piFinset (fun _ : Fin (j₀ + 1) ↦ Finset.Ioo (-(P : ℤ)) P),
          ∑ m ∈ shiftedInter J h, stdExp (iterFwdDiff h Φ m) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun p : ℤ × (Fin j₀ → ℤ) ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro p hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
        exact fun r ↦ Fin.cases (by simpa using hp.1) (fun i ↦ by simpa using hp.2 i) r
      · intro p₁ _ p₂ _ heq; dsimp only at heq
        exact Prod.ext (by simpa using congrFun heq 0) (by ext i; simpa using congrFun heq i.succ)
      · intro h hh
        rw [Set.mem_image]; rw [Finset.mem_coe, Fintype.mem_piFinset] at hh
        exact ⟨(h 0, Fin.tail h), Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨hh 0, Fintype.mem_piFinset.mpr fun i ↦ hh i.succ⟩), Fin.cons_self_tail h⟩
    have hexp_comb : (2 ^ j₀ - 1) + (2 ^ j₀ - j₀ - 1) = 2 ^ (j₀ + 1) - (j₀ + 1) - 1 := by
      have hge := two_pow_ge_succ j₀; have h2 : 2 ^ (j₀ + 1) = 2 ^ j₀ + 2 ^ j₀ := by ring
      omega
    have hcomb := hpow_step.trans
      (mul_le_mul_of_nonneg_left hsum_ih (by positivity : 0 ≤ (2 * (P : ℝ)) ^ (2 ^ j₀ - 1)))
    rw [← mul_assoc, ← pow_add, hexp_comb, hpi_reindex] at hcomb
    exact (show 1 + (d + 1) = j₀ + 1 by dsimp [j₀]; omega).symm ▸ hcomb

/-! ### Polynomial forward differences and Weyl's inequality -/

private lemma iterFwdDiff_add {j : ℕ} (h : Fin j → ℤ) (Φ₁ Φ₂ : ℤ → ℝ) :
    iterFwdDiff h (fun m ↦ Φ₁ m + Φ₂ m) = fun m ↦ iterFwdDiff h Φ₁ m + iterFwdDiff h Φ₂ m := by
  induction j generalizing Φ₁ Φ₂ with
  | zero => simp
  | succ j ih =>
    rw [iterFwdDiff_succ, iterFwdDiff_succ, iterFwdDiff_succ,
      show fwdDiff (h 0) (fun m ↦ Φ₁ m + Φ₂ m) = fun m ↦ fwdDiff (h 0) Φ₁ m + fwdDiff (h 0) Φ₂ m
        by ext m; simp [fwdDiff]; ring]
    exact ih (Fin.tail h) (fwdDiff (h 0) Φ₁) (fwdDiff (h 0) Φ₂)

private lemma iterFwdDiff_const_mul {j : ℕ} (h : Fin j → ℤ) (c : ℝ) (Φ : ℤ → ℝ) :
    iterFwdDiff h (fun m ↦ c * Φ m) = fun m ↦ c * iterFwdDiff h Φ m := by
  induction j generalizing Φ with
  | zero => simp
  | succ j ih =>
    rw [iterFwdDiff_succ, iterFwdDiff_succ,
      show fwdDiff (h 0) (fun m ↦ c * Φ m) = fun m ↦ c * fwdDiff (h 0) Φ m
        by ext m; simp [fwdDiff]; ring]
    exact ih (Fin.tail h) (fwdDiff (h 0) Φ)

private lemma iterFwdDiff_zero_phase {j : ℕ} (h : Fin j → ℤ) :
    iterFwdDiff h (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterFwdDiff_succ, show fwdDiff (h 0) (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) by ext; simp]
    exact ih (Fin.tail h)

private lemma iterFwdDiff_finset_sum {ι : Type*} {j : ℕ} (h : Fin j → ℤ) (s : Finset ι)
    (f : ι → ℤ → ℝ) :
    iterFwdDiff h (fun m ↦ ∑ i ∈ s, f i m) = fun m ↦ ∑ i ∈ s, iterFwdDiff h (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using iterFwdDiff_zero_phase h
  | insert a s ha ih =>
    have hins : (fun m ↦ ∑ i ∈ insert a s, f i m) = fun m ↦ f a m + ∑ i ∈ s, f i m :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hins, iterFwdDiff_add, ih]
    ext m
    exact (Finset.sum_insert (f := fun i ↦ iterFwdDiff h (f i) m) ha).symm

private lemma fwdDiff_int_pow (h₀ : ℤ) (d : ℕ) :
    fwdDiff h₀ (fun m : ℤ ↦ (m : ℝ) ^ d) =
      fun m : ℤ ↦ ∑ r ∈ Finset.range d, ((d.choose r : ℝ) * (h₀ : ℝ) ^ (d - r)) * (m : ℝ) ^ r := by
  ext m
  rw [fwdDiff, show ((m + h₀ : ℤ) : ℝ) = (m : ℝ) + (h₀ : ℝ) by push_cast; rfl,
    add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma iterFwdDiff_pow_lt {j d : ℕ} (hd : d < j) (h : Fin j → ℤ) :
    iterFwdDiff h (fun m : ℤ ↦ (m : ℝ) ^ d) = fun _ ↦ 0 := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    rw [iterFwdDiff_succ, fwdDiff_int_pow, iterFwdDiff_finset_sum]
    ext m
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [iterFwdDiff_const_mul, ih (by rw [Finset.mem_range] at hr; omega) (Fin.tail h)]; simp

private lemma iterFwdDiff_pow_eq_const (j : ℕ) (h : Fin j → ℤ) :
    iterFwdDiff h (fun m : ℤ ↦ (m : ℝ) ^ j) =
      fun _ ↦ (j.factorial : ℝ) * ∏ r : Fin j, (h r : ℝ) := by
  induction j with
  | zero => ext m; simp
  | succ j ih =>
    rw [iterFwdDiff_succ, fwdDiff_int_pow, iterFwdDiff_finset_sum]
    ext m
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [zero_add, iterFwdDiff_const_mul, ih (Fin.tail h)]
      simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, Nat.factorial_succ,
        Fin.prod_univ_succ]
      change _ = _ * ((h 0 : ℝ) * ∏ r : Fin j, (Fin.tail h r : ℝ))
      push_cast; ring
    · intro r hr
      rw [iterFwdDiff_const_mul, iterFwdDiff_pow_lt (Finset.mem_range.mp hr) (Fin.tail h)]; simp

private lemma iterFwdDiff_pow_succ (j : ℕ) (h : Fin j → ℤ) :
    ∃ c : ℝ, ∀ m : ℤ, iterFwdDiff h (fun n : ℤ ↦ (n : ℝ) ^ (j + 1)) m =
      ((j + 1).factorial : ℝ) * (∏ r : Fin j, (h r : ℝ)) * (m : ℝ) + c := by
  induction j with
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨c₁, hc₁⟩ := ih (Fin.tail h)
    refine ⟨((j + 2 : ℕ) : ℝ) * (h 0 : ℝ) * c₁ + (((j + 2).choose j : ℕ) : ℝ) * (h 0 : ℝ) ^ 2 *
      ((j.factorial : ℝ) * ∏ r : Fin j, (Fin.tail h r : ℝ)), fun m ↦ ?_⟩
    have hfun := congrFun (iterFwdDiff_succ h (fun n : ℤ ↦ (n : ℝ) ^ (j + 2))) m
    rw [hfun, fwdDiff_int_pow, iterFwdDiff_finset_sum]; dsimp only
    rw [show j + 2 = (j + 1) + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero]
    · rw [zero_add, iterFwdDiff_const_mul, iterFwdDiff_const_mul, iterFwdDiff_pow_eq_const j]
      dsimp only
      rw [hc₁ m, show j + 1 + 1 - (j + 1) = 1 by omega, show j + 1 + 1 - j = 2 by omega,
        show (j + 1 + 1).choose (j + 1) = j + 2 by simp, pow_one,
        show (j + 1 + 1).factorial = (j + 2) * (j + 1).factorial from
          Nat.factorial_succ (j + 1), Fin.prod_univ_succ]
      change _ = (((j + 2) * (j + 1).factorial : ℕ) : ℝ) *
        ((h 0 : ℝ) * ∏ r : Fin j, (Fin.tail h r : ℝ)) * (m : ℝ) + _
      push_cast; ring
    · intro r hr
      rw [iterFwdDiff_const_mul, iterFwdDiff_pow_lt (Finset.mem_range.mp hr) (Fin.tail h)]; simp

private lemma norm_sum_shiftedInter_Icc_le {j : ℕ} (P : ℕ) (h : Fin j → ℤ) (β c : ℝ) :
    ‖∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h, stdExp ((m : ℝ) * β + c)‖ ≤
      Real.expSumCap (P : ℝ) β := by
  set S : (Fin j → Bool) → ℤ := fun ε ↦ ∑ r : Fin j, if ε r then h r else 0
  set A : ℤ := Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin j → Bool ↦ 1 - S ε)
  set B : ℤ := Finset.univ.inf' Finset.univ_nonempty (fun ε : Fin j → Bool ↦ (P : ℤ) - S ε)
  have hS0 : S (fun _ ↦ false) = 0 := by simp [S]
  have hA1 : 1 ≤ A := by
    simpa [hS0] using Finset.le_sup' (fun ε : Fin j → Bool ↦ 1 - S ε)
      (Finset.mem_univ (fun _ ↦ false))
  have hBP : B ≤ P := by
    simpa [hS0] using Finset.inf'_le (fun ε : Fin j → Bool ↦ (P : ℤ) - S ε)
      (Finset.mem_univ (fun _ ↦ false))
  have hset : shiftedInter (Finset.Icc 1 (P : ℤ)) h = Finset.Ioc (A - 1) B := by
    ext m
    rw [mem_shiftedInter_iff, Finset.mem_Ioc, show A - 1 < m ↔ A ≤ m by omega,
      show (A ≤ m ↔ ∀ ε : Fin j → Bool, 1 - S ε ≤ m) by simp [A],
      show (m ≤ B ↔ ∀ ε : Fin j → Bool, m ≤ (P : ℤ) - S ε) by simp [B]]
    exact ⟨fun hall ↦ ⟨fun ε ↦ by have := (Finset.mem_Icc.mp (hall ε)).1; dsimp [S]; omega,
        fun ε ↦ by have := (Finset.mem_Icc.mp (hall ε)).2; dsimp [S]; omega⟩,
      fun ⟨h₁, h₂⟩ ε ↦ Finset.mem_Icc.mpr
        ⟨by have := h₁ ε; dsimp [S] at this; omega, by have := h₂ ε; dsimp [S] at this; omega⟩⟩
  rw [hset, show ∑ m ∈ Finset.Ioc (A - 1) B, stdExp ((m : ℝ) * β + c) =
      (∑ m ∈ Finset.Ioc (A - 1) B, stdExp ((m : ℝ) * β)) * stdExp c by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ stdExp_add _ _,
    norm_mul, norm_stdExp, mul_one]
  rcases le_or_gt (A - 1) B with hAB | hBA
  · exact (norm_sum_Ioc_stdExp_le_expSumCap hAB β).trans
      (Real.expSumCap_mono_left (by exact_mod_cast (show B - (A - 1) ≤ P by omega)) β)
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hBA.le), Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg (Nat.cast_nonneg P) β

private lemma int_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Int.natAbs_mul, ih, Finset.prod_insert ha]

private lemma card_piFinset_zero_prod_le {j : ℕ} (P : ℕ) :
    (((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).filter
        fun h ↦ (∏ r : Fin j, (h r).natAbs) = 0).card : ℝ) ≤
      (j : ℝ) * (2 * (P : ℝ)) ^ (j - 1) := by
  set T : Fin j → Finset (Fin j → ℤ) := fun r₀ ↦
    Fintype.piFinset fun r : Fin j ↦ if r = r₀ then ({0} : Finset ℤ) else Finset.Ioo (-(P : ℤ)) P
  have hsub : ((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).filter
      fun h ↦ (∏ r : Fin j, (h r).natAbs) = 0) ⊆ Finset.univ.biUnion T := by
    intro h hh
    rw [Finset.mem_filter, Fintype.mem_piFinset, Finset.prod_eq_zero_iff] at hh
    rcases hh with ⟨hh_mem, r₀, _, hr₀⟩
    refine Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ r₀, Fintype.mem_piFinset.mpr fun r ↦ ?_⟩
    split_ifs with heq
    · subst heq; simpa using Int.natAbs_eq_zero.mp hr₀
    · exact hh_mem r
  have hcard_Ioo : (Finset.Ioo (-(P : ℤ)) (P : ℤ)).card ≤ 2 * P := by rw [Int.card_Ioo]; omega
  have hT_le : ∀ r₀ : Fin j, (T r₀).card ≤ (2 * P) ^ (j - 1) := fun r₀ ↦ by
    dsimp [T]
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [↓reduceIte, Finset.card_singleton, one_mul]
    have hprod_eq : ∏ x ∈ Finset.univ.erase r₀,
        (if x = r₀ then ({0} : Finset ℤ) else Finset.Ioo (-(P : ℤ)) P).card =
        (Finset.Ioo (-(P : ℤ)) (P : ℤ)).card ^ (j - 1) :=
      (Finset.prod_congr (g := fun _ ↦ (Finset.Ioo (-(P : ℤ)) (P : ℤ)).card) rfl fun x hx ↦ by
        simp [Finset.ne_of_mem_erase hx]).trans
        (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin])
    exact hprod_eq ▸ Nat.pow_le_pow_left hcard_Ioo (j - 1)
  exact_mod_cast (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun r₀ _ ↦ hT_le r₀).trans_eq (by simp)))

private lemma card_fiber_natAbs_prod_le {j k P n : ℕ} (hn : n ≠ 0) :
    ((((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).filter
        fun h ↦ k.factorial * (∏ r : Fin j, (h r).natAbs) = n).card : ℕ) : ℝ) ≤
      (2 * (n.divisors.card : ℝ)) ^ j := by
  classical
  set D : Finset ℤ := n.divisors.image Nat.cast ∪ n.divisors.image (fun d : ℕ ↦ -(d : ℤ))
  have hD_card : D.card ≤ 2 * n.divisors.card :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans_eq (by omega))
  have hsub : ((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).filter
      fun h ↦ k.factorial * (∏ r : Fin j, (h r).natAbs) = n) ⊆ Fintype.piFinset fun _ ↦ D := by
    intro h hh; rw [Finset.mem_filter] at hh; rw [Fintype.mem_piFinset]; intro r
    have hdvd_prod : (h r).natAbs ∣ ∏ i : Fin j, (h i).natAbs :=
      Finset.dvd_prod_of_mem (fun i : Fin j ↦ (h i).natAbs) (Finset.mem_univ r)
    have hdvd_n : (h r).natAbs ∣ n := by rw [← hh.2]; exact hdvd_prod.trans (dvd_mul_left _ _)
    have hmem_div : (h r).natAbs ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd_n, hn⟩
    dsimp [D]; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases Int.natAbs_eq (h r) with hpos | hneg
    · exact Or.inl ⟨(h r).natAbs, hmem_div, hpos.symm⟩
    · exact Or.inr ⟨(h r).natAbs, hmem_div, hneg.symm⟩
  have hnat : ((Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).filter
      fun h ↦ k.factorial * (∏ r : Fin j, (h r).natAbs) = n).card ≤ (2 * n.divisors.card) ^ j :=
    (Finset.card_le_card hsub).trans ((by simp [Fintype.card_piFinset] : _ = D.card ^ j).trans_le
      (Nat.pow_le_pow_left hD_card j))
  exact_mod_cast hnat

private lemma one_add_log_le_rpow {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    1 + Real.log q ≤ (1 + δ⁻¹) * (q : ℝ) ^ δ := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrpow1 : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow (Nat.one_le_cast.mpr hq) hδ.le
  have hlog : δ * Real.log q ≤ (q : ℝ) ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos δ)
    rw [Real.log_rpow hq_pos] at h1; linarith
  have hlog_div : Real.log q ≤ δ⁻¹ * (q : ℝ) ^ δ := by
    simpa [div_eq_inv_mul] using (le_div_iff₀' hδ).mpr hlog
  nlinarith

private lemma weyl_fiber_sum_le {j k P : ℕ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hP : 1 ≤ P)
    {C_div : ℝ} (hC_div_pos : 0 < C_div)
    (hC_div : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ₁) (α : ℝ) :
    ∑ h ∈ (Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P).filter
        (fun h ↦ (∏ r : Fin j, (h r).natAbs) ≠ 0),
      Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) ≤
    ((2 * C_div) ^ j * (k.factorial : ℝ) ^ ((j : ℝ) * δ₁)) *
      (P : ℝ) ^ ((j : ℝ) * ((j : ℝ) * δ₁)) *
      ∑ n ∈ Finset.Icc 1 (k.factorial * P ^ j), Real.expSumCap (P : ℝ) ((n : ℝ) * α) := by
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  set S₁ : Finset (Fin j → ℤ) := Box.filter fun h ↦ (∏ r : Fin j, (h r).natAbs) ≠ 0
  set M : ℕ := k.factorial * P ^ j; have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hmaps : ∀ h ∈ S₁, k.factorial * (∏ r : Fin j, (h r).natAbs) ∈ Finset.Icc 1 M := fun h hh ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hh
    have hle : ∏ r : Fin j, (h r).natAbs ≤ P ^ j := by
      have hcoord : ∀ r ∈ (Finset.univ : Finset (Fin j)), (h r).natAbs ≤ P := fun r _ ↦ by
        have hr := Finset.mem_Ioo.mp (hh.1 r); rcases Int.natAbs_eq (h r) with hp | hn <;> omega
      calc ∏ r : Fin j, (h r).natAbs ≤ ∏ _r : Fin j, P := Finset.prod_le_prod hcoord
        _ = P ^ j := by simp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.factorial_pos k) (Nat.pos_of_ne_zero hh.2),
      Nat.mul_le_mul_left k.factorial hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn; have hn_ne : n ≠ 0 := Nat.ne_zero_of_lt hn.1
  set F_n : Finset (Fin j → ℤ) := S₁.filter fun h ↦ k.factorial * (∏ r : Fin j, (h r).natAbs) = n
  have hconst : ∑ h ∈ F_n,
      Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) =
      (F_n.card : ℝ) * Real.expSumCap (P : ℝ) ((n : ℝ) * α) := by
    rw [Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2],
      Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq : F_n = Box.filter fun h ↦ k.factorial * (∏ r : Fin j, (h r).natAbs) = n := by
    ext h; simp only [F_n, S₁, Finset.mem_filter]
    exact ⟨fun ⟨⟨hB, _⟩, heq⟩ ↦ ⟨hB, heq⟩,
      fun ⟨hB, heq⟩ ↦ ⟨⟨hB, fun h0 ↦ hn_ne (by rw [h0, mul_zero] at heq; exact heq.symm)⟩, heq⟩⟩
  have hn_rpow : (n : ℝ) ^ δ₁ ≤ (M : ℝ) ^ δ₁ :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn.2) hδ₁.le
  have hM_rpow : ((M : ℝ) ^ δ₁) ^ j =
      (k.factorial : ℝ) ^ ((j : ℝ) * δ₁) * (P : ℝ) ^ ((j : ℝ) * ((j : ℝ) * δ₁)) := by
    rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (Nat.cast_nonneg M), mul_comm δ₁ (j : ℝ),
      show (M : ℝ) = (k.factorial : ℝ) * (P : ℝ) ^ j by dsimp [M]; push_cast; rfl,
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast (P : ℝ) j,
      ← Real.rpow_mul hP_pos.le]
  have hnn : 0 ≤ 2 * (C_div * (n : ℝ) ^ δ₁) :=
    mul_nonneg zero_le_two (mul_nonneg hC_div_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hfib_le :
      (((Box.filter fun h ↦ k.factorial * (∏ r : Fin j, (h r).natAbs) = n).card : ℕ) : ℝ) ≤
      ((2 * C_div) ^ j * (k.factorial : ℝ) ^ ((j : ℝ) * δ₁)) *
        (P : ℝ) ^ ((j : ℝ) * ((j : ℝ) * δ₁)) :=
    (card_fiber_natAbs_prod_le hn_ne).trans
      ((pow_le_pow_left₀ (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (hC_div n) zero_le_two) j).trans
        ((pow_le_pow_left₀ hnn
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_rpow hC_div_pos.le) zero_le_two)
          j).trans_eq (by rw [← mul_assoc, mul_pow, hM_rpow]; ring)))
  rw [hconst, hfilt_eq]
  exact mul_le_mul_of_nonneg_right hfib_le (Real.expSumCap_nonneg hP_pos.le _)

private lemma weyl_cap_sum_le {k P q : ℕ} {a : ℤ} {α ε : ℝ}
    (hk : 2 ≤ k) (hP : 1 ≤ P) (hq : 1 ≤ q) (hqPk : q ≤ P ^ k) (hε : 0 < ε)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ n ∈ Finset.Icc 1 (k.factorial * P ^ (k - 1)), Real.expSumCap (P : ℝ) ((n : ℝ) * α) ≤
      (4 * (1 + (((2 ^ (k - 1) : ℕ) : ℝ) * ε / (2 * (k : ℝ)))⁻¹)) *
        (3 * (k.factorial : ℝ) + 1) *
        (P : ℝ) ^ ((k : ℝ) + ((2 ^ (k - 1) : ℕ) : ℝ) * ε / 2) *
        ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) := by
  set j : ℕ := k - 1
  have hj1 : 1 ≤ j := by omega
  have hjk : j + 1 = k := by omega
  set K₀ : ℕ := 2 ^ j; set δ₂ : ℝ := (K₀ : ℝ) * ε / (2 * (k : ℝ))
  have hδ₂ : 0 < δ₂ := by positivity
  set B_log : ℝ := 4 * (1 + δ₂⁻¹); set M : ℕ := k.factorial * P ^ j
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.factorial_pos k) (pow_pos hP j)
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP; have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hk_pos : (0 : ℝ) < k := by positivity
  set W : ℝ := (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k
  have hrec := sum_Icc_expSumCap_const_le hq hM1 hP_pos.le hcop hα
  have hlogq : 1 + Real.log q ≤ (1 + δ₂⁻¹) * (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) := by
    have hqPkR : (q : ℝ) ≤ (P : ℝ) ^ k := by exact_mod_cast hqPk
    have hqP : (q : ℝ) ^ δ₂ ≤ (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) :=
      (Real.rpow_le_rpow hq_pos.le hqPkR hδ₂.le).trans_eq (by
        rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_mul hP_pos.le,
          show (k : ℝ) * δ₂ = (K₀ : ℝ) * ε / 2 by dsimp [δ₂]; field_simp [hk_pos.ne']])
    exact (one_add_log_le_rpow hq hδ₂).trans (mul_le_mul_of_nonneg_left hqP (by positivity))
  have h2P_bound : 2 * (P : ℝ) + 4 * (q : ℝ) * (1 + Real.log q) ≤
      B_log * ((P : ℝ) + q) * (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) := by
    have hr1 : 1 ≤ (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) := Real.one_le_rpow hP1 (by positivity)
    have hB2 : 2 ≤ B_log := by dsimp [B_log]; linarith [inv_pos.mpr hδ₂]
    have h1 : 2 * (P : ℝ) ≤ B_log * (P : ℝ) * (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) :=
      (by nlinarith : 2 * (P : ℝ) ≤ B_log * (P : ℝ) * 1).trans
        (mul_le_mul_of_nonneg_left hr1 (by positivity))
    have h2 : 4 * (q : ℝ) * (1 + Real.log q) ≤
        B_log * (q : ℝ) * (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) :=
      (mul_le_mul_of_nonneg_left hlogq (by positivity)).trans_eq (by dsimp [B_log]; ring)
    linarith
  have hprod_W : (3 * (M : ℝ) / q + 1) * ((P : ℝ) + q) ≤
      (3 * (k.factorial : ℝ) + 1) * (P : ℝ) ^ k * W := by
    have hM_eq : (M : ℝ) = (k.factorial : ℝ) * (P : ℝ) ^ j := by dsimp [M]; push_cast; rfl
    have hPjP : (P : ℝ) ^ j * P = (P : ℝ) ^ k := by rw [← pow_succ, hjk]
    have hP_le_Pj : (P : ℝ) ≤ (P : ℝ) ^ j := le_self_pow₀ hP1 (Nat.ne_zero_of_lt hj1)
    have hlhs : (3 * (M : ℝ) / q + 1) * ((P : ℝ) + q) =
        3 * (k.factorial : ℝ) * ((P : ℝ) ^ k * (q : ℝ)⁻¹) +
          3 * (k.factorial : ℝ) * (P : ℝ) ^ j + P + q := by
      rw [hM_eq, show (3 * ((k.factorial : ℝ) * (P : ℝ) ^ j) / q + 1) * ((P : ℝ) + q) =
          3 * (k.factorial : ℝ) * (((P : ℝ) ^ j * P) / q) +
            3 * (k.factorial : ℝ) * ((P : ℝ) ^ j * q / q) + P + q by ring,
        hPjP, mul_div_cancel_right₀ _ hq_pos.ne', div_eq_mul_inv]
    have hrhs : (3 * (k.factorial : ℝ) + 1) * (P : ℝ) ^ k * W =
        (3 * (k.factorial : ℝ) + 1) * ((P : ℝ) ^ k * (q : ℝ)⁻¹) +
          3 * (k.factorial : ℝ) * (P : ℝ) ^ j + (P : ℝ) ^ j +
          (3 * (k.factorial : ℝ) + 1) * q := by
      dsimp [W]
      have hPk_inv : (P : ℝ) ^ k * (P : ℝ)⁻¹ = (P : ℝ) ^ j := by
        rw [← hPjP, mul_assoc, mul_inv_cancel₀ hP_pos.ne', mul_one]
      rw [show (3 * (k.factorial : ℝ) + 1) * (P : ℝ) ^ k *
          ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) =
          (3 * (k.factorial : ℝ) + 1) * ((P : ℝ) ^ k * (q : ℝ)⁻¹) +
            (3 * (k.factorial : ℝ) + 1) * ((P : ℝ) ^ k * (P : ℝ)⁻¹) +
            (3 * (k.factorial : ℝ) + 1) * ((P : ℝ) ^ k * ((q : ℝ) / (P : ℝ) ^ k)) by ring,
        hPk_inv, mul_div_cancel₀ _ (pow_ne_zero k hP_pos.ne')]
      ring
    rw [hlhs, hrhs]
    nlinarith [show (0 : ℝ) ≤ k.factorial from Nat.cast_nonneg _,
      show 0 ≤ (P : ℝ) ^ k * (q : ℝ)⁻¹ by positivity]
  have hPk_rpow : (P : ℝ) ^ k * (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) =
      (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε / 2) := by
    rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_add hP_pos]
  have hB3_nn : 0 ≤ B_log := by dsimp [B_log]; positivity
  exact (hrec.trans (mul_le_mul_of_nonneg_left h2P_bound (by positivity))).trans
    ((by ring : _ = B_log * ((3 * (M : ℝ) / q + 1) * ((P : ℝ) + q)) *
      (P : ℝ) ^ ((K₀ : ℝ) * ε / 2)).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_W hB3_nn)
        (by positivity)).trans_eq (by rw [← hPk_rpow]; ring)))

private lemma weyl_pow_bound_of_q_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (P q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ q → q ≤ P ^ k → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖weylSum k P α‖ ^ (2 ^ (k - 1)) ≤ C₁ * (P : ℝ) ^ ((2 ^ (k - 1) : ℕ) * (1 + ε)) *
          ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) := by
  set j : ℕ := k - 1
  have hj1 : 1 ≤ j := by omega
  have hjk : j + 1 = k := by omega
  set K₀ : ℕ := 2 ^ j; have hK₀_ge_k : k ≤ K₀ := hjk ▸ two_pow_ge_succ j
  have hj_pos : (0 : ℝ) < j := by positivity
  set δ₁ : ℝ := (K₀ : ℝ) * ε / (2 * (j : ℝ) ^ 2); set δ₂ : ℝ := (K₀ : ℝ) * ε / (2 * (k : ℝ))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := TauCeti.exists_pos_card_divisors_le_rpow hδ₁
  set A_div : ℝ := (2 * C_div) ^ j * (k.factorial : ℝ) ^ ((j : ℝ) * δ₁)
  set B_log : ℝ := 4 * (1 + δ₂⁻¹)
  set C_sum : ℝ := (j : ℝ) * (2 : ℝ) ^ (j - 1) + A_div * B_log * (3 * (k.factorial : ℝ) + 1)
  set C₁ : ℝ := max 1 ((2 : ℝ) ^ (K₀ - k) * C_sum)
  refine ⟨C₁, le_max_left _ _, fun P q a α hP hq hqPk hcop hα ↦ ?_⟩
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP; have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set W : ℝ := (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k; have hW_pos : 0 < W := by positivity
  set Φ : ℤ → ℝ := fun m ↦ α * (m : ℝ) ^ k
  have hweyl_eq : weylSum k P α = phaseExpSum Φ (Finset.Icc 1 (P : ℤ)) := by
    rw [weylSum_def, phaseExpSum_def]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm ⊢; exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_ fun m _ ↦ by simp [Φ]
    intro z hz; rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  have hdiff := weyl_differencing_bound (P := P) hj1 (Finset.Subset.refl _) Φ
  rw [← hweyl_eq] at hdiff
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  have hinner_cap : ∀ h ∈ Box,
      ‖∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h, stdExp (iterFwdDiff h Φ m)‖ ≤
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) := by
    intro h _; obtain ⟨c_h, hc_h⟩ := iterFwdDiff_pow_succ j h
    have hlin : ∀ m : ℤ, iterFwdDiff h Φ m =
        (m : ℝ) * (((k.factorial : ℤ) * ∏ r : Fin j, h r : ℤ) * α) + α * c_h := fun m ↦ by
      have h1 := congrFun (iterFwdDiff_const_mul h α (fun n : ℤ ↦ (n : ℝ) ^ (j + 1))) m
      rw [show Φ = fun n : ℤ ↦ α * (n : ℝ) ^ (j + 1) by simp [Φ, hjk], h1, hc_h m, hjk]
      push_cast; ring
    simp_rw [hlin]; refine (norm_sum_shiftedInter_Icc_le P h _ (α * c_h)).trans (le_of_eq ?_)
    set Z : ℤ := (k.factorial : ℤ) * ∏ r : Fin j, h r
    have hZ_abs : Z.natAbs = k.factorial * ∏ r : Fin j, (h r).natAbs := by
      dsimp [Z]; rw [Int.natAbs_mul, Int.natAbs_natCast, int_natAbs_prod]
    rw [← hZ_abs]; set mZ : ℕ := Z.natAbs; rcases Int.natAbs_eq Z with hpos | hneg
    · have hcastZ : (Z : ℝ) = (mZ : ℝ) :=
        (congrArg Int.cast hpos).trans (Int.cast_natCast mZ)
      rw [hcastZ]
    · have hcastZ : (Z : ℝ) = -(mZ : ℝ) :=
        (congrArg Int.cast hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
      rw [hcastZ, neg_mul, Real.expSumCap_neg_right]
  set S₀ : Finset (Fin j → ℤ) := Box.filter fun h ↦ (∏ r : Fin j, (h r).natAbs) = 0
  set S₁ : Finset (Fin j → ℤ) := Box.filter fun h ↦ (∏ r : Fin j, (h r).natAbs) ≠ 0
  have hBox_union : Box = S₀ ∪ S₁ := by
    ext h; simp only [Box, S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hBox_disj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun _ h₀ h₁ ↦
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₀).2
  have hS₀_bound : ∑ h ∈ S₀,
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) ≤
      ((j : ℝ) * (2 : ℝ) ^ (j - 1)) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
    have hK₀_pos : (0 : ℝ) < K₀ := by positivity
    have hPk1 : (P : ℝ) ^ j ≤ (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
      have hPk : (P : ℝ) ^ j = (P : ℝ) ^ k * (P : ℝ)⁻¹ := by
        rw [show (P : ℝ) ^ k = (P : ℝ) ^ j * P by rw [← pow_succ, hjk], mul_assoc,
          mul_inv_cancel₀ hP_pos.ne', mul_one]
      have hinv_le : (P : ℝ)⁻¹ ≤ W := by
        dsimp [W]; linarith [inv_nonneg.mpr hq_pos.le, show 0 ≤ (q : ℝ) / (P : ℝ) ^ k by positivity]
      have hrpow_ge : (P : ℝ) ^ k ≤ (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) :=
        (Real.rpow_natCast (P : ℝ) k).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [mul_pos hK₀_pos hε]))
      exact (hPk ▸ mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hrpow_ge hW_pos.le)
    have hj_pow : (2 * (P : ℝ)) ^ (j - 1) * (P : ℝ) = (2 : ℝ) ^ (j - 1) * (P : ℝ) ^ j := by
      rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hj1]
    exact (Finset.sum_le_sum fun _ _ ↦ Real.expSumCap_le_left _ _).trans
      ((by simp : _ = (S₀.card : ℝ) * P).trans_le
        ((mul_le_mul_of_nonneg_right (card_piFinset_zero_prod_le P) hP_pos.le).trans
          ((by linear_combination (j : ℝ) * hj_pow : _ =
            ((j : ℝ) * (2 : ℝ) ^ (j - 1)) * (P : ℝ) ^ j).trans_le
            ((mul_le_mul_of_nonneg_left hPk1 (by positivity)).trans_eq (by ring)))))
  have hS₁_bound : ∑ h ∈ S₁,
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) ≤
      (A_div * B_log * (3 * (k.factorial : ℝ) + 1)) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
    have hjδ₁ : (j : ℝ) * ((j : ℝ) * δ₁) = (K₀ : ℝ) * ε / 2 := by
      dsimp [δ₁]; field_simp [hj_pos.ne']
    have hfib := weyl_fiber_sum_le (j := j) (k := k) hδ₁ hP hC_div_pos hC_div α; rw [hjδ₁] at hfib
    have hcap := weyl_cap_sum_le hk hP hq hqPk hε hcop hα
    have hrpow_comb : (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε / 2) =
        (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) := by rw [← Real.rpow_add hP_pos]; congr 1; ring
    exact (hfib.trans (mul_le_mul_of_nonneg_left hcap (by positivity))).trans_eq
      (by linear_combination (A_div * B_log * (3 * (k.factorial : ℝ) + 1)) * W * hrpow_comb)
  have hre_le_box :
      (∑ h ∈ Box, ∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h, stdExp (iterFwdDiff h Φ m)).re ≤
        C_sum * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
    refine ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum hinner_cap))).trans ?_
    rw [hBox_union, Finset.sum_union hBox_disj]
    dsimp [C_sum]; linarith [add_le_add hS₀_bound hS₁_bound]
  have hexp_sub : 2 ^ j - j - 1 = K₀ - k := by dsimp [K₀]; omega
  have hP_exp : (P : ℝ) ^ (K₀ - k) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) =
      (P : ℝ) ^ ((K₀ : ℝ) * (1 + ε)) := by
    rw [← Real.rpow_natCast (P : ℝ) (K₀ - k), ← Real.rpow_add hP_pos, Nat.cast_sub hK₀_ge_k]
    congr 1; ring
  have hdiff' : ‖weylSum k P α‖ ^ K₀ ≤ ((2 * (P : ℝ)) ^ (K₀ - k)) *
      (∑ h ∈ Box, ∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h,
        stdExp (iterFwdDiff h Φ m)).re := by rw [← hexp_sub]; exact hdiff
  refine (hdiff'.trans (mul_le_mul_of_nonneg_left hre_le_box (by positivity))).trans ?_
  rw [show ((2 * (P : ℝ)) ^ (K₀ - k)) * (C_sum * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W) =
      ((2 : ℝ) ^ (K₀ - k) * C_sum) * ((P : ℝ) ^ (K₀ - k) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε)) * W
    by rw [mul_pow]; ring, hP_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hW_pos.le

/-- Weyl's inequality for degree-$k$ polynomial exponential sums ($k \ge 2$) and complete modular
sums $S_k(q, a)$ at reduced rational approximations $|\alpha - a/q| \le q^{-2}$. -/
theorem exists_weyl_inequality {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      (∀ (P q : ℕ) (a : ℤ) (α : ℝ),
        1 ≤ P → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
          ‖weylSum k P α‖ ≤ C * (P : ℝ) ^ (1 + ε) *
            ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ ((2 : ℝ) ^ (1 - (k : ℝ)))) ∧
      (∀ (q : ℕ) (a : ℤ), 1 ≤ q → IsCoprime a (q : ℤ) →
        ‖completeModSum k q a‖ ≤ 3 * C * (q : ℝ) ^ (1 - (2 : ℝ) ^ (1 - (k : ℝ)) + ε)) := by
  obtain ⟨C₁, hC₁_ge, hpow_weyl⟩ := weyl_pow_bound_of_q_le hk hε; set j : ℕ := k - 1
  set K₀ : ℕ := 2 ^ j; set θ : ℝ := (2 : ℝ) ^ (1 - (k : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ_le_one : θ ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_zero 2)
  have hθ_eq_inv : θ = (K₀ : ℝ)⁻¹ := by
    dsimp [θ, K₀, j]
    rw [show 1 - (k : ℝ) = -((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
    push_cast; rfl
  set C : ℝ := C₁ ^ θ; have hC_ge_one : 1 ≤ C := Real.one_le_rpow hC₁_ge hθ_pos.le
  have hpart1 : ∀ (P q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖weylSum k P α‖ ≤ C * (P : ℝ) ^ (1 + ε) *
          ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ := by
    intro P q a α hP hq hcop hα
    have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
    have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    set W : ℝ := (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k
    rcases le_or_gt q (P ^ k) with hqPk | hqPk
    · have hpow := hpow_weyl P q a α hP hq hqPk hcop hα
      have hK₀_pos : (0 : ℝ) < K₀ := by positivity
      have hlhs : (‖weylSum k P α‖ ^ K₀) ^ θ = ‖weylSum k P α‖ := by
        rw [hθ_eq_inv, ← Real.rpow_natCast _ K₀, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ hK₀_pos.ne', Real.rpow_one]
      have hrhs : (C₁ * (P : ℝ) ^ ((K₀ : ℝ) * (1 + ε)) * W) ^ θ =
          C * (P : ℝ) ^ (1 + ε) * W ^ θ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        rw [hθ_eq_inv, ← Real.rpow_mul hP_pos.le,
          show (K₀ : ℝ) * (1 + ε) * (K₀ : ℝ)⁻¹ = 1 + ε by field_simp [hK₀_pos.ne']]
      rw [← hlhs, ← hrhs]; exact Real.rpow_le_rpow (by positivity) hpow hθ_pos.le
    · have hW_ge_one : 1 ≤ W := by
        have hdiv : 1 ≤ (q : ℝ) / (P : ℝ) ^ k :=
          (one_le_div (by positivity)).mpr (by exact_mod_cast hqPk.le)
        dsimp [W]; linarith [inv_nonneg.mpr hq_pos.le, inv_nonneg.mpr hP_pos.le]
      have hP_rpow : (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [← Real.rpow_one (P : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      exact (by simpa using norm_weylSum_le k P α : ‖weylSum k P α‖ ≤ 1 * (P : ℝ) * 1).trans
        (mul_le_mul (mul_le_mul hC_ge_one hP_rpow hP_pos.le (by positivity))
          (Real.one_le_rpow hW_ge_one hθ_pos.le) zero_le_one (by positivity))
  refine ⟨C, zero_lt_one.trans_le hC_ge_one, hpart1, fun q a hq hcop ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmod_eq : completeModSum k q a = weylSum k q ((a : ℝ) / q) := by
    rw [completeModSum_def, weylSum_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [div_mul_eq_mul_div]
  rw [hmod_eq]
  have hspec := hpart1 q q a ((a : ℝ) / q) hq hq hcop (by rw [sub_self, abs_zero]; positivity)
  have hW_le : (q : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / (q : ℝ) ^ k ≤ 3 * (q : ℝ)⁻¹ := by
    have hpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq) hk
    have hterm : (q : ℝ) / (q : ℝ) ^ k ≤ (q : ℝ)⁻¹ := (div_le_iff₀ (by positivity)).mpr
      ((by field_simp [hq_pos.ne'] : (q : ℝ) = (q : ℝ)⁻¹ * (q : ℝ) ^ 2).trans_le
        (mul_le_mul_of_nonneg_left hpow (by positivity)))
    linarith
  have hW_rpow : ((q : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / (q : ℝ) ^ k) ^ θ ≤ 3 * (q : ℝ) ^ (-θ) :=
    (Real.rpow_le_rpow (by positivity) hW_le hθ_pos.le).trans
      ((Real.mul_rpow (by positivity) (by positivity)).trans_le
        ((mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          hθ_le_one).trans_eq (Real.rpow_one 3)) (by positivity)).trans_eq
          (by rw [Real.inv_rpow hq_pos.le, Real.rpow_neg hq_pos.le])))
  exact (hspec.trans (mul_le_mul_of_nonneg_left hW_rpow (by positivity))).trans_eq
    (by rw [show C * (q : ℝ) ^ (1 + ε) * (3 * (q : ℝ) ^ (-θ)) =
      3 * C * ((q : ℝ) ^ (1 + ε) * (q : ℝ) ^ (-θ)) by ring, ← Real.rpow_add hq_pos]; congr 2; ring)

end CircleMethod
