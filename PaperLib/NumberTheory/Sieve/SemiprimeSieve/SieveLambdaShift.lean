module

public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multidimensional Selberg Sieve Prime-Shift Identities and Non-Symmetric Inversion

This module provides the exact algebraic identities for Sono's multidimensional Selberg sieve:

1. **Exact Maynard--Selberg bridge** (`maynardLambda_eq_selbergTupleLambda`): identifies
   `SemiprimeSieve.maynardLambda` with `Nat.selbergTupleLambda`.
2. **Exact prime-shift identities** (`selbergTupleLambda_insertNth_prime`,
   `selbergTupleLambda_insertNth_one_coprime`): for a prime $p \nmid W$, reduces the $p$-shifted
   sieve weights $\lambda_{m.\mathrm{insertNth}\,p\,v'}$ and coprime-restricted weights
   $\lambda_{m.\mathrm{insertNth}\,1\,v'}$ on $\mathcal{D}_{d}(W p, R)$ to standard level-$W p$
   Selberg weights at $d_m = 1$.
3. **Non-symmetric $S_2$ Möbius inversion** (`selbergS2LinearForm_eq_nonsymm`): exact inversion of
   `Nat.selbergS2LinearForm` without coordinate symmetry.
4. **Pairwise-coprimality removal** (`abs_sum_piFinset_nonSqfree_le`): bounds the non-squarefree
   product locus on $\mathcal{U}_W(R)^d$ by $O_d(M (B_0 - 1)^{-1} S_W(R)^d)$.

## Main declarations

- `PaperLib.SemiprimeSieve.maynardLambda_eq_selbergTupleLambda`
- `PaperLib.SemiprimeSieve.shiftPrimeY`, `PaperLib.SemiprimeSieve.coprimePerturbY`
- `PaperLib.SemiprimeSieve.selbergTupleLambda_insertNth_prime_eq_zero_of_dvd`
- `PaperLib.SemiprimeSieve.selbergTupleLambda_insertNth_prime`
- `PaperLib.SemiprimeSieve.selbergTupleLambda_insertNth_one_coprime`
- `PaperLib.SemiprimeSieve.selbergS2LinearForm_eq_nonsymm`
- `PaperLib.SemiprimeSieve.abs_sum_piFinset_nonSqfree_le`

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset SemiprimeSieve
open scoped ArithmeticFunction.Moebius

namespace PaperLib.SemiprimeSieve

private lemma ite_of_true {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private lemma ite_of_false {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Multiplicative divisor-sum identity for squarefree natural numbers: if $f(1) = 1$ and $f$ is
multiplicative on coprime arguments, then $\sum_{c \mid b} f(c) = \prod_{p \mid b} (1 + f(p))$. -/
theorem sum_divisors_eq_prod_one_add_of_squarefree {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b) {b : ℕ} (hb : Squarefree b) :
    ∑ c ∈ b.divisors, f c = ∏ p ∈ b.primeFactors, (1 + f p) := by
  induction b using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [hf1]
    · have hn0 : n ≠ 0 := hb.ne_zero
      obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpn
      have hsq_pm : Squarefree (p * m) := by rwa [hpm]
      have hcop : p.Coprime m := (Nat.squarefree_mul_iff.mp hsq_pm).1
      have hm_sq : Squarefree m := (Nat.squarefree_mul_iff.mp hsq_pm).2.2
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hpp.one_lt
      have hdiv : n.divisors = m.divisors ∪ m.divisors.image (p * ·) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors, hn0, hm_sq.ne_zero,
          and_true, ne_eq, not_false_eq_true]
        constructor
        · intro hdn
          by_cases hpd : p ∣ d
          · rcases hpd with ⟨c, rfl⟩
            refine Or.inr ⟨c, ?_, rfl⟩
            rw [← hpm] at hdn
            exact (mul_dvd_mul_iff_left hpp.ne_zero).mp hdn
          · left
            rw [← hpm] at hdn
            exact (hpp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdn
        · rintro (hdm | ⟨c, hcm, rfl⟩)
          · exact hdm.trans (hpm ▸ dvd_mul_left m p)
          · rw [← hpm]; exact mul_dvd_mul_left p hcm
      have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro d hdm hdim
        rcases Finset.mem_image.mp hdim with ⟨c, _, rfl⟩
        have hpd : p ∣ m := (dvd_mul_right p c).trans (Nat.mem_divisors.mp hdm).1
        exact hpp.not_isUnit (Nat.isUnit_iff.mpr
          (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpd)))
      have hinj : Set.InjOn (p * ·) (m.divisors : Set ℕ) :=
        fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hpp.pos h
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [← hpm, Nat.primeFactors_mul hpp.ne_zero hm_sq.ne_zero, hpp.primeFactors]
        simp
      have hp_notMem : p ∉ m.primeFactors := by
        intro hmem
        have hpm_dvd := Nat.dvd_of_mem_primeFactors hmem
        exact hpp.not_isUnit (Nat.isUnit_iff.mpr
          (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpm_dvd)))
      rw [hdiv, Finset.sum_union hdisj, Finset.sum_image hinj, hpf, Finset.prod_insert hp_notMem,
        ← ih m hm_lt hm_sq]
      have hmul_sum : ∑ c ∈ m.divisors, f (p * c) = f p * ∑ c ∈ m.divisors, f c := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c hc ↦
          hfmul (hcop.coprime_dvd_right (Nat.mem_divisors.mp hc).1)
      rw [hmul_sum]; ring

/-- For a squarefree natural number $b$, $\varphi(b) = \prod_{p \mid b} (p - 1)$. -/
theorem totient_eq_prod_primeFactors_of_squarefree {b : ℕ} (hb : Squarefree b) :
    b.totient = ∏ p ∈ b.primeFactors, (p - 1) := by
  induction b using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn0 : n ≠ 0 := hb.ne_zero
      obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpn
      have hsq_pm : Squarefree (p * m) := by rwa [hpm]
      have hcop : p.Coprime m := (Nat.squarefree_mul_iff.mp hsq_pm).1
      have hm_sq : Squarefree m := (Nat.squarefree_mul_iff.mp hsq_pm).2.2
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hpp.one_lt
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [← hpm, Nat.primeFactors_mul hpp.ne_zero hm_sq.ne_zero, hpp.primeFactors]
        simp
      have hp_notMem : p ∉ m.primeFactors := by
        intro hmem
        have hpm_dvd := Nat.dvd_of_mem_primeFactors hmem
        exact hpp.not_isUnit (Nat.isUnit_iff.mpr
          (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpm_dvd)))
      rw [← hpm, Nat.totient_mul hcop, Nat.totient_prime hpp, ih m hm_lt hm_sq,
        hpm, hpf, Finset.prod_insert hp_notMem]

private lemma sum_biUnion_le_sum_of_nonneg_aux {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hsub : ∀ a ∈ t i ∩ s.biUnion t, 0 ≤ f a := fun a ha ↦
      hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg hsub
    have h3 : ∑ a ∈ s.biUnion t, f a ≤ ∑ j ∈ s, ∑ a ∈ t j, f a :=
      ih fun j hj a ha ↦ hf j (Finset.mem_insert_of_mem hj) a ha
    linarith

/-! ### 1. Exact bridge between `maynardLambda` and `Nat.selbergTupleLambda` -/

private lemma moebius_sq_eq_one_iff_squarefree (n : ℕ) :
    (μ n) ^ 2 = 1 ↔ Squarefree n := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]
    simp [hsq]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp [hsq]

theorem moebius_sq_real_eq_ite (n : ℕ) :
    ((μ n : ℝ) ^ 2) = if Squarefree n then 1 else 0 := by
  by_cases hsq : Squarefree n
  · rw [ite_of_true hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  · rw [ite_of_false hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- Exact identity between `SemiprimeSieve.maynardLambda` and `Nat.selbergTupleLambda` for any
truncation $R > 0$, modulus $W$, and profile $F$. -/
theorem maynardLambda_eq_selbergTupleLambda {k : ℕ} {R : ℝ} (W : ℕ)
    (F : (Fin k → ℝ) → ℝ) (d : Fin k → ℕ) :
    maynardLambda R W F d =
      Nat.selbergTupleLambda W ⌈R⌉₊
        (fun r ↦ if r ∈ Nat.selbergSupportFinset k W ⌈R⌉₊ then
          F (fun i ↦ Real.log (r i : ℝ) / Real.log R) else 0) d := by
  rw [maynardLambda_def, Nat.selbergTupleLambda_def]
  have hcond : ((∀ i, 1 ≤ d i) ∧ (∏ i, (d i : ℝ)) < R ∧
      (μ (∏ i, d i)) ^ 2 = 1 ∧ (∏ i, d i).Coprime W) ↔
      d ∈ Nat.selbergSupportFinset k W ⌈R⌉₊ := by
    rw [Nat.mem_selbergSupportFinset_iff, moebius_sq_eq_one_iff_squarefree, ← Nat.cast_prod,
      ← Nat.lt_ceil]
    refine ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ ?_, h1, h2, h3⟩⟩
    have hdvd : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact Nat.pos_of_ne_zero (h2.squarefree_of_dvd hdvd).ne_zero
  by_cases hd : d ∈ Nat.selbergSupportFinset k W ⌈R⌉₊
  · rw [ite_of_true (hcond.mpr hd), ite_of_true hd]
    congr 1
    have hr_sub : (Nat.selbergSupportFinset k W ⌈R⌉₊).filter (fun r ↦ ∀ i, d i ∣ r i) =
        ((Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 ⌈R⌉₊).filter
          (fun r ↦ (∏ i, (r i : ℝ)) < R ∧ (∏ i, r i).Coprime W ∧ ∀ i, d i ∣ r i)).filter
          (fun r ↦ Squarefree (∏ i, r i)) := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_selbergSupportFinset_iff, Fintype.mem_piFinset,
        Finset.mem_Ico, ← Nat.cast_prod, ← Nat.lt_ceil]
      constructor
      · rintro ⟨⟨hlt, hsq, hcop⟩, hdvd⟩
        refine ⟨⟨fun i ↦ ?_, hlt, hcop, hdvd⟩, hsq⟩
        have hdi : r i ∣ ∏ j, r j := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
        have hpos : 1 ≤ ∏ j, r j := Nat.pos_of_ne_zero hsq.ne_zero
        exact ⟨Nat.pos_of_ne_zero (hsq.squarefree_of_dvd hdi).ne_zero,
          (Nat.le_of_dvd hpos hdi).trans_lt hlt⟩
      · rintro ⟨⟨_, hlt, hcop, hdvd⟩, hsq⟩
        exact ⟨⟨hlt, hsq, hcop⟩, hdvd⟩
    rw [← Finset.sum_filter, hr_sub]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [moebius_sq_real_eq_ite]
    by_cases hsq : Squarefree (∏ i, r i)
    · have hr_mem : r ∈ Nat.selbergSupportFinset k W ⌈R⌉₊ := by
        rcases Finset.mem_filter.mp hr with ⟨_, hlt, hcop, _⟩
        rw [← Nat.cast_prod, ← Nat.lt_ceil] at hlt
        exact Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq, hcop⟩
      simp only [hsq, ↓reduceIte, hr_mem, one_div]
      ring
    · simp [hsq]
  · rw [ite_of_false (mt hcond.mp hd), ite_of_false hd]

/-! ### 2. Exact prime-shift and coprime-restriction identities -/

/-- Prime-shifted Selberg parameter $y_p(r) = \mathbf{1}_{r \in \mathcal{D}(Wp, R)}\,
y(\mathrm{update}\;r\;m\;(p r_m))$ used to reduce $d_m = p$ weights to $d_m = 1$. -/
def shiftPrimeY {d : ℕ} (W R p : ℕ) (m : Fin (d + 1)) (y : (Fin (d + 1) → ℕ) → ℝ)
    (r : Fin (d + 1) → ℕ) : ℝ :=
  if r ∈ Nat.selbergSupportFinset (d + 1) (W * p) R then y (Function.update r m (p * r m)) else 0

/-- Definitional unfolding of `shiftPrimeY`. -/
theorem shiftPrimeY_def {d : ℕ} (W R p : ℕ) (m : Fin (d + 1)) (y : (Fin (d + 1) → ℕ) → ℝ)
    (r : Fin (d + 1) → ℕ) :
    shiftPrimeY W R p m y r =
      if r ∈ Nat.selbergSupportFinset (d + 1) (W * p) R then
        y (Function.update r m (p * r m))
      else 0 := by
  rfl

/-- Coprime-restricted Selberg parameter
$\widetilde{y}_p(r) = y(r) + \frac{1}{p - 1} \sum_j y(\mathrm{update}\;r\;j\;(p r_j))$ on
$\mathcal{D}(W p, R)$, matching level-$W$ weights at $d_m = 1$ on $p$-coprime tuples. -/
noncomputable def coprimePerturbY {d : ℕ} (W R p : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (r : Fin (d + 1) → ℕ) : ℝ :=
  if r ∈ Nat.selbergSupportFinset (d + 1) (W * p) R then
    y r + ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (d + 1), y (Function.update r j (p * r j))
  else 0

/-- Definitional unfolding of `coprimePerturbY`. -/
theorem coprimePerturbY_def {d : ℕ} (W R p : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (r : Fin (d + 1) → ℕ) :
    coprimePerturbY W R p y r =
      if r ∈ Nat.selbergSupportFinset (d + 1) (W * p) R then
        y r + ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (d + 1), y (Function.update r j (p * r j))
      else 0 := by
  rfl

theorem prod_insertNth {d : ℕ} (m : Fin (d + 1)) (a : ℕ) (v' : Fin d → ℕ) :
    (∏ l : Fin (d + 1), m.insertNth (α := fun _ ↦ ℕ) a v' l) = a * ∏ i : Fin d, v' i := by
  rw [Fin.prod_univ_succAbove (m.insertNth (α := fun _ ↦ ℕ) a v') m, Fin.insertNth_apply_same]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma prod_update_mul {k : ℕ} (r : Fin k → ℕ) (j : Fin k) (p : ℕ) :
    (∏ i : Fin k, Function.update r j (p * r j) i) = p * ∏ i : Fin k, r i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ j), Function.update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _

private lemma prod_totient_update_mul {k : ℕ} {r : Fin k → ℕ} {j : Fin k} {p : ℕ}
    (hcop : p.Coprime (r j)) :
    (∏ i : Fin k, ((Function.update r j (p * r j) i).totient : ℝ)) =
      (p.totient : ℝ) * ∏ i : Fin k, ((r i).totient : ℝ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ((r i).totient : ℝ)) (Finset.mem_univ j),
    Function.update_self, Nat.totient_mul hcop, Nat.cast_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private lemma insertNth_one_mem_selbergSupportFinset_iff {d W R : ℕ} (m : Fin (d + 1))
    (v' : Fin d → ℕ) :
    m.insertNth (α := fun _ ↦ ℕ) 1 v' ∈ Nat.selbergSupportFinset (d + 1) W R ↔
      v' ∈ Nat.selbergSupportFinset d W R := by
  simp only [Nat.mem_selbergSupportFinset_iff, prod_insertNth, one_mul]

/-- If a prime $p$ divides $\prod_i v'_i$, then $\lambda_{m.\mathrm{insertNth}\,p\,v'} = 0$. -/
theorem selbergTupleLambda_insertNth_prime_eq_zero_of_dvd {d W R p : ℕ} (hp : p.Prime)
    (y : (Fin (d + 1) → ℕ) → ℝ) (m : Fin (d + 1)) {v' : Fin d → ℕ} (hdvd : p ∣ ∏ i, v' i) :
    Nat.selbergTupleLambda W R y (m.insertNth p v') = 0 := by
  apply Nat.selbergTupleLambda_eq_zero_of_notMem
  intro hmem
  have hsq := (Nat.mem_selbergSupportFinset_iff.mp hmem).2.1
  rw [prod_insertNth] at hsq
  exact hp.not_isUnit (hsq p (mul_dvd_mul_left p hdvd))

/-- Exact prime-shift identity: for a prime $p$ coprime to $W$, $y$ supported on
$\mathcal{D}_{d+1}(W, R)$, and $v' \in \mathcal{D}_d(W p, R)$,
$\lambda_{W,R,y}(m.\mathrm{insertNth}\,p\,v') = -\frac{p}{p-1}\,
\lambda_{W p, R, y_p}(m.\mathrm{insertNth}\,1\,v')$. -/
theorem selbergTupleLambda_insertNth_prime {d W R p : ℕ} (hp : p.Prime) (hpW : p.Coprime W)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (m : Fin (d + 1)) {v' : Fin d → ℕ} (hv' : v' ∈ Nat.selbergSupportFinset d (W * p) R) :
    Nat.selbergTupleLambda W R y (m.insertNth p v') =
      -((p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
        Nat.selbergTupleLambda (W * p) R (shiftPrimeY W R p m y) (m.insertNth 1 v') := by
  have hv'_iff := Nat.mem_selbergSupportFinset_iff.mp hv'
  have hv'_copW : (∏ i, v' i).Coprime W := hv'_iff.2.2.coprime_dvd_right (dvd_mul_right W p)
  have hv'_copP : (∏ i, v' i).Coprime p := hv'_iff.2.2.coprime_dvd_right (dvd_mul_left p W)
  have hv_one_mem : m.insertNth (α := fun _ ↦ ℕ) 1 v' ∈
      Nat.selbergSupportFinset (d + 1) (W * p) R :=
    (insertNth_one_mem_selbergSupportFinset_iff m v').mpr hv'
  have hp_sub_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp.two_le; omega)
  by_cases hlt : p * ∏ i, v' i < R
  · have hv_p_mem : m.insertNth (α := fun _ ↦ ℕ) p v' ∈ Nat.selbergSupportFinset (d + 1) W R := by
      rw [Nat.mem_selbergSupportFinset_iff, prod_insertNth]
      refine ⟨hlt, ?_, hpW.mul_left hv'_copW⟩
      exact (Nat.squarefree_mul hv'_copP.symm).mpr ⟨hp.squarefree, hv'_iff.2.1⟩
    rw [Nat.selbergTupleLambda_def, ite_of_true hv_p_mem, Nat.selbergTupleLambda_def,
      ite_of_true hv_one_mem]
    have hpre_p :
        (∏ l : Fin (d + 1), (μ (m.insertNth (α := fun _ ↦ ℕ) p v' l) : ℝ) *
          (m.insertNth (α := fun _ ↦ ℕ) p v' l : ℝ)) =
        -(p : ℝ) * ∏ l : Fin (d + 1), (μ (m.insertNth (α := fun _ ↦ ℕ) 1 v' l) : ℝ) *
          (m.insertNth (α := fun _ ↦ ℕ) 1 v' l : ℝ) := by
      rw [Fin.prod_univ_succAbove _ m, Fin.prod_univ_succAbove _ m]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
      push_cast; ring
    have hsum_eq :
        (∑ r ∈ Nat.selbergSupportFinset (d + 1) W R,
          if ∀ l, m.insertNth (α := fun _ ↦ ℕ) p v' l ∣ r l then
            y r / ∏ l, ((r l).totient : ℝ) else 0) =
        (((p - 1 : ℕ) : ℝ))⁻¹ *
          ∑ s ∈ Nat.selbergSupportFinset (d + 1) (W * p) R,
            if ∀ l, m.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ s l then
              shiftPrimeY W R p m y s / ∏ l, ((s l).totient : ℝ) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
      set S_L := (Nat.selbergSupportFinset (d + 1) W R).filter
        (fun r ↦ ∀ l, m.insertNth (α := fun _ ↦ ℕ) p v' l ∣ r l)
      set S_R := (Nat.selbergSupportFinset (d + 1) (W * p) R).filter
        (fun s ↦ (∀ l, m.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ s l) ∧
          p * ∏ l, s l < R)
      have hrhs_restrict :
          (∑ s ∈ (Nat.selbergSupportFinset (d + 1) (W * p) R).filter
              (fun s ↦ ∀ l, m.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ s l),
            (((p - 1 : ℕ) : ℝ))⁻¹ * (shiftPrimeY W R p m y s / ∏ l, ((s l).totient : ℝ))) =
          ∑ s ∈ S_R, (((p - 1 : ℕ) : ℝ))⁻¹ *
            (shiftPrimeY W R p m y s / ∏ l, ((s l).totient : ℝ)) := by
        symm
        refine Finset.sum_subset (fun s hs ↦ ?_) fun s hs hnot ↦ ?_
        · rcases Finset.mem_filter.mp hs with ⟨h1, h2, _⟩
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · rcases Finset.mem_filter.mp hs with ⟨h1, h2⟩
          have hge : ¬ p * ∏ l, s l < R := fun h ↦ hnot (Finset.mem_filter.mpr ⟨h1, h2, h⟩)
          have hy0 : y (Function.update s m (p * s m)) = 0 := by
            by_contra hne
            have hlt' := (hy_supp _ hne).1
            rw [prod_update_mul] at hlt'
            exact hge hlt'
          simp [shiftPrimeY, h1, hy0]
      rw [hrhs_restrict]
      refine Finset.sum_nbij'
        (fun r ↦ Function.update r m (r m / p))
        (fun s ↦ Function.update s m (p * s m)) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr_dvd⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hr_mem with ⟨hr_lt, hr_sq, hr_cop⟩
        have hpm : p ∣ r m := by simpa using hr_dvd m
        have hprod_eq : p * ∏ l, Function.update r m (r m / p) l = ∏ l, r l := by
          rw [← prod_update_mul (Function.update r m (r m / p)) m p]
          congr 1; ext l
          by_cases hl : l = m
          · subst hl; simp [Nat.mul_div_cancel' hpm]
          · simp [hl]
        have hs_sq_cop : Squarefree (∏ l, Function.update r m (r m / p) l) ∧
            (∏ l, Function.update r m (r m / p) l).Coprime p := by
          rw [← hprod_eq] at hr_sq
          exact ⟨hr_sq.squarefree_of_dvd (dvd_mul_left _ p),
            (Nat.squarefree_mul_iff.mp hr_sq).1.symm⟩
        have hs_copW : (∏ l, Function.update r m (r m / p) l).Coprime W :=
          hr_cop.coprime_dvd_left (hprod_eq ▸ dvd_mul_left _ p)
        have hs_lt : (∏ l, Function.update r m (r m / p) l) < R :=
          (Nat.le_mul_of_pos_left _ hp.pos).trans_lt (hprod_eq.symm ▸ hr_lt)
        refine Finset.mem_filter.mpr ⟨Nat.mem_selbergSupportFinset_iff.mpr
          ⟨hs_lt, hs_sq_cop.1, hs_copW.mul_right hs_sq_cop.2⟩, fun l ↦ ?_, hprod_eq.symm ▸ hr_lt⟩
        by_cases hl : l = m
        · subst hl; simp
        · rw [Function.update_of_ne hl]
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
          simpa using hr_dvd (m.succAbove i)
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hs_mem, hs_dvd, hslt⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hs_mem with ⟨_, hs_sq, hs_cop⟩
        have hs_copW : (∏ l, s l).Coprime W := hs_cop.coprime_dvd_right (dvd_mul_right W p)
        have hs_copP : (∏ l, s l).Coprime p := hs_cop.coprime_dvd_right (dvd_mul_left p W)
        refine Finset.mem_filter.mpr ⟨Nat.mem_selbergSupportFinset_iff.mpr ?_, fun l ↦ ?_⟩
        · rw [prod_update_mul]
          exact ⟨hslt, (Nat.squarefree_mul hs_copP.symm).mpr ⟨hp.squarefree, hs_sq⟩,
            hpW.mul_left hs_copW⟩
        · by_cases hl : l = m
          · subst hl; simp
          · rw [Function.update_of_ne hl]
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
            simpa using hs_dvd (m.succAbove i)
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, hr_dvd⟩
        have hpm : p ∣ r m := by simpa using hr_dvd m
        ext l
        by_cases hl : l = m
        · subst hl; simp [Nat.mul_div_cancel' hpm]
        · simp [hl]
      · intro s _
        ext l
        by_cases hl : l = m
        · subst hl; simp [Nat.mul_div_cancel_left _ hp.pos]
        · simp [hl]
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr_dvd⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hr_mem with ⟨hr_lt, hr_sq, hr_cop⟩
        have hpm : p ∣ r m := by simpa using hr_dvd m
        set s := Function.update r m (r m / p)
        have hupd : Function.update s m (p * s m) = r := by
          ext l
          by_cases hl : l = m
          · subst hl; simp [s, Nat.mul_div_cancel' hpm]
          · simp [s, hl]
        have hs_prod : p * ∏ l, s l = ∏ l, r l := by
          rw [← prod_update_mul s m p, hupd]
        have hs_sq : Squarefree (∏ l, s l) :=
          hr_sq.squarefree_of_dvd (hs_prod ▸ dvd_mul_left _ p)
        have hs_copP : (∏ l, s l).Coprime p := by
          rw [← hs_prod] at hr_sq; exact (Nat.squarefree_mul_iff.mp hr_sq).1.symm
        have hs_mem : s ∈ Nat.selbergSupportFinset (d + 1) (W * p) R :=
          Nat.mem_selbergSupportFinset_iff.mpr
            ⟨(Nat.le_mul_of_pos_left _ hp.pos).trans_lt (hs_prod.symm ▸ hr_lt), hs_sq,
              (hr_cop.coprime_dvd_left (hs_prod ▸ dvd_mul_left _ p)).mul_right hs_copP⟩
        have hcop_sm : p.Coprime (s m) :=
          hs_copP.symm.coprime_dvd_right (Finset.dvd_prod_of_mem s (Finset.mem_univ m))
        have htot_eq : (∏ l, ((r l).totient : ℝ)) =
            ((p - 1 : ℕ) : ℝ) * ∏ l, ((s l).totient : ℝ) := by
          rw [← hupd, prod_totient_update_mul hcop_sm, Nat.totient_prime hp]
        rw [shiftPrimeY, ite_of_true hs_mem, hupd, htot_eq]
        field_simp [hp_sub_ne]
    rw [hpre_p, hsum_eq]
    ring
  · have hv_p_nmem : m.insertNth (α := fun _ ↦ ℕ) p v' ∉ Nat.selbergSupportFinset (d + 1) W R := by
      intro hmem
      have h := (Nat.mem_selbergSupportFinset_iff.mp hmem).1
      rw [prod_insertNth] at h
      exact hlt h
    rw [Nat.selbergTupleLambda_eq_zero_of_notMem hv_p_nmem, Nat.selbergTupleLambda_def,
      ite_of_true hv_one_mem]
    have hsum0 : (∑ r ∈ Nat.selbergSupportFinset (d + 1) (W * p) R,
        if ∀ l, m.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ r l then
          shiftPrimeY W R p m y r / ∏ l, ((r l).totient : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      split_ifs with hdvd
      · have hprod_dvd : (∏ i, v' i) ∣ ∏ l, r l := by
          have := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (f := m.insertNth 1 v') (g := r)
            (fun l _ ↦ hdvd l)
          rwa [prod_insertNth, one_mul] at this
        have hr_pos : 0 < ∏ l, r l :=
          Nat.pos_of_ne_zero (Nat.mem_selbergSupportFinset_iff.mp hr).2.1.ne_zero
        have hle : p * ∏ i, v' i ≤ p * ∏ l, r l :=
          Nat.mul_le_mul_left p (Nat.le_of_dvd hr_pos hprod_dvd)
        have hy0 : y (Function.update r m (p * r m)) = 0 := by
          by_contra hne
          have hlt' := (hy_supp _ hne).1
          rw [prod_update_mul] at hlt'
          omega
        simp [shiftPrimeY, hr, hy0]
      · rfl
    rw [hsum0, mul_zero, mul_zero]

/-- Exact coprime-restriction identity: for a prime $p \nmid W$, $y$ supported on
$\mathcal{D}_{d+1}(W, R)$, and $v' \in \mathcal{D}_d(W p, R)$,
$\lambda_{W,R,y}(m.\mathrm{insertNth}\,1\,v') =
\lambda_{W p, R, \widetilde{y}_p}(m.\mathrm{insertNth}\,1\,v')$. -/
theorem selbergTupleLambda_insertNth_one_coprime {d W R p : ℕ} (hp : p.Prime) (hpW : p.Coprime W)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (m : Fin (d + 1)) {v' : Fin d → ℕ} (hv' : v' ∈ Nat.selbergSupportFinset d (W * p) R) :
    Nat.selbergTupleLambda W R y (m.insertNth 1 v') =
      Nat.selbergTupleLambda (W * p) R (coprimePerturbY W R p y) (m.insertNth 1 v') := by
  have hv'_iff := Nat.mem_selbergSupportFinset_iff.mp hv'
  have hv'_W : v' ∈ Nat.selbergSupportFinset d W R :=
    Nat.mem_selbergSupportFinset_iff.mpr
      ⟨hv'_iff.1, hv'_iff.2.1, hv'_iff.2.2.coprime_dvd_right (dvd_mul_right W p)⟩
  have hv_W : m.insertNth (α := fun _ ↦ ℕ) 1 v' ∈ Nat.selbergSupportFinset (d + 1) W R :=
    (insertNth_one_mem_selbergSupportFinset_iff m v').mpr hv'_W
  have hv_Wp : m.insertNth (α := fun _ ↦ ℕ) 1 v' ∈ Nat.selbergSupportFinset (d + 1) (W * p) R :=
    (insertNth_one_mem_selbergSupportFinset_iff m v').mpr hv'
  have hv_copP : ∀ l, p.Coprime (m.insertNth (α := fun _ ↦ ℕ) 1 v' l) := by
    intro l
    have hprod_cop : (∏ i, v' i).Coprime p := hv'_iff.2.2.coprime_dvd_right (dvd_mul_left p W)
    have h1 : (∏ j, m.insertNth (α := fun _ ↦ ℕ) 1 v' j).Coprime p := by
      rwa [prod_insertNth, one_mul]
    exact h1.symm.coprime_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hp_sub_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp.two_le; omega)
  rw [Nat.selbergTupleLambda_def, ite_of_true hv_W, Nat.selbergTupleLambda_def, ite_of_true hv_Wp]
  congr 1
  set v := m.insertNth (α := fun _ ↦ ℕ) 1 v'
  set A := (Nat.selbergSupportFinset (d + 1) W R).filter (fun r ↦ ∀ l, v l ∣ r l)
  set B := (Nat.selbergSupportFinset (d + 1) (W * p) R).filter (fun s ↦ ∀ l, v l ∣ s l)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun r ↦ (∏ l, r l).Coprime p)]
  have hpart1 : A.filter (fun r ↦ (∏ l, r l).Coprime p) = B := by
    ext r
    simp only [A, B, Finset.mem_filter, Nat.mem_selbergSupportFinset_iff]
    exact ⟨fun ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ ↦ ⟨⟨h1, h2, h3.mul_right h5⟩, h4⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦
        ⟨⟨⟨h1, h2, h3.coprime_dvd_right (dvd_mul_right W p)⟩, h4⟩,
          h3.coprime_dvd_right (dvd_mul_left p W)⟩⟩
  have hpart2 :
      (∑ r ∈ A.filter (fun r ↦ ¬ (∏ l, r l).Coprime p), y r / ∏ l, ((r l).totient : ℝ)) =
      ∑ j : Fin (d + 1), ∑ s ∈ B,
        ((p - 1 : ℕ) : ℝ)⁻¹ * (y (Function.update s j (p * s j)) / ∏ l, ((s l).totient : ℝ)) := by
    have hdisj : A.filter (fun r ↦ ¬ (∏ l, r l).Coprime p) =
        Finset.univ.biUnion (fun j : Fin (d + 1) ↦ A.filter (fun r ↦ p ∣ r j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hrA, hncop⟩
        have hpdvd : p ∣ ∏ l, r l := by
          by_contra hndvd
          exact hncop (hp.coprime_iff_not_dvd.mpr hndvd).symm
        obtain ⟨j, _, hj⟩ := hp.prime.exists_mem_finset_dvd hpdvd
        exact ⟨j, hrA, hj⟩
      · rintro ⟨j, hrA, hj⟩
        refine ⟨hrA, fun hcop ↦ hp.not_dvd_one ?_⟩
        exact hcop.symm.dvd_of_dvd_mul_left (by simpa using hj.trans (Finset.dvd_prod_of_mem r
          (Finset.mem_univ j)))
    rw [hdisj, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      set Bj := B.filter (fun s ↦ p * ∏ l, s l < R)
      have hBj :
          (∑ s ∈ B, ((p - 1 : ℕ) : ℝ)⁻¹ *
              (y (Function.update s j (p * s j)) / ∏ l, ((s l).totient : ℝ))) =
          ∑ s ∈ Bj, ((p - 1 : ℕ) : ℝ)⁻¹ *
              (y (Function.update s j (p * s j)) / ∏ l, ((s l).totient : ℝ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_
        have hge : ¬ p * ∏ l, s l < R := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
        have hy0 : y (Function.update s j (p * s j)) = 0 := by
          by_contra hne
          have hlt' := (hy_supp _ hne).1
          rw [prod_update_mul] at hlt'
          exact hge hlt'
        simp [hy0]
      rw [hBj]
      refine Finset.sum_nbij'
        (fun r ↦ Function.update r j (r j / p))
        (fun s ↦ Function.update s j (p * s j)) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrA, hpr⟩
        rcases Finset.mem_filter.mp hrA with ⟨hr_mem, hr_dvd⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hr_mem with ⟨hr_lt, hr_sq, hr_cop⟩
        have hprod_eq : p * ∏ l, Function.update r j (r j / p) l = ∏ l, r l := by
          rw [← prod_update_mul (Function.update r j (r j / p)) j p]
          congr 1; ext l
          by_cases hl : l = j
          · subst hl; simp [Nat.mul_div_cancel' hpr]
          · simp [hl]
        have hs_sq : Squarefree (∏ l, Function.update r j (r j / p) l) :=
          hr_sq.squarefree_of_dvd (hprod_eq ▸ dvd_mul_left _ p)
        have hs_copP : (∏ l, Function.update r j (r j / p) l).Coprime p := by
          rw [← hprod_eq] at hr_sq; exact (Nat.squarefree_mul_iff.mp hr_sq).1.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_selbergSupportFinset_iff.mpr
          ⟨(Nat.le_mul_of_pos_left _ hp.pos).trans_lt (hprod_eq.symm ▸ hr_lt), hs_sq,
            (hr_cop.coprime_dvd_left (hprod_eq ▸ dvd_mul_left _ p)).mul_right hs_copP⟩,
          fun l ↦ ?_⟩, hprod_eq.symm ▸ hr_lt⟩
        by_cases hl : l = j
        · rw [hl, Function.update_self]
          have hdvd_mul : v j ∣ p * (r j / p) := by rw [Nat.mul_div_cancel' hpr]; exact hr_dvd j
          exact (hv_copP j).symm.dvd_of_dvd_mul_left hdvd_mul
        · rw [Function.update_of_ne hl]; exact hr_dvd l
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsB, hslt⟩
        rcases Finset.mem_filter.mp hsB with ⟨hs_mem, hs_dvd⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hs_mem with ⟨_, hs_sq, hs_cop⟩
        have hs_copW := hs_cop.coprime_dvd_right (dvd_mul_right W p)
        have hs_copP := hs_cop.coprime_dvd_right (dvd_mul_left p W)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_selbergSupportFinset_iff.mpr ?_,
          fun l ↦ ?_⟩, by simp⟩
        · rw [prod_update_mul]
          exact ⟨hslt, (Nat.squarefree_mul hs_copP.symm).mpr ⟨hp.squarefree, hs_sq⟩,
            hpW.mul_left hs_copW⟩
        · by_cases hl : l = j
          · rw [hl, Function.update_self]; exact (hs_dvd j).trans (dvd_mul_left _ p)
          · rw [Function.update_of_ne hl]; exact hs_dvd l
      · intro r hr
        have hpr : p ∣ r j := (Finset.mem_filter.mp hr).2
        ext l
        by_cases hl : l = j
        · subst hl; simp [Nat.mul_div_cancel' hpr]
        · simp [hl]
      · intro s _
        ext l
        by_cases hl : l = j
        · subst hl; simp [Nat.mul_div_cancel_left _ hp.pos]
        · simp [hl]
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrA, hpr⟩
        have hr_sq := (Nat.mem_selbergSupportFinset_iff.mp (Finset.mem_filter.mp hrA).1).2.1
        set s := Function.update r j (r j / p)
        have hupd : Function.update s j (p * s j) = r := by
          ext l
          by_cases hl : l = j
          · subst hl; simp [s, Nat.mul_div_cancel' hpr]
          · simp [s, hl]
        have hs_prod : p * ∏ l, s l = ∏ l, r l := by rw [← prod_update_mul s j p, hupd]
        have hs_copP : (∏ l, s l).Coprime p := by
          rw [← hs_prod] at hr_sq; exact (Nat.squarefree_mul_iff.mp hr_sq).1.symm
        have hcop_sj : p.Coprime (s j) :=
          hs_copP.symm.coprime_dvd_right (Finset.dvd_prod_of_mem s (Finset.mem_univ j))
        have htot_eq : (∏ l, ((r l).totient : ℝ)) =
            ((p - 1 : ℕ) : ℝ) * ∏ l, ((s l).totient : ℝ) := by
          rw [← hupd, prod_totient_update_mul hcop_sj, Nat.totient_prime hp]
        rw [hupd, htot_eq]
        field_simp [hp_sub_ne]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have hr_sq :=
        (Nat.mem_selbergSupportFinset_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).2.1
      have h1 : p ∣ r j₁ := (Finset.mem_filter.mp hr₁).2
      have h2 : p ∣ r j₂ := (Finset.mem_filter.mp hr₂).2
      have hpair : r j₁ * r j₂ ∣ ∏ l, r l := by
        simpa [Finset.prod_pair hne] using
          Finset.prod_dvd_prod_of_subset ({j₁, j₂} : Finset (Fin (d + 1))) Finset.univ r
            (Finset.subset_univ _)
      exact hp.not_isUnit (hr_sq p ((mul_dvd_mul h1 h2).trans hpair))
  rw [hpart1, hpart2, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_mem := (Finset.mem_filter.mp hs).1
  rw [coprimePerturbY, ite_of_true hs_mem, add_div, mul_div_assoc, Finset.sum_div, Finset.mul_sum]

/-! ### 3. Non-symmetric $S_2$ Möbius inversion -/

private lemma sum_divisors_filter_dvd_moebius_mul_div_totient_of_squarefree {r a : ℕ}
    (hr : Squarefree r) (ha : a ∣ r) :
    ∑ d ∈ r.divisors.filter (a ∣ ·),
      (μ d : ℝ) * (d : ℝ) / (d.totient : ℝ) =
      ((μ a : ℝ) * (a : ℝ) / (a.totient : ℝ)) *
        ((μ (r / a) : ℝ) / ((r / a).totient : ℝ)) := by
  set b := r / a
  have hmul : a * b = r := Nat.mul_div_cancel' ha
  have hcop : a.Coprime b := (Nat.squarefree_mul_iff.mp (hmul ▸ hr)).1
  have hb_sq : Squarefree b := hr.squarefree_of_dvd (hmul ▸ dvd_mul_left b a)
  have ha_ne : a ≠ 0 := (hr.squarefree_of_dvd ha).ne_zero
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha_ne
  have hbij : ∑ d ∈ r.divisors.filter (a ∣ ·), (μ d : ℝ) * (d : ℝ) / (d.totient : ℝ) =
      ((μ a : ℝ) * (a : ℝ) / (a.totient : ℝ)) *
        ∑ c ∈ b.divisors, (μ c : ℝ) * (c : ℝ) / (c.totient : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun d ↦ d / a) (fun c ↦ a * c) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, had⟩
      rcases Nat.mem_divisors.mp hd_div with ⟨hdr, _⟩
      exact Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left ha_pos).mp (by rwa [Nat.mul_div_cancel' had, hmul]),
          hb_sq.ne_zero⟩
    · intro c hc
      rcases Nat.mem_divisors.mp hc with ⟨hcb, _⟩
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hmul ▸ mul_dvd_mul_left a hcb, hr.ne_zero⟩, dvd_mul_right a c⟩
    · intro d hd; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    · intro c _; exact Nat.mul_div_right c ha_pos
    · intro d hd
      have had := (Finset.mem_filter.mp hd).2
      have hd_r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hda_dvd_b : d / a ∣ b :=
        (Nat.mul_dvd_mul_iff_left ha_pos).mp (by rwa [Nat.mul_div_cancel' had, hmul])
      have hcop_ac : a.Coprime (d / a) := hcop.coprime_dvd_right hda_dvd_b
      have hmul_d : a * (d / a) = d := Nat.mul_div_cancel' had
      conv_lhs => rw [← hmul_d]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ac,
        Nat.totient_mul hcop_ac]
      push_cast; ring
  rw [hbij]; congr 1
  let g : ArithmeticFunction ℝ :=
    ⟨fun c ↦ if c = 0 then 0 else (μ c : ℝ) * (c : ℝ) / (c.totient : ℝ),
    rfl⟩
  have hg_mult : g.IsMultiplicative := by
    refine ⟨by simp [g], fun {x y} hxy ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0; · simp [g]
    rcases eq_or_ne y 0 with rfl | hy0; · simp [g]
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero hx0 hy0, hx0, hy0, ↓reduceIte,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hxy, Nat.totient_mul hxy]
    push_cast; ring
  have hsum_g : ∑ c ∈ b.divisors, (μ c : ℝ) * (c : ℝ) / (c.totient : ℝ) =
      ∑ c ∈ b.divisors, g c :=
    Finset.sum_congr rfl fun c hc ↦ by
      have hc0 : c ≠ 0 := (hb_sq.squarefree_of_dvd (Nat.mem_divisors.mp hc).1).ne_zero
      simp [g, hc0]
  rw [hsum_g]
  have hprod_b : ∑ c ∈ b.divisors, g c = ∏ p ∈ b.primeFactors, (1 + g p) :=
    sum_divisors_eq_prod_one_add_of_squarefree hg_mult.map_one
      (fun hxy ↦ hg_mult.map_mul_of_coprime hxy) hb_sq
  rw [hprod_b]
  have hprod_rhs : (μ b : ℝ) / (b.totient : ℝ) =
      ∏ p ∈ b.primeFactors, (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hb_sq,
      totient_eq_prod_primeFactors_of_squarefree hb_sq,
      ArithmeticFunction.cardFactors_apply,
      ← List.toFinset_card_of_nodup
        ((Nat.squarefree_iff_nodup_primeFactorsList hb_sq.ne_zero).mp hb_sq),
      ← Nat.primeFactors]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [hprod_rhs]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpp.two_le; omega)
  simp only [g, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte,
    ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp]
  have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hpp.one_le, Nat.cast_one]; ring
  rw [hp_eq]
  field_simp [hp1_ne]
  ring

theorem mem_sqfreeCoprimeFinset_of_prod {ι : Type*} [Fintype ι] {W R : ℕ} {v : ι → ℕ}
    (hlt : (∏ i, v i) < R) (hsq : Squarefree (∏ i, v i)) (hcop : (∏ i, v i).Coprime W)
    (i : ι) : v i ∈ Nat.sqfreeCoprimeFinset W R := by
  have hdvd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  have hpos : 1 ≤ ∏ j, v j := Nat.pos_of_ne_zero hsq.ne_zero
  have hvi_sq : Squarefree (v i) := hsq.squarefree_of_dvd hdvd
  exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
    ⟨Nat.pos_of_ne_zero hvi_sq.ne_zero, (Nat.le_of_dvd hpos hdvd).trans hlt.le,
      hvi_sq, hcop.coprime_dvd_left hdvd⟩

theorem mem_selbergSupportFinset_of_dvd {k W R : ℕ} {v r : Fin k → ℕ}
    (hr : r ∈ Nat.selbergSupportFinset k W R) (hdvd : ∀ i, v i ∣ r i) :
    v ∈ Nat.selbergSupportFinset k W R := by
  rcases Nat.mem_selbergSupportFinset_iff.mp hr with ⟨hlt, hsq, hcop⟩
  have hprod_dvd : (∏ i, v i) ∣ ∏ i, r i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hdvd i
  exact Nat.mem_selbergSupportFinset_iff.mpr
    ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hprod_dvd).trans_lt hlt,
      hsq.squarefree_of_dvd hprod_dvd, hcop.coprime_dvd_left hprod_dvd⟩

/-- Exact Möbius inversion of `Nat.selbergS2LinearForm` without coordinate symmetry. -/
theorem selbergS2LinearForm_eq_nonsymm {d W R : ℕ} {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (j : Fin (d + 1)) {a' : Fin d → ℕ} (ha'_pos : ∀ i, 1 ≤ a' i) :
    Nat.selbergS2LinearForm W R y j a' =
      (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
        ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
              y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ) := by
  by_cases ha' : a' ∈ Nat.selbergSupportFinset d W R
  · rw [Nat.selbergS2LinearForm_def]
    have hterm : ∀ v' ∈ Nat.selbergSupportFinset d W R,
        (if ∀ i, a' i ∣ v' i then
          Nat.selbergTupleLambda W R y (j.insertNth 1 v') / ∏ i, ((v' i).totient : ℝ) else 0) =
          ∑ r ∈ Nat.selbergSupportFinset (d + 1) W R,
            if (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i)) then
              (∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) / ((v' i).totient : ℝ)) *
                (y r / ∏ l : Fin (d + 1), ((r l).totient : ℝ))
            else 0 := by
      intro v' hv'
      have hv_ins : j.insertNth 1 v' ∈ Nat.selbergSupportFinset (d + 1) W R :=
        (insertNth_one_mem_selbergSupportFinset_iff j v').mpr hv'
      have hprod_mu :
          (∏ l : Fin (d + 1),
            (μ (j.insertNth (α := fun _ ↦ ℕ) 1 v' l) : ℝ) *
              ((j.insertNth (α := fun _ ↦ ℕ) 1 v' l : ℕ) : ℝ)) =
          ∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) := by
        rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
        simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one,
          one_mul, Fin.insertNth_apply_succAbove]
      by_cases hav : ∀ i, a' i ∣ v' i
      · rw [ite_of_true hav, Nat.selbergTupleLambda_def, ite_of_true hv_ins, hprod_mu,
          mul_div_right_comm,
          ← Finset.prod_div_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdvd_iff : (∀ l : Fin (d + 1), j.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ r l) ↔
            ∀ i : Fin d, v' i ∣ r (j.succAbove i) := by
          constructor
          · intro h i; simpa using h (j.succAbove i)
          · intro h l
            by_cases hlj : l = j
            · subst hlj; simp
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj; simpa using h i
        by_cases hvr : ∀ i, v' i ∣ r (j.succAbove i)
        · rw [ite_of_true (hdvd_iff.mpr hvr), ite_of_true ⟨hav, hvr⟩]
        · rw [ite_of_false (mt hdvd_iff.mp hvr), ite_of_false (fun h ↦ hvr h.2), mul_zero]
      · rw [ite_of_false hav]
        symm
        exact Finset.sum_eq_zero fun r _ ↦ ite_of_false fun h ↦ hav h.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hr_eval : ∀ r ∈ Nat.selbergSupportFinset (d + 1) W R,
        (∑ v' ∈ Nat.selbergSupportFinset d W R,
          if (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i)) then
            (∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) / ((v' i).totient : ℝ)) *
              (y r / ∏ l : Fin (d + 1), ((r l).totient : ℝ))
          else 0) =
        if ∀ i, a' i ∣ r (j.succAbove i) then
          (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
            ((∏ i : Fin d, (μ (r (j.succAbove i) / a' i) : ℝ) /
              (((r (j.succAbove i) / a' i).totient : ℝ) ^ 2)) *
              (y r / ((r j).totient : ℝ)))
        else 0 := by
      intro r hr
      have hr_iff := Nat.mem_selbergSupportFinset_iff.mp hr
      have hr_pi : ∀ l, r l ∈ Nat.sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      by_cases har : ∀ i, a' i ∣ r (j.succAbove i)
      · rw [ite_of_true har]
        have hflt : (Nat.selbergSupportFinset d W R).filter
            (fun v' ↦ (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i))) =
            Fintype.piFinset (fun i : Fin d ↦ (r (j.succAbove i)).divisors.filter (a' i ∣ ·)) := by
          ext v'
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          refine ⟨fun ⟨_, h1, h2⟩ i ↦ ⟨⟨h2 i,
              (Nat.mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1.ne_zero⟩, h1 i⟩,
            fun h ↦ ⟨?_, fun i ↦ (h i).2, fun i ↦ (h i).1.1⟩⟩
          have hr'_mem : (fun i ↦ r (j.succAbove i)) ∈ Nat.selbergSupportFinset d W R := by
            have hdvd : (∏ i, r (j.succAbove i)) ∣ ∏ l, r l := by
              rw [Fin.prod_univ_succAbove r j]; exact dvd_mul_left _ _
            exact Nat.mem_selbergSupportFinset_iff.mpr
              ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hr_iff.2.1.ne_zero) hdvd).trans_lt hr_iff.1,
                hr_iff.2.1.squarefree_of_dvd hdvd, hr_iff.2.2.coprime_dvd_left hdvd⟩
          exact mem_selbergSupportFinset_of_dvd hr'_mem fun i ↦ (h i).1.1
        rw [← Finset.sum_filter, hflt, ← Finset.sum_mul,
          ← Finset.prod_univ_sum
            (t := fun i : Fin d ↦ (r (j.succAbove i)).divisors.filter (a' i ∣ ·))
              (f := fun (_ : Fin d) (v : ℕ) ↦ (μ v : ℝ) * (v : ℝ) / (v.totient : ℝ))]
        have h1d : ∀ i : Fin d,
            (∑ v ∈ (r (j.succAbove i)).divisors.filter (a' i ∣ ·),
              (μ v : ℝ) * (v : ℝ) / (v.totient : ℝ)) =
            ((μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ)) *
              ((μ (r (j.succAbove i) / a' i) : ℝ) / ((r (j.succAbove i) / a' i).totient : ℝ)) :=
          fun i ↦ sum_divisors_filter_dvd_moebius_mul_div_totient_of_squarefree
            (Nat.mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1 (har i)
        simp_rw [h1d]
        rw [Finset.prod_mul_distrib, Fin.prod_univ_succAbove (fun l ↦ ((r l).totient : ℝ)) j]
        have htot_split : (∏ i : Fin d, ((r (j.succAbove i)).totient : ℝ)) =
            (∏ i : Fin d, ((a' i).totient : ℝ)) *
              (∏ i : Fin d, ((r (j.succAbove i) / a' i).totient : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hri_sq := (Nat.mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1
          have hmul := Nat.mul_div_cancel' (har i)
          have hcop := (Nat.squarefree_mul_iff.mp (hmul ▸ hri_sq)).1
          rw [← Nat.cast_mul, ← Nat.totient_mul hcop, hmul]
        rw [htot_split]
        have hne1 : (∏ i : Fin d, ((a' i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (ha'_pos i)).ne'
        have hne2 : (∏ i : Fin d, ((r (j.succAbove i) / a' i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
            have hri_sq := (Nat.mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1
            have hq_ne : r (j.succAbove i) / a' i ≠ 0 :=
              (hri_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd (har i))).ne_zero
            exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq_ne)).ne'
        have hne3 : ((r j).totient : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr
            (Nat.totient_pos.mpr (Nat.mem_sqfreeCoprimeFinset_iff.mp (hr_pi j)).1).ne'
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
        field_simp [hne1, hne2, hne3]
      · rw [ite_of_false har]
        exact Finset.sum_eq_zero fun v' _ ↦ ite_of_false fun ⟨h1, h2⟩ ↦
          har fun i ↦ (h1 i).trans (h2 i)
    rw [Finset.sum_congr rfl hr_eval, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    set LHS := (Nat.selbergSupportFinset (d + 1) W R).filter (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i))
    set Box := Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R)
    rw [Finset.sum_congr rfl (fun m' _ ↦ Finset.mul_sum _ _ _),
      ← Finset.sum_product']
    set ProdSet := Box ×ˢ Nat.sqfreeCoprimeFinset W R
    set Good := ProdSet.filter (fun p ↦ j.insertNth p.2 (fun i ↦ a' i * p.1 i) ∈
      Nat.selbergSupportFinset (d + 1) W R)
    have hrhs_good :
        (∑ p ∈ ProdSet,
          (∏ i : Fin d, (μ (p.1 i) : ℝ) / ((p.1 i).totient : ℝ) ^ 2) *
            (y (j.insertNth p.2 (fun i ↦ a' i * p.1 i)) / (p.2.totient : ℝ))) =
        ∑ p ∈ Good,
          (∏ i : Fin d, (μ (p.1 i) : ℝ) / ((p.1 i).totient : ℝ) ^ 2) *
            (y (j.insertNth p.2 (fun i ↦ a' i * p.1 i)) / (p.2.totient : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have hnmem : j.insertNth p.2 (fun i ↦ a' i * p.1 i) ∉ Nat.selbergSupportFinset (d + 1) W R :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hy0 : y (j.insertNth p.2 (fun i ↦ a' i * p.1 i)) = 0 := by
        by_contra hne
        exact hnmem (Nat.mem_selbergSupportFinset_iff.mpr (hy_supp _ hne))
      simp [hy0]
    rw [hrhs_good]
    refine Finset.sum_nbij' (s := (Nat.selbergSupportFinset (d + 1) W R).filter
        (fun r ↦ ∀ i : Fin d, a' i ∣ r (j.succAbove i))) (t := Good)
      (fun r : Fin (d + 1) → ℕ ↦ (fun i : Fin d ↦ r (j.succAbove i) / a' i, r j))
      (fun p : (Fin d → ℕ) × ℕ ↦ j.insertNth (α := fun _ ↦ ℕ) p.2 (fun i ↦ a' i * p.1 i))
      ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, har⟩
      have hr_iff := Nat.mem_selbergSupportFinset_iff.mp hr_mem
      have hback : j.insertNth (r j) (fun i ↦ a' i * (r (j.succAbove i) / a' i)) = r := by
        ext l
        by_cases hlj : l = j
        · subst hlj; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
          simp [Nat.mul_div_cancel' (har i)]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
        mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 j⟩, by rwa [hback]⟩
      have hri := Nat.mem_sqfreeCoprimeFinset_iff.mp
        (mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 (j.succAbove i))
      have hdiv := Nat.div_dvd_of_dvd (har i)
      have hq_sq := hri.2.2.1.squarefree_of_dvd hdiv
      exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
        ⟨Nat.pos_of_ne_zero hq_sq.ne_zero, (Nat.div_le_self _ _).trans hri.2.1,
          hq_sq, hri.2.2.2.coprime_dvd_left hdiv⟩
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hmem⟩
      refine Finset.mem_filter.mpr ⟨hmem, fun i ↦ ?_⟩
      simp
    · intro r hr
      have har := (Finset.mem_filter.mp hr).2
      ext l
      by_cases hlj : l = j
      · subst hlj; simp
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
        simp [Nat.mul_div_cancel' (har i)]
    · intro p _
      apply Prod.ext
      · ext i; simp [Nat.mul_div_right _ (ha'_pos i)]
      · simp
    · intro r hr
      have har := (Finset.mem_filter.mp hr).2
      have hback : j.insertNth (r j) (fun i ↦ a' i * (r (j.succAbove i) / a' i)) = r := by
        ext l
        by_cases hlj : l = j
        · subst hlj; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
          simp [Nat.mul_div_cancel' (har i)]
      simp only [hback]
  · rw [Nat.selbergS2LinearForm_def]
    have hlhs0 : (∑ v' ∈ Nat.selbergSupportFinset d W R,
        if ∀ i, a' i ∣ v' i then
          Nat.selbergTupleLambda W R y (j.insertNth 1 v') / ∏ i, ((v' i).totient : ℝ)
        else 0) = 0 :=
      Finset.sum_eq_zero fun v' hv' ↦
        ite_of_false fun hdvd ↦ ha' (mem_selbergSupportFinset_of_dvd hv' hdvd)
    have hrhs0 : (∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
        (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
          ∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
            y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      have hinner : (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
          y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
        have hy0 : y (j.insertNth r₀ (fun i ↦ a' i * m' i)) = 0 := by
          by_contra hne
          have hmem := Nat.mem_selbergSupportFinset_iff.mpr (hy_supp _ hne)
          have hsub : (fun i ↦ a' i * m' i) ∈ Nat.selbergSupportFinset d W R := by
            rcases Nat.mem_selbergSupportFinset_iff.mp hmem with ⟨hlt, hsq, hcop⟩
            have hdvd : (∏ i, a' i * m' i) ∣ ∏ l, j.insertNth (α := fun _ ↦ ℕ) r₀
                (fun i ↦ a' i * m' i) l := by
              rw [prod_insertNth]; exact dvd_mul_left _ _
            exact Nat.mem_selbergSupportFinset_iff.mpr
              ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdvd).trans_lt hlt,
                hsq.squarefree_of_dvd hdvd, hcop.coprime_dvd_left hdvd⟩
          exact ha' (mem_selbergSupportFinset_of_dvd hsub fun i ↦ dvd_mul_right _ _)
        simp [hy0]
      rw [hinner, mul_zero]
    rw [hlhs0, hrhs0, mul_zero]


/-! ### 6. Removal of the pairwise-coprimality (`Squarefree (∏ i, u i)`) constraint -/

private lemma exists_pair_prime_dvd_of_not_squarefree_prod {d W R : ℕ} {u : Fin d → ℕ}
    (hu : ∀ i, u i ∈ Nat.sqfreeCoprimeFinset W R) (hnsq : ¬ Squarefree (∏ i, u i)) :
    ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ ∃ p : ℕ, p.Prime ∧ p ∣ u i₁ ∧ p ∣ u i₂ := by
  by_contra hall
  push Not at hall
  have hpair : Pairwise fun i₁ i₂ : Fin d ↦ (u i₁).Coprime (u i₂) := fun i₁ i₂ hne ↦
    Nat.coprime_of_dvd fun p hp h1 h2 ↦ hall i₁ i₂ hne p hp h1 h2
  have hsq : Squarefree (∏ i : Fin d, u i) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i₁ _ i₂ _ hne ↦ Nat.coprime_iff_isRelPrime.mp (hpair hne))
      (fun i _ ↦ (Nat.mem_sqfreeCoprimeFinset_iff.mp (hu i)).2.2.1)
  exact hnsq hsq

/-- Bound on the non-squarefree-product locus on $\mathcal{U}_W(R)^d$: when every prime
$p \le B_0$ ($B_0 \ge 3$) divides $W$, the weighted sum of any $|f(u)| \le M$ over tuples
$u \in \mathcal{U}_W(R)^d$ with $\neg\mathrm{Squarefree}(\prod_i u_i)$ is at most
$(2 d^2 M / (B_0 - 1)) S_W(R)^d$. -/
theorem abs_sum_piFinset_nonSqfree_le {d B₀ W R : ℕ} (hB₀ : 3 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {f : (Fin d → ℕ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ u, |f u| ≤ M) :
    |∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R)).filter
        (fun u ↦ ¬ Squarefree (∏ i, u i)),
      f u / ∏ i : Fin d, ((u i).totient : ℝ)| ≤
      (2 * (d : ℝ) ^ 2 * M / ((B₀ : ℝ) - 1)) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ d := by
  classical
  set S := Nat.sqfreeCoprimeFinset W R
  set G := Nat.sqfreeTotientSum W (R : ℝ)
  have hG_eq : ∑ u ∈ S, (u.totient : ℝ)⁻¹ = G := by
    dsimp only [G]; rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]
  have hB₀R : (3 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep1 :
      (∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ ¬ Squarefree (∏ i, u i)),
        |f u / ∏ i : Fin d, ((u i).totient : ℝ)|) ≤
      M * ∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ ¬ Squarefree (∏ i, u i)),
        ∏ i : Fin d, ((u i).totient : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [abs_div, abs_of_nonneg (a := ∏ i : Fin d, ((u i).totient : ℝ))
      (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg ((u i).totient)), div_eq_mul_inv,
      ← Finset.prod_inv_distrib]
    exact mul_le_mul_of_nonneg_right (hf u) (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr
      (Nat.cast_nonneg _))
  let pairSet (ij : Fin d × Fin d) : Finset (Fin d → ℕ) :=
    if ij.1 ≠ ij.2 then
      (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ ¬ (u ij.1).Coprime (u ij.2))
    else ∅
  have hsub : (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ ¬ Squarefree (∏ i, u i)) ⊆
      Finset.univ.biUnion pairSet := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_pi, hnsq⟩
    obtain ⟨i₁, i₂, hne, p, hp, h1, h2⟩ :=
      exists_pair_prime_dvd_of_not_squarefree_prod (Fintype.mem_piFinset.mp hu_pi) hnsq
    refine Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_univ _, ?_⟩
    dsimp [pairSet]; rw [ite_of_true hne, Finset.mem_filter]
    refine ⟨hu_pi, fun hcop ↦ hp.not_isUnit ?_⟩
    exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2))
  have hpair_le : ∀ ij ∈ (Finset.univ : Finset (Fin d × Fin d)),
      ∑ u ∈ pairSet ij, (∏ i : Fin d, ((u i).totient : ℝ)⁻¹) ≤
        (2 / ((B₀ : ℝ) - 1)) * G ^ d := by
    intro ij _
    dsimp [pairSet]
    by_cases hne : ij.1 ≠ ij.2
    · rw [ite_of_true hne]
      have hpair_biU :
          (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ ¬ (u ij.1).Coprime (u ij.2)) ⊆
            (S.erase 1).biUnion (fun q ↦ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter
              (fun u ↦ q ∣ u ij.1 ∧ q ∣ u ij.2)) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_pi, hncop⟩
        have hg_ne1 : Nat.gcd (u ij.1) (u ij.2) ≠ 1 := hncop
        have hu1 := Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu_pi ij.1)
        have hg_dvd : Nat.gcd (u ij.1) (u ij.2) ∣ u ij.1 := Nat.gcd_dvd_left _ _
        have hg_sq : Squarefree (Nat.gcd (u ij.1) (u ij.2)) := hu1.2.2.1.squarefree_of_dvd hg_dvd
        have hgS : Nat.gcd (u ij.1) (u ij.2) ∈ S.erase 1 :=
          Finset.mem_erase.mpr ⟨hg_ne1, Nat.mem_sqfreeCoprimeFinset_iff.mpr
            ⟨Nat.pos_of_ne_zero hg_sq.ne_zero, (Nat.le_of_dvd hu1.1 hg_dvd).trans hu1.2.1,
              hg_sq, hu1.2.2.2.coprime_dvd_left hg_dvd⟩⟩
        exact Finset.mem_biUnion.mpr ⟨Nat.gcd (u ij.1) (u ij.2), hgS,
          Finset.mem_filter.mpr ⟨hu_pi, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩⟩
      have hq_le : ∀ q ∈ S.erase 1,
          (∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ q ∣ u ij.1 ∧ q ∣ u ij.2),
            ∏ i : Fin d, ((u i).totient : ℝ)⁻¹) ≤
          (((q.totient : ℝ)⁻¹) ^ 2) * G ^ d := by
        intro q hq
        have hqS := Finset.mem_of_mem_erase hq
        have hqi := Nat.mem_sqfreeCoprimeFinset_iff.mp hqS
        set Aq := (Fintype.piFinset (fun _ : Fin d ↦ S)).filter (fun u ↦ q ∣ u ij.1 ∧ q ∣ u ij.2)
        let f : (Fin d → ℕ) → (Fin d → ℕ) :=
          fun u i ↦ if i = ij.1 ∨ i = ij.2 then u i / q else u i
        have hf_inj : Set.InjOn f (Aq : Set (Fin d → ℕ)) := by
          intro u₁ hu₁ u₂ hu₂ hfeq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          ext i
          have hi := congr_fun hfeq i
          dsimp only [f] at hi
          by_cases h12 : i = ij.1 ∨ i = ij.2
          · rw [ite_of_true h12, ite_of_true h12] at hi
            rcases h12 with rfl | rfl
            · rw [← Nat.mul_div_cancel' h1.1, hi, Nat.mul_div_cancel' h2.1]
            · rw [← Nat.mul_div_cancel' h1.2, hi, Nat.mul_div_cancel' h2.2]
          · rwa [ite_of_false h12, ite_of_false h12] at hi
        have hf_sub : Aq.image f ⊆ Fintype.piFinset (fun _ : Fin d ↦ S) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          have hu_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
          have hdvd := (Finset.mem_filter.mp hu).2
          refine Fintype.mem_piFinset.mpr fun i ↦ ?_
          dsimp only [f]
          by_cases h12 : i = ij.1 ∨ i = ij.2
          · rw [ite_of_true h12]
            have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)
            have hqi_dvd : q ∣ u i := h12.elim (fun h ↦ h ▸ hdvd.1) (fun h ↦ h ▸ hdvd.2)
            have hdiv_dvd : u i / q ∣ u i := Nat.div_dvd_of_dvd hqi_dvd
            have hsq := hui.2.2.1.squarefree_of_dvd hdiv_dvd
            exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
              ⟨Nat.pos_of_ne_zero hsq.ne_zero, (Nat.div_le_self _ _).trans hui.2.1,
                hsq, hui.2.2.2.coprime_dvd_left hdiv_dvd⟩
          · rw [ite_of_false h12]; exact hu_pi i
        have hsum_eq :
            (∑ u ∈ Aq, ∏ i : Fin d, ((u i).totient : ℝ)⁻¹) =
            (((q.totient : ℝ)⁻¹) ^ 2) * ∑ v ∈ Aq.image f, ∏ i : Fin d, ((v i).totient : ℝ)⁻¹ := by
          rw [Finset.sum_image hf_inj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
          have hdvd := (Finset.mem_filter.mp hu).2
          have htot_i : ∀ i : Fin d, ((u i).totient : ℝ)⁻¹ =
              (if i = ij.1 ∨ i = ij.2 then (q.totient : ℝ)⁻¹ else 1) * ((f u i).totient : ℝ)⁻¹ := by
            intro i
            dsimp only [f]
            by_cases h12 : i = ij.1 ∨ i = ij.2
            · rw [ite_of_true h12, ite_of_true h12]
              have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)
              have hqi_dvd : q ∣ u i := h12.elim (fun h ↦ h ▸ hdvd.1) (fun h ↦ h ▸ hdvd.2)
              have hmul : q * (u i / q) = u i := Nat.mul_div_cancel' hqi_dvd
              have hsq_mul : Squarefree (q * (u i / q)) := by rw [hmul]; exact hui.2.2.1
              have hcop := (Nat.squarefree_mul_iff.mp hsq_mul).1
              have htot : (u i).totient = q.totient * (u i / q).totient := by
                conv_lhs => rw [← hmul]
                exact Nat.totient_mul hcop
              rw [htot, Nat.cast_mul, mul_inv]
            · rw [ite_of_false h12, ite_of_false h12, one_mul]
          simp_rw [htot_i]
          rw [Finset.prod_mul_distrib]
          congr 1
          have hpair_prod : (∏ i : Fin d, if i = ij.1 ∨ i = ij.2 then (q.totient : ℝ)⁻¹ else 1) =
              ((q.totient : ℝ)⁻¹) ^ 2 := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
              (fun i : Fin d ↦ i = ij.1 ∨ i = ij.2)]
            have h1 : Finset.univ.filter (fun i : Fin d ↦ i = ij.1 ∨ i = ij.2) = {ij.1, ij.2} := by
              ext i; simp
            have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ (i = ij.1 ∨ i = ij.2)),
                if i = ij.1 ∨ i = ij.2 then (q.totient : ℝ)⁻¹ else 1) = 1 :=
              Finset.prod_eq_one fun i hi ↦ ite_of_false (Finset.mem_filter.mp hi).2
            rw [h2, mul_one, h1, Finset.prod_pair hne]
            simp [sq]
          exact hpair_prod
        rw [hsum_eq]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc ∑ v ∈ Aq.image f, ∏ i : Fin d, ((v i).totient : ℝ)⁻¹
            ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S), ∏ i : Fin d, ((v i).totient : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦
                Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
          _ = G ^ d := by
              rw [Finset.sum_prod_piFinset S (fun (_ : Fin d) (u : ℕ) ↦ (u.totient : ℝ)⁻¹),
                Finset.prod_const, Finset.card_univ, Fintype.card_fin, hG_eq]
      calc ∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter
            (fun u ↦ ¬ (u ij.1).Coprime (u ij.2)),
            ∏ i : Fin d, ((u i).totient : ℝ)⁻¹
          ≤ ∑ u ∈ (S.erase 1).biUnion (fun q ↦ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter
              (fun u ↦ q ∣ u ij.1 ∧ q ∣ u ij.2)), ∏ i : Fin d, ((u i).totient : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair_biU fun _ _ _ ↦
              Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
        _ ≤ ∑ q ∈ S.erase 1, ∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter
              (fun u ↦ q ∣ u ij.1 ∧ q ∣ u ij.2), ∏ i : Fin d, ((u i).totient : ℝ)⁻¹ :=
            sum_biUnion_le_sum_of_nonneg_aux (S.erase 1) _ fun _ _ _ _ ↦
              Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
        _ ≤ ∑ q ∈ S.erase 1, (((q.totient : ℝ)⁻¹) ^ 2) * G ^ d := Finset.sum_le_sum hq_le
        _ = (∑ q ∈ S.erase 1, (((q.totient : ℝ)⁻¹) ^ 2)) * G ^ d := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 / ((B₀ : ℝ) - 1)) * G ^ d :=
            mul_le_mul_of_nonneg_right
              (Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le hB₀ hW_primes)
              (pow_nonneg (Nat.sqfreeTotientSum_nonneg W _) d)
    · rw [ite_of_false hne, Finset.sum_empty]
      exact mul_nonneg (div_nonneg (by norm_num) (by linarith))
        (pow_nonneg (Nat.sqfreeTotientSum_nonneg W _) d)
  calc _ ≤ M * ∑ u ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).filter
            (fun u ↦ ¬ Squarefree (∏ i, u i)),
            ∏ i : Fin d, ((u i).totient : ℝ)⁻¹ := hstep1
    _ ≤ M * ∑ u ∈ Finset.univ.biUnion pairSet, ∏ i : Fin d, ((u i).totient : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hM
    _ ≤ M * ∑ ij : Fin d × Fin d, ∑ u ∈ pairSet ij, ∏ i : Fin d, ((u i).totient : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_biUnion_le_sum_of_nonneg_aux Finset.univ pairSet
          fun _ _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hM
    _ ≤ M * ∑ _ij : Fin d × Fin d, ((2 / ((B₀ : ℝ) - 1)) * G ^ d) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_le) hM
    _ = (2 * (d : ℝ) ^ 2 * M / ((B₀ : ℝ) - 1)) * G ^ d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring


end PaperLib.SemiprimeSieve
