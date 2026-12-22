module

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Repeated-Unit Multiple Harmonic Numbers

Repeated-unit multiple harmonic numbers $H_n^{[r]}$ (`MultipleZeta.multipleHarmonicUnit`), their
step recurrences, nonnegativity, upper bounds against powers of harmonic numbers and
`MultipleZeta.boundedAntitoneSum`, summability of $\sum_n H_n^{[r]} / (n + 1)^k$ for $k \ge 2$,
the bridge to `MultipleZeta.multipleHarmonic` on repeated weight-$1$ indices, smoothness of the
real binomial polynomial $\lambda \mapsto \binom{\lambda}{n}$, and the iterated derivative formula
at $\lambda = 0$ expressing $\frac{(-1)^\alpha}{\alpha!} \frac{d^\alpha}{d\lambda^\alpha}
\binom{\lambda}{n}\big|_{\lambda=0}$ in terms of $H_{n-1}^{[\alpha - 1]}$.

## Main declarations

- `MultipleZeta.multipleHarmonicUnit`
- `MultipleZeta.multipleHarmonicUnit_zero_right`,
  `MultipleZeta.multipleHarmonicUnit_zero_left_succ`,
  `MultipleZeta.multipleHarmonicUnit_succ_succ`,
  `MultipleZeta.multipleHarmonicUnit_one_right`,
  `MultipleZeta.multipleHarmonicUnit_eq_zero_of_lt`,
  `MultipleZeta.multipleHarmonicUnit_nonneg`,
  `MultipleZeta.multipleHarmonicUnit_succ_eq_sum_range`
- `MultipleZeta.multipleHarmonicUnit_le_genHarmonic_pow`,
  `MultipleZeta.multipleHarmonicUnit_div_le_boundedAntitoneSum`,
  `MultipleZeta.summable_multipleHarmonicUnit_div_pow`
- `MultipleZeta.multipleHarmonicUnit_eq_multipleHarmonic`,
  `MultipleZeta.multipleHarmonicUnit_eq_sum_strictAnti`
- `MultipleZeta.contDiff_ringChoose_real`,
  `MultipleZeta.iteratedDeriv_ringChoose_zero`
-/

@[expose] public section

namespace MultipleZeta

open Finset

section MultipleHarmonicUnit

/-- Repeated-unit multiple harmonic number $H_n^{[r]}$, defined recursively by $H_n^{[0]} = 1$,
$H_0^{[r+1]} = 0$, and $H_{n+1}^{[r+1]} = H_n^{[r+1]} + H_n^{[r]} / (n + 1)$. -/
noncomputable def multipleHarmonicUnit : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => multipleHarmonicUnit n (r + 1) + multipleHarmonicUnit n r / (n + 1 : ℝ)

/-- At depth $r = 0$, $H_n^{[0]} = 1$. -/
@[simp, grind =] theorem multipleHarmonicUnit_zero_right (n : ℕ) :
    multipleHarmonicUnit n 0 = 1 := by cases n <;> rfl

/-- At $n = 0$ and positive depth $r + 1$, $H_0^{[r+1]} = 0$. -/
@[simp, grind =] theorem multipleHarmonicUnit_zero_left_succ (r : ℕ) :
    multipleHarmonicUnit 0 (r + 1) = 0 := rfl

/-- Step recurrence $H_{n+1}^{[r+1]} = H_n^{[r+1]} + H_n^{[r]} / (n + 1)$. -/
@[simp, grind =] theorem multipleHarmonicUnit_succ_succ (n r : ℕ) :
    multipleHarmonicUnit (n + 1) (r + 1) =
      multipleHarmonicUnit n (r + 1) + multipleHarmonicUnit n r / (n + 1 : ℝ) := rfl

/-- At depth $r = 1$, `multipleHarmonicUnit` agrees with `Harmonic.genHarmonic` at exponent $1$. -/
theorem multipleHarmonicUnit_one_right (n : ℕ) :
    multipleHarmonicUnit n 1 = Harmonic.genHarmonic n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [multipleHarmonicUnit_succ_succ, multipleHarmonicUnit_zero_right, ih,
      Harmonic.genHarmonic_succ, Real.rpow_neg_one, one_div, Nat.cast_add, Nat.cast_one]

/-- When $n < r$, $H_n^{[r]} = 0$. -/
theorem multipleHarmonicUnit_eq_zero_of_lt {n r : ℕ} (h : n < r) :
    multipleHarmonicUnit n r = 0 := by
  induction n generalizing r with
  | zero => obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); rfl
  | succ n ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [multipleHarmonicUnit_succ_succ, ih (by omega), ih (by omega), zero_div, add_zero]

/-- For every $n, r \in \mathbb{N}$, $0 \le H_n^{[r]}$. -/
theorem multipleHarmonicUnit_nonneg (n r : ℕ) : 0 ≤ multipleHarmonicUnit n r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r => exact add_nonneg (ih (r + 1)) (div_nonneg (ih r) (by positivity))

/-- Range-sum unfolding $H_n^{[r+1]} = \sum_{j=0}^{n-1} H_j^{[r]} / (j + 1)$. -/
theorem multipleHarmonicUnit_succ_eq_sum_range (n r : ℕ) :
    multipleHarmonicUnit n (r + 1) = ∑ j ∈ range n, multipleHarmonicUnit j r / (j + 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [multipleHarmonicUnit_succ_succ, ih, sum_range_succ]

/-- For every $n, r \in \mathbb{N}$, $H_n^{[r]} \le (H_{n, 1})^r$. -/
theorem multipleHarmonicUnit_le_genHarmonic_pow (n r : ℕ) :
    multipleHarmonicUnit n r ≤ (Harmonic.genHarmonic n 1) ^ r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      let H := Harmonic.genHarmonic n 1; let d := (1 : ℝ) / (n + 1 : ℝ)
      have hH : 0 ≤ H := Harmonic.genHarmonic_nonneg n 1; have hd : 0 ≤ d := by positivity
      have hpow : H ^ r ≤ (H + d) ^ r := pow_le_pow_left₀ hH (by linarith) r
      have hbin : H ^ (r + 1) + H ^ r * d ≤ (H + d) ^ (r + 1) := by
        rw [pow_succ, pow_succ (H + d), mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hpow hH) (mul_le_mul_of_nonneg_right hpow hd)
      have hih2 : multipleHarmonicUnit n r / (n + 1 : ℝ) ≤ H ^ r * d := by
        rw [show H ^ r * d = H ^ r / (n + 1 : ℝ) by dsimp only [d]; ring]
        exact div_le_div_of_nonneg_right (ih r) (by positivity)
      rw [multipleHarmonicUnit_succ_succ, show Harmonic.genHarmonic (n + 1) 1 = H + d by
        dsimp only [H, d]
        rw [Harmonic.genHarmonic_succ, Real.rpow_neg_one, one_div, Nat.cast_add, Nat.cast_one]]
      linarith [ih (r + 1)]

/-- Comparison $H_n^{[r]} / (n + 1) \le S(n, r)$ with `MultipleZeta.boundedAntitoneSum`. -/
theorem multipleHarmonicUnit_div_le_boundedAntitoneSum (n r : ℕ) :
    multipleHarmonicUnit n r / (n + 1 : ℝ) ≤ boundedAntitoneSum n r := by
  induction r generalizing n with
  | zero => rw [multipleHarmonicUnit_zero_right, boundedAntitoneSum_zero]
  | succ r ih =>
    rw [multipleHarmonicUnit_succ_eq_sum_range, boundedAntitoneSum_succ, div_eq_mul_inv,
      mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ ↦ ih j).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
        fun j _ _ ↦ boundedAntitoneSum_nonneg j r)) (by positivity)

/-- For $k \ge 2$ and $r \in \mathbb{N}$, $\sum_{n=0}^\infty H_n^{[r]} / (n + 1)^k$ is summable. -/
theorem summable_multipleHarmonicUnit_div_pow {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    Summable (fun n : ℕ ↦ multipleHarmonicUnit n r / ((n + 1 : ℝ) ^ k)) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (multipleHarmonicUnit_nonneg n r) (by positivity))
    (fun n ↦ ?_) (summable_boundedAntitoneSum_div_pow (by omega : 1 ≤ k - 1) r)
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', ← div_div]
  exact div_le_div_of_nonneg_right (multipleHarmonicUnit_div_le_boundedAntitoneSum n r)
    (by positivity)

private lemma strictAnti_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α} {tail : Fin r → α}
    (hhead : ∀ i : Fin r, tail i < head) (htail : StrictAnti tail) :
    StrictAnti (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact (lt_irrefl _ hi).elim
  · simpa using hhead i₂'
  · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
  · simpa using htail (Fin.succ_lt_succ_iff.mp hi)

private def strictAntiFinSuccEquiv (n r : ℕ) :
    {k : Fin (r + 1) → Fin (n + 1) // StrictAnti k} ≃
      {k : Fin (r + 1) → Fin n // StrictAnti k} ⊕ {k : Fin r → Fin n // StrictAnti k} where
  toFun k := if h : (k.val 0 : ℕ) < n then
      Sum.inl ⟨fun i ↦ ⟨(k.val i : ℕ), lt_of_le_of_lt (k.property.antitone (Fin.zero_le i)) h⟩,
        fun _ _ hij ↦ k.property hij⟩
    else Sum.inr ⟨fun i ↦ ⟨(k.val i.succ : ℕ), by
        have := (k.val 0).isLt; have := k.property (Fin.succ_pos i); omega⟩,
      fun _ _ hij ↦ k.property (Fin.succ_lt_succ_iff.mpr hij)⟩
  invFun
    | Sum.inl k => ⟨fun i ↦ ⟨(k.val i : ℕ), Nat.lt_succ_of_lt
        (k.val i).isLt⟩, fun _ _ hij ↦ k.property hij⟩
    | Sum.inr k =>
      ⟨Fin.cons ⟨n, Nat.lt_succ_self n⟩ (fun i ↦ ⟨(k.val i : ℕ), Nat.lt_succ_of_lt (k.val i).isLt⟩),
        strictAnti_fin_cons (fun i ↦ (k.val i).isLt) (fun _ _ hij ↦ k.property hij)⟩
  left_inv k := by
    dsimp only; split_ifs with h; · rfl
    · have h0 : (k.val 0 : ℕ) = n := by have := (k.val 0).isLt; omega
      exact Subtype.ext (funext fun i ↦ Fin.cases (Fin.ext h0.symm) (fun _ ↦ rfl) i)
  right_inv
    | Sum.inl k => by simp only [(k.val 0).isLt, ↓reduceDIte]
    | Sum.inr k => by simp

private lemma multipleHarmonic_replicate_pos_one (n r : ℕ) :
    multipleHarmonic n (List.replicate r (.pos 1)) =
      ∑ k : {k : Fin r → Fin n // StrictAnti k}, ∏ i : Fin r, 1 / ((k.val i : ℕ) + 1 : ℝ) := by
  rw [multipleHarmonic_def]
  have hlen : (List.replicate r (SignedIndex.pos 1)).length = r := List.length_replicate
  let e : {k : Fin r → Fin n // StrictAnti k} ≃
      {k : Fin (List.replicate r (SignedIndex.pos 1)).length → Fin n // StrictAnti k} :=
    ⟨fun k ↦ ⟨fun i ↦ k.val (i.cast hlen), fun _ _ hij ↦ k.property hij⟩,
     fun k ↦ ⟨fun i ↦ k.val
         (i.cast hlen.symm), fun _ _ hij ↦ k.property hij⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.sum_comp]; refine sum_congr rfl fun k _ ↦ ?_
  rw [← (finCongr hlen.symm).prod_comp]; exact prod_congr rfl fun i _ ↦ by simp [e]

/-- Bridge identifying `multipleHarmonicUnit n r` with
`multipleHarmonic n (List.replicate r (.pos 1))`. -/
theorem multipleHarmonicUnit_eq_multipleHarmonic (n r : ℕ) :
    multipleHarmonicUnit n r = multipleHarmonic n (List.replicate r (.pos 1)) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => rw [multipleHarmonicUnit_zero_left_succ, multipleHarmonic_zero_of_ne_nil (by simp)]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [multipleHarmonicUnit_succ_succ, ih (r + 1), ih r, multipleHarmonic_replicate_pos_one,
        multipleHarmonic_replicate_pos_one, multipleHarmonic_replicate_pos_one,
        ← (strictAntiFinSuccEquiv n r).symm.sum_comp, Fintype.sum_sum_type]
      congr 1; rw [sum_div]; refine sum_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_succ]; simp [strictAntiFinSuccEquiv, mul_comm, div_eq_mul_inv]

/-- Explicit strictly-decreasing tuple sum formula for `multipleHarmonicUnit n r`. -/
theorem multipleHarmonicUnit_eq_sum_strictAnti (n r : ℕ) :
    multipleHarmonicUnit n r =
      ∑ k : {k : Fin r → Fin n // StrictAnti k}, ∏ i : Fin r, (1 / ((k.val i : ℕ) + 1 : ℝ)) := by
  rw [multipleHarmonicUnit_eq_multipleHarmonic, multipleHarmonic_replicate_pos_one]

private lemma ringChoose_succ_real (l : ℝ) (n : ℕ) :
    Ring.choose l (n + 1) = (l - (n : ℝ)) / (n + 1 : ℝ) * Ring.choose l n := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose l (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose l n
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    ← Polynomial.C_eq_natCast, Polynomial.smeval_C, pow_one, pow_zero, zsmul_one, Int.cast_natCast,
    h2, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at h1
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn1]; exact mul_left_cancel₀ hfac (by linear_combination -h1)

/-- For every $n \in \mathbb{N}$, the real binomial polynomial $\lambda \mapsto \binom{\lambda}{n}$
is smooth ($C^\infty$). -/
theorem contDiff_ringChoose_real (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun l : ℝ ↦ Ring.choose l n) := by
  induction n with
  | zero => simpa only [Ring.choose_zero_right] using contDiff_const
  | succ n ih =>
    rw [funext fun l ↦ ringChoose_succ_real l n]
    exact ((contDiff_id.sub contDiff_const).div_const _).mul ih

/-- Iterated derivative of the binomial polynomial $\binom{\lambda}{n}$ at $\lambda = 0$:
for $n \ge 1$ and $\alpha \ge 1$,
$\frac{(-1)^\alpha}{\alpha!} \left.\frac{d^\alpha}{d\lambda^\alpha}
  \binom{\lambda}{n}\right|_{\lambda=0} = \frac{(-1)^n}{n} H_{n-1}^{[\alpha - 1]}$. -/
theorem iteratedDeriv_ringChoose_zero {n α : ℕ} (hn : 1 ≤ n) (hα : 1 ≤ α) :
    (-1 : ℝ) ^ α / (α.factorial : ℝ) * iteratedDeriv α (fun l : ℝ ↦ Ring.choose l n) 0 =
      (-1 : ℝ) ^ n / (n : ℝ) * multipleHarmonicUnit (n - 1) (α - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  clear hn hα; simp only [Nat.add_one_sub_one]
  induction m generalizing k with
  | zero =>
    rw [show (fun l : ℝ ↦ Ring.choose l 1) = fun l : ℝ ↦ l from funext Ring.choose_one_right,
      iteratedDeriv_fun_id_zero]
    rcases k with _ | k
    · simp
    · rw [ite_eq_right (by omega : k + 1 + 1 ≠ 1)]; simp
  | succ m ih =>
    let f : ℝ → ℝ := fun l ↦ (l - ((m + 1 : ℕ) : ℝ)) / ((m + 2 : ℕ) : ℝ)
    let g : ℝ → ℝ := fun l ↦ Ring.choose l (m + 1)
    have hfun : (fun l : ℝ ↦ Ring.choose l (m + 2)) = f * g := funext fun l ↦ by
      have h := ringChoose_succ_real l (m + 1)
      dsimp only [f, g, Pi.mul_apply]; push_cast at h ⊢; convert h using 2; ring
    have hderiv_f : ∀ i : ℕ, iteratedDeriv i f 0 =
        if i = 0 then -((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
        else if i = 1 then 1 / ((m + 2 : ℕ) : ℝ) else 0 := fun i ↦ by
      dsimp only [f]; rw [iteratedDeriv_div_const]; rcases i with _ | _ | i
      · simp
      · rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_sub_const, deriv_id'']; simp
      · rw [iteratedDeriv_succ', show deriv (fun l : ℝ ↦ l - ((m + 1 : ℕ) : ℝ)) =
            fun _ ↦ (1 : ℝ) from funext fun _ ↦ by rw [deriv_sub_const, deriv_id''],
          iteratedDeriv_const]; simp
    have hleib : iteratedDeriv (k + 1) (fun l : ℝ ↦ Ring.choose l (m + 2)) 0 =
        -(((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * iteratedDeriv (k + 1) g 0 +
          ((k + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * iteratedDeriv k g 0 := by
      have hf : ContDiffAt ℝ (k + 1 : ℕ) f 0 :=
        ((contDiff_id.sub contDiff_const).div_const _).contDiffAt
      have hg : ContDiffAt ℝ (k + 1 : ℕ) g 0 :=
        ((contDiff_ringChoose_real (m + 1)).of_le (by exact_mod_cast le_top)).contDiffAt
      rw [hfun, iteratedDeriv_mul hf hg, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero fun x _ ↦ by rw [hderiv_f]; simp, zero_add, hderiv_f 0, hderiv_f 1,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.add_one_sub_one]
      simp only [Nat.cast_one, one_mul, ↓reduceIte, Nat.one_ne_zero]; ring
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    rw [hleib, mul_add, show (-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        (-(((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * iteratedDeriv (k + 1) g 0) =
        -(((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) * iteratedDeriv (k + 1) g 0) by ring, ih k]
    cases k with
    | zero =>
      rw [iteratedDeriv_zero, show g 0 = 0 from Ring.choose_zero_succ ℝ m,
        pow_succ (-1 : ℝ) (m + 1)]
      simp only [multipleHarmonicUnit_zero_right, mul_zero, add_zero]; field_simp [hm1, hm2]
    | succ k =>
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
      rw [show (-1 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
          (((k + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * iteratedDeriv (k + 1) g 0) =
          -(1 / ((m + 2 : ℕ) : ℝ)) * ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
            iteratedDeriv (k + 1) g 0) by
        rw [pow_succ (-1 : ℝ) (k + 1), Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac, hk2, hm2], ih k, multipleHarmonicUnit_succ_succ,
        pow_succ (-1 : ℝ) (m + 1)]
      push_cast; field_simp [hm1, hm2]; ring

end MultipleHarmonicUnit

end MultipleZeta
