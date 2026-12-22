module

public import PaperLib.Analysis.QuantitativeRates.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.FormalizedPaper.XuRecurrence

/-!
# Quantitative Forms of Xu's Contraction-Perturbation Recurrence

This module establishes the quantitative convergence-rate versions of Xu's contraction-perturbation
lemma (Leu\c{s}tean--Pinto 2021, Proposition 4; Dinis--Pinto 2023, Lemma 2.9(1);
Leu\c{s}tean--Pinto 2024, Proposition 2.7), built directly on the exponential decay estimates in
`PaperLib.Analysis.FormalizedPaper.XuRecurrence` and the rate primitives in
`PaperLib.Analysis.QuantitativeRates.Basic`:

- Multiplicative perturbation form (`isRateOfConvergence_xu_mul`): if $a_n \in [0, 1]$ has
  divergent series with rate $\theta$, $0 \le s_n \le L$ ($L \in \mathbb{N}^*$),
  $s_{n+1} \le (1 - a_n) s_n + a_n b_n$, and $b_n \le (k + 1)^{-1}$ for $n \ge \psi(k)$, then
  $s_n \to 0$ with explicit rate $\Sigma(k) = \theta(\psi(2k+1) + \lceil \ln(2L(k+1)) \rceil) + 1$.
- Additive summable-error form (`isRateOfConvergence_xu_add`): if $c_n \ge 0$ has convergent
  series with Cauchy modulus $\chi$ and $s_{n+1} \le (1 - a_n) s_n + c_n$, then $s_n \to 0$ with
  explicit rate $\Sigma(k) = \theta(\chi(2k+1) + 1 + \lceil \ln(2L(k+1)) \rceil) + 1$.
- Concrete positive and sharpness witnesses.

## Main declarations

- `isRateOfConvergence_xu_mul`
- `isRateOfConvergence_xu_add`
- `xu_quantitative_positive_witness`
- `xu_quantitative_sharpness_witness`

## References

* Paulo Firmino, Laurentiu Leustean, *Quantitative results on a generalized viscosity
  approximation method*, arXiv:2512.09968 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Real Set

section QuantitativeXu

private lemma exp_neg_tail_sum_le {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) {L k N n : ℕ} (hL : 1 ≤ L)
    (hn : θ (N + Nat.ceil (Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)))) + 1 ≤ n) :
    N ≤ n ∧
      Real.exp (-∑ i ∈ Finset.range (n - N), a (N + i)) ≤ 1 / (2 * (L : ℝ) * ((k : ℝ) + 1)) := by
  set K : ℕ := Nat.ceil (Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)))
  have h2Lk_ge : (2 : ℝ) ≤ 2 * (L : ℝ) * ((k : ℝ) + 1) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)) :=
    Real.log_pos (by linarith)
  have hK_pos : 1 ≤ K := Nat.one_le_ceil_iff.mpr hlog_pos
  have hθ_ge : N + K - 1 ≤ θ (N + K) := hθ.sub_one_le ha (N + K)
  have hN_le_θ : N ≤ θ (N + K) := by omega
  have hN_lt_n : N < n := Nat.lt_of_le_of_lt hN_le_θ hn
  refine ⟨hN_lt_n.le, ?_⟩
  have hprefix_le : ∑ i ∈ Finset.range N, a i ≤ (N : ℝ) := by
    calc ∑ i ∈ Finset.range N, a i ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (ha i).2
      _ = (N : ℝ) := by simp
  have hrange_sub : Finset.range (θ (N + K) + 1) ⊆ Finset.range (N + (n - N)) := by
    rw [Nat.add_sub_of_le hN_lt_n.le]
    exact Finset.range_mono hn
  have hsplit : ∑ i ∈ Finset.range (N + (n - N)), a i =
      ∑ i ∈ Finset.range N, a i + ∑ i ∈ Finset.range (n - N), a (N + i) :=
    Finset.sum_range_add a N (n - N)
  have hsum_θ : (N : ℝ) + (K : ℝ) ≤ ∑ i ∈ Finset.range (N + (n - N)), a i := by
    have h := hθ (N + K)
    rw [Nat.cast_add] at h
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun i _ _ ↦ (ha i).1)
  have htail_ge : Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range (n - N), a (N + i) := by
    have hK_ge : Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)) ≤ (K : ℝ) := Nat.le_ceil _
    linarith
  have hneg : -∑ i ∈ Finset.range (n - N), a (N + i) ≤
      -Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)) := by linarith
  calc Real.exp (-∑ i ∈ Finset.range (n - N), a (N + i))
      ≤ Real.exp (-Real.log (2 * (L : ℝ) * ((k : ℝ) + 1))) := Real.exp_le_exp.mpr hneg
    _ = 1 / (2 * (L : ℝ) * ((k : ℝ) + 1)) := by
        rw [Real.exp_neg, Real.exp_log (by linarith), one_div]

/-- **Quantitative Xu Lemma (Multiplicative Form)**: if $a_n \in [0, 1]$, $0 \le s_n \le L$ with
$L \in \mathbb{N}^*$, $\sum a_n$ diverges with rate $\theta$, $s_{n+1} \le (1 - a_n) s_n + a_n b_n$,
and $b_n \le (k + 1)^{-1}$ for all $n \ge \psi(k)$, then $s_n \to 0$ with rate
$\Sigma(k) = \theta(\psi(2k + 1) + \lceil \ln(2L(k + 1)) \rceil) + 1$. -/
theorem isRateOfConvergence_xu_mul {a b s : ℕ → ℝ} {θ ψ : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hs₀ : ∀ n, 0 ≤ s n) (hsL : ∀ n, s n ≤ L)
    (hθ : IsRateOfDivergence a θ)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n)
    (hψ : ∀ k n : ℕ, ψ k ≤ n → b n ≤ 1 / ((k : ℝ) + 1)) :
    IsRateOfConvergence s 0
      (fun k ↦ θ (ψ (2 * k + 1) + Nat.ceil (Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)))) + 1) := by
  intro k n hn
  set N : ℕ := ψ (2 * k + 1)
  set δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
  obtain ⟨hNn, hexp_le⟩ := exp_neg_tail_sum_le ha hθ hL hn
  have hdec := max_sub_le_exp_neg_sum_mul_of_rec (U := s) (θ := a) (ε := b) (N := N) (δ := δ)
    (fun m _ ↦ (ha m).1) (fun m _ ↦ (ha m).2)
    (fun m hm ↦ by
      have hb := hψ (2 * k + 1) m hm
      have hcast : 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) = δ := by
        dsimp [δ]; push_cast; ring
      exact hb.trans_eq hcast)
    (fun m _ ↦ hrec m) (n - N)
  rw [Nat.add_sub_of_le hNn] at hdec
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hmax_le_L : max (s N - δ) 0 ≤ (L : ℝ) :=
    max_le (by linarith [hsL N, show 0 ≤ δ by positivity]) hL_pos.le
  have hprod_le : Real.exp (-∑ i ∈ Finset.range (n - N), a (N + i)) * max (s N - δ) 0 ≤ δ := by
    calc Real.exp (-∑ i ∈ Finset.range (n - N), a (N + i)) * max (s N - δ) 0
        ≤ (1 / (2 * (L : ℝ) * ((k : ℝ) + 1))) * (L : ℝ) :=
          mul_le_mul hexp_le hmax_le_L (le_max_right _ _) (by positivity)
      _ = δ := by dsimp [δ]; field_simp
  have hsn : s n ≤ 1 / ((k : ℝ) + 1) := by
    have h1 : s n - δ ≤ max (s n - δ) 0 := le_max_left _ _
    have hsum : δ + δ = 1 / ((k : ℝ) + 1) := by
      dsimp [δ]; field_simp; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  exact hsn

/-- **Quantitative Xu Lemma (Additive Form)**: if $a_n \in [0, 1]$, $0 \le c_n$, $0 \le s_n \le L$
with $L \in \mathbb{N}^*$, $\sum a_n$ diverges with rate $\theta$, $\sum c_n$ converges with
Cauchy modulus $\chi$, and $s_{n+1} \le (1 - a_n) s_n + c_n$, then $s_n \to 0$ with rate
$\Sigma(k) = \theta(\chi(2k + 1) + 1 + \lceil \ln(2L(k + 1)) \rceil) + 1$. -/
theorem isRateOfConvergence_xu_add {a c s : ℕ → ℝ} {θ χ : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc₀ : ∀ n, 0 ≤ c n)
    (hs₀ : ∀ n, 0 ≤ s n) (hsL : ∀ n, s n ≤ L)
    (hθ : IsRateOfDivergence a θ) (hχ : IsSeriesCauchyModulus c χ)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + c n) :
    IsRateOfConvergence s 0
      (fun k ↦ θ (χ (2 * k + 1) + 1 + Nat.ceil (Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)))) + 1) := by
  intro k n hn
  set N : ℕ := χ (2 * k + 1) + 1
  set δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
  obtain ⟨hNn, hexp_le⟩ := exp_neg_tail_sum_le ha hθ hL hn
  have hdec := max_sub_le_exp_neg_sum_mul_add_sum_of_rec
    (U := s) (θ := a) (ε := fun _ ↦ 0) (γ := c) (N := N) (δ := 0)
    (fun m _ ↦ (ha m).1) (fun m _ ↦ (ha m).2) (fun _ _ ↦ le_rfl)
    (fun m _ ↦ hc₀ m) (fun m _ ↦ by simpa only [mul_zero, add_zero] using hrec m) (n - N)
  rw [Nat.add_sub_of_le hNn] at hdec
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hmax_le_L : max (s N - 0) 0 ≤ (L : ℝ) := by
    rw [sub_zero]
    exact max_le (hsL N) hL_pos.le
  have hprod_le : Real.exp (-∑ i ∈ Finset.range (n - N), a (N + i)) * max (s N - 0) 0 ≤ δ := by
    calc Real.exp (-∑ i ∈ Finset.range (n - N), a (N + i)) * max (s N - 0) 0
        ≤ (1 / (2 * (L : ℝ) * ((k : ℝ) + 1))) * (L : ℝ) :=
          mul_le_mul hexp_le hmax_le_L (le_max_right _ _) (by positivity)
      _ = δ := by dsimp [δ]; field_simp
  have hsum_c : ∑ i ∈ Finset.range (n - N), c (N + i) ≤ δ := by
    rcases eq_or_lt_of_le hNn with hEq | hlt
    · have hsub0 : n - N = 0 := Nat.sub_eq_zero_of_le hEq.ge
      rw [hsub0, Finset.range_zero, Finset.sum_empty]
      positivity
    · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hNn
      have hm_eq : n - N = p := by omega
      rw [hm_eq]
      have hNdef : N = χ (2 * k + 1) + 1 := rfl
      have hshift_eq : ∑ i ∈ Finset.range p, c (N + i) =
          ∑ j ∈ Finset.Icc (χ (2 * k + 1) + 1) (χ (2 * k + 1) + p), c j := by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp
        · refine Finset.sum_bij (fun i _ ↦ N + i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro i hi
            rw [Finset.mem_range] at hi
            rw [Finset.mem_Icc]
            omega
          · intro i₁ _ i₂ _ h
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            refine ⟨j - N, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hshift_eq]
      have htail := sum_Icc_le_of_isSeriesCauchyModulus hc₀ hχ (k := 2 * k + 1)
        (n := χ (2 * k + 1)) le_rfl p
      have hcast : 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) = δ := by
        dsimp [δ]; push_cast; ring
      exact htail.trans_eq hcast
  have hsn : s n ≤ 1 / ((k : ℝ) + 1) := by
    have h1 : s n ≤ max (s n - 0) 0 := by rw [sub_zero]; exact le_max_left _ _
    have hsum : δ + δ = 1 / ((k : ℝ) + 1) := by
      dsimp [δ]; field_simp; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  exact hsn

end QuantitativeXu

section Witnesses

/-- Positive witness for `isRateOfConvergence_xu_mul`: with $a_n = \frac{1}{n+2}$, $b_n = 0$,
$s_n = \frac{1}{n+1}$, $L = 1$, $\theta(n) = 4^{n+1} - 2$, and $\psi(k) = 0$, all hypotheses hold
and the explicit Xu rate $\theta(\lceil \ln(2(k+1)) \rceil) + 1$ is valid. -/
theorem xu_quantitative_positive_witness :
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let b : ℕ → ℝ := fun _ ↦ 0
    let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let θ : ℕ → ℕ := fun n ↦ 4 ^ (n + 1) - 2
    (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧ IsRateOfDivergence a θ ∧
      (∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n) ∧
      IsRateOfConvergence s 0
        (fun k ↦ θ (0 + Nat.ceil (Real.log (2 * (1 : ℝ) * ((k : ℝ) + 1)))) + 1) := by
  intro a b s θ
  have ha_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have ha_icc : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [a]; positivity,
      by dsimp [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hθ_shift : IsRateOfDivergence a θ := by
    have h := isRateOfDivergence_harmonic_pow_four.shift_of_mem_Icc ha_mem 1
    have hmono : Monotone (fun n : ℕ ↦ 4 ^ n - 1) := by
      intro m n hmn
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hmn) 1
    have hmax := maxPrefix_eq_self_of_mono hmono
    have hθ_eq : (fun n : ℕ ↦ (fun m : ℕ ↦ 4 ^ m - 1) (n + 1) - 1) = θ := by
      ext m; dsimp [θ]; omega
    have ha_eq : (fun k : ℕ ↦ (1 : ℝ) / ((↑(k + 1) : ℝ) + 1)) = a := by
      ext k; dsimp [a]; push_cast; ring
    rw [hmax, hθ_eq, ha_eq] at h
    exact h
  have hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n := fun n ↦ by
    dsimp [s, a, b]
    rw [mul_zero, add_zero]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlhs : 1 - 1 / ((n : ℝ) + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      field_simp; ring
    rw [hlhs, div_mul_div_comm]
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  refine ⟨ha_icc, hθ_shift, hrec, ?_⟩
  have h := isRateOfConvergence_xu_mul (a := a) (b := b) (s := s) (θ := θ) (ψ := fun _ ↦ 0)
    (L := 1) le_rfl ha_icc (fun n ↦ by dsimp [s]; positivity)
    (fun n ↦ by
      dsimp [s]
      rw [Nat.cast_one, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n])
    hθ_shift hrec (fun k _ _ ↦ by dsimp [b]; positivity)
  simpa only [Nat.cast_one] using h

/-- Sharpness witness for `isRateOfConvergence_xu_add`: if $a_n = \frac{1}{n+1}$ (divergent),
$c_n = 1$ (non-summable additive error, failing `IsSeriesCauchyModulus`), and $s_n = 1$, the
recurrence $s_{n+1} \le (1 - a_n) s_n + c_n$ holds yet $s_n \not\to 0$. -/
theorem xu_quantitative_sharpness_witness :
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let c : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → ℝ := fun _ ↦ 1
    (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧ IsRateOfDivergence a (fun n ↦ 4 ^ n - 1) ∧
      (∀ n, s (n + 1) ≤ (1 - a n) * s n + c n) ∧
      ¬ ∃ Φ : ℕ → ℕ, IsRateOfConvergence s 0 Φ := by
  intro a c s
  refine ⟨fun n ↦ ⟨by dsimp [a]; positivity, div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩,
    isRateOfDivergence_harmonic_pow_four, fun n ↦ ?_, ?_⟩
  · dsimp [s, a, c]
    have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := sub_nonneg.mpr
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    linarith [show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]
  · rintro ⟨Φ, hΦ⟩
    have h := hΦ 1 (Φ 1) le_rfl
    norm_num [s, Real.dist_eq] at h

end Witnesses
