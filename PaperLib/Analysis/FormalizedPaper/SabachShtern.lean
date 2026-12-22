module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Sabach--Shtern Recurrence and Linear Convergence Rates

Quantitative convergence rates for Halpern, viscosity, sequential averaging, and proximal point
iterations frequently rely on the scalar recurrence lemma of Sabach and Shtern (2017) in the
formulation developed by Leuștean and Pinto (2023) and Cheval and Leuștean (2023). Given a sequence
bounded recursively by
`s (n + 1) ≤ (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n`
with `a n = N / (γ * (n + J))`, `2 ≤ N ≤ J`, `0 < γ ≤ 1`, `c n ≤ L`, and `s 0 ≤ L`, the lemma
delivers the explicit `O(1 / n)` bound `s n ≤ J * L / (γ * (n + J))`, from which linear rates of
convergence to zero follow immediately.

This module defines convergence rates `IsConvergenceRate`, establishes their monotonicity,
comparison, `Tendsto` to zero, and rate-extraction API (with explicit domain guards avoiding
totalized division and natural-subtraction defaults), proves the Sabach--Shtern recurrence bound in
direct and sequence-parameterized forms, and provides positive tightness and sharpness witnesses
demonstrating that both `2 ≤ N` and `N ≤ J` are essential.

## Main declarations

- `IsConvergenceRate`: predicate asserting `∀ k : ℕ, ∀ n ≥ φ k, b n ≤ 1 / ((k : ℝ) + 1)`.
- `isConvergenceRate_def`, `isConvergenceRate_iff`: definitional equality and `@[simp, grind =]`
  characterization of `IsConvergenceRate`.
- `IsConvergenceRate.mono`, `IsConvergenceRate.of_le`, `IsConvergenceRate.tendsto_zero`:
  rate monotonicity, sequence comparison, and convergence to `0` for eventually nonnegative
  sequences.
- `isConvergenceRate_of_le_div`, `isConvergenceRate_nat_sub`: guarded rate-extraction lemmas from
  hyperbolic bounds `b n ≤ C / (n + D)` and natural-coefficient bounds `b n ≤ K / (n + D)` with
  `φ k = K * (k + 1) - D`.
- `sabach_shtern_le`, `sabach_shtern_le_of_eq`: the Sabach--Shtern recurrence bound
  `s n ≤ J * L / (γ * (n + J))` under `0 ≤ L`, `2 ≤ N ≤ J`, `0 < γ ≤ 1`, `c n ≤ L`, and `s 0 ≤ L`.
- `sabach_shtern_positive_witness`: tight nontrivial witness `s n = 2 / (n + 2)` achieving equality
  in `sabach_shtern_le`, explicit linear convergence rate `k ↦ 2 * (k + 1) - 2`, and limit `0`.
- `sabach_shtern_sharpness_N_lt_two`, `sabach_shtern_sharpness_J_lt_N`: sharpness counterexamples
  at `n = 1` showing that neither `2 ≤ N` nor `N ≤ J` can be omitted.
- `not_isConvergenceRate_const_one`: negative witness showing the constant sequence `1` admits no
  convergence rate towards `0`.

## References

* Horaţiu Cheval, Laurenţiu Leuştean, *Linear rates of asymptotic regularity for Halpern-type
  iterations*, arXiv:2303.05406 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology

section ConvergenceRates

/-- A sequence `φ : ℕ → ℕ` is a rate of convergence of a real sequence `b : ℕ → ℝ` towards `0` if
`b n ≤ 1 / ((k : ℝ) + 1)` for every `k : ℕ` and every `n ≥ φ k`. -/
def IsConvergenceRate (b : ℕ → ℝ) (φ : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ n ≥ φ k, b n ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality unfolding `IsConvergenceRate`. -/
theorem isConvergenceRate_def (b : ℕ → ℝ) (φ : ℕ → ℕ) :
    IsConvergenceRate b φ = (∀ k : ℕ, ∀ n ≥ φ k, b n ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Pointwise characterization of `IsConvergenceRate`. -/
@[simp, grind =]
theorem isConvergenceRate_iff {b : ℕ → ℝ} {φ : ℕ → ℕ} :
    IsConvergenceRate b φ ↔ ∀ k : ℕ, ∀ n ≥ φ k, b n ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Any pointwise upper bound `ψ` on a convergence rate `φ` is again a convergence rate for the
same sequence `b`. -/
theorem IsConvergenceRate.mono {b : ℕ → ℝ} {φ ψ : ℕ → ℕ} (h : IsConvergenceRate b φ)
    (hφψ : ∀ k, φ k ≤ ψ k) : IsConvergenceRate b ψ :=
  fun k n hn ↦ h k n ((hφψ k).trans hn)

/-- Convergence rates transfer downward along pointwise inequalities between real sequences. -/
theorem IsConvergenceRate.of_le {b₁ b₂ : ℕ → ℝ} {φ : ℕ → ℕ} (h₁ : IsConvergenceRate b₁ φ)
    (hle : ∀ n, b₂ n ≤ b₁ n) : IsConvergenceRate b₂ φ :=
  fun k n hn ↦ (hle n).trans (h₁ k n hn)

/-- If `b : ℕ → ℝ` is eventually nonnegative and admits a convergence rate `φ`, then `b`
converges to `0` along `Filter.atTop`. -/
theorem IsConvergenceRate.tendsto_zero {b : ℕ → ℝ} {φ : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 0 ≤ b n) (h : IsConvergenceRate b φ) : Tendsto b atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun l hl ↦ hb.mono fun _ hn ↦ hl.trans_le hn, fun u hu ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hu
  exact (eventually_ge_atTop (φ k)).mono fun n hn ↦ (h k n hn).trans_lt hk

/-- Rate extraction from a hyperbolic bound `b n ≤ C / ((n : ℝ) + D)` valid for `n ≥ N₀` with
`0 ≤ C` and strictly positive denominator `(n : ℝ) + D > 0` for `n ≥ N₀`. -/
theorem isConvergenceRate_of_le_div {b : ℕ → ℝ} {N₀ : ℕ} {C D : ℝ} (hC : 0 ≤ C)
    (hD : ∀ n ≥ N₀, (0 : ℝ) < (n : ℝ) + D) (hb : ∀ n ≥ N₀, b n ≤ C / ((n : ℝ) + D))
    {φ : ℕ → ℕ} (hN₀ : ∀ k : ℕ, N₀ ≤ φ k)
    (hφ : ∀ k : ℕ, C * ((k : ℝ) + 1) ≤ (φ k : ℝ) + D) :
    IsConvergenceRate b φ := by
  intro k n hn
  have hn₀ : N₀ ≤ n := (hN₀ k).trans hn
  have hφ_pos : (0 : ℝ) < (φ k : ℝ) + D := hD (φ k) (hN₀ k)
  have hφ_le_n : (φ k : ℝ) + D ≤ (n : ℝ) + D := by gcongr
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc
    b n ≤ C / ((n : ℝ) + D) := hb n hn₀
    _ ≤ C / ((φ k : ℝ) + D) := div_le_div_of_nonneg_left hC hφ_pos hφ_le_n
    _ ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hφ_pos hk_pos, one_mul]
      exact hφ k

/-- Explicit linear convergence rate `fun k ↦ K * (k + 1) - D` extracted from a natural-coefficient
hyperbolic bound `b n ≤ (K : ℝ) / ((n : ℝ) + (D : ℝ))` valid for `n ≥ N₀` under `1 ≤ K` and
`N₀ + D ≤ K`. -/
theorem isConvergenceRate_nat_sub {b : ℕ → ℝ} {N₀ K D : ℕ} (hK : 1 ≤ K) (hKD : N₀ + D ≤ K)
    (hb : ∀ n ≥ N₀, b n ≤ (K : ℝ) / ((n : ℝ) + (D : ℝ))) :
    IsConvergenceRate b (fun k ↦ K * (k + 1) - D) := by
  refine isConvergenceRate_of_le_div (N₀ := K - D) (C := (K : ℝ)) (D := (D : ℝ))
    (Nat.cast_nonneg K) ?_ ?_ ?_ ?_
  · intro n hn
    have hDK : D ≤ K := (Nat.le_add_left D N₀).trans hKD
    have hK_le : K ≤ n + D := by
      calc
        K = K - D + D := (Nat.sub_add_cancel hDK).symm
        _ ≤ n + D := Nat.add_le_add_right hn D
    have hpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hle : (K : ℝ) ≤ (n : ℝ) + (D : ℝ) := by exact_mod_cast hK_le
    exact hpos.trans_le hle
  · intro n hn
    have hn₀ : N₀ ≤ n := (Nat.le_sub_of_add_le hKD).trans hn
    exact hb n hn₀
  · intro k
    exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_right K (Nat.succ_pos k)) D
  · intro k
    have hD_le : D ≤ K * (k + 1) :=
      ((Nat.le_add_left D N₀).trans hKD).trans (Nat.le_mul_of_pos_right K (Nat.succ_pos k))
    have heq : (K * (k + 1) - D) + D = K * (k + 1) := Nat.sub_add_cancel hD_le
    have heqR : ((K * (k + 1) - D : ℕ) : ℝ) + (D : ℝ) = (K : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast heq
    exact heqR.ge

end ConvergenceRates

section SabachShtern

/-- **Sabach--Shtern recurrence lemma**: if `0 ≤ L`, `2 ≤ N ≤ J`, `0 < γ ≤ 1`, `c n ≤ L` for all
`n : ℕ`, `s 0 ≤ L`, and
`s (n + 1) ≤ (1 - γ * (N / (γ * ((n + 1 : ℕ) + J)))) * s n +`
`(N / (γ * (n + J)) - N / (γ * ((n + 1 : ℕ) + J))) * c n`
for all `n : ℕ`, then `s n ≤ J * L / (γ * (n + J))` for all `n : ℕ`. -/
theorem sabach_shtern_le {L J N γ : ℝ} (hL : 0 ≤ L) (hN : 2 ≤ N) (hNJ : N ≤ J)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {c s : ℕ → ℝ} (hc : ∀ n, c n ≤ L) (hs₀ : s 0 ≤ L)
    (hs_rec : ∀ n, s (n + 1) ≤ (1 - γ * (N / (γ * (((n + 1 : ℕ) : ℝ) + J)))) * s n +
      (N / (γ * ((n : ℝ) + J)) - N / (γ * (((n + 1 : ℕ) : ℝ) + J))) * c n)
    (n : ℕ) :
    s n ≤ J * L / (γ * ((n : ℝ) + J)) := by
  induction n with
  | zero =>
    have hJ : 0 < J := lt_of_lt_of_le (by norm_num) (hN.trans hNJ)
    have hJ_ne : J ≠ 0 := hJ.ne'
    have hγ_ne : γ ≠ 0 := hγ₀.ne'
    calc
      s 0 ≤ L := hs₀
      _ ≤ L / γ := (le_div_iff₀ hγ₀).mpr (mul_le_of_le_one_right hL hγ₁)
      _ = J * L / (γ * ((0 : ℕ) + J)) := by
        simp only [Nat.cast_zero, zero_add]
        field_simp
  | succ n ih =>
    have hJ : 0 < J := lt_of_lt_of_le (by norm_num) (hN.trans hNJ)
    have hd0 : 0 < (n : ℝ) + J := by positivity
    have hd1 : 0 < ((n + 1 : ℕ) : ℝ) + J := by positivity
    set a0 : ℝ := N / (γ * ((n : ℝ) + J))
    set a1 : ℝ := N / (γ * (((n + 1 : ℕ) : ℝ) + J))
    have hcoeff1 : 0 ≤ 1 - γ * a1 := by
      have hN_le : N ≤ ((n + 1 : ℕ) : ℝ) + J := by
        have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hdiv_le : N / (((n + 1 : ℕ) : ℝ) + J) ≤ 1 := (div_le_one hd1).mpr hN_le
      have hsimp : γ * a1 = N / (((n + 1 : ℕ) : ℝ) + J) := by
        dsimp only [a1]
        field_simp
      linarith
    have hcoeff2 : 0 ≤ a0 - a1 := by
      have hN0 : 0 ≤ N := by linarith
      have hd_le : γ * ((n : ℝ) + J) ≤ γ * (((n + 1 : ℕ) : ℝ) + J) := by
        push_cast
        gcongr
        linarith
      have hden0 : 0 < γ * ((n : ℝ) + J) := mul_pos hγ₀ hd0
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hN0 hden0 hd_le)
    have hstep : s (n + 1) ≤ (1 - γ * a1) * (J * L / (γ * ((n : ℝ) + J))) + (a0 - a1) * L := by
      calc
        s (n + 1) ≤ (1 - γ * a1) * s n + (a0 - a1) * c n := hs_rec n
        _ ≤ (1 - γ * a1) * (J * L / (γ * ((n : ℝ) + J))) + (a0 - a1) * L := by
          gcongr
          exact hc n
    have hrem :
        0 ≤ L * ((N - 2) * J + (J - N)) / (γ * ((n : ℝ) + J) * (((n + 1 : ℕ) : ℝ) + J)) := by
      have hnum : 0 ≤ L * ((N - 2) * J + (J - N)) := by
        refine mul_nonneg hL (add_nonneg (mul_nonneg ?_ hJ.le) ?_) <;> linarith
      exact div_nonneg hnum (by positivity)
    have hid :
        J * L / (γ * (((n + 1 : ℕ) : ℝ) + J)) -
            ((1 - γ * a1) * (J * L / (γ * ((n : ℝ) + J))) + (a0 - a1) * L) =
          L * ((N - 2) * J + (J - N)) /
            (γ * ((n : ℝ) + J) * (((n + 1 : ℕ) : ℝ) + J)) := by
      dsimp only [a0, a1]
      push_cast
      field_simp
      ring
    linarith

/-- Sequence-parameterized form of the Sabach--Shtern recurrence lemma with
`a n = N / (γ * (n + J))` supplied as an explicit hypothesis `ha`. -/
theorem sabach_shtern_le_of_eq {L J N γ : ℝ} (hL : 0 ≤ L) (hN : 2 ≤ N) (hNJ : N ≤ J)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {a c s : ℕ → ℝ} (ha : ∀ n, a n = N / (γ * ((n : ℝ) + J)))
    (hc : ∀ n, c n ≤ L) (hs₀ : s 0 ≤ L)
    (hs_rec : ∀ n, s (n + 1) ≤ (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n) (n : ℕ) :
    s n ≤ J * L / (γ * ((n : ℝ) + J)) := by
  refine sabach_shtern_le hL hN hNJ hγ₀ hγ₁ hc hs₀ (fun m ↦ ?_) n
  simpa only [ha m, ha (m + 1)] using hs_rec m

end SabachShtern

section Witnesses

/-- Tight active positive witness for `sabach_shtern_le`, `isConvergenceRate_nat_sub`, and
`IsConvergenceRate.tendsto_zero`: with `L = 1`, `N = 2`, `J = 2`, `γ = 1`, `c n = 1`, and
`s n = 2 / ((n : ℝ) + 2)`, all hypotheses hold with equality, `s n = J * L / (γ * (n + J))`,
`IsConvergenceRate s (fun k ↦ 2 * (k + 1) - 2)`, and `Tendsto s atTop (𝓝 0)`. -/
theorem sabach_shtern_positive_witness :
    let L : ℝ := 1
    let N : ℝ := 2
    let J : ℝ := 2
    let γ : ℝ := 1
    let a : ℕ → ℝ := fun n ↦ N / (γ * ((n : ℝ) + J))
    let c : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
    (0 ≤ L ∧ 2 ≤ N ∧ N ≤ J ∧ 0 < γ ∧ γ ≤ 1) ∧
      (∀ n, 0 < s n) ∧ (∀ n, c n ≤ L) ∧ s 0 ≤ L ∧
      (∀ n, s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n) ∧
      (∀ n, s n = J * L / (γ * ((n : ℝ) + J))) ∧
      IsConvergenceRate s (fun k ↦ 2 * (k + 1) - 2) ∧
      Tendsto s atTop (𝓝 0) := by
  intro L N J γ a c s
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by dsimp only [s]; positivity
  have hs_rec_eq : ∀ n, s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n := by
    intro n
    dsimp only [s, a, c, L, N, J, γ]
    push_cast
    have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hs_eq : ∀ n, s n = J * L / (γ * ((n : ℝ) + J)) := fun n ↦ by
    dsimp only [s, L, J, γ]
    ring
  have hs_le : ∀ n, s n ≤ (2 : ℝ) / ((n : ℝ) + (2 : ℕ)) := fun n ↦ by
    have h := sabach_shtern_le_of_eq (L := L) (J := J) (N := N) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ rfl) (fun _ ↦ by norm_num [c, L]) (by norm_num [s, L])
      (fun m ↦ (hs_rec_eq m).le) n
    simpa only [J, L, γ, one_mul, mul_one, Nat.cast_ofNat] using h
  have hrate : IsConvergenceRate s (fun k ↦ 2 * (k + 1) - 2) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := 2) (D := 2) (by norm_num) (by norm_num)
      fun n _ ↦ hs_le n
  have hlim : Tendsto s atTop (𝓝 0) :=
    hrate.tendsto_zero (Eventually.of_forall fun n ↦ (hs_pos n).le)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hs_pos, fun _ ↦ by norm_num [c, L], by norm_num [s, L], hs_rec_eq, hs_eq, hrate, hlim⟩

/-- Sharpness witness for the hypothesis `2 ≤ N` in `sabach_shtern_le`: for `N = 1`, `J = 2`,
`γ = 1`, `L = 1`, `c n = 1`, and `s` defined by `s 0 = 1` and
`s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n`, all remaining hypotheses hold
(with `1 ≤ N` and `0 ≤ s n`), yet `J * L / (γ * ((1 : ℝ) + J)) < s 1` (`2 / 3 < 5 / 6`). -/
theorem sabach_shtern_sharpness_N_lt_two :
    let L : ℝ := 1
    let N : ℝ := 1
    let J : ℝ := 2
    let γ : ℝ := 1
    let a : ℕ → ℝ := fun n ↦ N / (γ * ((n : ℝ) + J))
    let c : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → ℝ := Nat.rec 1 fun n sn ↦ (1 - γ * a (n + 1)) * sn + (a n - a (n + 1)) * c n
    (0 ≤ L ∧ 1 ≤ N ∧ N ≤ J ∧ 0 < γ ∧ γ ≤ 1) ∧
      (∀ n, 0 ≤ s n) ∧ (∀ n, c n ≤ L) ∧ s 0 ≤ L ∧
      (∀ n, s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n) ∧
      J * L / (γ * ((1 : ℝ) + J)) < s 1 := by
  intro L N J γ a c s
  have hs_nonneg : ∀ n, 0 ≤ s n := by
    intro n
    induction n with
    | zero => norm_num [s]
    | succ n ih =>
      have h1 : 0 ≤ 1 - γ * a (n + 1) := by
        dsimp only [a, N, J, γ]
        rw [one_mul, one_mul, sub_nonneg, div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
      have h2 : 0 ≤ a n - a (n + 1) := by
        dsimp only [a, N, J, γ]
        rw [sub_nonneg]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        push_cast
        linarith
      have hstep : s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n := rfl
      rw [hstep]
      exact add_nonneg (mul_nonneg h1 ih) (mul_nonneg h2 (by norm_num [c]))
  have hs1 : J * L / (γ * ((1 : ℝ) + J)) < s 1 := by
    dsimp only [s, a, c, L, N, J, γ]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hs_nonneg, fun _ ↦ by norm_num [c, L], by norm_num [s, L], fun _ ↦ rfl, hs1⟩

/-- Sharpness witness for the hypothesis `N ≤ J` in `sabach_shtern_le`: for `N = 2`, `J = 1`,
`γ = 1`, `L = 1`, `c n = 1`, and `s` defined by `s 0 = 1` and
`s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n`, all remaining hypotheses hold
(with `2 ≤ N`, `1 ≤ J`, and `0 ≤ s n`), yet `J * L / (γ * ((1 : ℝ) + J)) < s 1` (`1 / 2 < 1`). -/
theorem sabach_shtern_sharpness_J_lt_N :
    let L : ℝ := 1
    let N : ℝ := 2
    let J : ℝ := 1
    let γ : ℝ := 1
    let a : ℕ → ℝ := fun n ↦ N / (γ * ((n : ℝ) + J))
    let c : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → ℝ := Nat.rec 1 fun n sn ↦ (1 - γ * a (n + 1)) * sn + (a n - a (n + 1)) * c n
    (0 ≤ L ∧ 2 ≤ N ∧ 1 ≤ J ∧ 0 < γ ∧ γ ≤ 1) ∧
      (∀ n, 0 ≤ s n) ∧ (∀ n, c n ≤ L) ∧ s 0 ≤ L ∧
      (∀ n, s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n) ∧
      J * L / (γ * ((1 : ℝ) + J)) < s 1 := by
  intro L N J γ a c s
  have hs_nonneg : ∀ n, 0 ≤ s n := by
    intro n
    induction n with
    | zero => norm_num [s]
    | succ n ih =>
      have h1 : 0 ≤ 1 - γ * a (n + 1) := by
        dsimp only [a, N, J, γ]
        rw [one_mul, one_mul, sub_nonneg, div_le_one (by positivity)]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 0 ≤ a n - a (n + 1) := by
        dsimp only [a, N, J, γ]
        rw [sub_nonneg]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        push_cast
        linarith
      have hstep : s (n + 1) = (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n := rfl
      rw [hstep]
      exact add_nonneg (mul_nonneg h1 ih) (mul_nonneg h2 (by norm_num [c]))
  have hs1 : J * L / (γ * ((1 : ℝ) + J)) < s 1 := by
    dsimp only [s, a, c, L, N, J, γ]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hs_nonneg, fun _ ↦ by norm_num [c, L], by norm_num [s, L], fun _ ↦ rfl, hs1⟩

/-- Negative witness for `IsConvergenceRate`: the constant sequence `1` admits no convergence rate
towards `0`. -/
theorem not_isConvergenceRate_const_one :
    ∀ φ : ℕ → ℕ, ¬ IsConvergenceRate (fun _ ↦ (1 : ℝ)) φ := by
  intro φ h
  have h1 := h 1 (φ 1) le_rfl
  norm_num at h1

end Witnesses
