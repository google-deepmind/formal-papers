module

public import PaperLib.Analysis.Asymptotics.FactoriallyDivergent.Scale
public import Mathlib.RingTheory.LaurentSeries

/-!
# Algebra and Formal Differentiation of Factorially Divergent Power Series

This module proves Cauchy product closure of $\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$,
Borinsky's Leibniz derivation rule $\mathcal{A}^\alpha_\beta(fg) = (\mathcal{A}^\alpha_\beta f)g
+ f(\mathcal{A}^\alpha_\beta g)$, the bundled $\mathbb{R}$-subalgebra
`PowerSeries.factoriallyDivergentSubalgebra`, the $\mathbb{R}$-linear operator
`PowerSeries.asymptoticDerivLinearMap`, and compatibility with formal differentiation in both
power-series and formal Laurent-series formulations.

## Main declarations

- `PowerSeries.HasFactorialExpansion.mul`, `PowerSeries.IsFactoriallyDivergent.mul`,
  `PowerSeries.asymptoticDeriv_mul`: Cauchy product closure and Leibniz derivation identity.
- `PowerSeries.IsFactoriallyDivergent.pow`, `PowerSeries.asymptoticDeriv_pow`: power rule.
- `PowerSeries.factoriallyDivergentSubalgebra`, `PowerSeries.asymptoticDerivLinearMap`: bundled
  $\mathbb{R}$-subalgebra $\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ and $\mathbb{R}$-linear
  operator $\mathcal{A}^\alpha_\beta$.
- `PowerSeries.IsFactoriallyDivergent.derivative`, `PowerSeries.asymptoticDeriv_derivative`,
  `PowerSeries.IsFactoriallyDivergent.X_mul_derivative`,
  `PowerSeries.asymptoticDeriv_X_mul_derivative`,
  `PowerSeries.IsFactoriallyDivergent.X_sq_mul_derivative`,
  `PowerSeries.asymptoticDeriv_X_sq_mul_derivative`,
  `PowerSeries.ofPowerSeries_asymptoticDeriv_derivative`: formal differentiation compatibility.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators Nat

namespace PowerSeries

/-! ### Product Closure, Leibniz Rule, and Subalgebra Structure -/

lemma exists_abs_le_of_isBigO_atTop {u v : ℕ → ℝ} (K : ℕ)
    (hpos : ∀ m ≥ K, 0 < v m) (ho : u =O[atTop] v) :
    ∃ C > 0, ∀ m ≥ K, |u m| ≤ C * v m := by
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp ho
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀_ev
  let M₀ := max K N₀
  let C : ℝ := 1 + max C₀ 0 + ∑ j ∈ Ico K M₀, |u j| / v j
  have hsum_nonneg : 0 ≤ ∑ j ∈ Ico K M₀, |u j| / v j :=
    sum_nonneg fun j hj ↦ div_nonneg (abs_nonneg _) (hpos j (mem_Ico.mp hj).1).le
  refine ⟨C, by positivity, fun m hm ↦ ?_⟩
  by_cases hmN : m < M₀
  · have hle : |u m| / v m ≤ ∑ j ∈ Ico K M₀, |u j| / v j :=
      single_le_sum (fun j hj ↦ div_nonneg (abs_nonneg _) (hpos j (mem_Ico.mp hj).1).le)
        (mem_Ico.mpr ⟨hm, hmN⟩)
    exact (div_le_iff₀ (hpos m hm)).mp (by dsimp [C]; linarith [le_max_right C₀ 0])
  · push Not at hmN
    have hb := hN₀ m (le_trans (le_max_right K N₀) hmN)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos m hm)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left C₀ 0])
      (hpos m hm).le)

private lemma sum_boundary_mul_eq {M : ℕ} (u v w : ℕ → ℝ) :
    ∑ m ∈ range (M + 1), u m * ∑ i ∈ range (M - m), w (m + i) * v i =
      ∑ k ∈ range M, w k * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, u ij.1 * v ij.2 := by
  have h1 : ∑ m ∈ range (M + 1), u m * ∑ i ∈ range (M - m), w (m + i) * v i =
      ∑ m ∈ range M, ∑ i ∈ range (M - m), w (m + i) * (u m * v i) := by
    rw [sum_range_succ, Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero]
    exact sum_congr rfl fun m _ ↦ by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ k ∈ range M, w k *
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, u ij.1 * v ij.2 =
      ∑ k ∈ range M, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, w k * (u ij.1 * v ij.2) :=
    sum_congr rfl fun k _ ↦ mul_sum _ _ _
  rw [h1, sum_sigma', h2, sum_sigma']
  refine sum_bij (fun p _ ↦ ⟨p.fst + p.snd, (p.fst, p.snd)⟩)
    (fun ⟨m, i⟩ hp ↦ by
      simp only [mem_sigma, mem_range] at hp ⊢
      exact ⟨by omega, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩)
    (fun ⟨m₁, i₁⟩ _ ⟨m₂, i₂⟩ _ heq ↦ by
      rw [Sigma.ext_iff] at heq ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq heq.2)
      exact ⟨rfl, HEq.rfl⟩)
    (fun ⟨k, p⟩ hp ↦ by
      rcases p with ⟨m, i⟩
      simp only [mem_sigma, mem_range] at hp
      have hkM : k < M := hp.1
      have hmi : m + i = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.2
      refine ⟨⟨m, i⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range]; exact ⟨by omega, by omega⟩
      · dsimp only; exact Sigma.ext hmi (by rw [hmi]))
    (fun _ _ ↦ rfl)

private lemma isBigO_boundary_rem {α β : ℝ} {g : PowerSeries ℝ} {d : ℕ → ℝ}
    (hg : HasFactorialExpansion α β g d) {M m : ℕ} (hmM : m ≤ M) :
    (fun n : ℕ ↦ coeff (n - m) g -
        ∑ i ∈ range (M - m), Asymptotics.factorialScale α β ((n - m : ℕ) - (i : ℝ)) * d i) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (M : ℝ))) :=
  ((Asymptotics.hasPoincareExpansion_iff.mp
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hg.2 (M - m))).comp_tendsto
    (tendsto_sub_atTop_nat m)).congr' (Eventually.of_forall fun _ ↦ rfl) <|
    (eventually_ge_atTop M).mono fun n hn ↦ by
      simp only [Function.comp_apply, Asymptotics.factorialScale_apply]
      have h1 : ((n - m : ℕ) : ℝ) - ((M - m : ℕ) : ℝ) + β = (n : ℝ) - (M : ℝ) + β := by
        rw [Nat.cast_sub (hmM.trans hn), Nat.cast_sub hmM]; ring
      rw [h1]

/-- Cauchy product theorem for $(\alpha, \beta)$-factorial asymptotic expansions. -/
theorem HasFactorialExpansion.mul {α β : ℝ} {f g : PowerSeries ℝ} {c d : ℕ → ℝ}
    (hf : HasFactorialExpansion α β f c) (hg : HasFactorialExpansion α β g d) :
    HasFactorialExpansion α β (f * g) (fun k ↦ coeff k (mk c * g + f * mk d)) := by
  have hα := hf.1
  refine ⟨hα, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  let M : ℕ := max R ⌈1 - β⌉₊
  suffices hM : Asymptotics.HasPoincareExpansion atTop
      (fun k (n : ℕ) ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)))
      (fun n ↦ coeff n (f * g)) (fun k ↦ coeff k (mk c * g + f * mk d)) M from
    hM.mono (Asymptotics.isAsymptoticScale_factorialScale hα β) (le_max_left R _)
  have hMβ : 1 ≤ (M : ℝ) + β := by
    linarith [(Nat.le_ceil (1 - β)).trans (Nat.cast_le.mpr (le_max_right R _))]
  have hpos_M1 : ∀ m ≥ M + 1, 0 < Asymptotics.factorialScale α β m := fun m hm ↦ by
    have hm_c : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    push_cast at hm_c; exact Asymptotics.factorialScale_pos hα (by linarith)
  obtain ⟨Cf, hCf, hfb⟩ := exists_abs_le_of_isBigO_atTop (M + 1) hpos_M1 <| by
    simpa using Asymptotics.hasPoincareExpansion_zero.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hf.2 0)
  obtain ⟨Cg, hCg, hgb⟩ := exists_abs_le_of_isBigO_atTop (M + 1) hpos_M1 <| by
    simpa using Asymptotics.hasPoincareExpansion_zero.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hg.2 0)
  let remG (m n : ℕ) : ℝ := coeff (n - m) g -
    ∑ i ∈ range (M - m), Asymptotics.factorialScale α β ((n - m : ℕ) - (i : ℝ)) * d i
  let remF (j n : ℕ) : ℝ := coeff (n - j) f -
    ∑ i ∈ range (M - j), Asymptotics.factorialScale α β ((n - j : ℕ) - (i : ℝ)) * c i
  have hremG : ∀ m ∈ range (M + 1), (fun n ↦ coeff m f * remG m n) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (M : ℝ))) := fun m hm ↦
    (isBigO_boundary_rem hg (Nat.le_of_lt_succ (mem_range.mp hm))).const_mul_left (coeff m f)
  have hremF : ∀ j ∈ range (M + 1), (fun n ↦ remF j n * coeff j g) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (M : ℝ))) := fun j hj ↦
    ((isBigO_boundary_rem hf (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul_left
      (coeff j g)).congr_left fun _ ↦ mul_comm _ _
  have hmid : (fun n : ℕ ↦ ∑ m ∈ Ico (M + 1) (n - M), coeff m f * coeff (n - m) g) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (M : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    let K_c : ℝ := 2 * Cf * Cg * α ^ ((M : ℝ) + β) * Real.Gamma ((M + 1 : ℝ) + β)
    refine ⟨K_c, (eventually_ge_atTop (max (2 * M + 2) (⌈2 * ((M : ℝ) + 1 - β)⌉₊ + 1))).mono
      fun n hn ↦ ?_⟩
    have hn_2M : 2 * M + 2 ≤ n := le_of_max_le_left hn
    have hn_lin : 2 * ((M : ℝ) + 1 - β) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le (le_of_max_le_right hn)))
    have hz_pos : 0 < (n : ℝ) - (M : ℝ) - 1 + β := by
      have hMn : (2 * (M : ℝ) + 2) ≤ (n : ℝ) := by exact_mod_cast hn_2M
      linarith
    have hgM_pos : 0 < Real.Gamma ((M + 1 : ℝ) + β) := Real.Gamma_pos_of_pos (by linarith)
    have hgz_pos : 0 < Real.Gamma ((n : ℝ) - (M : ℝ) - 1 + β) := Real.Gamma_pos_of_pos hz_pos
    let U : ℝ := Cf * Cg * α ^ ((n : ℝ) + 2 * β) *
      (Real.Gamma ((M + 1 : ℝ) + β) * Real.Gamma ((n : ℝ) - (M : ℝ) - 1 + β))
    have hU_nonneg : 0 ≤ U := by
      dsimp [U]; exact mul_nonneg (mul_nonneg (mul_nonneg hCf.le hCg.le)
        (Real.rpow_pos_of_pos hα _).le) (mul_pos hgM_pos hgz_pos).le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Asymptotics.factorialScale_pos hα (by linarith)).le]
    have hterm : ∀ m ∈ Ico (M + 1) (n - M), |coeff m f * coeff (n - m) g| ≤ U := by
      intro m hm
      have hm1 : M + 1 ≤ m := (mem_Ico.mp hm).1; have hm2 : m < n - M := (mem_Ico.mp hm).2
      have h_abs : |coeff m f * coeff (n - m) g| ≤
          (Cf * Asymptotics.factorialScale α β m) *
            (Cg * Asymptotics.factorialScale α β ((n - m : ℕ) : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul (hfb m hm1) (hgb (n - m) (by omega)) (abs_nonneg _)
          (mul_pos hCf (hpos_M1 m hm1)).le
      have hconv : Real.Gamma ((m : ℝ) + β) * Real.Gamma (((n - m : ℕ) : ℝ) + β) ≤
          Real.Gamma ((M + 1 : ℝ) + β) * Real.Gamma ((n : ℝ) - (M : ℝ) - 1 + β) := by
        rw [show ((n - m : ℕ) : ℝ) + β = ((M + 1 : ℝ) + β) + ((n : ℝ) - (M : ℝ) - 1 + β) -
          ((m : ℝ) + β) by rw [Nat.cast_sub (by omega : m ≤ n)]; ring]
        refine Asymptotics.gamma_mul_gamma_le_of_le (by linarith) ?_ ?_
        · have hm1' : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1; push_cast at hm1'
          linarith
        · have hm2' : (m : ℝ) ≤ ((n - M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rw [Nat.cast_sub (by omega : 1 ≤ n - M), Nat.cast_sub (by omega : M ≤ n),
            Nat.cast_one] at hm2'; linarith
      refine h_abs.trans ?_; dsimp [U]; simp only [Asymptotics.factorialScale_apply]
      calc (Cf * (α ^ ((m : ℝ) + β) * Real.Gamma ((m : ℝ) + β))) *
              (Cg * (α ^ (((n - m : ℕ) : ℝ) + β) * Real.Gamma (((n - m : ℕ) : ℝ) + β)))
          = Cf * Cg * (α ^ ((m : ℝ) + β) * α ^ (((n - m : ℕ) : ℝ) + β)) *
              (Real.Gamma ((m : ℝ) + β) * Real.Gamma (((n - m : ℕ) : ℝ) + β)) := by ring
        _ = Cf * Cg * α ^ ((n : ℝ) + 2 * β) *
              (Real.Gamma ((m : ℝ) + β) * Real.Gamma (((n - m : ℕ) : ℝ) + β)) := by
            rw [← Real.rpow_add hα, Nat.cast_sub (by omega : m ≤ n)]
            exact congrArg (fun e ↦ Cf * Cg * α ^ e * _) (by ring)
        _ ≤ Cf * Cg * α ^ ((n : ℝ) + 2 * β) *
              (Real.Gamma ((M + 1 : ℝ) + β) * Real.Gamma ((n : ℝ) - (M : ℝ) - 1 + β)) := by gcongr
    have hgamma_step : ((n : ℝ) - (M : ℝ) - 1 + β) * Real.Gamma ((n : ℝ) - (M : ℝ) - 1 + β) =
        Real.Gamma ((n : ℝ) - (M : ℝ) + β) := by
      rw [show (n : ℝ) - (M : ℝ) + β = ((n : ℝ) - (M : ℝ) - 1 + β) + 1 by ring,
        Real.Gamma_add_one hz_pos.ne']
    have hpow_split : α ^ ((n : ℝ) + 2 * β) =
        α ^ ((M : ℝ) + β) * α ^ ((n : ℝ) - (M : ℝ) + β) := by
      rw [← Real.rpow_add hα]; congr 1; ring
    calc |∑ m ∈ Ico (M + 1) (n - M), coeff m f * coeff (n - m) g|
        ≤ ∑ m ∈ Ico (M + 1) (n - M), |coeff m f * coeff (n - m) g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Ico (M + 1) (n - M), U := sum_le_sum hterm
      _ = ((Ico (M + 1) (n - M)).card : ℝ) * U := by simp
      _ ≤ (n : ℝ) * U := mul_le_mul_of_nonneg_right (by
          rw [Nat.card_Ico]; exact_mod_cast (by omega : n - M - (M + 1) ≤ n)) hU_nonneg
      _ ≤ (2 * ((n : ℝ) - (M : ℝ) - 1 + β)) * U :=
          mul_le_mul_of_nonneg_right (by linarith) hU_nonneg
      _ = K_c * Asymptotics.factorialScale α β ((n : ℝ) - (M : ℝ)) := by
          dsimp [K_c, U]; rw [Asymptotics.factorialScale_apply, hpow_split, ← hgamma_step]; ring
  rw [Asymptotics.hasPoincareExpansion_iff]
  refine (((Asymptotics.IsBigO.fun_sum hremG).add (Asymptotics.IsBigO.fun_sum hremF)).add
    hmid).congr' ((eventually_ge_atTop (2 * M + 2)).mono fun n hn ↦ ?_) EventuallyEq.rfl
  have hsplit_fg : coeff n (f * g) =
      (∑ m ∈ range (M + 1), coeff m f * coeff (n - m) g) +
        (∑ m ∈ Ico (M + 1) (n - M), coeff m f * coeff (n - m) g) +
        (∑ j ∈ range (M + 1), coeff (n - j) f * coeff j g) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m j ↦ coeff m f * coeff j g),
      ← sum_range_add_sum_Ico _ (by omega : M + 1 ≤ n + 1),
      ← Finset.sum_Ico_consecutive _ (by omega : M + 1 ≤ n - M) (by omega : n - M ≤ n + 1),
      add_assoc]
    congr 2
    refine sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
    · intro m hm
      have h1 := (mem_Ico.mp hm).1; have h2 := (mem_Ico.mp hm).2
      exact mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (mem_Ico.mp hm₁).2; have h2 := (mem_Ico.mp hm₂).2
      omega
    · intro j hj
      have hj1 := mem_range.mp hj
      exact ⟨n - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm2 := (mem_Ico.mp hm).2
      rw [show n - (n - m) = m by omega]
  have hB1 : ∑ m ∈ range (M + 1), coeff m f *
        (∑ i ∈ range (M - m), Asymptotics.factorialScale α β ((n - m : ℕ) - (i : ℝ)) * d i) =
      ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * coeff k (f * mk d) := by
    have heq : ∀ m ∈ range (M + 1),
        coeff m f * (∑ i ∈ range (M - m),
          Asymptotics.factorialScale α β ((n - m : ℕ) - (i : ℝ)) * d i) =
        coeff m f * (∑ i ∈ range (M - m),
          Asymptotics.factorialScale α β ((n : ℝ) - ((m + i : ℕ) : ℝ)) * d i) := fun m hm ↦ by
      have hm_lt := mem_range.mp hm
      congr 1; exact sum_congr rfl fun i _ ↦ by
        rw [Nat.cast_sub (by omega : m ≤ n), Nat.cast_add, sub_sub]
    rw [sum_congr rfl heq, sum_boundary_mul_eq (fun m ↦ coeff m f) d
      (fun k ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)))]
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [coeff_mul]; exact sum_congr rfl fun ij _ ↦ by rw [coeff_mk]
  have hB2 : ∑ j ∈ range (M + 1),
        (∑ i ∈ range (M - j), Asymptotics.factorialScale α β ((n - j : ℕ) - (i : ℝ)) * c i) *
          coeff j g =
      ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * coeff k (mk c * g) := by
    have heq : ∀ j ∈ range (M + 1),
        (∑ i ∈ range (M - j), Asymptotics.factorialScale α β ((n - j : ℕ) - (i : ℝ)) * c i) *
          coeff j g =
        coeff j g * (∑ i ∈ range (M - j),
          Asymptotics.factorialScale α β ((n : ℝ) - ((j + i : ℕ) : ℝ)) * c i) := fun j hj ↦ by
      have hj_lt := mem_range.mp hj
      rw [mul_comm]; congr 1; exact sum_congr rfl fun i _ ↦ by
        rw [Nat.cast_sub (by omega : j ≤ n), Nat.cast_add, sub_sub]
    rw [sum_congr rfl heq, sum_boundary_mul_eq (fun j ↦ coeff j g) c
      (fun k ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)))]
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    exact sum_congr rfl fun ij _ ↦ by dsimp only [Prod.swap]; rw [coeff_mk, mul_comm]
  have hsum_remG : ∑ m ∈ range (M + 1), coeff m f * remG m n =
      (∑ m ∈ range (M + 1), coeff m f * coeff (n - m) g) -
        ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) *
          coeff k (f * mk d) := by simp only [remG, mul_sub, sum_sub_distrib, hB1]
  have hsum_remF : ∑ j ∈ range (M + 1), remF j n * coeff j g =
      (∑ j ∈ range (M + 1), coeff (n - j) f * coeff j g) -
        ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) *
          coeff k (mk c * g) := by simp only [remF, sub_mul, sum_sub_distrib, hB2]
  have hcomb : ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) •
        coeff k (mk c * g + f * mk d) =
      (∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * coeff k (mk c * g)) +
        ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) *
          coeff k (f * mk d) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, map_add, mul_add]
  dsimp only
  change (∑ m ∈ range (M + 1), coeff m f * remG m n) +
      (∑ j ∈ range (M + 1), remF j n * coeff j g) +
      (∑ m ∈ Ico (M + 1) (n - M), coeff m f * coeff (n - m) g) =
    coeff n (f * g) -
      ∑ k ∈ range M, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) •
        coeff k (mk c * g + f * mk d)
  rw [hsum_remG, hsum_remF, hsplit_fg, hcomb]; ring

theorem IsFactoriallyDivergent.mul {α β : ℝ} {f g : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hg : IsFactoriallyDivergent α β g) :
    IsFactoriallyDivergent α β (f * g) :=
  let ⟨_, hc⟩ := hf; let ⟨_, hd⟩ := hg; ⟨_, hc.mul hd⟩

/-- Leibniz derivation rule $\mathcal{A}^\alpha_\beta(f g) = (\mathcal{A}^\alpha_\beta f) g +
f (\mathcal{A}^\alpha_\beta g)$. -/
theorem asymptoticDeriv_mul {α β : ℝ} {f g : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hg : IsFactoriallyDivergent α β g) :
    asymptoticDeriv α β (f * g) = asymptoticDeriv α β f * g + f * asymptoticDeriv α β g := by
  have hmk : ∀ h : PowerSeries ℝ, mk (fun k ↦ coeff k h) = h := fun h ↦ by ext k; simp
  rw [((hasFactorialExpansion_asymptoticDeriv hf).mul
    (hasFactorialExpansion_asymptoticDeriv hg)).asymptoticDeriv_eq]
  ext k; rw [coeff_mk, hmk, hmk]

theorem IsFactoriallyDivergent.pow {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (s : ℕ) : IsFactoriallyDivergent α β (f ^ s) := by
  induction s with
  | zero => simpa using isFactoriallyDivergent_one hf.alpha_pos β
  | succ s ih => simpa [pow_succ] using ih.mul hf

theorem asymptoticDeriv_pow {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (s : ℕ) :
    asymptoticDeriv α β (f ^ s) = (s : ℝ) • (f ^ (s - 1) * asymptoticDeriv α β f) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases s with _ | s
    · simp
    · rw [pow_succ, asymptoticDeriv_mul (hf.pow (s + 1)) hf, ih]
      simp only [Nat.add_sub_cancel, Algebra.smul_mul_assoc]
      rw [show f ^ s * asymptoticDeriv α β f * f = f ^ (s + 1) * asymptoticDeriv α β f by
        rw [pow_succ]; ring, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      module

/-- Bundled $\mathbb{R}$-subalgebra $\mathbb{R}^\alpha_\beta\llbracket x \rrbracket \subseteq
\mathbb{R}\llbracket x \rrbracket$ for $\alpha > 0$. -/
noncomputable def factoriallyDivergentSubalgebra (α β : ℝ) (hα : 0 < α) :
    Subalgebra ℝ (PowerSeries ℝ) where
  carrier := {f : PowerSeries ℝ | IsFactoriallyDivergent α β f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isFactoriallyDivergent_one hα β
  add_mem' hf hg := hf.add hg
  zero_mem' := isFactoriallyDivergent_zero hα β
  algebraMap_mem' r := isFactoriallyDivergent_C hα β r

lemma factoriallyDivergentSubalgebra_def (α β : ℝ) (hα : 0 < α) :
    ((factoriallyDivergentSubalgebra α β hα : Subalgebra ℝ (PowerSeries ℝ)) :
      Set (PowerSeries ℝ)) = {f : PowerSeries ℝ | IsFactoriallyDivergent α β f} := rfl

@[simp, grind =]
lemma mem_factoriallyDivergentSubalgebra_iff {α β : ℝ} (hα : 0 < α) {f : PowerSeries ℝ} :
    f ∈ factoriallyDivergentSubalgebra α β hα ↔ IsFactoriallyDivergent α β f := Iff.rfl

/-- Bundled $\mathbb{R}$-linear operator $\mathcal{A}^\alpha_\beta :
\mathbb{R}^\alpha_\beta\llbracket x \rrbracket \to \mathbb{R}\llbracket x \rrbracket$. -/
noncomputable def asymptoticDerivLinearMap (α β : ℝ) (hα : 0 < α) :
    factoriallyDivergentSubalgebra α β hα →ₗ[ℝ] PowerSeries ℝ where
  toFun f := asymptoticDeriv α β f.val
  map_add' f g := asymptoticDeriv_add f.property g.property
  map_smul' r f := by simp [RingHom.id_apply]

lemma asymptoticDerivLinearMap_def (α β : ℝ) (hα : 0 < α) :
    ⇑(asymptoticDerivLinearMap α β hα) = fun f ↦ asymptoticDeriv α β f.val := rfl

@[simp, grind =]
lemma asymptoticDerivLinearMap_apply (α β : ℝ) (hα : 0 < α)
    (f : factoriallyDivergentSubalgebra α β hα) :
    asymptoticDerivLinearMap α β hα f = asymptoticDeriv α β f.val := rfl

/-! ### Compatibility with Formal Differentiation -/

private lemma hasFactorialExpansion_derivative_aux {α β : ℝ} {f : PowerSeries ℝ} {c : ℕ → ℝ}
    (hf : HasFactorialExpansion α β f c) :
    HasFactorialExpansion α (β + 2) (derivative f)
      (fun k ↦ α⁻¹ * c k + (match k with | 0 => 0 | j + 1 => ((j : ℝ) - β) * c j)) := by
  have hα := hf.1
  refine ⟨hα, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  rw [Asymptotics.hasPoincareExpansion_iff]
  let g (n : ℕ) : ℝ := coeff (n + 1) f -
    ∑ k ∈ range R, Asymptotics.factorialScale α β ((n + 1 : ℕ) - (k : ℝ)) * c k
  have hg : g =O[atTop] (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n + 1 : ℕ) - (R : ℝ))) :=
    (Asymptotics.hasPoincareExpansion_iff.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hf.2 R)).comp_tendsto
      (tendsto_add_atTop_nat 1)
  have hng : (fun n : ℕ ↦ ((n : ℝ) + 1) * g n) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ))) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hg
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 / α) * max C 0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (max (2 * R + 4) (⌈2 * (|β| + R + 2)⌉₊ + 1))]
      with n hn hnb
    have hn_r1 : 2 * (R : ℝ) + 4 ≤ (n : ℝ) := by
      have : 2 * R + 4 ≤ n := le_of_max_le_left hnb
      exact_mod_cast this
    have hn_r2 : 2 * (|β| + (R : ℝ) + 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le (le_of_max_le_right hnb)))
    have hz0 : 0 < (n : ℝ) - (R : ℝ) + β := by linarith [neg_abs_le β]
    have hcast_n1 : (((n + 1 : ℕ) : ℝ) - (R : ℝ)) = (n : ℝ) + 1 - (R : ℝ) := by push_cast; ring
    have hpos1 : 0 < Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (R : ℝ)) := by
      rw [hcast_n1]; exact Asymptotics.factorialScale_pos hα (by linarith)
    have hpos2 := Asymptotics.factorialScale_pos hα (by linarith : 0 < (n : ℝ) - (R : ℝ) + (β + 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos1] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos2, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    have hstep1 : Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (R : ℝ)) =
        α * ((n : ℝ) - (R : ℝ) + β) * Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)) := by
      rw [hcast_n1, show (n : ℝ) + 1 - (R : ℝ) = ((n : ℝ) - (R : ℝ)) + 1 by ring,
        Asymptotics.factorialScale_add_one hα hz0]
    have hstep2 : Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ)) =
        α ^ 2 * ((n : ℝ) - (R : ℝ) + β) * ((n : ℝ) - (R : ℝ) + β + 1) *
          Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)) := by
      have hsub : Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ)) =
          Asymptotics.factorialScale α β (((n : ℝ) - (R : ℝ)) + 2) := by
        simp only [Asymptotics.factorialScale_apply]
        exact congrArg₂ (· * ·) (congrArg (α ^ ·) (by ring)) (congrArg Real.Gamma (by ring))
      rw [hsub, show ((n : ℝ) - (R : ℝ)) + 2 = (((n : ℝ) - (R : ℝ)) + 1) + 1 by ring,
        Asymptotics.factorialScale_add_one hα (by linarith),
        Asymptotics.factorialScale_add_one hα hz0]; ring
    have hnp1 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) - (R : ℝ) + β + 1) := by linarith [neg_abs_le β]
    have hgn : |g n| ≤ max C 0 * Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (R : ℝ)) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpos1.le)
    calc ((n : ℝ) + 1) * |g n|
        ≤ (2 * ((n : ℝ) - (R : ℝ) + β + 1)) *
            (max C 0 * (α * ((n : ℝ) - (R : ℝ) + β) *
              Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)))) := by
          rw [← hstep1]; exact mul_le_mul hnp1 hgn (abs_nonneg _) (by positivity)
      _ = (2 / α) * max C 0 * Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ)) := by
          rw [hstep2]; field_simp [hα.ne']
  have htail : (fun n : ℕ ↦ (match R with | 0 => 0 | r + 1 => ((r : ℝ) - β) * c r) *
        Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ))) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ))) :=
    (Asymptotics.isBigO_refl _ atTop).const_mul_left _
  refine (hng.add htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (⌈(R : ℝ) - β⌉₊ + 1)] with n hn
  have hlt_R : (R : ℝ) - β < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (Nat.lt_of_succ_le hn))
  rw [coeff_derivative]
  have hcoeff_id : ∀ k ∈ range R,
      ((n : ℝ) + 1) * Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (k : ℝ)) =
        α⁻¹ * Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) +
          ((k : ℝ) - β) * Asymptotics.factorialScale α (β + 2) ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hkR : (k : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (mem_range.mp hk).le
    have h1 : Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) =
        α * ((n : ℝ) - (k : ℝ) + β + 1) *
          Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      have hs : Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) =
          Asymptotics.factorialScale α β ((((n + 1 : ℕ) : ℝ) - (k : ℝ)) + 1) := by
        simp only [Asymptotics.factorialScale_apply]
        exact congrArg₂ (· * ·) (congrArg (α ^ ·) (by push_cast; ring))
          (congrArg Real.Gamma (by push_cast; ring))
      rw [hs, Asymptotics.factorialScale_add_one hα (by push_cast; linarith)]; push_cast; ring
    have h2 : Asymptotics.factorialScale α (β + 2) ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) =
        Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      simp only [Asymptotics.factorialScale_apply]
      exact congrArg₂ (· * ·) (congrArg (α ^ ·) (by push_cast; ring))
        (congrArg Real.Gamma (by push_cast; ring))
    rw [h1, h2]; field_simp [hα.ne']; ring
  have hsplit : ∑ k ∈ range R, ((n : ℝ) + 1) *
        (Asymptotics.factorialScale α β (((n + 1 : ℕ) : ℝ) - (k : ℝ)) * c k) =
      (∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) * (α⁻¹ * c k)) +
        ∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) *
          (((k : ℝ) - β) * c k) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k hk ↦ by rw [← mul_assoc, hcoeff_id k hk]; ring
  have hshift : (∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) *
        (((k : ℝ) - β) * c k)) -
      (match R with | 0 => 0 | r + 1 => ((r : ℝ) - β) * c r) *
        Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (R : ℝ)) =
      ∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) *
        (match k with | 0 => 0 | j + 1 => ((j : ℝ) - β) * c j) := by
    rcases R with _ | r
    · simp
    · rw [sum_range_succ, sum_range_succ']; dsimp only; ring
  have hnorm_sum : ∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) •
      (α⁻¹ * c k + match k with | 0 => 0 | j + 1 => ((j : ℝ) - β) * c j) =
    (∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) * (α⁻¹ * c k)) +
      ∑ k ∈ range R, Asymptotics.factorialScale α (β + 2) ((n : ℝ) - (k : ℝ)) *
        (match k with | 0 => 0 | j + 1 => ((j : ℝ) - β) * c j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_add]
  dsimp only [g]
  rw [mul_sub, mul_sum, hsplit, hnorm_sum, ← hshift]
  have hcast_n : ((n : ℝ) + 1) * coeff (n + 1) f = coeff (n + 1) f * ((n : ℝ) + 1) := by ring
  rw [hcast_n]
  rcases R with _ | r <;> ring

theorem IsFactoriallyDivergent.derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    IsFactoriallyDivergent α (β + 2) (PowerSeries.derivative f) :=
  ⟨_, hasFactorialExpansion_derivative_aux (hasFactorialExpansion_asymptoticDeriv hf)⟩

/-- Formal differentiation compatibility:
$\mathcal{A}^\alpha_{\beta + 2}(f') = \alpha^{-1} \mathcal{A}^\alpha_\beta f - \beta X \,
\mathcal{A}^\alpha_\beta f + X^2 (\mathcal{A}^\alpha_\beta f)'$. -/
theorem asymptoticDeriv_derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    asymptoticDeriv α (β + 2) (PowerSeries.derivative f) =
      C α⁻¹ * asymptoticDeriv α β f - C β * X * asymptoticDeriv α β f +
        X ^ 2 * PowerSeries.derivative (asymptoticDeriv α β f) := by
  rw [(hasFactorialExpansion_derivative_aux
    (hasFactorialExpansion_asymptoticDeriv hf)).asymptoticDeriv_eq]
  ext k; rcases k with _ | j
  · simp
  · rcases j with _ | m
    · simp only [coeff_mk, Nat.cast_zero, zero_sub, map_add, map_sub, coeff_C_mul,
        mul_assoc, coeff_succ_X_mul, coeff_X_pow_mul']
      simp only [show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, add_zero]
      ring
    · simp only [coeff_mk, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
        show (2 : ℕ) ≤ m + 1 + 1 by omega, ↓reduceIte,
        show m + 1 + 1 - 2 = m by omega, coeff_derivative]
      have hmul_c : coeff (m + 1 + 1) (C β * X * asymptoticDeriv α β f) =
          β * coeff (m + 1) (asymptoticDeriv α β f) := by
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      rw [hmul_c]; push_cast; ring

theorem IsFactoriallyDivergent.X_mul_derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    IsFactoriallyDivergent α (β + 1) (X * PowerSeries.derivative f) :=
  ⟨_, hasFactorialExpansion_X_mul_sub_one (by
    rw [show β + 1 + 1 = β + 2 by ring]
    exact hasFactorialExpansion_derivative_aux (hasFactorialExpansion_asymptoticDeriv hf))⟩

theorem asymptoticDeriv_X_mul_derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    asymptoticDeriv α (β + 1) (X * PowerSeries.derivative f) =
      C α⁻¹ * asymptoticDeriv α β f - C β * X * asymptoticDeriv α β f +
        X ^ 2 * PowerSeries.derivative (asymptoticDeriv α β f) := by
  have h2 := hasFactorialExpansion_derivative_aux (hasFactorialExpansion_asymptoticDeriv hf)
  have h1 := hasFactorialExpansion_X_mul_sub_one (by
    rw [show (β + 1) + 1 = β + 2 by ring]; exact h2)
  rw [h1.asymptoticDeriv_eq, ← h2.asymptoticDeriv_eq, asymptoticDeriv_derivative hf]

theorem IsFactoriallyDivergent.X_sq_mul_derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    IsFactoriallyDivergent α β (X ^ 2 * PowerSeries.derivative f) := by
  have hx := hasFactorialExpansion_X_mul_sub_one
    (hasFactorialExpansion_asymptoticDeriv (IsFactoriallyDivergent.X_mul_derivative hf))
  simpa [pow_two, mul_assoc] using
    (⟨_, hx⟩ : IsFactoriallyDivergent α β (X * (X * PowerSeries.derivative f)))

theorem asymptoticDeriv_X_sq_mul_derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    asymptoticDeriv α β (X ^ 2 * PowerSeries.derivative f) =
      C α⁻¹ * asymptoticDeriv α β f - C β * X * asymptoticDeriv α β f +
        X ^ 2 * PowerSeries.derivative (asymptoticDeriv α β f) := by
  have hx := hasFactorialExpansion_X_mul_sub_one
    (hasFactorialExpansion_asymptoticDeriv (IsFactoriallyDivergent.X_mul_derivative hf))
  rw [show X ^ 2 * PowerSeries.derivative f = X * (X * PowerSeries.derivative f) by
    rw [pow_two, mul_assoc], hx.asymptoticDeriv_eq, ← asymptoticDeriv_X_mul_derivative hf]
  ext k; simp

/-- Laurent-series differentiation identity in `LaurentSeries ℝ`. -/
theorem ofPowerSeries_asymptoticDeriv_derivative {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    (HahnSeries.single (-2 : ℤ) (1 : ℝ)) *
        HahnSeries.ofPowerSeries ℤ ℝ (asymptoticDeriv α (β + 2) (PowerSeries.derivative f)) =
      (HahnSeries.single (-2 : ℤ) α⁻¹ - HahnSeries.single (-1 : ℤ) β) *
          HahnSeries.ofPowerSeries ℤ ℝ (asymptoticDeriv α β f) +
        HahnSeries.ofPowerSeries ℤ ℝ (PowerSeries.derivative (asymptoticDeriv α β f)) := by
  have hmul := congrArg (HahnSeries.single (-2 : ℤ) (1 : ℝ) * HahnSeries.ofPowerSeries ℤ ℝ ·)
    (asymptoticDeriv_derivative hf)
  simp only [map_add, map_sub, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X] at hmul
  have hs1 : HahnSeries.single (-2 : ℤ) (1 : ℝ) * HahnSeries.C α⁻¹ =
      HahnSeries.single (-2 : ℤ) α⁻¹ := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, show (-2 : ℤ) + 0 = -2 by ring, one_mul]
  have hs2 : HahnSeries.single (-2 : ℤ) (1 : ℝ) * (HahnSeries.C β * HahnSeries.single (1 : ℤ) 1) =
      HahnSeries.single (-1 : ℤ) β := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, show (0 : ℤ) + 1 = 1 by ring, mul_one,
      HahnSeries.single_mul_single, show (-2 : ℤ) + 1 = -1 by ring, one_mul]
  have hs3 : HahnSeries.single (-2 : ℤ) (1 : ℝ) * (HahnSeries.single (1 : ℤ) (1 : ℝ)) ^ 2 = 1 := by
    rw [sq, HahnSeries.single_mul_single, show (1 : ℤ) + 1 = 2 by ring, one_mul,
      HahnSeries.single_mul_single, show (-2 : ℤ) + 2 = 0 by ring, one_mul,
      HahnSeries.single_zero_one]
  rw [hmul, mul_add, mul_sub]
  simp only [← mul_assoc]
  rw [hs1, show HahnSeries.single (-2 : ℤ) (1 : ℝ) * HahnSeries.C β * HahnSeries.single (1 : ℤ) 1 =
    HahnSeries.single (-1 : ℤ) β from by rw [mul_assoc, hs2], hs3, one_mul, sub_mul]

end PowerSeries
