module

public import PaperLib.Algebra.ContinuedFractions.TwoScale
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hausdorff Dimension of Łuczak and Fast Khintchine Continued-Fraction Sets

Hausdorff dimension formulas on `(0, 1)` for continued-fraction partial quotients
`GenContFract.cfDigit x n` (`n ≥ 1`):

1. **Łuczak sets (`GenContFract.luczakForallSet`, `GenContFract.luczakLimsupSet`)**: for
   `a, c ∈ (1, ∞)`,
   $$\dim_{\mathrm{H}} \{x \in (0, 1) \mid \forall n \ge 1,\; a_n(x) \ge a^{c^n}\}
     = \dim_{\mathrm{H}} \{x \in (0, 1) \mid a_n(x) \ge a^{c^n} \text{ i.m. } n\}
     = \frac{1}{c + 1}.$$
2. **Fast Khintchine sets (`GenContFract.fastKhintchineSet`)** (Fan–Liao–Wang–Wu 2013): for
   non-decreasing `ψ : ℕ → ℝ` (`n ≥ 1`) with `0 < ψ n` and `ψ n / n → ∞`,
   $$\dim_{\mathrm{H}} \left\{x \in (0, 1) \;\middle|\;
     \lim_{n \to \infty} \frac{\sum_{k=1}^n \log a_k(x)}{\psi(n)} = 1\right\}
     = \left(1 + \limsup_{n \to \infty} \frac{\psi(n + 1)}{\psi(n)}\right)^{-1}.$$

## Main declarations

* `GenContFract.luczakForallSet`, `GenContFract.luczakForallSet_def`,
  `GenContFract.mem_luczakForallSet_iff`.
* `GenContFract.luczakLimsupSet`, `GenContFract.luczakLimsupSet_def`,
  `GenContFract.mem_luczakLimsupSet_iff`, `GenContFract.luczakForallSet_subset_luczakLimsupSet`.
* `GenContFract.dimH_luczakForallSet`, `GenContFract.dimH_luczakLimsupSet`.
* `GenContFract.fastKhintchineSet`, `GenContFract.fastKhintchineSet_def`,
  `GenContFract.mem_fastKhintchineSet_iff`, `GenContFract.dimH_fastKhintchineSet`.

## References

* Lulu Fang, Lei Shang, Min Wu, *On upper and lower fast Knintchine spectra of continued
  fractions*, arXiv:2110.00787 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

section Definitions

/-- Łuczak `∀`-growth set `{x ∈ (0, 1) | ∀ n ≥ 1, a ^ c ^ n ≤ cfDigit x n}`. -/
def luczakForallSet (a c : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n : ℕ, 1 ≤ n → a ^ c ^ n ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `GenContFract.luczakForallSet`. -/
theorem luczakForallSet_def (a c : ℝ) :
    luczakForallSet a c =
      {x ∈ Ioo (0 : ℝ) 1 | ∀ n : ℕ, 1 ≤ n → a ^ c ^ n ≤ (cfDigit x n : ℝ)} :=
  rfl

/-- Membership characterization of `GenContFract.luczakForallSet`. -/
@[simp, grind =]
theorem mem_luczakForallSet_iff {a c x : ℝ} :
    x ∈ luczakForallSet a c ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ n : ℕ, 1 ≤ n → a ^ c ^ n ≤ (cfDigit x n : ℝ) :=
  Iff.rfl

/-- Łuczak `limsup` set `{x ∈ (0, 1) | ∃ᶠ n in atTop, a ^ c ^ n ≤ cfDigit x n}`. -/
def luczakLimsupSet (a c : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∃ᶠ n in atTop, a ^ c ^ n ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `GenContFract.luczakLimsupSet`. -/
theorem luczakLimsupSet_def (a c : ℝ) :
    luczakLimsupSet a c =
      {x ∈ Ioo (0 : ℝ) 1 | ∃ᶠ n in atTop, a ^ c ^ n ≤ (cfDigit x n : ℝ)} :=
  rfl

/-- Membership characterization of `GenContFract.luczakLimsupSet`. -/
@[simp, grind =]
theorem mem_luczakLimsupSet_iff {a c x : ℝ} :
    x ∈ luczakLimsupSet a c ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, a ^ c ^ n ≤ (cfDigit x n : ℝ) :=
  Iff.rfl

/-- Inclusion of `GenContFract.luczakForallSet` into `GenContFract.luczakLimsupSet`. -/
theorem luczakForallSet_subset_luczakLimsupSet (a c : ℝ) :
    luczakForallSet a c ⊆ luczakLimsupSet a c := fun _ ⟨hx, h⟩ ↦
  ⟨hx, (eventually_atTop.mpr ⟨1, h⟩).frequently⟩

/-- Fast Khintchine level set
`{x ∈ (0, 1) | (∑ k ∈ Finset.Icc 1 n, log (cfDigit x k)) / ψ n → 1}`. -/
def fastKhintchineSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 |
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n) atTop (𝓝 1)}

/-- Definitional unfolding of `GenContFract.fastKhintchineSet`. -/
theorem fastKhintchineSet_def (ψ : ℕ → ℝ) :
    fastKhintchineSet ψ =
      {x ∈ Ioo (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n)
          atTop (𝓝 1)} :=
  rfl

/-- Membership characterization of `GenContFract.fastKhintchineSet`. -/
@[simp, grind =]
theorem mem_fastKhintchineSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ fastKhintchineSet ψ ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n)
          atTop (𝓝 1) :=
  Iff.rfl

end Definitions

section LuczakDimension

private noncomputable def prefixProd (x : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (cfDigit x k : ℝ)

@[simp]
private lemma prefixProd_zero (x : ℝ) : prefixProd x 0 = 1 := by
  simp [prefixProd]

private lemma prefixProd_succ (x : ℝ) (n : ℕ) :
    prefixProd x (n + 1) = prefixProd x n * (cfDigit x (n + 1) : ℝ) := by
  rw [prefixProd, Finset.prod_Icc_succ_top (by omega)]
  rfl

private lemma cfDigit_le_prefixProd {x : ℝ} (ha1 : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k)
    {n : ℕ} (hn : 1 ≤ n) : (cfDigit x n : ℝ) ≤ prefixProd x n := by
  dsimp only [prefixProd]
  exact_mod_cast Finset.single_le_prod (f := fun k ↦ cfDigit x k)
    (fun k hk ↦ ha1 k (Finset.mem_Icc.mp hk).1)
    (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

private lemma prefixProd_eq_tuple {x : ℝ} (m : ℕ) :
    (∏ i : Fin m, ((cfDigit x (i.val + 1) : ℕ) : ℝ)) = prefixProd x m := by
  have hnat : (∏ i : Fin m, cfDigit x (i.val + 1)) = ∏ j ∈ Finset.Icc 1 m, cfDigit x j := by
    refine Finset.prod_bij (fun i _ ↦ i.val + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ have hj' := Finset.mem_Icc.mp hj
        ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  simpa [prefixProd] using congrArg (Nat.cast : ℕ → ℝ) hnat

private lemma irrational_of_frequently_le_prefixProd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {f : ℕ → ℝ} (hf : ∀ n, 1 < f n) (hfreq : ∃ᶠ n in atTop, f n ≤ prefixProd x n) :
    Irrational x := by
  refine irrational_of_one_le_all hx fun k hk ↦ ?_
  by_contra hlt
  have h0 : cfDigit x k = 0 := by omega
  obtain ⟨n, _, hkn⟩ := (hfreq.and_eventually (eventually_ge_atTop k)).exists
  have hprod0 : prefixProd x n = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk, hkn⟩) (by simp [h0])
  linarith [hf n]

private lemma exists_nat_cube_le_pow {c : ℝ} (hc : 1 < c) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ 3 ≤ C₀ * c ^ m := by
  set δ : ℝ := c - 1
  have hδ : 0 < δ := sub_pos.mpr hc
  refine ⟨max (8 / c) (27 / δ ^ 3), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun m hm ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 : ((1 : ℕ) : ℝ) ^ 3 ≤ (8 / c) * c ^ 1 := by
      rw [Nat.cast_one, one_pow, pow_one, div_mul_cancel₀ _ (by positivity)]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left (8 / c) (27 / δ ^ 3)) (by positivity))
  have hm2' : 2 ≤ m := hm2
  rcases eq_or_lt_of_le hm2' with rfl | hm3
  · have h2 : ((2 : ℕ) : ℝ) ^ 3 ≤ (8 / c) * c ^ 2 := by
      have hc2 : (8 / c) * c ^ 2 = 8 * c := by field_simp [(by positivity : c ≠ 0)]
      norm_num; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left (8 / c) (27 / δ ^ 3)) (by positivity))
  have hpow : (m.choose 3 : ℝ) * δ ^ 3 ≤ c ^ m := by
    have hadd := add_pow δ 1 m
    rw [show δ + 1 = c by ring] at hadd
    rw [hadd]
    have hmem3 : (3 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun j ↦ δ ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
      (fun j _ ↦ by positivity) hmem3
    rw [one_pow, mul_one, mul_comm (δ ^ 3)] at hle
    exact hle
  have hchoose : 2 * m ^ 3 ≤ 54 * m.choose 3 := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose m 3
    have hdesc_eq : Nat.descFactorial m 3 = m * (m - 1) * (m - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hdesc_eq, hfac] at hdesc
    have h1 : 2 * m ≤ 3 * (m - 1) := by omega
    have h2 : m ≤ 3 * (m - 2) := by omega
    have h3 : 2 * m ^ 3 ≤ 9 * (m * (m - 1) * (m - 2)) := by
      calc 2 * m ^ 3 = m * (2 * m) * m := by ring
        _ ≤ m * (3 * (m - 1)) * (3 * (m - 2)) := by gcongr
        _ = 9 * (m * (m - 1) * (m - 2)) := by ring
    omega
  have hcr : (m : ℝ) ^ 3 ≤ 27 * (m.choose 3 : ℝ) := by
    exact_mod_cast (by omega : m ^ 3 ≤ 27 * m.choose 3)
  have h27 : (m : ℝ) ^ 3 ≤ (27 / δ ^ 3) * c ^ m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 3 * δ ^ 3 ≤ (27 * (m.choose 3 : ℝ)) * δ ^ 3 := by gcongr
      _ = 27 * ((m.choose 3 : ℝ) * δ ^ 3) := by ring
      _ ≤ 27 * c ^ m := by gcongr
  exact h27.trans (mul_le_mul_of_nonneg_right (le_max_right (8 / c) (27 / δ ^ 3)) (by positivity))

private lemma rankin_geom_layer_bound {A c t u' γ : ℝ} (hA : 1 < A) (hc : 1 < c)
    (ht0 : 0 < t) (h2t : 2 * t ≤ 1) (hu'1 : 1 ≤ u') (hγ : 0 < γ)
    (hrel : t * c - u' * (1 - t) = 2 * γ)
    {m : ℕ} (hm : 1 ≤ m)
    (hB1 : 1 ≤ c ^ m * Real.log A)
    (hB2 : (4 / γ) * (m : ℝ) ^ 2 ≤ c ^ m * Real.log A)
    (hB3 : (24 * Real.exp 1 * u' / γ ^ 2) * (m : ℝ) ≤ c ^ m * Real.log A) :
    (∑ σ ∈ Nat.boundedProdTuples ⌊A ^ (u' * c ^ m)⌋₊ m,
      Metric.ediam (cylinderTailUnion (extendTuple σ) m
        ⌈A ^ ((c - u') * c ^ m)⌉₊) ^ t) ≤
      ENNReal.ofReal ((A ^ (-γ * (c - 1))) ^ m) := by
  have hA_pos : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hcm : 0 < c ^ m := pow_pos (by linarith) m
  let M₀ : ℝ := A ^ (u' * c ^ m)
  let M : ℕ := ⌈A ^ ((c - u') * c ^ m)⌉₊
  have hM₀_gt1 : 1 < M₀ := Real.one_lt_rpow hA (by positivity)
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hA_pos _)
  have hrank := rankin_tailUnion_sum hm hM₀_gt1 (by positivity : 0 ≤ A ^ (-(c - u') * c ^ m))
    ht0 h2t (fun _ ↦ M) (fun _ _ _ ↦ hM1) fun σ hσ _ ↦ by
      have hP_pos : 0 < ∏ i : Fin m, (σ i : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hσ i)
      have hM_le : A ^ ((c - u') * c ^ m) ≤ (M : ℝ) := Nat.le_ceil _
      have hinv : (A ^ ((c - u') * c ^ m))⁻¹ = A ^ (-(c - u') * c ^ m) := by
        rw [← Real.rpow_neg hA_pos.le]; ring_nf
      rw [Real.rpow_neg hP_pos.le, Real.rpow_two, ← hinv, ← mul_inv, one_div]
      exact inv_anti₀ (by positivity) (by gcongr)
  refine hrank.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpref : (A ^ (-(c - u') * c ^ m)) ^ t * M₀ ^ (1 - 2 * t) = A ^ (-2 * γ * c ^ m) := by
    dsimp only [M₀]
    rw [← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hA_pos.le, ← Real.rpow_add hA_pos]
    congr 1; linear_combination -c ^ m * hrel
  have hlogM₀ : Real.log M₀ = u' * c ^ m * Real.log A := Real.log_rpow hA_pos (u' * c ^ m)
  have hbase_le : Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m ≤
      3 * Real.exp 1 * u' * c ^ m * Real.log A := by
    rw [hlogM₀]
    have h1 : Real.exp 1 ≤ Real.exp 1 * u' * c ^ m * Real.log A := by
      have hu_mul : 1 ≤ u' * (c ^ m * Real.log A) := one_le_mul_of_one_le_of_one_le hu'1 hB1
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu_mul (Real.exp_pos 1).le
    have h2 : 2 * Real.exp 1 * (u' * c ^ m * Real.log A) / m ≤
        2 * Real.exp 1 * (u' * c ^ m * Real.log A) :=
      div_le_self (by positivity) hm1
    linarith
  let κ : ℝ := γ * c ^ m / (2 * m)
  have hκ : 0 < κ := by positivity
  have hlogA_le : Real.log A ≤ (2 * m / (γ * c ^ m)) * A ^ κ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hA_pos κ)
    rw [Real.log_rpow hA_pos] at h1
    refine ((le_div_iff₀' hκ).mpr (by linarith)).trans_eq ?_
    dsimp only [κ]; field_simp [hγ.ne', hcm.ne', hm_pos.ne']
  have hbase_le2 : Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m ≤
      (6 * Real.exp 1 * u' / γ) * m * A ^ κ := by
    refine hbase_le.trans ?_
    calc 3 * Real.exp 1 * u' * c ^ m * Real.log A
        ≤ 3 * Real.exp 1 * u' * c ^ m * ((2 * m / (γ * c ^ m)) * A ^ κ) := by gcongr
      _ = (6 * Real.exp 1 * u' / γ) * m * A ^ κ := by field_simp [hγ.ne', hcm.ne']; ring
  have hpow_le : (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m ≤
      (6 * Real.exp 1 * u' / γ) ^ m * (m : ℝ) ^ m * (A ^ κ) ^ m := by
    have h0 : 0 ≤ Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m := by rw [hlogM₀]; positivity
    calc (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m
        ≤ ((6 * Real.exp 1 * u' / γ) * m * A ^ κ) ^ m := pow_le_pow_left₀ h0 hbase_le2 m
      _ = (6 * Real.exp 1 * u' / γ) ^ m * (m : ℝ) ^ m * (A ^ κ) ^ m := by rw [mul_pow, mul_pow]
  have hf1 : (6 * Real.exp 1 * u' / γ) ^ m ≤ A ^ (γ * c ^ m / 4) := by
    have hexp1 : 6 * Real.exp 1 * u' / γ ≤ Real.exp (6 * Real.exp 1 * u' / γ) := by
      linarith [Real.add_one_le_exp (6 * Real.exp 1 * u' / γ)]
    have hexpm : (6 * Real.exp 1 * u' / γ) ^ m ≤
        Real.exp ((m : ℝ) * (6 * Real.exp 1 * u' / γ)) :=
      (pow_le_pow_left₀ (by positivity) hexp1 m).trans_eq (Real.exp_natCast_mul m _).symm
    have hexp_arg : (m : ℝ) * (6 * Real.exp 1 * u' / γ) ≤ (γ / 4) * c ^ m * Real.log A := by
      have hdiv4 : (m : ℝ) * (6 * Real.exp 1 * u' / γ) =
          (γ / 4) * ((24 * Real.exp 1 * u' / γ ^ 2) * (m : ℝ)) := by field_simp [hγ.ne']; ring
      rw [hdiv4]; nlinarith
    refine hexpm.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq ?_)
    rw [Real.rpow_def_of_pos hA_pos]; ring_nf
  have hf2 : (m : ℝ) ^ m ≤ A ^ (γ * c ^ m / 4) := by
    have hexp1 : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hexpm : (m : ℝ) ^ m ≤ Real.exp ((m : ℝ) ^ 2) := by
      refine (pow_le_pow_left₀ hm_pos.le hexp1 m).trans_eq ?_
      rw [← Real.exp_natCast_mul, sq]
    have hexp_arg : (m : ℝ) ^ 2 ≤ (γ / 4) * c ^ m * Real.log A := by
      have hdiv4 : (m : ℝ) ^ 2 = (γ / 4) * ((4 / γ) * (m : ℝ) ^ 2) := by field_simp [hγ.ne']
      rw [hdiv4]; nlinarith
    refine hexpm.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq ?_)
    rw [Real.rpow_def_of_pos hA_pos]; ring_nf
  have hf3 : (A ^ κ) ^ m = A ^ (γ * c ^ m / 2) := by
    rw [← Real.rpow_natCast (A ^ κ) m, ← Real.rpow_mul hA_pos.le]
    congr 1; dsimp only [κ]; field_simp [hm_pos.ne']
  have hprod3 : (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m ≤ A ^ (γ * c ^ m) := by
    calc (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m
        ≤ (6 * Real.exp 1 * u' / γ) ^ m * (m : ℝ) ^ m * (A ^ κ) ^ m := hpow_le
      _ ≤ A ^ (γ * c ^ m / 4) * A ^ (γ * c ^ m / 4) * A ^ (γ * c ^ m / 2) := by rw [hf3]; gcongr
      _ = A ^ (γ * c ^ m) := by
          rw [← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]; congr 1; ring
  have hmain : (A ^ (-(c - u') * c ^ m)) ^ t * M₀ ^ (1 - 2 * t) *
      (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m ≤ A ^ (-γ * c ^ m) := by
    rw [hpref]
    calc A ^ (-2 * γ * c ^ m) * (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m
        ≤ A ^ (-2 * γ * c ^ m) * A ^ (γ * c ^ m) := by gcongr
      _ = A ^ (-γ * c ^ m) := by rw [← Real.rpow_add hA_pos]; congr 1; ring
  refine hmain.trans ?_
  have hbern : (m : ℝ) * (c - 1) ≤ c ^ m := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ c - 1 by linarith) m
    rw [show 1 + (c - 1) = c by ring] at h1
    linarith
  have hexp_le : -γ * c ^ m ≤ -γ * (c - 1) * m := by nlinarith
  calc A ^ (-γ * c ^ m)
      ≤ A ^ (-γ * (c - 1) * m) := Real.rpow_le_rpow_of_exponent_le hA.le hexp_le
    _ = (A ^ (-γ * (c - 1))) ^ m := by
        rw [← Real.rpow_natCast (A ^ (-γ * (c - 1))) m, ← Real.rpow_mul hA_pos.le]

private lemma dimH_jumpSet_le {A c t u' γ : ℝ} (hA : 1 < A) (hc : 1 < c)
    (ht0 : 0 < t) (h2t : 2 * t ≤ 1) (hu'1 : 1 ≤ u') (hu'c : u' < c) (hγ : 0 < γ)
    (hrel : t * c - u' * (1 - t) = 2 * γ) :
    dimH {x ∈ Ioo (0 : ℝ) 1 |
      ∀ k : ℕ, ∃ j : ℕ, k + 1 ≤ j ∧
        prefixProd x (j - 1) < A ^ (u' * c ^ (j - 1)) ∧
        A ^ c ^ j ≤ prefixProd x j} ≤ ENNReal.ofReal t := by
  classical
  obtain ⟨C₀, hC₀, hcube⟩ := exists_nat_cube_le_pow hc
  have hA_pos : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA
  let K₀ : ℕ := max 3 (max ⌈C₀ / Real.log A⌉₊
    (max ⌈(4 / γ) * C₀ / Real.log A⌉₊
      ⌈(24 * Real.exp 1 * u' / γ ^ 2) * C₀ / Real.log A⌉₊))
  have hK₀_3 : 3 ≤ K₀ := le_max_left _ _
  let r_val : ℝ := A ^ (-γ * (c - 1))
  have hr_pos : 0 < r_val := Real.rpow_pos_of_pos hA_pos _
  have hr_lt1 : r_val < 1 := Real.rpow_lt_one_of_one_lt_of_neg hA (by nlinarith)
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (A ^ (-(c - u') * c ^ (k + K₀)))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hexp_tend : Tendsto (fun k : ℕ ↦ -(c - u') * c ^ (k + K₀)) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro B
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop (-B / (c - u')))
      refine ⟨N, fun k hk ↦ ?_⟩
      have h2 : -B ≤ (c - u') * c ^ (k + K₀) :=
        (div_le_iff₀' (by linarith)).mp (hN (k + K₀) (by omega))
      linarith
    have hrpow_tend : Tendsto (fun k : ℕ ↦ A ^ (-(c - u') * c ^ (k + K₀))) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one A hA).comp hexp_tend
    simpa [r, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hrpow_tend
  let U : ℕ → (Σ m : ℕ, Fin m → ℕ) → Set ℝ := fun k p ↦
    if p.1 ≥ k + K₀ ∧ p.2 ∈ Nat.boundedProdTuples ⌊A ^ (u' * c ^ p.1)⌋₊ p.1
    then cylinderTailUnion (extendTuple p.2) p.1 ⌈A ^ ((c - u') * c ^ p.1)⌉₊
    else ∅
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum ht0.le hr_tend U
    (ENNReal.ofReal_ne_top : ENNReal.ofReal ((1 - r_val)⁻¹) ≠ ⊤) ?_ ?_ ?_
  · rintro k ⟨m, σ⟩
    dsimp only [U]
    split_ifs with h
    · obtain ⟨hmk, hσ⟩ := h
      have hσ_mem := (Nat.mem_boundedProdTuples_floor_iff (by positivity)).mp hσ
      have ha_pos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ extendTuple σ j :=
        fun j _ _ ↦ extendTuple_pos hσ_mem.1 j
      have hM1 : 1 ≤ ⌈A ^ ((c - u') * c ^ m)⌉₊ :=
        Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hA_pos _)
      refine (ediam_cylinderTailUnion_le ha_pos hM1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hq : (1 : ℝ) ≤ cfDenSeq (extendTuple σ) m := Nat.one_le_cast.mpr (cfDenSeq_pos ha_pos)
      have hq2 : (1 : ℝ) ≤ (cfDenSeq (extendTuple σ) m : ℝ) ^ 2 := one_le_pow₀ hq
      have hceil : A ^ ((c - u') * c ^ m) ≤ (⌈A ^ ((c - u') * c ^ m)⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : 1 / ((⌈A ^ ((c - u') * c ^ m)⌉₊ : ℝ) *
          (cfDenSeq (extendTuple σ) m : ℝ) ^ 2) ≤ A ^ (-(c - u') * c ^ m) := by
        have hinv : (A ^ ((c - u') * c ^ m))⁻¹ = A ^ (-(c - u') * c ^ m) := by
          rw [← Real.rpow_neg hA_pos.le]; ring_nf
        rw [← hinv, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hpow_le : c ^ (k + K₀) ≤ c ^ m := pow_le_pow_right₀ hc.le hmk
      have hexp_le : -(c - u') * c ^ m ≤ -(c - u') * c ^ (k + K₀) := by nlinarith
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hA.le hexp_le)
    · simp
  · intro k x ⟨hx, hxS⟩
    have hirr : Irrational x := by
      refine irrational_of_one_le_all hx fun n hn ↦ ?_
      by_contra hlt
      have h0 : cfDigit x n = 0 := by omega
      obtain ⟨j, hjn, _, hj⟩ := hxS n
      have hprod0 : prefixProd x j = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hn, by omega⟩) (by simp [h0])
      have h1 : (1 : ℝ) < A ^ c ^ j := Real.one_lt_rpow hA (by positivity)
      linarith
    have ha1 : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i :=
      (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
    obtain ⟨j, hj_ge, hj_prev, hj_cur⟩ := hxS (k + K₀)
    set m : ℕ := j - 1
    have hjm : j = m + 1 := by omega
    have hm_ge : k + K₀ ≤ m := by omega
    have hj_prev' : prefixProd x m < A ^ (u' * c ^ m) := hj_prev
    have hj_cur' : A ^ c ^ (m + 1) ≤ prefixProd x (m + 1) := hjm ▸ hj_cur
    let σ : Fin m → ℕ := fun i ↦ cfDigit x (i.val + 1)
    have hσ_mem : σ ∈ Nat.boundedProdTuples ⌊A ^ (u' * c ^ m)⌋₊ m := by
      rw [Nat.mem_boundedProdTuples_floor_iff (by positivity)]
      refine ⟨fun i ↦ ha1 (i.val + 1) (by omega), ?_⟩
      rw [prefixProd_eq_tuple]
      exact hj_prev'.le
    have hdigit_ge : A ^ ((c - u') * c ^ m) ≤ (cfDigit x (m + 1) : ℝ) := by
      rw [prefixProd_succ] at hj_cur'
      have hpos_d : (0 : ℝ) ≤ cfDigit x (m + 1) := Nat.cast_nonneg _
      have hmul : A ^ c ^ (m + 1) ≤ A ^ (u' * c ^ m) * (cfDigit x (m + 1) : ℝ) :=
        hj_cur'.trans (mul_le_mul_of_nonneg_right hj_prev'.le hpos_d)
      have hsplit : A ^ c ^ (m + 1) = A ^ (u' * c ^ m) * A ^ ((c - u') * c ^ m) := by
        rw [← Real.rpow_add hA_pos]; congr 1; rw [pow_succ']; ring
      rw [hsplit] at hmul
      exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hA_pos _)
    have hceil_le : ⌈A ^ ((c - u') * c ^ m)⌉₊ ≤ cfDigit x (m + 1) := Nat.ceil_le.mpr hdigit_ge
    refine Set.mem_iUnion.mpr ⟨⟨m, σ⟩, ?_⟩
    dsimp only [U]
    split_ifs with h
    · exact mem_cylinderTailUnion_of_irrational hx hirr (ha1 (m + 1) (by omega)) hceil_le
    · exact absurd ⟨hm_ge, hσ_mem⟩ h
  · intro k
    rw [tsum_sigma']
    have hlayer : ∀ m : ℕ,
        (∑' σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ t) ≤ ENNReal.ofReal (r_val ^ m) := by
      intro m
      by_cases hm_ge : k + K₀ ≤ m
      · have hm1 : 1 ≤ m := by omega
        have hm1_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
        have hcm_cube := hcube m hm1
        have hK1_nat : ⌈C₀ / Real.log A⌉₊ ≤ m :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (by omega : K₀ ≤ m))
        have hK2_nat : ⌈(4 / γ) * C₀ / Real.log A⌉₊ ≤ m :=
          (le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (by omega : K₀ ≤ m)))
        have hK3_nat : ⌈(24 * Real.exp 1 * u' / γ ^ 2) * C₀ / Real.log A⌉₊ ≤ m :=
          (le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (by omega : K₀ ≤ m)))
        have hK1 : C₀ / Real.log A ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hK1_nat)
        have hK2 : (4 / γ) * C₀ / Real.log A ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hK2_nat)
        have hK3 : (24 * Real.exp 1 * u' / γ ^ 2) * C₀ / Real.log A ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hK3_nat)
        have hB1 : 1 ≤ c ^ m * Real.log A := by
          have h1 : C₀ ≤ (m : ℝ) * Real.log A := (div_le_iff₀ hlogA).mp hK1
          have hm_cube : (m : ℝ) ≤ (m : ℝ) ^ 3 :=
            (pow_one _).symm.trans_le (pow_le_pow_right₀ hm1_r (by decide))
          have h2 : C₀ ≤ (m : ℝ) ^ 3 * Real.log A := h1.trans (by gcongr)
          have h3 : C₀ * 1 ≤ C₀ * (c ^ m * Real.log A) := by
            calc C₀ * 1 = C₀ := mul_one _
              _ ≤ (m : ℝ) ^ 3 * Real.log A := h2
              _ ≤ (C₀ * c ^ m) * Real.log A := by gcongr
              _ = C₀ * (c ^ m * Real.log A) := by ring
          exact le_of_mul_le_mul_left h3 hC₀
        have hB2 : (4 / γ) * (m : ℝ) ^ 2 ≤ c ^ m * Real.log A := by
          have h1 : (4 / γ) * C₀ ≤ (m : ℝ) * Real.log A := (div_le_iff₀ hlogA).mp hK2
          have hdiv_cube : (m : ℝ) ^ 3 / C₀ ≤ c ^ m := (div_le_iff₀' hC₀).mpr hcm_cube
          calc (4 / γ) * (m : ℝ) ^ 2
              ≤ (4 / γ) * (m : ℝ) ^ 2 * ((m : ℝ) * Real.log A / ((4 / γ) * C₀)) :=
                le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr h1)
            _ = ((m : ℝ) ^ 3 / C₀) * Real.log A := by field_simp [hγ.ne', hC₀.ne']
            _ ≤ c ^ m * Real.log A := by gcongr
        have hB3 : (24 * Real.exp 1 * u' / γ ^ 2) * (m : ℝ) ≤ c ^ m * Real.log A := by
          have h1 : (24 * Real.exp 1 * u' / γ ^ 2) * C₀ ≤ (m : ℝ) * Real.log A :=
            (div_le_iff₀ hlogA).mp hK3
          have h1' : 24 * Real.exp 1 * u' / γ ^ 2 ≤ (m : ℝ) * Real.log A / C₀ :=
            (le_div_iff₀ hC₀).mpr h1
          have hdiv_cube : (m : ℝ) ^ 3 / C₀ ≤ c ^ m := (div_le_iff₀' hC₀).mpr hcm_cube
          calc (24 * Real.exp 1 * u' / γ ^ 2) * (m : ℝ)
              ≤ ((m : ℝ) * Real.log A / C₀) * (m : ℝ) := by gcongr
            _ ≤ ((m : ℝ) * Real.log A / C₀) * (m : ℝ) * (m : ℝ) :=
                le_mul_of_one_le_right (by positivity) hm1_r
            _ = ((m : ℝ) ^ 3 / C₀) * Real.log A := by ring
            _ ≤ c ^ m * Real.log A := by gcongr
        have hfin : (∑' σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ t) =
            ∑ σ ∈ Nat.boundedProdTuples ⌊A ^ (u' * c ^ m)⌋₊ m,
              Metric.ediam (cylinderTailUnion (extendTuple σ) m
                ⌈A ^ ((c - u') * c ^ m)⌉₊) ^ t := by
          rw [tsum_eq_sum (s := Nat.boundedProdTuples ⌊A ^ (u' * c ^ m)⌋₊ m) fun σ hσ ↦ by
            dsimp only [U]
            rw [ite_eq_right fun h ↦ hσ h.2, Metric.ediam_empty, ENNReal.zero_rpow_of_pos ht0]]
          exact Finset.sum_congr rfl fun σ hσ ↦ by
            dsimp only [U]; rw [ite_eq_left ⟨hm_ge, hσ⟩]
        rw [hfin]
        exact rankin_geom_layer_bound hA hc ht0 h2t hu'1 hγ hrel hm1 hB1 hB2 hB3
      · have h0 : ∀ σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ t = 0 := fun σ ↦ by
          dsimp only [U]
          rw [ite_eq_right fun h ↦ hm_ge h.1, Metric.ediam_empty, ENNReal.zero_rpow_of_pos ht0]
        simp [h0]
    calc (∑' m : ℕ, ∑' σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ t)
        ≤ ∑' m : ℕ, ENNReal.ofReal (r_val ^ m) := tsum_le_tsum hlayer
      _ = ENNReal.ofReal (∑' m : ℕ, r_val ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hr_pos.le m)
            (summable_geometric_of_lt_one hr_pos.le hr_lt1)).symm
      _ = ENNReal.ofReal ((1 - r_val)⁻¹) := by
          rw [tsum_geometric_of_lt_one hr_pos.le hr_lt1]

private lemma rpow_neg_le_half_of_le_log {D α : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hle : 1 / (α * Real.log 2) ≤ Real.log D / Real.log 2) :
    D ^ (-α) ≤ 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 1 ≤ α * Real.log D := by
    have hle' := (div_le_div_iff₀ (by positivity) hlog2).mp hle
    have hle'' : 1 * Real.log 2 ≤ (α * Real.log D) * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right hle'' hlog2
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc D ^ (-α) = Real.exp (-α * Real.log D) := by rw [Real.rpow_def_of_pos hD]; ring_nf
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 2 := hexp1

private lemma dimH_superExpSet_le {c t γ : ℝ} (hc : 1 < c) (ht0 : 0 < t) (h2t : 2 * t ≤ 1)
    (hγ : 0 < γ) (hrel : t * c - (1 - t) = 2 * γ) :
    dimH {x ∈ Ioo (0 : ℝ) 1 |
      ∀ D : ℝ, 1 < D → ∃ᶠ n in atTop, D ^ c ^ n ≤ prefixProd x n} ≤ ENNReal.ofReal t := by
  classical
  obtain ⟨C₀, hC₀, hcube⟩ := exists_nat_cube_le_pow hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B₀ : ℝ := max 1 (max (4 * C₀ / γ) (24 * Real.exp 1 * 1 * C₀ / γ ^ 2))
  let K₀ : ℕ := max 1 (max ⌈B₀ / Real.log 2⌉₊
    (max ⌈1 / (t * c * Real.log 2)⌉₊ ⌈1 / (γ * (c - 1) * Real.log 2)⌉₊))
  have hK₀_1 : 1 ≤ K₀ := le_max_left _ _
  let minExp : ℝ := min c (c - 1)
  have hminExp : 0 < minExp := lt_min (by linarith) (sub_pos.mpr hc)
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ (k + K₀)) ^ (-minExp))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hD_tend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + K₀)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat K₀)
    have hrpow_tend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (k + K₀)) ^ (-minExp)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hminExp).comp hD_tend
    simpa [r, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hrpow_tend
  let U : ℕ → Option (Σ m : ℕ, Fin m → ℕ) → Set ℝ := fun k opt ↦
    let D : ℝ := (2 : ℝ) ^ (k + K₀)
    match opt with
    | none => cylinderTailUnion (extendTuple Fin.elim0) 0 ⌈D ^ c⌉₊
    | some ⟨m, σ⟩ =>
        if 1 ≤ m ∧ σ ∈ Nat.boundedProdTuples ⌊D ^ (1 * c ^ m)⌋₊ m
        then cylinderTailUnion (extendTuple σ) m ⌈D ^ ((c - 1) * c ^ m)⌉₊
        else ∅
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum ht0.le hr_tend U
    (ENNReal.ofReal_ne_top : ENNReal.ofReal 3 ≠ ⊤) ?_ ?_ ?_
  · intro k opt
    set D : ℝ := (2 : ℝ) ^ (k + K₀)
    have hD_gt1 : 1 < D := one_lt_pow₀ one_lt_two (by omega)
    have hD_pos : 0 < D := by linarith
    rcases opt with _ | ⟨m, σ⟩
    · dsimp only [U]
      have ha_pos : ∀ j, 1 ≤ j → j ≤ 0 → 1 ≤ extendTuple Fin.elim0 j := fun j hj1 hj0 ↦ by omega
      have hM1 : 1 ≤ ⌈D ^ c⌉₊ := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hD_pos _)
      refine (ediam_cylinderTailUnion_le ha_pos hM1).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [cfDenSeq_zero, Nat.cast_one, one_pow, mul_one]
      have h1 : 1 / (⌈D ^ c⌉₊ : ℝ) ≤ D ^ (-c) := by
        rw [Real.rpow_neg hD_pos.le, one_div]
        exact inv_anti₀ (by positivity) (Nat.le_ceil _)
      exact h1.trans
        (Real.rpow_le_rpow_of_exponent_le hD_gt1.le (by linarith [min_le_left c (c - 1)]))
    · dsimp only [U]
      split_ifs with h
      · obtain ⟨_, hσ⟩ := h
        have hσ_mem := (Nat.mem_boundedProdTuples_floor_iff (by positivity)).mp hσ
        have ha_pos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ extendTuple σ j :=
          fun j _ _ ↦ extendTuple_pos hσ_mem.1 j
        have hM1 : 1 ≤ ⌈D ^ ((c - 1) * c ^ m)⌉₊ :=
          Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hD_pos _)
        refine (ediam_cylinderTailUnion_le ha_pos hM1).trans (ENNReal.ofReal_le_ofReal ?_)
        have hq : (1 : ℝ) ≤ cfDenSeq (extendTuple σ) m :=
          Nat.one_le_cast.mpr (cfDenSeq_pos ha_pos)
        have hq2 : (1 : ℝ) ≤ (cfDenSeq (extendTuple σ) m : ℝ) ^ 2 := one_le_pow₀ hq
        have hceil : D ^ ((c - 1) * c ^ m) ≤ (⌈D ^ ((c - 1) * c ^ m)⌉₊ : ℝ) := Nat.le_ceil _
        have h1 : 1 / ((⌈D ^ ((c - 1) * c ^ m)⌉₊ : ℝ) *
            (cfDenSeq (extendTuple σ) m : ℝ) ^ 2) ≤ D ^ (-(c - 1) * c ^ m) := by
          have hinv : (D ^ ((c - 1) * c ^ m))⁻¹ = D ^ (-(c - 1) * c ^ m) := by
            rw [← Real.rpow_neg hD_pos.le]; ring_nf
          rw [← hinv, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        have hcm1 : 1 ≤ c ^ m := one_le_pow₀ hc.le
        have hexp_le : -(c - 1) * c ^ m ≤ -minExp := by
          have hle1 : -(c - 1) * c ^ m ≤ -(c - 1) := by nlinarith
          linarith [min_le_right c (c - 1)]
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_gt1.le hexp_le)
      · simp
  · intro k x ⟨hx, hxS⟩
    set D : ℝ := (2 : ℝ) ^ (k + K₀)
    have hD_gt1 : 1 < D := one_lt_pow₀ one_lt_two (by omega)
    have hD_pos : 0 < D := by linarith
    have hirr : Irrational x :=
      irrational_of_frequently_le_prefixProd hx (fun n ↦ Real.one_lt_rpow hD_gt1 (by positivity))
        (hxS D hD_gt1)
    have ha1 : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i :=
      (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
    obtain ⟨n0, hn0, hn0_ge⟩ := ((hxS D hD_gt1).and_eventually (eventually_ge_atTop 1)).exists
    let P : ℕ → Prop := fun j ↦ 1 ≤ j ∧ D ^ c ^ j ≤ prefixProd x j
    have hP_ex : ∃ j, P j := ⟨n0, hn0_ge, hn0⟩
    let j : ℕ := Nat.find hP_ex
    obtain ⟨hj1, hj_cur⟩ := Nat.find_spec hP_ex
    rcases eq_or_lt_of_le hj1 with hj_eq | hj2
    · have hj_cur1 : D ^ c ^ 1 ≤ prefixProd x 1 := by simpa [← hj_eq] using hj_cur
      have hdigit1 : D ^ c ≤ (cfDigit x 1 : ℝ) := by simpa [prefixProd] using hj_cur1
      have hceil1 : ⌈D ^ c⌉₊ ≤ cfDigit x 1 := Nat.ceil_le.mpr hdigit1
      have hfun : (fun i : Fin 0 ↦ cfDigit x (i.val + 1)) = Fin.elim0 :=
        funext fun i ↦ Fin.elim0 i
      refine Set.mem_iUnion.mpr ⟨none, ?_⟩
      have hmem := mem_cylinderTailUnion_of_irrational hx hirr (ha1 1 le_rfl) hceil1
      rw [hfun] at hmem
      exact hmem
    · set m : ℕ := j - 1
      have hm1 : 1 ≤ m := by omega
      have hjm : j = m + 1 := by omega
      have hj_prev : prefixProd x m < D ^ (1 * c ^ m) := by
        rw [one_mul]
        by_contra! hge
        exact Nat.find_min hP_ex (by omega : m < j) ⟨hm1, hge⟩
      have hj_cur' : D ^ c ^ (m + 1) ≤ prefixProd x (m + 1) := by
        change D ^ c ^ j ≤ prefixProd x j at hj_cur
        rw [hjm] at hj_cur
        exact hj_cur
      let σ : Fin m → ℕ := fun i ↦ cfDigit x (i.val + 1)
      have hσ_mem : σ ∈ Nat.boundedProdTuples ⌊D ^ (1 * c ^ m)⌋₊ m := by
        rw [Nat.mem_boundedProdTuples_floor_iff (by positivity)]
        refine ⟨fun i ↦ ha1 (i.val + 1) (by omega), ?_⟩
        rw [prefixProd_eq_tuple]
        exact hj_prev.le
      have hdigit_ge : D ^ ((c - 1) * c ^ m) ≤ (cfDigit x (m + 1) : ℝ) := by
        rw [prefixProd_succ] at hj_cur'
        have hpos_d : (0 : ℝ) ≤ cfDigit x (m + 1) := Nat.cast_nonneg _
        have hmul : D ^ c ^ (m + 1) ≤ D ^ (1 * c ^ m) * (cfDigit x (m + 1) : ℝ) :=
          hj_cur'.trans (mul_le_mul_of_nonneg_right hj_prev.le hpos_d)
        have hsplit : D ^ c ^ (m + 1) = D ^ (1 * c ^ m) * D ^ ((c - 1) * c ^ m) := by
          rw [← Real.rpow_add hD_pos]; congr 1; rw [pow_succ']; ring
        rw [hsplit] at hmul
        exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hD_pos _)
      have hceil_le : ⌈D ^ ((c - 1) * c ^ m)⌉₊ ≤ cfDigit x (m + 1) := Nat.ceil_le.mpr hdigit_ge
      refine Set.mem_iUnion.mpr ⟨some ⟨m, σ⟩, ?_⟩
      dsimp only [U]
      split_ifs with h
      · exact mem_cylinderTailUnion_of_irrational hx hirr (ha1 (m + 1) (by omega)) hceil_le
      · exact absurd ⟨hm1, hσ_mem⟩ h
  · intro k
    set D : ℝ := (2 : ℝ) ^ (k + K₀)
    have hD_gt1 : 1 < D := one_lt_pow₀ one_lt_two (by omega)
    have hD_pos : 0 < D := by linarith
    have hlogD_div : Real.log D / Real.log 2 = ((k + K₀ : ℕ) : ℝ) := by
      dsimp only [D]
      rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    have hK_B₀ : B₀ / Real.log 2 ≤ ((k + K₀ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
        ((le_max_right _ _).trans (by omega : K₀ ≤ k + K₀))))
    have hB₀_le : B₀ ≤ Real.log D := by
      rw [← div_le_div_iff_of_pos_right hlog2_pos, hlogD_div]
      exact hK_B₀
    have hD_tc : D ^ (-t * c) ≤ 1 / 2 := by
      rw [show -t * c = -(t * c) by ring]
      refine rpow_neg_le_half_of_le_log hD_pos (by positivity) ?_
      rw [hlogD_div]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (by omega : K₀ ≤ k + K₀)))))
    let r_D : ℝ := D ^ (-γ * (c - 1))
    have hrD_pos : 0 < r_D := Real.rpow_pos_of_pos hD_pos _
    have hrD_le : r_D ≤ 1 / 2 := by
      dsimp only [r_D]
      rw [show -γ * (c - 1) = -(γ * (c - 1)) by ring]
      refine rpow_neg_le_half_of_le_log hD_pos (by positivity) ?_
      rw [hlogD_div]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (by omega : K₀ ≤ k + K₀)))))
    have hnone : Metric.ediam (U k none) ^ t ≤ 1 / 2 := by
      dsimp only [U]
      have ha_pos : ∀ j, 1 ≤ j → j ≤ 0 → 1 ≤ extendTuple Fin.elim0 j := fun j hj1 hj0 ↦ by omega
      have hM1 : 1 ≤ ⌈D ^ c⌉₊ := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hD_pos _)
      have hed : Metric.ediam (cylinderTailUnion (extendTuple Fin.elim0) 0 ⌈D ^ c⌉₊) ≤
          ENNReal.ofReal (D ^ (-c)) := by
        refine (ediam_cylinderTailUnion_le ha_pos hM1).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [cfDenSeq_zero, Nat.cast_one, one_pow, mul_one, Real.rpow_neg hD_pos.le, one_div]
        exact inv_anti₀ (by positivity) (Nat.le_ceil _)
      refine (ENNReal.rpow_le_rpow hed ht0.le).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le, ← Real.rpow_mul hD_pos.le,
        show -c * t = -t * c by ring]
      refine (ENNReal.ofReal_le_ofReal hD_tc).trans_eq ?_
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
    have hsome : (∑' p : Σ m : ℕ, Fin m → ℕ, Metric.ediam (U k (some p)) ^ t) ≤ 2 := by
      rw [tsum_sigma']
      have hlayer : ∀ m : ℕ,
          (∑' σ : Fin m → ℕ, Metric.ediam (U k (some ⟨m, σ⟩)) ^ t) ≤
            ENNReal.ofReal (r_D ^ m) := by
        intro m
        by_cases hm1 : 1 ≤ m
        · have hm1_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          have hcm1 : 1 ≤ c ^ m := one_le_pow₀ hc.le
          have hcm_cube := hcube m hm1
          have hB1 : 1 ≤ c ^ m * Real.log D :=
            one_le_mul_of_one_le_of_one_le hcm1 ((le_max_left _ _).trans hB₀_le)
          have hB2 : (4 / γ) * (m : ℝ) ^ 2 ≤ c ^ m * Real.log D := by
            have h1 : 4 * C₀ / γ ≤ Real.log D :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans hB₀_le
            have hm2_cube : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith [hm1_r]
            have h2 : (4 / γ) * (m : ℝ) ^ 2 ≤ (4 * C₀ / γ) * c ^ m := by
              calc (4 / γ) * (m : ℝ) ^ 2 ≤ (4 / γ) * (m : ℝ) ^ 3 := by gcongr
                _ ≤ (4 / γ) * (C₀ * c ^ m) := by gcongr
                _ = (4 * C₀ / γ) * c ^ m := by ring
            exact h2.trans (by rw [mul_comm (c ^ m)]; gcongr)
          have hB3 : (24 * Real.exp 1 * 1 / γ ^ 2) * (m : ℝ) ≤ c ^ m * Real.log D := by
            have hm_cube : (m : ℝ) ≤ (m : ℝ) ^ 3 :=
              (pow_one _).symm.trans_le (pow_le_pow_right₀ hm1_r (by decide))
            have h2 : (24 * Real.exp 1 * 1 / γ ^ 2) * (m : ℝ) ≤
                (24 * Real.exp 1 * 1 * C₀ / γ ^ 2) * c ^ m := by
              calc (24 * Real.exp 1 * 1 / γ ^ 2) * (m : ℝ)
                  ≤ (24 * Real.exp 1 * 1 / γ ^ 2) * (m : ℝ) ^ 3 := by gcongr
                _ ≤ (24 * Real.exp 1 * 1 / γ ^ 2) * (C₀ * c ^ m) := by gcongr
                _ = (24 * Real.exp 1 * 1 * C₀ / γ ^ 2) * c ^ m := by ring
            have h1' : 24 * Real.exp 1 * 1 * C₀ / γ ^ 2 ≤ Real.log D :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans hB₀_le
            exact h2.trans (by rw [mul_comm (c ^ m)]; gcongr)
          have hfin : (∑' σ : Fin m → ℕ, Metric.ediam (U k (some ⟨m, σ⟩)) ^ t) =
              ∑ σ ∈ Nat.boundedProdTuples ⌊D ^ (1 * c ^ m)⌋₊ m,
                Metric.ediam (cylinderTailUnion (extendTuple σ) m
                  ⌈D ^ ((c - 1) * c ^ m)⌉₊) ^ t := by
            rw [tsum_eq_sum (s := Nat.boundedProdTuples ⌊D ^ (1 * c ^ m)⌋₊ m) fun σ hσ ↦ by
              dsimp only [U]
              rw [ite_eq_right fun h ↦ hσ h.2, Metric.ediam_empty,
                ENNReal.zero_rpow_of_pos ht0]]
            exact Finset.sum_congr rfl fun σ hσ ↦ by
              dsimp only [U]; rw [ite_eq_left ⟨hm1, hσ⟩]
          rw [hfin]
          exact rankin_geom_layer_bound hD_gt1 hc ht0 h2t le_rfl hγ (by simpa using hrel)
            hm1 hB1 hB2 hB3
        · have h0 : ∀ σ : Fin m → ℕ, Metric.ediam (U k (some ⟨m, σ⟩)) ^ t = 0 := fun σ ↦ by
            dsimp only [U]
            rw [ite_eq_right fun h ↦ hm1 h.1, Metric.ediam_empty, ENNReal.zero_rpow_of_pos ht0]
          simp [h0]
      have hrD_lt1 : r_D < 1 := by linarith
      calc (∑' m : ℕ, ∑' σ : Fin m → ℕ, Metric.ediam (U k (some ⟨m, σ⟩)) ^ t)
          ≤ ∑' m : ℕ, ENNReal.ofReal (r_D ^ m) := tsum_le_tsum hlayer
        _ = ENNReal.ofReal (∑' m : ℕ, r_D ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hrD_pos.le m)
              (summable_geometric_of_lt_one hrD_pos.le hrD_lt1)).symm
        _ = ENNReal.ofReal ((1 - r_D)⁻¹) := by
            rw [tsum_geometric_of_lt_one hrD_pos.le hrD_lt1]
        _ ≤ ENNReal.ofReal 2 := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith
        _ = 2 := by norm_num
    have hopt : (∑' opt : Option (Σ m : ℕ, Fin m → ℕ), Metric.ediam (U k opt) ^ t) =
        Metric.ediam (U k none) ^ t +
          ∑' p : Σ m : ℕ, Fin m → ℕ, Metric.ediam (U k (some p)) ^ t := by
      rw [← (Equiv.optionEquivSumPUnit.{0, 0} (Σ m : ℕ, Fin m → ℕ)).symm.tsum_eq,
        CompleteLattice.summable.tsum_sum CompleteLattice.summable]
      simp [tsum_fintype, add_comm]
    rw [hopt]
    calc Metric.ediam (U k none) ^ t +
          ∑' p : Σ m : ℕ, Fin m → ℕ, Metric.ediam (U k (some p)) ^ t
        ≤ 1 / 2 + 2 := add_le_add hnone hsome
      _ ≤ 1 + 2 := by gcongr; rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)
      _ = ENNReal.ofReal 3 := by norm_num

private lemma dimH_luczakLimsupSet_le {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (luczakLimsupSet a c) ≤ ENNReal.ofReal (1 / (c + 1)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun t_enn ht_enn ↦ ?_
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hhalf_lt : ENNReal.ofReal (1 / (c + 1)) < (1 / 2 : ℝ≥0∞) := by
    rw [hhalf_eq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  suffices hmin : dimH (luczakLimsupSet a c) ≤ min t_enn (1 / 2) from
    hmin.trans (min_le_left _ _)
  let t' : ℝ≥0∞ := min t_enn (1 / 2)
  have ht'_enn : ENNReal.ofReal (1 / (c + 1)) < t' := lt_min ht_enn hhalf_lt
  have ht'_half : t' ≤ 1 / 2 := min_le_right _ _
  have hhalf_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have ht'_top : t' ≠ ⊤ := (ht'_half.trans_lt hhalf_top.lt_top).ne
  have ht'_pos : 0 < t' := pos_of_gt ht'_enn
  let t : ℝ := t'.toReal
  have ht0 : 0 < t := ENNReal.toReal_pos ht'_pos.ne' ht'_top
  have ht_half : t ≤ 1 / 2 := by simpa [t] using ENNReal.toReal_mono hhalf_top ht'_half
  have ht_eq : t' = ENNReal.ofReal t := (ENNReal.ofReal_toReal ht'_top).symm
  have ht_gt : 1 / (c + 1) < t := by
    rw [ht_eq] at ht'_enn
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mp ht'_enn
  change dimH (luczakLimsupSet a c) ≤ t'
  rw [ht_eq]
  have h2t : 2 * t ≤ 1 := by linarith
  have htc1 : 1 < t * (c + 1) := (div_lt_iff₀ (by positivity : 0 < c + 1)).mp ht_gt
  have h1t : 0 < 1 - t := by linarith
  let u : ℝ := 1 + (t * (c + 1) - 1) / (2 * (1 - t))
  have hu1 : 1 < u := by
    have : 0 < (t * (c + 1) - 1) / (2 * (1 - t)) := by positivity
    linarith
  have huc : u < c := by
    have hnum : 0 < c * (1 - 2 * t) + (c - 1) * (1 - t) := by nlinarith
    have hdiff : c - u = (c * (1 - 2 * t) + (c - 1) * (1 - t)) / (2 * (1 - t)) := by
      dsimp only [u]
      field_simp [h1t.ne']
      ring
    rw [← sub_pos, hdiff]
    positivity
  let γ₁ : ℝ := (t * (c + 1) - 1) / 2
  have hγ₁ : 0 < γ₁ := by positivity
  have hrel₁ : t * c - 1 * (1 - t) = 2 * γ₁ := by dsimp only [γ₁]; ring
  have hrel₁' : t * c - (1 - t) = 2 * γ₁ := by dsimp only [γ₁]; ring
  let γ₂ : ℝ := (t * (c + 1) - 1) / 4
  have hγ₂ : 0 < γ₂ := by positivity
  have hrel₂ : t * c - u * (1 - t) = 2 * γ₂ := by
    dsimp only [u, γ₂]
    field_simp [h1t.ne']
    ring
  let J : ℝ → ℝ → Set ℝ := fun A u' ↦ {x ∈ Ioo (0 : ℝ) 1 |
    ∀ k : ℕ, ∃ j : ℕ, k + 1 ≤ j ∧
      prefixProd x (j - 1) < A ^ (u' * c ^ (j - 1)) ∧
      A ^ c ^ j ≤ prefixProd x j}
  let S_exp : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 |
    ∀ D : ℝ, 1 < D → ∃ᶠ n in atTop, D ^ c ^ n ≤ prefixProd x n}
  have hcov : luczakLimsupSet a c ⊆ J a 1 ∪ (⋃ m : ℕ, J (a ^ u ^ m) u) ∪ S_exp := by
    intro x ⟨hx, hfreq⟩
    have hirr : Irrational x := by
      by_contra hrat
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (eventually_cfDigit_eq_zero_of_not_irrational (Ioo_subset_Ico_self hx) hrat)
      obtain ⟨m, hm, hmN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
      rw [hN m hmN, Nat.cast_zero] at hm
      linarith [Real.rpow_pos_of_pos (by linarith : 0 < a) (c ^ m)]
    have ha1 : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k :=
      (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
    have hfreq_prod : ∃ᶠ n in atTop, a ^ c ^ n ≤ prefixProd x n :=
      (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦
        hn.trans (cfDigit_le_prefixProd ha1 hn1)
    by_cases h1 : ∃ᶠ n in atTop, prefixProd x n < a ^ c ^ n
    · left; left
      refine ⟨hx, fun k ↦ ?_⟩
      obtain ⟨n₀, hn₀, _⟩ := (h1.and_eventually (eventually_ge_atTop k)).exists
      obtain ⟨n₁, hn₁, hn01⟩ := (hfreq_prod.and_eventually (eventually_ge_atTop (n₀ + 1))).exists
      let P : ℕ → Prop := fun j ↦ n₀ + 1 ≤ j ∧ a ^ c ^ j ≤ prefixProd x j
      have hP : ∃ j, P j := ⟨n₁, hn01, hn₁⟩
      let j : ℕ := Nat.find hP
      obtain ⟨hj1, hj_cur⟩ := Nat.find_spec hP
      refine ⟨j, by omega, ?_, hj_cur⟩
      rw [one_mul]
      rcases eq_or_lt_of_le hj1 with hj_eq | _
      · have hjm : j - 1 = n₀ := by omega
        rwa [hjm]
      · by_contra! hge
        exact Nat.find_min hP (by omega : j - 1 < j) ⟨by omega, hge⟩
    · rw [not_frequently] at h1
      have hev0 : ∀ᶠ n in atTop, (a ^ u ^ 0) ^ c ^ n ≤ prefixProd x n := by
        simpa using h1.mono fun n hn ↦ not_lt.mp hn
      classical
      by_cases hex_m : ∃ m : ℕ, ¬ ∀ᶠ n in atTop, (a ^ u ^ (m + 1)) ^ c ^ n ≤ prefixProd x n
      · left; right
        let m : ℕ := Nat.find hex_m
        have hm_not : ¬ ∀ᶠ n in atTop, (a ^ u ^ (m + 1)) ^ c ^ n ≤ prefixProd x n :=
          Nat.find_spec hex_m
        have hm_ev : ∀ᶠ n in atTop, (a ^ u ^ m) ^ c ^ n ≤ prefixProd x n := by
          by_cases hm0 : m = 0
          · rw [hm0]
            exact hev0
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hnot := Nat.find_min hex_m (by omega : m - 1 < m)
            push Not at hnot
            simpa [Nat.sub_add_cancel hm_pos] using hnot
        have hm_freq : ∃ᶠ n in atTop, prefixProd x n < (a ^ u ^ m) ^ (u * c ^ n) := by
          rw [Filter.not_eventually] at hm_not
          refine hm_not.mono fun n hn ↦ ?_
          rw [not_le] at hn
          have ha_pos : 0 < a := by linarith
          have heq : (a ^ u ^ (m + 1)) ^ c ^ n = (a ^ u ^ m) ^ (u * c ^ n) := by
            rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul ha_pos.le, pow_succ']
            congr 1
            ring
          rwa [← heq]
        refine Set.mem_iUnion.mpr ⟨m, hx, fun k ↦ ?_⟩
        obtain ⟨N, hN⟩ := eventually_atTop.mp hm_ev
        obtain ⟨n, hn_lt, _⟩ := (hm_freq.and_eventually (eventually_ge_atTop (max k N))).exists
        refine ⟨n + 1, by omega, ?_, ?_⟩
        · simpa [Nat.add_sub_cancel] using hn_lt
        · exact hN (n + 1) (by omega)
      · push Not at hex_m
        have hex_all : ∀ m : ℕ, ∀ᶠ n in atTop, (a ^ u ^ m) ^ c ^ n ≤ prefixProd x n := fun m ↦ by
          rcases m with _ | m
          · exact hev0
          · exact hex_m m
        right
        refine ⟨hx, fun D hD ↦ ?_⟩
        have hlog_pos : 0 < Real.log a := Real.log_pos ha
        obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hu1).eventually_ge_atTop
          (Real.log D / Real.log a)).exists
        have hD_le : D ≤ a ^ u ^ m := by
          rw [← Real.exp_log (by linarith : 0 < D), Real.rpow_def_of_pos (by linarith)]
          exact Real.exp_le_exp.mpr (((div_le_iff₀ hlog_pos).mp hm).trans_eq (mul_comm _ _))
        exact (hex_all m).frequently.mono fun n hn ↦
          (Real.rpow_le_rpow (by linarith) hD_le (by positivity)).trans hn
  have hJ1 : dimH (J a 1) ≤ ENNReal.ofReal t :=
    dimH_jumpSet_le ha hc ht0 h2t le_rfl hc hγ₁ hrel₁
  have hJ2 : ∀ m : ℕ, dimH (J (a ^ u ^ m) u) ≤ ENNReal.ofReal t := fun m ↦
    dimH_jumpSet_le (Real.one_lt_rpow ha (by positivity)) hc ht0 h2t hu1.le huc hγ₂ hrel₂
  have hS : dimH S_exp ≤ ENNReal.ofReal t :=
    dimH_superExpSet_le hc ht0 h2t hγ₁ hrel₁'
  calc dimH (luczakLimsupSet a c)
      ≤ dimH (J a 1 ∪ (⋃ m : ℕ, J (a ^ u ^ m) u) ∪ S_exp) := dimH_mono hcov
    _ = max (max (dimH (J a 1)) (⨆ m : ℕ, dimH (J (a ^ u ^ m) u))) (dimH S_exp) := by
        rw [dimH_union, dimH_union, dimH_iUnion]
    _ ≤ ENNReal.ofReal t := max_le (max_le hJ1 (iSup_le hJ2)) hS

private lemma tendsto_pow_div_nat_atTop {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ ↦ c ^ n / (n : ℝ)) atTop atTop := by
  obtain ⟨C₀, hC₀, hcube⟩ := exists_nat_cube_le_pow hc
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 1 ⌈max 0 B * C₀⌉₊, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_real1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hB : max 0 B * C₀ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 3 / (n : ℝ) := by
    have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    rw [le_div_iff₀ hn_pos]
    nlinarith
  have h2 : (n : ℝ) ^ 3 / (n : ℝ) ≤ C₀ * (c ^ n / (n : ℝ)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hcube n hn1) hn_pos.le
  have h3 : C₀ * max 0 B ≤ C₀ * (c ^ n / (n : ℝ)) := by
    calc C₀ * max 0 B = max 0 B * C₀ := mul_comm _ _
      _ ≤ C₀ * (c ^ n / (n : ℝ)) := hB.trans (h1.trans h2)
  exact (le_max_right 0 B).trans (le_of_mul_le_mul_left h3 hC₀)

private lemma dimH_luczakForallSet_ge {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    ENNReal.ofReal (1 / (c + 1)) ≤ dimH (luczakForallSet a c) := by
  let s : ℕ → ℝ := fun n ↦ a ^ c ^ n
  have ha_pos : 0 < a := by linarith
  have hlog_a : 0 < Real.log a := Real.log_pos ha
  have hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n := fun n _ ↦ Real.one_le_rpow ha.le (by positivity)
  have hsub : twoScaleCFSet s ⊆ luczakForallSet a c := fun x ⟨hx, hxs⟩ ↦
    ⟨hx, fun n hn ↦ (hxs n hn).1⟩
  have hlog_s : ∀ k : ℕ, Real.log (s k) = c ^ k * Real.log a :=
    fun k ↦ Real.log_rpow ha_pos (c ^ k)
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) =
        Real.log a * ((c ^ (n + 1) - c) / (c - 1)) := by
    intro n
    simp_rw [hlog_s, ← Finset.sum_mul]
    have htele : (c - 1) * (∑ k ∈ Finset.Icc 1 n, c ^ k) = c ^ (n + 1) - c := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
          ring
    have hdiv : (∑ k ∈ Finset.Icc 1 n, c ^ k) = (c ^ (n + 1) - c) / (c - 1) :=
      (eq_div_iff_mul_eq (sub_ne_zero.mpr hc.ne')).mpr (by rw [mul_comm]; exact htele)
    rw [hdiv, mul_comm]
  have hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop := by
    have hlow : ∀ᶠ n : ℕ in atTop, Real.log a * (c ^ n / (n : ℝ)) ≤
        (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hterm : Real.log a * c ^ n ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (s k) := by
        rw [mul_comm, ← hlog_s n]
        exact Finset.single_le_sum (fun k _ ↦ Real.log_nonneg (hs1 k (by simp_all)))
          (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hterm (Nat.cast_nonneg n)
    exact tendsto_atTop_mono' atTop hlow
      ((tendsto_pow_div_nat_atTop hc).const_mul_atTop hlog_a)
  have hlim_ratio : Tendsto (fun n : ℕ ↦
      Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k)) atTop (𝓝 (c - 1)) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k) =
          (c - 1) / (1 - c / c ^ (n + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hlog_s (n + 1), hsum_eq n]
      have hcn : c ^ (n + 1) ≠ 0 := by positivity
      have hsub_ne : c ^ (n + 1) - c ≠ 0 := by
        have hlt : c < c ^ (n + 1) := lt_self_pow₀ hc (by omega)
        linarith
      field_simp [hlog_a.ne', sub_ne_zero.mpr hc.ne', hcn, hsub_ne]
    have hden_tend : Tendsto (fun n : ℕ ↦ 1 - c / c ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt hc).comp (tendsto_add_atTop_nat 1)))
    rw [sub_zero] at hden_tend
    have hdiv_tend : Tendsto (fun n : ℕ ↦ (c - 1) / (1 - c / c ^ (n + 1))) atTop
        (𝓝 ((c - 1) / 1)) :=
      tendsto_const_nhds.div hden_tend one_ne_zero
    rw [div_one] at hdiv_tend
    exact hdiv_tend.congr' (heq.mono fun _ h ↦ h.symm)
  have hlimsup : limsup (fun n : ℕ ↦ ENNReal.ofReal
      (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop =
      ENNReal.ofReal (c - 1) :=
    ((ENNReal.continuous_ofReal.tendsto (c - 1)).comp hlim_ratio).limsup_eq
  have hdim_ge := dimH_twoScaleCFSet_ge hs1 hsinf
  rw [hlimsup] at hdim_ge
  have heq_dim : ENNReal.ofReal (1 / (c + 1)) = (2 + ENNReal.ofReal (c - 1))⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by linarith),
      ← ENNReal.ofReal_inv_of_pos (by linarith), one_div]
    congr 1
    ring
  rw [heq_dim]
  exact hdim_ge.trans (dimH_mono hsub)

/-- **Łuczak Hausdorff dimension theorem (`∀`-growth set)**: for `a, c ∈ (1, ∞)`,
$$\dim_{\mathrm{H}} \{x \in (0, 1) \mid \forall n \ge 1,\; a_n(x) \ge a^{c^n}\}
  = \frac{1}{c + 1}.$$ -/
theorem dimH_luczakForallSet {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (luczakForallSet a c) = ENNReal.ofReal (1 / (c + 1)) :=
  le_antisymm
    ((dimH_mono (luczakForallSet_subset_luczakLimsupSet a c)).trans
      (dimH_luczakLimsupSet_le ha hc))
    (dimH_luczakForallSet_ge ha hc)

/-- **Łuczak Hausdorff dimension theorem (`limsup` set)**: for `a, c ∈ (1, ∞)`,
$$\dim_{\mathrm{H}} \{x \in (0, 1) \mid a_n(x) \ge a^{c^n} \text{ i.m. } n\}
  = \frac{1}{c + 1}.$$ -/
theorem dimH_luczakLimsupSet {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (luczakLimsupSet a c) = ENNReal.ofReal (1 / (c + 1)) :=
  le_antisymm
    (dimH_luczakLimsupSet_le ha hc)
    ((dimH_luczakForallSet_ge ha hc).trans
      (dimH_mono (luczakForallSet_subset_luczakLimsupSet a c)))

end LuczakDimension

section FastKhintchineDimension

private lemma ennreal_const_add_limsup (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    c + limsup f atTop = limsup (fun n ↦ c + f n) atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨_, hn₀⟩ := (eventually_lt_of_limsup_lt hb).exists
    have hcb : c ≤ b := le_self_add.trans hn₀.le
    have hbeq : b = c + (b - c) := (add_tsub_cancel_of_le hcb).symm
    have hlimsup_le : limsup f atTop ≤ b - c := limsup_le_of_le (by isBoundedDefault)
      ((eventually_lt_of_limsup_lt hb).mono fun n hn ↦ by
        have hn' : c + f n < c + (b - c) := hn.trans_eq hbeq
        exact ((ENNReal.add_lt_add_iff_left hc).mp hn').le)
    calc c + limsup f atTop ≤ c + (b - c) := by gcongr
      _ = b := add_tsub_cancel_of_le hcb
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hcb : c ≤ b := le_self_add.trans hb.le
    have hbeq : b = c + (b - c) := (add_tsub_cancel_of_le hcb).symm
    have hfb : limsup f atTop < b - c := (ENNReal.add_lt_add_iff_left hc).mp (hb.trans_eq hbeq)
    exact limsup_le_of_le (by isBoundedDefault)
      ((eventually_lt_of_limsup_lt hfb).mono fun n hn ↦
        (add_le_add_right hn.le c).trans_eq hbeq.symm)

private lemma dimH_fastKhintchineSet_le {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (fastKhintchineSet ψ) ≤
      (1 + limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop)⁻¹ := by
  let β : ℝ≥0∞ := limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop
  change dimH (fastKhintchineSet ψ) ≤ (1 + β)⁻¹
  have hhalf : dimH (fastKhintchineSet ψ) ≤ 1 / 2 := by
    refine dimH_le_half_of_subset_tendsto_div fun x ⟨hx, hxt⟩ ↦ ⟨hx, ?_⟩
    have hmul : Tendsto (fun n : ℕ ↦
        ((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n) * (ψ n / n))
        atTop atTop :=
      Tendsto.pos_mul_atTop zero_lt_one hxt hdiv
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [(hpos n hn).ne']
  refine le_of_forall_gt_imp_ge_of_dense fun t_enn ht_enn ↦ ?_
  rcases le_or_gt (1 / 2 : ℝ≥0∞) t_enn with ht_half | ht_half
  · exact hhalf.trans ht_half
  have ht_top : t_enn ≠ ⊤ := (ht_half.trans (by norm_num : (1 / 2 : ℝ≥0∞) < ⊤)).ne
  have ht_pos : 0 < t_enn := pos_of_gt ht_enn
  let t : ℝ := t_enn.toReal
  have ht0 : 0 < t := ENNReal.toReal_pos ht_pos.ne' ht_top
  have ht_lt_half : t < 1 / 2 := by
    have h1 := ENNReal.toReal_strict_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) ht_half
    simpa [t] using h1
  have ht_eq : t_enn = ENNReal.ofReal t := (ENNReal.ofReal_toReal ht_top).symm
  rw [ht_eq] at ht_enn ⊢
  have h2t : 2 * t ≤ 1 := by linarith
  have h2t_inv : 2 < t⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ ht0]
    linarith
  have hinv_lt : ENNReal.ofReal (t⁻¹ - 1) < β := by
    have h1 : (ENNReal.ofReal t)⁻¹ < 1 + β := ENNReal.inv_lt_iff_inv_lt.mp ht_enn
    have hadd : ENNReal.ofReal (1 + (t⁻¹ - 1)) < 1 + β := by
      rwa [show 1 + (t⁻¹ - 1) = t⁻¹ by ring, ENNReal.ofReal_inv_of_pos ht0]
    rw [ENNReal.ofReal_add zero_le_one (by linarith),
      show ENNReal.ofReal 1 = 1 by norm_num] at hadd
    exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp hadd
  obtain ⟨u, hu_gt, huβ⟩ : ∃ u : ℝ, t⁻¹ - 1 < u ∧ ENNReal.ofReal u < β := by
    by_cases htop : β = ⊤
    · exact ⟨t⁻¹, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos (pos_of_gt hinv_lt).ne' htop
      have hlt_real : t⁻¹ - 1 < β.toReal := by
        have h1 := hinv_lt
        rw [← ENNReal.ofReal_toReal htop] at h1
        exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp h1
      refine ⟨(t⁻¹ - 1 + β.toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mpr (by linarith)
  have hu1 : 1 < u := by linarith
  have htu1 : 1 < t * (u + 1) := by
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ ht0).mp (by linarith)
  let η : ℝ := t * (u + 1) - 1
  have hη : 0 < η := sub_pos.mpr htu1
  let ε : ℝ := min (1 / 4) (η / (2 * (t * (u - 1) + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_mul : ε * (t * (u - 1) + 1) ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (t * (u - 1) + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t * (u - 1) + 1)
    have h3 : (η / (2 * (t * (u - 1) + 1))) * (t * (u - 1) + 1) = η / 2 := by
      field_simp [show t * (u - 1) + 1 ≠ 0 by positivity]
    linarith
  let δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  have hgap_ineq : (1 + ε) + 2 * δ ≤ t * ((1 - ε) * u + (1 + ε)) := by
    have heq : t * ((1 - ε) * u + (1 + ε)) - (1 + ε) = η - ε * (t * (u - 1) + 1) := by
      dsimp only [η]
      ring
    dsimp only [δ]
    linarith
  have hcu_pos : 0 < (1 - ε) * u - (1 + ε) := by
    have h1 : 1 + ε < t * ((1 - ε) * u + (1 + ε)) := by linarith
    have h1ε : 0 ≤ 1 - ε := by linarith
    have h2 : t * ((1 - ε) * u + (1 + ε)) ≤ (1 / 2) * ((1 - ε) * u + (1 + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  let E : ℕ → Set ℝ := fun N ↦ {x ∈ Ioo (0 : ℝ) 1 |
    ∀ n : ℕ, N ≤ n →
      (1 - ε) * ψ n ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) ∧
      (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) ≤ (1 + ε) * ψ n}
  have hE_cov : fastKhintchineSet ψ ⊆ ⋃ N : ℕ, E N := by
    intro x ⟨hx, hxt⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxt ε hε_pos
    refine Set.mem_iUnion.mpr ⟨max N 1, hx, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hψ_pos : 0 < ψ n := hpos n hn1
    have hdist := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨(le_div_iff₀ hψ_pos).mp (by linarith), (div_le_iff₀ hψ_pos).mp (by linarith)⟩
  have hψ_tend : Tendsto ψ atTop atTop := by
    have hmul : Tendsto (fun n : ℕ ↦ (ψ n / n) * n) atTop atTop :=
      hdiv.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hfreq_u : ∃ᶠ n in atTop, u < ψ (n + 1) / ψ n := by
    have hfreq := frequently_lt_of_lt_limsup (h := huβ)
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hpos (n + 1) (by omega)) (hpos n hn1))).mp hn
  have hE_dim : ∀ N : ℕ, dimH (E N) ≤ ENNReal.ofReal t := by
    intro N
    have hlog_ratio : Tendsto (fun n : ℕ ↦
        Real.log (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ n / n)) / (ψ n / n))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦
          Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ n / n)) atTop atTop :=
        tendsto_const_nhds.add_atTop (hdiv.const_mul_atTop (by positivity))
      have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have hratio : Tendsto (fun n : ℕ ↦
          (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ n / n)) / (ψ n / n))
          atTop (𝓝 (2 * Real.exp 1 * (1 + ε))) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ n / n)) / (ψ n / n) =
              Real.exp 1 / (ψ n / n) + 2 * Real.exp 1 * (1 + ε) := by
          filter_upwards [hdiv.eventually_ne_atTop 0] with n hn
          rw [add_div, mul_div_cancel_right₀ _ hn]
        have hadd := ((tendsto_const_nhds (x := Real.exp 1)).div_atTop hdiv).add
          (tendsto_const_nhds (x := 2 * Real.exp 1 * (1 + ε)))
        rw [zero_add] at hadd
        exact hadd.congr' (heq.mono fun _ h ↦ h.symm)
      have hmul := (hlog.comp hlin).mul hratio
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hlin.eventually_gt_atTop 0] with n hn2
      dsimp only [Function.comp_def]
      exact div_mul_div_cancel₀ hn2.ne'
    have hgood : ∀ k : ℕ, ∃ n : ℕ, max (max (k + 1) N) 1 ≤ n ∧
        u < ψ (n + 1) / ψ n ∧ 1 ≤ ψ n ∧ δ ≤ ψ n / n ∧
        Real.log (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ n / n)) / (ψ n / n) ≤ δ := by
      intro k
      have hev : ∀ᶠ n : ℕ in atTop, max (max (k + 1) N) 1 ≤ n ∧
          1 ≤ ψ n ∧ δ ≤ ψ n / n ∧
          Real.log (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ n / n)) / (ψ n / n) ≤ δ :=
        (eventually_ge_atTop _).and
          ((hψ_tend.eventually_ge_atTop 1).and
            ((hdiv.eventually_ge_atTop δ).and
              (hlog_ratio.eventually_le_const hδ)))
      obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := (hfreq_u.and_eventually hev).exists
      exact ⟨n, hn2, hn1, hn3, hn4, hn5⟩
    choose nSeq hnSeq_ge hnSeq_u hnSeq_ψ hnSeq_div hnSeq_log using hgood
    let r : ℕ → ℝ≥0∞ :=
      fun k ↦ ENNReal.ofReal (Real.exp (-((1 - ε) * u - (1 + ε)) * ψ (nSeq k)))
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have hn_tend : Tendsto nSeq atTop atTop :=
        tendsto_atTop_mono
          (fun k ↦ (le_max_left _ _).trans ((le_max_left _ _).trans (hnSeq_ge k)))
          (tendsto_add_atTop_nat 1)
      have hexp_tend :
          Tendsto (fun k : ℕ ↦ -((1 - ε) * u - (1 + ε)) * ψ (nSeq k)) atTop atBot := by
        rw [tendsto_atTop_atBot]
        intro B
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((hψ_tend.comp hn_tend).eventually_ge_atTop (-B / ((1 - ε) * u - (1 + ε))))
        refine ⟨M, fun k hk ↦ ?_⟩
        have h1 : -B ≤ ((1 - ε) * u - (1 + ε)) * ψ (nSeq k) :=
          (div_le_iff₀' hcu_pos).mp (hM k hk)
        linarith
      simpa [r, ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hexp_tend)
    let I : ∀ k, Finset (Fin (nSeq k) → ℕ) := fun k ↦
      Nat.boundedProdTuples ⌊Real.exp ((1 + ε) * ψ (nSeq k))⌋₊ (nSeq k)
    let U : ∀ k, (Fin (nSeq k) → ℕ) → Set ℝ := fun k σ ↦
      cylinderTailUnion (extendTuple σ) (nSeq k)
        ⌈Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k))⌉₊
    refine dimH_le_of_finset_cover ht0 hr_tend I U ?_ ?_ ?_
    · intro k σ hσ
      have hσ_mem := (Nat.mem_boundedProdTuples_floor_iff (by positivity)).mp hσ
      have ha_pos : ∀ j, 1 ≤ j → j ≤ nSeq k → 1 ≤ extendTuple σ j :=
        fun j _ _ ↦ extendTuple_pos hσ_mem.1 j
      have hcut1 : 1 ≤ ⌈Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k))⌉₊ :=
        Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
      refine (ediam_cylinderTailUnion_le ha_pos hcut1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hq : (1 : ℝ) ≤ cfDenSeq (extendTuple σ) (nSeq k) :=
        Nat.one_le_cast.mpr (cfDenSeq_pos ha_pos)
      have hq2 : (1 : ℝ) ≤ (cfDenSeq (extendTuple σ) (nSeq k) : ℝ) ^ 2 := one_le_pow₀ hq
      have hceil : Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k)) ≤
          (⌈Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k))⌉₊ : ℝ) := Nat.le_ceil _
      have hexp_inv : (Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k)))⁻¹ =
          Real.exp (-((1 - ε) * u - (1 + ε)) * ψ (nSeq k)) := by
        rw [← Real.exp_neg]
        ring_nf
      rw [← hexp_inv, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by nlinarith)
    · intro k x ⟨hx, hxs⟩
      have hnN : N ≤ nSeq k := (le_max_right _ _).trans ((le_max_left _ _).trans (hnSeq_ge k))
      have hirr : Irrational x := by
        by_contra hrat
        obtain ⟨C, hC⟩ := sum_log_cfDigit_eventually_const_of_not_irrational hx hrat
        obtain ⟨m, hm1, hm2, hm3⟩ := (hC.and ((eventually_ge_atTop N).and
          (hψ_tend.eventually_gt_atTop (C / (1 - ε))))).exists
        have hlow := (hxs m hm2).1
        have hlt : C < (1 - ε) * ψ m := (div_lt_iff₀' (by linarith)).mp hm3
        linarith
      have ha1 : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
        (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
      let σ : Fin (nSeq k) → ℕ := fun i ↦ cfDigit x (i.val + 1)
      have hσ_mem : σ ∈ I k := by
        rw [Nat.mem_boundedProdTuples_floor_iff (by positivity)]
        refine ⟨fun i ↦ ha1 (i.val + 1) (by omega), ?_⟩
        have hprod_eq : (∏ i : Fin (nSeq k), (σ i : ℝ)) =
            Real.exp (∑ j ∈ Finset.Icc 1 (nSeq k), Real.log (cfDigit x j)) := by
          rw [prefixProd_eq_tuple]
          dsimp only [prefixProd]
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun j hj ↦
            (Real.exp_log (Nat.cast_pos.mpr (ha1 j (Finset.mem_Icc.mp hj).1))).symm
        rw [hprod_eq]
        exact Real.exp_le_exp.mpr (hxs (nSeq k) hnN).2
      have hceil : ⌈Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k))⌉₊ ≤
          cfDigit x (nSeq k + 1) := by
        refine Nat.ceil_le.mpr ?_
        have hlog_d : ((1 - ε) * u - (1 + ε)) * ψ (nSeq k) ≤
            Real.log (cfDigit x (nSeq k + 1)) := by
          have hsum_split : (∑ j ∈ Finset.Icc 1 (nSeq k + 1), Real.log (cfDigit x j)) =
              (∑ j ∈ Finset.Icc 1 (nSeq k), Real.log (cfDigit x j)) +
                Real.log (cfDigit x (nSeq k + 1)) :=
            Finset.sum_Icc_succ_top (by omega) _
          have h1 := (hxs (nSeq k + 1) (by omega)).1
          have h2 := (hxs (nSeq k) hnN).2
          have hψ_pos : 0 < ψ (nSeq k) := by linarith [hnSeq_ψ k]
          have h3 : u * ψ (nSeq k) ≤ ψ (nSeq k + 1) := (lt_div_iff₀ hψ_pos).mp (hnSeq_u k) |>.le
          nlinarith
        have hd_pos : (0 : ℝ) < cfDigit x (nSeq k + 1) :=
          Nat.cast_pos.mpr (ha1 (nSeq k + 1) (by omega))
        calc Real.exp (((1 - ε) * u - (1 + ε)) * ψ (nSeq k))
            ≤ Real.exp (Real.log (cfDigit x (nSeq k + 1))) := Real.exp_le_exp.mpr hlog_d
          _ = (cfDigit x (nSeq k + 1) : ℝ) := Real.exp_log hd_pos
      exact Set.mem_iUnion₂.mpr ⟨σ, hσ_mem,
        mem_cylinderTailUnion_of_irrational hx hirr (ha1 (nSeq k + 1) (by omega)) hceil⟩
    · intro k
      let m : ℕ := nSeq k
      have hm1 : 1 ≤ m := (le_max_right _ _).trans (hnSeq_ge k)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hψm : 1 ≤ ψ m := hnSeq_ψ k
      let M₀ : ℝ := Real.exp ((1 + ε) * ψ m)
      have hM₀_gt1 : 1 < M₀ := Real.one_lt_exp_iff.mpr (by positivity)
      let A : ℝ := Real.exp (-((1 - ε) * u - (1 + ε)) * ψ m)
      have hA_nonneg : 0 ≤ A := (Real.exp_pos _).le
      have hrank := rankin_tailUnion_sum (A := A) (α := 2) hm1 hM₀_gt1 hA_nonneg ht0 h2t
        (fun _ ↦ ⌈Real.exp (((1 - ε) * u - (1 + ε)) * ψ m)⌉₊)
        (fun _ _ _ ↦ Nat.one_le_ceil_iff.mpr (Real.exp_pos _))
        fun σ hσ _ ↦ by
          have hP_pos : 0 < ∏ i : Fin m, (σ i : ℝ) :=
            Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hσ i)
          have hceil : Real.exp (((1 - ε) * u - (1 + ε)) * ψ m) ≤
              (⌈Real.exp (((1 - ε) * u - (1 + ε)) * ψ m)⌉₊ : ℝ) := Nat.le_ceil _
          have hA_inv : (Real.exp (((1 - ε) * u - (1 + ε)) * ψ m))⁻¹ = A := by
            dsimp only [A]; rw [← Real.exp_neg]; ring_nf
          rw [Real.rpow_neg hP_pos.le, Real.rpow_two, ← hA_inv, ← mul_inv, one_div]
          refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hceil (by positivity))
      refine hrank.trans (ENNReal.ofReal_le_one.mpr ?_)
      have hlogM₀ : Real.log M₀ = (1 + ε) * ψ m := Real.log_exp _
      have hA_eq : A ^ t = Real.exp (-t * ((1 - ε) * u - (1 + ε)) * ψ m) := by
        dsimp only [A]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
      have hM_eq : M₀ ^ (1 - 2 * t) = Real.exp ((1 - 2 * t) * (1 + ε) * ψ m) := by
        dsimp only [M₀]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
      have hB_pos : 0 < Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ m / m) := by positivity
      have hB_eq : (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m =
          Real.exp ((m : ℝ) *
            Real.log (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ m / m))) := by
        rw [show Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m =
            Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ m / m) by rw [hlogM₀]; ring,
          ← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm]
      rw [hA_eq, hM_eq, hB_eq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      have h1 : -t * ((1 - ε) * u - (1 + ε)) * ψ m + (1 - 2 * t) * (1 + ε) * ψ m ≤
          -2 * δ * ψ m := by
        have hdiff : -t * ((1 - ε) * u - (1 + ε)) + (1 - 2 * t) * (1 + ε) =
            (1 + ε) - t * ((1 - ε) * u + (1 + ε)) := by ring
        nlinarith
      have h2 : (m : ℝ) * Real.log (Real.exp 1 + 2 * Real.exp 1 * (1 + ε) * (ψ m / m)) ≤
          δ * ψ m := by
        have hdiv_pos : 0 < ψ m / m := div_pos (by linarith) hm_pos
        have hlog_mul := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hdiv_pos).mp (hnSeq_log k)) hm_pos.le
        have hrhs : (m : ℝ) * (δ * (ψ m / m)) = δ * ψ m := by field_simp [hm_pos.ne']
        linarith
      nlinarith
  calc dimH (fastKhintchineSet ψ)
      ≤ dimH (⋃ N : ℕ, E N) := dimH_mono hE_cov
    _ = ⨆ N : ℕ, dimH (E N) := dimH_iUnion E
    _ ≤ ENNReal.ofReal t := iSup_le hE_dim

private lemma dimH_fastKhintchineSet_ge {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ψ m ≤ ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (1 + limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop)⁻¹ ≤
      dimH (fastKhintchineSet ψ) := by
  let β : ℝ≥0∞ := limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop
  change (1 + β)⁻¹ ≤ dimH (fastKhintchineSet ψ)
  by_cases htop : β = ⊤
  · rw [htop, add_top, ENNReal.inv_top]
    exact bot_le
  let s : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else if n = 1 then Real.exp (ψ 1) else Real.exp (ψ n - ψ (n - 1))
  have hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [s, Real.one_le_exp (hpos 1 le_rfl).le]
    · have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp only [s, hn0, ↓reduceIte, hn1]
      exact Real.one_le_exp (sub_nonneg.mpr (hmono (n - 1) n (by omega) (by omega)))
  have hsum_s : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) = ψ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        rcases eq_or_lt_of_le hn with h1 | hn2
        · have hn0 : n = 0 := by omega
          subst hn0
          simp [s]
        · have hn1 : 1 ≤ n := by omega
          rw [Finset.sum_Icc_succ_top (by omega), ih hn1]
          have hn0' : n ≠ 0 := by omega
          simp [s, hn0']
  have hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hsum_s n hn]
  have hsub : twoScaleCFSet s ⊆ fastKhintchineSet ψ := by
    intro x ⟨hx, hxs⟩
    refine ⟨hx, ?_⟩
    have hlow : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hψ_pos : 0 < ψ n := hpos n hn
      have hsum_le : ψ n ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) := by
        rw [← hsum_s n hn]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact Real.log_le_log (by linarith [hs1 k hk1]) (hxs k hk1).1
      exact (one_le_div hψ_pos).mpr hsum_le
    have hhigh : ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n ≤ 1 + Real.log 2 / (ψ n / n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hψ_pos : 0 < ψ n := hpos n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum_le : (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) ≤ n * Real.log 2 + ψ n := by
        calc (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k))
            ≤ ∑ k ∈ Finset.Icc 1 n, (Real.log 2 + Real.log (s k)) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hsk : 0 < s k := by linarith [hs1 k hk1]
                calc Real.log (cfDigit x k)
                    ≤ Real.log (2 * s k) :=
                        Real.log_le_log (by linarith [(hxs k hk1).1]) (hxs k hk1).2
                  _ = Real.log 2 + Real.log (s k) := Real.log_mul (by norm_num) hsk.ne'
          _ = n * Real.log 2 + ψ n := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                  show n + 1 - 1 = n by omega, nsmul_eq_mul, hsum_s n hn]
      rw [div_le_iff₀ hψ_pos]
      have hdiv_eq : (1 + Real.log 2 / (ψ n / n)) * ψ n = n * Real.log 2 + ψ n := by
        field_simp [hψ_pos.ne', hn_pos.ne']
        ring
      linarith
    have htop_tend : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / (ψ n / n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop hdiv)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_tend hlow hhigh
  have hlimsup_eq : 2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
      (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop = 1 + β := by
    have hcongr : limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop =
        limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n - 1)) atTop := by
      refine limsup_congr ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hsum_s n hn]
      have hn0 : n ≠ 0 := by omega
      simp only [s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_eq_right, hn0, Nat.add_sub_cancel, Real.log_exp]
      rw [sub_div, div_self (hpos n hn).ne']
    have hadd1 : 1 + limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n - 1)) atTop = β := by
      rw [ennreal_const_add_limsup 1 ENNReal.one_ne_top]
      refine limsup_congr ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hle : 1 ≤ ψ (n + 1) / ψ n :=
        (one_le_div (hpos n hn)).mpr (hmono n (n + 1) hn (by omega))
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
        ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hle)]
      congr 1
      ring
    rw [hcongr, show (2 : ℝ≥0∞) = 1 + 1 by norm_num, add_assoc, hadd1]
  have hdim_ge := dimH_twoScaleCFSet_ge hs1 hsinf
  rw [hlimsup_eq] at hdim_ge
  exact hdim_ge.trans (dimH_mono hsub)

/-- **Fan–Liao–Wang–Wu fast Khintchine Hausdorff dimension theorem**: for any non-decreasing
sequence `ψ : ℕ → ℝ` (`n ≥ 1`) with `0 < ψ n` and `ψ n / n → ∞`,
$$\dim_{\mathrm{H}} \left\{x \in (0, 1) \;\middle|\;
  \lim_{n \to \infty} \frac{\sum_{k=1}^n \log a_k(x)}{\psi(n)} = 1\right\}
  = \left(1 + \limsup_{n \to \infty} \frac{\psi(n + 1)}{\psi(n)}\right)^{-1}.$$ -/
theorem dimH_fastKhintchineSet {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ψ m ≤ ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (fastKhintchineSet ψ) =
      (1 + limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop)⁻¹ :=
  le_antisymm (dimH_fastKhintchineSet_le hpos hdiv) (dimH_fastKhintchineSet_ge hpos hmono hdiv)

end FastKhintchineDimension

end GenContFract
