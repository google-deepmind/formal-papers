module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Divisors

/-!
# Iterated Divisor Bounds, Dirichlet Polynomial Powers, and Real-Part Taylor Shift

This module provides the elementary arithmetic and Dirichlet-polynomial tools used in the proof of
Huxley's zero-density estimate (`N(σ, T) ≪ T^{(12/5)(1 - σ)} (log T)^B`, with no `T^ε` loss):

1. **Iterated divisor function (`iterDivCount`)**: submultiplicativity `d_r(a * b) ≤ d_r(a) d_r(b)`,
   product bound `d_r(n) * d_s(n) ≤ d_{r*s}(n)`, and partial-sum bound
   `∑_{m=1}^M d_r(m) ≤ M * (1 + log M)^{r - 1}`.
2. **Dirichlet polynomial powers (`dirichletPow`)**: exact expansion of `k`-th powers
   and `L²`-norm bound `∑_{M < m ≤ 2M} ‖dirichletPow f k m‖^2 ≤ 2 M (1 + log(2M))^{4 k^2 - 1}`.
3. **Taylor removal of `β_r`-dependence (`card_large_values_shift_le`)**: eliminates the variation
   in `Re ρ ∈ [σ, σ + 1]` at only a constant-factor cost, compatible with both the Dirichlet
   mean-value theorem and Huxley's large-values estimate.
-/

@[expose] public section

open Complex Real Filter Finset
open scoped Topology

namespace RiemannZeta

/-! ### Iterated Divisor Function -/

/-- The `r`-fold divisor function `d_r(n)`: `d_0(n) = 1_{n = 1}` and
`d_{r + 1}(n) = ∑_{d ∣ n} d_r(d)`. -/
def iterDivCount : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | r + 1, n => ∑ d ∈ n.divisors, iterDivCount r d

/-- The `r`-fold divisor function vanishes at `0` for every `r`. -/
@[simp]
theorem iterDivCount_zero_right (r : ℕ) : iterDivCount r 0 = 0 := by
  cases r with
  | zero => simp [iterDivCount]
  | succ r => simp [iterDivCount]

/-- The `1`-fold divisor function equals `1` on positive integers and `0` at `0`. -/
theorem iterDivCount_one (n : ℕ) : iterDivCount 1 n = if n = 0 then 0 else 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [iterDivCount]
  · simp only [iterDivCount, hn, ↓reduceIte]
    have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
    rw [Finset.sum_ite_eq' n.divisors 1 (fun _ ↦ (1 : ℕ)), ite_eq_left_iff]
    exact fun h ↦ absurd h1 h

/-- Dirichlet convolution identity `d_{r + s}(n) = ∑_{d ∣ n} d_r(d) * d_s(n / d)`. -/
theorem iterDivCount_add (r s n : ℕ) :
    iterDivCount (r + s) n = ∑ d ∈ n.divisors, iterDivCount r d * iterDivCount s (n / d) := by
  induction s generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [add_zero, iterDivCount, mul_ite, mul_one, mul_zero]
      have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
      rw [Finset.sum_eq_single n]
      · simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
      · intro d hd hdn
        have hne : n / d ≠ 1 := by
          intro hdiv
          obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
          rw [hdiv, mul_one] at hmul
          exact hdn hmul
        simp [hne]
      · intro h; exact absurd hmem h
  | succ s ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [← add_assoc, iterDivCount]
      calc ∑ d ∈ n.divisors, iterDivCount (r + s) d
          = ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, iterDivCount r e * iterDivCount s (d / e) :=
            Finset.sum_congr rfl fun d _ ↦ ih d
        _ = ∑ p ∈ n.divisors.sigma (fun d ↦ d.divisors),
            iterDivCount r p.2 * iterDivCount s (p.1 / p.2) := by
            rw [Finset.sum_sigma]
        _ = ∑ q ∈ n.divisors.sigma (fun e ↦ (n / e).divisors),
            iterDivCount r q.1 * iterDivCount s q.2 := by
          refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1 / p.2⟩) (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
            obtain ⟨⟨hdn, _⟩, ⟨hed, hd0⟩⟩ := hp
            have he0 : p.2 ≠ 0 := fun h ↦ by rw [h, zero_dvd_iff] at hed; exact hd0 hed
            have hed_mul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hed
            refine ⟨⟨dvd_trans hed hdn, hn⟩, ⟨?_, Nat.div_ne_zero_iff.mpr
              ⟨he0, Nat.le_of_dvd hpos (dvd_trans hed hdn)⟩⟩⟩
            have hne_mul : p.2 * (n / p.2) = n := Nat.mul_div_cancel' (dvd_trans hed hdn)
            exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he0)).mp
              (by rw [hed_mul, hne_mul]; exact hdn)
          · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
            have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
            have hdiv : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by
              have h' := congrArg Sigma.snd h
              simpa [h2] using h'
            have hm1 : p₁.2 * (p₁.1 / p₁.2) = p₁.1 := Nat.mul_div_cancel' hp₁.2.1
            have hm2 : p₂.2 * (p₂.1 / p₂.2) = p₂.1 := Nat.mul_div_cancel' hp₂.2.1
            have h1 : p₁.1 = p₂.1 := by rw [← hm1, ← hm2, hdiv, h2]
            cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h1 h2 ⊢
            exact ⟨h1, by simp [h2]⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hq
            obtain ⟨⟨hen, _⟩, ⟨hqdiv, _⟩⟩ := hq
            have he0 : q.1 ≠ 0 := fun h ↦ by rw [h, zero_dvd_iff] at hen; exact hn hen
            have hepos : 0 < q.1 := Nat.pos_of_ne_zero he0
            have hq0 : q.2 ≠ 0 := fun h ↦ by
              rw [h, zero_dvd_iff] at hqdiv
              have := Nat.mul_div_cancel' hen
              rw [hqdiv, mul_zero] at this
              exact hn this.symm
            refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors]
              have hdn : q.1 * q.2 ∣ n := by
                have := Nat.mul_dvd_mul_left q.1 hqdiv
                rwa [Nat.mul_div_cancel' hen] at this
              exact ⟨⟨hdn, hn⟩, ⟨dvd_mul_right _ _, mul_ne_zero he0 hq0⟩⟩
            · simp [Nat.mul_div_cancel_left _ hepos]
        _ = ∑ e ∈ n.divisors, ∑ q ∈ (n / e).divisors, iterDivCount r e * iterDivCount s q :=
            Finset.sum_sigma _ _ _
        _ = ∑ e ∈ n.divisors, iterDivCount r e * iterDivCount (s + 1) (n / e) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [iterDivCount, Finset.mul_sum]

/-- Submultiplicativity of the `r`-fold divisor function: `d_r(a * b) ≤ d_r(a) * d_r(b)`. -/
theorem iterDivCount_mul_le (r a b : ℕ) :
    iterDivCount r (a * b) ≤ iterDivCount r a * iterDivCount r b := by
  induction r generalizing a b with
  | zero =>
    simp only [iterDivCount]
    by_cases h : a * b = 1
    · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp h; simp
    · simp [h]
  | succ r ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [iterDivCount]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    set φ : ℕ → ℕ × ℕ := fun d ↦ (Nat.gcd d a, d / Nat.gcd d a)
    have hmaps : ∀ d ∈ (a * b).divisors, φ d ∈ a.divisors ×ˢ b.divisors := by
      intro d hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      set g := Nat.gcd d a
      have hg_a : g ∣ a := Nat.gcd_dvd_right d a
      have hg_d : g ∣ d := Nat.gcd_dvd_left d a
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
      have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul_dvd : g * (d / g) ∣ g * ((a / g) * b) := by
        rw [Nat.mul_div_cancel' hg_d, ← mul_assoc, Nat.mul_div_cancel' hg_a]
        exact hdvd
      have hd_dvd_ab : d / g ∣ (a / g) * b :=
        (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
      have hd_dvd_b : d / g ∣ b := hcop.dvd_of_dvd_mul_left hd_dvd_ab
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg_a, ha⟩,
        Nat.mem_divisors.mpr ⟨hd_dvd_b, hb⟩⟩
    have hinj : Set.InjOn φ ((a * b).divisors : Set ℕ) := by
      intro d₁ _ d₂ _ hEq
      have h1 : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst hEq
      have h2 : d₁ / Nat.gcd d₁ a = d₂ / Nat.gcd d₂ a := congrArg Prod.snd hEq
      have hm1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)
      have hm2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
      rw [← hm1, ← hm2, h2, h1]
    calc ∑ d ∈ (a * b).divisors, iterDivCount r d
        ≤ ∑ d ∈ (a * b).divisors, iterDivCount r (φ d).1 * iterDivCount r (φ d).2 := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hm : (φ d).1 * (φ d).2 = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
          conv_lhs => rw [← hm]
          exact ih (φ d).1 (φ d).2
      _ = ∑ p ∈ (a * b).divisors.image φ, iterDivCount r p.1 * iterDivCount r p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ ↦ iterDivCount r p.1 * iterDivCount r p.2)
            (fun x hx y hy h ↦ hinj hx hy h)).symm
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, iterDivCount r p.1 * iterDivCount r p.2 :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)

/-- Pointwise product bound `d_r(n) * d_s(n) ≤ d_{r * s}(n)`, which eliminates `n^ε` from
`L²`-norms of divisor-bounded Dirichlet polynomials. -/
theorem iterDivCount_mul_iterDivCount_le (r s n : ℕ) :
    iterDivCount r n * iterDivCount s n ≤ iterDivCount (r * s) n := by
  induction r generalizing n with
  | zero =>
    simp only [zero_mul, iterDivCount]
    split_ifs with h
    · subst h; rw [one_mul]; induction s with
      | zero => simp [iterDivCount]
      | succ s ih => simpa [iterDivCount] using ih
    · simp
  | succ r ih =>
    rw [iterDivCount, Finset.sum_mul, add_mul, one_mul, iterDivCount_add]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    calc iterDivCount r d * iterDivCount s n
        ≤ iterDivCount r d * (iterDivCount s d * iterDivCount s (n / d)) := by
          gcongr
          conv_lhs => rw [← hmul]
          exact iterDivCount_mul_le s d (n / d)
      _ = (iterDivCount r d * iterDivCount s d) * iterDivCount s (n / d) := by ring
      _ ≤ iterDivCount (r * s) d * iterDivCount s (n / d) := by gcongr; exact ih d

/-- Elementary harmonic sum bound `∑_{k=1}^N 1 / k ≤ 1 + log N`. -/
theorem harmonic_sum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hih := ih hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [inv_div] at h1
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Partial sum bound `∑_{m=1}^M d_r(m) ≤ M * (1 + log M)^{r - 1}` for all `r ≥ 1`, `M ≥ 1`. -/
theorem sum_iterDivCount_le (r : ℕ) (hr : 1 ≤ r) (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (iterDivCount r m : ℝ) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (r - 1) := by
  induction r generalizing M with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      have hcongr : ∑ m ∈ Finset.Icc 1 M, (iterDivCount 1 m : ℝ) =
          ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          have hm0 : m ≠ 0 := by omega
          simp [iterDivCount_one, hm0]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : M + 1 - 1 = M := by omega
      rw [this]
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      have hswap : ∑ m ∈ Finset.Icc 1 M, (iterDivCount (r + 1) m : ℝ) =
          ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 (M / q), (iterDivCount r d : ℝ) := by
        have hnat : ∑ m ∈ Finset.Icc 1 M, iterDivCount (r + 1) m =
            ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 (M / q), iterDivCount r d := by
          calc ∑ m ∈ Finset.Icc 1 M, iterDivCount (r + 1) m
              = ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors, iterDivCount r d :=
                Finset.sum_congr rfl fun _ _ ↦ rfl
            _ = ∑ p ∈ (Finset.Icc 1 M).sigma (fun m ↦ m.divisors), iterDivCount r p.2 := by
                rw [Finset.sum_sigma]
            _ = ∑ p ∈ (Finset.Icc 1 M).sigma (fun q ↦ Finset.Icc 1 (M / q)),
                iterDivCount r p.2 := by
              refine Finset.sum_nbij (fun p ↦ ⟨p.1 / p.2, p.2⟩) (fun p hp ↦ ?_)
                (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
              · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
                obtain ⟨⟨hm1, hmM⟩, ⟨hdvd, hm0⟩⟩ := hp
                have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
                have hq_pos : 0 < p.1 / p.2 :=
                  Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
                have hq_le : p.1 / p.2 ≤ M := (Nat.div_le_self _ _).trans hmM
                have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hdvd
                refine ⟨⟨hq_pos, hq_le⟩, ⟨hd_pos, (Nat.le_div_iff_mul_le hq_pos).mpr ?_⟩⟩
                linarith
              · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
                  Nat.mem_divisors] at hp₁ hp₂
                have h1 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.fst h
                have h2 : p₁.2 = p₂.2 := by
                  have h' := congrArg Sigma.snd h
                  simpa [h1] using h'
                have hm1 := Nat.mul_div_cancel' hp₁.2.1
                have hm2 := Nat.mul_div_cancel' hp₂.2.1
                have hfst : p₁.1 = p₂.1 := by rw [← hm1, ← hm2, h1, h2]
                cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at hfst h2 ⊢
                exact ⟨hfst, by simp [h2]⟩
              · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
                obtain ⟨⟨hq1, _⟩, ⟨hd1, hdle⟩⟩ := hp
                refine ⟨⟨p.1 * p.2, p.2⟩, ?_, ?_⟩
                · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
                  have hmul_le : p.1 * p.2 ≤ M := by
                    have h := (Nat.le_div_iff_mul_le (by omega : 0 < p.1)).mp hdle
                    linarith [mul_comm p.1 p.2]
                  have hmul_pos : 1 ≤ p.1 * p.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
                  exact ⟨⟨hmul_pos, hmul_le⟩, ⟨dvd_mul_left _ _, by omega⟩⟩
                · simp [Nat.mul_div_cancel _ (by omega : 0 < p.2)]
            _ = ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 (M / q), iterDivCount r d :=
                Finset.sum_sigma _ _ _
        exact_mod_cast hnat
      rw [hswap]
      have hinner : ∀ q ∈ Finset.Icc 1 M,
          ∑ d ∈ Finset.Icc 1 (M / q), (iterDivCount r d : ℝ) ≤
            ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) ^ (r - 1) := by
        intro q hq
        rw [Finset.mem_Icc] at hq
        rcases Nat.eq_zero_or_pos (M / q) with hzero | hKpos
        · rw [hzero]
          have : Finset.Icc 1 0 = ∅ := by ext x; simp
          rw [this, Finset.sum_empty]
          positivity
        · have hbd := ih hr_pos (M / q) hKpos
          have hK_le_div : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := Nat.cast_div_le
          have hK_le_M : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast Nat.div_le_self M q
          have hlog_le : Real.log ((M / q : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hKpos) hK_le_M
          have hlogK_nn : 0 ≤ Real.log ((M / q : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hKpos)
          calc ∑ d ∈ Finset.Icc 1 (M / q), (iterDivCount r d : ℝ)
              ≤ ((M / q : ℕ) : ℝ) * (1 + Real.log ((M / q : ℕ) : ℝ)) ^ (r - 1) := hbd
            _ ≤ ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) ^ (r - 1) := by gcongr
      calc ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 (M / q), (iterDivCount r d : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 M,
              ((M : ℝ) / (q : ℝ)) * (1 + Real.log (M : ℝ)) ^ (r - 1) :=
            Finset.sum_le_sum hinner
        _ = (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (r - 1) *
              ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (r - 1) * (1 + Real.log (M : ℝ)) := by
            gcongr; exact harmonic_sum_le_one_add_log M hM
        _ = (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (r + 1 - 1) := by
            rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr_pos]

/-! ### Dirichlet Polynomial Powers and Divisor `L²` Bounds -/

/-- Dirichlet convolution of two `ℂ`-valued arithmetic sequences. -/
def dirichletConv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- `k`-fold Dirichlet convolution power of a `ℂ`-valued arithmetic sequence `f`. -/
def dirichletPow (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => dirichletConv (dirichletPow f k) f n

/-- For `1 ≤ n`, the first Dirichlet convolution power of `f` agrees with `f`. -/
theorem dirichletPow_one {f : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n) :
    dirichletPow f 1 n = f n := by
  simp only [dirichletPow, dirichletConv, ite_mul, one_mul, zero_mul]
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  rw [Finset.sum_ite_eq' n.divisors 1 (fun d ↦ f (n / d))]
  simp [h1]

/-- Support of `dirichletPow f k` when `f` is supported on `Ioc N (2 * N)`. -/
theorem dirichletPow_eq_zero_of_not_mem {f : ℕ → ℂ} {N : ℕ}
    (hf : ∀ n, n ∉ Finset.Ioc N (2 * N) → f n = 0) {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : n ∉ Finset.Ioc (N ^ k) ((2 * N) ^ k)) :
    dirichletPow f k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [dirichletPow, dirichletConv]
      · rw [dirichletPow_one hn_pos]
        exact hf n (by simpa using hn)
    · simp only [dirichletPow, dirichletConv]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
      by_cases hd_mem : d ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k)
      · by_cases hq_mem : n / d ∈ Finset.Ioc N (2 * N)
        · exfalso
          apply hn
          rw [Finset.mem_Ioc] at hd_mem hq_mem ⊢
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
          rw [← hmul, pow_succ, pow_succ]
          exact ⟨Nat.mul_lt_mul_of_lt_of_lt hd_mem.1 hq_mem.1,
            Nat.mul_le_mul hd_mem.2 hq_mem.2⟩
        · rw [hf (n / d) hq_mem, mul_zero]
      · rw [ih hk_pos hd_mem, zero_mul]

/-- Power of a dyadic Dirichlet polynomial as a Dirichlet polynomial with coefficients
`dirichletPow f k` supported on `(N^k, (2 * N)^k]`. -/
theorem dirichletPow_eval {f : ℕ → ℂ} {N : ℕ}
    (hf : ∀ n, n ∉ Finset.Ioc N (2 * N) → f n = 0) {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    (∑ n ∈ Finset.Ioc N (2 * N), f n * (n : ℂ) ^ (-s)) ^ k =
      ∑ m ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k), dirichletPow f k m * (m : ℂ) ^ (-s) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_add, pow_one]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ioc] at hn
      rw [dirichletPow_one (by omega)]
    · rw [pow_succ, ih hk_pos, Finset.sum_mul_sum, ← Finset.sum_product']
      have hterm_eq : ∀ p : ℕ × ℕ, p ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k) ×ˢ Finset.Ioc N (2 * N) →
          dirichletPow f k p.1 * (p.1 : ℂ) ^ (-s) * (f p.2 * (p.2 : ℂ) ^ (-s)) =
            dirichletPow f k p.1 * f p.2 * (((p.1 * p.2 : ℕ) : ℂ) ^ (-s)) := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
        have hmul := Complex.ofReal_mul_cpow (Nat.cast_nonneg p.1) ((p.2 : ℝ) : ℂ) (-s)
        push_cast at hmul
        rw [Nat.cast_mul, hmul]
        ring
      rw [Finset.sum_congr rfl hterm_eq]
      symm
      calc ∑ m ∈ Finset.Ioc (N ^ (k + 1)) ((2 * N) ^ (k + 1)),
              dirichletPow f (k + 1) m * (m : ℂ) ^ (-s)
          = ∑ m ∈ Finset.Ioc (N ^ (k + 1)) ((2 * N) ^ (k + 1)),
              ∑ d ∈ m.divisors, dirichletPow f k d * f (m / d) * (m : ℂ) ^ (-s) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [dirichletPow, dirichletConv, Finset.sum_mul]
        _ = ∑ p ∈ (Finset.Ioc (N ^ (k + 1)) ((2 * N) ^ (k + 1))).sigma (fun m ↦ m.divisors),
              dirichletPow f k p.2 * f (p.1 / p.2) * (p.1 : ℂ) ^ (-s) := by
            rw [Finset.sum_sigma]
        _ = ∑ p ∈ ((Finset.Ioc (N ^ (k + 1)) ((2 * N) ^ (k + 1))).sigma (fun m ↦ m.divisors)).filter
              (fun p ↦ p.2 ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k) ∧
                p.1 / p.2 ∈ Finset.Ioc N (2 * N)),
              dirichletPow f k p.2 * f (p.1 / p.2) * (p.1 : ℂ) ^ (-s) := by
            symm
            refine Finset.sum_filter_of_ne fun p _ hne ↦ ?_
            constructor
            · by_contra hnot
              exact hne (by rw [dirichletPow_eq_zero_of_not_mem hf hk_pos hnot,
                zero_mul, zero_mul])
            · by_contra hnot
              exact hne (by rw [hf _ hnot, mul_zero, zero_mul])
        _ = ∑ q ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k) ×ˢ Finset.Ioc N (2 * N),
              dirichletPow f k q.1 * f q.2 * (((q.1 * q.2 : ℕ) : ℂ) ^ (-s)) := by
            refine Finset.sum_nbij (fun p ↦ (p.2, p.1 / p.2)) (fun p hp ↦ ?_)
              (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
            · simp only [Finset.mem_filter] at hp
              exact Finset.mem_product.mpr hp.2
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                Nat.mem_divisors] at hp₁ hp₂
              have h1 : p₁.2 = p₂.2 := congrArg Prod.fst h
              have h2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd h
              have hm1 := Nat.mul_div_cancel' hp₁.1.2.1
              have hm2 := Nat.mul_div_cancel' hp₂.1.2.1
              have hfst : p₁.1 = p₂.1 := by rw [← hm1, ← hm2, h2, h1]
              cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at hfst h1 ⊢
              exact ⟨hfst, by simp [h1]⟩
            · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ioc] at hq
              have hq1_pos : 0 < q.1 := lt_of_le_of_lt (Nat.zero_le _) hq.1.1
              have hq2_pos : 0 < q.2 := lt_of_le_of_lt (Nat.zero_le _) hq.2.1
              refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ioc,
                  Nat.mem_divisors, Nat.mul_div_cancel_left _ hq1_pos]
                refine ⟨⟨⟨?_, ?_⟩, ⟨dvd_mul_right _ _, (Nat.mul_pos hq1_pos hq2_pos).ne'⟩⟩,
                  hq.1, hq.2⟩
                · rw [pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt hq.1.1 hq.2.1
                · rw [pow_succ]; exact Nat.mul_le_mul hq.1.2 hq.2.2
              · simp [Nat.mul_div_cancel_left _ hq1_pos]
            · simp only [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at hp
              rw [Nat.mul_div_cancel' hp.1.2.1]

/-- Pointwise divisor bound for `dirichletPow f k`. -/
theorem norm_dirichletPow_le {f : ℕ → ℂ} {r : ℕ}
    (hf : ∀ n, ‖f n‖ ≤ (iterDivCount r n : ℝ)) (k n : ℕ) :
    ‖dirichletPow f k n‖ ≤ (iterDivCount (k * r) n : ℝ) := by
  induction k generalizing n with
  | zero =>
    simp only [dirichletPow, zero_mul, iterDivCount]
    split_ifs <;> simp
  | succ k ih =>
    rw [dirichletPow, dirichletConv, add_mul, one_mul, iterDivCount_add, Nat.cast_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [norm_mul, Nat.cast_mul]
    exact mul_le_mul (ih d) (hf (n / d)) (norm_nonneg _) (Nat.cast_nonneg _)

/-- Zero-`M^ε` dyadic `L²`-norm bound for `dirichletPow f k` when `‖f n‖ ≤ d_2(n)`. -/
theorem sum_norm_sq_dirichletPow_le {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ (iterDivCount 2 n : ℝ)) {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ioc M (2 * M), ‖dirichletPow f k m‖ ^ 2 ≤
      (2 * M : ℝ) * (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1) := by
  have hsub : Finset.Ioc M (2 * M) ⊆ Finset.Icc 1 (2 * M) := by
    intro m hm; rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Icc]; omega
  calc ∑ m ∈ Finset.Ioc M (2 * M), ‖dirichletPow f k m‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 (2 * M), ‖dirichletPow f k m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M), (iterDivCount (4 * k ^ 2) m : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have h1 := norm_dirichletPow_le hf k m
        have h2 : ‖dirichletPow f k m‖ ^ 2 ≤ (iterDivCount (k * 2) m : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : iterDivCount (k * 2) m * iterDivCount (k * 2) m ≤
            iterDivCount (4 * k ^ 2) m := by
          have heq : k * 2 * (k * 2) = 4 * k ^ 2 := by ring
          rw [← heq]
          exact iterDivCount_mul_iterDivCount_le (k * 2) (k * 2) m
        have h3' : ((iterDivCount (k * 2) m : ℝ)) ^ 2 ≤ (iterDivCount (4 * k ^ 2) m : ℝ) := by
          rw [sq]
          exact_mod_cast h3
        exact h2.trans h3'
    _ ≤ ((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ (4 * k ^ 2 - 1) :=
        sum_iterDivCount_le (4 * k ^ 2) (by nlinarith) (2 * M) (by omega)
    _ = (2 * M : ℝ) * (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1) := by push_cast; rfl

/-! ### Taylor-Series Removal of Real-Part Variation -/

/-- Removes the `ρ.re`-dependence from large-values counts for a dyadic Dirichlet polynomial on
`(M, 2M]` whenever `ρ.re ∈ [σ, σ + 1]`: expanding `(m / M)^{-δ} = ∑_{j=0}^∞ (-δ)^j / j! *
(log(m / M))^j` loses only absolute exponential factors `4 * exp 4` and `64 * exp 64`. -/
theorem card_large_values_shift_le {M : ℕ} (hM : 1 ≤ M) {σ V A B : ℝ} (hV : 0 < V)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {b : ℕ → ℂ} {S : Finset ℂ}
    (hre : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1)
    (hlarge : ∀ ρ ∈ S, V ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-ρ)‖)
    (hslice : ∀ j : ℕ,
      let a_j : ℕ → ℂ := fun m ↦
        b m * (m : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) ^ j
      let V_j : ℝ := (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) * V
      let G_j : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2
      let S_j : Finset ℂ := S.filter fun ρ ↦
        V_j ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖
      (S_j.card : ℝ) ≤ A * (G_j / V_j ^ 2) + B * (G_j ^ 3 / V_j ^ 6)) :
    let G₀ : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
    (S.card : ℝ) ≤ (4 * Real.exp 4) * A * (G₀ / V ^ 2) +
      (64 * Real.exp 64) * B * (G₀ ^ 3 / V ^ 6) := by
  classical
  set a : ℕ → ℕ → ℂ := fun j m ↦
    b m * (m : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) ^ j
  set Vseq : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) * V
  set Gseq : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.Ioc M (2 * M), ‖a j m‖ ^ 2
  set Sseq : ℕ → Finset ℂ := fun j ↦ S.filter fun ρ ↦
    Vseq j ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖
  set G₀ : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  -- Every `ρ ∈ S` belongs to `Sseq j` for some `j : ℕ`.
  have hex : ∀ ρ ∈ S, ∃ j : ℕ, ρ ∈ Sseq j := by
    intro ρ hρ
    by_contra hnone
    push Not at hnone
    have hlt : ∀ j : ℕ,
        ‖∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖ < Vseq j := by
      intro j
      have hnot := hnone j
      simp only [Sseq, Finset.mem_filter, not_and, not_le] at hnot
      exact hnot hρ
    set δ : ℝ := ρ.re - σ
    have hδ0 : 0 ≤ δ := by linarith [(hre ρ hρ).1]
    have hδ1 : δ ≤ 1 := by linarith [(hre ρ hρ).2]
    have hMδ : (M : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by linarith)
    -- Expand each term via the exponential series `exp(-δ log(m / M))`.
    have hterm_hasSum : ∀ m ∈ Finset.Ioc M (2 * M),
        HasSum (fun j : ℕ ↦
          (((-δ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) *
            (a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)))
          ((((M : ℝ) ^ δ : ℝ) : ℂ) * (b m * (m : ℂ) ^ (-ρ))) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrat_pos : 0 < (m : ℝ) / (M : ℝ) := div_pos hm_pos hM_pos
      have hexp_real : HasSum
          (fun j : ℕ ↦ (-δ * Real.log ((m : ℝ) / (M : ℝ))) ^ j / (j.factorial : ℝ))
          (Real.exp (-δ * Real.log ((m : ℝ) / (M : ℝ)))) := by
        simpa [← Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (-δ * Real.log ((m : ℝ) / (M : ℝ)))
      have hexp_C : HasSum
          (fun j : ℕ ↦
            (((-δ * Real.log ((m : ℝ) / (M : ℝ))) ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
          ((Real.exp (-δ * Real.log ((m : ℝ) / (M : ℝ))) : ℝ) : ℂ) :=
        Complex.ofRealCLM.hasSum hexp_real
      have hmul_sum := hexp_C.mul_right (b m * (m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-(ρ.im : ℂ) * I))
      have hsum_eq :
          ((Real.exp (-δ * Real.log ((m : ℝ) / (M : ℝ))) : ℝ) : ℂ) *
            (b m * (m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-(ρ.im : ℂ) * I)) =
          ((((M : ℝ) ^ δ : ℝ) : ℂ) * (b m * (m : ℂ) ^ (-ρ))) := by
        have hpow_real : Real.exp (-δ * Real.log ((m : ℝ) / (M : ℝ))) =
            ((m : ℝ) / (M : ℝ)) ^ (-δ) := by
          rw [Real.rpow_def_of_pos hrat_pos, mul_comm]
        rw [hpow_real, Real.div_rpow hm_pos.le hM_pos.le, Real.rpow_neg hM_pos.le, div_inv_eq_mul]
        have hρ_split : -ρ = -(σ : ℂ) + (-(δ : ℂ) + -(ρ.im : ℂ) * I) := by
          apply Complex.ext <;> simp [δ]; ring
        have hm0C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcpow_eq : (((m : ℝ) ^ (-δ) : ℝ) : ℂ) = (m : ℂ) ^ (-(δ : ℂ)) := by
          rw [Complex.ofReal_cpow hm_pos.le, Complex.ofReal_natCast, Complex.ofReal_neg]
        rw [hρ_split, Complex.cpow_add _ _ hm0C, Complex.cpow_add _ _ hm0C,
          Complex.ofReal_mul, hcpow_eq]
        ring
      rw [← hsum_eq]
      refine hmul_sum.congr_fun fun j ↦ ?_
      dsimp only [a]
      push_cast
      rw [mul_pow]
      ring
    have hsum_all : HasSum
        (fun j : ℕ ↦
          (((-δ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) *
            (∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)))
        ((((M : ℝ) ^ δ : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-ρ))) := by
      have h := hasSum_sum hterm_hasSum
      rw [← Finset.mul_sum] at h
      refine h.congr_fun fun j ↦ ?_
      rw [Finset.mul_sum]
    have hmul_inv := hsum_all.mul_left (((M : ℝ) ^ (-δ) : ℝ) : ℂ)
    have hinv_cancel : (((M : ℝ) ^ (-δ) : ℝ) : ℂ) * (((M : ℝ) ^ δ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    rw [← mul_assoc, hinv_cancel, one_mul] at hmul_inv
    -- Bound each term strictly by `V / 2^(j + 1)` and sum!
    set term : ℕ → ℂ := fun j ↦
      (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
        ((((-δ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) *
          (∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)))
    have hterm_lt : ∀ j : ℕ, ‖term j‖ < V * ((1 / 2 : ℝ) ^ (j + 1)) := by
      intro j
      dsimp only [term]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hM_pos _), abs_div, abs_pow, abs_neg,
        abs_of_nonneg hδ0, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))]
      have hδpow : δ ^ j ≤ 1 := pow_le_one₀ hδ0 hδ1
      have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hlt_j := hlt j
      have hstep : (M : ℝ) ^ (-δ) * (δ ^ j / (j.factorial : ℝ) *
          ‖∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖) ≤
          1 * (1 / (j.factorial : ℝ) *
            ‖∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖) := by gcongr
      have hstrict : (1 / (j.factorial : ℝ)) *
          ‖∑ m ∈ Finset.Ioc M (2 * M), a j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖ <
          (1 / (j.factorial : ℝ)) * Vseq j :=
        mul_lt_mul_of_pos_left hlt_j (by positivity)
      have hrhs_eq : (1 / (j.factorial : ℝ)) * Vseq j = V * ((1 / 2 : ℝ) ^ (j + 1)) := by
        dsimp only [Vseq]; rw [one_div_pow]; field_simp [hfac_pos.ne']
      linarith
    have hgeom : HasSum (fun j : ℕ ↦ V * ((1 / 2 : ℝ) ^ (j + 1))) V := by
      have h0 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) 2 := by
        have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        norm_num at this
        exact this
      have h1 := (h0.mul_left (V * (1 / 2 : ℝ)))
      convert h1 using 1
      · ext j; rw [pow_succ]; ring
      · ring
    have hnorm_sum : Summable (fun j : ℕ ↦ ‖term j‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ (hterm_lt j).le) hgeom.summable
    have htsum_lt : ∑' j : ℕ, ‖term j‖ < V := by
      rw [← hgeom.tsum_eq]
      exact hnorm_sum.tsum_lt_tsum (i := 0) (fun j ↦ (hterm_lt j).le) (hterm_lt 0) hgeom.summable
    have hnorm_le : ‖∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-ρ)‖ ≤ ∑' j : ℕ, ‖term j‖ := by
      rw [← hmul_inv.tsum_eq]
      exact norm_tsum_le_tsum_norm hnorm_sum
    linarith [hlarge ρ hρ]
  -- Pick a finite upper cutoff `J` covering `S`.
  set pick : ℂ → ℕ := fun ρ ↦ if h : ρ ∈ S then Classical.choose (hex ρ h) else 0
  set J : ℕ := S.sup pick + 1
  have hcover : S ⊆ (Finset.range J).biUnion Sseq := by
    intro ρ hρ
    refine Finset.mem_biUnion.mpr ⟨pick ρ, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := pick) hρ)
    · simp only [pick, hρ, ↓reduceDIte]
      exact Classical.choose_spec (hex ρ hρ)
  have hcard_le : (S.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((Sseq j).card : ℝ) := by
    have hnat : S.card ≤ ∑ j ∈ Finset.range J, (Sseq j).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  -- Bound `Gseq j ≤ G₀` for every `j`.
  have hG_le : ∀ j : ℕ, Gseq j ≤ G₀ := by
    intro j
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_Ioc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat_ge : (1 : ℝ) ≤ (m : ℝ) / (M : ℝ) :=
      (one_le_div hM_pos).mpr (by exact_mod_cast hm.1.le)
    have hrat_le : (m : ℝ) / (M : ℝ) ≤ 2 :=
      (div_le_iff₀ hM_pos).mpr (by exact_mod_cast hm.2)
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / (M : ℝ)) := Real.log_nonneg hrat_ge
    have hlog_le : Real.log ((m : ℝ) / (M : ℝ)) ≤ 1 :=
      (Real.log_le_log (by positivity) hrat_le).trans hlog2_le1
    have hpow_norm : ‖(m : ℂ) ^ (-(σ : ℂ))‖ ^ 2 = (m : ℝ) ^ (-2 * σ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
      simp only [neg_re, ofReal_re]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      congr 1; ring
    dsimp only [a]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog_nn, mul_pow, mul_pow, hpow_norm]
    have hlog_pow : ((Real.log ((m : ℝ) / (M : ℝ))) ^ j) ^ 2 ≤ 1 :=
      pow_le_one₀ (pow_nonneg hlog_nn _) (pow_le_one₀ hlog_nn hlog_le)
    calc ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) * ((Real.log ((m : ℝ) / (M : ℝ))) ^ j) ^ 2
        ≤ ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) * 1 := by gcongr
      _ = ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) := mul_one _
  have hG₀_nn : 0 ≤ G₀ := Finset.sum_nonneg fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    positivity
  -- Sum the slice bounds over `j < J`.
  have hterm_bd : ∀ j : ℕ, (Sseq j).card ≤
      (4 * ((4 : ℝ) ^ j / (j.factorial : ℝ))) * (A * (G₀ / V ^ 2)) +
      (64 * ((64 : ℝ) ^ j / (j.factorial : ℝ))) * (B * (G₀ ^ 3 / V ^ 6)) := by
    intro j
    have hsl := hslice j
    have hGj : Gseq j ≤ G₀ := hG_le j
    have hGj_nn : 0 ≤ Gseq j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hfac_ge1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hfac_le2 : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by nlinarith
    have hfac_le6 : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 6 := by
      have h2 : (1 : ℝ) ≤ (j.factorial : ℝ) ^ 5 := one_le_pow₀ hfac_ge1
      have : (j.factorial : ℝ) ^ 6 = (j.factorial : ℝ) * (j.factorial : ℝ) ^ 5 := by ring
      nlinarith
    have hV2 : Gseq j / (Vseq j) ^ 2 ≤
        (4 * ((4 : ℝ) ^ j / (j.factorial : ℝ))) * (G₀ / V ^ 2) := by
      have heq : Gseq j / (Vseq j) ^ 2 =
          (4 * ((4 : ℝ) ^ j / (j.factorial : ℝ) ^ 2)) * (Gseq j / V ^ 2) := by
        dsimp only [Vseq]
        have h4 : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * (4 : ℝ) ^ j := by
          rw [pow_succ _ j, mul_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_right_comm]; ring
        rw [mul_pow, div_pow, h4]; field_simp [hfac_pos.ne', hV.ne']
      rw [heq]
      gcongr
    have hV6 : Gseq j ^ 3 / (Vseq j) ^ 6 ≤
        (64 * ((64 : ℝ) ^ j / (j.factorial : ℝ))) * (G₀ ^ 3 / V ^ 6) := by
      have heq : Gseq j ^ 3 / (Vseq j) ^ 6 =
          (64 * ((64 : ℝ) ^ j / (j.factorial : ℝ) ^ 6)) * (Gseq j ^ 3 / V ^ 6) := by
        dsimp only [Vseq]
        have h64 : ((2 : ℝ) ^ (j + 1)) ^ 6 = 64 * (64 : ℝ) ^ j := by
          rw [pow_succ _ j, mul_pow, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, pow_right_comm]; ring
        rw [mul_pow, div_pow, h64]; field_simp [hfac_pos.ne', hV.ne']
      rw [heq]
      gcongr
    calc ((Sseq j).card : ℝ) ≤ A * (Gseq j / (Vseq j) ^ 2) + B * (Gseq j ^ 3 / (Vseq j) ^ 6) := hsl
      _ ≤ A * ((4 * ((4 : ℝ) ^ j / (j.factorial : ℝ))) * (G₀ / V ^ 2)) +
            B * ((64 * ((64 : ℝ) ^ j / (j.factorial : ℝ))) * (G₀ ^ 3 / V ^ 6)) := by gcongr
      _ = _ := by ring
  have hexp_sum : ∀ c : ℝ, 0 ≤ c →
      ∑ j ∈ Finset.range J, c ^ j / (j.factorial : ℝ) ≤ Real.exp c := by
    intro c hc
    have hs : HasSum (fun j : ℕ ↦ c ^ j / (j.factorial : ℝ)) (Real.exp c) := by
      simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp c
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range J) fun j _ ↦ by positivity
  calc (S.card : ℝ)
      ≤ ∑ j ∈ Finset.range J, ((Sseq j).card : ℝ) := hcard_le
    _ ≤ ∑ j ∈ Finset.range J,
          ((4 * ((4 : ℝ) ^ j / (j.factorial : ℝ))) * (A * (G₀ / V ^ 2)) +
            (64 * ((64 : ℝ) ^ j / (j.factorial : ℝ))) * (B * (G₀ ^ 3 / V ^ 6))) :=
        Finset.sum_le_sum fun j _ ↦ hterm_bd j
    _ = 4 * (∑ j ∈ Finset.range J, (4 : ℝ) ^ j / (j.factorial : ℝ)) * (A * (G₀ / V ^ 2)) +
        64 * (∑ j ∈ Finset.range J, (64 : ℝ) ^ j / (j.factorial : ℝ)) * (B * (G₀ ^ 3 / V ^ 6)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ 4 * Real.exp 4 * (A * (G₀ / V ^ 2)) + 64 * Real.exp 64 * (B * (G₀ ^ 3 / V ^ 6)) := by
        gcongr
        · exact hexp_sum 4 (by norm_num)
        · exact hexp_sum 64 (by norm_num)
    _ = (4 * Real.exp 4) * A * (G₀ / V ^ 2) + (64 * Real.exp 64) * B * (G₀ ^ 3 / V ^ 6) := by ring

/-- The `2`-fold divisor function `iterDivCount 2 n` equals the divisor count
`(n.divisors).card`. -/
theorem iterDivCount_two_eq_card_divisors (n : ℕ) : iterDivCount 2 n = n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [iterDivCount, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      intro h0; rw [h0, zero_dvd_iff] at hdvd; exact hn hdvd
    simp [iterDivCount_one, hd0]

/-- Trivial bound `iterDivCount 2 n ≤ n` for all `n : ℕ`. -/
theorem iterDivCount_two_le (n : ℕ) : iterDivCount 2 n ≤ n := by
  rw [iterDivCount_two_eq_card_divisors]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine (Finset.card_le_card (s := n.divisors) (t := Finset.Icc 1 n) fun d hd ↦ ?_).trans
      (by simp)
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩

end RiemannZeta
