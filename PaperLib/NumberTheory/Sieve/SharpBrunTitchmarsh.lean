module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.LinearFormSieve

/-!
# Asymptotically Sharp $(2 + \varepsilon)$ Brun–Titchmarsh Upper Bound

Uniform $(2 + \varepsilon)$ Selberg--Brun--Titchmarsh upper bounds for the single-linear-form
prime count $\mathcal{N}(1, (q), (a); y)$ and the progression prime count $\pi(z; q, a)$ across
all moduli $q \ge 1$ and residues $a \in \mathbb{Z}$, extending
`PaperLib.NumberTheory.Sieve.LinearFormSieve` and
`PaperLib.NumberTheory.Sieve.BrunTitchmarsh`.

## Main declarations

- `Int.linearFormsPrimeCount_one_le_two_add_eps_mul_of_le`: explicit $(2 + \varepsilon)$
  Selberg--Brun--Titchmarsh bound for `Int.linearFormsPrimeCount` when $0 < \varepsilon \le 1$ and
  $y \ge \exp(\max(4, 8 / (\varepsilon (\varepsilon / 6)^2)))$.
- `Int.linearFormsPrimeCount_one_le_two_add_eps_mul`: existential threshold $Y > 1$ giving the
  uniform $(2 + \varepsilon)$ bound on $\mathcal{N}(1, (q), (a); y)$ for all $q \ge 1$,
  $a \in \mathbb{Z}$, and $y \ge Y$.
- `Int.linearFormsPrimeCount_one_le_two_add_eps_mul_singularEulerFactor`: singular-series form in
  terms of `Int.singularEulerFactor` when $\gcd(|a|, q) = 1$.
- `Nat.primeCountingMod_le_two_add_eps_mul`: uniform $(2 + \varepsilon)$ Brun--Titchmarsh upper
  bound on `Nat.primeCountingMod z q a` for all $q \ge 1$, $a \in \mathbb{Z}$, and $z / q \ge Y$.

## References

* Matija Bucić, Kevin Hendrey, Bojan Mohar, Raphael Steiner, Liana Yepremyan, *Long cycles in
  vertex transitive digraphs*, arXiv:2602.16333 (2026) (source licensed under CC BY 4.0).
-/

namespace Int

/-- Explicit $(2 + \varepsilon)$ Brun--Titchmarsh bound on
$\mathcal{N}(1, (q), (a); y)$ for $0 < \varepsilon \le 1$, modulus $q \ge 1$, $a \in \mathbb{Z}$,
and $y \ge \exp(\max(4, 8 / (\varepsilon (\varepsilon / 6)^2)))$. -/
public theorem linearFormsPrimeCount_one_le_two_add_eps_mul_of_le {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {y : ℝ}
    (hy : Real.exp (max 4 (8 / (ε * (ε / 6) ^ 2))) ≤ y) :
    (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
      (2 + ε) * ((q : ℝ) / q.totient) * (y / Real.log y) := by
  classical
  let δ : ℝ := ε / 6
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 6 := by dsimp [δ]; linarith
  have h1sub_ge : (5 / 6 : ℝ) ≤ 1 - δ := by linarith
  have h1sub_pos : 0 < 1 - δ := by linarith
  have hmain_coeff : 2 / (1 - δ) ≤ 2 + ε / 2 := by
    rw [div_le_iff₀ h1sub_pos]
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith [show ε = 6 * δ by dsimp [δ]; ring]
  have h4_le_max : (4 : ℝ) ≤ max 4 (8 / (ε * δ ^ 2)) := le_max_left _ _
  have hthresh_le_max : 8 / (ε * δ ^ 2) ≤ max 4 (8 / (ε * δ ^ 2)) := le_max_right _ _
  have h1lt_exp : 1 < Real.exp (max 4 (8 / (ε * δ ^ 2))) :=
    Real.one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num) h4_le_max)
  have hy1 : 1 < y := lt_of_lt_of_le h1lt_exp hy
  have hy_pos : 0 < y := zero_lt_one.trans hy1
  have hlog_ge_max : max 4 (8 / (ε * δ ^ 2)) ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  have hlog4 : 4 ≤ Real.log y := h4_le_max.trans hlog_ge_max
  have hlog_thresh : 8 / (ε * δ ^ 2) ≤ Real.log y := hthresh_le_max.trans hlog_ge_max
  have hlog_pos : 0 < Real.log y := lt_of_lt_of_le (by norm_num) hlog4
  let R : ℝ := Real.exp ((1 - δ) / 2 * Real.log y)
  let z : ℕ := ⌊R⌋₊
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (mul_pos (div_pos h1sub_pos two_pos) hlog_pos)
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1.le)
  let S := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ q
  let P := ∏ p ∈ S, p
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hr).2.1).mpr hne))
    fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
  have hcop_P : P.Coprime q := Nat.Coprime.prod_left fun p hp ↦
    ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hp).2.2
  have hsol_one : ∀ d ≠ 0, d ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) d = 1 :=
    fun d hd0 hdP ↦ linearFormSolutionCount_one_eq_one_of_coprime (Nat.pos_of_ne_zero hd0)
      (hcop_P.coprime_dvd_left hdP) a
  have hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p :=
    fun p hp hpP ↦ by rw [hsol_one p hp.ne_zero hpP]; exact zero_lt_one
  have hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p < p :=
    fun p hp hpP ↦ by rw [hsol_one p hp.ne_zero hpP]; exact hp.one_lt
  let s := linearFormsBoundingSieve 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P hP_sq hpos hlt
  have hsifted : (linearFormsSiftedCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P : ℝ) ≤
      y / s.selbergSum z + (z : ℝ) ^ 2 := by
    have hmain := linearFormsSiftedCount_le_div_selbergSum_add 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P
      hP_sq hpos hlt hz1
    rw [max_eq_left hy_pos.le] at hmain
    refine hmain.trans (add_le_add_right ?_ _)
    have hcard : ((P.divisors.filter (· ≤ z)).card : ℝ) ≤ z := by
      exact_mod_cast (Finset.card_le_card (t := Finset.Icc 1 z) fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩).trans
        (by simp)
    refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun d₂ hd₂ ↦ ?_).trans (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← sq]; gcongr)
    have hdvd := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1)
    rw [hsol_one _ (ne_zero_of_dvd_ne_zero hP_sq.ne_zero hdvd) hdvd, Nat.cast_one]
  have hharm : Real.log R ≤ ((q : ℝ) / q.totient) * s.selbergSum z := by
    have hR_le : Real.log R ≤ Real.log ((z : ℝ) + 1) :=
      Real.log_le_log (by positivity) (Nat.lt_floor_add_one R).le
    exact hR_le.trans (log_add_one_le_div_totient_mul_selbergSum hq a y hP_sq hcop_P hpos hlt
      fun p hp hpz hpq ↦ Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩, hp, hpq⟩))
  have hharm' : (1 - δ) / 2 * Real.log y ≤ ((q : ℝ) / q.totient) * s.selbergSum z := by
    simpa [R, Real.log_exp] using hharm
  have hS_pos : 0 < s.selbergSum z := zero_lt_one.trans_le (s.one_le_selbergSum hz1)
  have hmain_term :
      y / s.selbergSum z ≤ (2 + ε / 2) * ((q : ℝ) / q.totient) * (y / Real.log y) := by
    have h2 : y / s.selbergSum z ≤ (2 / (1 - δ)) * ((q : ℝ) / q.totient) * (y / Real.log y) := by
      rw [div_le_iff₀ hS_pos]
      calc y = (2 / ((1 - δ) * Real.log y)) * (y * ((1 - δ) / 2 * Real.log y)) := by
            field_simp [h1sub_pos.ne', hlog_pos.ne']
        _ ≤ (2 / ((1 - δ) * Real.log y)) * (y * (((q : ℝ) / q.totient) * s.selbergSum z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm' hy_pos.le) (by positivity)
        _ = (2 / (1 - δ)) * ((q : ℝ) / q.totient) * (y / Real.log y) * s.selbergSum z := by
            field_simp [h1sub_pos.ne', hlog_pos.ne']
    have hq_nn : 0 ≤ (q : ℝ) / q.totient := by positivity
    have hylog_nn : 0 ≤ y / Real.log y := by positivity
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmain_coeff hq_nn) hylog_nn)
  have herr_term : (z : ℝ) + (z : ℝ) ^ 2 ≤ (ε / 2) * (y / Real.log y) := by
    have hR2 : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * R ^ 2 := by
      nlinarith [Nat.floor_le (by positivity : 0 ≤ R), hR1]
    have hexp_tay : (δ * Real.log y) ^ 2 / 2 ≤ Real.exp (δ * Real.log y) := by
      have hs := Real.sum_le_exp_of_nonneg (x := δ * Real.log y) (by positivity) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
      norm_num [Nat.factorial] at hs
      nlinarith [mul_nonneg hδ0.le hlog_pos.le]
    have hdiv_le : 4 / (ε * Real.log y) ≤ δ ^ 2 / 2 := by
      have hmul : 8 ≤ Real.log y * (ε * δ ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hlog_thresh
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hexp_lower : 2 * Real.log y ≤ (ε / 2) * Real.exp (δ * Real.log y) := by
      have hmul2 : (4 / (ε * Real.log y)) * (Real.log y) ^ 2 ≤
          (δ ^ 2 / 2) * (Real.log y) ^ 2 :=
        mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
      have h4_eq : (4 / (ε * Real.log y)) * (Real.log y) ^ 2 = 4 * Real.log y / ε := by
        field_simp [hε0.ne', hlog_pos.ne']
      have hδ_eq : (δ ^ 2 / 2) * (Real.log y) ^ 2 = (δ * Real.log y) ^ 2 / 2 := by ring
      rw [h4_eq, hδ_eq] at hmul2
      have h4le : 4 * Real.log y / ε ≤ Real.exp (δ * Real.log y) := hmul2.trans hexp_tay
      rw [div_le_iff₀ hε0] at h4le
      linarith
    have hy_eq : Real.exp (δ * Real.log y) * R ^ 2 = y := by
      dsimp [R]; rw [← Real.exp_natCast_mul, ← Real.exp_add]
      have harg : δ * Real.log y + (2 : ℕ) * ((1 - δ) / 2 * Real.log y) = Real.log y := by
        push_cast; ring
      rw [harg, Real.exp_log hy_pos]
    have h2R2 : 2 * R ^ 2 ≤ (ε / 2) * (y / Real.log y) := by
      have hstep : 2 * R ^ 2 * Real.log y ≤ (ε / 2) * y := by
        calc 2 * R ^ 2 * Real.log y = R ^ 2 * (2 * Real.log y) := by ring
          _ ≤ R ^ 2 * ((ε / 2) * Real.exp (δ * Real.log y)) :=
              mul_le_mul_of_nonneg_left hexp_lower (sq_nonneg _)
          _ = (ε / 2) * (Real.exp (δ * Real.log y) * R ^ 2) := by ring
          _ = (ε / 2) * y := by rw [hy_eq]
      rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
      exact hstep
    exact hR2.trans h2R2
  have hcount : (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
      z + linearFormsSiftedCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P := by
    simpa only [one_mul, Nat.cast_add] using Nat.cast_le (α := ℝ).mpr
      (linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 1 (b := fun _ ↦ a)
        (fun _ ↦ by exact_mod_cast Nat.ne_of_gt hq) y fun p hp hpP ↦ by
          rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
            ((((Finset.mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr).symm ▸ hrS)).1).2)
  have hphi1 : 1 ≤ (q : ℝ) / q.totient :=
    (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr (by exact_mod_cast Nat.totient_le q)
  have herr_phi : (ε / 2) * (y / Real.log y) ≤ (ε / 2) * ((q : ℝ) / q.totient) * (y / Real.log y) :=
    by nlinarith [hphi1, show 0 ≤ (ε / 2) * (y / Real.log y) by positivity]
  linarith

/-- Asymptotically sharp $(2 + \varepsilon)$ Brun--Titchmarsh bound for single-linear-form
prime counts $\mathcal{N}(1, (q), (a); y)$, uniform in $q \ge 1$ and $a \in \mathbb{Z}$. -/
public theorem linearFormsPrimeCount_one_le_two_add_eps_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 1 < Y ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ) (y : ℝ), Y ≤ y →
      (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
        (2 + ε) * ((q : ℝ) / q.totient) * (y / Real.log y) := by
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  have hε'le : ε' ≤ ε := min_le_left ε 1
  refine ⟨Real.exp (max 4 (8 / (ε' * (ε' / 6) ^ 2))), Real.one_lt_exp_iff.mpr
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _)), fun q hq a y hy ↦ ?_⟩
  have hbase := linearFormsPrimeCount_one_le_two_add_eps_mul_of_le hε'0 hε'1 hq a hy
  have hq_pos : (0 : ℝ) < (q : ℝ) / q.totient := by
    have : 0 < q.totient := Nat.totient_pos.mpr hq
    positivity
  have hlog_pos : 0 < Real.log y :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).trans_le hy)
  have hy_pos : 0 < y := by linarith [Real.exp_pos (max 4 (8 / (ε' * (ε' / 6) ^ 2)))]
  have hmono : (2 + ε') * ((q : ℝ) / q.totient) * (y / Real.log y) ≤
      (2 + ε) * ((q : ℝ) / q.totient) * (y / Real.log y) := by
    gcongr
  exact hbase.trans hmono

/-- Singular-series form of the asymptotically sharp $(2 + \varepsilon)$ Brun--Titchmarsh bound
for single-linear-form prime counts when $\gcd(|a|, q) = 1$. -/
public theorem linearFormsPrimeCount_one_le_two_add_eps_mul_singularEulerFactor
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 1 < Y ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ), a.natAbs.Coprime q → ∀ (y : ℝ), Y ≤ y →
      (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
        (2 + ε) * singularEulerFactor 1 (fun _ ↦ ↑q) (fun _ ↦ a) * (y / Real.log y) := by
  obtain ⟨Y, hY1, hbound⟩ := linearFormsPrimeCount_one_le_two_add_eps_mul hε
  refine ⟨Y, hY1, fun q hq a hcop y hy ↦ ?_⟩
  rw [singularEulerFactor_one_eq_div_totient hq hcop]
  exact hbound q hq a y hy

end Int

namespace Nat

/-- Asymptotically sharp $(2 + \varepsilon)$ Brun--Titchmarsh upper bound for progression prime
counts $\pi(z; q, a)$ uniformly across all moduli $q \ge 1$ and residue classes $a \in \mathbb{Z}$
whenever $z / q$ exceeds a threshold $Y(\varepsilon) > 1$. -/
public theorem primeCountingMod_le_two_add_eps_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 1 < Y ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ) (z : ℝ), Y ≤ z / (q : ℝ) →
      (primeCountingMod z q a : ℝ) ≤
        (2 + ε) * (z / ((q.totient : ℝ) * Real.log (z / (q : ℝ)))) := by
  obtain ⟨Y₁, hY₁, hbt⟩ := Int.linearFormsPrimeCount_one_le_two_add_eps_mul (half_pos hε)
  let Y : ℝ := max Y₁ (max 4 ((4 / ε) ^ 2))
  have hY1 : 1 < Y := lt_of_lt_of_le hY₁ (le_max_left _ _)
  refine ⟨Y, hY1, fun q hq a z hz ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hy1 : 1 < z / (q : ℝ) := lt_of_lt_of_le hY1 hz
  have hz0 : 0 ≤ z := by
    have : 0 < z / (q : ℝ) := zero_lt_one.trans hy1
    exact (div_pos_iff_of_pos_right hq_pos).mp this |>.le
  have hy_Y₁ : Y₁ ≤ z / (q : ℝ) := (le_max_left _ _).trans hz
  have hy_sq : (4 / ε) ^ 2 ≤ z / (q : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  have hlog_pos : 0 < Real.log (z / (q : ℝ)) := Real.log_pos hy1
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  let r : ℕ := (a % (q : ℤ)).toNat
  have hred : primeCountingMod z q a ≤ 1 +
      Int.linearFormsPrimeCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ (r : ℤ)) (z / (q : ℝ)) := by
    rw [primeCountingMod_def, Int.linearFormsPrimeCount_def]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hr_coe : (r : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hqZ.ne')
    let S := (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
    have hmod_r : ∀ p ∈ S, p % q = r := fun p hp ↦ by
      have hcongr : (p : ℤ) % (q : ℤ) = a % (q : ℤ) := (Finset.mem_filter.mp hp).2.2
      rw [← hr_coe, ← Int.natCast_emod] at hcongr; exact Int.ofNat.inj hcongr
    have hS_sub : S ⊆ S.filter (fun p ↦ p / q = 0) ∪ S.filter (fun p ↦ ¬ p / q = 0) := fun p hp ↦
      if h0 : p / q = 0 then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
      else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
    refine (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · refine (Finset.card_le_card (t := {r}) fun p hp ↦ ?_).trans (by simp)
      rcases Finset.mem_filter.mp hp with ⟨hpS, hdiv0⟩
      have hdiv := Nat.div_add_mod p q
      rw [hdiv0, mul_zero, zero_add, hmod_r p hpS] at hdiv
      exact Finset.mem_singleton.mpr hdiv.symm
    · refine Finset.card_le_card_of_injOn (fun p ↦ p / q) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Int.mem_linearFormsPrimeFinset_iff] at hp ⊢
        rcases hp with ⟨hpS, hdiv_ne⟩
        have hp_mem := Finset.mem_filter.mp hpS
        have hp_le_z : (p : ℝ) ≤ z := (Nat.le_floor_iff hz0).mp (Finset.mem_Icc.mp hp_mem.1).2
        have hdiv_eq : q * (p / q) + r = p := by simpa [hmod_r p hpS] using Nat.div_add_mod p q
        have hk_le : ((p / q : ℕ) : ℝ) ≤ z / (q : ℝ) := by
          rw [le_div_iff₀' hq_pos]
          have hqk : ((q * (p / q) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le.intro hdiv_eq)
          simpa [Nat.cast_mul] using hqk.trans hp_le_z
        exact ⟨⟨Nat.pos_of_ne_zero hdiv_ne, (Nat.le_floor_iff (by positivity)).mpr hk_le⟩,
          fun _ ↦ ⟨p, hp_mem.2.1, by exact_mod_cast hdiv_eq⟩⟩
      · simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂; dsimp only at heq
        calc p₁ = q * (p₁ / q) + p₁ % q := (Nat.div_add_mod p₁ q).symm
          _ = q * (p₂ / q) + p₂ % q := by rw [heq, hmod_r p₁ hp₁.1, hmod_r p₂ hp₂.1]
          _ = p₂ := Nat.div_add_mod p₂ q
  have hsqrt_ge : 4 / ε ≤ Real.sqrt (z / (q : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / ε)]
    exact Real.sqrt_le_sqrt hy_sq
  have hlog_le_sqrt : Real.log (z / (q : ℝ)) ≤ 2 * Real.sqrt (z / (q : ℝ)) := by
    have hy_nn : 0 ≤ z / (q : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (z / (q : ℝ)) := Real.sqrt_pos.mpr (zero_lt_one.trans hy1)
    have hlog_sqrt : Real.log (Real.sqrt (z / (q : ℝ))) ≤ Real.sqrt (z / (q : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog2 : Real.log (z / (q : ℝ)) = 2 * Real.log (Real.sqrt (z / (q : ℝ))) := by
      have hsq : (Real.sqrt (z / (q : ℝ))) ^ 2 = z / (q : ℝ) := Real.sq_sqrt hy_nn
      calc Real.log (z / (q : ℝ)) = Real.log ((Real.sqrt (z / (q : ℝ))) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (z / (q : ℝ))) := by simp [Real.log_pow]
    linarith
  have hone_le_eps_half : 1 ≤ (ε / 2) * ((z / (q : ℝ)) / Real.log (z / (q : ℝ))) := by
    have hdiv_ge : 2 / ε ≤ (z / (q : ℝ)) / Real.log (z / (q : ℝ)) := by
      rw [le_div_iff₀ hlog_pos]
      have hsq : (Real.sqrt (z / (q : ℝ))) ^ 2 = z / (q : ℝ) := Real.sq_sqrt (by positivity)
      calc (2 / ε) * Real.log (z / (q : ℝ))
          ≤ (2 / ε) * (2 * Real.sqrt (z / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity)
        _ = (4 / ε) * Real.sqrt (z / (q : ℝ)) := by ring
        _ ≤ Real.sqrt (z / (q : ℝ)) * Real.sqrt (z / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
        _ = z / (q : ℝ) := by rw [← sq, hsq]
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge (by positivity : 0 ≤ ε / 2)
    have hcancel : (ε / 2) * (2 / ε) = 1 := by field_simp [hε.ne']
    linarith [hcancel]
  have hone : 1 ≤ (ε / 2) * (z / ((q.totient : ℝ) * Real.log (z / (q : ℝ)))) := by
    have hphi1 : 1 ≤ (q : ℝ) / (q.totient : ℝ) := (one_le_div htot_pos).mpr htot_le
    have hrew : (ε / 2) * (z / ((q.totient : ℝ) * Real.log (z / (q : ℝ)))) =
        ((q : ℝ) / (q.totient : ℝ)) * ((ε / 2) * ((z / (q : ℝ)) / Real.log (z / (q : ℝ)))) := by
      field_simp [hq_pos.ne', htot_pos.ne', hlog_pos.ne']
    rw [hrew]
    exact one_le_mul_of_one_le_of_one_le hphi1 hone_le_eps_half
  have hstep : (primeCountingMod z q a : ℝ) ≤ 1 +
      (Int.linearFormsPrimeCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ (r : ℤ)) (z / (q : ℝ)) : ℝ) := by
    exact_mod_cast hred
  have hbt_q := hbt q hq (r : ℤ) (z / (q : ℝ)) hy_Y₁
  have hsimp : (2 + ε / 2) * ((q : ℝ) / q.totient) * ((z / (q : ℝ)) / Real.log (z / (q : ℝ))) =
      (2 + ε / 2) * (z / ((q.totient : ℝ) * Real.log (z / (q : ℝ)))) := by
    field_simp [hq_pos.ne', htot_pos.ne', hlog_pos.ne']
  linarith

end Nat
