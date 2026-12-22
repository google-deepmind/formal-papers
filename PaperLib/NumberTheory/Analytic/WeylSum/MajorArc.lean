module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Major-Arc Local Approximation and Oscillatory Integral Decay

This module establishes the major-arc Euler–Maclaurin local approximation factorizing the
degree-$k$ Weyl sum $f_k(a/q + \beta; P)$ into the normalized complete modular sum
$q^{-1} S_k(q, a)$ and the continuous Weyl oscillatory integral $v_k(\beta; P)$, together with the
van der Corput $O(\min(P, |\beta|^{-1/k}))$ decay bound on $v_k(\beta; P)$ for $k \ge 2$.

## Main declarations

- `CircleMethod.norm_weylSum_sub_major_approx_le`: major-arc Euler–Maclaurin factorization error
  bound $|f_k(a/q + \beta; P) - q^{-1} S_k(q, a)\, v_k(\beta; P)| \le q(2 + 2\pi k |\beta| P^k)$.
- `CircleMethod.norm_weylOscIntegral_le`: van der Corput decay bound
  $|v_k(\beta; P)| \le \min(P, 2|\beta|^{-1/k})$ for $k \ge 2$ and $\beta \ne 0$.

## References

* Jarosław Mirek, Wojciech Słomian, Błażej Wróbel, *On the solution of Waring Problem with a
  multiplicative error term: dimension free estimates*, arXiv:2203.09273 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Major-arc local approximation and oscillatory integral decay -/

private lemma abs_pow_sub_pow_le {x y B : ℝ}
    (hx0 : 0 ≤ x) (hxB : x ≤ B) (hy0 : 0 ≤ y) (hyB : y ≤ B) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |x - y| := by
  have hB0 : 0 ≤ B := hx0.trans hxB
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hB_pow : B * B ^ (k - 1) = B ^ k := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using (pow_succ' B (k - 1)).symm
      rw [show x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k by ring]
      exact (abs_add_le _ _).trans ((by
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (pow_nonneg hy0 k)] :
          _ = x * |x ^ k - y ^ k| + |x - y| * y ^ k).trans_le
        ((add_le_add (mul_le_mul hxB ih (abs_nonneg _) hB0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyB k) (abs_nonneg _))).trans_eq
          (by simp only [Nat.add_sub_cancel]
              rw [show B * ((k : ℝ) * B ^ (k - 1) * |x - y|) + |x - y| * B ^ k =
                ((k : ℝ) * (B * B ^ (k - 1)) + B ^ k) * |x - y| by ring, hB_pow]
              push_cast; ring)))

private lemma intervalIntegral_blocks (q L : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ γ in (0 : ℝ)..((L * q : ℕ) : ℝ), f γ =
      ∑ u ∈ Finset.Icc 1 L, ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), f γ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ← ih, Nat.add_sub_cancel, add_comm (∫ γ in _.._, f γ)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma stdExp_div_add_mul_pow (k q u r : ℕ) (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    stdExp (((a : ℝ) / q + β) * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) =
      stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) := by
  set m : ℕ := (u - 1) * q + r
  have hmod : (m : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
    dsimp [m]; rw [Int.modEq_iff_dvd]; exact ⟨-((u - 1 : ℕ) : ℤ), by ring⟩
  rcases Int.modEq_iff_dvd.mp (hmod.pow k) with ⟨t, ht⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hq)
  have hm_pow : (m : ℝ) ^ k = (r : ℝ) ^ k - (q : ℝ) * (t : ℝ) := by
    have htR : (r : ℝ) ^ k - (m : ℝ) ^ k = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    linarith
  have harg : ((a : ℝ) / q + β) * (m : ℝ) ^ k =
      ((a : ℝ) * (r : ℝ) ^ k / q + β * (m : ℝ) ^ k) - ((a * t : ℤ) : ℝ) := by
    have h1 : ((a : ℝ) / q) * (m : ℝ) ^ k = (a : ℝ) * (r : ℝ) ^ k / q - ((a * t : ℤ) : ℝ) := by
      rw [hm_pow]; push_cast; field_simp [hq_ne]
    linarith
  rw [harg, stdExp_sub_intCast, stdExp_add]

private lemma sum_Icc_mul_blocks (q L : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 (L * q), f m =
      ∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q, f ((u - 1) * q + r) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : Finset.Icc 1 ((L + 1) * q) =
        Finset.Icc 1 (L * q) ∪ Finset.Ioc (L * q) ((L + 1) * q) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hle : L * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (L * q)) (Finset.Ioc (L * q) ((L + 1) * q)) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Icc] at hm₁; rw [Finset.mem_Ioc] at hm₂; omega
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union hdisj, ih, hIcc, Finset.sum_insert hnotmem, add_comm]; congr 1
    simp only [Nat.add_sub_cancel]
    refine (Finset.sum_nbij (fun r ↦ L * q + r) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ioc]; exact ⟨by omega, by nlinarith⟩
    · intro r₁ _ r₂ _ heq; dsimp only at heq; omega
    · intro m hm
      rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      have hhi : m ≤ L * q + q := hm.2.trans_eq (by ring)
      exact ⟨m - L * q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩

private lemma norm_major_approx_cell_le {k P q u r : ℕ} (hq : 1 ≤ q)
    (hu1 : 1 ≤ u) (huP : u * q ≤ P) (hrq : r ≤ q) (a : ℤ) (β : ℝ) :
    ‖stdExp ((a : ℝ) * (r : ℝ) ^ k / q) * stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) -
      (q : ℂ)⁻¹ * stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), stdExp (β * γ ^ k)‖ ≤
      2 * Real.pi * k * |β| * (P : ℝ) ^ (k - 1) * q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hq)
  have hosc_cont : Continuous fun γ : ℝ ↦ stdExp (β * γ ^ k) := by fun_prop
  set a₀ : ℝ := (((u - 1) * q : ℕ) : ℝ); set b₀ : ℝ := ((u * q : ℕ) : ℝ)
  set m : ℕ := (u - 1) * q + r
  have hlen : b₀ - a₀ = q := by
    have hnat : u * q = (u - 1) * q + q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu1]
    dsimp [a₀, b₀]; rw [hnat]; push_cast; ring
  have hconst_int : stdExp (β * (m : ℝ) ^ k) =
      (q : ℂ)⁻¹ * ∫ _γ in a₀..b₀, stdExp (β * (m : ℝ) ^ k) := by
    rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_natCast,
      ← mul_assoc, inv_mul_cancel₀ hqC_ne, one_mul]
  have hrew : stdExp ((a : ℝ) * (r : ℝ) ^ k / q) * stdExp (β * (m : ℝ) ^ k) -
      (q : ℂ)⁻¹ * stdExp ((a : ℝ) * (r : ℝ) ^ k / q) * ∫ γ in a₀..b₀, stdExp (β * γ ^ k) =
      (q : ℂ)⁻¹ * stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in a₀..b₀, (stdExp (β * (m : ℝ) ^ k) - stdExp (β * γ ^ k)) := by
    nth_rw 1 [hconst_int]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hosc_cont.intervalIntegrable _ _)]; ring
  rw [hrew, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_stdExp, mul_one]
  have ha₀_le_b₀ : a₀ ≤ b₀ := by linarith
  have hm_lo : a₀ ≤ m := by dsimp [a₀, m]; exact_mod_cast Nat.le_add_right ((u - 1) * q) r
  have hm_hi : (m : ℝ) ≤ b₀ := by
    have : (u - 1) * q + r ≤ u * q :=
      (Nat.add_le_add_left hrq _).trans_eq
        (by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu1])
    dsimp [m, b₀]; exact_mod_cast this
  have hb₀_le_P : b₀ ≤ P := by dsimp [b₀]; exact_mod_cast huP
  have hpt_le : ∀ γ ∈ Set.uIoc a₀ b₀, ‖stdExp (β * (m : ℝ) ^ k) - stdExp (β * γ ^ k)‖ ≤
      2 * Real.pi * k * |β| * (P : ℝ) ^ (k - 1) * q := fun γ hγ ↦ by
    rw [Set.uIoc_of_le ha₀_le_b₀] at hγ; have hγ0 : 0 ≤ γ := (Nat.cast_nonneg _).trans hγ.1.le
    have hdiff_q : |(m : ℝ) - γ| ≤ q := abs_le.mpr ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    exact (norm_stdExp_sub_stdExp_le _ _).trans ((by rw [← mul_sub, abs_mul]; ring :
      _ = 2 * Real.pi * |β| * |(m : ℝ) ^ k - γ ^ k|).trans_le
      ((mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le (Nat.cast_nonneg m) (hm_hi.trans hb₀_le_P)
        hγ0 (hγ.2.trans hb₀_le_P) k).trans (mul_le_mul_of_nonneg_left hdiff_q (by positivity)))
        (by positivity)).trans_eq (by ring)))
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  rw [abs_of_nonneg (sub_nonneg.mpr ha₀_le_b₀), hlen] at hint_bound
  exact (mul_le_mul_of_nonneg_left hint_bound (by positivity)).trans_eq (by field_simp [hq_pos.ne'])

/-- Major-arc local approximation: on $\alpha = a/q + \beta$ ($q \ge 1$), the Weyl sum
$f_k(a/q + \beta; P)$ is approximated by $q^{-1} S_k(q, a)\, v_k(\beta; P)$ within
$q (2 + 2\pi k |\beta| P^k)$. -/
theorem norm_weylSum_sub_major_approx_le {k P q : ℕ} (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    ‖weylSum k P ((a : ℝ) / q + β) -
        (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β‖ ≤
      (q : ℝ) * (2 + 2 * Real.pi * k * |β| * (P : ℝ) ^ k) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; set L : ℕ := P / q
  have hLq_le : L * q ≤ P := Nat.div_mul_le_self P q
  have hrem_lt : P - L * q < q := by
    have hmod : P % q < q := Nat.mod_lt P hq
    have hdiv : q * (P / q) + P % q = P := Nat.div_add_mod P q
    have hcomm : q * (P / q) = L * q := Nat.mul_comm q L
    omega
  have hweyl_split : weylSum k P ((a : ℝ) / q + β) =
      (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
        stdExp ((a : ℝ) * (r : ℝ) ^ k / q) * stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k))) +
      ∑ m ∈ Finset.Ioc (L * q) P, stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k) := by
    rw [weylSum_def]
    have hunion : Finset.Icc 1 P = Finset.Icc 1 (L * q) ∪ Finset.Ioc (L * q) P := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (L * q)) (Finset.Ioc (L * q) P) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Icc] at hm₁; rw [Finset.mem_Ioc] at hm₂; omega
    rw [hunion, Finset.sum_union hdisj, sum_Icc_mul_blocks q L]; congr 1
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦
      stdExp_div_add_mul_pow k q u r hq a β
  have hosc_cont : Continuous fun γ : ℝ ↦ stdExp (β * γ ^ k) := by fun_prop
  have hosc_split : (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β =
      (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q, (q : ℂ)⁻¹ * stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), stdExp (β * γ ^ k)) +
      (q : ℂ)⁻¹ * completeModSum k q a * ∫ γ in ((L * q : ℕ) : ℝ)..(P : ℝ), stdExp (β * γ ^ k) := by
    rw [weylOscIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals
      (b := ((L * q : ℕ) : ℝ)) (hosc_cont.intervalIntegrable _ _)
      (hosc_cont.intervalIntegrable _ _), mul_add, intervalIntegral_blocks q L hosc_cont,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by rw [completeModSum_def, Finset.mul_sum, Finset.sum_mul]
  set M_err : ℂ := ∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
    (stdExp ((a : ℝ) * (r : ℝ) ^ k / q) * stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) -
      (q : ℂ)⁻¹ * stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), stdExp (β * γ ^ k))
  set R₁ : ℂ := ∑ m ∈ Finset.Ioc (L * q) P, stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k)
  set R₂ : ℂ := (q : ℂ)⁻¹ * completeModSum k q a *
    ∫ γ in ((L * q : ℕ) : ℝ)..(P : ℝ), stdExp (β * γ ^ k)
  have hdiff_eq : weylSum k P ((a : ℝ) / q + β) -
      (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β = M_err + R₁ - R₂ := by
    rw [hweyl_split, hosc_split]; dsimp [M_err, R₁, R₂]; simp only [Finset.sum_sub_distrib]; ring
  have hR₁_le : ‖R₁‖ ≤ q := by
    dsimp [R₁]
    exact (norm_sum_le _ _).trans ((by simp : _ ≤ ((P - L * q : ℕ) : ℝ)).trans
      (by exact_mod_cast hrem_lt.le))
  have hR₂_le : ‖R₂‖ ≤ q := by
    dsimp [R₂]
    have hmod_le : ‖(q : ℂ)⁻¹ * completeModSum k q a‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_completeModSum_le k q a) (by positivity)).trans_eq
        (inv_mul_cancel₀ hq_pos.ne')
    have hint_le : ‖∫ γ in ((L * q : ℕ) : ℝ)..(P : ℝ), stdExp (β * γ ^ k)‖ ≤ q := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := ((L * q : ℕ) : ℝ)) (b := (P : ℝ)) (f := fun γ ↦ stdExp (β * γ ^ k))
        fun γ _ ↦ (norm_stdExp _).le
      have hleR : ((L * q : ℕ) : ℝ) ≤ P := by exact_mod_cast hLq_le
      have hsubR : (P : ℝ) - ((L * q : ℕ) : ℝ) ≤ q := by
        rw [← Nat.cast_sub hLq_le]; exact_mod_cast hrem_lt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hleR)] at h1; linarith
    rw [norm_mul]
    exact (mul_le_mul hmod_le hint_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hM_le : ‖M_err‖ ≤ (q : ℝ) * (2 * Real.pi * k * |β| * (P : ℝ) ^ k) := by
    dsimp [M_err]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦
        norm_major_approx_cell_le hq (Finset.mem_Icc.mp hu).1
          ((Nat.mul_le_mul_right q (Finset.mem_Icc.mp hu).2).trans hLq_le)
          (Finset.mem_Icc.mp hr).2 a β))).trans ((by simp [mul_assoc] : _ =
            ((L * q : ℕ) : ℝ) * (2 * Real.pi * k * |β| * (P : ℝ) ^ (k - 1) * q)).trans_le ?_)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hPk : (P : ℝ) * (P : ℝ) ^ (k - 1) = (P : ℝ) ^ k := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using (pow_succ' (P : ℝ) (k - 1)).symm
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hLq_le : ((L * q : ℕ) : ℝ) ≤ P)
        (by positivity)).trans_eq (by rw [← hPk]; ring)
  rw [hdiff_eq]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hM_le hR₁_le) hR₂_le).trans_eq (by ring))

private lemma integral_rpow_neg_nat_eq {k : ℕ} (hk : 2 ≤ k) {δ b : ℝ}
    (hδ : 0 < δ) (hδb : δ ≤ b) :
    ∫ γ in δ..b, γ ^ (-(k : ℤ)) = (δ ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))) / ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ_ne : ∀ γ ∈ Set.Icc δ b, γ ≠ 0 := fun γ hγ ↦ (lt_of_lt_of_le hδ hγ.1).ne'
  set H : ℝ → ℝ := fun γ ↦ γ ^ (1 - (k : ℤ)) / (1 - (k : ℝ))
  have hH_cont : ContinuousOn H (Set.Icc δ b) :=
    (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ)).div_const _
  have hH_deriv : ∀ γ ∈ Set.Ioo δ b, HasDerivAt H (γ ^ (-(k : ℤ))) γ := fun γ hγ ↦ by
    have hz := (hasDerivAt_zpow (1 - (k : ℤ)) γ
      (Or.inl (lt_trans hδ hγ.1).ne')).div_const (1 - (k : ℝ))
    rwa [show (1 - (k : ℤ)) - 1 = -(k : ℤ) by omega,
      show ((1 - (k : ℤ) : ℤ) : ℝ) = 1 - (k : ℝ) by push_cast; ring,
      mul_div_cancel_left₀ _ (by linarith : (1 - (k : ℝ)) ≠ 0)] at hz
  have hint : IntervalIntegrable (fun γ : ℝ ↦ γ ^ (-(k : ℤ))) MeasureTheory.volume δ b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδb).mpr
      (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ)).integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδb hH_cont hH_deriv hint]; dsimp [H]
  have h1 : (1 - (k : ℝ)) ≠ 0 := by linarith
  have h2 : ((k : ℝ) - 1) ≠ 0 := by linarith
  field_simp [h1, h2]; ring

private lemma norm_integral_stdExp_pow_Icc_le {k : ℕ} (hk : 2 ≤ k) {β δ b : ℝ}
    (hβ : β ≠ 0) (hδ : 0 < δ) (hδb : δ ≤ b) :
    ‖∫ γ in δ..b, stdExp (β * γ ^ k)‖ ≤ δ ^ (1 - (k : ℤ)) / (Real.pi * |β| * k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set D : ℝ := 2 * Real.pi * β * k
  have hDC_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ) hk_ne)
  set c : ℂ := -Complex.I / (D : ℂ)
  have hc_norm : ‖c‖ = 1 / (2 * Real.pi * |β| * k) := by
    dsimp [c, D]
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos hk_pos]
  set F : ℝ → ℂ := fun γ ↦ c * ((γ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * stdExp (β * γ ^ k)
  set G : ℝ → ℂ := fun γ ↦ c * ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) * stdExp (β * γ ^ k)
  have hγ_ne : ∀ γ ∈ Set.Icc δ b, γ ≠ 0 := fun γ hγ ↦ (lt_of_lt_of_le hδ hγ.1).ne'
  have hF_cont : ContinuousOn F (Set.Icc δ b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ)))).mul (by fun_prop)
  have hG_cont : ContinuousOn G (Set.Icc δ b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ))))).mul
      (by fun_prop)
  have hF_deriv : ∀ γ ∈ Set.Ioo δ b, HasDerivAt F (G γ + stdExp (β * γ ^ k)) γ := fun γ hγ ↦ by
    have hγ_pos : 0 < γ := lt_trans hδ hγ.1
    have hzpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - (k : ℤ))) ((1 - (k : ℝ)) * γ ^ (-(k : ℤ))) γ := by
      have hz := hasDerivAt_zpow (1 - (k : ℤ)) γ (Or.inl hγ_pos.ne')
      rwa [show (1 - (k : ℤ)) - 1 = -(k : ℤ) by omega,
        show ((1 - (k : ℤ) : ℤ) : ℝ) = 1 - (k : ℝ) by push_cast; ring] at hz
    have hzC : HasDerivAt (fun t : ℝ ↦ ((t ^ (1 - (k : ℤ)) : ℝ) : ℂ))
        ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) γ := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := γ ^ (1 - (k : ℤ)))).scomp γ hzpow
      have hd1 : ((1 - (k : ℝ)) * γ ^ (-(k : ℤ))) • Complex.ofRealCLM 1 =
          ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) := by
        rw [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
      have hf1 : (⇑Complex.ofRealCLM ∘ fun t : ℝ ↦ t ^ (1 - (k : ℤ))) =
          fun t : ℝ ↦ ((t ^ (1 - (k : ℤ)) : ℝ) : ℂ) := rfl
      rwa [hf1, hd1] at h1
    have hpoly : HasDerivAt (fun t : ℝ ↦ β * t ^ k) (β * ((k : ℝ) * γ ^ (k - 1))) γ :=
      (hasDerivAt_pow k γ).const_mul β
    have hexp : HasDerivAt (fun t : ℝ ↦ stdExp (β * t ^ k))
        (((β * ((k : ℝ) * γ ^ (k - 1)) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * stdExp (β * γ ^ k))) γ := by
      simpa only [Function.comp_def, Complex.real_smul] using
        (hasDerivAt_stdExp (β * γ ^ k)).scomp γ hpoly
    have hzpow_cancel : γ ^ (1 - (k : ℤ)) * γ ^ (k - 1) = 1 := by
      rw [← zpow_natCast γ (k - 1), ← zpow_add₀ hγ_pos.ne',
        show (1 - (k : ℤ)) + ((k - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    have hc_cancel : c * (2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) = 1 := by
      dsimp [c]; rw [div_mul_eq_mul_div, show (-Complex.I) * (2 * Real.pi * Complex.I * (β : ℂ) *
        (k : ℂ)) = (D : ℂ) by dsimp [D]; push_cast; linear_combination -2 * Real.pi * β * k *
        Complex.I_sq, div_self hDC_ne]
    have hd_prod : c * ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) * stdExp (β * γ ^ k) +
        c * ((γ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * (((β * ((k : ℝ) * γ ^ (k - 1)) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * stdExp (β * γ ^ k))) = G γ + stdExp (β * γ ^ k) := by
      dsimp [G]
      rw [show c * ((γ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * (((β * ((k : ℝ) * γ ^ (k - 1)) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * stdExp (β * γ ^ k))) =
          (c * (2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ))) *
            (((γ ^ (1 - (k : ℤ)) * γ ^ (k - 1) : ℝ)) : ℂ) * stdExp (β * γ ^ k) by push_cast; ring,
        hc_cancel, hzpow_cancel]; simp
    exact hd_prod ▸ (hzC.const_mul c).mul hexp
  have hint_G : IntervalIntegrable G MeasureTheory.volume δ b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδb).mpr hG_cont.integrableOn_Icc
  have hint_exp : IntervalIntegrable (fun γ : ℝ ↦ stdExp (β * γ ^ k)) MeasureTheory.volume δ b :=
    (by fun_prop : Continuous fun γ : ℝ ↦ stdExp (β * γ ^ k)).intervalIntegrable δ b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδb hF_cont hF_deriv
    (hint_G.add hint_exp)
  rw [intervalIntegral.integral_add hint_G hint_exp] at hFTC
  have heq : ∫ γ in δ..b, stdExp (β * γ ^ k) = F b - F δ - ∫ γ in δ..b, G γ := by
    linear_combination hFTC
  have hF_norm : ∀ x > (0 : ℝ), ‖F x‖ = x ^ (1 - (k : ℤ)) / (2 * Real.pi * |β| * k) := fun x hx ↦ by
    dsimp [F]
    rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hx _), norm_stdExp, mul_one, one_div_mul_eq_div]
  have hdenom_ne : Real.pi * |β| * (k : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hβ)) hk_ne
  have hintG_le : ‖∫ γ in δ..b, G γ‖ ≤
      (δ ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))) / (2 * Real.pi * |β| * k) := by
    calc ‖∫ γ in δ..b, G γ‖
        ≤ ∫ γ in δ..b, ‖G γ‖ := intervalIntegral.norm_integral_le_integral_norm hδb
      _ = ∫ γ in δ..b, (((k : ℝ) - 1) / (2 * Real.pi * |β| * k) * γ ^ (-(k : ℤ))) := by
          refine intervalIntegral.integral_congr fun γ hγ ↦ ?_
          rw [Set.uIcc_of_le hδb] at hγ; dsimp [G]
          rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs, norm_stdExp,
            mul_one, abs_mul, abs_of_pos (zpow_pos (lt_of_lt_of_le hδ hγ.1) _),
            show |1 - (k : ℝ)| = (k : ℝ) - 1 by rw [abs_sub_comm, abs_of_pos hk1_pos]]; ring
      _ = (δ ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))) / (2 * Real.pi * |β| * k) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow_neg_nat_eq hk hδ hδb]
          field_simp [hk1_pos.ne', hdenom_ne]
  rw [heq]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  rw [hF_norm b (lt_of_lt_of_le hδ hδb), hF_norm δ hδ]
  exact (add_le_add le_rfl hintG_le).trans_eq (by field_simp [hdenom_ne]; ring)

/-- Van der Corput decay bound $|v_k(\beta; P)| \le \min(P, 2|\beta|^{-1/k})$ for $k \ge 2$ and
$\beta \ne 0$. -/
theorem norm_weylOscIntegral_le {k P : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : β ≠ 0) :
    ‖weylOscIntegral k P β‖ ≤ min (P : ℝ) (2 * |β| ^ (-(1 / (k : ℝ)))) := by
  have htriv : ‖weylOscIntegral k P β‖ ≤ (P : ℝ) := by
    rw [weylOscIntegral_def]; have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := (0 : ℝ)) (b := (P : ℝ)) (f := fun γ ↦ stdExp (β * γ ^ k)) fun γ _ ↦ (norm_stdExp _).le
    simpa [abs_of_nonneg hP0] using h1
  refine le_min htriv ?_
  set δ : ℝ := |β| ^ (-(1 / (k : ℝ))); have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hβ_pos _; rcases le_or_gt (P : ℝ) δ with hPδ | hδP
  · linarith
  · have hcont : Continuous fun γ : ℝ ↦ stdExp (β * γ ^ k) := by fun_prop
    rw [weylOscIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals (b := δ)
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ P)]
    have hfirst : ‖∫ γ in (0 : ℝ)..δ, stdExp (β * γ ^ k)‖ ≤ δ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := (0 : ℝ)) (b := δ) (f := fun γ ↦ stdExp (β * γ ^ k)) fun γ _ ↦ (norm_stdExp _).le
      simpa [abs_of_pos hδ_pos] using h1
    have hsecond := norm_integral_stdExp_pow_Icc_le hk hβ hδ_pos hδP.le
    have hk_pos : (0 : ℝ) < k := by positivity
    have hδ_zpow : δ ^ (1 - (k : ℤ)) = δ * |β| := by
      rw [show (1 - (k : ℤ) : ℤ) = 1 + -(k : ℤ) by omega, zpow_add₀ hδ_pos.ne', zpow_one, zpow_neg,
        zpow_natCast]
      have hpow_k : δ ^ k = |β|⁻¹ := by
        dsimp [δ]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hβ_pos.le,
          show -(1 / (k : ℝ)) * (k : ℝ) = -1 by field_simp [hk_pos.ne'], Real.rpow_neg_one]
      rw [hpow_k, inv_inv]
    have hquot_le : δ ^ (1 - (k : ℤ)) / (Real.pi * |β| * k) ≤ δ := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [hδ_zpow, show (δ * |β|) / (Real.pi * |β| * k) = δ / (Real.pi * k) by
        field_simp [hβ_pos.ne', Real.pi_ne_zero, hk_pos.ne']]
      exact div_le_self hδ_pos.le (by nlinarith [Real.two_le_pi])
    exact (norm_add_le _ _).trans ((add_le_add hfirst (hsecond.trans hquot_le)).trans_eq (by ring))

end CircleMethod
