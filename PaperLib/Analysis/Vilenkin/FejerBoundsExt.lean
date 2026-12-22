module

public import PaperLib.Analysis.Vilenkin.FejerMeanKernel

/-!
# Dyadic-Radix Fejér Kernel Majorization and Uniform $L^1$ Bounds

This module proves the dyadic-radix pointwise majorization of the Vilenkin--Fejér kernels
`K_n` by radix-scale kernels `K_{M_A}` under a boundedness assumption `m_k ≤ M`, establishes
uniform $L^1(G_m)$ bounds for both `K_{M_A}` and all `K_n`, and deduces uniform
$L^\infty \to L^\infty$ boundedness of the Vilenkin--Fejér means `fejerMean`.

## Main declarations

- `Vilenkin.upperTrunc`: upper radix truncations `n^{(A)} = ∑_{j ≥ A} n_j M_j` with unfolding,
  vanishing, step-recurrence, and divisibility lemmas.
- `Vilenkin.mul_fejerMeanKernel_eq_block_sum`: exact block decomposition of `n * K_n(x)` along the
  base-`m` expansion of `n`.
- `Vilenkin.fejerMajorantConst`, `Vilenkin.mul_norm_fejerMeanKernel_le_add_one`,
  `Vilenkin.mul_norm_fejerMeanKernel_le`: pointwise majorization of `n * ‖K_n(x)‖` by
  `∑_{A ≤ |n|} M_A * ‖K_{M_A}(x)‖`.
- `Vilenkin.integral_norm_fejerMeanKernel_radix_le`,
  `Vilenkin.lintegral_norm_fejerMeanKernel_radix_le`, `Vilenkin.fejerL1Const`,
  `Vilenkin.integral_norm_fejerMeanKernel_le`,
  `Vilenkin.lintegral_norm_fejerMeanKernel_le`, `Vilenkin.exists_integral_norm_fejerMeanKernel_le`:
  uniform $L^1(G_m)$ bounds for `K_{M_A}` and all `K_n`.
- `Vilenkin.norm_fejerMean_le_of_ae_bound`, `Vilenkin.norm_fejerMean_le_of_bound`: uniform
  $L^\infty \to L^\infty$ boundedness of `Vilenkin.fejerMean`.

## References

* George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*, arXiv:1410.6416 (2014)
  (source licensed under CC-PDDC).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Real

namespace Vilenkin

open PaperLib.Vilenkin

private lemma hm_pos' {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero' {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos' hm k).ne'⟩

/-! ### Section 1: Upper radix truncations and block decomposition of `n * K_n` -/

/-- Upper radix truncation `n^{(A)} = ∑_{j ≥ A} n_j M_j` of `n : ℕ`. -/
def upperTrunc (m : ℕ → ℕ) (n A : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico A (length m n + 1), digit m n j * radix m j

/-- Definitional unfolding of `Vilenkin.upperTrunc`. -/
theorem upperTrunc_def (m : ℕ → ℕ) (n A : ℕ) :
    upperTrunc m n A =
      ∑ j ∈ Finset.Ico A (length m n + 1), digit m n j * radix m j := rfl

/-- Upper truncation of `0` vanishes identically. -/
@[simp, grind =]
theorem upperTrunc_zero_left (m : ℕ → ℕ) (A : ℕ) : upperTrunc m 0 A = 0 := by
  simp [upperTrunc_def]

/-- Upper truncation above `length m n` vanishes. -/
@[simp, grind =]
theorem upperTrunc_self_succ (m : ℕ → ℕ) (n : ℕ) :
    upperTrunc m n (length m n + 1) = 0 := by
  simp [upperTrunc_def]

/-- Evaluating `upperTrunc` at `A = 0` recovers `n`. -/
theorem upperTrunc_zero_right {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    upperTrunc m n 0 = n := by
  rw [upperTrunc_def, Nat.Ico_zero_eq_range]
  exact sum_digit_mul_radix_length hm n

/-- `upperTrunc` vanishes above the Vilenkin length `|n|`. -/
theorem upperTrunc_eq_zero_of_length_lt (m : ℕ → ℕ) {n A : ℕ} (hA : length m n < A) :
    upperTrunc m n A = 0 := by
  rw [upperTrunc_def, Finset.Ico_eq_empty_of_le hA, Finset.sum_empty]

/-- Step recurrence `n^{(A)} = n^{(A + 1)} + n_A M_A`. -/
theorem upperTrunc_eq_add_mul {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n A : ℕ) :
    upperTrunc m n A = upperTrunc m n (A + 1) + digit m n A * radix m A := by
  by_cases hA : A ≤ length m n
  · rw [upperTrunc_def, upperTrunc_def, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hA),
      add_comm]
  · push Not at hA
    rw [upperTrunc_eq_zero_of_length_lt m hA,
      upperTrunc_eq_zero_of_length_lt m (Nat.lt_succ_of_lt hA),
      digit_eq_zero_of_length_lt hm hA, zero_mul, add_zero]

/-- `M_A` divides `n^{(A)}` for all `n, A : ℕ`. -/
theorem radix_dvd_upperTrunc (m : ℕ → ℕ) (n A : ℕ) :
    radix m A ∣ upperTrunc m n A := by
  rw [upperTrunc_def]
  exact Finset.dvd_sum fun _ hj ↦
    dvd_mul_of_dvd_right (radix_dvd_of_le m (Finset.mem_Ico.mp hj).1) _

private theorem sum_range_mul_eq' {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ k ∈ Finset.range (a * b), f k =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem two_mul_sum_range_id' (n : ℕ) : 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ k => simp; ring

private theorem block_sum_range_eq {α : Type*} [AddCommMonoid α] {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range n, f k =
      ∑ A ∈ Finset.range (length m n + 1),
        ∑ j ∈ Finset.range (digit m n A * radix m A),
          f (upperTrunc m n (A + 1) + j) := by
  have hgen : ∀ B : ℕ, ∑ k ∈ Finset.range n, f k =
      (∑ A ∈ Finset.range B, ∑ j ∈ Finset.range (digit m n A * radix m A),
        f (upperTrunc m n (A + 1) + j)) +
        ∑ k ∈ Finset.range (upperTrunc m n B), f k := fun B ↦ by
    induction B with
    | zero => simp [upperTrunc_zero_right hm n]
    | succ B ih =>
      rw [ih, Finset.sum_range_succ, add_assoc]
      congr 1; rw [upperTrunc_eq_add_mul hm n B, Finset.sum_range_add, add_comm]
  have htop := hgen (length m n + 1)
  rwa [upperTrunc_self_succ, Finset.range_zero, Finset.sum_empty, add_zero] at htop

/-- Exact block decomposition of `n * K_n(x)` along the base-`m` expansion of `n`. -/
theorem mul_fejerMeanKernel_eq_block_sum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    (n : ℂ) * fejerMeanKernel m n x =
      ∑ A ∈ Finset.range (length m n + 1),
        ∑ u ∈ Finset.range (digit m n A),
          ((radix m A : ℂ) *
              dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x +
            vilenkinFun m (upperTrunc m n (A + 1) + u * radix m A) x *
              (radix m A : ℂ) * fejerMeanKernel m (radix m A) x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [length_zero hm]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [fejerMeanKernel_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
    block_sum_range_eq hm n (fun k ↦ dirichletKernel m k x)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [sum_range_mul_eq']
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  obtain ⟨q, hq⟩ := radix_dvd_upperTrunc m n (A + 1)
  have htrunc : upperTrunc m n (A + 1) = (q * m A) * radix m A := by
    rw [hq, radix_succ]; ring
  have hterm : ∀ b ∈ Finset.range (radix m A), dirichletKernel m
        (upperTrunc m n (A + 1) + (u * radix m A + b)) x =
      dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x +
        vilenkinFun m (upperTrunc m n (A + 1) + u * radix m A) x * dirichletKernel m b x :=
    fun b hb ↦ by
      have h1 : upperTrunc m n (A + 1) + (u * radix m A + b) =
          (q * m A + u) * radix m A + b := by rw [htrunc]; ring
      have h2 : upperTrunc m n (A + 1) + u * radix m A =
          (q * m A + u) * radix m A := by rw [htrunc]; ring
      rw [h1, h2, dirichletKernel_mul_radix_add hm A (q * m A + u)
        (Finset.mem_range.mp hb).le x]
  have hMne : (radix m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos' hm) A)
  have hK : ∑ b ∈ Finset.range (radix m A), dirichletKernel m b x =
      (radix m A : ℂ) * fejerMeanKernel m (radix m A) x := by
    rw [fejerMeanKernel_def, ← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, hK]
  ring

/-! ### Section 2: Dyadic-radix Fejér kernel majorization -/

private theorem norm_dirichletKernel_mul_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (B : ℕ)
    {u : ℕ} (hu : u ≤ m B) (x : Group m) :
    ‖dirichletKernel m (u * radix m B) x‖ ≤ (u : ℝ) * ‖dirichletKernel m (radix m B) x‖ := by
  rw [dirichletKernel_mul_radix hm hu x, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ v ∈ Finset.range u, rademacher m B x ^ v‖
      ≤ ∑ v ∈ Finset.range u, ‖rademacher m B x ^ v‖ := norm_sum_le _ _
    _ = (u : ℝ) := by simp [norm_rademacher]

private theorem norm_dirichletKernel_upperTrunc_add_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (x : Group m) (d : ℕ) :
    ∀ B r : ℕ, length m n + 1 ≤ B + d → r < radix m B →
      ‖dirichletKernel m (upperTrunc m n B + r) x‖ ≤
        (∑ j ∈ Finset.Ico B (B + d), ‖dirichletKernel m (digit m n j * radix m j) x‖) +
          ‖dirichletKernel m r x‖ := by
  induction d with
  | zero =>
    intro B r hlen _
    rw [upperTrunc_eq_zero_of_length_lt m (by omega), zero_add, Nat.add_zero,
      Finset.Ico_self, Finset.sum_empty, zero_add]
  | succ d ih =>
    intro B r hlen hr
    have hr' : digit m n B * radix m B + r < radix m (B + 1) := by
      have hle : (digit m n B + 1) * radix m B ≤ m B * radix m B :=
        Nat.mul_le_mul_right _ (digit_lt (hm_pos' hm B) n)
      rw [radix_succ]; linarith
    have hstep := ih (B + 1) (digit m n B * radix m B + r) (by omega) hr'
    have hsplit : ‖dirichletKernel m (digit m n B * radix m B + r) x‖ ≤
        ‖dirichletKernel m (digit m n B * radix m B) x‖ + ‖dirichletKernel m r x‖ := by
      rw [dirichletKernel_mul_radix_add hm B (digit m n B) hr.le x]
      calc _ ≤ ‖dirichletKernel m (digit m n B * radix m B) x‖ +
              ‖vilenkinFun m (digit m n B * radix m B) x * dirichletKernel m r x‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_vilenkinFun, one_mul]
    rw [show upperTrunc m n B + r = upperTrunc m n (B + 1) + (digit m n B * radix m B + r) by
        rw [upperTrunc_eq_add_mul hm n B]; ring,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : B < B + (d + 1)),
      show B + (d + 1) = B + 1 + d by omega]
    linarith

private theorem norm_dirichletKernel_block_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n A u : ℕ}
    (hA : A ≤ length m n) (hu : u < digit m n A) (x : Group m) :
    ‖dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x‖ ≤
      (∑ B ∈ Finset.Ico (A + 1) (length m n + 1),
        (digit m n B : ℝ) * ‖dirichletKernel m (radix m B) x‖) +
        (u : ℝ) * ‖dirichletKernel m (radix m A) x‖ := by
  have hu_lt : u < m A := hu.trans (digit_lt (hm_pos' hm A) n)
  have hr_lt : u * radix m A < radix m (A + 1) := by
    rw [radix_succ]; exact Nat.mul_lt_mul_of_pos_right hu_lt (radix_pos (hm_pos' hm) A)
  have h1 := norm_dirichletKernel_upperTrunc_add_le hm n x (length m n - A)
    (A + 1) (u * radix m A) (by omega) hr_lt
  rw [show A + 1 + (length m n - A) = length m n + 1 by omega] at h1
  have hsum : ∑ B ∈ Finset.Ico (A + 1) (length m n + 1),
        ‖dirichletKernel m (digit m n B * radix m B) x‖ ≤
      ∑ B ∈ Finset.Ico (A + 1) (length m n + 1),
        (digit m n B : ℝ) * ‖dirichletKernel m (radix m B) x‖ :=
    Finset.sum_le_sum fun B _ ↦
      norm_dirichletKernel_mul_radix_le hm B (digit_lt (hm_pos' hm B) n).le x
  have hu_b := norm_dirichletKernel_mul_radix_le hm A hu_lt.le x
  linarith

private theorem radix_mul_norm_dirichlet_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {L B : ℕ}
    (hB1 : 1 ≤ B) (hBL : B ≤ L) (x : Group m) :
    (radix m B : ℝ) * ‖dirichletKernel m (radix m B) x‖ ≤
      4 * (radix m B : ℝ) * ‖fejerMeanKernel m (radix m B) x‖ +
        if B < L then (radix m (B + 1) : ℝ) * ‖fejerMeanKernel m (radix m (B + 1)) x‖ else 0 := by
  by_cases hxB : x ∈ zeroCylinder m B
  · rw [dirichletKernel_radix_of_mem hm hxB, Complex.norm_natCast]
    by_cases hcond : B = L ∨ x ∈ zeroCylinder m (B + 1)
    · have h4 := radix_sq_div_four_le_of_mem hm hB1 hxB
      have hnn : 0 ≤ if B < L then
          (radix m (B + 1) : ℝ) * ‖fejerMeanKernel m (radix m (B + 1)) x‖ else 0 := by
        split_ifs <;> positivity
      nlinarith
    · push Not at hcond
      have hBL_lt : B < L := lt_of_le_of_ne hBL hcond.1
      have hnt : x B ≠ 0 := fun h0 ↦ hcond.2 (mem_zeroCylinder_iff.2 fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkB | rfl
        · exact mem_zeroCylinder_iff.1 hxB k hkB
        · exact h0)
      have hnorm : ‖fejerMeanKernel m (radix m (B + 1)) x‖ =
          (radix m B : ℝ) / ‖1 - rademacher m B x‖ := by
        rw [fejerMeanKernel_radix_of_mem_sub hm (Nat.lt_succ_self B) hxB hnt (by
          rw [mem_zeroCylinder_iff]; intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkB | rfl
          · simp [basisElem_apply_of_ne m hkB.ne, mem_zeroCylinder_iff.1 hxB k hkB]
          · have : NeZero (m k) := hm_neZero' hm k
            rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_self, nsmul_eq_mul, mul_one,
              ZMod.natCast_zmod_val, sub_self]),
          norm_div, Complex.norm_natCast]
      have hden_pos : 0 < ‖1 - rademacher m B x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
        have : NeZero (m B) := hm_neZero' hm B
        rw [rademacher_eq_stdAddChar]
        intro h1
        exact hnt (ZMod.injective_stdAddChar (h1.symm.trans (AddChar.map_zero_eq_one _).symm))))
      have hK_ge : (radix m B : ℝ) / 2 ≤ ‖fejerMeanKernel m (radix m (B + 1)) x‖ := by
        rw [hnorm]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
          (norm_one_sub_rademacher_le_two m B x)
      have hM_ge : 2 * (radix m B : ℝ) ≤ (radix m (B + 1) : ℝ) := by
        rw [radix_succ, Nat.cast_mul]
        have hmB : (2 : ℝ) ≤ (m B : ℝ) := by exact_mod_cast hm B
        nlinarith [Nat.cast_nonneg (α := ℝ) (radix m B)]
      have hsq : (radix m B : ℝ) * (radix m B : ℝ) ≤
          (radix m (B + 1) : ℝ) * ‖fejerMeanKernel m (radix m (B + 1)) x‖ :=
        calc _ = (2 * (radix m B : ℝ)) * ((radix m B : ℝ) / 2) := by ring
          _ ≤ _ := mul_le_mul hM_ge hK_ge (by positivity) (by positivity)
      simp only [hBL_lt, ↓reduceIte]
      have hnn : 0 ≤ 4 * (radix m B : ℝ) * ‖fejerMeanKernel m (radix m B) x‖ := by positivity
      linarith
  · rw [dirichletKernel_radix_of_notMem hm hxB, norm_zero, mul_zero]
    split_ifs <;> positivity

/-- Explicit dyadic-radix Fejér majorant constant `M + 5 M^2`. -/
def fejerMajorantConst (M : ℕ) : ℝ := (M : ℝ) + 5 * (M : ℝ) ^ 2

/-- Definitional unfolding of `Vilenkin.fejerMajorantConst`. -/
theorem fejerMajorantConst_def (M : ℕ) :
    fejerMajorantConst M = (M : ℝ) + 5 * (M : ℝ) ^ 2 := rfl

/-- Positivity of `fejerMajorantConst M` for `0 < M`. -/
theorem fejerMajorantConst_pos {M : ℕ} (hM : 0 < M) : 0 < fejerMajorantConst M := by
  rw [fejerMajorantConst_def]
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  positivity

/-- Nonnegativity of `fejerMajorantConst M`. -/
theorem fejerMajorantConst_nonneg (M : ℕ) : 0 ≤ fejerMajorantConst M := by
  rw [fejerMajorantConst_def]; positivity

private theorem sum_range_Ico_mul_swap (K : ℕ) (f g : ℕ → ℝ) :
    ∑ A ∈ Finset.range K, f A * ∑ B ∈ Finset.Ico (A + 1) K, g B =
      ∑ B ∈ Finset.range K, (∑ A ∈ Finset.range B, f A) * g B := by
  have hL : ∀ A ∈ Finset.range K, f A * ∑ B ∈ Finset.Ico (A + 1) K, g B =
      ∑ B ∈ Finset.range K, if A < B then f A * g B else 0 := fun A _ ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun B _ ↦ rfl
    ext B; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBK := Finset.mem_range.mp hB
  rw [← Finset.sum_filter, show (Finset.range K).filter (fun A ↦ A < B) = Finset.range B by
    ext A; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_mul]

private theorem sum_succ_radix_fejer_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (L : ℕ) (x : Group m) :
    ∑ k ∈ Finset.range L, (radix m (k + 1) : ℝ) * ‖dirichletKernel m (radix m (k + 1)) x‖ ≤
      5 * ∑ A ∈ Finset.range (L + 1), (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
  let g : ℕ → ℝ := fun A ↦ (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖
  have hterm : ∀ k ∈ Finset.range L, (radix m (k + 1) : ℝ) *
        ‖dirichletKernel m (radix m (k + 1)) x‖ ≤
      4 * g (k + 1) + if k + 1 < L then g (k + 2) else 0 := fun k hk ↦ by
    simpa only [g, mul_assoc] using
      radix_mul_norm_dirichlet_le hm (Nat.succ_pos k) (Finset.mem_range.mp hk) x
  have hsum1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum1
  have h0_nn : 0 ≤ g 0 := by dsimp [g]; positivity
  have h1 : ∑ k ∈ Finset.range L, 4 * g (k + 1) ≤ 4 * ∑ A ∈ Finset.range (L + 1), g A := by
    rw [← Finset.mul_sum, Finset.sum_range_succ']; linarith
  have h2 : ∑ k ∈ Finset.range L, (if k + 1 < L then g (k + 2) else 0) ≤
      ∑ A ∈ Finset.range (L + 1), g A := by
    cases L with
    | zero => simp [h0_nn]
    | succ L' =>
      have hlast : (if L' + 1 < L' + 1 then g (L' + 2) else 0) = 0 := by
        split_ifs with h
        · exact absurd h (lt_irrefl _)
        · rfl
      have hmid : ∀ k ∈ Finset.range L',
          (if k + 1 < L' + 1 then g (k + 2) else 0) = g (k + 2) := fun k hk ↦ by
        split_ifs with hlt
        · rfl
        · exfalso; have := Finset.mem_range.mp hk; omega
      have hdrop : ∑ k ∈ Finset.range (L' + 1), (if k + 1 < L' + 1 then g (k + 2) else 0) =
          ∑ k ∈ Finset.range L', g (k + 2) := by
        rw [Finset.sum_range_succ, hlast, add_zero]; exact Finset.sum_congr rfl hmid
      rw [hdrop, Finset.sum_range_succ' g (L' + 1), Finset.sum_range_succ' (fun k ↦ g (k + 1)) L']
      have h1_nn : 0 ≤ g 1 := by dsimp [g]; positivity
      linarith
  change _ ≤ 5 * ∑ A ∈ Finset.range (L + 1), g A; linarith

private theorem sum_range_digit_mul_radix_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (B n : ℕ) :
    ∑ A ∈ Finset.range B, digit m n A * radix m A < radix m B := by
  have hdiv : n % radix m B < radix m B := Nat.mod_lt n (radix_pos (hm_pos' hm) B)
  have heq : ∑ A ∈ Finset.range B, digit m n A * radix m A = n % radix m B := by
    have hcongr : ∑ A ∈ Finset.range B, digit m n A * radix m A =
        ∑ A ∈ Finset.range B, digit m (n % radix m B) A * radix m A := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAB : A < B := Finset.mem_range.mp hA
      obtain ⟨t, ht⟩ := radix_dvd_of_le m (Nat.succ_le_of_lt hAB)
      have hmul : radix m B = (t * m A) * radix m A := by rw [ht, radix_succ]; ring
      have hmod : n = (n / radix m B) * radix m B + n % radix m B := by
        rw [mul_comm]; exact (Nat.div_add_mod n (radix m B)).symm
      rw [digit_def, digit_def]
      conv_lhs =>
        rw [hmod, hmul, ← mul_assoc (n / (t * m A * radix m A)) (t * m A) (radix m A),
          add_comm, Nat.add_mul_div_right _ _ (radix_pos (hm_pos' hm) A),
          ← mul_assoc (n / (t * m A * radix m A)) t (m A), Nat.add_mul_mod_self_right, ← hmul]
    rw [hcongr, sum_digit_mul_radix_eq (hm_pos' hm) hdiv]
  omega

private theorem sum_range_block_dirichlet_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) (x : Group m) :
    ∑ A ∈ Finset.range (length m n + 1),
      ∑ u ∈ Finset.range (digit m n A), (radix m A : ℝ) *
        ‖dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x‖ ≤
      (M : ℝ) ^ 2 / 2 + (5 / 2 : ℝ) * (M : ℝ) ^ 2 *
        ∑ A ∈ Finset.range (length m n + 1),
          (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
  set L := length m n
  let dD : ℕ → ℝ := fun B ↦ (digit m n B : ℝ) * ‖dirichletKernel m (radix m B) x‖
  let dM : ℕ → ℝ := fun A ↦ (digit m n A : ℝ) * (radix m A : ℝ)
  have h1 : ∑ A ∈ Finset.range (L + 1), ∑ u ∈ Finset.range (digit m n A),
        (radix m A : ℝ) * ‖dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x‖ ≤
      ∑ A ∈ Finset.range (L + 1), ((radix m A : ℝ) * (∑ u ∈ Finset.range (digit m n A), (u : ℝ)) *
          ‖dirichletKernel m (radix m A) x‖ +
        dM A * ∑ B ∈ Finset.Ico (A + 1) (L + 1), dD B) := by
    refine Finset.sum_le_sum fun A hA ↦ ?_
    have hAL := Nat.le_of_lt_succ (Finset.mem_range.mp hA)
    have hu_le : ∀ u ∈ Finset.range (digit m n A), (radix m A : ℝ) *
          ‖dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x‖ ≤
        (radix m A : ℝ) * ((u : ℝ) * ‖dirichletKernel m (radix m A) x‖) +
          (radix m A : ℝ) * ∑ B ∈ Finset.Ico (A + 1) (L + 1), dD B := fun u hu ↦ by
      have hb := norm_dirichletKernel_block_le hm hAL (Finset.mem_range.mp hu) x
      nlinarith [Nat.cast_nonneg (α := ℝ) (radix m A)]
    calc _ ≤ ∑ u ∈ Finset.range (digit m n A), _ := Finset.sum_le_sum hu_le
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
  rw [Finset.sum_add_distrib, sum_range_Ico_mul_swap, ← Finset.sum_add_distrib] at h1
  have h2 : ∑ B ∈ Finset.range (L + 1), ((radix m B : ℝ) *
          (∑ u ∈ Finset.range (digit m n B), (u : ℝ)) * ‖dirichletKernel m (radix m B) x‖ +
          (∑ A ∈ Finset.range B, dM A) * dD B) ≤
      ((M : ℝ) ^ 2 / 2) * ∑ B ∈ Finset.range (L + 1),
        (radix m B : ℝ) * ‖dirichletKernel m (radix m B) x‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    have hrem : ∑ A ∈ Finset.range B, dM A ≤ (radix m B : ℝ) := by
      have hlt := sum_range_digit_mul_radix_lt hm B n
      simpa [dM] using show ((∑ A ∈ Finset.range B, digit m n A * radix m A : ℕ) : ℝ) ≤
        (radix m B : ℝ) from by exact_mod_cast hlt.le
    have hdig : digit m n B + 1 ≤ M := (digit_lt (hm_pos' hm B) n).trans_le (hM B)
    have hcoef : (∑ u ∈ Finset.range (digit m n B), (u : ℝ)) + (digit m n B : ℝ) ≤
        (M : ℝ) ^ 2 / 2 := by
      have hnat : 2 * (∑ u ∈ Finset.range (digit m n B), u + digit m n B) ≤ M * M := by
        rw [mul_add, two_mul_sum_range_id']
        cases hd : digit m n B with
        | zero => simp
        | succ d =>
          rw [Nat.add_sub_cancel]
          calc (d + 1) * d + 2 * (d + 1) = (d + 1) * (d + 2) := by ring
            _ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      have hreal : (2 : ℝ) * ((∑ u ∈ Finset.range (digit m n B), (u : ℝ)) + (digit m n B : ℝ)) ≤
          (M : ℝ) ^ 2 := by rw [sq]; simpa using (Nat.cast_le (α := ℝ)).mpr hnat
      linarith
    have hnorm_nn : 0 ≤ ‖dirichletKernel m (radix m B) x‖ := norm_nonneg _
    have hd_nn : 0 ≤ (digit m n B : ℝ) := Nat.cast_nonneg _
    dsimp [dD]
    calc _ ≤ (radix m B : ℝ) * (∑ u ∈ Finset.range (digit m n B), (u : ℝ)) *
            ‖dirichletKernel m (radix m B) x‖ +
          (radix m B : ℝ) * ((digit m n B : ℝ) * ‖dirichletKernel m (radix m B) x‖) := by gcongr
      _ = ((∑ u ∈ Finset.range (digit m n B), (u : ℝ)) + (digit m n B : ℝ)) *
            ((radix m B : ℝ) * ‖dirichletKernel m (radix m B) x‖) := by ring
      _ ≤ _ := by gcongr
  rw [Finset.sum_range_succ' (fun k ↦ (radix m k : ℝ) * ‖dirichletKernel m (radix m k) x‖) L] at h2
  have h0 : (radix m 0 : ℝ) * ‖dirichletKernel m (radix m 0) x‖ = 1 := by simp
  rw [h0] at h2
  have hIco := sum_succ_radix_fejer_le hm L x
  have hM2_nn : 0 ≤ (M : ℝ) ^ 2 / 2 := by positivity
  calc _ ≤ ((M : ℝ) ^ 2 / 2) * (∑ k ∈ Finset.range L, (radix m (k + 1) : ℝ) *
          ‖dirichletKernel m (radix m (k + 1)) x‖ + 1) := h1.trans h2
    _ ≤ ((M : ℝ) ^ 2 / 2) * (5 * ∑ A ∈ Finset.range (L + 1), (radix m A : ℝ) *
          ‖fejerMeanKernel m (radix m A) x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hM2_nn
    _ = _ := by ring

private theorem mul_norm_fejerMeanKernel_le_core {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) (x : Group m) :
    (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤ (M : ℝ) ^ 2 / 2 +
      ((M : ℝ) + (5 / 2 : ℝ) * (M : ℝ) ^ 2) *
        ∑ A ∈ Finset.range (length m n + 1),
          (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
  rw [show (n : ℝ) * ‖fejerMeanKernel m n x‖ = ‖(n : ℂ) * fejerMeanKernel m n x‖ by
    rw [norm_mul, Complex.norm_natCast], mul_fejerMeanKernel_eq_block_sum hm n x]
  have htri : ‖∑ A ∈ Finset.range (length m n + 1),
        ∑ u ∈ Finset.range (digit m n A), ((radix m A : ℂ) *
            dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x +
          vilenkinFun m (upperTrunc m n (A + 1) + u * radix m A) x *
            (radix m A : ℂ) * fejerMeanKernel m (radix m A) x)‖ ≤
      (∑ A ∈ Finset.range (length m n + 1), ∑ u ∈ Finset.range (digit m n A),
        (radix m A : ℝ) * ‖dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x‖) +
      ∑ A ∈ Finset.range (length m n + 1), (digit m n A : ℝ) *
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
    calc _ ≤ ∑ A ∈ Finset.range (length m n + 1),
              ∑ u ∈ Finset.range (digit m n A), ((radix m A : ℝ) *
                ‖dirichletKernel m (upperTrunc m n (A + 1) + u * radix m A) x‖ +
                (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ (norm_add_le _ _).trans ?_))
            rw [norm_mul, Complex.norm_natCast, norm_mul, norm_mul, norm_vilenkinFun, one_mul,
              Complex.norm_natCast]
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  have hfejer : ∑ A ∈ Finset.range (length m n + 1), (digit m n A : ℝ) *
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ ≤
      (M : ℝ) * ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun A _ ↦ ?_
    have hdig : (digit m n A : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr ((digit_lt (hm_pos' hm A) n).le.trans (hM A))
    rw [mul_assoc (digit m n A : ℝ)]; gcongr
  have hdir := sum_range_block_dirichlet_le hm hM n x
  linarith

/-- Majorization of `n * ‖K_n(x)‖` by `fejerMajorantConst M * (1 + ∑_{A ≤ |n|} M_A ‖K_{M_A}(x)‖)`
for every `n : ℕ` and `x ∈ G_m` under `m_k ≤ M`. -/
theorem mul_norm_fejerMeanKernel_le_add_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) (x : Group m) :
    (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤ fejerMajorantConst M *
      (1 + ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖) := by
  have hcore := mul_norm_fejerMeanKernel_le_core hm hM n x
  have hS_nn : 0 ≤ ∑ A ∈ Finset.range (length m n + 1),
      (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [fejerMajorantConst_def]
  nlinarith [Nat.cast_nonneg (α := ℝ) M, sq_nonneg (M : ℝ)]

/-- Majorization of `n * ‖K_n(x)‖` without the `+ 1` term whenever `n = 1` or `n ≥ M_1`. -/
theorem mul_norm_fejerMeanKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ} (hM : ∀ k, m k ≤ M)
    {n : ℕ} (hn : n = 1 ∨ radix m 1 ≤ n) (x : Group m) :
    (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤ fejerMajorantConst M *
      ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
  rcases hn with rfl | hn1
  · rw [fejerMeanKernel_one, norm_zero, mul_zero]
    exact mul_nonneg (fejerMajorantConst_nonneg M) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · have hcore := mul_norm_fejerMeanKernel_le_core hm hM n x
    have hlen : 1 ≤ length m n := by
      by_contra h0; push Not at h0
      have hlt := lt_radix_succ_length hm n
      rw [show length m n = 0 by omega, zero_add] at hlt
      exact (hlt.trans_le hn1).false
    have hone : 1 ≤ ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ :=
      (one_le_radix_one_mul_norm_fejerMeanKernel hm x).trans
        (Finset.single_le_sum (f := fun A ↦ (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega)))
    rw [fejerMajorantConst_def]; nlinarith [sq_nonneg (M : ℝ)]

/-! ### Section 3: Uniform `L¹` bounds and `L^∞ → L^∞` boundedness -/

private theorem two_pow_mul_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (a k : ℕ) :
    2 ^ k * radix m a ≤ radix m (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, radix_succ]
    exact Nat.mul_le_mul (hm _) ih

private theorem sum_range_geom_half_le (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
  have hex : ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ k = 2 - 2 * (2 : ℝ)⁻¹ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hex]; linarith [show 0 ≤ 2 * (2 : ℝ)⁻¹ ^ n by positivity]

private theorem sum_range_radix_div_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 1 ≤ n) :
    ∑ A ∈ Finset.range (length m n + 1), (radix m A : ℝ) ≤ 2 * (n : ℝ) := by
  set L := length m n
  have hterm : ∀ A ∈ Finset.range (L + 1),
      (radix m A : ℝ) ≤ (2 : ℝ)⁻¹ ^ (L - A) * (radix m L : ℝ) := fun A hA ↦ by
    have hpow := two_pow_mul_radix_le hm A (L - A)
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hA))] at hpow
    have hpowR : (2 : ℝ) ^ (L - A) * (radix m A : ℝ) ≤ (radix m L : ℝ) := by exact_mod_cast hpow
    calc _ = (2 : ℝ)⁻¹ ^ (L - A) * ((2 : ℝ) ^ (L - A) * (radix m A : ℝ)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowR (by positivity)
  have hsum1 := (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
  have hrefl : ∑ A ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ (L - A) =
      ∑ k ∈ Finset.range (L + 1), (2 : ℝ)⁻¹ ^ k := by
    simp_rw [show ∀ A, L - A = L + 1 - 1 - A from fun A ↦ by omega]
    exact Finset.sum_range_reflect (fun k ↦ (2 : ℝ)⁻¹ ^ k) (L + 1)
  rw [hrefl] at hsum1
  exact hsum1.trans (mul_le_mul (sum_range_geom_half_le (L + 1))
    (Nat.cast_le.mpr (radix_length_le hm hn)) (Nat.cast_nonneg _) (by norm_num))

private theorem norm_fejerMeanKernel_radix_updateFinset_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ)
    (y : ∀ k : Finset.range A, ZMod (m k)) :
    ‖fejerMeanKernel m (radix m A) (Function.updateFinset (0 : Group m) (Finset.range A) y)‖ ≤
      (if ∀ i : Finset.range A, y i = 0 then (radix m A : ℝ) / 2 else 0) +
        ∑ t : Finset.range A, if y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0 then
          (m t * radix m t : ℝ) / 4 else 0 := by
  classical
  let z : Group m := Function.updateFinset (0 : Group m) (Finset.range A) y
  by_cases hw0 : ∀ i : Finset.range A, y i = 0
  · have hmem : z ∈ zeroCylinder m A := mem_zeroCylinder_iff.2 fun k hk ↦ by
      have hk_mem : k ∈ Finset.range A := Finset.mem_range.2 hk
      simp [z, Function.updateFinset, hk_mem, hw0 ⟨k, hk_mem⟩]
    have hite : (if ∀ i : Finset.range A, y i = 0 then (radix m A : ℝ) / 2 else 0) =
        (radix m A : ℝ) / 2 := ite_eq_left hw0
    have hnn : 0 ≤ ∑ t : Finset.range A,
        if y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0 then
          (m t * radix m t : ℝ) / 4 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rw [hite]
    exact (norm_fejerMeanKernel_radix_le_half_of_mem hm hmem).trans (le_add_of_nonneg_right hnn)
  · have hite : (if ∀ i : Finset.range A, y i = 0 then (radix m A : ℝ) / 2 else 0) = 0 :=
      ite_eq_right hw0
    rw [hite, zero_add]; push Not at hw0
    let S : Finset (Finset.range A) := Finset.univ.filter fun i ↦ y i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hw0; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set t : Finset.range A := S.min' hS
    have htA : t.val < A := Finset.mem_range.mp t.property
    have hyt : y t ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hz_t : z t.val = y t := by simp [z, Function.updateFinset, t.property]
    have hmem_t : z ∈ zeroCylinder m t.val := mem_zeroCylinder_iff.2 fun k hkt ↦ by
      have hk_mem : k ∈ Finset.range A := Finset.mem_range.2 (hkt.trans htA)
      have hk0 : y ⟨k, hk_mem⟩ = 0 := by
        simpa [S] using fun hkS ↦ (Finset.min'_le S ⟨k, hk_mem⟩ hkS).not_gt hkt
      simp [z, Function.updateFinset, hk_mem, hk0]
    have hnt : z t.val ≠ 0 := by rwa [hz_t]
    by_cases huniq : ∀ i : Finset.range A, i ≠ t → y i = 0
    · have hle := norm_fejerMeanKernel_radix_le_div_four_of_notMem hm htA hmem_t hnt
      have hite' : (if y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0 then
          (m t * radix m t : ℝ) / 4 else 0) = (m t * radix m t : ℝ) / 4 :=
        ite_eq_left ⟨hyt, huniq⟩
      calc _ ≤ (m t * radix m t : ℝ) / 4 := hle
        _ = _ := hite'.symm
        _ ≤ _ := Finset.single_le_sum (f := fun s : Finset.range A ↦
            if y s ≠ 0 ∧ ∀ i : Finset.range A, i ≠ s → y i = 0 then
              (m s * radix m s : ℝ) / 4 else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ t)
    · push Not at huniq; obtain ⟨j, hjt, hyj⟩ := huniq
      have htj : t.val < j.val := lt_of_le_of_ne
        (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩))
        (Subtype.coe_ne_coe.mpr hjt.symm)
      have hnot : z - (z t.val).val • basisElem m t.val ∉ zeroCylinder m A := fun hmemA ↦ by
        have hj0 := mem_zeroCylinder_iff.1 hmemA j.val (Finset.mem_range.mp j.property)
        rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m htj.ne', smul_zero,
          sub_zero] at hj0
        have hzj : z j.val = y j := by simp [z, Function.updateFinset, j.property]
        exact hyj (hzj ▸ hj0)
      rw [fejerMeanKernel_radix_of_notMem_sub hm htA hmem_t hnt hnot, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Uniform `L¹` bound for the radix-product Fejér kernels `K_{M_A}` under `m_k ≤ M`:
`∫ x, ‖K_{M_A}(x)‖ dμ ≤ 1 + M^2 / 2`. -/
theorem integral_norm_fejerMeanKernel_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (A : ℕ) :
    ∫ x, ‖fejerMeanKernel m (radix m A) x‖ ∂haarMeasure m hm ≤ 1 + (M : ℝ) ^ 2 / 2 := by
  classical
  have hdep : DependsOn (fun x ↦ ‖fejerMeanKernel m (radix m A) x‖) (Finset.range A) :=
    fun x y hxy ↦ congrArg norm (dependsOn_fejerMeanKernel hm le_rfl hxy)
  rw [integral_of_dependsOn_range hm hdep]
  dsimp only
  rw [smul_eq_mul]
  let _ : ∀ k, NeZero (m k) := hm_neZero' hm
  have hsum1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
    norm_fejerMeanKernel_radix_updateFinset_le hm A y
  rw [Finset.sum_add_distrib] at hsum1
  have hzero_sum : (∑ y : ∀ k : Finset.range A, ZMod (m k),
      if ∀ i : Finset.range A, y i = 0 then (radix m A : ℝ) / 2 else 0) = (radix m A : ℝ) / 2 := by
    have huniq : Finset.univ.filter (fun y : ∀ k : Finset.range A, ZMod (m k) ↦
        ∀ i : Finset.range A, y i = 0) = {0} := by
      ext y; simp [funext_iff]
    rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
  rw [hzero_sum, Finset.sum_comm] at hsum1
  have hsingle_sum : ∀ t : Finset.range A, (∑ y : ∀ k : Finset.range A, ZMod (m k),
        if y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0 then
          (m t * radix m t : ℝ) / 4 else 0) ≤
      (M : ℝ) ^ 2 * (radix m t : ℝ) / 4 := fun t ↦ by
    have hsub : Finset.univ.filter (fun y : ∀ k : Finset.range A, ZMod (m k) ↦
        y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0) ⊆
        Finset.univ.image (fun a : ZMod (m t) ↦ Pi.single t a) := fun y hy ↦ by
      refine Finset.mem_image.mpr ⟨y t, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hit : i = t
      · subst hit; simp
      · simp [Pi.single_eq_of_ne hit, (Finset.mem_filter.mp hy).2.2 i hit]
    have hcard : (Finset.univ.filter (fun y : ∀ k : Finset.range A, ZMod (m k) ↦
        y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0)).card ≤ m t :=
      (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp [ZMod.card]))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcardR : ((Finset.univ.filter (fun y : ∀ k : Finset.range A, ZMod (m k) ↦
        y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0)).card : ℝ) ≤ (M : ℝ) :=
      (Nat.cast_le.mpr hcard).trans (Nat.cast_le.mpr (hM t.val))
    have hmt : (m t.val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hM t.val)
    calc _ ≤ (M : ℝ) * ((M : ℝ) * (radix m t.val : ℝ) / 4) := by gcongr
      _ = (M : ℝ) ^ 2 * (radix m t.val : ℝ) / 4 := by ring
  have hsum2 : ∑ t : Finset.range A, ∑ y : ∀ k : Finset.range A, ZMod (m k),
        (if y t ≠ 0 ∧ ∀ i : Finset.range A, i ≠ t → y i = 0 then
          (m t * radix m t : ℝ) / 4 else 0) ≤
      ((M : ℝ) ^ 2 / 4) * ∑ t ∈ Finset.range A, (radix m t : ℝ) := by
    calc _ ≤ ∑ t : Finset.range A, (M : ℝ) ^ 2 * (radix m t : ℝ) / 4 :=
          Finset.sum_le_sum fun t _ ↦ hsingle_sum t
      _ = ∑ t ∈ Finset.range A, (M : ℝ) ^ 2 * (radix m t : ℝ) / 4 :=
          Finset.sum_coe_sort (Finset.range A) (fun t ↦ (M : ℝ) ^ 2 * (radix m t : ℝ) / 4)
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hrad_sum : ∑ t ∈ Finset.range A, (radix m t : ℝ) ≤ (radix m A : ℝ) := by
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · simp
    · have hsum_le := sum_range_radix_div_le hm (Nat.succ_le_of_lt (radix_pos (hm_pos' hm) (A - 1)))
      rw [length_radix hm (A - 1), Nat.sub_add_cancel hA] at hsum_le
      have h2m : 2 * (radix m (A - 1) : ℝ) ≤ (radix m A : ℝ) := by
        conv_rhs => rw [show A = (A - 1) + 1 by omega, radix_succ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm (A - 1)) (Nat.cast_nonneg _)
      exact hsum_le.trans h2m
  have hMA_pos : (0 : ℝ) < (radix m A : ℝ) := Nat.cast_pos.mpr (radix_pos (hm_pos' hm) A)
  have hMA_ne : (radix m A : ℝ) ≠ 0 := hMA_pos.ne'
  calc _ ≤ (radix m A : ℝ)⁻¹ *
          ((radix m A : ℝ) / 2 + ((M : ℝ) ^ 2 / 4) * (radix m A : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (M : ℝ)]) (inv_nonneg.mpr hMA_pos.le)
    _ = 1 / 2 + (M : ℝ) ^ 2 / 4 := by field_simp
    _ ≤ 1 + (M : ℝ) ^ 2 / 2 := by nlinarith [sq_nonneg (M : ℝ)]

/-- `lintegral` version of the uniform `L¹` bound for `K_{M_A}`:
`∫⁻ x, ‖K_{M_A}(x)‖₊ dμ ≤ ENNReal.ofReal (1 + M^2 / 2)`. -/
theorem lintegral_norm_fejerMeanKernel_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (A : ℕ) :
    ∫⁻ x, (‖fejerMeanKernel m (radix m A) x‖₊ : ℝ≥0∞) ∂haarMeasure m hm ≤
      ENNReal.ofReal (1 + (M : ℝ) ^ 2 / 2) := by
  have hint := integrable_fejerMeanKernel m hm (radix m A)
  simpa [eNorm_eq_nnNorm] using (ofReal_integral_norm_eq_lintegral_eNorm hint).symm.trans_le
    (ENNReal.ofReal_le_ofReal (integral_norm_fejerMeanKernel_radix_le hm hM A))

/-- Explicit uniform `L¹` bound constant `fejerMajorantConst M * (3 + M^2)` for `K_n`. -/
def fejerL1Const (M : ℕ) : ℝ := fejerMajorantConst M * (3 + (M : ℝ) ^ 2)

/-- Definitional unfolding of `Vilenkin.fejerL1Const`. -/
theorem fejerL1Const_def (M : ℕ) :
    fejerL1Const M = fejerMajorantConst M * (3 + (M : ℝ) ^ 2) := rfl

/-- Positivity of `fejerL1Const M` for `0 < M`. -/
theorem fejerL1Const_pos {M : ℕ} (hM : 0 < M) : 0 < fejerL1Const M := by
  rw [fejerL1Const_def]; exact mul_pos (fejerMajorantConst_pos hM) (by positivity)

/-- Nonnegativity of `fejerL1Const M`. -/
theorem fejerL1Const_nonneg (M : ℕ) : 0 ≤ fejerL1Const M := by
  rw [fejerL1Const_def]; exact mul_nonneg (fejerMajorantConst_nonneg M) (by positivity)

/-- Uniform `L¹` bound for all Vilenkin--Fejér kernels `K_n` under `m_k ≤ M`:
`∫ x, ‖K_n(x)‖ dμ ≤ fejerL1Const M` for every `n : ℕ`. -/
theorem integral_norm_fejerMeanKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) :
    ∫ x, ‖fejerMeanKernel m n x‖ ∂haarMeasure m hm ≤ fejerL1Const M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fejerL1Const_nonneg M]
  have hint_lhs : Integrable (fun x ↦ (n : ℝ) * ‖fejerMeanKernel m n x‖) (haarMeasure m hm) :=
    (integrable_fejerMeanKernel m hm n).norm.const_mul (n : ℝ)
  have hint_term : ∀ A ∈ Finset.range (length m n + 1),
      Integrable (fun x ↦ (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖) (haarMeasure m hm) :=
    fun A _ ↦ (integrable_fejerMeanKernel m hm (radix m A)).norm.const_mul _
  have hint_sum := integrable_finsetSum _ hint_term
  have hint_rhs : Integrable (fun x ↦ fejerMajorantConst M * (1 +
      ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖)) (haarMeasure m hm) := by
    simpa only [Pi.add_apply] using
      ((integrable_const (1 : ℝ)).add hint_sum).const_mul (fejerMajorantConst M)
  have hmono := integral_mono hint_lhs hint_rhs
    (fun x ↦ mul_norm_fejerMeanKernel_le_add_one hm hM n x)
  have hrhs_eq : ∫ x, fejerMajorantConst M * (1 + ∑ A ∈ Finset.range (length m n + 1),
        (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖) ∂haarMeasure m hm =
      fejerMajorantConst M * (1 + ∑ A ∈ Finset.range (length m n + 1),
        ∫ x, (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ ∂haarMeasure m hm) := by
    rw [integral_const_mul]; congr 1
    simpa only [Pi.add_apply] using (integral_add (integrable_const (1 : ℝ)) hint_sum).trans
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_finsetSum _ hint_term])
  rw [integral_const_mul, hrhs_eq] at hmono
  have hrad_int : ∑ A ∈ Finset.range (length m n + 1),
        ∫ x, (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ ∂haarMeasure m hm ≤
      (1 + (M : ℝ) ^ 2 / 2) * ∑ A ∈ Finset.range (length m n + 1), (radix m A : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [integral_const_mul, mul_comm (1 + (M : ℝ) ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left
      (integral_norm_fejerMeanKernel_radix_le hm hM A) (Nat.cast_nonneg _)
  have hrad_sum := sum_range_radix_div_le hm hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbound : (n : ℝ) * ∫ x, ‖fejerMeanKernel m n x‖ ∂haarMeasure m hm ≤
      (n : ℝ) * fejerL1Const M := by
    calc _ ≤ fejerMajorantConst M * (1 + (1 + (M : ℝ) ^ 2 / 2) * (2 * (n : ℝ))) := by
          refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (fejerMajorantConst_nonneg M))
          have h12 : 0 ≤ 1 + (M : ℝ) ^ 2 / 2 := by positivity
          nlinarith
      _ ≤ fejerMajorantConst M * ((n : ℝ) * (3 + (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (fejerMajorantConst_nonneg M)
      _ = _ := by rw [fejerL1Const_def]; ring
  exact le_of_mul_le_mul_left hbound hn_pos

/-- `lintegral` version of the uniform `L¹` bound for `K_n`:
`∫⁻ x, ‖K_n(x)‖₊ dμ ≤ ENNReal.ofReal (fejerL1Const M)` for every `n : ℕ`. -/
theorem lintegral_norm_fejerMeanKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) :
    ∫⁻ x, (‖fejerMeanKernel m n x‖₊ : ℝ≥0∞) ∂haarMeasure m hm ≤
      ENNReal.ofReal (fejerL1Const M) := by
  have hint := integrable_fejerMeanKernel m hm n
  simpa [eNorm_eq_nnNorm] using (ofReal_integral_norm_eq_lintegral_eNorm hint).symm.trans_le
    (ENNReal.ofReal_le_ofReal (integral_norm_fejerMeanKernel_le hm hM n))

/-- Existential uniform `L¹` bound for Vilenkin--Fejér kernels of any bounded Vilenkin radix. -/
theorem exists_integral_norm_fejerMeanKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) :
    ∃ C > 0, ∀ n : ℕ, ∫ x, ‖fejerMeanKernel m n x‖ ∂haarMeasure m hm ≤ C := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  have hpos : 0 < M := lt_of_lt_of_le (hm_pos' hm 0) (hM 0)
  exact ⟨fejerL1Const M, fejerL1Const_pos hpos, fun n ↦ integral_norm_fejerMeanKernel_le hm hM n⟩

/-- Uniform `L^∞ → L^∞` bound for Vilenkin--Fejér means under an `a.e.` supremum bound. -/
theorem norm_fejerMean_le_of_ae_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) {B : ℝ}
    (hB : ∀ᵐ t ∂haarMeasure m hm, ‖f t‖ ≤ B) (x : Group m) :
    ‖fejerMean m hm n f x‖ ≤ fejerL1Const M * B := by
  have hB_nn : 0 ≤ B := by obtain ⟨t, ht⟩ := hB.exists; exact (norm_nonneg (f t)).trans ht
  rw [fejerMean_eq_integral_fejerMeanKernel hm n hf x]
  have hm_sub : Measurable (fun t : Group m ↦ fejerMeanKernel m n (x - t)) := by
    have heq : (fun t : Group m ↦ fejerMeanKernel m n (x - t)) =
        fejerMeanKernel m n ∘ (fun t ↦ x + (-t)) := by
      ext t; rw [Function.comp_apply, sub_eq_add_neg]
    rw [heq]
    exact (measurable_fejerMeanKernel m n).comp ((measurable_const_add x).comp measurable_neg)
  have hint_prod : Integrable (fun t ↦ f t * fejerMeanKernel m n (x - t)) (haarMeasure m hm) :=
    hf.mul_bdd (c := (n : ℝ)) hm_sub.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ norm_fejerMeanKernel_le m n (x - t))
  have hint_rhs : Integrable (fun t ↦ B * ‖fejerMeanKernel m n (x - t)‖) (haarMeasure m hm) :=
    Integrable.of_bound (measurable_const.mul hm_sub.norm).aestronglyMeasurable
      (B * (n : ℝ)) (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hB_nn (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (norm_fejerMeanKernel_le m n (x - t)) hB_nn)
  have hmono : ∫ t, ‖f t * fejerMeanKernel m n (x - t)‖ ∂haarMeasure m hm ≤
      ∫ t, B * ‖fejerMeanKernel m n (x - t)‖ ∂haarMeasure m hm := by
    refine integral_mono_ae hint_prod.norm hint_rhs (hB.mono fun t ht ↦ ?_)
    dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  calc ‖∫ t, f t * fejerMeanKernel m n (x - t) ∂haarMeasure m hm‖
      ≤ ∫ t, ‖f t * fejerMeanKernel m n (x - t)‖ ∂haarMeasure m hm :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, B * ‖fejerMeanKernel m n (x - t)‖ ∂haarMeasure m hm := hmono
    _ = B * ∫ y, ‖fejerMeanKernel m n y‖ ∂haarMeasure m hm := by
        rw [integral_const_mul, integral_sub_left_eq_self hm (fun y ↦ ‖fejerMeanKernel m n y‖) x]
    _ ≤ B * fejerL1Const M :=
        mul_le_mul_of_nonneg_left (integral_norm_fejerMeanKernel_le hm hM n) hB_nn
    _ = fejerL1Const M * B := mul_comm _ _

/-- Uniform `L^∞ → L^∞` bound for Vilenkin--Fejér means under a pointwise bound. -/
theorem norm_fejerMean_le_of_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {M : ℕ}
    (hM : ∀ k, m k ≤ M) (n : ℕ) {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) {B : ℝ}
    (hB : ∀ t, ‖f t‖ ≤ B) (x : Group m) :
    ‖fejerMean m hm n f x‖ ≤ fejerL1Const M * B :=
  norm_fejerMean_le_of_ae_bound hm hM n hf (Filter.Eventually.of_forall hB) x

end Vilenkin
