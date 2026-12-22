module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.BasisPursuit

/-!
# Sharp $\ell_2$–$\ell_1$ Spread Inequality and Equality Characterization

This module develops extreme coordinate magnitude functionals (`PaperLib.Matrix.vecMaxAbs`,
`PaperLib.Matrix.vecLInfNorm`, complementing `Matrix.vecMinAbs` from
`PaperLib.Statistics.HighDimensional.BasisPursuit`) on finite-dimensional real coordinate spaces
under standard Lean axioms, proves the Cauchy–Schwarz $\ell_2$–$\ell_1$ lower gap characterization,
establishes the sharp Cai–Wang–Xu $\ell_2$–$\ell_1$ spread inequality together with its complete
equality characterization via an exact sum-of-squares polynomial identity, and derives the
full-block and zero-padded partial-block estimates used in telescoping sparse-recovery
decompositions.

## Main definitions

- `PaperLib.Matrix.vecLInfNorm`: coordinate $\ell_\infty$ norm
  $\|x\|_\infty = \sup_{j \in J} |x_j|$ on $\mathbb{R}^J$ (equal to $0$ when $J$ is empty).
- `PaperLib.Matrix.vecMaxAbs`: maximum coordinate magnitude $\max_{j \in J} |x_j|$ on a nonempty
  finite index set $J$.

## Main results

- `PaperLib.Matrix.abs_dotProduct_le_vecLInfNorm_mul_vecL1Norm`: Hölder $\ell_\infty$–$\ell_1$
  duality bound $|u \cdot v| \le \|u\|_\infty\,\|v\|_1$.
- `PaperLib.Matrix.vecL2Norm_sub_vecL1Norm_div_sqrt_nonneg`,
  `PaperLib.Matrix.vecL2Norm_sub_vecL1Norm_div_sqrt_eq_zero_iff`: Cauchy–Schwarz $\ell_2$–$\ell_1$
  lower gap nonnegativity and constant-magnitude equality characterization.
- `PaperLib.Matrix.vecL2Norm_sub_vecL1Norm_div_sqrt_le`,
  `PaperLib.Matrix.vecL2Norm_le_vecL1Norm_div_sqrt_add_vecLInfNorm`,
  `PaperLib.Matrix.vecL2Norm_sub_vecL1Norm_div_sqrt_eq_iff`: sharp Cai–Wang–Xu $\ell_2$–$\ell_1$
  spread inequality, its $\ell_\infty$ corollary, and its complete equality characterization.
- `PaperLib.Matrix.vecL2Norm_vecRestrict_le_div_sqrt_add_spread`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_le_div_sqrt_add_sup`: full-block and zero-padded
  partial-block spread bounds for coordinate restrictions.

## References

- T. Tony Cai, Lie Wang, and Guangwu Xu (2010), *Shifting Inequality and Recovery of Sparse
  Signals*, IEEE Trans. Signal Process. **58**(3), 1300–1308, `doi:10.1109/tsp.2009.2034936`.
- Simon Foucart and Holger Rauhut (2013), *A Mathematical Introduction to Compressive Sensing*,
  Springer, New York, ISBN `978-0-8176-4947-0`, `doi:10.1007/978-0-8176-4948-7`.

## Tags

spread inequality, shifting inequality, sparse recovery, compressed sensing, Cauchy-Schwarz
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Extreme Coordinate Magnitudes and $\ell_\infty$ Norm -/

section ExtremeMagnitudes

variable {J : Type*} [Fintype J]

/-- Coordinate $\ell_\infty$ norm $\|x\|_\infty = \sup_{j \in J} |x_j|$ on $\mathbb{R}^J$ (equal to
$0$ when $J$ is empty), backed by the canonical sup-norm on `J → ℝ`. -/
noncomputable def vecLInfNorm (x : J → ℝ) : ℝ := ‖x‖

/-- Definitional unfolding of `PaperLib.Matrix.vecLInfNorm`. -/
lemma vecLInfNorm_def (x : J → ℝ) : vecLInfNorm x = ‖x‖ := by rfl

lemma vecLInfNorm_nonneg (x : J → ℝ) : 0 ≤ vecLInfNorm x := norm_nonneg x

@[simp, grind =] lemma vecLInfNorm_zero : vecLInfNorm (0 : J → ℝ) = 0 := norm_zero

@[simp, grind =] lemma vecLInfNorm_neg (x : J → ℝ) : vecLInfNorm (-x) = vecLInfNorm x :=
  norm_neg x

@[simp, grind =] lemma vecLInfNorm_smul (c : ℝ) (x : J → ℝ) :
    vecLInfNorm (c • x) = |c| * vecLInfNorm x := by
  rw [vecLInfNorm_def, vecLInfNorm_def, norm_smul, Real.norm_eq_abs]

lemma vecLInfNorm_add_le (x y : J → ℝ) :
    vecLInfNorm (x + y) ≤ vecLInfNorm x + vecLInfNorm y := norm_add_le x y

lemma vecLInfNorm_sub_le (x y : J → ℝ) :
    vecLInfNorm (x - y) ≤ vecLInfNorm x + vecLInfNorm y := by
  simpa only [sub_eq_add_neg, vecLInfNorm_neg] using vecLInfNorm_add_le x (-y)

lemma abs_le_vecLInfNorm (x : J → ℝ) (j : J) : |x j| ≤ vecLInfNorm x := by
  simpa only [vecLInfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm x j

lemma vecLInfNorm_le_iff {x : J → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    vecLInfNorm x ≤ c ↔ ∀ j : J, |x j| ≤ c := by
  rw [vecLInfNorm_def, pi_norm_le_iff_of_nonneg hc]
  exact forall_congr' fun _ ↦ by rw [Real.norm_eq_abs]

/-- Hölder $\ell_\infty$–$\ell_1$ duality bound $|u \cdot v| \le \|u\|_\infty\,\|v\|_1$. -/
theorem abs_dotProduct_le_vecLInfNorm_mul_vecL1Norm (u v : J → ℝ) :
    |dotProduct u v| ≤ vecLInfNorm u * vecL1Norm v := by
  rw [dotProduct, vecL1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le_vecLInfNorm u j) (abs_nonneg (v j))

/-- Maximum coordinate magnitude $\max_{j \in J} |x_j|$ on a nonempty finite index set $J$. -/
noncomputable def vecMaxAbs [Nonempty J] (x : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ |x j|

/-- Definitional unfolding of `PaperLib.Matrix.vecMaxAbs`. -/
lemma vecMaxAbs_def [Nonempty J] (x : J → ℝ) :
    vecMaxAbs x = Finset.univ.sup' Finset.univ_nonempty fun j ↦ |x j| := by rfl

lemma abs_le_vecMaxAbs [Nonempty J] (x : J → ℝ) (j : J) : |x j| ≤ vecMaxAbs x :=
  Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ j)

lemma exists_abs_eq_vecMaxAbs [Nonempty J] (x : J → ℝ) : ∃ j : J, |x j| = vecMaxAbs x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |x i|)
  exact ⟨j, hj.symm⟩

lemma vecMinAbs_le_vecMaxAbs [Nonempty J] (x : J → ℝ) : vecMinAbs x ≤ vecMaxAbs x :=
  let ⟨j⟩ := ‹Nonempty J›
  (vecMinAbs_le x j).trans (abs_le_vecMaxAbs x j)

lemma vecMaxAbs_nonneg [Nonempty J] (x : J → ℝ) : 0 ≤ vecMaxAbs x :=
  (vecMinAbs_nonneg x).trans (vecMinAbs_le_vecMaxAbs x)

@[simp, grind =] lemma vecMaxAbs_zero [Nonempty J] : vecMaxAbs (0 : J → ℝ) = 0 := by
  rw [vecMaxAbs_def]; simp

@[simp, grind =] lemma vecMaxAbs_neg [Nonempty J] (x : J → ℝ) : vecMaxAbs (-x) = vecMaxAbs x := by
  rw [vecMaxAbs_def, vecMaxAbs_def]; simp

lemma vecLInfNorm_eq_vecMaxAbs [Nonempty J] (x : J → ℝ) : vecLInfNorm x = vecMaxAbs x := by
  refine le_antisymm ?_ ?_
  · exact (vecLInfNorm_le_iff (vecMaxAbs_nonneg x)).mpr (abs_le_vecMaxAbs x)
  · obtain ⟨j, hj⟩ := exists_abs_eq_vecMaxAbs x
    rw [← hj]; exact abs_le_vecLInfNorm x j

end ExtremeMagnitudes

/-! ### 2. Cauchy–Schwarz Lower Gap and Sharp $\ell_2$–$\ell_1$ Spread Inequality -/

section NormSpreadInequality

private lemma lagrange_l2_l1_identity {J : Type*} [Fintype J] (x : J → ℝ) :
    2 * ((Fintype.card J : ℝ) * vecL2NormSq x - vecL1Norm x ^ 2) =
      ∑ i : J, ∑ j : J, (|x i| - |x j|) ^ 2 := by
  rw [vecL2NormSq_def, vecL1Norm_def]
  simp_rw [sub_sq, sq_abs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hmid : ∑ i : J, ∑ j : J, 2 * |x i| * |x j| = 2 * (∑ j : J, |x j|) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hleft : ∑ j : J, (Fintype.card J : ℝ) * x j ^ 2 =
      (Fintype.card J : ℝ) * ∑ j : J, x j ^ 2 := (Finset.mul_sum _ _ _).symm
  linarith

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Nonnegativity of the $\ell_2$–$\ell_1$ gap $0 \le \|x\|_2 - \|x\|_1 / \sqrt{|J|}$. -/
theorem vecL2Norm_sub_vecL1Norm_div_sqrt_nonneg (x : J → ℝ) :
    0 ≤ vecL2Norm x - vecL1Norm x / Real.sqrt (Fintype.card J) := by
  have hn : (0 : ℝ) < Real.sqrt (Fintype.card J) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [sub_nonneg, div_le_iff₀ hn, mul_comm]
  exact vecL1Norm_le_sqrt_card_mul_vecL2Norm x

/-- Equality $\|x\|_2 - \|x\|_1 / \sqrt{|J|} = 0$ holds if and only if all coordinates of $x$ have
equal absolute value. -/
theorem vecL2Norm_sub_vecL1Norm_div_sqrt_eq_zero_iff {x : J → ℝ} :
    vecL2Norm x - vecL1Norm x / Real.sqrt (Fintype.card J) = 0 ↔
      ∀ i j : J, |x i| = |x j| := by
  have hn_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn_pos : (0 : ℝ) < Real.sqrt (Fintype.card J) := Real.sqrt_pos.mpr hn_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : Real.sqrt (Fintype.card J) * vecL2Norm x = vecL1Norm x := by
      have h1 : vecL2Norm x = vecL1Norm x / Real.sqrt (Fintype.card J) := sub_eq_zero.mp h
      rw [h1, mul_div_cancel₀ _ hsqn_pos.ne']
    have hsq : (Fintype.card J : ℝ) * vecL2NormSq x - vecL1Norm x ^ 2 = 0 := by
      have h2 := congrArg (fun t : ℝ ↦ t ^ 2) heq
      rw [mul_pow, Real.sq_sqrt hn_pos.le, sq_vecL2Norm] at h2
      linarith
    have hsum0 : ∑ i : J, ∑ j : J, (|x i| - |x j|) ^ 2 = 0 := by
      linarith [lagrange_l2_l1_identity x]
    intro i j
    have hi0 : ∑ k : J, (|x i| - |x k|) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hij0 : (|x i| - |x j|) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
  · obtain ⟨i₀⟩ := ‹Nonempty J›
    have hl1 : vecL1Norm x = (Fintype.card J : ℝ) * |x i₀| := by
      rw [vecL1Norm_def, Finset.sum_congr rfl fun j _ ↦ h j i₀, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    have hl2 : vecL2Norm x = Real.sqrt (Fintype.card J) * |x i₀| := by
      rw [vecL2Norm_def, vecL2NormSq_def]
      have hsq : ∑ j : J, x j ^ 2 = (Fintype.card J : ℝ) * |x i₀| ^ 2 := by
        have hcongr : ∀ j : J, x j ^ 2 = |x i₀| ^ 2 := fun j ↦ by
          rw [← sq_abs (x j), h j i₀]
        simp_rw [hcongr]
        simp
      rw [hsq, Real.sqrt_mul hn_pos.le, Real.sqrt_sq (abs_nonneg _)]
    rw [hl1, hl2]
    have hsq_n : Real.sqrt (Fintype.card J) ^ 2 = (Fintype.card J : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hsqn_pos.ne']
    rw [hsq_n]
    ring

private lemma spread_sos_identity (x : J → ℝ) :
    let n : ℝ := (Fintype.card J : ℝ)
    let M : ℝ := vecMaxAbs x
    let μ : ℝ := vecMinAbs x
    (vecL1Norm x / Real.sqrt n + (Real.sqrt n / 4) * (M - μ)) ^ 2 - vecL2NormSq x =
      (∑ j : J, (M - |x j|) * (|x j| - μ)) +
        (vecL1Norm x / Real.sqrt n - (Real.sqrt n / 4) * (M + 3 * μ)) ^ 2 +
        (n / 2) * μ * (M - μ) := by
  intro n M μ
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsum_expand : ∑ j : J, (M - |x j|) * (|x j| - μ) =
      (M + μ) * vecL1Norm x - vecL2NormSq x - n * M * μ := by
    have hterm : ∀ j : J, (M - |x j|) * (|x j| - μ) =
        (M + μ) * |x j| - x j ^ 2 - M * μ := fun j ↦ by
      have := sq_abs (x j); ring_nf; linarith
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [vecL1Norm_def, vecL2NormSq_def]
    ring
  rw [hsum_expand]
  have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  field_simp [hsqn_ne]
  rw [hsq_n]
  ring

/-- **Sharp $\ell_2$–$\ell_1$ spread inequality** (Cai–Wang–Xu): for every $x \in \mathbb{R}^J$ on a
nonempty finite index set $J$,
$$\|x\|_2 - \frac{\|x\|_1}{\sqrt{|J|}} \le
\frac{\sqrt{|J|}}{4}\bigl(\max_{j \in J} |x_j| - \min_{j \in J} |x_j|\bigr).$$ -/
theorem vecL2Norm_sub_vecL1Norm_div_sqrt_le (x : J → ℝ) :
    vecL2Norm x - vecL1Norm x / Real.sqrt (Fintype.card J) ≤
      (Real.sqrt (Fintype.card J) / 4) * (vecMaxAbs x - vecMinAbs x) := by
  set n : ℝ := (Fintype.card J : ℝ)
  set M : ℝ := vecMaxAbs x
  set μ : ℝ := vecMinAbs x
  set R : ℝ := vecL1Norm x / Real.sqrt n + (Real.sqrt n / 4) * (M - μ)
  have hMμ : 0 ≤ M - μ := sub_nonneg.mpr (vecMinAbs_le_vecMaxAbs x)
  have hR_nn : 0 ≤ R := add_nonneg (div_nonneg (vecL1Norm_nonneg x) (Real.sqrt_nonneg n))
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg n) (by norm_num)) hMμ)
  have hterm1 : 0 ≤ ∑ j : J, (M - |x j|) * (|x j| - μ) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (sub_nonneg.mpr (abs_le_vecMaxAbs x j)) (sub_nonneg.mpr (vecMinAbs_le x j))
  have hterm2 : 0 ≤ (vecL1Norm x / Real.sqrt n - (Real.sqrt n / 4) * (M + 3 * μ)) ^ 2 :=
    sq_nonneg _
  have hterm3 : 0 ≤ (n / 2) * μ * (M - μ) :=
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) zero_le_two) (vecMinAbs_nonneg x)) hMμ
  have hsq_le : vecL2Norm x ^ 2 ≤ R ^ 2 := by
    rw [sq_vecL2Norm]
    have hid := spread_sos_identity x
    dsimp only [n, M, μ, R] at hid ⊢
    linarith
  have hle : vecL2Norm x ≤ R := (abs_le_of_sq_le_sq' hsq_le hR_nn).2
  dsimp only [R] at hle
  linarith

/-- Direct $\ell_\infty$ corollary of the spread inequality:
$$\|x\|_2 \le \frac{\|x\|_1}{\sqrt{|J|}} + \frac{\sqrt{|J|}}{4}\,\|x\|_\infty.$$ -/
theorem vecL2Norm_le_vecL1Norm_div_sqrt_add_vecLInfNorm (x : J → ℝ) :
    vecL2Norm x ≤ vecL1Norm x / Real.sqrt (Fintype.card J) +
      (Real.sqrt (Fintype.card J) / 4) * vecLInfNorm x := by
  rw [vecLInfNorm_eq_vecMaxAbs]
  have hspread := vecL2Norm_sub_vecL1Norm_div_sqrt_le x
  have hmin_nn := vecMinAbs_nonneg x
  have hsqn_nn : 0 ≤ Real.sqrt (Fintype.card J) / 4 := by positivity
  nlinarith

/-- **Complete equality characterization for the $\ell_2$–$\ell_1$ spread inequality**: equality
$$\|x\|_2 - \frac{\|x\|_1}{\sqrt{|J|}} =
\frac{\sqrt{|J|}}{4}\bigl(\max_{j \in J} |x_j| - \min_{j \in J} |x_j|\bigr)$$
holds if and only if either $|x_i| = |x_j|$ for all $i, j \in J$, or $|J| = 4 m$ for some positive
integer $m \ge 1$ and $x$ has equal magnitude on an $m$-element subset $S \subseteq J$ and vanishes
outside $S$. -/
theorem vecL2Norm_sub_vecL1Norm_div_sqrt_eq_iff {x : J → ℝ} :
    vecL2Norm x - vecL1Norm x / Real.sqrt (Fintype.card J) =
        (Real.sqrt (Fintype.card J) / 4) * (vecMaxAbs x - vecMinAbs x) ↔
      (∀ i j : J, |x i| = |x j|) ∨
        ∃ (m : ℕ) (S : Finset J), 0 < m ∧ Fintype.card J = 4 * m ∧ S.card = m ∧
          (∀ i ∈ S, ∀ j ∈ S, |x i| = |x j|) ∧ ∀ k ∉ S, x k = 0 := by
  classical
  set n : ℕ := Fintype.card J
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_real
  set M : ℝ := vecMaxAbs x
  set μ : ℝ := vecMinAbs x
  refine ⟨fun heq ↦ ?_, fun hcond ↦ ?_⟩
  · have hR_eq : vecL2Norm x = vecL1Norm x / Real.sqrt n + (Real.sqrt n / 4) * (M - μ) := by
      linarith
    have hsq_eq : (vecL1Norm x / Real.sqrt n + (Real.sqrt n / 4) * (M - μ)) ^ 2 -
        vecL2NormSq x = 0 := by
      rw [← hR_eq, sq_vecL2Norm, sub_self]
    have hid := spread_sos_identity x
    dsimp only [n, M, μ] at hid
    rw [hsq_eq] at hid
    have hterm1_nn : 0 ≤ ∑ j : J, (M - |x j|) * (|x j| - μ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (abs_le_vecMaxAbs x j)) (sub_nonneg.mpr (vecMinAbs_le x j))
    have hterm2_nn : 0 ≤ (vecL1Norm x / Real.sqrt n - (Real.sqrt n / 4) * (M + 3 * μ)) ^ 2 :=
      sq_nonneg _
    have hMμ_nn : 0 ≤ M - μ := sub_nonneg.mpr (vecMinAbs_le_vecMaxAbs x)
    have hterm3_nn : 0 ≤ ((n : ℝ) / 2) * μ * (M - μ) :=
      mul_nonneg (mul_nonneg (by positivity) (vecMinAbs_nonneg x)) hMμ_nn
    have hterm1_zero : ∑ j : J, (M - |x j|) * (|x j| - μ) = 0 := by linarith
    have hterm2_zero : (vecL1Norm x / Real.sqrt n - (Real.sqrt n / 4) * (M + 3 * μ)) ^ 2 = 0 := by
      linarith
    have hterm3_zero : ((n : ℝ) / 2) * μ * (M - μ) = 0 := by linarith
    by_cases hMeq : M = μ
    · left
      intro i j
      have hi : |x i| = M := le_antisymm (abs_le_vecMaxAbs x i) (hMeq ▸ vecMinAbs_le x i)
      have hj : |x j| = M := le_antisymm (abs_le_vecMaxAbs x j) (hMeq ▸ vecMinAbs_le x j)
      rw [hi, hj]
    · right
      have hM_gt_μ : μ < M := lt_of_le_of_ne (vecMinAbs_le_vecMaxAbs x) (Ne.symm hMeq)
      have hμ_zero : μ = 0 := by
        rcases mul_eq_zero.mp hterm3_zero with h1 | h2
        · rcases mul_eq_zero.mp h1 with hn0 | hμ0
          · linarith
          · exact hμ0
        · linarith
      have htwo_val : ∀ j : J, |x j| = M ∨ x j = 0 := by
        intro j
        have hj0 : (M - |x j|) * (|x j| - μ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
            (sub_nonneg.mpr (abs_le_vecMaxAbs x k))
            (sub_nonneg.mpr (vecMinAbs_le x k))).mp hterm1_zero j (Finset.mem_univ j)
        rw [hμ_zero, sub_zero] at hj0
        rcases mul_eq_zero.mp hj0 with h1 | h2
        · left; linarith
        · right; exact abs_eq_zero.mp h2
      set S : Finset J := Finset.univ.filter fun j ↦ |x j| = M
      obtain ⟨j_max, hj_max⟩ := exists_abs_eq_vecMaxAbs x
      have hS_nonempty : S.Nonempty := ⟨j_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_max⟩⟩
      set m : ℕ := S.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hS_nonempty
      have hout : ∀ k ∉ S, x k = 0 := by
        intro k hk
        rcases htwo_val k with hkM | hk0
        · exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkM⟩)).elim
        · exact hk0
      have hl1 : vecL1Norm x = (m : ℝ) * M := by
        rw [vecL1Norm_def, ← Finset.sum_subset (Finset.subset_univ S)
          (fun k _ hk ↦ by simp [hout k hk])]
        have hcongr : ∑ j ∈ S, |x j| = ∑ _j ∈ S, M :=
          Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hmid : vecL1Norm x / Real.sqrt n = (Real.sqrt n / 4) * M := by
        have hz := sq_eq_zero_iff.mp hterm2_zero
        rw [hμ_zero] at hz; linarith
      rw [hl1] at hmid
      have hn_eq_4m : n = 4 * m := by
        have hmul_sqn := congrArg (fun t : ℝ ↦ t * Real.sqrt n) hmid
        rw [div_mul_cancel₀ _ hsqn_pos.ne', mul_right_comm, div_mul_eq_mul_div,
          Real.mul_self_sqrt hn_real.le] at hmul_sqn
        have hM_pos : 0 < M := by linarith [hM_gt_μ, hμ_zero]
        have hreal : (n : ℝ) = 4 * (m : ℝ) := by nlinarith [hM_pos]
        exact_mod_cast hreal
      refine ⟨m, S, hm_pos, hn_eq_4m, rfl, fun i hi j hj ↦ ?_, hout⟩
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  · rcases hcond with hall | ⟨m, S, hm_pos, hn_eq, hS_card, hS_eq, hout⟩
    · obtain ⟨i₀⟩ := ‹Nonempty J›
      have hM_eq : M = |x i₀| := le_antisymm
        (Finset.sup'_le _ _ fun j _ ↦ (hall j i₀).le) (abs_le_vecMaxAbs x i₀)
      have hμ_eq : μ = |x i₀| := le_antisymm
        (vecMinAbs_le x i₀) ((le_vecMinAbs_iff x).mpr fun j ↦ (hall i₀ j).le)
      rw [vecL2Norm_sub_vecL1Norm_div_sqrt_eq_zero_iff.mpr hall, hM_eq, hμ_eq, sub_self, mul_zero]
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hS_card.symm ▸ hm_pos)
      set c : ℝ := |x i₀|
      have hc_nn : 0 ≤ c := abs_nonneg _
      have hSc_card : Sᶜ.card = 3 * m := by
        have h1 := Finset.card_compl S; omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
      have hk₀_not : k₀ ∉ S := Finset.mem_compl.mp hk₀
      have hμ_zero : μ = 0 := le_antisymm
        ((vecMinAbs_le x k₀).trans_eq (by simp [hout k₀ hk₀_not])) (vecMinAbs_nonneg x)
      have hM_eq : M = c := by
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (abs_le_vecMaxAbs x i₀)
        by_cases hj : j ∈ S
        · exact (hS_eq j hj i₀ hi₀).le
        · simp [hout j hj, hc_nn]
      have hl1 : vecL1Norm x = (m : ℝ) * c := by
        rw [vecL1Norm_def, ← Finset.sum_subset (Finset.subset_univ S)
          (fun k _ hk ↦ by simp [hout k hk])]
        have hcongr : ∑ j ∈ S, |x j| = ∑ _j ∈ S, c :=
          Finset.sum_congr rfl fun j hj ↦ hS_eq j hj i₀ hi₀
        rw [hcongr, Finset.sum_const, hS_card, nsmul_eq_mul]
      have hl2 : vecL2Norm x = Real.sqrt m * c := by
        rw [vecL2Norm_def, vecL2NormSq_def, ← Finset.sum_subset (Finset.subset_univ S)
          (fun k _ hk ↦ by simp [hout k hk])]
        have hcongr : ∑ j ∈ S, x j ^ 2 = ∑ _j ∈ S, c ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by rw [← sq_abs (x j), hS_eq j hj i₀ hi₀]
        rw [hcongr, Finset.sum_const, hS_card, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hc_nn]
      have hsq4m : Real.sqrt (Fintype.card J) = 2 * Real.sqrt m := by
        have hn_eq' : Fintype.card J = 4 * m := hn_eq
        have hsq4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [hn_eq', Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), hsq4]
      have hsqm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne'
      have hsqm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      rw [hl1, hl2, hsq4m, hM_eq, hμ_zero, sub_zero]
      field_simp [hsqm_ne]
      rw [hsqm_sq]
      ring

end NormSpreadInequality

/-! ### 3. Full-Block and Zero-Padded Partial-Block Spread Bounds -/

section BlockSpreadBounds

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Full-block $\ell_2$–$\ell_1$ spread bound on a nonempty subset $B \subseteq J$ of cardinality
$|B| = s$:
$$\|x_B\|_2 \le \frac{\|x_B\|_1}{\sqrt{s}} +
\frac{\sqrt{s}}{4}\Bigl(\max_{j \in B} |x_j| - \min_{j \in B} |x_j|\Bigr).$$ -/
theorem vecL2Norm_vecRestrict_le_div_sqrt_add_spread {s : ℕ} {B : Finset J}
    (hB : B.Nonempty) (hcard : B.card = s) (x : J → ℝ) :
    vecL2Norm (vecRestrict B x) ≤
      vecL1NormOn B x / Real.sqrt s +
        (Real.sqrt s / 4) * (B.sup' hB (fun j ↦ |x j|) - B.inf' hB (fun j ↦ |x j|)) := by
  have hne_sub : Nonempty {j // j ∈ B} := hB.to_subtype
  set y : {j // j ∈ B} → ℝ := fun j ↦ x j.val
  have hcard_sub : Fintype.card {j // j ∈ B} = s := by rw [Fintype.card_coe, hcard]
  have hl2 : vecL2Norm y = vecL2Norm (vecRestrict B x) := by
    rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_def]
    congr 1
    exact Finset.sum_coe_sort B fun j ↦ x j ^ 2
  have hl1 : vecL1Norm y = vecL1NormOn B x := by
    rw [vecL1Norm_def, vecL1NormOn_def]
    exact Finset.sum_coe_sort B fun j ↦ |x j|
  have hmax : vecMaxAbs y = B.sup' hB (fun j ↦ |x j|) := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ Finset.le_sup' (fun j ↦ |x j|) a.property) ?_
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    exact abs_le_vecMaxAbs y ⟨j, hj⟩
  have hmin : vecMinAbs y = B.inf' hB (fun j ↦ |x j|) := by
    refine le_antisymm ?_ ((le_vecMinAbs_iff y).mpr fun a ↦ Finset.inf'_le
        (fun j ↦ |x j|) a.property)
    refine Finset.le_inf' _ _ fun j hj ↦ ?_
    exact vecMinAbs_le y ⟨j, hj⟩
  have h := vecL2Norm_sub_vecL1Norm_div_sqrt_le y
  rw [hcard_sub, hl2, hl1, hmax, hmin] at h
  linarith

/-- Zero-padded partial-block $\ell_2$–$\ell_1$ bound on a nonempty subset $B \subseteq J$ with
$|B| < s$:
$$\|x_B\|_2 \le \frac{\|x_B\|_1}{\sqrt{s}} + \frac{\sqrt{s}}{4}\max_{j \in B} |x_j|.$$ -/
theorem vecL2Norm_vecRestrict_le_div_sqrt_add_sup {s : ℕ} {B : Finset J}
    (hB : B.Nonempty) (hcard : B.card < s) (x : J → ℝ) :
    vecL2Norm (vecRestrict B x) ≤
      vecL1NormOn B x / Real.sqrt s +
        (Real.sqrt s / 4) * B.sup' hB (fun j ↦ |x j|) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hcard
  have hne_fin : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs_pos
  set e : {j // j ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  set emb : {j // j ∈ B} ↪ Fin s :=
    e.toEmbedding.trans
      ⟨fun i ↦ ⟨i.val, i.isLt.trans hcard⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  set y : Fin s → ℝ := Function.extend emb (fun a : {j // j ∈ B} ↦ x a.val) (0 : Fin s → ℝ)
  have hy_emb : ∀ a : {j // j ∈ B}, y (emb a) = x a.val := fun a ↦
    emb.injective.extend_apply (fun b : {j // j ∈ B} ↦ x b.val) (0 : Fin s → ℝ) a
  have hy_out : ∀ k ∉ Finset.univ.map emb, y k = 0 := fun k hk ↦
    Function.extend_apply' (fun b : {j // j ∈ B} ↦ x b.val) (0 : Fin s → ℝ) k
      fun ⟨a, ha⟩ ↦ hk (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
  have hl2 : vecL2Norm y = vecL2Norm (vecRestrict B x) := by
    rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_def]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun k _ hk ↦ by simp [hy_out k hk]), Finset.sum_map]
    simp_rw [hy_emb]
    exact Finset.sum_coe_sort B fun j ↦ x j ^ 2
  have hl1 : vecL1Norm y = vecL1NormOn B x := by
    rw [vecL1Norm_def, vecL1NormOn_def,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
        (fun k _ hk ↦ by simp [hy_out k hk]), Finset.sum_map]
    simp_rw [hy_emb]
    exact Finset.sum_coe_sort B fun j ↦ |x j|
  have hmin0 : vecMinAbs y = 0 := by
    have hcard_map : (Finset.univ.map emb).card < (Finset.univ : Finset (Fin s)).card := by
      simpa [Fintype.card_coe] using hcard
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_map
    exact le_antisymm ((vecMinAbs_le y k₀).trans_eq (by simp [hy_out k₀ hk₀]))
      (vecMinAbs_nonneg y)
  have hmax_le : vecMaxAbs y ≤ B.sup' hB (fun j ↦ |x j|) := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    by_cases hk : k ∈ Finset.univ.map emb
    · rcases Finset.mem_map.mp hk with ⟨a, _, rfl⟩
      rw [hy_emb a]
      exact Finset.le_sup' (fun j ↦ |x j|) a.property
    · rw [hy_out k hk, abs_zero]
      obtain ⟨j₀, hj₀⟩ := hB
      exact (abs_nonneg (x j₀)).trans (Finset.le_sup' (fun j ↦ |x j|) hj₀)
  have h := vecL2Norm_sub_vecL1Norm_div_sqrt_le y
  rw [Fintype.card_fin, hl2, hl1, hmin0, sub_zero] at h
  have hsq_nn : 0 ≤ Real.sqrt s / 4 := by positivity
  nlinarith

end BlockSpreadBounds

end PaperLib.Matrix
