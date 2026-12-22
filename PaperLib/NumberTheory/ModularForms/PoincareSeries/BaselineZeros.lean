module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Baseline Phase, Low-Norm Envelopes, and Sign Points for Poincaré Series on the Unit Arc

For an even modular weight $k \ge 4$ and integer index $m \le 0$, R. A. Rankin's analysis of the
zeros of the level-one Poincaré series $G_k(z, m)$ on the unit-circle arc
$A = \{e^{i\theta} : \theta \in [\pi/2, 2\pi/3]\}$ compares the rescaled real-valued function
$H_{k,m}(\theta) = e^{2\pi m \sin\theta} e^{ik\theta/2} G_k(e^{i\theta}, m)$ with the main
oscillatory term $2 \cos b_{k,m}(\theta)$, where
$b_{k,m}(\theta) = k\theta/2 + 2m\pi \cos\theta$, perturbed by the low-norm terms
$P_{k,m}(\theta)$ and $Q_{k,m}(\theta)$ together with the higher-norm tail.

Writing $k = 12 m(k) + s$ with $s \in \{0, 4, 6, 8, 10, 14\}$
(`PaperLib.ModularForm.rankinQuotient` and `PaperLib.ModularForm.rankinRemainder`) and
$r_k = k \bmod 4$ (`PaperLib.ModularForm.weightModFour`), this file develops:
1. The arithmetic of the Rankin decomposition $k = 12 m(k) + s$ and weight residue $r_k$,
   including uniqueness, nonnegativity for $k \ge 4$, explicit small-weight and threshold
   evaluations, divisibility $4 \mid k + r_k$, and the valence remainder inequality
   $s \le 6a + 4b$ whenever $12 \mid 6a + 4b - s$ for $a, b \ge 0$.
2. Calculus, derivative bounds, strict monotonicity, and mean-value difference estimates for
   `PaperLib.ModularForm.poincarePhase`, strict monotonicity and unit upper bound for
   `PaperLib.ModularForm.poincareArcP` on $[\pi/2, 2\pi/3]$, and the uniform bound
   $|Q_{k,m}(\theta)| \le e^{m\pi} / 2^{k/2}$ for `PaperLib.ModularForm.poincareArcQ`.
3. The first $m(k) - m$ baseline cosine zeros $\alpha_{k,m}^{(i)}$
   (`PaperLib.ModularForm.poincareBaselineZero`) in $(\pi/2, 2\pi/3)$ and the $m(k) - m + 1$
   alternating sign points $\beta_{k,m}^{(j)}$ (`PaperLib.ModularForm.poincareSignPoint`) in
   $[\pi/2, 2\pi/3]$, their strict interlacing
   $\beta_{k,m}^{(i-1)} < \alpha_{k,m}^{(i)} < \beta_{k,m}^{(i)}$, pairwise disjointness of the
   bracketing intervals $(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$, and the characterization of
   $\alpha_{k,m}^{(1)} < \cdots < \alpha_{k,m}^{(m(k)-m)}$ as the first $m(k) - m$ zeros of
   $\theta \mapsto \cos b_{k,m}(\theta)$ in $(\pi/2, 2\pi/3)$.

## Main declarations

- `PaperLib.ModularForm.rankinRemainder`, `PaperLib.ModularForm.rankinQuotient`,
  `PaperLib.ModularForm.weightModFour`,
  `PaperLib.ModularForm.twelve_mul_rankinQuotient_add_rankinRemainder`,
  `PaperLib.ModularForm.rankinQuotient_unique`,
  `PaperLib.ModularForm.six_mul_add_four_mul_ge_rankinRemainder`: Rankin weight decomposition and
  valence remainder inequality.
- `PaperLib.ModularForm.poincarePhase`, `PaperLib.ModularForm.hasDerivAt_poincarePhase`,
  `PaperLib.ModularForm.deriv_poincarePhase_le`, `PaperLib.ModularForm.le_deriv_poincarePhase`,
  `PaperLib.ModularForm.strictMonoOn_poincarePhase`: phase $b_{k,m}(\theta)$, derivative bounds,
  and strict monotonicity.
- `PaperLib.ModularForm.poincareArcP`, `PaperLib.ModularForm.strictMonoOn_poincareArcP`,
  `PaperLib.ModularForm.poincareArcP_le_one`, `PaperLib.ModularForm.poincareArcP_lt_one`,
  `PaperLib.ModularForm.poincareArcQ`, `PaperLib.ModularForm.abs_poincareArcQ_le`: low-norm
  envelope functions $P_{k,m}(\theta)$ and $Q_{k,m}(\theta)$ and their arc bounds.
- `PaperLib.ModularForm.poincareBaselineTarget`, `PaperLib.ModularForm.poincareBaselineZero`,
  `PaperLib.ModularForm.poincareBaselineZero_mem_Ioo`,
  `PaperLib.ModularForm.poincarePhase_poincareBaselineZero`,
  `PaperLib.ModularForm.existsUnique_poincareBaselineZero_of_cos_poincarePhase_eq_zero`: baseline
  cosine zeros $\alpha_{k,m}^{(i)}$ and their initial-segment characterization.
- `PaperLib.ModularForm.poincareSignPoint`, `PaperLib.ModularForm.poincarePhase_poincareSignPoint`,
  `PaperLib.ModularForm.cos_poincarePhase_poincareSignPoint`,
  `PaperLib.ModularForm.poincareSignPoint_lt_poincareBaselineZero`,
  `PaperLib.ModularForm.poincareBaselineZero_lt_poincareSignPoint`,
  `PaperLib.ModularForm.disjoint_Ioo_poincareSignPoint`: alternating sign points
  $\beta_{k,m}^{(j)}$ and disjoint bracketing intervals.

## References

* Divyanshu Kala, *On the monomials of Poincaré Series of negative index*, arXiv:2609.28350
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ModularForm

/-! ### 1. Rankin weight decomposition and residue mod 4 -/

/-- The Rankin remainder $s \in \mathbb{Z}$ associated to an integer weight $k$, equal to $14$
when $k \equiv 2 \pmod{12}$ and to $k \bmod 12$ otherwise. For even $k$, it takes values in
$\{0, 4, 6, 8, 10, 14\}$. -/
def rankinRemainder (k : ℤ) : ℤ :=
  if k % 12 = 2 then 14 else k % 12

theorem rankinRemainder_def (k : ℤ) :
    rankinRemainder k = if k % 12 = 2 then 14 else k % 12 := by
  rfl

/-- The Rankin weight quotient $m(k) = (k - s) / 12$, where $s$ is `rankinRemainder k`, satisfying
$k = 12 m(k) + s$. For an even weight $k \ge 4$, $m(k) = \dim S_k(\mathrm{SL}_2(\mathbb{Z}))$ when
$k \ge 4$ except at $k = 2$ (excluded by $k \ge 4$). -/
def rankinQuotient (k : ℤ) : ℤ :=
  (k - rankinRemainder k) / 12

theorem rankinQuotient_def (k : ℤ) :
    rankinQuotient k = (k - rankinRemainder k) / 12 := by
  rfl

/-- The Euclidean remainder $r_k = k \bmod 4 \in \{0, 1, 2, 3\}$, taking values in $\{0, 2\}$ for
even weights $k$. -/
def weightModFour (k : ℤ) : ℤ :=
  k % 4

theorem weightModFour_def (k : ℤ) :
    weightModFour k = k % 4 := by
  rfl

/-- For every integer $k$, `rankinRemainder k` is nonnegative. -/
theorem rankinRemainder_nonneg (k : ℤ) : 0 ≤ rankinRemainder k := by
  unfold rankinRemainder
  omega

/-- For every integer $k$, `rankinRemainder k` is at most $14$. -/
theorem rankinRemainder_le_fourteen (k : ℤ) : rankinRemainder k ≤ 14 := by
  unfold rankinRemainder
  omega

/-- For even $k$, `rankinRemainder k` belongs to $\{0, 4, 6, 8, 10, 14\}$. -/
theorem rankinRemainder_mem {k : ℤ} (heven : Even k) :
    rankinRemainder k ∈ ({0, 4, 6, 8, 10, 14} : Set ℤ) := by
  rcases heven with ⟨r, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold rankinRemainder
  omega

/-- Exact linear decomposition $12 m(k) + s = k$ for every integer $k$. -/
@[simp, grind =]
theorem twelve_mul_rankinQuotient_add_rankinRemainder (k : ℤ) :
    12 * rankinQuotient k + rankinRemainder k = k := by
  unfold rankinQuotient rankinRemainder
  omega

/-- Uniqueness of the Rankin decomposition $k = 12 q + s$ with $s \in \{0, 4, 6, 8, 10, 14\}$. -/
theorem rankinQuotient_unique {k q s : ℤ}
    (hs : s ∈ ({0, 4, 6, 8, 10, 14} : Set ℤ)) (hk : 12 * q + s = k) :
    q = rankinQuotient k ∧ s = rankinRemainder k := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  unfold rankinQuotient rankinRemainder
  omega

/-- For any even integer $k \ge 4$, the Rankin quotient $m(k)$ is nonnegative. -/
theorem rankinQuotient_nonneg {k : ℤ} (heven : Even k) (hk : 4 ≤ k) :
    0 ≤ rankinQuotient k := by
  have hmem := rankinRemainder_mem heven
  have hsum := twelve_mul_rankinQuotient_add_rankinRemainder k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Shifting the weight by $12$ increments `rankinQuotient` by $1$. -/
@[simp]
theorem rankinQuotient_add_twelve (k : ℤ) :
    rankinQuotient (k + 12) = rankinQuotient k + 1 := by
  unfold rankinQuotient rankinRemainder
  omega

/-- Shifting the weight by $12$ preserves `rankinRemainder`. -/
@[simp]
theorem rankinRemainder_add_twelve (k : ℤ) :
    rankinRemainder (k + 12) = rankinRemainder k := by
  unfold rankinRemainder
  omega

@[simp] theorem rankinRemainder_zero : rankinRemainder 0 = 0 := by decide

@[simp] theorem rankinRemainder_four : rankinRemainder 4 = 4 := by decide

@[simp] theorem rankinRemainder_six : rankinRemainder 6 = 6 := by decide

@[simp] theorem rankinRemainder_eight : rankinRemainder 8 = 8 := by decide

@[simp] theorem rankinRemainder_ten : rankinRemainder 10 = 10 := by decide

@[simp] theorem rankinRemainder_twelve : rankinRemainder 12 = 0 := by decide

@[simp] theorem rankinRemainder_fourteen : rankinRemainder 14 = 14 := by decide

@[simp] theorem rankinRemainder_fifty : rankinRemainder 50 = 14 := by decide

@[simp] theorem rankinRemainder_fifty_two : rankinRemainder 52 = 4 := by decide

@[simp] theorem rankinQuotient_zero : rankinQuotient 0 = 0 := by decide

@[simp] theorem rankinQuotient_four : rankinQuotient 4 = 0 := by decide

@[simp] theorem rankinQuotient_six : rankinQuotient 6 = 0 := by decide

@[simp] theorem rankinQuotient_eight : rankinQuotient 8 = 0 := by decide

@[simp] theorem rankinQuotient_ten : rankinQuotient 10 = 0 := by decide

@[simp] theorem rankinQuotient_twelve : rankinQuotient 12 = 1 := by decide

@[simp] theorem rankinQuotient_fourteen : rankinQuotient 14 = 0 := by decide

@[simp] theorem rankinQuotient_fifty : rankinQuotient 50 = 3 := by decide

@[simp] theorem rankinQuotient_fifty_two : rankinQuotient 52 = 4 := by decide

@[simp] theorem weightModFour_zero : weightModFour 0 = 0 := by decide

@[simp] theorem weightModFour_four : weightModFour 4 = 0 := by decide

@[simp] theorem weightModFour_six : weightModFour 6 = 2 := by decide

@[simp] theorem weightModFour_eight : weightModFour 8 = 0 := by decide

@[simp] theorem weightModFour_ten : weightModFour 10 = 2 := by decide

@[simp] theorem weightModFour_twelve : weightModFour 12 = 0 := by decide

@[simp] theorem weightModFour_fourteen : weightModFour 14 = 2 := by decide

@[simp] theorem weightModFour_fifty : weightModFour 50 = 2 := by decide

@[simp] theorem weightModFour_fifty_two : weightModFour 52 = 0 := by decide

/-- For every integer $k$, `weightModFour k` is nonnegative. -/
theorem weightModFour_nonneg (k : ℤ) : 0 ≤ weightModFour k := by
  unfold weightModFour
  omega

/-- For every integer $k$, `weightModFour k < 4`. -/
theorem weightModFour_lt_four (k : ℤ) : weightModFour k < 4 := by
  unfold weightModFour
  omega

/-- Shifting an integer by $4$ preserves `weightModFour`. -/
@[simp]
theorem weightModFour_add_four (k : ℤ) : weightModFour (k + 4) = weightModFour k := by
  unfold weightModFour
  omega

/-- For even $k$, `weightModFour k` is either $0$ or $2$. -/
theorem weightModFour_eq_zero_or_two {k : ℤ} (heven : Even k) :
    weightModFour k = 0 ∨ weightModFour k = 2 := by
  rcases heven with ⟨r, rfl⟩
  unfold weightModFour
  omega

/-- For even $k$, `weightModFour k ≤ 2`. -/
theorem weightModFour_le_two {k : ℤ} (heven : Even k) : weightModFour k ≤ 2 := by
  rcases weightModFour_eq_zero_or_two heven with h | h <;> omega

/-- For even $k$, $4$ divides $k + (k \bmod 4)$. -/
theorem even_add_weightModFour {k : ℤ} (heven : Even k) :
    4 ∣ k + weightModFour k := by
  rcases heven with ⟨r, rfl⟩
  unfold weightModFour
  omega

/-- `rankinRemainder k` has the same remainder modulo $4$ as $k$. -/
@[simp]
theorem weightModFour_rankinRemainder (k : ℤ) :
    weightModFour (rankinRemainder k) = weightModFour k := by
  unfold weightModFour rankinRemainder
  omega

/-- For even $k$, `rankinRemainder k - 3 * weightModFour k` belongs to $\{0, 4, 8\}$. -/
theorem rankinRemainder_sub_three_mul_weightModFour_mem {k : ℤ} (heven : Even k) :
    rankinRemainder k - 3 * weightModFour k ∈ ({0, 4, 8} : Set ℤ) := by
  rcases heven with ⟨r, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold rankinRemainder weightModFour
  omega

/-- Valence remainder inequality: for even $k$ and nonnegative integers $a, b$ satisfying
$12 \mid 6a + 4b - s$ (where $s$ is `rankinRemainder k`), one has $s \le 6a + 4b$. -/
theorem six_mul_add_four_mul_ge_rankinRemainder {k a b : ℤ} (heven : Even k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdvd : 12 ∣ 6 * a + 4 * b - rankinRemainder k) :
    rankinRemainder k ≤ 6 * a + 4 * b := by
  have hmem := rankinRemainder_mem heven
  rcases hdvd with ⟨c, hc⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-! ### 2. Phase $b_{k,m}(\theta)$ and low-norm terms $P_{k,m}(\theta), Q_{k,m}(\theta)$ -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma sin_ge_sqrt_three_div_two_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.sqrt 3 / 2 ≤ Real.sin θ := by
  rcases hθ with ⟨h₁, h₂⟩
  have hsub : Real.pi - θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hmono : Real.sin (Real.pi / 3) ≤ Real.sin (Real.pi - θ) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hsub.2⟩ hsub.1
  rwa [Real.sin_pi_sub, Real.sin_pi_div_three] at hmono

private lemma sin_gt_sqrt_three_div_two_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.sqrt 3 / 2 < Real.sin θ := by
  rcases hθ with ⟨h₁, h₂⟩
  have hlt : Real.pi / 3 < Real.pi - θ := by linarith
  have hmono : Real.sin (Real.pi / 3) < Real.sin (Real.pi - θ) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hlt
  rwa [Real.sin_pi_sub, Real.sin_pi_div_three] at hmono

private lemma sin_lt_one_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.sin θ < 1 := by
  rcases hθ with ⟨h₁, h₂⟩
  have hlt : Real.pi - θ < Real.pi / 2 := by linarith
  have hmono : Real.sin (Real.pi - θ) < Real.sin (Real.pi / 2) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
  rwa [Real.sin_pi_sub, Real.sin_pi_div_two] at hmono

private lemma half_le_cos_half_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    (1 / 2 : ℝ) ≤ Real.cos (θ / 2) := by
  rcases hθ with ⟨h₁, h₂⟩
  have hanti : Real.cos (Real.pi / 3) ≤ Real.cos (θ / 2) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  rwa [Real.cos_pi_div_three] at hanti

private lemma sqrt_two_div_two_le_sin_half_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.sqrt 2 / 2 ≤ Real.sin (θ / 2) := by
  rcases hθ with ⟨h₁, h₂⟩
  have hmono : Real.sin (Real.pi / 4) ≤ Real.sin (θ / 2) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  rwa [Real.sin_pi_div_four] at hmono

/-- The oscillatory phase $b_{k,m}(\theta) = k\theta/2 + 2m\pi \cos\theta$ governing the main term
$2 \cos b_{k,m}(\theta)$ of a level-one Poincaré series of weight $k$ and index $m$ along the unit
circle $z = e^{i\theta}$. -/
noncomputable def poincarePhase (k m : ℤ) (θ : ℝ) : ℝ :=
  (k : ℝ) * θ / 2 + 2 * (m : ℝ) * Real.pi * Real.cos θ

theorem poincarePhase_def (k m : ℤ) (θ : ℝ) :
    poincarePhase k m θ = (k : ℝ) * θ / 2 + 2 * (m : ℝ) * Real.pi * Real.cos θ := by
  rfl

@[simp, grind =]
theorem poincarePhase_pi_div_two (k m : ℤ) :
    poincarePhase k m (Real.pi / 2) = (k : ℝ) * Real.pi / 4 := by
  rw [poincarePhase_def, Real.cos_pi_div_two]
  ring

@[simp, grind =]
theorem poincarePhase_two_pi_div_three (k m : ℤ) :
    poincarePhase k m (2 * Real.pi / 3) = (k : ℝ) * Real.pi / 3 - (m : ℝ) * Real.pi := by
  rw [poincarePhase_def, cos_two_pi_div_three]
  ring

/-- For fixed integers $k, m$, `poincarePhase k m` is continuous on $\mathbb{R}$. -/
theorem continuous_poincarePhase (k m : ℤ) : Continuous (poincarePhase k m) := by
  unfold poincarePhase
  fun_prop

/-- Exact derivative of `poincarePhase k m` at any $\theta \in \mathbb{R}$. -/
theorem hasDerivAt_poincarePhase (k m : ℤ) (θ : ℝ) :
    HasDerivAt (poincarePhase k m) ((k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin θ) θ := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x / 2) ((k : ℝ) * 1 / 2) θ :=
    ((hasDerivAt_id θ).const_mul (k : ℝ)).div_const 2
  have h₂ : HasDerivAt (fun x : ℝ ↦ 2 * (m : ℝ) * Real.pi * Real.cos x)
      (2 * (m : ℝ) * Real.pi * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul (2 * (m : ℝ) * Real.pi)
  have hsum : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x / 2 + 2 * (m : ℝ) * Real.pi * Real.cos x)
      ((k : ℝ) * 1 / 2 + 2 * (m : ℝ) * Real.pi * (-Real.sin θ)) θ := h₁.add h₂
  unfold poincarePhase
  convert hsum using 1
  ring

@[simp]
theorem deriv_poincarePhase (k m : ℤ) (θ : ℝ) :
    deriv (poincarePhase k m) θ = (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin θ :=
  (hasDerivAt_poincarePhase k m θ).deriv

/-- Global upper bound $b_{k,m}'(\theta) \le k/2 - 2m\pi$ for $m \le 0$. -/
theorem deriv_poincarePhase_le {k m : ℤ} (hm : m ≤ 0) {θ : ℝ} :
    deriv (poincarePhase k m) θ ≤ (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi := by
  rw [deriv_poincarePhase]
  have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
  have hcoeff : 0 ≤ -2 * (m : ℝ) * Real.pi := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hsin : Real.sin θ ≤ 1 := Real.sin_le_one θ
  nlinarith

/-- Strict upper bound $b_{k,m}'(\theta) < k/2 - 2m\pi$ on $(\pi/2, 2\pi/3)$ for $m < 0$. -/
theorem deriv_poincarePhase_lt {k m : ℤ} (hm : m < 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) :
    deriv (poincarePhase k m) θ < (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi := by
  rw [deriv_poincarePhase]
  have hm' : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  have hcoeff : 0 < -2 * (m : ℝ) * Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsin : Real.sin θ < 1 := sin_lt_one_of_mem_Ioo hθ
  nlinarith

/-- Lower bound $k/2 - \sqrt{3} m \pi \le b_{k,m}'(\theta)$ on $[\pi/2, 2\pi/3]$ for $m \le 0$. -/
theorem le_deriv_poincarePhase {k m : ℤ} (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    (k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi ≤ deriv (poincarePhase k m) θ := by
  rw [deriv_poincarePhase]
  have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
  have hcoeff : 0 ≤ -2 * (m : ℝ) * Real.pi := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hsin : Real.sqrt 3 / 2 ≤ Real.sin θ := sin_ge_sqrt_three_div_two_of_mem_Icc hθ
  nlinarith

/-- Strict lower bound $k/2 - \sqrt{3} m \pi < b_{k,m}'(\theta)$ on $(\pi/2, 2\pi/3)$ for
$m < 0$. -/
theorem lt_deriv_poincarePhase {k m : ℤ} (hm : m < 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) :
    (k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi < deriv (poincarePhase k m) θ := by
  rw [deriv_poincarePhase]
  have hm' : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  have hcoeff : 0 < -2 * (m : ℝ) * Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsin : Real.sqrt 3 / 2 < Real.sin θ := sin_gt_sqrt_three_div_two_of_mem_Ioo hθ
  nlinarith

/-- For $k > 0$ and $m \le 0$, `poincarePhase k m` is strictly increasing on $[0, \pi]$. -/
theorem strictMonoOn_poincarePhase_Icc_zero_pi {k m : ℤ} (hk : 0 < k) (hm : m ≤ 0) :
    StrictMonoOn (poincarePhase k m) (Set.Icc 0 Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
    (continuous_poincarePhase k m).continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  rw [deriv_poincarePhase]
  have hk' : (0 : ℝ) < k := Int.cast_pos.mpr hk
  have hm_pi : (m : ℝ) * Real.pi ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm) Real.pi_pos.le
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  nlinarith

/-- For $k > 0$ and $m \le 0$, `poincarePhase k m` is strictly increasing on $(0, \pi)$. -/
theorem strictMonoOn_poincarePhase_Ioo {k m : ℤ} (hk : 0 < k) (hm : m ≤ 0) :
    StrictMonoOn (poincarePhase k m) (Set.Ioo 0 Real.pi) :=
  (strictMonoOn_poincarePhase_Icc_zero_pi hk hm).mono Set.Ioo_subset_Icc_self

/-- For $k > 0$ and $m \le 0$, `poincarePhase k m` is strictly increasing on
$[\pi/2, 2\pi/3]$. -/
theorem strictMonoOn_poincarePhase {k m : ℤ} (hk : 0 < k) (hm : m ≤ 0) :
    StrictMonoOn (poincarePhase k m) (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  refine (strictMonoOn_poincarePhase_Icc_zero_pi hk hm).mono fun θ hθ ↦ ?_
  exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

/-- Mean-value upper bound on phase differences for $m \le 0$ and $x \le y$. -/
theorem poincarePhase_sub_le {k m : ℤ} (hm : m ≤ 0) {x y : ℝ} (hxy : x ≤ y) :
    poincarePhase k m y - poincarePhase k m x ≤
      ((k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi) * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (poincarePhase k m) _ hlt
      (continuous_poincarePhase k m).continuousOn
      (fun z _ ↦ hasDerivAt_poincarePhase k m z)
    have hbound : (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin ξ ≤
        (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi := by
      simpa [deriv_poincarePhase] using deriv_poincarePhase_le (k := k) hm (θ := ξ)
    have hpos : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hξ
    nlinarith

/-- Strict mean-value upper bound on phase differences on $[\pi/2, 2\pi/3]$ for $m < 0$ and
$x < y$. -/
theorem poincarePhase_sub_lt {k m : ℤ} (hm : m < 0) {x y : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3))
    (hy : y ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) (hxy : x < y) :
    poincarePhase k m y - poincarePhase k m x <
      ((k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi) * (y - x) := by
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (poincarePhase k m) _ hxy
    (continuous_poincarePhase k m).continuousOn
    (fun z _ ↦ hasDerivAt_poincarePhase k m z)
  have hξ_Ioo : ξ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨lt_of_le_of_lt hx.1 hξ_mem.1, lt_of_lt_of_le hξ_mem.2 hy.2⟩
  have hbound : (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin ξ <
      (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi := by
    simpa [deriv_poincarePhase] using deriv_poincarePhase_lt (k := k) hm hξ_Ioo
  have hpos : 0 < y - x := sub_pos.mpr hxy
  rw [eq_div_iff hpos.ne'] at hξ
  nlinarith

/-- Mean-value lower bound on phase differences on $[\pi/2, 2\pi/3]$ for $m \le 0$ and
$x \le y$. -/
theorem le_poincarePhase_sub {k m : ℤ} (hm : m ≤ 0) {x y : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3))
    (hy : y ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) (hxy : x ≤ y) :
    ((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * (y - x) ≤
      poincarePhase k m y - poincarePhase k m x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (poincarePhase k m) _ hlt
      (continuous_poincarePhase k m).continuousOn
      (fun z _ ↦ hasDerivAt_poincarePhase k m z)
    have hξ_Icc : ξ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
      ⟨le_trans hx.1 hξ_mem.1.le, le_trans hξ_mem.2.le hy.2⟩
    have hbound : (k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi ≤
        (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin ξ := by
      simpa [deriv_poincarePhase] using le_deriv_poincarePhase (k := k) hm hξ_Icc
    have hpos : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hξ
    nlinarith

/-- Strict mean-value lower bound on phase differences on $[\pi/2, 2\pi/3]$ for $m < 0$ and
$x < y$. -/
theorem lt_poincarePhase_sub {k m : ℤ} (hm : m < 0) {x y : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3))
    (hy : y ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) (hxy : x < y) :
    ((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * (y - x) <
      poincarePhase k m y - poincarePhase k m x := by
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (poincarePhase k m) _ hxy
    (continuous_poincarePhase k m).continuousOn
    (fun z _ ↦ hasDerivAt_poincarePhase k m z)
  have hξ_Ioo : ξ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨lt_of_le_of_lt hx.1 hξ_mem.1, lt_of_lt_of_le hξ_mem.2 hy.2⟩
  have hbound : (k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi <
      (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin ξ := by
    simpa [deriv_poincarePhase] using lt_deriv_poincarePhase (k := k) hm hξ_Ioo
  have hpos : 0 < y - x := sub_pos.mpr hxy
  rw [eq_div_iff hpos.ne'] at hξ
  nlinarith

/-- The norm-$2$ envelope term $P_{k,m}(\theta) =
\exp(m\pi(2\sin\theta - \tan(\theta/2))) / (2\cos(\theta/2))^k$ arising from $(c, d) = \pm(1, 1)$
in the unit-arc decomposition of $G_k(e^{i\theta}, m)$. -/
noncomputable def poincareArcP (k m : ℤ) (θ : ℝ) : ℝ :=
  Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - Real.tan (θ / 2))) /
    (2 * Real.cos (θ / 2)) ^ k

theorem poincareArcP_def (k m : ℤ) (θ : ℝ) :
    poincareArcP k m θ =
      Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - Real.tan (θ / 2))) /
        (2 * Real.cos (θ / 2)) ^ k := by
  rfl

private lemma continuousOn_tan_half :
    ContinuousOn (fun θ : ℝ ↦ Real.tan (θ / 2)) (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  simp_rw [Real.tan_eq_sin_div_cos]
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun θ hθ ↦ ?_
  linarith [half_le_cos_half_of_mem_Icc hθ]

/-- `poincareArcP k m` is continuous on $[\pi/2, 2\pi/3]$. -/
theorem continuousOn_poincareArcP (k m : ℤ) :
    ContinuousOn (poincareArcP k m) (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  unfold poincareArcP
  have hcos_ne : ∀ θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3), 2 * Real.cos (θ / 2) ≠ 0 := by
    intro θ hθ
    linarith [half_le_cos_half_of_mem_Icc hθ]
  have hnum : ContinuousOn
      (fun θ : ℝ ↦ Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - Real.tan (θ / 2))))
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).sub continuousOn_tan_half))
  have hden : ContinuousOn (fun θ : ℝ ↦ (2 * Real.cos (θ / 2)) ^ k)
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
    ContinuousOn.zpow₀ (Continuous.continuousOn (by fun_prop)) k fun θ hθ ↦ Or.inl (hcos_ne θ hθ)
  exact hnum.div hden fun θ hθ ↦ zpow_ne_zero k (hcos_ne θ hθ)

/-- `poincareArcP k m θ` is strictly positive for $\theta \in [\pi/2, 2\pi/3]$. -/
theorem poincareArcP_pos {k m : ℤ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    0 < poincareArcP k m θ := by
  rw [poincareArcP_def]
  have hcos : 0 < 2 * Real.cos (θ / 2) := by linarith [half_le_cos_half_of_mem_Icc hθ]
  exact div_pos (Real.exp_pos _) (zpow_pos hcos k)

@[simp]
theorem poincareArcP_two_pi_div_three (k m : ℤ) :
    poincareArcP k m (2 * Real.pi / 3) = 1 := by
  rw [poincareArcP_def, sin_two_pi_div_three]
  have hhalf : 2 * Real.pi / 3 / 2 = Real.pi / 3 := by ring
  rw [hhalf, Real.tan_pi_div_three, Real.cos_pi_div_three]
  have h1 : 2 * (Real.sqrt 3 / 2) - Real.sqrt 3 = 0 := by ring
  have h2 : (2 * (1 / 2 : ℝ)) ^ k = 1 := by norm_num
  rw [h1, h2, mul_zero, Real.exp_zero, div_one]

private lemma antitoneOn_two_sin_sub_tan_half :
    StrictAntiOn (fun θ : ℝ ↦ 2 * Real.sin θ - Real.tan (θ / 2))
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  intro x hx y hy hxy
  have hsin : Real.sin y < Real.sin x := by
    have hlt : Real.pi - y < Real.pi - x := by linarith
    have hm : Real.sin (Real.pi - y) < Real.sin (Real.pi - x) :=
      Real.strictMonoOn_sin
        ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1]⟩
        ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩ hlt
    simpa [Real.sin_pi_sub] using hm
  have htan : Real.tan (x / 2) < Real.tan (y / 2) :=
    Real.strictMonoOn_tan
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩ (by linarith)
  linarith

private lemma monotoneOn_poincareArcP_exp {m : ℤ} (hm : m ≤ 0) :
    MonotoneOn (fun θ : ℝ ↦ Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - Real.tan (θ / 2))))
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have hg : 2 * Real.sin y - Real.tan (y / 2) ≤ 2 * Real.sin x - Real.tan (x / 2) :=
    antitoneOn_two_sin_sub_tan_half.antitoneOn hx hy hxy
  have hm' : (m : ℝ) * Real.pi ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm) Real.pi_pos.le
  exact mul_le_mul_of_nonpos_left hg hm'

/-- For $k > 0$ and $m \le 0$, `poincareArcP k m` is strictly increasing on $[\pi/2, 2\pi/3]$. -/
theorem strictMonoOn_poincareArcP {k m : ℤ} (hk : 0 < k) (hm : m ≤ 0) :
    StrictMonoOn (poincareArcP k m) (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  intro x hx y hy hxy
  rw [poincareArcP_def, poincareArcP_def]
  have hexp_le :
      Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin x - Real.tan (x / 2))) ≤
        Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin y - Real.tan (y / 2))) :=
    monotoneOn_poincareArcP_exp hm hx hy hxy.le
  have hexp_pos : 0 < Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin y - Real.tan (y / 2))) :=
    Real.exp_pos _
  have hcos_lt : 2 * Real.cos (y / 2) < 2 * Real.cos (x / 2) := by
    have hc : Real.cos (y / 2) < Real.cos (x / 2) :=
      Real.strictAntiOn_cos
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩ (by linarith)
    linarith
  have hcos_y_pos : 0 < 2 * Real.cos (y / 2) := by linarith [half_le_cos_half_of_mem_Icc hy]
  lift k to ℕ using hk.le
  have hk_ne : k ≠ 0 := by omega
  have hpow_lt : (2 * Real.cos (y / 2)) ^ k < (2 * Real.cos (x / 2)) ^ k :=
    pow_lt_pow_left₀ hcos_lt hcos_y_pos.le hk_ne
  simp only [zpow_natCast]
  have hpow_y_pos : 0 < (2 * Real.cos (y / 2)) ^ k := pow_pos hcos_y_pos k
  calc Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin x - Real.tan (x / 2))) /
        (2 * Real.cos (x / 2)) ^ k
      ≤ Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin y - Real.tan (y / 2))) /
          (2 * Real.cos (x / 2)) ^ k :=
        div_le_div_of_nonneg_right hexp_le (pow_pos (by linarith) k).le
    _ < Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin y - Real.tan (y / 2))) /
          (2 * Real.cos (y / 2)) ^ k :=
        div_lt_div_of_pos_left hexp_pos hpow_y_pos hpow_lt

/-- On $[\pi/2, 2\pi/3]$, `poincareArcP k m θ ≤ 1` for $k \ge 0$ and $m \le 0$. -/
theorem poincareArcP_le_one {k m : ℤ} (hk : 0 ≤ k) (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    poincareArcP k m θ ≤ 1 := by
  have hend : (2 * Real.pi / 3 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · have hle := monotoneOn_poincareArcP_exp hm hθ hend hθ.2
    have hzero : poincareArcP 0 m θ =
        Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - Real.tan (θ / 2))) := by
      rw [poincareArcP_def, zpow_zero, div_one]
    have hzero_end : poincareArcP 0 m (2 * Real.pi / 3) =
        Real.exp ((m : ℝ) * Real.pi *
          (2 * Real.sin (2 * Real.pi / 3) - Real.tan (2 * Real.pi / 3 / 2))) := by
      rw [poincareArcP_def, zpow_zero, div_one]
    rw [hzero, ← poincareArcP_two_pi_div_three 0 m, hzero_end]
    exact hle
  · exact ((strictMonoOn_poincareArcP hk_pos hm).monotoneOn hθ hend hθ.2).trans_eq
      (poincareArcP_two_pi_div_three k m)

/-- On $[\pi/2, 2\pi/3)$, `poincareArcP k m θ < 1` strictly for $k > 0$ and $m \le 0$. -/
theorem poincareArcP_lt_one {k m : ℤ} (hk : 0 < k) (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (Real.pi / 2) (2 * Real.pi / 3)) :
    poincareArcP k m θ < 1 := by
  have hend : (2 * Real.pi / 3 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  exact (strictMonoOn_poincareArcP hk hm ⟨hθ.1, hθ.2.le⟩ hend hθ.2).trans_eq
    (poincareArcP_two_pi_div_three k m)

/-- The signed norm-$2$ term $Q_{k,m}(\theta) =
(-1)^{k/2} \exp(m\pi(2\sin\theta - \cot(\theta/2))) / (2\sin(\theta/2))^k$ arising from
$(c, d) = \pm(1, -1)$ for even weight $k$ along the unit arc. -/
noncomputable def poincareArcQ (k m : ℤ) (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k / 2) * Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - (Real.tan (θ / 2))⁻¹)) /
    (2 * Real.sin (θ / 2)) ^ k

theorem poincareArcQ_def (k m : ℤ) (θ : ℝ) :
    poincareArcQ k m θ =
      (-1 : ℝ) ^ (k / 2) *
        Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - (Real.tan (θ / 2))⁻¹)) /
        (2 * Real.sin (θ / 2)) ^ k := by
  rfl

private lemma one_le_tan_half_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    1 ≤ Real.tan (θ / 2) := by
  have hmono : Real.tan (Real.pi / 4) ≤ Real.tan (θ / 2) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩ (by linarith [hθ.1])
  rwa [Real.tan_pi_div_four] at hmono

private lemma tan_half_le_sqrt_three_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.tan (θ / 2) ≤ Real.sqrt 3 := by
  have hmono : Real.tan (θ / 2) ≤ Real.tan (Real.pi / 3) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.2])
  rwa [Real.tan_pi_div_three] at hmono

private lemma one_le_two_sin_sub_inv_tan_half {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    1 ≤ 2 * Real.sin θ - (Real.tan (θ / 2))⁻¹ := by
  set t := Real.tan (θ / 2)
  have ht₁ : 1 ≤ t := one_le_tan_half_of_mem_Icc hθ
  have ht₂ : t ≤ Real.sqrt 3 := tan_half_le_sqrt_three_of_mem_Icc hθ
  have ht_sq : t ^ 2 ≤ 3 := by
    calc t ^ 2 ≤ (Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) ht₂
      _ = 3 := Real.sq_sqrt (by norm_num)
  have hcos_pos : 0 < Real.cos (θ / 2) := by linarith [half_le_cos_half_of_mem_Icc hθ]
  have hsin_eq : Real.sin θ = 2 * t / (1 + t ^ 2) := by
    have h2 : θ = 2 * (θ / 2) := by ring
    rw [h2, Real.sin_two_mul]
    have ht_def : t = Real.sin (θ / 2) / Real.cos (θ / 2) := Real.tan_eq_sin_div_cos (θ / 2)
    rw [ht_def]
    field_simp [hcos_pos.ne']
    rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsin_eq]
  have ht_pos : 0 < t := by linarith
  have hden_pos : 0 < t * (1 + t ^ 2) := by positivity
  suffices hdiff : 0 ≤ 2 * (2 * t / (1 + t ^ 2)) - t⁻¹ - 1 by linarith
  have halg : 2 * (2 * t / (1 + t ^ 2)) - t⁻¹ - 1 =
      (t - 1) * ((3 - t ^ 2) + 2 * (t - 1)) / (t * (1 + t ^ 2)) := by
    field_simp [ht_pos.ne']
    ring
  rw [halg]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden_pos.le

/-- `poincareArcQ k m` is continuous on $[\pi/2, 2\pi/3]$. -/
theorem continuousOn_poincareArcQ (k m : ℤ) :
    ContinuousOn (poincareArcQ k m) (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
  unfold poincareArcQ
  have hsin_ne : ∀ θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3), 2 * Real.sin (θ / 2) ≠ 0 := by
    intro θ hθ
    have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith [sqrt_two_div_two_le_sin_half_of_mem_Icc hθ]
  have hcot : ContinuousOn (fun θ : ℝ ↦ (Real.tan (θ / 2))⁻¹)
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
    continuousOn_tan_half.inv₀ fun θ hθ ↦ by linarith [one_le_tan_half_of_mem_Icc hθ]
  have hnum : ContinuousOn
      (fun θ : ℝ ↦ (-1 : ℝ) ^ (k / 2) *
        Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - (Real.tan (θ / 2))⁻¹)))
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).sub hcot)))
  have hden : ContinuousOn (fun θ : ℝ ↦ (2 * Real.sin (θ / 2)) ^ k)
      (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
    ContinuousOn.zpow₀ (Continuous.continuousOn (by fun_prop)) k fun θ hθ ↦ Or.inl (hsin_ne θ hθ)
  exact hnum.div hden fun θ hθ ↦ zpow_ne_zero k (hsin_ne θ hθ)

/-- Uniform bound $|Q_{k,m}(\theta)| \le e^{m\pi} / 2^{k/2}$ (with integer exponent `k / 2`) on
$[\pi/2, 2\pi/3]$ for even $k \ge 0$ and $m \le 0$. -/
theorem abs_poincareArcQ_le_zpow {k m : ℤ} (heven : Even k) (hk : 0 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |poincareArcQ k m θ| ≤ Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) := by
  rw [poincareArcQ_def, abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - (Real.tan (θ / 2))⁻¹)) ≤
      Real.exp ((m : ℝ) * Real.pi) := by
    apply Real.exp_le_exp.mpr
    have hge : 1 ≤ 2 * Real.sin θ - (Real.tan (θ / 2))⁻¹ :=
      one_le_two_sin_sub_inv_tan_half hθ
    have hm' : (m : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm) Real.pi_pos.le
    nlinarith
  have hsin_ge : Real.sqrt 2 ≤ 2 * Real.sin (θ / 2) := by
    linarith [sqrt_two_div_two_le_sin_half_of_mem_Icc hθ]
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin_pos : 0 < 2 * Real.sin (θ / 2) := lt_of_lt_of_le hrt_pos hsin_ge
  rw [abs_of_pos (zpow_pos hsin_pos k)]
  obtain ⟨r, rfl⟩ := heven
  have hr_nonneg : 0 ≤ r := by omega
  lift r to ℕ using hr_nonneg
  have hdiv : (r + r : ℤ) / 2 = (r : ℤ) := by omega
  rw [hdiv]
  have hk_eq : (r + r : ℤ) = ((2 * r : ℕ) : ℤ) := by omega
  rw [hk_eq, zpow_natCast, zpow_natCast]
  have hpow_ge : (2 : ℝ) ^ r ≤ (2 * Real.sin (θ / 2)) ^ (2 * r) := by
    calc (2 : ℝ) ^ r = ((Real.sqrt 2) ^ 2) ^ r := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 2) ^ (2 * r) := (pow_mul (Real.sqrt 2) 2 r).symm
      _ ≤ (2 * Real.sin (θ / 2)) ^ (2 * r) := pow_le_pow_left₀ hrt_pos.le hsin_ge (2 * r)
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  calc Real.exp ((m : ℝ) * Real.pi * (2 * Real.sin θ - (Real.tan (θ / 2))⁻¹)) /
        (2 * Real.sin (θ / 2)) ^ (2 * r)
      ≤ Real.exp ((m : ℝ) * Real.pi) / (2 * Real.sin (θ / 2)) ^ (2 * r) :=
        div_le_div_of_nonneg_right hexp_le (pow_pos hsin_pos (2 * r)).le
    _ ≤ Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ r :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le htwo_pos hpow_ge

/-- Uniform bound $|Q_{k,m}(\theta)| \le e^{m\pi} / 2^{k/2}$ (with real exponent `(k : ℝ) / 2`) on
$[\pi/2, 2\pi/3]$ for even $k \ge 0$ and $m \le 0$. -/
theorem abs_poincareArcQ_le {k m : ℤ} (heven : Even k) (hk : 0 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |poincareArcQ k m θ| ≤ Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hz := abs_poincareArcQ_le_zpow heven hk hm hθ
  have hcast : ((k : ℝ) / 2) = ((k / 2 : ℤ) : ℝ) := by
    rcases heven with ⟨r, rfl⟩
    have hdiv : (r + r) / 2 = r := by omega
    rw [hdiv]
    push_cast
    ring
  rwa [hcast, Real.rpow_intCast]

/-! ### 3. Baseline zeros $\alpha_{k,m}^{(i)}$ and alternating sign points $\beta_{k,m}^{(j)}$ -/

/-- Target phase value $\frac{k\pi}{4} + \frac{r_k \pi}{4} + \frac{\pi}{2} + (i - 1)\pi$ for the
$i$-th baseline zero $\alpha_{k,m}^{(i)}$ of $\cos b_{k,m}(\theta)$ in $(\pi/2, 2\pi/3)$. -/
noncomputable def poincareBaselineTarget (k i : ℤ) : ℝ :=
  (k : ℝ) * Real.pi / 4 + (weightModFour k : ℝ) * Real.pi / 4 + Real.pi / 2 +
    ((i - 1 : ℤ) : ℝ) * Real.pi

theorem poincareBaselineTarget_def (k i : ℤ) :
    poincareBaselineTarget k i =
      (k : ℝ) * Real.pi / 4 + (weightModFour k : ℝ) * Real.pi / 4 + Real.pi / 2 +
        ((i - 1 : ℤ) : ℝ) * Real.pi := by
  rfl

/-- For even $k$, `poincareBaselineTarget k i` is the half-integer multiple of $\pi$ given by
$((k + r_k)/4 + i - 1)\pi + \pi/2$. -/
theorem poincareBaselineTarget_eq_add_pi_div_two {k : ℤ} (heven : Even k) (i : ℤ) :
    poincareBaselineTarget k i =
      (((k + weightModFour k) / 4 + i - 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
  obtain ⟨q, hq⟩ := even_add_weightModFour heven
  have hdiv : (k + weightModFour k) / 4 = q := by omega
  have hqR : (k : ℝ) + (weightModFour k : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hq
  rw [poincareBaselineTarget_def, hdiv]
  push_cast
  nlinarith [Real.pi_pos]

/-- For even $k$, the cosine of `poincareBaselineTarget k i` vanishes for all $i \in \mathbb{Z}$. -/
@[simp]
theorem cos_poincareBaselineTarget {k : ℤ} (heven : Even k) (i : ℤ) :
    Real.cos (poincareBaselineTarget k i) = 0 := by
  rw [poincareBaselineTarget_eq_add_pi_div_two heven, Real.cos_add_pi_div_two,
    Real.sin_int_mul_pi, neg_zero]

/-- `poincareBaselineTarget k` is strictly increasing in the index $i$. -/
theorem poincareBaselineTarget_strictMono (k : ℤ) :
    StrictMono (poincareBaselineTarget k) := by
  intro i j hij
  rw [poincareBaselineTarget_def, poincareBaselineTarget_def]
  have hij' : ((i - 1 : ℤ) : ℝ) < ((j - 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.sub_lt_sub_right hij 1
  nlinarith [Real.pi_pos]

/-- Difference between two target phase values: $(i - j)\pi$. -/
@[simp]
theorem poincareBaselineTarget_sub (k i j : ℤ) :
    poincareBaselineTarget k i - poincareBaselineTarget k j = ((i - j : ℤ) : ℝ) * Real.pi := by
  rw [poincareBaselineTarget_def, poincareBaselineTarget_def]
  push_cast
  ring

/-- Lower endpoint phase gap: for $i \ge 1$,
$b_{k,m}(\pi/2) + \pi/2 \le \mathrm{poincareBaselineTarget}(k, i)$. -/
theorem poincarePhase_pi_div_two_add_pi_div_two_le_poincareBaselineTarget
    {k m i : ℤ} (hi : 1 ≤ i) :
    poincarePhase k m (Real.pi / 2) + Real.pi / 2 ≤ poincareBaselineTarget k i := by
  rw [poincarePhase_pi_div_two, poincareBaselineTarget_def]
  have hw : (0 : ℝ) ≤ (weightModFour k : ℝ) := by exact_mod_cast weightModFour_nonneg k
  have hi' : (0 : ℝ) ≤ ((i - 1 : ℤ) : ℝ) := by
    have h0 : 0 ≤ i - 1 := by omega
    exact_mod_cast h0
  nlinarith [Real.pi_pos]

/-- For $i \ge 1$, $b_{k,m}(\pi/2) < \mathrm{poincareBaselineTarget}(k, i)$. -/
theorem poincarePhase_pi_div_two_lt_poincareBaselineTarget
    {k m i : ℤ} (hi : 1 ≤ i) :
    poincarePhase k m (Real.pi / 2) < poincareBaselineTarget k i := by
  have hle := poincarePhase_pi_div_two_add_pi_div_two_le_poincareBaselineTarget
    (k := k) (m := m) hi
  linarith [Real.pi_pos]

/-- Upper endpoint phase gap: for even $k$ and $i \le m(k) - m$,
$\mathrm{poincareBaselineTarget}(k, i) + \pi/2 \le b_{k,m}(2\pi/3)$. -/
theorem poincareBaselineTarget_add_pi_div_two_le_poincarePhase_two_pi_div_three
    {k m i : ℤ} (heven : Even k) (hi : i ≤ rankinQuotient k - m) :
    poincareBaselineTarget k i + Real.pi / 2 ≤ poincarePhase k m (2 * Real.pi / 3) := by
  rw [poincareBaselineTarget_def, poincarePhase_two_pi_div_three]
  have hdecomp : (12 : ℝ) * (rankinQuotient k : ℝ) + (rankinRemainder k : ℝ) = (k : ℝ) := by
    exact_mod_cast twelve_mul_rankinQuotient_add_rankinRemainder k
  have hrem_mem := rankinRemainder_sub_three_mul_weightModFour_mem heven
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem_mem
  have hrem_nonneg : (0 : ℝ) ≤ (rankinRemainder k : ℝ) - 3 * (weightModFour k : ℝ) := by
    have h0 : 0 ≤ rankinRemainder k - 3 * weightModFour k := by omega
    exact_mod_cast h0
  have hi' : ((i - 1 : ℤ) : ℝ) ≤ (rankinQuotient k : ℝ) - (m : ℝ) - 1 := by
    have h0 : i - 1 ≤ rankinQuotient k - m - 1 := by omega
    exact_mod_cast h0
  nlinarith [Real.pi_pos]

/-- For even $k$ and $i \le m(k) - m$,
$\mathrm{poincareBaselineTarget}(k, i) < b_{k,m}(2\pi/3)$. -/
theorem poincareBaselineTarget_lt_poincarePhase_two_pi_div_three
    {k m i : ℤ} (heven : Even k) (hi : i ≤ rankinQuotient k - m) :
    poincareBaselineTarget k i < poincarePhase k m (2 * Real.pi / 3) := by
  have hle := poincareBaselineTarget_add_pi_div_two_le_poincarePhase_two_pi_div_three heven hi
  linarith [Real.pi_pos]

/-- The $i$-th baseline zero $\alpha_{k,m}^{(i)} \in (\pi/2, 2\pi/3)$ solving
$b_{k,m}(\theta) = \mathrm{poincareBaselineTarget}(k, i)$ whenever the target lies strictly between
$b_{k,m}(\pi/2)$ and $b_{k,m}(2\pi/3)$, and $0$ outside that range. -/
noncomputable def poincareBaselineZero (k m i : ℤ) : ℝ :=
  if h : poincarePhase k m (Real.pi / 2) < poincareBaselineTarget k i ∧
      poincareBaselineTarget k i < poincarePhase k m (2 * Real.pi / 3) then
    Classical.choose (intermediate_value_Ioo (by linarith [Real.pi_pos])
      (continuous_poincarePhase k m).continuousOn h)
  else 0

theorem poincareBaselineZero_def (k m i : ℤ) :
    poincareBaselineZero k m i =
      if h : poincarePhase k m (Real.pi / 2) < poincareBaselineTarget k i ∧
          poincareBaselineTarget k i < poincarePhase k m (2 * Real.pi / 3) then
        Classical.choose (intermediate_value_Ioo (by linarith [Real.pi_pos])
          (continuous_poincarePhase k m).continuousOn h)
      else 0 := by
  rfl

private lemma poincareBaselineZero_spec_of_lt {k m i : ℤ}
    (h : poincarePhase k m (Real.pi / 2) < poincareBaselineTarget k i ∧
      poincareBaselineTarget k i < poincarePhase k m (2 * Real.pi / 3)) :
    poincareBaselineZero k m i ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) ∧
      poincarePhase k m (poincareBaselineZero k m i) = poincareBaselineTarget k i := by
  simp only [poincareBaselineZero_def, h]
  exact Classical.choose_spec (intermediate_value_Ioo (by linarith [Real.pi_pos])
    (continuous_poincarePhase k m).continuousOn h)

/-- For even $k$ and $1 \le i \le m(k) - m$, `poincareBaselineZero k m i` lies strictly inside
$(\pi/2, 2\pi/3)$. -/
theorem poincareBaselineZero_mem_Ioo {k m i : ℤ} (heven : Even k)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareBaselineZero k m i ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) :=
  (poincareBaselineZero_spec_of_lt
    ⟨poincarePhase_pi_div_two_lt_poincareBaselineTarget hi₁,
      poincareBaselineTarget_lt_poincarePhase_two_pi_div_three heven hi₂⟩).1

/-- For even $k$ and $1 \le i \le m(k) - m$, `poincareBaselineZero k m i` belongs to
$[\pi/2, 2\pi/3]$. -/
theorem poincareBaselineZero_mem_Icc {k m i : ℤ} (heven : Even k)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareBaselineZero k m i ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
  Set.Ioo_subset_Icc_self (poincareBaselineZero_mem_Ioo heven hi₁ hi₂)

@[simp, grind =]
theorem poincarePhase_poincareBaselineZero {k m i : ℤ} (heven : Even k)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincarePhase k m (poincareBaselineZero k m i) = poincareBaselineTarget k i :=
  (poincareBaselineZero_spec_of_lt
    ⟨poincarePhase_pi_div_two_lt_poincareBaselineTarget hi₁,
      poincareBaselineTarget_lt_poincarePhase_two_pi_div_three heven hi₂⟩).2

/-- `poincareBaselineZero k m i` is a zero of $\theta \mapsto \cos b_{k,m}(\theta)$. -/
theorem cos_poincarePhase_poincareBaselineZero {k m i : ℤ} (heven : Even k)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    Real.cos (poincarePhase k m (poincareBaselineZero k m i)) = 0 := by
  rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂, cos_poincareBaselineTarget heven]

/-- Uniqueness of `poincareBaselineZero k m i` in $[\pi/2, 2\pi/3]$ from its phase value. -/
theorem eq_poincareBaselineZero_of_poincarePhase_eq {k m i : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m ≤ 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3))
    (hphase : poincarePhase k m θ = poincareBaselineTarget k i) :
    θ = poincareBaselineZero k m i := by
  refine (strictMonoOn_poincarePhase hk hm).injOn hθ
    (poincareBaselineZero_mem_Icc heven hi₁ hi₂) ?_
  rw [hphase, poincarePhase_poincareBaselineZero heven hi₁ hi₂]

/-- Strict monotonicity $\alpha_{k,m}^{(i)} < \alpha_{k,m}^{(j)}$ for $1 \le i < j \le m(k) - m$. -/
theorem poincareBaselineZero_strictMono {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0)
    {i j : ℤ} (hi : 1 ≤ i) (hj : j ≤ rankinQuotient k - m) (hij : i < j) :
    poincareBaselineZero k m i < poincareBaselineZero k m j := by
  have hi_mem := poincareBaselineZero_mem_Icc (m := m) heven hi (by omega)
  have hj_mem := poincareBaselineZero_mem_Icc (m := m) heven (by omega) hj
  by_contra! hle
  have hphase_le : poincarePhase k m (poincareBaselineZero k m j) ≤
      poincarePhase k m (poincareBaselineZero k m i) :=
    (strictMonoOn_poincarePhase hk hm).monotoneOn hj_mem hi_mem hle
  rw [poincarePhase_poincareBaselineZero heven (by omega) hj,
    poincarePhase_poincareBaselineZero heven hi (by omega)] at hphase_le
  exact not_lt_of_ge hphase_le (poincareBaselineTarget_strictMono k hij)

/-- Monotonicity $\alpha_{k,m}^{(i)} \le \alpha_{k,m}^{(j)}$ for $1 \le i \le j \le m(k) - m$. -/
theorem poincareBaselineZero_mono {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0)
    {i j : ℤ} (hi : 1 ≤ i) (hj : j ≤ rankinQuotient k - m) (hij : i ≤ j) :
    poincareBaselineZero k m i ≤ poincareBaselineZero k m j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (poincareBaselineZero_strictMono heven hk hm hi hj hlt).le

private lemma sub_four_mul_pi_pos {k m : ℤ} (hk : 0 < k) (hm : m ≤ 0) :
    0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
  have hk' : (0 : ℝ) < k := Int.cast_pos.mpr hk
  have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
  nlinarith [Real.pi_pos]

/-- Lower bound $\frac{2\pi}{k - 4m\pi} \le \alpha_{k,m}^{(i+1)} - \alpha_{k,m}^{(i)}$ on the
spacing between consecutive baseline zeros for $k > 0$ and $m \le 0$. -/
theorem two_pi_div_le_poincareBaselineZero_sub {k m i : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m ≤ 0) (hi₁ : 1 ≤ i) (hi₂ : i + 1 ≤ rankinQuotient k - m) :
    2 * Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ≤
      poincareBaselineZero k m (i + 1) - poincareBaselineZero k m i := by
  have hle : poincareBaselineZero k m i ≤ poincareBaselineZero k m (i + 1) :=
    poincareBaselineZero_mono heven hk hm hi₁ hi₂ (by omega)
  have hmvt := poincarePhase_sub_le (k := k) hm hle
  rw [poincarePhase_poincareBaselineZero heven (by omega) hi₂,
    poincarePhase_poincareBaselineZero heven hi₁ (by omega),
    poincareBaselineTarget_sub] at hmvt
  have hsub : ((i + 1 - i : ℤ) : ℝ) * Real.pi = Real.pi := by norm_num
  rw [hsub] at hmvt
  rw [div_le_iff₀ (sub_four_mul_pi_pos hk hm)]
  linarith

/-- Strict lower bound $\frac{2\pi}{k - 4m\pi} < \alpha_{k,m}^{(i+1)} - \alpha_{k,m}^{(i)}$ for
$k > 0$ and $m < 0$. -/
theorem two_pi_div_lt_poincareBaselineZero_sub {k m i : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m < 0) (hi₁ : 1 ≤ i) (hi₂ : i + 1 ≤ rankinQuotient k - m) :
    2 * Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m (i + 1) - poincareBaselineZero k m i := by
  have hlt : poincareBaselineZero k m i < poincareBaselineZero k m (i + 1) :=
    poincareBaselineZero_strictMono heven hk hm.le hi₁ hi₂ (by omega)
  have hmvt := poincarePhase_sub_lt (k := k) hm
    (poincareBaselineZero_mem_Icc heven hi₁ (by omega))
    (poincareBaselineZero_mem_Icc heven (by omega) hi₂) hlt
  rw [poincarePhase_poincareBaselineZero heven (by omega) hi₂,
    poincarePhase_poincareBaselineZero heven hi₁ (by omega),
    poincareBaselineTarget_sub] at hmvt
  have hsub : ((i + 1 - i : ℤ) : ℝ) * Real.pi = Real.pi := by norm_num
  rw [hsub] at hmvt
  rw [div_lt_iff₀ (sub_four_mul_pi_pos hk hm.le)]
  linarith

/-- Lower bound $\frac{\pi}{k - 4m\pi} < \alpha_{k,m}^{(1)} - \frac{\pi}{2}$ on the distance from
the first baseline zero to $\pi/2$ when $k > 0$ and $m < 0$. -/
theorem pi_div_lt_poincareBaselineZero_one_sub_pi_div_two {k m : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m < 0) (hN : 1 ≤ rankinQuotient k - m) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      poincareBaselineZero k m 1 - Real.pi / 2 := by
  have hmem := poincareBaselineZero_mem_Ioo heven le_rfl hN
  have hleft : (Real.pi / 2 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hmvt := poincarePhase_sub_lt (k := k) hm hleft (Set.Ioo_subset_Icc_self hmem) hmem.1
  rw [poincarePhase_poincareBaselineZero heven le_rfl hN] at hmvt
  have hgap := poincarePhase_pi_div_two_add_pi_div_two_le_poincareBaselineTarget
    (k := k) (m := m) (i := 1) le_rfl
  rw [div_lt_iff₀ (sub_four_mul_pi_pos hk hm.le)]
  linarith

/-- Lower bound $\frac{\pi}{k - 4m\pi} < \frac{2\pi}{3} - \alpha_{k,m}^{(m(k)-m)}$ on the distance
from the $(m(k) - m)$-th baseline zero to $2\pi/3$ when $k > 0$ and $m < 0$. -/
theorem pi_div_lt_two_pi_div_three_sub_poincareBaselineZero {k m : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m < 0) (hN : 1 ≤ rankinQuotient k - m) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) <
      2 * Real.pi / 3 - poincareBaselineZero k m (rankinQuotient k - m) := by
  have hmem := poincareBaselineZero_mem_Ioo heven hN le_rfl
  have hright : (2 * Real.pi / 3 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hmvt := poincarePhase_sub_lt (k := k) hm (Set.Ioo_subset_Icc_self hmem) hright hmem.2
  rw [poincarePhase_poincareBaselineZero heven hN le_rfl] at hmvt
  have hgap := poincareBaselineTarget_add_pi_div_two_le_poincarePhase_two_pi_div_three
    (k := k) (m := m) heven (le_rfl : rankinQuotient k - m ≤ rankinQuotient k - m)
  rw [div_lt_iff₀ (sub_four_mul_pi_pos hk hm.le)]
  linarith

/-- Initial-segment characterization of `poincareBaselineZero`: for even $k > 0$ and $m \le 0$,
every zero $\theta \in (\pi/2, 2\pi/3)$ of $\theta \mapsto \cos b_{k,m}(\theta)$ satisfying
$\theta \le \alpha_{k,m}^{(m(k)-m)}$ equals $\alpha_{k,m}^{(i)}$ for a unique
$i \in [1, m(k) - m] \cap \mathbb{Z}$. -/
theorem existsUnique_poincareBaselineZero_of_cos_poincarePhase_eq_zero
    {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3))
    (hcos : Real.cos (poincarePhase k m θ) = 0)
    (hle : θ ≤ poincareBaselineZero k m (rankinQuotient k - m)) :
    ∃! i : ℤ, i ∈ Set.Icc 1 (rankinQuotient k - m) ∧ θ = poincareBaselineZero k m i := by
  by_cases hN : 1 ≤ rankinQuotient k - m
  · obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hcos
    have hphase_eq : poincarePhase k m θ = (n : ℝ) * Real.pi + Real.pi / 2 := by
      linarith
    obtain ⟨M, hM⟩ := even_add_weightModFour heven
    have hM_div : (k + weightModFour k) / 4 = M := by omega
    have hleft : (Real.pi / 2 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hθ_Icc : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) := Set.Ioo_subset_Icc_self hθ
    have hlt_low : poincarePhase k m (Real.pi / 2) < poincarePhase k m θ :=
      strictMonoOn_poincarePhase hk hm hleft hθ_Icc hθ.1
    have hle_high : poincarePhase k m θ ≤
        poincarePhase k m (poincareBaselineZero k m (rankinQuotient k - m)) :=
      (strictMonoOn_poincarePhase hk hm).monotoneOn hθ_Icc
        (poincareBaselineZero_mem_Icc heven hN le_rfl) hle
    rw [poincarePhase_pi_div_two, hphase_eq] at hlt_low
    rw [poincarePhase_poincareBaselineZero heven hN le_rfl,
      poincareBaselineTarget_eq_add_pi_div_two heven, hM_div, hphase_eq] at hle_high
    have hw_le : (weightModFour k : ℝ) ≤ 2 := by exact_mod_cast weightModFour_le_two heven
    have hM_eq : (k : ℝ) + (weightModFour k : ℝ) = 4 * (M : ℝ) := by exact_mod_cast hM
    have hM_le_n : M ≤ n := by
      have hreal : (M : ℝ) - 1 < (n : ℝ) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      have hint : M - 1 < n := by exact_mod_cast hreal
      omega
    have hn_le : n ≤ M + (rankinQuotient k - m) - 1 := by
      have hreal : (n : ℝ) ≤ ((M + (rankinQuotient k - m) - 1 : ℤ) : ℝ) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      exact_mod_cast hreal
    refine ⟨n - M + 1, ?_, ?_⟩
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      apply eq_poincareBaselineZero_of_poincarePhase_eq heven hk hm (by omega) (by omega) hθ_Icc
      rw [poincareBaselineTarget_eq_add_pi_div_two heven, hM_div, hphase_eq]
      have hidx : M + (n - M + 1) - 1 = n := by omega
      rw [hidx]
    · rintro j ⟨⟨hj₁, hj₂⟩, rfl⟩
      have htarget_eq : poincareBaselineTarget k j = poincareBaselineTarget k (n - M + 1) := by
        rw [← poincarePhase_poincareBaselineZero heven hj₁ hj₂, hphase_eq,
          poincareBaselineTarget_eq_add_pi_div_two heven, hM_div]
        have hidx : M + (n - M + 1) - 1 = n := by omega
        rw [hidx]
      exact (poincareBaselineTarget_strictMono k).injective htarget_eq
  · exfalso
    have hnot : ¬ (poincarePhase k m (Real.pi / 2) <
        poincareBaselineTarget k (rankinQuotient k - m) ∧
        poincareBaselineTarget k (rankinQuotient k - m) <
          poincarePhase k m (2 * Real.pi / 3)) := by
      rintro ⟨hlt, _⟩
      rw [poincarePhase_pi_div_two, poincareBaselineTarget_def] at hlt
      have hw_le : (weightModFour k : ℝ) ≤ 2 := by exact_mod_cast weightModFour_le_two heven
      have hN_le : ((rankinQuotient k - m - 1 : ℤ) : ℝ) ≤ -1 := by
        have h0 : rankinQuotient k - m - 1 ≤ -1 := by omega
        exact_mod_cast h0
      nlinarith [Real.pi_pos]
    simp only [poincareBaselineZero_def, hnot, ↓reduceDIte] at hle
    linarith [hθ.1, Real.pi_pos]

/-- Full Dichotomy for zeros of $\cos b_{k,m}(\theta)$ on $(\pi/2, 2\pi/3)$: every zero in
$(\pi/2, 2\pi/3)$ either is one of $\alpha_{k,m}^{(1)}, \dots, \alpha_{k,m}^{(m(k)-m)}$ (uniquely)
or lies strictly above all of them. -/
theorem existsUnique_poincareBaselineZero_or_gt_of_cos_poincarePhase_eq_zero
    {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3))
    (hcos : Real.cos (poincarePhase k m θ) = 0) :
    (∃! i : ℤ, i ∈ Set.Icc 1 (rankinQuotient k - m) ∧ θ = poincareBaselineZero k m i) ∨
      ∀ i ∈ Set.Icc 1 (rankinQuotient k - m), poincareBaselineZero k m i < θ := by
  by_cases hle : θ ≤ poincareBaselineZero k m (rankinQuotient k - m)
  · exact Or.inl
      (existsUnique_poincareBaselineZero_of_cos_poincarePhase_eq_zero heven hk hm hθ hcos hle)
  · push Not at hle
    refine Or.inr fun i hi ↦ ?_
    exact lt_of_le_of_lt (poincareBaselineZero_mono heven hk hm hi.1 le_rfl hi.2) hle

private lemma poincareSignTarget_mem_Icc_phase {k m j : ℤ} (heven : Even k)
    (hj₁ : 0 ≤ j) (hj₂ : j ≤ rankinQuotient k - m) :
    poincarePhase k m (Real.pi / 2) ≤ (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ∧
      (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ≤
        poincarePhase k m (2 * Real.pi / 3) := by
  obtain ⟨M, hM⟩ := even_add_weightModFour heven
  have hM_div : (k + weightModFour k) / 4 = M := by omega
  constructor
  · rw [poincarePhase_pi_div_two, hM_div]
    have hM_eq : (k : ℝ) + (weightModFour k : ℝ) = 4 * (M : ℝ) := by exact_mod_cast hM
    have hw : (0 : ℝ) ≤ (weightModFour k : ℝ) := by exact_mod_cast weightModFour_nonneg k
    have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj₁
    push_cast
    nlinarith [Real.pi_pos]
  · have htarget : (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi =
        poincareBaselineTarget k j + Real.pi / 2 := by
      rw [poincareBaselineTarget_eq_add_pi_div_two heven]
      push_cast
      ring
    rw [htarget]
    exact poincareBaselineTarget_add_pi_div_two_le_poincarePhase_two_pi_div_three heven hj₂

/-- The $j$-th alternating sign point $\beta_{k,m}^{(j)} \in [\pi/2, 2\pi/3]$ solving
$b_{k,m}(\theta) = ((k + r_k)/4 + j)\pi$ for $0 \le j \le m(k) - m$, and $0$ outside the feasible
phase interval. -/
noncomputable def poincareSignPoint (k m j : ℤ) : ℝ :=
  if h : poincarePhase k m (Real.pi / 2) ≤ (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ∧
      (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ≤
        poincarePhase k m (2 * Real.pi / 3) then
    Classical.choose (intermediate_value_Icc (by linarith [Real.pi_pos])
      (continuous_poincarePhase k m).continuousOn h)
  else 0

theorem poincareSignPoint_def (k m j : ℤ) :
    poincareSignPoint k m j =
      if h : poincarePhase k m (Real.pi / 2) ≤
          (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ∧
          (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ≤
            poincarePhase k m (2 * Real.pi / 3) then
        Classical.choose (intermediate_value_Icc (by linarith [Real.pi_pos])
          (continuous_poincarePhase k m).continuousOn h)
      else 0 := by
  rfl

private lemma poincareSignPoint_spec_of_mem {k m j : ℤ}
    (h : poincarePhase k m (Real.pi / 2) ≤ (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ∧
      (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi ≤
        poincarePhase k m (2 * Real.pi / 3)) :
    poincareSignPoint k m j ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) ∧
      poincarePhase k m (poincareSignPoint k m j) =
        (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi := by
  simp only [poincareSignPoint_def, h]
  exact Classical.choose_spec (intermediate_value_Icc (by linarith [Real.pi_pos])
    (continuous_poincarePhase k m).continuousOn h)

/-- For even $k$ and $0 \le j \le m(k) - m$, `poincareSignPoint k m j` belongs to
$[\pi/2, 2\pi/3]$. -/
theorem poincareSignPoint_mem_Icc {k m j : ℤ} (heven : Even k)
    (hj₁ : 0 ≤ j) (hj₂ : j ≤ rankinQuotient k - m) :
    poincareSignPoint k m j ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
  (poincareSignPoint_spec_of_mem (poincareSignTarget_mem_Icc_phase heven hj₁ hj₂)).1

@[simp, grind =]
theorem poincarePhase_poincareSignPoint {k m j : ℤ} (heven : Even k)
    (hj₁ : 0 ≤ j) (hj₂ : j ≤ rankinQuotient k - m) :
    poincarePhase k m (poincareSignPoint k m j) =
      (((k + weightModFour k) / 4 + j : ℤ) : ℝ) * Real.pi :=
  (poincareSignPoint_spec_of_mem (poincareSignTarget_mem_Icc_phase heven hj₁ hj₂)).2

/-- At `poincareSignPoint k m j`, $\cos b_{k,m}$ takes the exact alternating sign
$(-1)^{(k + r_k)/4 + j}$. -/
theorem cos_poincarePhase_poincareSignPoint {k m j : ℤ} (heven : Even k)
    (hj₁ : 0 ≤ j) (hj₂ : j ≤ rankinQuotient k - m) :
    Real.cos (poincarePhase k m (poincareSignPoint k m j)) =
      (-1 : ℝ) ^ ((k + weightModFour k) / 4 + j) := by
  rw [poincarePhase_poincareSignPoint heven hj₁ hj₂, Real.cos_int_mul_pi]

/-- Strict monotonicity $\beta_{k,m}^{(j_1)} < \beta_{k,m}^{(j_2)}$ for
$0 \le j_1 < j_2 \le m(k) - m$. -/
theorem poincareSignPoint_strictMono {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0)
    {j₁ j₂ : ℤ} (hj₁ : 0 ≤ j₁) (hj₂ : j₂ ≤ rankinQuotient k - m) (hjj : j₁ < j₂) :
    poincareSignPoint k m j₁ < poincareSignPoint k m j₂ := by
  have hm₁ := poincareSignPoint_mem_Icc (m := m) heven hj₁ (by omega)
  have hm₂ := poincareSignPoint_mem_Icc (m := m) heven (by omega) hj₂
  by_contra! hle
  have hphase_le : poincarePhase k m (poincareSignPoint k m j₂) ≤
      poincarePhase k m (poincareSignPoint k m j₁) :=
    (strictMonoOn_poincarePhase hk hm).monotoneOn hm₂ hm₁ hle
  rw [poincarePhase_poincareSignPoint heven (by omega) hj₂,
    poincarePhase_poincareSignPoint heven hj₁ (by omega)] at hphase_le
  have hlt : (((k + weightModFour k) / 4 + j₁ : ℤ) : ℝ) <
      (((k + weightModFour k) / 4 + j₂ : ℤ) : ℝ) := by
    have hltZ : (k + weightModFour k) / 4 + j₁ < (k + weightModFour k) / 4 + j₂ := by omega
    exact_mod_cast hltZ
  nlinarith [Real.pi_pos]

/-- Monotonicity $\beta_{k,m}^{(j_1)} \le \beta_{k,m}^{(j_2)}$ for
$0 \le j_1 \le j_2 \le m(k) - m$. -/
theorem poincareSignPoint_mono {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0)
    {j₁ j₂ : ℤ} (hj₁ : 0 ≤ j₁) (hj₂ : j₂ ≤ rankinQuotient k - m) (hjj : j₁ ≤ j₂) :
    poincareSignPoint k m j₁ ≤ poincareSignPoint k m j₂ := by
  rcases eq_or_lt_of_le hjj with rfl | hlt
  · exact le_rfl
  · exact (poincareSignPoint_strictMono heven hk hm hj₁ hj₂ hlt).le

/-- Lower interlacing bound $\beta_{k,m}^{(i-1)} < \alpha_{k,m}^{(i)}$ for
$1 \le i \le m(k) - m$. -/
theorem poincareSignPoint_lt_poincareBaselineZero {k m i : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m ≤ 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareSignPoint k m (i - 1) < poincareBaselineZero k m i := by
  have hs_mem := poincareSignPoint_mem_Icc (m := m) heven (j := i - 1) (by omega) (by omega)
  have hz_mem := poincareBaselineZero_mem_Icc heven hi₁ hi₂
  by_contra! hle
  have hphase_le : poincarePhase k m (poincareBaselineZero k m i) ≤
      poincarePhase k m (poincareSignPoint k m (i - 1)) :=
    (strictMonoOn_poincarePhase hk hm).monotoneOn hz_mem hs_mem hle
  rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂,
    poincarePhase_poincareSignPoint heven (by omega) (by omega),
    poincareBaselineTarget_eq_add_pi_div_two heven] at hphase_le
  have hidx : (k + weightModFour k) / 4 + (i - 1) = (k + weightModFour k) / 4 + i - 1 := by omega
  rw [hidx] at hphase_le
  linarith [Real.pi_pos]

/-- Upper interlacing bound $\alpha_{k,m}^{(i)} < \beta_{k,m}^{(i)}$ for
$1 \le i \le m(k) - m$. -/
theorem poincareBaselineZero_lt_poincareSignPoint {k m i : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m ≤ 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareBaselineZero k m i < poincareSignPoint k m i := by
  have hz_mem := poincareBaselineZero_mem_Icc heven hi₁ hi₂
  have hs_mem := poincareSignPoint_mem_Icc (m := m) heven (j := i) (by omega) hi₂
  by_contra! hle
  have hphase_le : poincarePhase k m (poincareSignPoint k m i) ≤
      poincarePhase k m (poincareBaselineZero k m i) :=
    (strictMonoOn_poincarePhase hk hm).monotoneOn hs_mem hz_mem hle
  rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂,
    poincarePhase_poincareSignPoint heven (by omega) hi₂,
    poincareBaselineTarget_eq_add_pi_div_two heven] at hphase_le
  push_cast at hphase_le
  linarith [Real.pi_pos]

/-- Each open sign-point interval $(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$ is contained in the
open arc interval $(\pi/2, 2\pi/3)$ for $1 \le i \le m(k) - m$. -/
theorem Ioo_poincareSignPoint_subset_Ioo {k m i : ℤ} (heven : Even k)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ⊆
      Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) := by
  intro θ hθ
  have hleft := poincareSignPoint_mem_Icc (m := m) heven (j := i - 1) (by omega) (by omega)
  have hright := poincareSignPoint_mem_Icc (m := m) heven (j := i) (by omega) hi₂
  exact ⟨lt_of_le_of_lt hleft.1 hθ.1, lt_of_lt_of_le hθ.2 hright.2⟩

/-- Pairwise disjointness of the open bracketing intervals
$(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$ for distinct indices $i \in [1, m(k) - m]$. -/
theorem disjoint_Ioo_poincareSignPoint {k m : ℤ} (heven : Even k) (hk : 0 < k) (hm : m ≤ 0)
    {i₁ i₂ : ℤ} (hi₁ : i₁ ∈ Set.Icc 1 (rankinQuotient k - m))
    (hi₂ : i₂ ∈ Set.Icc 1 (rankinQuotient k - m)) (hne : i₁ ≠ i₂) :
    Disjoint (Set.Ioo (poincareSignPoint k m (i₁ - 1)) (poincareSignPoint k m i₁))
      (Set.Ioo (poincareSignPoint k m (i₂ - 1)) (poincareSignPoint k m i₂)) := by
  rcases hi₁ with ⟨hi₁_lo, hi₁_hi⟩
  rcases hi₂ with ⟨hi₂_lo, hi₂_hi⟩
  rw [Set.disjoint_iff]
  rintro θ ⟨h₁, h₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : poincareSignPoint k m i₁ ≤ poincareSignPoint k m (i₂ - 1) :=
      poincareSignPoint_mono heven hk hm (by omega) (by omega) (by omega)
    linarith [h₁.2, h₂.1]
  · have hstep : poincareSignPoint k m i₂ ≤ poincareSignPoint k m (i₁ - 1) :=
      poincareSignPoint_mono heven hk hm (by omega) (by omega) (by omega)
    linarith [h₂.2, h₁.1]

/-- For $1 \le j < m(k) - m$, the interior sign point $\beta_{k,m}^{(j)}$ lies strictly inside
$(\pi/2, 2\pi/3)$. -/
theorem poincareSignPoint_mem_Ioo_of_lt {k m j : ℤ} (heven : Even k)
    (hk : 0 < k) (hm : m ≤ 0) (hj₁ : 1 ≤ j) (hj₂ : j < rankinQuotient k - m) :
    poincareSignPoint k m j ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) := by
  have hlow : Real.pi / 2 < poincareSignPoint k m j :=
    lt_trans (poincareBaselineZero_mem_Ioo heven hj₁ (by omega)).1
      (poincareBaselineZero_lt_poincareSignPoint heven hk hm hj₁ (by omega))
  have hhigh : poincareSignPoint k m j < 2 * Real.pi / 3 := by
    have hlt := poincareSignPoint_lt_poincareBaselineZero (k := k) (m := m) (i := j + 1)
      heven hk hm (by omega) (by omega)
    have hidx : j + 1 - 1 = j := by omega
    rw [hidx] at hlt
    exact lt_trans hlt (poincareBaselineZero_mem_Ioo heven (by omega) (by omega)).2
  exact ⟨hlow, hhigh⟩

end PaperLib.ModularForm
