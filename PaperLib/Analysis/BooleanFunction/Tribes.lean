module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Combinatorics.BooleanFunction.ApproximateDegree

/-!
# Ben-Or–Linial Tribes Function and Asymptotic Sharpness of KKL

This module formalizes the Ben-Or–Linial tribes Boolean function $\mathrm{Tribes}_w$ on the
$n_w = w\,2^w$-coordinate product index space
`BooleanFunction.TribesIdx` $= \mathrm{Fin}(2^w) \times \mathrm{Fin}\,w$, computes its exact
acceptance probability, expectation, variance, coordinate influences, and total influence via
multilinear $\{0, 1\}$ polynomial factorization across independent tribes, and establishes the
asymptotic $O((\log n_w) / n_w)$ maximal-influence upper bound demonstrating the sharpness of the
logarithmic factor in the Kahn–Kalai–Linial theorem.

## Main declarations

- `BooleanFunction.TribesIdx`, `BooleanFunction.card_tribesIdx`,
  `BooleanFunction.two_le_card_tribesIdx`: the product coordinate space
  $\mathrm{Fin}(2^w) \times \mathrm{Fin}\,w$ of cardinality $w\,2^w$ ($\ge 2$ for $w \ge 1$).
- `BooleanFunction.tribeAllTrue`, `BooleanFunction.tribesBool`, `BooleanFunction.tribesFun`,
  `BooleanFunction.isBoolValued_tribesFun`, `BooleanFunction.tribesFun_eq_prod_toReal`:
  unanimity indicators on individual tribes, disjunctive Boolean tribes predicate, $\pm 1$
  tribes function, Boolean-valuedness, and exact multilinear polynomial representation.
- `BooleanFunction.cubeExpect_prod_tribes`, `BooleanFunction.cubeExpect_tribesBool_false`,
  `BooleanFunction.cubeExpect_tribesFun`: product expectation across tribes and exact acceptance
  probability $(1 - 2^{-w})^{2^w}$ and uniform expectation $2(1 - 2^{-w})^{2^w} - 1$.
- `BooleanFunction.one_sub_two_inv_pow_lt_sq`, `BooleanFunction.prob_tribesFun_lt_succ`,
  `BooleanFunction.strictMono_prob_tribesFun`, `BooleanFunction.one_fourth_le_prob_tribesFun`,
  `BooleanFunction.prob_tribesFun_lt_one_half`, `BooleanFunction.prob_tribesFun_le_one_half`,
  `BooleanFunction.cubeVar_tribesFun`, `BooleanFunction.three_fourths_le_cubeVar_tribesFun`:
  strict monotonicity of $(1 - 2^{-w})^{2^w}$, the $[1/4, 1/2]$ acceptance-probability sandwich
  for $w \ge 1$, exact variance formula, and uniform variance lower bound $\mathrm{Var} \ge 3/4$.
- `BooleanFunction.tribesFun_ne_flipCoord_iff`, `BooleanFunction.coordInf_tribesFun_eq_inv_pow`,
  `BooleanFunction.coordInf_tribesFun`, `BooleanFunction.coordInf_tribesFun_pos`,
  `BooleanFunction.coordInf_tribesFun_le_two_mul_div_card`,
  `BooleanFunction.coordInf_tribesFun_le_log_div_card`, `BooleanFunction.totalInf_tribesFun`,
  `BooleanFunction.tribesFun_kkl_sharpness`: coordinate sensitivity characterization, exact
  coordinate influence $2^{1 - w}(1 - 2^{-w})^{2^w - 1}$, exact total influence
  $2 w (1 - 2^{-w})^{2^w - 1}$, and the $\frac{2}{\log 2}\frac{\log n_w}{n_w}$ upper bound.
- `BooleanFunction.dependsOnlyOn_tribesFun_iff`,
  `BooleanFunction.not_dependsOnlyOn_tribesFun_of_ne_univ`,
  `BooleanFunction.not_isSignedDictatorOrConst_tribesFun`,
  `BooleanFunction.not_hasFourierDegreeLE_one_tribesFun`: full junta support and separation from
  degree-one Boolean functions for $w \ge 1$.
-/

@[expose] public section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)

/-! ### Tribes Index Space, Unanimity Indicators, and Polynomial Representation -/

section BoolDefinitions

/-- Product coordinate index space $I_w := \mathrm{Fin}(2^w) \times \mathrm{Fin}\,w$ of the
width-$w$ Ben-Or–Linial tribes function, consisting of $2^w$ disjoint tribes of size $w$. -/
abbrev TribesIdx (w : ℕ) : Type := Fin (2 ^ w) × Fin w

/-- Cardinality of `BooleanFunction.TribesIdx` $w$ equals $w\,2^w$. -/
theorem card_tribesIdx (w : ℕ) : Fintype.card (TribesIdx w) = w * 2 ^ w := by
  simp [TribesIdx, Nat.mul_comm]

/-- For every integer $w \ge 1$, `BooleanFunction.TribesIdx` $w$ has at least $2$ coordinates. -/
theorem two_le_card_tribesIdx {w : ℕ} (hw : 1 ≤ w) : 2 ≤ Fintype.card (TribesIdx w) := by
  rw [card_tribesIdx]
  calc 2 = 1 * 2 ^ 1 := by norm_num
    _ ≤ w * 2 ^ w := Nat.mul_le_mul hw (Nat.pow_le_pow_right (by omega) hw)

/-- For $w \ge 1$, `BooleanFunction.TribesIdx` $w$ has positive cardinality. -/
lemma card_tribesIdx_pos {w : ℕ} (hw : 1 ≤ w) : 0 < Fintype.card (TribesIdx w) :=
  lt_of_lt_of_le zero_lt_two (two_le_card_tribesIdx hw)

/-- For $w \ge 1$, the number of tribes $2^w$ is at most `Fintype.card (TribesIdx w)`. -/
lemma two_pow_le_card_tribesIdx {w : ℕ} (hw : 1 ≤ w) : 2 ^ w ≤ Fintype.card (TribesIdx w) := by
  rw [card_tribesIdx]
  exact Nat.le_mul_of_pos_left (2 ^ w) hw

/-- For $w \ge 1$, `BooleanFunction.TribesIdx` $w$ is a nontrivial coordinate space. -/
lemma nontrivial_tribesIdx {w : ℕ} (hw : 1 ≤ w) : Nontrivial (TribesIdx w) :=
  Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two (two_le_card_tribesIdx hw))

/-- Unanimity indicator of tribe $r \in \mathrm{Fin}(2^w)$, returning `true` iff $x_{(r, c)}$ is
`true` for every member $c \in \mathrm{Fin}\,w$ of tribe $r$. -/
def tribeAllTrue (w : ℕ) (r : Fin (2 ^ w)) (x : TribesIdx w → Bool) : Bool :=
  decide (∀ c : Fin w, x (r, c) = true)

lemma tribeAllTrue_def (w : ℕ) (r : Fin (2 ^ w)) (x : TribesIdx w → Bool) :
    tribeAllTrue w r x = decide (∀ c : Fin w, x (r, c) = true) := rfl

@[simp, grind =] lemma tribeAllTrue_eq_true_iff {w : ℕ} {r : Fin (2 ^ w)} {x : TribesIdx w → Bool} :
    tribeAllTrue w r x = true ↔ ∀ c : Fin w, x (r, c) = true := decide_eq_true_iff

lemma tribeAllTrue_eq_false_iff {w : ℕ} {r : Fin (2 ^ w)} {x : TribesIdx w → Bool} :
    tribeAllTrue w r x = false ↔ ∃ c : Fin w, x (r, c) = false := by simp [tribeAllTrue_def]

/-- Boolean disjunction of tribe unanimity indicators across all $2^w$ tribes, returning `true` iff
at least one tribe $r \in \mathrm{Fin}(2^w)$ is unanimously `true`. -/
def tribesBool (w : ℕ) (x : TribesIdx w → Bool) : Bool :=
  decide (∃ r : Fin (2 ^ w), tribeAllTrue w r x = true)

lemma tribesBool_def (w : ℕ) (x : TribesIdx w → Bool) :
    tribesBool w x = decide (∃ r : Fin (2 ^ w), tribeAllTrue w r x = true) := rfl

lemma tribesBool_eq_true_iff_exists_tribeAllTrue {w : ℕ} {x : TribesIdx w → Bool} :
    tribesBool w x = true ↔ ∃ r : Fin (2 ^ w), tribeAllTrue w r x = true := decide_eq_true_iff

@[simp, grind =] lemma tribesBool_eq_true_iff {w : ℕ} {x : TribesIdx w → Bool} :
    tribesBool w x = true ↔ ∃ r : Fin (2 ^ w), ∀ c : Fin w, x (r, c) = true := by
  simp [tribesBool_def]

lemma tribesBool_eq_false_iff {w : ℕ} {x : TribesIdx w → Bool} :
    tribesBool w x = false ↔ ∀ r : Fin (2 ^ w), tribeAllTrue w r x = false := by
  rw [tribesBool_def, decide_eq_false_iff_not]; push Not; simp only [Bool.not_eq_true]

lemma tribesBool_eq_false_iff_forall_exists {w : ℕ} {x : TribesIdx w → Bool} :
    tribesBool w x = false ↔ ∀ r : Fin (2 ^ w), ∃ c : Fin w, x (r, c) = false := by
  simp_rw [tribesBool_eq_false_iff, tribeAllTrue_eq_false_iff]

end BoolDefinitions

noncomputable section

section RealDefinitions

/-- Real $\{0, 1\}$-encoding of `BooleanFunction.tribeAllTrue` as the monomial
$\prod_{c \in \mathrm{Fin}\,w} \rho(x_{(r, c)})$. -/
lemma toReal_tribeAllTrue (w : ℕ) (r : Fin (2 ^ w)) (x : TribesIdx w → Bool) :
    (tribeAllTrue w r x).toReal = ∏ c : Fin w, (x (r, c)).toReal := by
  cases h : tribeAllTrue w r x
  · obtain ⟨c, hc⟩ := tribeAllTrue_eq_false_iff.mp h
    rw [Bool.toReal_false, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
  · have hall := tribeAllTrue_eq_true_iff.mp h
    rw [Bool.toReal_true, eq_comm]
    exact Finset.prod_eq_one fun c _ ↦ by simp [hall c]

/-- Complemented real encoding $1 - \rho(\mathrm{Tribes}_w(x))$ of `BooleanFunction.tribesBool` as
the product $\prod_{r=1}^{2^w} (1 - \prod_{c=1}^w \rho(x_{(r, c)}))$. -/
lemma one_sub_toReal_tribesBool (w : ℕ) (x : TribesIdx w → Bool) :
    1 - (tribesBool w x).toReal =
      ∏ r : Fin (2 ^ w), (1 - ∏ c : Fin w, (x (r, c)).toReal) := by
  simp_rw [← toReal_tribeAllTrue]
  cases h : tribesBool w x
  · have hall := tribesBool_eq_false_iff.mp h
    rw [Bool.toReal_false, sub_zero, eq_comm]
    exact Finset.prod_eq_one fun r _ ↦ by simp [hall r]
  · obtain ⟨r, hr⟩ := tribesBool_eq_true_iff_exists_tribeAllTrue.mp h
    rw [Bool.toReal_true, sub_self, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- The $\pm 1$-valued Ben-Or–Linial tribes function
$\mathrm{Tribes}_w : \Omega_{I_w} \to \mathbb{R}$, evaluating to $-1$ if at least one tribe is
unanimously `true` and to $+1$ otherwise. -/
def tribesFun (w : ℕ) (x : TribesIdx w → Bool) : ℝ :=
  CommunicationComplexity.boolSign (tribesBool w x)

lemma tribesFun_def (w : ℕ) (x : TribesIdx w → Bool) :
    tribesFun w x = CommunicationComplexity.boolSign (tribesBool w x) := rfl

lemma tribesFun_eq_neg_one_iff_tribesBool {w : ℕ} {x : TribesIdx w → Bool} :
    tribesFun w x = -1 ↔ tribesBool w x = true := by
  rw [tribesFun_def]; cases tribesBool w x <;> norm_num

lemma tribesFun_eq_one_iff_tribesBool {w : ℕ} {x : TribesIdx w → Bool} :
    tribesFun w x = 1 ↔ tribesBool w x = false := by
  rw [tribesFun_def]; cases tribesBool w x <;> norm_num

lemma tribesFun_eq_neg_one_iff {w : ℕ} {x : TribesIdx w → Bool} :
    tribesFun w x = -1 ↔ ∃ r : Fin (2 ^ w), ∀ c : Fin w, x (r, c) = true :=
  tribesFun_eq_neg_one_iff_tribesBool.trans tribesBool_eq_true_iff

lemma tribesFun_eq_one_iff {w : ℕ} {x : TribesIdx w → Bool} :
    tribesFun w x = 1 ↔ ∀ r : Fin (2 ^ w), ∃ c : Fin w, x (r, c) = false :=
  tribesFun_eq_one_iff_tribesBool.trans tribesBool_eq_false_iff_forall_exists

/-- For every width $w \in \mathbb{N}$, `BooleanFunction.tribesFun` $w$ takes values in
$\{1, -1\}$. -/
theorem isBoolValued_tribesFun (w : ℕ) : IsBoolValued (tribesFun w) :=
  isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (tribesBool w x)

/-- Exact multilinear $\{0, 1\}$-polynomial representation
$\mathrm{Tribes}_w(x) = 2 \prod_{r=1}^{2^w} (1 - \prod_{c=1}^w x_{(r, c)}) - 1$. -/
theorem tribesFun_eq_prod_toReal (w : ℕ) (x : TribesIdx w → Bool) :
    tribesFun w x = 2 * (∏ r : Fin (2 ^ w), (1 - ∏ c : Fin w, (x (r, c)).toReal)) - 1 := by
  rw [tribesFun_def, boolSign_eq_one_sub_two_mul_toReal]
  linear_combination 2 * one_sub_toReal_tribesBool w x

/-- Equivalent complemented form
$\mathrm{Tribes}_w(x) = 1 - 2(1 - \prod_{r=1}^{2^w} (1 - \prod_{c=1}^w x_{(r, c)}))$. -/
lemma tribesFun_eq_one_sub_two_mul_sub_prod (w : ℕ) (x : TribesIdx w → Bool) :
    tribesFun w x = 1 - 2 * (1 - ∏ r : Fin (2 ^ w), (1 - ∏ c : Fin w, (x (r, c)).toReal)) := by
  rw [tribesFun_eq_prod_toReal]; ring

end RealDefinitions

/-! ### Exact Acceptance Probability, `[1/4, 1/2]` Sandwich, and Variance Lower Bound -/

section ProbabilityAndVariance

private lemma univ_boolCube_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (@Finset.univ (ι → Bool) instFintypeBoolCube) = (@Finset.univ (ι → Bool) Pi.instFintype) := by
  ext x; simp

/-- Product-expectation identity across the $2^w$ disjoint tribes of `BooleanFunction.TribesIdx`:
if a function on $\Omega_{I_w}$ factors as $\prod_{r} g_r(x_{(r, \cdot)})$, its uniform expectation
is the product of the single-tribe expectations $\prod_r \mathbb{E}[g_r]$. -/
theorem cubeExpect_prod_tribes (w : ℕ) (g : Fin (2 ^ w) → (Fin w → Bool) → ℝ) :
    cubeExpect (fun x : TribesIdx w → Bool ↦ ∏ r : Fin (2 ^ w), g r (fun c ↦ x (r, c))) =
      ∏ r : Fin (2 ^ w), cubeExpect (g r) := by
  have hsum : (@Finset.sum (TribesIdx w → Bool) ℝ _ (@Finset.univ _ Pi.instFintype)
      fun x ↦ ∏ r : Fin (2 ^ w), g r (fun c ↦ x (r, c))) =
      ∏ r : Fin (2 ^ w), @Finset.sum (Fin w → Bool) ℝ _ (@Finset.univ _ Pi.instFintype) (g r) := by
    have he := (Equiv.curry (Fin (2 ^ w)) (Fin w) Bool).symm.sum_comp
      (fun x : TribesIdx w → Bool ↦ ∏ r : Fin (2 ^ w), g r (fun c ↦ x (r, c)))
    exact he.symm.trans (Fintype.prod_sum g).symm
  have hpow : ((2 : ℝ) ^ Fintype.card (TribesIdx w)) =
      ∏ _ : Fin (2 ^ w), (2 : ℝ) ^ Fintype.card (Fin w) := by
    rw [card_tribesIdx, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
  rw [cubeExpect_def, univ_boolCube_eq_pi, hsum, hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [cubeExpect_def, univ_boolCube_eq_pi]

/-- Uniform expectation of the all-`true` conjunction $\prod_{c \in \mathrm{Fin}\,w} \rho(y_c)$ on a
single width-$w$ tribe equals $2^{-w}$. -/
lemma cubeExpect_prod_toReal_fin (w : ℕ) :
    cubeExpect (fun y : Fin w → Bool ↦ ∏ c : Fin w, (y c).toReal) = (2 : ℝ)⁻¹ ^ w := by
  have hsum : (@Finset.sum (Fin w → Bool) ℝ _ (@Finset.univ _ Pi.instFintype)
      fun y ↦ ∏ c : Fin w, (y c).toReal) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin w ↦ true)]
    · simp
    · intro y _ hy
      have hex : ∃ c : Fin w, y c = false := by
        by_contra! hall
        exact hy (funext fun c ↦ Bool.eq_true_of_not_eq_false (hall c))
      obtain ⟨c, hc⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
    · intro hmem
      exact absurd (@Finset.mem_univ (Fin w → Bool) Pi.instFintype _) hmem
  rw [cubeExpect_def, univ_boolCube_eq_pi, hsum, Fintype.card_fin, one_div, inv_pow]

/-- Uniform probability that a single width-$w$ tribe is not unanimously `true` equals
$1 - 2^{-w}$. -/
lemma cubeExpect_one_sub_prod_toReal_fin (w : ℕ) :
    cubeExpect (fun y : Fin w → Bool ↦ 1 - ∏ c : Fin w, (y c).toReal) = 1 - (2 : ℝ)⁻¹ ^ w := by
  rw [cubeExpect_sub, cubeExpect_const, cubeExpect_prod_toReal_fin]

/-- Exact acceptance probability
$\Pr_{x \in \Omega_{I_w}}[\mathrm{Tribes}_w(x) = +1] = (1 - 2^{-w})^{2^w}$. -/
theorem cubeExpect_tribesBool_false (w : ℕ) :
    cubeExpect (fun x : TribesIdx w → Bool ↦ if tribesFun w x = 1 then (1 : ℝ) else 0) =
      (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) := by
  have hpt : (fun x : TribesIdx w → Bool ↦ if tribesFun w x = 1 then (1 : ℝ) else 0) =
      fun x ↦ ∏ r : Fin (2 ^ w), (1 - ∏ c : Fin w, (x (r, c)).toReal) := by
    funext x
    rw [← one_sub_toReal_tribesBool]
    simp only [tribesFun_eq_one_iff_tribesBool]
    cases tribesBool w x <;> simp
  rw [hpt, cubeExpect_prod_tribes w (fun _ y ↦ 1 - ∏ c : Fin w, (y c).toReal)]
  simp [cubeExpect_one_sub_prod_toReal_fin]

/-- Exact uniform expectation
$\mathbb{E}_{x \in \Omega_{I_w}}[\mathrm{Tribes}_w(x)] = 2(1 - 2^{-w})^{2^w} - 1$. -/
theorem cubeExpect_tribesFun (w : ℕ) :
    cubeExpect (tribesFun w) = 2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) - 1 := by
  have hfn : tribesFun w =
      fun x : TribesIdx w → Bool ↦
        2 * (∏ r : Fin (2 ^ w), (1 - ∏ c : Fin w, (x (r, c)).toReal)) - 1 :=
    funext (tribesFun_eq_prod_toReal w)
  rw [hfn, cubeExpect_sub, cubeExpect_smul, cubeExpect_const,
    cubeExpect_prod_tribes w (fun _ y ↦ 1 - ∏ c : Fin w, (y c).toReal)]
  simp [cubeExpect_one_sub_prod_toReal_fin]

/-- Bernoulli-type strict quadratic step $1 - 2^{-w} < (1 - 2^{-(w + 1)})^2$ for every
$w \in \mathbb{N}$. -/
theorem one_sub_two_inv_pow_lt_sq (w : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ w < (1 - (2 : ℝ)⁻¹ ^ (w + 1)) ^ 2 := by
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ (w + 1)) ^ 2 := by positivity
  have hid : (1 - (2 : ℝ)⁻¹ ^ (w + 1)) ^ 2 - (1 - (2 : ℝ)⁻¹ ^ w) =
      ((2 : ℝ)⁻¹ ^ (w + 1)) ^ 2 := by
    rw [pow_succ]
    ring
  linarith

/-- One-step strict monotonicity
$(1 - 2^{-w})^{2^w} < (1 - 2^{-(w + 1)})^{2^{w + 1}}$ of the tribes acceptance probability. -/
theorem prob_tribesFun_lt_succ (w : ℕ) :
    (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) < (1 - (2 : ℝ)⁻¹ ^ (w + 1)) ^ (2 ^ (w + 1)) := by
  have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ w :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  have hlt := pow_lt_pow_left₀ (one_sub_two_inv_pow_lt_sq w) hnn (by positivity : 2 ^ w ≠ 0)
  rwa [← pow_mul, ← pow_succ'] at hlt

/-- The sequence $w \mapsto (1 - 2^{-w})^{2^w}$ is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_prob_tribesFun :
    StrictMono (fun w : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w)) :=
  strictMono_nat_of_lt_succ prob_tribesFun_lt_succ

/-- Lower bound $\frac{1}{4} \le (1 - 2^{-w})^{2^w}$ for every $w \ge 1$, attained at $w = 1$. -/
theorem one_fourth_le_prob_tribesFun {w : ℕ} (hw : 1 ≤ w) :
    (1 : ℝ) / 4 ≤ (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) := by
  have h1 : (1 - (2 : ℝ)⁻¹ ^ 1) ^ (2 ^ 1) = (1 : ℝ) / 4 := by norm_num
  exact h1 ▸ strictMono_prob_tribesFun.monotone hw

/-- Strict exponential upper bound $(1 - 2^{-w})^{2^w} < \frac{1}{2}$ for every $w \in \mathbb{N}$
via $1 - t \le e^{-t}$ and $e > 2$. -/
theorem prob_tribesFun_lt_one_half (w : ℕ) :
    (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) < 1 / 2 := by
  have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ w :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  have hexp : 1 - (2 : ℝ)⁻¹ ^ w ≤ Real.exp (-(2 : ℝ)⁻¹ ^ w) := by
    linarith [Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ w)]
  have hpow : (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ≤ Real.exp (-1) := by
    calc (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w)
        ≤ (Real.exp (-(2 : ℝ)⁻¹ ^ w)) ^ (2 ^ w) := pow_le_pow_left₀ hnn hexp (2 ^ w)
      _ = Real.exp (((2 ^ w : ℕ) : ℝ) * -(2 : ℝ)⁻¹ ^ w) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-1) := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat, mul_neg, ← mul_pow]
          norm_num
  have he2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two]
    exact he2
  exact hpow.trans_lt hexp_lt

/-- Upper bound $(1 - 2^{-w})^{2^w} \le \frac{1}{2}$ for every $w \ge 1$. -/
theorem prob_tribesFun_le_one_half {w : ℕ} (hw : 1 ≤ w) :
    (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ≤ 1 / 2 := by
  have hlo := one_fourth_le_prob_tribesFun hw
  have hlt := prob_tribesFun_lt_one_half w
  linarith

/-- Acceptance probability of `BooleanFunction.tribesFun` $w$ is at least $1/4$ for $w \ge 1$. -/
theorem one_fourth_le_cubeExpect_tribesBool_false {w : ℕ} (hw : 1 ≤ w) :
    (1 : ℝ) / 4 ≤
      cubeExpect (fun x : TribesIdx w → Bool ↦ if tribesFun w x = 1 then (1 : ℝ) else 0) := by
  rw [cubeExpect_tribesBool_false]
  exact one_fourth_le_prob_tribesFun hw

/-- Acceptance probability of `BooleanFunction.tribesFun` $w$ is at most $1/2$. -/
theorem cubeExpect_tribesBool_false_le_one_half (w : ℕ) :
    cubeExpect (fun x : TribesIdx w → Bool ↦ if tribesFun w x = 1 then (1 : ℝ) else 0) ≤ 1 / 2 := by
  rw [cubeExpect_tribesBool_false]
  exact (prob_tribesFun_lt_one_half w).le

/-- Exact variance formula
$\mathrm{Var}(\mathrm{Tribes}_w) = 4 p_w (1 - p_w)$ where $p_w = (1 - 2^{-w})^{2^w}$. -/
theorem cubeVar_tribesFun (w : ℕ) :
    cubeVar (tribesFun w) =
      4 * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) * (1 - (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w)) := by
  rw [(isBoolValued_tribesFun w).cubeVar_eq, cubeExpect_tribesFun]
  ring

/-- Uniform variance lower bound $\mathrm{Var}(\mathrm{Tribes}_w) \ge \frac{3}{4}$ for every
$w \ge 1$, witnessing that the Ben-Or–Linial tribes family is asymptotically non-degenerate. -/
theorem three_fourths_le_cubeVar_tribesFun {w : ℕ} (hw : 1 ≤ w) :
    (3 : ℝ) / 4 ≤ cubeVar (tribesFun w) := by
  rw [cubeVar_tribesFun]
  have hlo := one_fourth_le_prob_tribesFun hw
  have hhi := prob_tribesFun_le_one_half hw
  nlinarith

end ProbabilityAndVariance

/-! ### Coordinate Sensitivity, Exact Influences, and Asymptotic Sharpness of KKL -/

section InfluencesAndSharpness

/-- Flipping coordinate `rc` leaves the unanimity indicator of every other tribe $r' \ne rc_1$
unchanged. -/
lemma tribeAllTrue_flipCoord_of_ne {w : ℕ} {rc : TribesIdx w} {r' : Fin (2 ^ w)}
    (hr : r' ≠ rc.1) (x : TribesIdx w → Bool) :
    tribeAllTrue w r' (flipCoord rc x) = tribeAllTrue w r' x := by
  apply Bool.eq_iff_iff.mpr
  simp only [tribeAllTrue_eq_true_iff]
  refine forall_congr' fun c' ↦ ?_
  rw [flipCoord_of_ne x (fun h ↦ hr (congr_arg Prod.fst h))]

/-- When every other member $c' \ne rc_2$ of tribe $rc_1$ is `true`, the unanimity indicator of
tribe $rc_1$ equals the bit $x_{rc}$. -/
lemma tribeAllTrue_eq_of_forall_ne {w : ℕ} (rc : TribesIdx w) {x : TribesIdx w → Bool}
    (hc : ∀ c' : Fin w, c' ≠ rc.2 → x (rc.1, c') = true) :
    tribeAllTrue w rc.1 x = x rc := by
  apply Bool.eq_iff_iff.mpr
  rw [tribeAllTrue_eq_true_iff]
  refine ⟨fun hall ↦ hall rc.2, fun hxrc c' ↦ ?_⟩
  by_cases h : c' = rc.2
  · exact h ▸ hxrc
  · exact hc c' h

/-- Coordinate sensitivity characterization for `BooleanFunction.tribesBool`: flipping coordinate
`rc` changes $\mathrm{Tribes}_w(x)$ iff every other tribe $r' \ne rc_1$ fails to be unanimously
`true` and every other member $c' \ne rc_2$ of tribe $rc_1$ equals `true`. -/
theorem tribesBool_ne_flipCoord_iff {w : ℕ} (rc : TribesIdx w) (x : TribesIdx w → Bool) :
    tribesBool w x ≠ tribesBool w (flipCoord rc x) ↔
      (∀ r' : Fin (2 ^ w), r' ≠ rc.1 → tribeAllTrue w r' x = false) ∧
        (∀ c' : Fin w, c' ≠ rc.2 → x (rc.1, c') = true) := by
  refine ⟨fun hne ↦ ⟨fun r' hr' ↦ ?_, fun c' hc' ↦ ?_⟩, fun ⟨hr, hc⟩ ↦ ?_⟩
  · cases htr : tribeAllTrue w r' x
    · rfl
    · exfalso
      have hx1 : tribesBool w x = true :=
        tribesBool_eq_true_iff_exists_tribeAllTrue.mpr ⟨r', htr⟩
      have hy1 : tribesBool w (flipCoord rc x) = true :=
        tribesBool_eq_true_iff_exists_tribeAllTrue.mpr
          ⟨r', (tribeAllTrue_flipCoord_of_ne hr' x).trans htr⟩
      exact hne (hx1.trans hy1.symm)
  · cases hxc : x (rc.1, c')
    · exfalso
      have hx0 : tribeAllTrue w rc.1 x = false :=
        tribeAllTrue_eq_false_iff.mpr ⟨c', hxc⟩
      have hy0 : tribeAllTrue w rc.1 (flipCoord rc x) = false :=
        tribeAllTrue_eq_false_iff.mpr ⟨c', by
          rw [flipCoord_of_ne x (fun h ↦ hc' (congr_arg Prod.snd h))]
          exact hxc⟩
      have heq : tribesBool w x = tribesBool w (flipCoord rc x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [tribesBool_eq_true_iff_exists_tribeAllTrue]
        refine exists_congr fun r' ↦ ?_
        by_cases hr' : r' = rc.1
        · subst hr'
          rw [hx0, hy0]
        · rw [tribeAllTrue_flipCoord_of_ne hr' x]
      exact hne heq
    · rfl
  · have hcollapse : ∀ z : TribesIdx w → Bool,
        (∀ r' : Fin (2 ^ w), r' ≠ rc.1 → tribeAllTrue w r' z = false) →
        tribesBool w z = tribeAllTrue w rc.1 z := fun z hz ↦ by
      apply Bool.eq_iff_iff.mpr
      rw [tribesBool_eq_true_iff_exists_tribeAllTrue]
      refine ⟨fun ⟨r', hr'⟩ ↦ ?_, fun h ↦ ⟨rc.1, h⟩⟩
      by_cases heq : r' = rc.1
      · exact heq ▸ hr'
      · rw [hz r' heq] at hr'; cases hr'
    have hflip_r : ∀ r' : Fin (2 ^ w), r' ≠ rc.1 →
        tribeAllTrue w r' (flipCoord rc x) = false :=
      fun r' hr' ↦ (tribeAllTrue_flipCoord_of_ne hr' x).trans (hr r' hr')
    have hflip_c : ∀ c' : Fin w, c' ≠ rc.2 → flipCoord rc x (rc.1, c') = true := fun c' hc' ↦ by
      rw [flipCoord_of_ne x (fun h ↦ hc' (congr_arg Prod.snd h))]
      exact hc c' hc'
    rw [hcollapse x hr, hcollapse (flipCoord rc x) hflip_r,
      tribeAllTrue_eq_of_forall_ne rc hc, tribeAllTrue_eq_of_forall_ne rc hflip_c, flipCoord_same]
    cases x rc <;> decide

/-- Coordinate sensitivity characterization for `BooleanFunction.tribesFun`: flipping coordinate
`rc` changes $\mathrm{Tribes}_w(x)$ iff every other tribe $r' \ne rc_1$ is not unanimously `true`
and every other member $c' \ne rc_2$ of tribe $rc_1$ is `true`. -/
theorem tribesFun_ne_flipCoord_iff {w : ℕ} (rc : TribesIdx w) (x : TribesIdx w → Bool) :
    tribesFun w x ≠ tribesFun w (flipCoord rc x) ↔
      (∀ r' : Fin (2 ^ w), r' ≠ rc.1 → tribeAllTrue w r' x = false) ∧
        (∀ c' : Fin w, c' ≠ rc.2 → x (rc.1, c') = true) := by
  have hsign : tribesFun w x ≠ tribesFun w (flipCoord rc x) ↔
      tribesBool w x ≠ tribesBool w (flipCoord rc x) := by
    rw [tribesFun_def, tribesFun_def]
    cases tribesBool w x <;> cases tribesBool w (flipCoord rc x) <;> norm_num
  exact hsign.trans (tribesBool_ne_flipCoord_iff rc x)

/-- Membership in `BooleanFunction.sensitiveCoords` for `BooleanFunction.tribesFun`. -/
lemma mem_sensitiveCoords_tribesFun_iff {w : ℕ} {rc : TribesIdx w} {x : TribesIdx w → Bool} :
    rc ∈ sensitiveCoords (tribesFun w) x ↔
      (∀ r' : Fin (2 ^ w), r' ≠ rc.1 → tribeAllTrue w r' x = false) ∧
        (∀ c' : Fin w, c' ≠ rc.2 → x (rc.1, c') = true) :=
  mem_sensitiveCoords_iff.trans (tribesFun_ne_flipCoord_iff rc x)

private lemma coordInf_eq_cubeExpect_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) (i : ι) :
    coordInf i f = cubeExpect (fun x ↦ if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) := by
  rw [hf.coordInf_eq_prob_ne_flipCoord i, cubeExpect_def, univ_boolCube_eq_pi, Finset.sum_boole]

private lemma cubeExpect_prod_erase_toReal_fin {w : ℕ} (hw : 1 ≤ w) (c : Fin w) :
    cubeExpect (fun y : Fin w → Bool ↦ ∏ c' ∈ Finset.univ.erase c, (y c').toReal) =
      (2 : ℝ)⁻¹ ^ (w - 1) := by
  let f : (Fin w → Bool) → ℝ := fun y ↦ ∏ c' : Fin w, (y c').toReal
  have hdecomp : (fun y : Fin w → Bool ↦ ∏ c' ∈ Finset.univ.erase c, (y c').toReal) =
      fun y ↦ f y + f (flipCoord c y) := by
    funext y
    have hf1 : f y = (y c).toReal * ∏ c' ∈ Finset.univ.erase c, (y c').toReal :=
      (Finset.mul_prod_erase Finset.univ (fun c' ↦ (y c').toReal) (Finset.mem_univ c)).symm
    have hf2 : f (flipCoord c y) =
        (1 - (y c).toReal) * ∏ c' ∈ Finset.univ.erase c, (y c').toReal := by
      rw [show f (flipCoord c y) =
        (flipCoord c y c).toReal * ∏ c' ∈ Finset.univ.erase c, (flipCoord c y c').toReal from
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)).symm,
        flipCoord_same, Bool.toReal_not]
      congr 1
      exact Finset.prod_congr rfl fun c' hc' ↦ by
        rw [flipCoord_of_ne y (Finset.ne_of_mem_erase hc')]
    rw [hf1, hf2]
    ring
  rw [hdecomp, cubeExpect_add, cubeExpect_flipCoord, cubeExpect_prod_toReal_fin]
  conv_lhs => rw [← Nat.sub_add_cancel hw]
  rw [pow_succ]
  ring

/-- Natural-power coordinate influence formula
$\mathrm{Inf}_{(r, c)}(\mathrm{Tribes}_w) = (2^{-1})^{w - 1} (1 - 2^{-w})^{2^w - 1}$ for every
$w \ge 1$ and coordinate `rc : TribesIdx w`. -/
theorem coordInf_tribesFun_eq_inv_pow {w : ℕ} (hw : 1 ≤ w) (rc : TribesIdx w) :
    coordInf rc (tribesFun w) = (2 : ℝ)⁻¹ ^ (w - 1) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) := by
  let g : Fin (2 ^ w) → (Fin w → Bool) → ℝ := fun r' ↦
    if r' = rc.1 then fun y ↦ ∏ c' ∈ Finset.univ.erase rc.2, (y c').toReal
    else fun y ↦ 1 - ∏ c' : Fin w, (y c').toReal
  have hpt : (fun x : TribesIdx w → Bool ↦
        if tribesFun w x ≠ tribesFun w (flipCoord rc x) then (1 : ℝ) else 0) =
      fun x ↦ ∏ r' : Fin (2 ^ w), g r' (fun c' ↦ x (r', c')) := by
    funext x
    split_ifs with hsens <;> symm
    · obtain ⟨hr, hc⟩ := (tribesFun_ne_flipCoord_iff rc x).mp hsens
      refine Finset.prod_eq_one fun r' _ ↦ ?_
      dsimp only [g]
      split_ifs with heq
      · subst heq
        exact Finset.prod_eq_one fun c' hc' ↦ by
          simp [hc c' (Finset.ne_of_mem_erase hc')]
      · dsimp only
        rw [← toReal_tribeAllTrue, hr r' heq, Bool.toReal_false, sub_zero]
    · rw [tribesFun_ne_flipCoord_iff, not_and_or] at hsens
      rcases hsens with hnr | hnc
      · push Not at hnr
        obtain ⟨r', hr', htr⟩ := hnr
        have htrue : tribeAllTrue w r' x = true := Bool.eq_true_of_not_eq_false htr
        refine Finset.prod_eq_zero (Finset.mem_univ r') ?_
        dsimp only [g]
        simp only [hr', ↓reduceIte, ← toReal_tribeAllTrue, htrue, Bool.toReal_true, sub_self]
      · push Not at hnc
        obtain ⟨c', hc', hfalse⟩ := hnc
        have hxf : x (rc.1, c') = false := Bool.eq_false_iff.mpr hfalse
        refine Finset.prod_eq_zero (Finset.mem_univ rc.1) ?_
        dsimp only [g]
        simp only [↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩) (by simp [hxf])
  rw [coordInf_eq_cubeExpect_ite (isBoolValued_tribesFun w) rc, hpt, cubeExpect_prod_tribes,
    ← Finset.mul_prod_erase Finset.univ (fun r' ↦ cubeExpect (g r')) (Finset.mem_univ rc.1)]
  have hrc1 : cubeExpect (g rc.1) = (2 : ℝ)⁻¹ ^ (w - 1) := by
    dsimp only [g]; simp only [↓reduceIte]; exact cubeExpect_prod_erase_toReal_fin hw rc.2
  have hrest : (∏ r' ∈ Finset.univ.erase rc.1, cubeExpect (g r')) =
      (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) := by
    have hcongr : (∏ r' ∈ Finset.univ.erase rc.1, cubeExpect (g r')) =
        ∏ _ ∈ Finset.univ.erase rc.1, (1 - (2 : ℝ)⁻¹ ^ w) :=
      Finset.prod_congr rfl fun r' hr' ↦ by
        dsimp only [g]; simp only [Finset.ne_of_mem_erase hr', ↓reduceIte]
        exact cubeExpect_one_sub_prod_toReal_fin w
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ rc.1),
      Finset.card_univ, Fintype.card_fin]
  rw [hrc1, hrest]

/-- Exact integer-power coordinate influence formula
$\mathrm{Inf}_{(r, c)}(\mathrm{Tribes}_w) = 2^{1 - w} (1 - 2^{-w})^{2^w - 1}$ for every $w \ge 1$
and coordinate `rc : TribesIdx w`. -/
theorem coordInf_tribesFun {w : ℕ} (hw : 1 ≤ w) (rc : TribesIdx w) :
    coordInf rc (tribesFun w) = (2 : ℝ) ^ (1 - (w : ℤ)) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) := by
  rw [coordInf_tribesFun_eq_inv_pow hw rc, show (1 - (w : ℤ)) = -((w - 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, inv_pow]

/-- Every coordinate of `BooleanFunction.tribesFun` $w$ ($w \ge 1$) has strictly positive
influence. -/
theorem coordInf_tribesFun_pos {w : ℕ} (hw : 1 ≤ w) (rc : TribesIdx w) :
    0 < coordInf rc (tribesFun w) := by
  rw [coordInf_tribesFun_eq_inv_pow hw rc]
  have hpow_le : (2 : ℝ)⁻¹ ^ w ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hw
  have hbase : 0 < 1 - (2 : ℝ)⁻¹ ^ w := by linarith
  positivity

/-- Coordinate influence upper bound
$\mathrm{Inf}_{(r, c)}(\mathrm{Tribes}_w) \le \frac{2 w}{n_w}$ where
$n_w = |I_w| = w\,2^w$. -/
theorem coordInf_tribesFun_le_two_mul_div_card {w : ℕ} (hw : 1 ≤ w) (rc : TribesIdx w) :
    coordInf rc (tribesFun w) ≤ 2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) := by
  rw [coordInf_tribesFun_eq_inv_pow hw rc]
  have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ w :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
  have hle1 : (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) ≤ 1 :=
    pow_le_one₀ hnn (sub_le_self 1 (by positivity))
  have hstep : (2 : ℝ)⁻¹ ^ (w - 1) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) ≤ (2 : ℝ)⁻¹ ^ (w - 1) :=
    mul_le_of_le_one_right (by positivity) hle1
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hcard : (2 : ℝ)⁻¹ ^ (w - 1) = 2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) := by
    rw [card_tribesIdx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    conv_rhs => rw [← Nat.sub_add_cancel hw, pow_succ]
    rw [inv_pow]
    field_simp [hw_pos.ne']
  exact hstep.trans_eq hcard

/-- Dimension-logarithm bound $\frac{2 w}{n_w} \le \frac{2}{\log 2}\frac{\log n_w}{n_w}$ for
$n_w = |I_w| = w\,2^w$ ($w \ge 1$). -/
theorem two_mul_div_card_tribesIdx_le_log_div_card {w : ℕ} (hw : 1 ≤ w) :
    2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) ≤
      (2 / Real.log 2) *
        (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) := by
  have h2pow_le : (2 : ℝ) ^ w ≤ (Fintype.card (TribesIdx w) : ℝ) := by
    exact_mod_cast two_pow_le_card_tribesIdx hw
  have hlog : (w : ℝ) * Real.log 2 ≤ Real.log (Fintype.card (TribesIdx w) : ℝ) := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) h2pow_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw_le : (w : ℝ) ≤ Real.log (Fintype.card (TribesIdx w) : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog
  have hcard_pos : (0 : ℝ) < (Fintype.card (TribesIdx w) : ℝ) := by
    exact_mod_cast card_tribesIdx_pos hw
  calc 2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ)
      ≤ 2 * (Real.log (Fintype.card (TribesIdx w) : ℝ) / Real.log 2) /
          (Fintype.card (TribesIdx w) : ℝ) := by
        gcongr
    _ = (2 / Real.log 2) *
          (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) := by
        ring

/-- Asymptotic maximal-influence upper bound
$\mathrm{Inf}_{(r, c)}(\mathrm{Tribes}_w) \le \frac{2}{\log 2}\frac{\log n_w}{n_w}$ for every
$w \ge 1$ and coordinate `rc : TribesIdx w`. -/
theorem coordInf_tribesFun_le_log_div_card {w : ℕ} (hw : 1 ≤ w) (rc : TribesIdx w) :
    coordInf rc (tribesFun w) ≤
      (2 / Real.log 2) *
        (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) :=
  (coordInf_tribesFun_le_two_mul_div_card hw rc).trans
    (two_mul_div_card_tribesIdx_le_log_div_card hw)

/-- Exact total influence formula
$\mathrm{Inf}(\mathrm{Tribes}_w) = 2 w (1 - 2^{-w})^{2^w - 1}$ for every $w \ge 1$. -/
theorem totalInf_tribesFun {w : ℕ} (hw : 1 ≤ w) :
    totalInf (tribesFun w) = 2 * (w : ℝ) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) := by
  rw [totalInf_def]
  simp_rw [coordInf_tribesFun_eq_inv_pow hw, Finset.sum_const, Finset.card_univ, card_tribesIdx,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  conv_lhs => enter [1, 2]; rw [← Nat.sub_add_cancel hw, pow_succ]
  have hcancel : (2 : ℝ) ^ (w - 1) * (2 : ℝ)⁻¹ ^ (w - 1) = 1 := by rw [← mul_pow]; norm_num
  linear_combination 2 * (w : ℝ) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) * hcancel

/-- **Ben-Or–Linial Tribes Theorem (Asymptotic Sharpness of KKL)**: for every $w \ge 1$, the
Boolean-valued tribes function $\mathrm{Tribes}_w$ on $n_w = w\,2^w \ge 2$ coordinates satisfies
$\Pr[\mathrm{Tribes}_w = +1] = (1 - 2^{-w})^{2^w} \in [1/4, 1/2]$,
$\mathrm{Var}(\mathrm{Tribes}_w) \ge 3/4$, and
$\mathrm{Inf}_{(r, c)}(\mathrm{Tribes}_w) = 2^{1 - w}(1 - 2^{-w})^{2^w - 1} \le \frac{2 w}{n_w}
\le \frac{2}{\log 2}\frac{\log n_w}{n_w}$ for every coordinate $(r, c)$. -/
theorem tribesFun_kkl_sharpness {w : ℕ} (hw : 1 ≤ w) :
    Fintype.card (TribesIdx w) = w * 2 ^ w ∧
      2 ≤ Fintype.card (TribesIdx w) ∧
      IsBoolValued (tribesFun w) ∧
      cubeExpect (fun x : TribesIdx w → Bool ↦ if tribesFun w x = 1 then (1 : ℝ) else 0) =
        (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ∧
      ((1 : ℝ) / 4 ≤ (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ∧
        (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ≤ 1 / 2) ∧
      (3 : ℝ) / 4 ≤ cubeVar (tribesFun w) ∧
      ∀ rc : TribesIdx w,
        coordInf rc (tribesFun w) =
            (2 : ℝ) ^ (1 - (w : ℤ)) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) ∧
          coordInf rc (tribesFun w) ≤ 2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) ∧
          2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) ≤
            (2 / Real.log 2) *
              (Real.log (Fintype.card (TribesIdx w) : ℝ) /
                (Fintype.card (TribesIdx w) : ℝ)) :=
  ⟨card_tribesIdx w, two_le_card_tribesIdx hw, isBoolValued_tribesFun w,
    cubeExpect_tribesBool_false w, ⟨one_fourth_le_prob_tribesFun hw, prob_tribesFun_le_one_half hw⟩,
    three_fourths_le_cubeVar_tribesFun hw, fun rc ↦
      ⟨coordInf_tribesFun hw rc, coordInf_tribesFun_le_two_mul_div_card hw rc,
        two_mul_div_card_tribesIdx_le_log_div_card hw⟩⟩

end InfluencesAndSharpness

/-! ### Full Junta Support, Degree-One Separation, and Non-Vacuity Witnesses -/

section FullSupportAndWitnesses

/-- For $w \ge 1$, `BooleanFunction.tribesFun` $w$ is a $J$-junta if and only if $J$ is the entire
coordinate set `Finset.univ`. -/
theorem dependsOnlyOn_tribesFun_iff {w : ℕ} (hw : 1 ≤ w) {J : Finset (TribesIdx w)} :
    DependsOnlyOn J (tribesFun w) ↔ J = Finset.univ := by
  rw [dependsOnlyOn_iff_forall_coordInf_eq_zero]
  refine ⟨fun h ↦ Finset.eq_univ_of_forall fun rc ↦ ?_, fun hJ rc hrc ↦ ?_⟩
  · by_contra hnot
    exact (coordInf_tribesFun_pos hw rc).ne' (h rc hnot)
  · exact absurd (hJ ▸ Finset.mem_univ rc) hrc

/-- For $w \ge 1$, `BooleanFunction.tribesFun` $w$ depends genuinely on every coordinate: no proper
subset $J \ne \mathrm{univ}$ supports `tribesFun w`. -/
theorem not_dependsOnlyOn_tribesFun_of_ne_univ {w : ℕ} (hw : 1 ≤ w) {J : Finset (TribesIdx w)}
    (hJ : J ≠ Finset.univ) : ¬ DependsOnlyOn J (tribesFun w) := by
  rwa [dependsOnlyOn_tribesFun_iff hw]

/-- For $w \ge 1$, `BooleanFunction.tribesFun` $w$ is neither constant nor a signed dictator. -/
theorem not_isSignedDictatorOrConst_tribesFun {w : ℕ} (hw : 1 ≤ w) :
    ¬ IsSignedDictatorOrConst (tribesFun w) := by
  have hnot_const : ∀ c : ℝ, tribesFun w ≠ fun _ ↦ c := fun c hc ↦ by
    have hvar := three_fourths_le_cubeVar_tribesFun hw
    rw [hc, cubeVar_const] at hvar; norm_num at hvar
  have hnot_singleton : ∀ rc : TribesIdx w, ¬ DependsOnlyOn {rc} (tribesFun w) := fun rc hdep ↦ by
    have huniv := (dependsOnlyOn_tribesFun_iff hw).mp hdep
    have hcard := two_le_card_tribesIdx hw
    rw [← Finset.card_univ, ← huniv, Finset.card_singleton] at hcard; omega
  intro hdict
  rw [isSignedDictatorOrConst_iff] at hdict
  rcases hdict with hconst | hconst | ⟨rc, hsd | hsd⟩
  · exact hnot_const 1 hconst
  · exact hnot_const (-1) hconst
  · exact hnot_singleton rc (dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      rw [hsd]; simp [hxy rc (Finset.mem_singleton_self rc)])
  · exact hnot_singleton rc (dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      rw [hsd]; simp [hxy rc (Finset.mem_singleton_self rc)])

/-- For $w \ge 1$, `BooleanFunction.tribesFun` $w$ does not have Walsh–Fourier degree at most
$1$. -/
theorem not_hasFourierDegreeLE_one_tribesFun {w : ℕ} (hw : 1 ≤ w) :
    ¬ HasFourierDegreeLE 1 (tribesFun w) := fun hdeg ↦
  not_isSignedDictatorOrConst_tribesFun hw
    (isBoolValued_and_hasFourierDegreeLE_one_iff.mp ⟨isBoolValued_tribesFun w, hdeg⟩)

@[simp, grind =] lemma tribesBool_const_true (w : ℕ) :
    tribesBool w (fun _ : TribesIdx w ↦ true) = true :=
  tribesBool_eq_true_iff.mpr ⟨⟨0, by positivity⟩, fun _ ↦ rfl⟩

@[simp, grind =] lemma tribesFun_const_true (w : ℕ) :
    tribesFun w (fun _ : TribesIdx w ↦ true) = -1 := by
  rw [tribesFun_def, tribesBool_const_true, boolSign_true]

lemma tribesBool_const_false {w : ℕ} (hw : 1 ≤ w) :
    tribesBool w (fun _ : TribesIdx w ↦ false) = false :=
  tribesBool_eq_false_iff_forall_exists.mpr fun _ ↦ ⟨⟨0, hw⟩, rfl⟩

lemma tribesFun_const_false {w : ℕ} (hw : 1 ≤ w) :
    tribesFun w (fun _ : TribesIdx w ↦ false) = 1 := by
  rw [tribesFun_def, tribesBool_const_false hw, boolSign_false]

/-- On the nontrivial hypercube $\Omega_{I_w}$ ($w \ge 1$), `BooleanFunction.tribesFun` $w$ attains
both $+1$ and $-1$. -/
theorem exists_tribesFun_eq_one_and_eq_neg_one {w : ℕ} (hw : 1 ≤ w) :
    Nontrivial (TribesIdx w) ∧
      (∃ x : TribesIdx w → Bool, tribesFun w x = 1) ∧
      (∃ y : TribesIdx w → Bool, tribesFun w y = -1) :=
  ⟨nontrivial_tribesIdx hw, ⟨fun _ ↦ false, tribesFun_const_false hw⟩,
    ⟨fun _ ↦ true, tribesFun_const_true w⟩⟩

end FullSupportAndWitnesses

end -- noncomputable section

end BooleanFunction
