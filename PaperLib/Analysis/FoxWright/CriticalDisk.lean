module

public import PaperLib.Analysis.FoxWright.GeneralizedWright

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Critical-Disk Convergence, Boundary Sharpness, and Divergence of ${}_p\Psi_q$

Complements `PaperLib.Analysis.FoxWright.GeneralizedWright` with the fine convergence,
analyticity, divergence, and symmetry theory of the generalized Wright hypergeometric function
$${}_p\Psi_q\!\left[z \,\middle|\, \begin{array}{c}(a_i, \alpha_i)_{1,p}\\
  (b_j, \beta_j)_{1,q}\end{array}\right]
  = \sum_{k=0}^{\infty} \frac{\prod_{i=1}^{p} \Gamma(a_i + \alpha_i k)}
    {\prod_{j=1}^{q} \Gamma(b_j + \beta_j k)} \frac{z^k}{k!}$$
through its step balance $\Delta = \sum_j \beta_j - \sum_i \alpha_i$, critical convergence radius
$\rho = (\prod_i \alpha_i^{-\alpha_i})(\prod_j \beta_j^{\beta_j})$, and parameter excess
$\mu = \sum_j b_j - \sum_i a_i + (p - q) / 2$.

## Main declarations

* `Complex.genWrightTerm`, `Real.genWrightTerm`, `Complex.genWrightDelta`,
  `Complex.genWrightRadius`, `Complex.genWrightExcess`, `Complex.genWright_eq_tsum_genWrightTerm`,
  `Real.genWright_eq_tsum_genWrightTerm`, `Complex.ofReal_genWrightTerm`: general term, structural
  invariants, and termwise real coercion.
* `Complex.genWrightRadius_pos`, `Complex.log_genWrightRadius`, `Complex.genWrightTerm_conj`,
  `Complex.genWright_conj`, `Complex.genWrightTerm_comp_perm_upper`,
  `Complex.genWrightTerm_comp_perm_lower`, `Complex.genWright_comp_perm_upper`,
  `Complex.genWright_comp_perm_lower`: positivity and logarithm of $\rho$, Schwarz reflection, and
  upper/lower parameter permutation symmetries.
* `Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one`,
  `Complex.hasSum_genWright_of_delta_eq_neg_one`, `Complex.analyticOnNhd_genWright_ball`,
  `Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one_le`,
  `Complex.hasSum_genWright_of_delta_eq_neg_one_le`: critical-disk ($\Delta = -1$, $\|z\| < \rho$)
  analyticity and boundary-circle ($\|z\| \le \rho$, $\alpha_i, \beta_j > 0$,
  $\mathrm{Re}\,\mu > 1/2$) absolute convergence.
* `Complex.tendsto_norm_genWrightTerm_atTop_of_delta_lt_neg_one`,
  `Complex.not_summable_genWrightTerm_of_delta_lt_neg_one`,
  `Complex.tendsto_norm_genWrightTerm_atTop_of_radius_lt_norm`,
  `Complex.not_summable_genWrightTerm_of_radius_lt_norm`,
  `Complex.not_summable_genWrightTerm_boundary_counterexample`: sub-critical and exterior-disk
  divergence, plus a $(p, q) = (4, 1)$ boundary-circle sharpness witness for $\alpha_i > 0$.

## References

* S A Dar, M Kamarujjama, R B Paris, *A note on a generalisation of a definite integral
  involving the Bessel function of the first kind*, arXiv:2205.03161 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace Complex

section Defs

variable {p q : ℕ}

/-- The `k`-th series term of `Complex.genWright p q a α b β z`. -/
def genWrightTerm (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
    (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ))

/-- Definitional unfolding of `Complex.genWrightTerm`. -/
lemma genWrightTerm_def (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) (k : ℕ) :
    genWrightTerm a α b β z k =
      ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
        (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) * (z ^ k / (k.factorial : ℂ)) := by
  rfl

/-- Series representation of `Complex.genWright` in terms of `Complex.genWrightTerm`. -/
theorem genWright_eq_tsum_genWrightTerm (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) :
    genWright p q a α b β z = ∑' k : ℕ, genWrightTerm a α b β z k := by rfl

/-- Step balance $\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i$. -/
def genWrightDelta (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  (∑ j : Fin q, β j) - (∑ i : Fin p, α i)

/-- Definitional unfolding of `Complex.genWrightDelta`. -/
lemma genWrightDelta_def (α : Fin p → ℝ) (β : Fin q → ℝ) :
    genWrightDelta α β = (∑ j : Fin q, β j) - (∑ i : Fin p, α i) := by rfl

/-- Critical convergence radius
$\rho = (\prod_i \alpha_i^{-\alpha_i}) (\prod_j \beta_j^{\beta_j})$. -/
def genWrightRadius (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  (∏ i : Fin p, (α i) ^ (-α i)) * (∏ j : Fin q, (β j) ^ (β j))

/-- Definitional unfolding of `Complex.genWrightRadius`. -/
lemma genWrightRadius_def (α : Fin p → ℝ) (β : Fin q → ℝ) :
    genWrightRadius α β = (∏ i : Fin p, (α i) ^ (-α i)) * (∏ j : Fin q, (β j) ^ (β j)) := by
  rfl

/-- Parameter excess $\mu = \sum_{j=1}^q b_j - \sum_{i=1}^p a_i + (p - q) / 2$. -/
def genWrightExcess (a : Fin p → ℂ) (b : Fin q → ℂ) : ℂ :=
  (∑ j : Fin q, b j) - (∑ i : Fin p, a i) + ((p : ℂ) - (q : ℂ)) / 2

/-- Definitional unfolding of `Complex.genWrightExcess`. -/
lemma genWrightExcess_def (a : Fin p → ℂ) (b : Fin q → ℂ) :
    genWrightExcess a b = (∑ j : Fin q, b j) - (∑ i : Fin p, a i) + ((p : ℂ) - (q : ℂ)) / 2 := by
  rfl

/-- Degree-zero generalized Wright term `(∏ i, Γ(a i)) / (∏ j, Γ(b j))`. -/
@[simp, grind =]
theorem genWrightTerm_zero (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) :
    genWrightTerm a α b β z 0 =
      (∏ i : Fin p, Complex.Gamma (a i)) / (∏ j : Fin q, Complex.Gamma (b j)) := by
  simp [genWrightTerm_def]

/-- Positive-degree generalized Wright terms vanish at `z = 0`. -/
@[simp, grind =]
theorem genWrightTerm_zero_arg (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {k : ℕ} (hk : k ≠ 0) :
    genWrightTerm a α b β 0 k = 0 := by
  simp [genWrightTerm_def, zero_pow hk]

private lemma rpow_self_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < x ^ x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact Real.rpow_pos_of_pos hpos x

private lemma rpow_neg_self_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < x ^ (-x) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact Real.rpow_pos_of_pos hpos (-x)

/-- Strict positivity of `Complex.genWrightRadius` for nonnegative step vectors `α` and `β`. -/
theorem genWrightRadius_pos {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) : 0 < genWrightRadius α β :=
  mul_pos (prod_pos fun i _ ↦ rpow_neg_self_pos_of_nonneg (hα i))
    (prod_pos fun j _ ↦ rpow_self_pos_of_nonneg (hβ j))

/-- Logarithmic expansion of `Complex.genWrightRadius` for nonnegative step vectors `α` and `β`. -/
theorem log_genWrightRadius {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) :
    Real.log (genWrightRadius α β) =
      -(∑ i : Fin p, α i * Real.log (α i)) + ∑ j : Fin q, β j * Real.log (β j) := by
  have hp1 : 0 < ∏ i : Fin p, (α i) ^ (-α i) :=
    prod_pos fun i _ ↦ rpow_neg_self_pos_of_nonneg (hα i)
  have hp2 : 0 < ∏ j : Fin q, (β j) ^ (β j) :=
    prod_pos fun j _ ↦ rpow_self_pos_of_nonneg (hβ j)
  rw [genWrightRadius_def, Real.log_mul hp1.ne' hp2.ne',
    Real.log_prod (fun i _ ↦ (rpow_neg_self_pos_of_nonneg (hα i)).ne'),
    Real.log_prod (fun j _ ↦ (rpow_self_pos_of_nonneg (hβ j)).ne'), ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun idx _ ↦ ?_
  · rcases (hα idx).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_rpow hpos, neg_mul]
  · rcases (hβ idx).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_rpow hpos]

/-- Complex conjugation commutes with `Complex.genWrightTerm`. -/
theorem genWrightTerm_conj (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) (k : ℕ) :
    genWrightTerm (fun i ↦ conj (a i)) α (fun j ↦ conj (b j)) β (conj z) k =
      conj (genWrightTerm a α b β z k) := by
  simp_rw [genWrightTerm_def, map_mul, map_div₀, map_prod, map_pow, map_natCast,
    ← Complex.Gamma_conj, map_add, map_mul, conj_ofReal, map_natCast]

/-- Schwarz reflection / complex conjugation identity for `Complex.genWright`. -/
theorem genWright_conj (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) :
    genWright p q (fun i ↦ conj (a i)) α (fun j ↦ conj (b j)) β (conj z) =
      conj (genWright p q a α b β z) := by
  rw [genWright_eq_tsum_genWrightTerm, genWright_eq_tsum_genWrightTerm, Complex.conj_tsum]
  exact tsum_congr (genWrightTerm_conj a α b β z)

/-- Upper-parameter permutation invariance of `Complex.genWrightTerm`. -/
theorem genWrightTerm_comp_perm_upper (a : Fin p → ℂ) (α : Fin p → ℝ) (b : Fin q → ℂ)
    (β : Fin q → ℝ) (z : ℂ) (k : ℕ) (σ : Equiv.Perm (Fin p)) :
    genWrightTerm (a ∘ σ) (α ∘ σ) b β z k = genWrightTerm a α b β z k := by
  simp only [genWrightTerm_def, Function.comp_apply]
  rw [Equiv.prod_comp σ fun i ↦ Complex.Gamma (a i + (α i : ℂ) * k)]

/-- Lower-parameter permutation invariance of `Complex.genWrightTerm`. -/
theorem genWrightTerm_comp_perm_lower (a : Fin p → ℂ) (α : Fin p → ℝ) (b : Fin q → ℂ)
    (β : Fin q → ℝ) (z : ℂ) (k : ℕ) (τ : Equiv.Perm (Fin q)) :
    genWrightTerm a α (b ∘ τ) (β ∘ τ) z k = genWrightTerm a α b β z k := by
  simp only [genWrightTerm_def, Function.comp_apply]
  rw [Equiv.prod_comp τ fun j ↦ Complex.Gamma (b j + (β j : ℂ) * k)]

/-- Upper-parameter permutation invariance of `Complex.genWright`. -/
theorem genWright_comp_perm_upper (a : Fin p → ℂ) (α : Fin p → ℝ) (b : Fin q → ℂ)
    (β : Fin q → ℝ) (z : ℂ) (σ : Equiv.Perm (Fin p)) :
    genWright p q (a ∘ σ) (α ∘ σ) b β z = genWright p q a α b β z := by
  simp_rw [genWright_eq_tsum_genWrightTerm, genWrightTerm_comp_perm_upper]

/-- Lower-parameter permutation invariance of `Complex.genWright`. -/
theorem genWright_comp_perm_lower (a : Fin p → ℂ) (α : Fin p → ℝ) (b : Fin q → ℂ)
    (β : Fin q → ℝ) (z : ℂ) (τ : Equiv.Perm (Fin q)) :
    genWright p q a α (b ∘ τ) (β ∘ τ) z = genWright p q a α b β z := by
  simp_rw [genWright_eq_tsum_genWrightTerm, genWrightTerm_comp_perm_lower]

end Defs

end Complex

namespace Real

section Defs

variable {p q : ℕ}

/-- The `k`-th real series term of `Real.genWright p q a α b β x`. -/
def genWrightTerm (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
    (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ))

/-- Definitional unfolding of `Real.genWrightTerm`. -/
lemma genWrightTerm_def (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) (k : ℕ) :
    genWrightTerm a α b β x k =
      ((∏ i : Fin p, Real.Gamma (a i + α i * k)) /
        (∏ j : Fin q, Real.Gamma (b j + β j * k))) * (x ^ k / (k.factorial : ℝ)) := by rfl

/-- Series representation of `Real.genWright` in terms of `Real.genWrightTerm`. -/
theorem genWright_eq_tsum_genWrightTerm (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    genWright p q a α b β x = ∑' k : ℕ, genWrightTerm a α b β x k := by rfl

/-- Degree-zero real generalized Wright term `(∏ i, Γ(a i)) / (∏ j, Γ(b j))`. -/
@[simp, grind =]
theorem genWrightTerm_zero (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) :
    genWrightTerm a α b β x 0 =
      (∏ i : Fin p, Real.Gamma (a i)) / (∏ j : Fin q, Real.Gamma (b j)) := by
  simp [genWrightTerm_def]

/-- Positive-degree real generalized Wright terms vanish at `x = 0`. -/
@[simp, grind =]
theorem genWrightTerm_zero_arg (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) {k : ℕ} (hk : k ≠ 0) :
    genWrightTerm a α b β 0 k = 0 := by
  simp [genWrightTerm_def, zero_pow hk]

end Defs

end Real

namespace Complex

/-- Real coercion identity for `Complex.genWrightTerm`. -/
@[simp, norm_cast]
theorem ofReal_genWrightTerm {p q : ℕ} (a : Fin p → ℝ) (α : Fin p → ℝ)
    (b : Fin q → ℝ) (β : Fin q → ℝ) (x : ℝ) (k : ℕ) :
    (Real.genWrightTerm a α b β x k : ℂ) =
      genWrightTerm (fun i ↦ (a i : ℂ)) α (fun j ↦ (b j : ℂ)) β (x : ℂ) k := by
  rw [Real.genWrightTerm_def, genWrightTerm_def, ofReal_mul, ofReal_div, ofReal_div, ofReal_pow,
    ofReal_natCast, ofReal_prod, ofReal_prod]
  congr 1; congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [← Gamma_ofReal]; push_cast; rfl
  · refine prod_congr rfl fun j _ ↦ ?_
    rw [← Gamma_ofReal]; push_cast; rfl

/-! ### Quantitative Stirling Asymptotics, Critical-Disk Analyticity, and Divergence -/

section Convergence

variable {p q : ℕ}

private def genWrightCoeff (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (k : ℕ) : ℂ :=
  ((∏ i : Fin p, Complex.Gamma (a i + (α i : ℂ) * k)) /
    (∏ j : Fin q, Complex.Gamma (b j + (β j : ℂ) * k))) / (k.factorial : ℂ)

private lemma genWrightTerm_eq_coeff_mul_pow (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (z : ℂ) (k : ℕ) :
    genWrightTerm a α b β z k = genWrightCoeff a α b β k * z ^ k := by
  rw [genWrightTerm_def, genWrightCoeff]; ring

private def stepShiftExp (c : ℝ) (γ : ℂ) : ℝ := if c = 0 then 0 else γ.re - 1 / 2

private lemma exists_abs_log_norm_Gamma_shift_le {γ : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h0 : c = 0 → Complex.Gamma γ ≠ 0) :
    ∃ K₀ : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≥ K₀, Complex.Gamma (γ + (c : ℂ) * k) ≠ 0 ∧
      |Real.log ‖Complex.Gamma (γ + (c : ℂ) * k)‖ -
        ((k : ℝ) * c * Real.log (k : ℝ) + (k : ℝ) * (c * Real.log c - c) +
          stepShiftExp c γ * Real.log (k : ℝ))| ≤ M := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨1, |Real.log ‖Complex.Gamma γ‖|, abs_nonneg _, fun _ _ ↦ by
      simp [stepShiftExp, h0 rfl]⟩
  let s : ℕ → ℂ := fun k ↦ γ + (c : ℂ) * k
  have hs_re : Tendsto (fun k : ℕ ↦ (s k).re) atTop atTop := by
    rw [show (fun k : ℕ ↦ (s k).re) = fun k : ℕ ↦ (k : ℝ) * c + γ.re from
      funext fun k ↦ by simp [s]; ring]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos).atTop_add tendsto_const_nhds
  have hs_norm := tendsto_atTop_mono (fun k ↦ Complex.re_le_norm (s k)) hs_re
  have hkc := tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
    ((hs_re.eventually_gt_atTop 0).and
      ((hs_norm.eventually_ge_atTop 1).and (hkc.eventually_ge_atTop (2 * ‖γ‖ + 1)))))
  let M : ℝ := 2 + π * |γ.im| + |γ.re| + |Real.log (2 * π) / 2| +
    |γ.re - 1 / 2| * |Real.log c| + (3 / 2) * ‖γ‖ * (1 + |γ.re - 1 / 2|)
  refine ⟨K₀, M, by positivity, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hre_pos, hnorm1, hkc_ge⟩ := hK₀ k hk
  have hs_ne : s k ≠ 0 := fun h ↦ by simp [h] at hre_pos
  refine ⟨Complex.Gamma_ne_zero_of_re_pos hre_pos, ?_⟩
  have hst' : |Real.log ‖Complex.Gamma (s k)‖ -
      (((s k).re - 1 / 2) * Real.log ‖s k‖ - (s k).im * (s k).arg - (s k).re +
        Real.log (2 * π) / 2)| ≤ 2 := by
    rw [← TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))]
    refine ((Complex.abs_re_le_norm _).trans
      (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hre_pos.le hs_ne).le).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hkc_pos : 0 < (k : ℝ) * c := mul_pos hk_pos hc_pos
  let w : ℂ := γ / ((k : ℂ) * (c : ℂ))
  have hw_norm : ‖w‖ = ‖γ‖ / ((k : ℝ) * c) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hw_half : ‖w‖ ≤ 1 / 2 := by rw [hw_norm, div_le_iff₀ hkc_pos]; linarith
  have h1w_ne : (1 : ℂ) + w ≠ 0 := fun h0 ↦ by
    have : ‖w‖ = 1 := by simp [eq_neg_of_add_eq_zero_right h0]
    linarith
  have hsk_eq : s k = ((k : ℂ) * (c : ℂ)) * (1 + w) := by
    have hkc_ne : (k : ℂ) * (c : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (ofReal_ne_zero.mpr hc_pos.ne')
    dsimp only [s, w]; rw [mul_add, mul_one, mul_div_cancel₀ _ hkc_ne]; ring
  have hlog_sk : Real.log ‖s k‖ = Real.log (k : ℝ) + Real.log c + Real.log ‖(1 : ℂ) + w‖ := by
    rw [hsk_eq, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, Real.log_mul hkc_pos.ne' (norm_ne_zero_iff.mpr h1w_ne),
      Real.log_mul hk_pos.ne' hc_pos.ne']
  have hlog1w : |Real.log ‖(1 : ℂ) + w‖| ≤ (3 / 2) * ‖w‖ := by
    rw [← Complex.log_re]; exact (Complex.abs_re_le_norm _).trans
      (Complex.norm_log_one_add_half_le_self hw_half)
  have hrem_prod : |((s k).re - 1 / 2) * Real.log ‖(1 : ℂ) + w‖| ≤
      (3 / 2) * ‖γ‖ * (1 + |γ.re - 1 / 2|) := by
    rw [show (s k).re - 1 / 2 = (k : ℝ) * c + (γ.re - 1 / 2) by simp [s]; ring, abs_mul]
    calc |(k : ℝ) * c + (γ.re - 1 / 2)| * |Real.log ‖(1 : ℂ) + w‖|
        ≤ ((k : ℝ) * c + |γ.re - 1 / 2|) * ((3 / 2) * (‖γ‖ / ((k : ℝ) * c))) :=
          mul_le_mul ((abs_add_le _ _).trans (by rw [abs_of_pos hkc_pos]))
            (hw_norm ▸ hlog1w) (abs_nonneg _) (by positivity)
      _ = (3 / 2) * ‖γ‖ * (1 + |γ.re - 1 / 2| / ((k : ℝ) * c)) := by field_simp [hkc_pos.ne']
      _ ≤ (3 / 2) * ‖γ‖ * (1 + |γ.re - 1 / 2|) := by
          gcongr; exact div_le_self (abs_nonneg _) (by linarith [norm_nonneg γ])
  have him_bd : |(s k).im * (s k).arg| ≤ π * |γ.im| := by
    rw [show (s k).im = γ.im by simp [s], abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hdecomp : ((s k).re - 1 / 2) * Real.log ‖s k‖ - (s k).im * (s k).arg - (s k).re +
      Real.log (2 * π) / 2 - ((k : ℝ) * c * Real.log (k : ℝ) + (k : ℝ) * (c * Real.log c - c) +
        stepShiftExp c γ * Real.log (k : ℝ)) =
      (γ.re - 1 / 2) * Real.log c + ((s k).re - 1 / 2) * Real.log ‖(1 : ℂ) + w‖ -
        (s k).im * (s k).arg - γ.re + Real.log (2 * π) / 2 := by
    rw [hlog_sk, show stepShiftExp c γ = γ.re - 1 / 2 by simp [stepShiftExp, hc_pos.ne'],
      show (s k).re = γ.re + (k : ℝ) * c by simp [s]; ring]; ring
  have hlc : |(γ.re - 1 / 2) * Real.log c| = |γ.re - 1 / 2| * |Real.log c| := abs_mul _ _
  have hdiff_bd : |((s k).re - 1 / 2) * Real.log ‖s k‖ - (s k).im * (s k).arg - (s k).re +
      Real.log (2 * π) / 2 - ((k : ℝ) * c * Real.log (k : ℝ) + (k : ℝ) * (c * Real.log c - c) +
        stepShiftExp c γ * Real.log (k : ℝ))| ≤
      |γ.re - 1 / 2| * |Real.log c| + (3 / 2) * ‖γ‖ * (1 + |γ.re - 1 / 2|) +
        π * |γ.im| + |γ.re| + |Real.log (2 * π) / 2| := by
    rw [hdecomp, abs_le]
    constructor <;> linarith [(abs_le.mp hrem_prod).1, (abs_le.mp hrem_prod).2,
      (abs_le.mp him_bd).1, (abs_le.mp him_bd).2,
      le_abs_self ((γ.re - 1 / 2) * Real.log c), neg_abs_le ((γ.re - 1 / 2) * Real.log c),
      le_abs_self γ.re, neg_abs_le γ.re,
      le_abs_self (Real.log (2 * π) / 2), neg_abs_le (Real.log (2 * π) / 2)]
  rw [show γ + (c : ℂ) * (k : ℂ) = s k from rfl, abs_le]; dsimp only [M]
  constructor <;> linarith [(abs_le.mp hst').1, (abs_le.mp hst').2,
    (abs_le.mp hdiff_bd).1, (abs_le.mp hdiff_bd).2]

private def genWrightTheta (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) : ℝ :=
  (∑ i : Fin p, stepShiftExp (α i) (a i)) - (∑ j : Fin q, stepShiftExp (β j) (b j)) - 1 / 2

private def genWrightLogMain (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) (k : ℕ) : ℝ :=
  -(genWrightDelta α β + 1) * (k : ℝ) * Real.log (k : ℝ) +
    (genWrightDelta α β + 1 - Real.log (genWrightRadius α β)) * (k : ℝ) +
    genWrightTheta a α b β * Real.log (k : ℝ)

private lemma genWrightTheta_eq_neg_excess_sub_half (a : Fin p → ℂ) {α : Fin p → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    genWrightTheta a α b β = -(genWrightExcess a b).re - 1 / 2 := by
  have h1 : ∑ i : Fin p, stepShiftExp (α i) (a i) = (∑ i : Fin p, (a i).re) - (p : ℝ) / 2 := by
    rw [sum_congr rfl fun i _ ↦ show stepShiftExp (α i) (a i) = (a i).re - 1 / 2 by
      simp [stepShiftExp, (hα i).ne'], sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have h2 : ∑ j : Fin q, stepShiftExp (β j) (b j) = (∑ j : Fin q, (b j).re) - (q : ℝ) / 2 := by
    rw [sum_congr rfl fun j _ ↦ show stepShiftExp (β j) (b j) = (b j).re - 1 / 2 by
      simp [stepShiftExp, (hβ j).ne'], sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [genWrightTheta, h1, h2, show (genWrightExcess a b).re =
    (∑ j : Fin q, (b j).re) - (∑ i : Fin p, (a i).re) + ((p : ℝ) - (q : ℝ)) / 2 by
    simp [genWrightExcess_def]]; ring

private lemma exists_abs_log_norm_genWrightCoeff_le (a : Fin p → ℂ) {α : Fin p → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (ha₀ : ∀ i, α i = 0 → Complex.Gamma (a i) ≠ 0)
    (hb₀ : ∀ j, β j = 0 → Complex.Gamma (b j) ≠ 0) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ K₀, genWrightCoeff a α b β k ≠ 0 ∧
      |Real.log ‖genWrightCoeff a α b β k‖ - genWrightLogMain a α b β k| ≤ C := by
  classical
  choose Kup Mup hMup_nn hup_bd using fun i ↦ exists_abs_log_norm_Gamma_shift_le (hα i) (ha₀ i)
  choose Klow Mlow hMlow_nn hlow_bd using fun j ↦ exists_abs_log_norm_Gamma_shift_le (hβ j) (hb₀ j)
  obtain ⟨Kfac, Mfac, hMfac_nn, hfac_bd⟩ := exists_abs_log_norm_Gamma_shift_le (γ := 1) (c := 1)
    zero_le_one (fun h ↦ absurd h one_ne_zero)
  let K₀ : ℕ := max (max 1 Kfac) (max (univ.sup Kup) (univ.sup Klow))
  let C : ℝ := (∑ i : Fin p, Mup i) + (∑ j : Fin q, Mlow j) + Mfac
  refine ⟨K₀, (le_max_left 1 Kfac).trans (le_max_left _ _), C,
    add_nonneg (add_nonneg (sum_nonneg fun i _ ↦ hMup_nn i) (sum_nonneg fun j _ ↦ hMlow_nn j))
      hMfac_nn, fun k hk ↦ ?_⟩
  have hk_fac : Kfac ≤ k := ((le_max_right 1 Kfac).trans (le_max_left _ _)).trans hk
  have hk_up (i : Fin p) : Kup i ≤ k :=
    ((le_sup (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk
  have hk_low (j : Fin q) : Klow j ≤ k :=
    ((le_sup (mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
  have hnum_ne (i : Fin p) := (hup_bd i k (hk_up i)).1
  have hden_ne (j : Fin q) := (hlow_bd j k (hk_low j)).1
  refine ⟨div_ne_zero (div_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ hnum_ne i)
    (prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero), ?_⟩
  have hlog_coeff : Real.log ‖genWrightCoeff a α b β k‖ =
      (∑ i : Fin p, Real.log ‖Complex.Gamma (a i + (α i : ℂ) * k)‖) -
        (∑ j : Fin q, Real.log ‖Complex.Gamma (b j + (β j : ℂ) * k)‖) -
        Real.log (k.factorial : ℝ) := by
    have hp_ne := prod_ne_zero_iff.mpr fun i (_ : i ∈ univ) ↦ norm_ne_zero_iff.mpr (hnum_ne i)
    have hq_ne := prod_ne_zero_iff.mpr fun j (_ : j ∈ univ) ↦ norm_ne_zero_iff.mpr (hden_ne j)
    rw [genWrightCoeff, norm_div, norm_div, norm_prod, norm_prod, Complex.norm_natCast,
      Real.log_div (div_ne_zero hp_ne hq_ne) (Nat.cast_ne_zero.mpr k.factorial_ne_zero),
      Real.log_div hp_ne hq_ne, Real.log_prod fun i _ ↦ norm_ne_zero_iff.mpr (hnum_ne i),
      Real.log_prod fun j _ ↦ norm_ne_zero_iff.mpr (hden_ne j)]
  have hfac_log : |Real.log (k.factorial : ℝ) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (k : ℝ))| ≤ Mfac := by
    have hf := (hfac_bd k hk_fac).2
    rw [show ‖Complex.Gamma (1 + ((1 : ℝ) : ℂ) * (k : ℂ))‖ = (k.factorial : ℝ) by
      rw [ofReal_one, one_mul, add_comm, Complex.Gamma_nat_eq_factorial, Complex.norm_natCast],
      show stepShiftExp 1 1 = 1 / 2 by simp [stepShiftExp]; norm_num, Real.log_one] at hf
    convert hf using 2; ring
  have hsum_up := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i (_ : i ∈ univ) ↦
    (hup_bd i k (hk_up i)).2)
  have hsum_low := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j (_ : j ∈ univ) ↦
    (hlow_bd j k (hk_low j)).2)
  rw [sum_sub_distrib] at hsum_up hsum_low
  have hmain_eq : (∑ i : Fin p, ((k : ℝ) * α i * Real.log (k : ℝ) +
        (k : ℝ) * (α i * Real.log (α i) - α i) + stepShiftExp (α i) (a i) * Real.log (k : ℝ))) -
      (∑ j : Fin q, ((k : ℝ) * β j * Real.log (k : ℝ) +
        (k : ℝ) * (β j * Real.log (β j) - β j) + stepShiftExp (β j) (b j) * Real.log (k : ℝ))) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (k : ℝ)) =
      genWrightLogMain a α b β k := by
    simp only [genWrightLogMain, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    rw [log_genWrightRadius hα hβ, genWrightDelta_def, genWrightTheta]; ring
  rw [hlog_coeff, ← hmain_eq, abs_le]; dsimp only [C]
  constructor <;> linarith [(abs_le.mp hsum_up).1, (abs_le.mp hsum_up).2,
    (abs_le.mp hsum_low).1, (abs_le.mp hsum_low).2, (abs_le.mp hfac_log).1, (abs_le.mp hfac_log).2]

private lemma exists_norm_genWrightCoeff_le_exp (a : Fin p → ℂ) {α : Fin p → ℝ}
    (b : Fin q → ℂ) {β : Fin q → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ K₀,
      ‖genWrightCoeff a α b β k‖ ≤ Real.exp (genWrightLogMain a α b β k + C) := by
  by_cases hdeg : (∃ i : Fin p, α i = 0 ∧ Complex.Gamma (a i) = 0) ∨
      (∃ j : Fin q, β j = 0 ∧ Complex.Gamma (b j) = 0)
  · refine ⟨1, le_rfl, 0, le_rfl, fun k _ ↦ ?_⟩
    rcases hdeg with ⟨i, hiα, hiG⟩ | ⟨j, hjβ, hjG⟩
    · rw [genWrightCoeff, prod_eq_zero (mem_univ i) (by simp [hiα, hiG]), zero_div, zero_div,
        norm_zero]; exact (Real.exp_pos _).le
    · rw [genWrightCoeff, prod_eq_zero (mem_univ j) (by simp [hjβ, hjG]), div_zero, zero_div,
        norm_zero]; exact (Real.exp_pos _).le
  · push Not at hdeg
    obtain ⟨K₀, hK₀, C, hC, hbd⟩ := exists_abs_log_norm_genWrightCoeff_le a b hα hβ hdeg.1 hdeg.2
    refine ⟨K₀, hK₀, C, hC, fun k hk ↦ ?_⟩
    obtain ⟨hne, habs⟩ := hbd k hk
    rw [← Real.exp_log (norm_pos_iff.mpr hne)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).2])

private lemma summable_of_eventually_le_geom {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hev : ∀ᶠ k : ℕ in atTop, f k ≤ r ^ k) : Summable f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev; rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun k ↦ hf (k + N)) (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective N))

private lemma eventually_linear_add_log_le_mul_log {η : ℝ} (hη : 0 < η) (a b c : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      a * (k : ℝ) + b * Real.log (k : ℝ) + c ≤ η * (k : ℝ) * Real.log (k : ℝ) := by
  let L : ℝ := max a 0 + |b| + max c 0
  filter_upwards [eventually_ge_atTop (1 : ℕ), (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (L / η)] with k hk1 hlk
  dsimp only [Function.comp_apply] at hlk
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1'
  have hmain : L * (k : ℝ) ≤ η * (k : ℝ) * Real.log (k : ℝ) := by
    calc L * (k : ℝ) = (L / η) * (η * (k : ℝ)) := by field_simp [hη.ne']
      _ ≤ Real.log (k : ℝ) * (η * (k : ℝ)) := mul_le_mul_of_nonneg_right hlk (by positivity)
      _ = η * (k : ℝ) * Real.log (k : ℝ) := by ring
  have ha := mul_le_mul_of_nonneg_right (le_max_left a 0) hk_pos.le
  have hb : b * Real.log (k : ℝ) ≤ |b| * (k : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.log_nonneg hk1')).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hk_pos]) (abs_nonneg b))
  have hc := (le_max_left c 0).trans (le_mul_of_one_le_right (le_max_right c 0) hk1')
  dsimp only [L] at hmain; linarith

private lemma eventually_log_add_const_le_mul {η : ℝ} (hη : 0 < η) (b c : ℝ) :
    ∀ᶠ k : ℕ in atTop, b * Real.log (k : ℝ) + c ≤ η * (k : ℝ) := by
  have hlim : Tendsto (fun k : ℕ ↦ b * (Real.log (k : ℝ) / (k : ℝ)) + c / (k : ℝ))
      atTop (𝓝 0) := by
    simpa using (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).const_mul b).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually (gt_mem_nhds hη)] with k hk1 hsmall
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hm := mul_le_mul_of_nonneg_right hsmall.le hk_pos.le
  have heq : (b * (Real.log (k : ℝ) / (k : ℝ)) + c / (k : ℝ)) * (k : ℝ) =
      b * Real.log (k : ℝ) + c := by field_simp [hk_pos.ne']
  linarith

private lemma hasFPowerSeriesOnBall_genWright (a : Fin p → ℂ) (α : Fin p → ℝ)
    (b : Fin q → ℂ) (β : Fin q → ℝ) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hsum : ∀ s : ℝ≥0, (s : ℝ≥0∞) < r →
      Summable fun k : ℕ ↦ ‖genWrightTerm a α b β (s.val : ℂ) k‖) :
    HasFPowerSeriesOnBall (genWright p q a α b β)
      (FormalMultilinearSeries.ofScalars ℂ (genWrightCoeff a α b β)) 0 r := by
  let P := FormalMultilinearSeries.ofScalars ℂ (genWrightCoeff a α b β)
  have hrad : r ≤ P.radius := by
    refine le_of_forall_lt fun t ht ↦ ?_
    rcases eq_or_ne t ⊤ with rfl | _
    · exact absurd ht (not_lt_of_ge le_top)
    obtain ⟨s, hts, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    refine lt_of_lt_of_le hts (P.le_radius_of_summable_norm ((hsum s hsr).congr fun k ↦ ?_))
    dsimp only [P]
    rw [genWrightTerm_eq_coeff_mul_pow, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg s.val_nonneg]; rfl
  refine ((P.hasFPowerSeriesOnBall (hr0.trans_le hrad)).mono hr0 hrad).congr fun z _ ↦ ?_
  rw [FormalMultilinearSeries.sum, genWright_eq_tsum_genWrightTerm]
  exact tsum_congr fun k ↦ by
    dsimp only [P]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, genWrightTerm_eq_coeff_mul_pow,
      mul_comm]

section CriticalDisk

variable (a : Fin p → ℂ) {α : Fin p → ℝ} (b : Fin q → ℂ) {β : Fin q → ℝ} {z : ℂ}
  (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
include hα hβ

/-- Norm-summability of `genWrightTerm` on `‖z‖ < genWrightRadius α β` when `Δ = -1`. -/
theorem summable_norm_genWrightTerm_of_delta_eq_neg_one (hΔ : genWrightDelta α β = -1)
    (hz : ‖z‖ < genWrightRadius α β) : Summable fun k : ℕ ↦ ‖genWrightTerm a α b β z k‖ := by
  obtain ⟨K₀, _, C, _, hbd⟩ := exists_norm_genWrightCoeff_le_exp a b hα hβ
  let ρ : ℝ := genWrightRadius α β
  let r : ℝ := (‖z‖ + ρ) / 2
  have hr_pos : 0 < r := by dsimp only [r, ρ]; linarith [norm_nonneg z, genWrightRadius_pos hα hβ]
  let η : ℝ := Real.log ρ - Real.log r
  have hη : 0 < η := sub_pos.mpr (Real.log_lt_log hr_pos (by dsimp only [r]; linarith))
  have hΔ0 : genWrightDelta α β + 1 = 0 := by linarith
  refine summable_of_eventually_le_geom (fun _ ↦ norm_nonneg _) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith)) (r := Real.exp (-η / 2)) ?_
  filter_upwards [eventually_ge_atTop K₀,
    eventually_log_add_const_le_mul (half_pos hη) (genWrightTheta a α b β) C] with k hk hlin
  rw [genWrightTerm_eq_coeff_mul_pow, norm_mul, norm_pow]
  calc ‖genWrightCoeff a α b β k‖ * ‖z‖ ^ k
      ≤ Real.exp (genWrightLogMain a α b β k + C) * r ^ k :=
        mul_le_mul (hbd k hk) (pow_le_pow_left₀ (norm_nonneg z) (by dsimp only [r]; linarith) k)
          (by positivity) (by positivity)
    _ = Real.exp (-η * (k : ℝ) + (genWrightTheta a α b β * Real.log (k : ℝ) + C)) := by
        rw [← Real.rpow_natCast r, Real.rpow_def_of_pos hr_pos, ← Real.exp_add]
        dsimp only [genWrightLogMain, η, ρ]; rw [hΔ0]; ring_nf
    _ ≤ (Real.exp (-η / 2)) ^ k := by
        rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)

/-- `HasSum` for `Complex.genWright` on `‖z‖ < genWrightRadius α β` when
`genWrightDelta α β = -1`. -/
theorem hasSum_genWright_of_delta_eq_neg_one (hΔ : genWrightDelta α β = -1)
    (hz : ‖z‖ < genWrightRadius α β) :
    HasSum (genWrightTerm a α b β z) (genWright p q a α b β z) :=
  (summable_norm_genWrightTerm_of_delta_eq_neg_one a b hα hβ hΔ hz).of_norm.hasSum

/-- Analyticity of `Complex.genWright` on `Metric.ball 0 (genWrightRadius α β)` when `Δ = -1`. -/
theorem analyticOnNhd_genWright_ball (hΔ : genWrightDelta α β = -1) :
    AnalyticOnNhd ℂ (genWright p q a α b β) (Metric.ball 0 (genWrightRadius α β)) := by
  have hρ : 0 < genWrightRadius α β := genWrightRadius_pos hα hβ
  have hp := hasFPowerSeriesOnBall_genWright a α b β (r := ENNReal.ofReal (genWrightRadius α β))
    (ENNReal.ofReal_pos.mpr hρ) fun s hs ↦ by
      rw [← ENNReal.ofReal_coe_nnreal] at hs
      exact summable_norm_genWrightTerm_of_delta_eq_neg_one a b hα hβ hΔ
        (by simpa [Real.norm_of_nonneg s.val_nonneg] using (ENNReal.ofReal_lt_ofReal_iff hρ).mp hs)
  intro z hz; rw [Metric.mem_ball] at hz
  exact hp.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hz)

end CriticalDisk

/-- Boundary-circle norm-summability when `α i > 0`, `β j > 0`, `genWrightDelta α β = -1`,
`‖z‖ ≤ genWrightRadius α β`, and `1 / 2 < (genWrightExcess a b).re`. -/
theorem summable_norm_genWrightTerm_of_delta_eq_neg_one_le {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hΔ : genWrightDelta α β = -1) (hz : ‖z‖ ≤ genWrightRadius α β)
    (hμ : 1 / 2 < (genWrightExcess a b).re) : Summable fun k : ℕ ↦ ‖genWrightTerm a α b β z k‖ := by
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  have hβ0 : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  obtain ⟨K₀, hK₀, C, _, hbd⟩ := exists_norm_genWrightCoeff_le_exp a b hα0 hβ0
  have hρ : 0 < genWrightRadius α β := genWrightRadius_pos hα0 hβ0
  let s : ℝ := -((genWrightExcess a b).re + 1 / 2)
  have hp_sum : Summable fun k : ℕ ↦ Real.exp C * (k : ℝ) ^ s :=
    (Real.summable_nat_rpow.mpr (by dsimp only [s]; linarith)).mul_left (Real.exp C)
  have hθ := genWrightTheta_eq_neg_excess_sub_half a b hα hβ
  have hΔ0 : genWrightDelta α β + 1 = 0 := by linarith
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hp_sum.comp_injective (add_left_injective K₀))
  let k := n + K₀
  have hk : K₀ ≤ k := Nat.le_add_left K₀ n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hK₀.trans hk)
  dsimp only [Function.comp_apply]; rw [genWrightTerm_eq_coeff_mul_pow, norm_mul, norm_pow]
  calc ‖genWrightCoeff a α b β k‖ * ‖z‖ ^ k
      ≤ Real.exp (genWrightLogMain a α b β k + C) * (genWrightRadius α β) ^ k :=
        mul_le_mul (hbd k hk) (pow_le_pow_left₀ (norm_nonneg z) hz k)
          (by positivity) (by positivity)
    _ = Real.exp (C + s * Real.log (k : ℝ)) := by
        rw [← Real.rpow_natCast (genWrightRadius α β), Real.rpow_def_of_pos hρ, ← Real.exp_add]
        dsimp only [genWrightLogMain, s]; rw [hΔ0, hθ]; ring_nf
    _ = Real.exp C * (k : ℝ) ^ s := by
        rw [Real.exp_add, Real.rpow_def_of_pos hk_pos, mul_comm (Real.log (k : ℝ)) s]

/-- Boundary-circle `HasSum` when `α i > 0`, `β j > 0`, `Δ = -1`, `‖z‖ ≤ ρ`, and
`1 / 2 < μ.re`. -/
theorem hasSum_genWright_of_delta_eq_neg_one_le {a : Fin p → ℂ} {α : Fin p → ℝ}
    {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hΔ : genWrightDelta α β = -1) (hz : ‖z‖ ≤ genWrightRadius α β)
    (hμ : 1 / 2 < (genWrightExcess a b).re) :
    HasSum (genWrightTerm a α b β z) (genWright p q a α b β z) :=
  (summable_norm_genWrightTerm_of_delta_eq_neg_one_le hα hβ hΔ hz hμ).of_norm.hasSum

section Divergence

variable {a : Fin p → ℂ} {α : Fin p → ℝ} {b : Fin q → ℂ} {β : Fin q → ℝ} {z : ℂ}
  (ha : ∀ (k : ℕ) i (m : ℕ), a i + (α i : ℂ) * (k : ℂ) ≠ -(m : ℂ))
  (hb : ∀ (k : ℕ) j (m : ℕ), b j + (β j : ℂ) * (k : ℂ) ≠ -(m : ℂ))
  (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
include ha hb hα hβ

private lemma exists_log_norm_genWrightTerm_ge (hz : z ≠ 0) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ K₀, 0 < ‖genWrightTerm a α b β z k‖ ∧
      genWrightLogMain a α b β k + (k : ℝ) * Real.log ‖z‖ - C ≤
        Real.log ‖genWrightTerm a α b β z k‖ := by
  obtain ⟨K₀, hK₀, C, hC, hbd⟩ := exists_abs_log_norm_genWrightCoeff_le a b hα hβ
    (fun i hi ↦ Complex.Gamma_ne_zero fun m ↦ by simpa [hi] using ha 0 i m)
    (fun j hj ↦ Complex.Gamma_ne_zero fun m ↦ by simpa [hj] using hb 0 j m)
  refine ⟨K₀, hK₀, C, hC, fun k hk ↦ ?_⟩
  obtain ⟨hne, habs⟩ := hbd k hk
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpos : 0 < ‖genWrightTerm a α b β z k‖ := by
    rw [genWrightTerm_eq_coeff_mul_pow, norm_mul, norm_pow]
    exact mul_pos (norm_pos_iff.mpr hne) (pow_pos hz_pos k)
  refine ⟨hpos, ?_⟩
  rw [genWrightTerm_eq_coeff_mul_pow, norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hne) (pow_ne_zero k hz_pos.ne'), Real.log_pow]
  linarith [(abs_le.mp habs).1]

/-- Sub-critical divergence: `‖genWrightTerm a α b β z k‖ → ∞` when `Δ < -1` and `z ≠ 0`. -/
theorem tendsto_norm_genWrightTerm_atTop_of_delta_lt_neg_one (hΔ : genWrightDelta α β < -1)
    (hz : z ≠ 0) : Tendsto (fun k : ℕ ↦ ‖genWrightTerm a α b β z k‖) atTop atTop := by
  obtain ⟨K₀, _, C, _, hbd⟩ := exists_log_norm_genWrightTerm_ge ha hb hα hβ hz
  let η : ℝ := -(genWrightDelta α β + 1)
  have hη : 0 < η := by dsimp only [η]; linarith
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop' (half_pos hη)))
  filter_upwards [eventually_ge_atTop K₀, eventually_linear_add_log_le_mul_log hη
    (η / 2 - (genWrightDelta α β + 1 - Real.log (genWrightRadius α β) + Real.log ‖z‖))
    (-genWrightTheta a α b β) C] with k hk hdom
  obtain ⟨hterm_pos, hlow⟩ := hbd k hk
  rw [← Real.exp_log hterm_pos]
  refine Real.exp_le_exp.mpr ?_
  dsimp only [genWrightLogMain] at hlow; dsimp only [η] at hdom ⊢; linarith

/-- Sub-critical non-summability when `genWrightDelta α β < -1` and `z ≠ 0`. -/
theorem not_summable_genWrightTerm_of_delta_lt_neg_one (hΔ : genWrightDelta α β < -1)
    (hz : z ≠ 0) : ¬ Summable (genWrightTerm a α b β z) := fun hsum ↦
  not_tendsto_atTop_of_tendsto_nhds hsum.norm.tendsto_atTop_zero
    (tendsto_norm_genWrightTerm_atTop_of_delta_lt_neg_one ha hb hα hβ hΔ hz)

/-- Exterior-disk divergence: `‖genWrightTerm a α b β z k‖ → ∞` when `Δ = -1` and `ρ < ‖z‖`. -/
theorem tendsto_norm_genWrightTerm_atTop_of_radius_lt_norm (hΔ : genWrightDelta α β = -1)
    (hz : genWrightRadius α β < ‖z‖) :
    Tendsto (fun k : ℕ ↦ ‖genWrightTerm a α b β z k‖) atTop atTop := by
  have hρ : 0 < genWrightRadius α β := genWrightRadius_pos hα hβ
  obtain ⟨K₀, _, C, _, hbd⟩ := exists_log_norm_genWrightTerm_ge ha hb hα hβ
    (norm_ne_zero_iff.mp (hρ.trans hz).ne')
  let η : ℝ := Real.log ‖z‖ - Real.log (genWrightRadius α β)
  have hη : 0 < η := sub_pos.mpr (Real.log_lt_log hρ hz)
  have hΔ0 : genWrightDelta α β + 1 = 0 := by linarith
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop' (half_pos hη)))
  filter_upwards [eventually_ge_atTop K₀,
    eventually_log_add_const_le_mul (half_pos hη) (-genWrightTheta a α b β) C] with k hk hlin
  obtain ⟨hterm_pos, hlow⟩ := hbd k hk
  dsimp only [genWrightLogMain] at hlow; rw [hΔ0] at hlow; rw [← Real.exp_log hterm_pos]
  exact Real.exp_le_exp.mpr (by dsimp only [η] at hlin ⊢; linarith)

/-- Exterior-disk non-summability when `genWrightDelta α β = -1` and `genWrightRadius α β < ‖z‖`. -/
theorem not_summable_genWrightTerm_of_radius_lt_norm (hΔ : genWrightDelta α β = -1)
    (hz : genWrightRadius α β < ‖z‖) : ¬ Summable (genWrightTerm a α b β z) := fun hsum ↦
  not_tendsto_atTop_of_tendsto_nhds hsum.norm.tendsto_atTop_zero
    (tendsto_norm_genWrightTerm_atTop_of_radius_lt_norm ha hb hα hβ hΔ hz)

end Divergence

end Convergence

/-- Concrete boundary-circle sharpness witness (`p = 4`, `q = 1`) showing `0 < α i` cannot be
relaxed to `0 ≤ α i` on `‖z‖ = genWrightRadius α β` even when `1 / 2 < (genWrightExcess a b).re`. -/
theorem not_summable_genWrightTerm_boundary_counterexample :
    let a : Fin 4 → ℂ := ![1, 1 / 8, 1 / 8, 1 / 8]; let α : Fin 4 → ℝ := ![2, 0, 0, 0]
    let b : Fin 1 → ℂ := ![1 / 2]; let β : Fin 1 → ℝ := ![1]; let z : ℂ := 1 / 4
    (∀ i, 0 ≤ α i) ∧ (∀ j, 0 < β j) ∧
      (∀ (k : ℕ) i (m : ℕ), a i + (α i : ℂ) * (k : ℂ) ≠ -(m : ℂ)) ∧
      (∀ (k : ℕ) j (m : ℕ), b j + (β j : ℂ) * (k : ℂ) ≠ -(m : ℂ)) ∧
      genWrightDelta α β = -1 ∧ ‖z‖ = genWrightRadius α β ∧ 1 / 2 < (genWrightExcess a b).re ∧
      ¬ Summable (genWrightTerm a α b β z) ∧
      ¬ Summable fun k : ℕ ↦ ‖genWrightTerm a α b β z k‖ := by
  dsimp only
  have hnot : ¬ Summable (genWrightTerm (![1, 1 / 8, 1 / 8, 1 / 8] : Fin 4 → ℂ)
      ![2, 0, 0, 0] ![1 / 2] ![1] (1 / 4)) := by
    have hconst : ∀ k : ℕ, genWrightTerm (![1, 1 / 8, 1 / 8, 1 / 8] : Fin 4 → ℂ) ![2, 0, 0, 0]
        ![1 / 2] ![1] (1 / 4) k = Complex.Gamma (1 / 8) ^ 3 / (Real.sqrt π : ℂ) := fun k ↦ by
      have hdup := Complex.Gamma_mul_Gamma_add_half ((k : ℂ) + 1 / 2)
      rw [show (k : ℂ) + 1 / 2 + 1 / 2 = (k : ℂ) + 1 by ring,
        show (2 : ℂ) * ((k : ℂ) + 1 / 2) = 1 + 2 * (k : ℂ) by ring,
        show (1 : ℂ) - (1 + 2 * (k : ℂ)) = -((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_neg, cpow_natCast, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num,
        Complex.Gamma_nat_eq_factorial] at hdup
      have hGk_ne : Complex.Gamma ((k : ℂ) + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos
        (by rw [add_re, natCast_re]; norm_num; linarith [k.cast_nonneg (α := ℝ)])
      have hpi_ne : (Real.sqrt π : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
      rw [genWrightTerm_def, show (∏ i : Fin 4, Complex.Gamma
          ((![1, 1 / 8, 1 / 8, 1 / 8] : Fin 4 → ℂ) i +
            ((![2, 0, 0, 0] : Fin 4 → ℝ) i : ℂ) * (k : ℂ))) =
          Complex.Gamma (1 + 2 * (k : ℂ)) * Complex.Gamma (1 / 8) ^ 3 by
            rw [Fin.prod_univ_four]; norm_num; ring,
        show (∏ j : Fin 1, Complex.Gamma ((![1 / 2] : Fin 1 → ℂ) j +
          ((![1] : Fin 1 → ℝ) j : ℂ) * (k : ℂ))) = Complex.Gamma ((k : ℂ) + 1 / 2) by
            rw [Fin.prod_univ_one]; congr 1; norm_num; ring,
        one_div (4 : ℂ), inv_pow, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hGk_ne (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) hpi_ne]
      linear_combination Complex.Gamma (1 / 8 : ℂ) ^ 3 * hdup.symm
    have hne : Complex.Gamma (1 / 8 : ℂ) ^ 3 / (Real.sqrt π : ℂ) ≠ 0 :=
      div_ne_zero (pow_ne_zero 3 (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
        (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
    exact fun hsum ↦ hne (tendsto_nhds_unique ((funext hconst) ▸ hsum.tendsto_atTop_zero)
      tendsto_const_nhds).symm
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j; norm_num, ?_, ?_,
    by simp [genWrightDelta_def, Fin.sum_univ_four]; norm_num, ?_,
    by simp [genWrightExcess_def, Fin.sum_univ_four]; norm_num, hnot, fun hn ↦ hnot hn.of_norm⟩
  · intro k i m h; have hre := congrArg Complex.re h
    fin_cases i <;> simp at hre <;> linarith [k.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  · intro k j m h; have hre := congrArg Complex.re h
    fin_cases j; simp at hre; linarith [k.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  · rw [genWrightRadius_def, Fin.prod_univ_four, Fin.prod_univ_one]
    norm_num [show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast]

end Complex
