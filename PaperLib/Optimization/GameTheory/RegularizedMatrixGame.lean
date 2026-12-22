module

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Probability.MarkovChain.FiniteMixing

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Regularized Matrix Games, Saddle-Point Stability, and Entropic Strong Convexity

Two-player zero-sum matrix games regularized by convex and $\ell^1$-strongly convex penalties on
finite probability simplices: saddle-point existence and uniqueness, $\ell^1$ Lipschitz stability,
Fréchet differentiability and quadratic smoothness of the regularized minimax value, and Pinsker
$1$-strong convexity of shifted negative Shannon entropy.

## Main declarations

* `GameTheory.l1NormVec`, `GameTheory.l1NormVec_eq_two_mul_tvDistVec`,
  `GameTheory.abs_bilin_le_norm_mul_l1NormVec`, `GameTheory.convex_isProbDist`,
  `GameTheory.isCompact_isProbDist`: simplex geometry, $\ell^1$ vector norm, and bilinear bounds.
* `GameTheory.regMatrixPayoff`, `GameTheory.regMatrixValue`, `GameTheory.regMatrixSaddle`,
  `GameTheory.mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_regMatrixPayoff`,
  `GameTheory.existsUnique_isSaddlePointOn_regMatrixPayoff`: regularized payoff, minimax value,
  quadratic growth, and unique saddle-point selector.
* `GameTheory.l1NormVec_saddle_sub_le`, `GameTheory.l1NormVec_regMatrixSaddle_sub_le`,
  `GameTheory.regMatrixValue_mono`, `GameTheory.abs_regMatrixValue_sub_le`: $(2 / (\mu \tau))$
  $\ell^1$ Lipschitz stability, monotonicity, and $1$-Lipschitz value bound.
* `GameTheory.regMatrixGradCLM`, `GameTheory.abs_regMatrixValue_sub_linear_le`,
  `GameTheory.hasFDerivAt_regMatrixValue`, `GameTheory.differentiableAt_regMatrixValue`,
  `GameTheory.fderiv_regMatrixValue`: Fréchet derivative and quadratic smoothness.
* `GameTheory.shiftedNegEntropy`, `GameTheory.continuous_shiftedNegEntropy`,
  `GameTheory.shiftedNegEntropy_nonneg`, `GameTheory.shiftedNegEntropy_eq_zero_iff`,
  `GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy`: shifted negative Shannon entropy
  and Pinsker $1$-strong convexity wrt `l1NormVec`.
* `GameTheory.regMatrixSaddle_matchingPennies_fin_two`,
  `GameTheory.exists_nontrivial_unique_regMatrixSaddle`,
  `GameTheory.exists_distinct_isSaddlePointOn_regMatrixPayoff_zero_tau_fin_two`: `Fin 2` witnesses.

## References

* Fathima Zarin Faizal, Asuman Ozdaglar, Martin J. Wainwright, *Finite-Sample Guarantees for
  Learning Dynamics in Zero-Sum Polymatrix Games*, arXiv:2407.20128 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology ProbabilityTheory MeasureTheory InformationTheory
open scoped BigOperators ENNReal Matrix.Norms.Elementwise

namespace GameTheory

/-! ### 1. Simplex geometry, $\ell^1$ vector norm, and bilinear bounds -/

section SimplexAndL1Norm
variable {A B : Type*} [Fintype A]

private lemma setOf_isProbDist_eq_range :
    {p : A → ℝ | IsProbDist p} = Set.range (fun t : Convexity.StdSimplex ℝ A ↦ ⇑t.weights) := by
  ext p; exact isProbDist_iff_mem_stdSimplex

/-- The probability simplex `{p : A → ℝ | IsProbDist p}` is convex over `ℝ`. -/
theorem convex_isProbDist : Convex ℝ {p : A → ℝ | IsProbDist p} := by
  rw [setOf_isProbDist_eq_range]; exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ A

/-- The probability simplex `{p : A → ℝ | IsProbDist p}` is compact. -/
theorem isCompact_isProbDist : IsCompact {p : A → ℝ | IsProbDist p} := by
  rw [setOf_isProbDist_eq_range]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous

/-- The probability simplex `{p : A → ℝ | IsProbDist p}` is closed. -/
theorem isClosed_isProbDist : IsClosed {p : A → ℝ | IsProbDist p} := isCompact_isProbDist.isClosed

/-- On a nonempty finite type `A`, `fun _ ↦ (Fintype.card A : ℝ)⁻¹` satisfies `IsProbDist`. -/
theorem isProbDist_uniform [Nonempty A] : IsProbDist (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) :=
  isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩

/-- On a nonempty finite type `A`, `{p : A → ℝ | IsProbDist p}` is nonempty. -/
theorem nonempty_isProbDist [Nonempty A] : {p : A → ℝ | IsProbDist p}.Nonempty :=
  ⟨fun _ ↦ (Fintype.card A : ℝ)⁻¹, isProbDist_uniform⟩

/-- The $\ell^1$ norm $\sum_{a \in A} |v(a)|$ of a real vector $v : A \to \mathbb{R}$. -/
def l1NormVec (v : A → ℝ) : ℝ := ∑ a, |v a|

/-- Definitional equality for `l1NormVec`. -/
theorem l1NormVec_def : l1NormVec (A := A) = fun v ↦ ∑ a, |v a| := rfl

@[grind =] theorem l1NormVec_apply (v : A → ℝ) : l1NormVec v = ∑ a, |v a| := rfl

/-- `l1NormVec v` is nonnegative for every `v : A → ℝ`. -/
theorem l1NormVec_nonneg (v : A → ℝ) : 0 ≤ l1NormVec v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =] theorem l1NormVec_zero : l1NormVec (0 : A → ℝ) = 0 := by simp [l1NormVec_apply]

@[simp, grind =] theorem l1NormVec_neg (v : A → ℝ) : l1NormVec (-v) = l1NormVec v := by
  simp [l1NormVec_apply]

/-- Homogeneous scaling `l1NormVec (c • v) = |c| * l1NormVec v`. -/
theorem l1NormVec_smul (c : ℝ) (v : A → ℝ) : l1NormVec (c • v) = |c| * l1NormVec v := by
  simp only [l1NormVec_apply, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Symmetry `l1NormVec (u - v) = l1NormVec (v - u)`. -/
theorem l1NormVec_sub_comm (u v : A → ℝ) : l1NormVec (u - v) = l1NormVec (v - u) :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- Triangle inequality `l1NormVec (u + v) ≤ l1NormVec u + l1NormVec v`. -/
theorem l1NormVec_add_le (u v : A → ℝ) : l1NormVec (u + v) ≤ l1NormVec u + l1NormVec v := by
  simp only [l1NormVec_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

@[simp, grind =] theorem l1NormVec_eq_zero_iff {v : A → ℝ} : l1NormVec v = 0 ↔ v = 0 := by
  rw [l1NormVec_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun a ↦ abs_eq_zero.mp (h a (Finset.mem_univ a)), by rintro rfl _ _; simp⟩

/-- Every probability distribution `p` on `A` has `l1NormVec p = 1`. -/
theorem l1NormVec_of_isProbDist {p : A → ℝ} (hp : IsProbDist p) : l1NormVec p = 1 := by
  rw [l1NormVec_apply, ← hp.sum_eq_one]
  exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hp.nonneg a)

/-- Exact bridge `l1NormVec (p - q) = 2 * tvDistVec p q` to `ProbabilityTheory.tvDistVec`. -/
theorem l1NormVec_eq_two_mul_tvDistVec (p q : A → ℝ) : l1NormVec (p - q) = 2 * tvDistVec p q := by
  rw [l1NormVec_apply, tvDistVec_apply]; simp only [Pi.sub_apply]; ring

/-- Hölder vector pairing bound `|∑ a, v a * w a| ≤ l1NormVec v * ‖w‖`. -/
theorem abs_sum_mul_le_l1NormVec_mul_norm (v w : A → ℝ) : |∑ a, v a * w a| ≤ l1NormVec v * ‖w‖ :=
  calc |∑ a, v a * w a| ≤ ∑ a, |v a| * |w a| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ a, |v a| * ‖w‖ := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (Real.norm_eq_abs (w a) ▸ norm_le_pi_norm w a) (abs_nonneg _)
    _ = l1NormVec v * ‖w‖ := by rw [← Finset.sum_mul, l1NormVec_apply]

/-- General bilinear $\ell^1$--$\ell^\infty$ bound for `Matrix A B ℝ`. -/
theorem abs_bilin_le_norm_mul_l1NormVec [Fintype B] (M : Matrix A B ℝ) (u : A → ℝ) (v : B → ℝ) :
    |∑ a, ∑ b, u a * M a b * v b| ≤ ‖M‖ * (l1NormVec u * l1NormVec v) :=
  calc |∑ a, ∑ b, u a * M a b * v b| ≤ ∑ a, ∑ b, |u a * M a b * v b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a, ∑ b, |u a| * ‖M‖ * |v b| := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.norm_eq_abs (M a b) ▸ Matrix.norm_apply_le_norm M) (abs_nonneg _)) (abs_nonneg _)
    _ = ‖M‖ * (l1NormVec u * l1NormVec v) := by
        rw [l1NormVec_apply, l1NormVec_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Simplex-weighted right-difference bilinear bound when `IsProbDist p`. -/
theorem abs_bilin_sub_right_le [Fintype B] (M : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    (q₁ q₂ : B → ℝ) :
    |∑ a, ∑ b, p a * M a b * (q₁ b - q₂ b)| ≤ ‖M‖ * l1NormVec (q₁ - q₂) := by
  simpa only [Pi.sub_apply, l1NormVec_of_isProbDist hp, one_mul] using
    abs_bilin_le_norm_mul_l1NormVec M p (q₁ - q₂)

/-- Simplex-weighted left-difference bilinear bound when `IsProbDist q`. -/
theorem abs_bilin_sub_left_le [Fintype B] (M : Matrix A B ℝ) (p₁ p₂ : A → ℝ)
    {q : B → ℝ} (hq : IsProbDist q) :
    |∑ a, ∑ b, (p₁ a - p₂ a) * M a b * q b| ≤ ‖M‖ * l1NormVec (p₁ - p₂) := by
  simpa only [Pi.sub_apply, l1NormVec_of_isProbDist hq, mul_one] using
    abs_bilin_le_norm_mul_l1NormVec M (p₁ - p₂) q

/-- Doubly simplex-weighted bilinear bound `|∑ a, ∑ b, p a * M a b * q b| ≤ ‖M‖`. -/
theorem abs_bilin_le_norm [Fintype B] (M : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    {q : B → ℝ} (hq : IsProbDist q) : |∑ a, ∑ b, p a * M a b * q b| ≤ ‖M‖ := by
  simpa only [l1NormVec_of_isProbDist hp, l1NormVec_of_isProbDist hq, mul_one] using
    abs_bilin_le_norm_mul_l1NormVec M p q
end SimplexAndL1Norm

/-! ### 2. Quadratic growth for `TauCeti.IsStronglyConvexWrt` at constrained extrema -/

section QuadraticGrowth
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Quadratic growth at constrained minimizers**: if `f` is `σ`-strongly convex on `s` wrt an
even gauge `normFn` and `xStar ∈ s` minimizes `f` on `s`, then
`(σ / 2) * (normFn (y - xStar)) ^ 2 ≤ f y - f xStar` for every `y ∈ s`. -/
theorem mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn
    {s : Set E} {normFn : E → ℝ} {σ : ℝ} {f : E → ℝ} {xStar y : E}
    (hf : TauCeti.IsStronglyConvexWrt s normFn σ f) (heven : ∀ v, normFn (-v) = normFn v)
    (hx : xStar ∈ s) (hmin : IsMinOn f s xStar) (hy : y ∈ s) :
    (σ / 2) * (normFn (y - xStar)) ^ 2 ≤ f y - f xStar := by
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * ((σ / 2) * (normFn (y - xStar)) ^ 2) ≤ f y - f xStar := fun t ht ↦ by
    have hmin_t : f xStar ≤ f ((1 - t) • xStar + t • y) :=
      hmin (hf.convex hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t))
    have hsc := hf.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show normFn (xStar - y) = normFn (y - xStar) by rw [← neg_sub y xStar, heven]] at hsc
    exact le_of_mul_le_mul_left (by linarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((σ / 2) * (normFn (y - xStar)) ^ 2))
      (𝓝[>] 0) (𝓝 ((1 - 0) * ((σ / 2) * (normFn (y - xStar)) ^ 2))) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt
  linarith [le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)]

/-- Concave counterpart of `mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn` at constrained maximizers
when `-g` is `σ`-strongly convex on `s`. -/
theorem mul_sq_le_sub_of_isStronglyConvexWrt_neg_isMaxOn
    {s : Set E} {normFn : E → ℝ} {σ : ℝ} {g : E → ℝ} {yStar y : E}
    (hg : TauCeti.IsStronglyConvexWrt s normFn σ (fun z ↦ -g z))
    (heven : ∀ v, normFn (-v) = normFn v)
    (hyStar : yStar ∈ s) (hmax : IsMaxOn g s yStar) (hy : y ∈ s) :
    (σ / 2) * (normFn (y - yStar)) ^ 2 ≤ g yStar - g y := by
  have hmin : IsMinOn (fun z ↦ -g z) s yStar := fun _ hz ↦ neg_le_neg (hmax hz)
  linarith [mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn hg heven hyStar hmin hy]
end QuadraticGrowth

/-! ### 3. Regularized matrix game payoff, minimax value, and saddle points -/

section RegularizedPayoffDefs
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Regularized matrix game payoff
$f_{\tau, M}(p, q) = \sum_{a \in A} \sum_{b \in B} p(a) M_{ab} q(b) + \tau w_A(p) - \tau w_B(q)$. -/
def regMatrixPayoff (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (τ : ℝ)
    (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q

/-- Definitional equality for `regMatrixPayoff`. -/
theorem regMatrixPayoff_def (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (τ : ℝ) (M : Matrix A B ℝ) :
    regMatrixPayoff wA wB τ M =
      fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q := rfl

@[grind =] theorem regMatrixPayoff_apply (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (τ : ℝ)
    (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    regMatrixPayoff wA wB τ M p q = (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q := rfl

@[simp, grind =] theorem regMatrixPayoff_zero_tau (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ)
    (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    regMatrixPayoff wA wB 0 M p q = ∑ a, ∑ b, p a * M a b * q b := by simp [regMatrixPayoff_apply]

/-- Regularized matrix game minimax value
$\Phi_\tau(M) = \inf_{p \in \Delta_A} \sup_{q \in \Delta_B} f_{\tau, M}(p, q)$. -/
noncomputable def regMatrixValue (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (τ : ℝ)
    (M : Matrix A B ℝ) : ℝ :=
  minimaxValue {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M)

/-- Definitional equality for `regMatrixValue`. -/
theorem regMatrixValue_def (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (τ : ℝ) (M : Matrix A B ℝ) :
    regMatrixValue wA wB τ M =
      minimaxValue {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) := rfl

/-- Canonical saddle-point selector choosing a feasible saddle point of `regMatrixPayoff wA wB τ M`
on `Δ_A × Δ_B` whenever one exists (and `(0, 0)` otherwise). -/
noncomputable def regMatrixSaddle (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (τ : ℝ)
    (M : Matrix A B ℝ) : (A → ℝ) × (B → ℝ) := by
  classical
  exact if h : ∃ pq : (A → ℝ) × (B → ℝ), IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) pq.1 pq.2
    then Classical.choose h else (0, 0)
end RegularizedPayoffDefs

section RegularizedSaddleAndStability
variable {A B : Type*} [Fintype A] [Fintype B] {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
private lemma regMatrixPayoff_sub_matrix (τ : ℝ) (M M' : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    regMatrixPayoff wA wB τ M p q - regMatrixPayoff wA wB τ M' p q =
      ∑ a, ∑ b, p a * (M - M') a b * q b := by
  simp only [regMatrixPayoff_apply, Matrix.sub_apply]
  have h : (∑ a, ∑ b, p a * M a b * q b) - (∑ a, ∑ b, p a * M' a b * q b) =
      ∑ a, ∑ b, p a * (M a b - M' a b) * q b := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma continuousOn_uncurry_regMatrixPayoff (τ : ℝ) (M : Matrix A B ℝ)
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q}) :
    ContinuousOn (Function.uncurry (regMatrixPayoff wA wB τ M))
      ({p | IsProbDist p} ×ˢ {q | IsProbDist q}) := by
  have hbilin : Continuous (fun pq : (A → ℝ) × (B → ℝ) ↦
      ∑ a, ∑ b, pq.1 a * M a b * pq.2 b) := by fun_prop
  refine (hbilin.continuousOn.add (continuousOn_const.mul ?_)).sub (continuousOn_const.mul ?_)
  · exact hwA_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1
  · exact hwB_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2

private lemma isStronglyConvexWrt_affine_congr {C : Type*} [Fintype C] {w f : (C → ℝ) → ℝ}
    {μ τ : ℝ} (hτ : 0 ≤ τ)
    (hw : TauCeti.IsStronglyConvexWrt {x : C → ℝ | IsProbDist x} l1NormVec μ w)
    (v : C → ℝ) (c : ℝ) (heq : ∀ x, (∑ i, v i * x i) + c + τ * w x = f x) :
    TauCeti.IsStronglyConvexWrt {x : C → ℝ | IsProbDist x} l1NormVec (τ * μ) f := by
  let L : (C → ℝ) →ₗ[ℝ] ℝ := ∑ i : C, v i • LinearMap.proj i
  have haff : TauCeti.IsStronglyConvexWrt {x : C → ℝ | IsProbDist x} l1NormVec 0
      (fun x ↦ (∑ i, v i * x i) + c) :=
    TauCeti.isStronglyConvexWrt_zero_iff.mpr <|
      ((L.convexOn convex_isProbDist).add_const c).congr fun x _ ↦ by
        simp only [L, Pi.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul]
  have h := haff.add (hw.const_mul hτ); rw [zero_add] at h
  exact ⟨h.1, fun x hx y hy a b ha hb hab ↦ by simpa only [heq] using h.2 hx hy ha hb hab⟩

private lemma isStronglyConvexWrt_regMatrixPayoff_left {μ τ : ℝ} (hτ : 0 ≤ τ) (M : Matrix A B ℝ)
    (hwA : TauCeti.IsStronglyConvexWrt {p | IsProbDist p} l1NormVec μ wA) (q : B → ℝ) :
    TauCeti.IsStronglyConvexWrt {p | IsProbDist p} l1NormVec (τ * μ)
      (fun p ↦ regMatrixPayoff wA wB τ M p q) :=
  isStronglyConvexWrt_affine_congr hτ hwA (fun a ↦ ∑ b, M a b * q b) (-τ * wB q) fun z ↦ by
    rw [regMatrixPayoff_apply]
    have hs : ∑ i, (∑ j, M i j * q j) * z i = ∑ i, ∑ j, z i * M i j * q j :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

private lemma isStronglyConvexWrt_neg_regMatrixPayoff_right {μ τ : ℝ} (hτ : 0 ≤ τ)
    (M : Matrix A B ℝ)
    (hwB : TauCeti.IsStronglyConvexWrt {q | IsProbDist q} l1NormVec μ wB) (p : A → ℝ) :
    TauCeti.IsStronglyConvexWrt {q | IsProbDist q} l1NormVec (τ * μ)
      (fun q ↦ -regMatrixPayoff wA wB τ M p q) :=
  isStronglyConvexWrt_affine_congr hτ hwB (fun b ↦ -(∑ a, p a * M a b)) (-τ * wA p) fun z ↦ by
    rw [regMatrixPayoff_apply]
    have hs : ∑ j, -(∑ i, p i * M i j) * z j = -(∑ i, ∑ j, p i * M i j * z j) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_mul, Finset.sum_mul]
    linarith

/-- At any saddle point `(p, q)` of `regMatrixPayoff wA wB τ M`, both `maximinValue` and
`regMatrixValue` equal `regMatrixPayoff wA wB τ M p q`. -/
theorem maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
    {τ : ℝ} {M : Matrix A B ℝ} {p : A → ℝ} {q : B → ℝ}
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q}) (hp : IsProbDist p) (hq : IsProbDist q)
    (hsaddle : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff wA wB τ M) p q) :
    maximinValue {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) =
        regMatrixPayoff wA wB τ M p q ∧
      regMatrixPayoff wA wB τ M p q = regMatrixValue wA wB τ M :=
  maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_isProbDist isCompact_isProbDist
    (continuousOn_uncurry_regMatrixPayoff τ M hwA_cont hwB_cont) hp hq hsaddle

section ContinuousConvexSaddle
variable [Nonempty A] [Nonempty B] {τ : ℝ} (hτ : 0 ≤ τ) (M : Matrix A B ℝ)
  (hwA_cont : ContinuousOn wA {p | IsProbDist p}) (hwB_cont : ContinuousOn wB {q | IsProbDist q})
  (hwA_conv : ConvexOn ℝ {p | IsProbDist p} wA) (hwB_conv : ConvexOn ℝ {q | IsProbDist q} wB)
include hτ hwA_cont hwB_cont hwA_conv hwB_conv
/-- **Saddle-point existence and strong minimax duality for regularized matrix games**: for
`0 ≤ τ` and continuous convex `wA`, `wB`, `regMatrixPayoff wA wB τ M` admits a saddle point
attaining both `maximinValue` and `regMatrixValue`. -/
theorem exists_isSaddlePointOn_and_value_regMatrixPayoff :
    ∃ p ∈ {p : A → ℝ | IsProbDist p}, ∃ q ∈ {q : B → ℝ | IsProbDist q},
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q ∧
        maximinValue {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) =
          regMatrixPayoff wA wB τ M p q ∧
        regMatrixPayoff wA wB τ M p q = regMatrixValue wA wB τ M := by
  refine exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
    nonempty_isProbDist isCompact_isProbDist nonempty_isProbDist isCompact_isProbDist
    (continuousOn_uncurry_regMatrixPayoff τ M hwA_cont hwB_cont) (fun q _ ↦ ?_) (fun p _ ↦ ?_)
  · have hsc := isStronglyConvexWrt_regMatrixPayoff_left (wB := wB) hτ M
      (TauCeti.isStronglyConvexWrt_zero_iff.mpr hwA_conv) q
    rw [mul_zero] at hsc; exact (TauCeti.isStronglyConvexWrt_zero_iff.mp hsc).quasiconvexOn
  · have hsc := isStronglyConvexWrt_neg_regMatrixPayoff_right (wA := wA) hτ M
      (TauCeti.isStronglyConvexWrt_zero_iff.mpr hwB_conv) p
    rw [mul_zero] at hsc
    exact (neg_convexOn_iff.mp (TauCeti.isStronglyConvexWrt_zero_iff.mp hsc)).quasiconcaveOn

/-- Saddle-point existence for `regMatrixPayoff wA wB τ M` under `0 ≤ τ` and continuous convex
`wA`, `wB`. -/
theorem exists_isSaddlePointOn_regMatrixPayoff :
    ∃ p ∈ {p : A → ℝ | IsProbDist p}, ∃ q ∈ {q : B → ℝ | IsProbDist q},
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q := by
  obtain ⟨p, hp, q, hq, hs, -⟩ :=
    exists_isSaddlePointOn_and_value_regMatrixPayoff hτ M hwA_cont hwB_cont hwA_conv hwB_conv
  exact ⟨p, hp, q, hq, hs⟩

/-- Strong minimax duality `maximinValue = regMatrixValue` under `0 ≤ τ` and continuous convex
`wA`, `wB`. -/
theorem maximinValue_eq_regMatrixValue :
    maximinValue {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) =
      regMatrixValue wA wB τ M := by
  obtain ⟨_, _, _, _, _, h₁, h₂⟩ :=
    exists_isSaddlePointOn_and_value_regMatrixPayoff hτ M hwA_cont hwB_cont hwA_conv hwB_conv
  exact h₁.trans h₂

/-- Specification of `regMatrixSaddle` under `0 ≤ τ` and continuous convex `wA`, `wB`. -/
theorem regMatrixSaddle_spec :
    IsProbDist (regMatrixSaddle wA wB τ M).1 ∧ IsProbDist (regMatrixSaddle wA wB τ M).2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M)
        (regMatrixSaddle wA wB τ M).1 (regMatrixSaddle wA wB τ M).2 := by
  classical
  obtain ⟨p, hp, q, hq, hs⟩ :=
    exists_isSaddlePointOn_regMatrixPayoff hτ M hwA_cont hwB_cont hwA_conv hwB_conv
  have hex : ∃ pq : (A → ℝ) × (B → ℝ), IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (regMatrixPayoff wA wB τ M) pq.1 pq.2 := ⟨(p, q), hp, hq, hs⟩
  have hsel : regMatrixSaddle wA wB τ M = Classical.choose hex := by
    simp only [regMatrixSaddle, hex, ↓reduceDIte]
  rw [hsel]; exact Classical.choose_spec hex

/-- First component of `regMatrixSaddle` lies in the simplex under continuous convex penalties. -/
theorem regMatrixSaddle_mem_fst : IsProbDist (regMatrixSaddle wA wB τ M).1 :=
  (regMatrixSaddle_spec hτ M hwA_cont hwB_cont hwA_conv hwB_conv).1

/-- Second component of `regMatrixSaddle` lies in the simplex under continuous convex penalties. -/
theorem regMatrixSaddle_mem_snd : IsProbDist (regMatrixSaddle wA wB τ M).2 :=
  (regMatrixSaddle_spec hτ M hwA_cont hwB_cont hwA_conv hwB_conv).2.1

/-- `regMatrixSaddle` is a saddle point on `Δ_A × Δ_B` under continuous convex penalties. -/
theorem regMatrixSaddle_isSaddlePointOn :
    IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M)
      (regMatrixSaddle wA wB τ M).1 (regMatrixSaddle wA wB τ M).2 :=
  (regMatrixSaddle_spec hτ M hwA_cont hwB_cont hwA_conv hwB_conv).2.2

/-- `regMatrixPayoff` evaluated at `regMatrixSaddle` equals `regMatrixValue`. -/
theorem regMatrixSaddle_payoff_eq_regMatrixValue :
    regMatrixPayoff wA wB τ M (regMatrixSaddle wA wB τ M).1 (regMatrixSaddle wA wB τ M).2 =
      regMatrixValue wA wB τ M := by
  obtain ⟨hp, hq, hs⟩ := regMatrixSaddle_spec hτ M hwA_cont hwB_cont hwA_conv hwB_conv
  exact (maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn hwA_cont hwB_cont hp hq hs).2
end ContinuousConvexSaddle

private lemma mul_sq_add_sq_le_regMatrixPayoff_sub {μ τ : ℝ} (hτ : 0 ≤ τ) {M : Matrix A B ℝ}
    (hwA_sc : TauCeti.IsStronglyConvexWrt {p | IsProbDist p} l1NormVec μ wA)
    (hwB_sc : TauCeti.IsStronglyConvexWrt {q | IsProbDist q} l1NormVec μ wB)
    {p p' : A → ℝ} {q q' : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hp' : IsProbDist p') (hq' : IsProbDist q')
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q) :
    (μ * τ / 2) * (l1NormVec (p - p') ^ 2 + l1NormVec (q - q') ^ 2) ≤
      regMatrixPayoff wA wB τ M p' q - regMatrixPayoff wA wB τ M p q' := by
  have hp_q := mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn
    (isStronglyConvexWrt_regMatrixPayoff_left (wB := wB) hτ M hwA_sc q)
    l1NormVec_neg hp (fun x hx ↦ hs x hx q hq) hp'
  have hq_q := mul_sq_le_sub_of_isStronglyConvexWrt_neg_isMaxOn
    (isStronglyConvexWrt_neg_regMatrixPayoff_right (wA := wA) hτ M hwB_sc p)
    l1NormVec_neg hq (fun y hy ↦ hs p hp y hy) hq'
  rw [l1NormVec_sub_comm p' p] at hp_q; rw [l1NormVec_sub_comm q' q] at hq_q; linarith

section StronglyConvexSaddle
variable {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
  (hwA_sc : TauCeti.IsStronglyConvexWrt {p | IsProbDist p} l1NormVec μ wA)
  (hwB_sc : TauCeti.IsStronglyConvexWrt {q | IsProbDist q} l1NormVec μ wB)
include hμ hτ hwA_sc hwB_sc

/-- **Uniqueness of saddle points under $\ell^1$ strong convexity**: for `0 < μ`, `0 < τ`, and
`μ`-strongly convex `wA`, `wB` wrt `l1NormVec`, any two feasible saddle points coincide. -/
theorem eq_of_isSaddlePointOn_regMatrixPayoff {M : Matrix A B ℝ} {p₁ p₂ : A → ℝ} {q₁ q₂ : B → ℝ}
    (hp₁ : IsProbDist p₁) (hq₁ : IsProbDist q₁) (hp₂ : IsProbDist p₂) (hq₂ : IsProbDist q₂)
    (hs₁ : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff wA wB τ M) p₁ q₁)
    (hs₂ : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff wA wB τ M) p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hquad := mul_sq_add_sq_le_regMatrixPayoff_sub hτ.le hwA_sc hwB_sc hp₁ hq₁ hp₂ hq₂ hs₁
  have hpos : 0 < μ * τ / 2 := by positivity
  have hsum_le : l1NormVec (p₁ - p₂) ^ 2 + l1NormVec (q₁ - q₂) ^ 2 ≤ 0 := by
    nlinarith [hs₂ p₁ hp₁ q₁ hq₁]
  have hsq_p := sq_nonneg (l1NormVec (p₁ - p₂)); have hsq_q := sq_nonneg (l1NormVec (q₁ - q₂))
  exact ⟨sub_eq_zero.mp (l1NormVec_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linarith))),
    sub_eq_zero.mp (l1NormVec_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linarith)))⟩

/-- **Existence and uniqueness of the regularized saddle point**: for `0 < μ`, `0 < τ`, and
continuous `μ`-strongly convex `wA`, `wB`, `f_{τ, M}` admits a unique feasible saddle point. -/
theorem existsUnique_isSaddlePointOn_regMatrixPayoff [Nonempty A] [Nonempty B] (M : Matrix A B ℝ)
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q}) :
    ∃! pq : (A → ℝ) × (B → ℝ), IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (regMatrixPayoff wA wB τ M) pq.1 pq.2 := by
  obtain ⟨p, hp, q, hq, hs⟩ := exists_isSaddlePointOn_regMatrixPayoff hτ.le M
    hwA_cont hwB_cont (hwA_sc.convexOn hμ.le) (hwB_sc.convexOn hμ.le)
  refine ⟨(p, q), ⟨hp, hq, hs⟩, fun ⟨p', q'⟩ ⟨hp', hq', hs'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_isSaddlePointOn_regMatrixPayoff hμ hτ hwA_sc hwB_sc
    hp' hq' hp hq hs' hs
  rfl

/-- Under $\ell^1$ strong convexity, any feasible saddle point equals `regMatrixSaddle`. -/
theorem regMatrixSaddle_eq_of_isSaddlePointOn {M : Matrix A B ℝ}
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q})
    {p : A → ℝ} {q : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q) :
    regMatrixSaddle wA wB τ M = (p, q) := by
  have : Nonempty A := hp.nonempty; have : Nonempty B := hq.nonempty
  obtain ⟨hpS, hqS, hsS⟩ := regMatrixSaddle_spec hτ.le M hwA_cont hwB_cont
    (hwA_sc.convexOn hμ.le) (hwB_sc.convexOn hμ.le)
  obtain ⟨h₁, h₂⟩ := eq_of_isSaddlePointOn_regMatrixPayoff hμ hτ hwA_sc hwB_sc hpS hqS hp hq hsS hs
  exact Prod.ext h₁ h₂

/-! ### 4. Lipschitz stability of saddle points and value monotonicity/non-expansiveness -/

/-- **Lipschitz stability of regularized matrix-game saddle points**: for `0 < μ`, `0 < τ`, and
`μ`-strongly convex `wA`, `wB`, saddle points `(p, q)`, `(p', q')` of `f_{τ, M}`, `f_{τ, M'}`
satisfy `l1NormVec (p - p') + l1NormVec (q - q') ≤ (2 / (μ * τ)) * ‖M - M'‖`. -/
theorem l1NormVec_saddle_sub_le {M M' : Matrix A B ℝ} {p p' : A → ℝ} {q q' : B → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp' : IsProbDist p') (hq' : IsProbDist q')
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q)
    (hs' : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff wA wB τ M') p' q') :
    l1NormVec (p - p') + l1NormVec (q - q') ≤ (2 / (μ * τ)) * ‖M - M'‖ := by
  have h1 := mul_sq_add_sq_le_regMatrixPayoff_sub hτ.le hwA_sc hwB_sc hp hq hp' hq' hs
  have h2 := mul_sq_add_sq_le_regMatrixPayoff_sub hτ.le hwA_sc hwB_sc hp' hq' hp hq hs'
  rw [l1NormVec_sub_comm p' p, l1NormVec_sub_comm q' q] at h2
  have hcancel : (regMatrixPayoff wA wB τ M p' q - regMatrixPayoff wA wB τ M' p' q) +
        (regMatrixPayoff wA wB τ M' p q' - regMatrixPayoff wA wB τ M p q') =
      (∑ a, ∑ b, (p' a - p a) * (M - M') a b * q b) +
        (∑ a, ∑ b, p a * (M - M') a b * (q b - q' b)) := by
    rw [regMatrixPayoff_sub_matrix, ← neg_sub (regMatrixPayoff wA wB τ M p q'),
      regMatrixPayoff_sub_matrix]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb₁ : |∑ a, ∑ b, (p' a - p a) * (M - M') a b * q b| ≤ ‖M - M'‖ * l1NormVec (p - p') :=
    l1NormVec_sub_comm p p' ▸ abs_bilin_sub_left_le (M - M') p' p hq
  have hb₂ := abs_bilin_sub_right_le (M - M') hp q q'
  set u := l1NormVec (p - p'); set v := l1NormVec (q - q')
  have hμτ : 0 < μ * τ := mul_pos hμ hτ
  have hS_sq : (μ * τ / 2) * (u + v) ^ 2 ≤ ‖M - M'‖ * (u + v) := by
    have hquad_le : μ * τ * (u ^ 2 + v ^ 2) ≤ ‖M - M'‖ * (u + v) := by
      linarith [le_abs_self (∑ a, ∑ b, (p' a - p a) * (M - M') a b * q b),
        le_abs_self (∑ a, ∑ b, p a * (M - M') a b * (q b - q' b))]
    nlinarith [sq_nonneg (u - v)]
  rcases (add_nonneg (l1NormVec_nonneg _) (l1NormVec_nonneg _) : 0 ≤ u + v).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hstep : (μ * τ / 2) * (u + v) ≤ ‖M - M'‖ :=
      le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hS_sq) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hμτ]; linarith

/-- Specialization of `l1NormVec_saddle_sub_le` to the canonical selector `regMatrixSaddle`. -/
theorem l1NormVec_regMatrixSaddle_sub_le [Nonempty A] [Nonempty B] (M M' : Matrix A B ℝ)
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q}) :
    l1NormVec ((regMatrixSaddle wA wB τ M).1 - (regMatrixSaddle wA wB τ M').1) +
        l1NormVec ((regMatrixSaddle wA wB τ M).2 - (regMatrixSaddle wA wB τ M').2) ≤
      (2 / (μ * τ)) * ‖M - M'‖ := by
  obtain ⟨hp, hq, hs⟩ := regMatrixSaddle_spec hτ.le M hwA_cont hwB_cont
    (hwA_sc.convexOn hμ.le) (hwB_sc.convexOn hμ.le)
  obtain ⟨hp', hq', hs'⟩ := regMatrixSaddle_spec hτ.le M' hwA_cont hwB_cont
    (hwA_sc.convexOn hμ.le) (hwB_sc.convexOn hμ.le)
  exact l1NormVec_saddle_sub_le hμ hτ hwA_sc hwB_sc hp hq hp' hq' hs hs'
end StronglyConvexSaddle

private lemma regMatrixValue_sub_le_bilin_of_isSaddlePointOn {τ : ℝ} {M M' : Matrix A B ℝ}
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q})
    {p p' : A → ℝ} {q q' : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hp' : IsProbDist p') (hq' : IsProbDist q')
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q)
    (hs' : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff wA wB τ M') p' q') :
    regMatrixValue wA wB τ M - regMatrixValue wA wB τ M' ≤
      ∑ a, ∑ b, p' a * (M - M') a b * q b := by
  linarith [(maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn hwA_cont hwB_cont hp hq hs).2,
    (maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn hwA_cont hwB_cont hp' hq' hs').2,
    hs p' hp' q hq, hs' p' hp' q hq,
    regMatrixPayoff_sub_matrix (wA := wA) (wB := wB) τ M M' p' q]

/-- **Entrywise monotonicity of `regMatrixValue`**: `M ≤ M'` entrywise implies
`regMatrixValue wA wB τ M ≤ regMatrixValue wA wB τ M'`. -/
theorem regMatrixValue_mono [Nonempty A] [Nonempty B] {τ : ℝ} (hτ : 0 ≤ τ) {M M' : Matrix A B ℝ}
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q})
    (hwA_conv : ConvexOn ℝ {p | IsProbDist p} wA)
    (hwB_conv : ConvexOn ℝ {q | IsProbDist q} wB) (hMM' : ∀ a b, M a b ≤ M' a b) :
    regMatrixValue wA wB τ M ≤ regMatrixValue wA wB τ M' := by
  obtain ⟨p, hp, q, hq, hs⟩ :=
    exists_isSaddlePointOn_regMatrixPayoff hτ M hwA_cont hwB_cont hwA_conv hwB_conv
  obtain ⟨p', hp', q', hq', hs'⟩ :=
    exists_isSaddlePointOn_regMatrixPayoff hτ M' hwA_cont hwB_cont hwA_conv hwB_conv
  have hnonpos : ∑ a, ∑ b, p' a * (M - M') a b * q b ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hp'.nonneg a) (sub_nonpos.mpr (hMM' a b))) (hq.nonneg b)
  linarith [regMatrixValue_sub_le_bilin_of_isSaddlePointOn hwA_cont hwB_cont hp hq hp' hq' hs hs']

/-- **Non-expansiveness ($1$-Lipschitz continuity) of `regMatrixValue`**:
`|regMatrixValue wA wB τ M - regMatrixValue wA wB τ M'| ≤ ‖M - M'‖`. -/
theorem abs_regMatrixValue_sub_le [Nonempty A] [Nonempty B] {τ : ℝ} (hτ : 0 ≤ τ)
    (M M' : Matrix A B ℝ)
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q})
    (hwA_conv : ConvexOn ℝ {p | IsProbDist p} wA)
    (hwB_conv : ConvexOn ℝ {q | IsProbDist q} wB) :
    |regMatrixValue wA wB τ M - regMatrixValue wA wB τ M'| ≤ ‖M - M'‖ := by
  obtain ⟨p, hp, q, hq, hs⟩ :=
    exists_isSaddlePointOn_regMatrixPayoff hτ M hwA_cont hwB_cont hwA_conv hwB_conv
  obtain ⟨p', hp', q', hq', hs'⟩ :=
    exists_isSaddlePointOn_regMatrixPayoff hτ M' hwA_cont hwB_cont hwA_conv hwB_conv
  rw [abs_sub_le_iff]
  refine ⟨(regMatrixValue_sub_le_bilin_of_isSaddlePointOn hwA_cont hwB_cont hp hq hp' hq' hs
      hs').trans ((le_abs_self _).trans (abs_bilin_le_norm (M - M') hp' hq)), ?_⟩
  exact (regMatrixValue_sub_le_bilin_of_isSaddlePointOn hwA_cont hwB_cont hp' hq' hp hq hs'
    hs).trans (norm_sub_rev M' M ▸ (le_abs_self _).trans (abs_bilin_le_norm (M' - M) hp hq'))
end RegularizedSaddleAndStability

/-! ### 5. Fréchet differentiability and quadratic smoothness of `regMatrixValue` -/

section FrechetSmoothness
variable {A B : Type*} [Fintype A] [Fintype B]
/-- Continuous linear functional $H \mapsto \sum_{a \in A} \sum_{b \in B} p(a) H_{ab} q(b)$ on
`Matrix A B ℝ`, the Fréchet derivative of `regMatrixValue` at saddle point `(p, q)`. -/
noncomputable def regMatrixGradCLM (p : A → ℝ) (q : B → ℝ) : Matrix A B ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ ∑ a, ∑ b, p a * H a b * q b
      map_add' := fun _ _ ↦ by
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
    (l1NormVec p * l1NormVec q)
    (fun H ↦ by rw [Real.norm_eq_abs, mul_comm _ ‖H‖]; exact abs_bilin_le_norm_mul_l1NormVec H p q)

/-- Definitional equality for `regMatrixGradCLM`. -/
theorem regMatrixGradCLM_def (p : A → ℝ) (q : B → ℝ) :
    (regMatrixGradCLM p q : Matrix A B ℝ → ℝ) = fun H ↦ ∑ a, ∑ b, p a * H a b * q b := rfl

@[simp, grind =] theorem regMatrixGradCLM_apply (p : A → ℝ) (q : B → ℝ) (H : Matrix A B ℝ) :
    regMatrixGradCLM p q H = ∑ a, ∑ b, p a * H a b * q b := rfl

/-- Rank-one Frobenius inner-product representation of `GameTheory.regMatrixGradCLM`. -/
theorem regMatrixGradCLM_eq_frobenius (p : A → ℝ) (q : B → ℝ) (H : Matrix A B ℝ) :
    regMatrixGradCLM p q H = ∑ a, ∑ b, (p a * q b) * H a b :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section StronglyConvexValueDeriv
variable {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ} {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
  (hwA_cont : ContinuousOn wA {p | IsProbDist p}) (hwB_cont : ContinuousOn wB {q | IsProbDist q})
  (hwA_sc : TauCeti.IsStronglyConvexWrt {p | IsProbDist p} l1NormVec μ wA)
  (hwB_sc : TauCeti.IsStronglyConvexWrt {q | IsProbDist q} l1NormVec μ wB)
include hμ hτ hwA_cont hwB_cont hwA_sc hwB_sc
/-- **Uniform quadratic Taylor remainder bound for `regMatrixValue`**: under `0 < μ`, `0 < τ`, and
continuous `μ`-strongly convex `wA`, `wB`, at saddle point `(p, q)` of `f_{τ, M}`,
`|regMatrixValue wA wB τ M' - regMatrixValue wA wB τ M - regMatrixGradCLM p q (M' - M)| ≤
  (2 / (μ * τ)) * ‖M' - M‖ ^ 2`. -/
theorem abs_regMatrixValue_sub_linear_le {M : Matrix A B ℝ} (M' : Matrix A B ℝ)
    {p : A → ℝ} {q : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q) :
    |regMatrixValue wA wB τ M' - regMatrixValue wA wB τ M - regMatrixGradCLM p q (M' - M)| ≤
      (2 / (μ * τ)) * ‖M' - M‖ ^ 2 := by
  have : Nonempty A := hp.nonempty; have : Nonempty B := hq.nonempty
  obtain ⟨p', hp', q', hq', hs'⟩ := exists_isSaddlePointOn_regMatrixPayoff hτ.le M'
    hwA_cont hwB_cont (hwA_sc.convexOn hμ.le) (hwB_sc.convexOn hμ.le)
  have hup_le := regMatrixValue_sub_le_bilin_of_isSaddlePointOn hwA_cont hwB_cont hp' hq' hp hq
    hs' hs
  have hlow_le := regMatrixValue_sub_le_bilin_of_isSaddlePointOn hwA_cont hwB_cont hp hq hp' hq'
    hs hs'
  have hup_id : (∑ a, ∑ b, p a * (M' - M) a b * q' b) - regMatrixGradCLM p q (M' - M) =
      ∑ a, ∑ b, p a * (M' - M) a b * (q' b - q b) := by
    simp only [regMatrixGradCLM_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlow_id : -(∑ a, ∑ b, p' a * (M - M') a b * q b) - regMatrixGradCLM p q (M' - M) =
      ∑ a, ∑ b, (p' a - p a) * (M' - M) a b * q b := by
    simp only [regMatrixGradCLM_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      Matrix.sub_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hupper : regMatrixValue wA wB τ M' - regMatrixValue wA wB τ M -
      regMatrixGradCLM p q (M' - M) ≤ ‖M' - M‖ * l1NormVec (q - q') := by
    linarith [l1NormVec_sub_comm q q' ▸
      (le_abs_self _).trans (abs_bilin_sub_right_le (M' - M) hp q' q)]
  have hlower : -(‖M' - M‖ * l1NormVec (p - p')) ≤
      regMatrixValue wA wB τ M' - regMatrixValue wA wB τ M - regMatrixGradCLM p q (M' - M) := by
    have hb := l1NormVec_sub_comm p p' ▸ abs_bilin_sub_left_le (M' - M) p' p hq
    linarith [neg_abs_le (∑ a, ∑ b, (p' a - p a) * (M' - M) a b * q b)]
  have hlipschitz := norm_sub_rev M M' ▸
    l1NormVec_saddle_sub_le hμ hτ hwA_sc hwB_sc hp hq hp' hq' hs hs'
  have hp_nn := l1NormVec_nonneg (p - p'); have hq_nn := l1NormVec_nonneg (q - q')
  have hM_nn := norm_nonneg (M' - M)
  calc |regMatrixValue wA wB τ M' - regMatrixValue wA wB τ M - regMatrixGradCLM p q (M' - M)|
      ≤ ‖M' - M‖ * (l1NormVec (p - p') + l1NormVec (q - q')) :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    _ ≤ ‖M' - M‖ * ((2 / (μ * τ)) * ‖M' - M‖) := mul_le_mul_of_nonneg_left hlipschitz hM_nn
    _ = (2 / (μ * τ)) * ‖M' - M‖ ^ 2 := by ring

/-- **Fréchet differentiability of `regMatrixValue` (Danskin / envelope theorem)**: under `0 < μ`,
`0 < τ`, and continuous `μ`-strongly convex `wA`, `wB`, `regMatrixValue wA wB τ` has Fréchet
derivative `regMatrixGradCLM p q` at `M` where `(p, q)` is the saddle point of `f_{τ, M}`. -/
theorem hasFDerivAt_regMatrixValue {M : Matrix A B ℝ}
    {p : A → ℝ} {q : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q) :
    HasFDerivAt (regMatrixValue wA wB τ) (regMatrixGradCLM p q) M := by
  have hbigO : (fun M' ↦ regMatrixValue wA wB τ M' - regMatrixValue wA wB τ M -
      regMatrixGradCLM p q (M' - M)) =O[𝓝 M] fun M' ↦ ‖M' - M‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound (2 / (μ * τ)) <| Eventually.of_forall fun M' ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact abs_regMatrixValue_sub_linear_le hμ hτ hwA_cont hwB_cont hwA_sc hwB_sc M' hp hq hs
  exact HasFDerivAt.of_isLittleO
    (hbigO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub M (by norm_num)))

/-- Differentiability of `regMatrixValue wA wB τ` at every matrix `M` under `0 < μ`, `0 < τ`, and
continuous `μ`-strongly convex `wA`, `wB`. -/
theorem differentiableAt_regMatrixValue [Nonempty A] [Nonempty B] (M : Matrix A B ℝ) :
    DifferentiableAt ℝ (regMatrixValue wA wB τ) M := by
  obtain ⟨hp, hq, hs⟩ := regMatrixSaddle_spec hτ.le M hwA_cont hwB_cont
    (hwA_sc.convexOn hμ.le) (hwB_sc.convexOn hμ.le)
  exact (hasFDerivAt_regMatrixValue hμ hτ hwA_cont hwB_cont hwA_sc hwB_sc hp hq
    hs).differentiableAt

/-- Explicit formula for `fderiv ℝ (regMatrixValue wA wB τ) M` at any saddle point `(p, q)`. -/
theorem fderiv_regMatrixValue {M : Matrix A B ℝ}
    {p : A → ℝ} {q : B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (regMatrixPayoff wA wB τ M) p q) :
    fderiv ℝ (regMatrixValue wA wB τ) M = regMatrixGradCLM p q :=
  (hasFDerivAt_regMatrixValue hμ hτ hwA_cont hwB_cont hwA_sc hwB_sc hp hq hs).fderiv
end StronglyConvexValueDeriv
end FrechetSmoothness

/-! ### 6. Shifted negative Shannon entropy and Pinsker $\ell^1$ strong convexity -/

section ShiftedNegEntropy
variable {A : Type*} [Fintype A]
/-- Shifted negative Shannon entropy $H_A(p) = \sum_{a \in A} p(a) \log p(a) + \log |A|$ on a
finite type `A`, using `0 * Real.log 0 = 0`. -/
noncomputable def shiftedNegEntropy (p : A → ℝ) : ℝ :=
  (∑ a, p a * Real.log (p a)) + Real.log (Fintype.card A)

/-- Definitional equality for `shiftedNegEntropy`. -/
theorem shiftedNegEntropy_def : shiftedNegEntropy (A := A) =
    fun p ↦ (∑ a, p a * Real.log (p a)) + Real.log (Fintype.card A) := rfl

@[grind =] theorem shiftedNegEntropy_apply (p : A → ℝ) :
    shiftedNegEntropy p = (∑ a, p a * Real.log (p a)) + Real.log (Fintype.card A) := rfl

/-- `GameTheory.shiftedNegEntropy` is continuous on `A → ℝ`. -/
theorem continuous_shiftedNegEntropy : Continuous (shiftedNegEntropy (A := A)) :=
  (continuous_finsetSum Finset.univ fun a _ ↦
    Real.continuous_mul_log.comp (continuous_apply a)).add continuous_const

private lemma mul_log_div {x r : ℝ} (hr : r ≠ 0) :
    x * Real.log (x / r) = x * Real.log x - x * Real.log r := by
  by_cases hx : x = 0; · simp [hx]
  · rw [Real.log_div hx hr, mul_sub]

private lemma mul_klFun_div_eq {x y : ℝ} (hy : y ≠ 0) :
    y * klFun (x / y) = x * Real.log (x / y) + y - x := by
  rw [klFun_apply]
  have hm : y * (x / y) = x := mul_div_cancel₀ x hy
  calc y * (x / y * Real.log (x / y) + 1 - x / y)
      = (y * (x / y)) * Real.log (x / y) + y - y * (x / y) := by ring
    _ = x * Real.log (x / y) + y - x := by rw [hm]

private lemma shiftedNegEntropy_eq_sum_klFun_uniform {p : A → ℝ} (hp : IsProbDist p) :
    shiftedNegEntropy p =
      ∑ a : A, (Fintype.card A : ℝ)⁻¹ * klFun (p a / (Fintype.card A : ℝ)⁻¹) := by
  have : Nonempty A := hp.nonempty
  set u : ℝ := (Fintype.card A : ℝ)⁻¹
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pos : 0 < u := inv_pos.mpr hcard_pos
  have hterm : ∀ a : A, u * klFun (p a / u) =
      p a * Real.log (p a) + p a * Real.log (Fintype.card A) + u - p a := fun a ↦ by
    rw [mul_klFun_div_eq hu_pos.ne', mul_log_div hu_pos.ne', Real.log_inv]; ring
  have hsum_u : ∑ _a : A, u = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  calc shiftedNegEntropy p
      = (∑ a, p a * Real.log (p a)) + (∑ a, p a) * Real.log (Fintype.card A) +
          (∑ _a : A, u) - (∑ a, p a) := by
        rw [shiftedNegEntropy_apply, hp.sum_eq_one, hsum_u, one_mul]; ring
    _ = ∑ a, u * klFun (p a / u) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (hterm a).symm

/-- `shiftedNegEntropy` is nonnegative on the probability simplex `{p | IsProbDist p}`. -/
theorem shiftedNegEntropy_nonneg {p : A → ℝ} (hp : IsProbDist p) : 0 ≤ shiftedNegEntropy p := by
  have hu_nn : 0 ≤ (Fintype.card A : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [shiftedNegEntropy_eq_sum_klFun_uniform hp]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg hu_nn (klFun_nonneg (div_nonneg (hp.nonneg a) hu_nn))

/-- `shiftedNegEntropy` is bounded above by `Real.log (Fintype.card A)` on the simplex. -/
theorem shiftedNegEntropy_le_log_card {p : A → ℝ} (hp : IsProbDist p) :
    shiftedNegEntropy p ≤ Real.log (Fintype.card A) := by
  rw [shiftedNegEntropy_apply]
  have hnonpos : ∑ a, p a * Real.log (p a) ≤ 0 := Finset.sum_nonpos fun a _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hp.nonneg a) (Real.log_nonpos (hp.nonneg a) (hp.le_one a))
  linarith

/-- At the uniform distribution on a nonempty finite type `A`, `shiftedNegEntropy` vanishes. -/
@[simp, grind =] theorem shiftedNegEntropy_uniform [Nonempty A] :
    shiftedNegEntropy (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) = 0 := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shiftedNegEntropy_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, Real.log_inv, neg_add_cancel]

/-- On the probability simplex, `shiftedNegEntropy p = 0` iff `p` is uniform. -/
theorem shiftedNegEntropy_eq_zero_iff {p : A → ℝ} (hp : IsProbDist p) :
    shiftedNegEntropy p = 0 ↔ p = fun _ ↦ (Fintype.card A : ℝ)⁻¹ := by
  have : Nonempty A := hp.nonempty
  set u : ℝ := (Fintype.card A : ℝ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [shiftedNegEntropy_eq_sum_klFun_uniform hp,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg hu_pos.le (klFun_nonneg (div_nonneg (hp.nonneg a) hu_pos.le))]
  refine ⟨fun h ↦ funext fun a ↦ ?_, fun h a _ ↦ by simp [h, u, hu_pos.ne', klFun_one]⟩
  have ha := h a (Finset.mem_univ a)
  rwa [mul_eq_zero, or_iff_right hu_pos.ne',
    klFun_eq_zero_iff (div_nonneg (hp.nonneg a) hu_pos.le), div_eq_one_iff_eq hu_pos.ne'] at ha

private lemma half_mul_l1NormVec_sq_le_sum_mul_log_div
    {p r : A → ℝ} (hp : IsProbDist p) (hr : IsProbDist r) (habs : ∀ a, r a = 0 → p a = 0) :
    (1 / 2 : ℝ) * l1NormVec (p - r) ^ 2 ≤ ∑ a, p a * Real.log (p a / r a) := by
  classical
  let S := {x : A // 0 < r x}
  let _ : MeasurableSpace S := ⊤; let _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hzr : ∀ a, ¬ 0 < r a → r a = 0 := fun a hn ↦ le_antisymm (not_lt.mp hn) (hr.nonneg a)
  have hzp : ∀ a, ¬ 0 < r a → p a = 0 := fun a hn ↦ habs a (hzr a hn)
  have hrest : ∀ (f : A → ℝ), (∀ a, ¬ 0 < r a → f a = 0) → ∑ x : S, f x.val = ∑ a : A, f a :=
    fun f hf0 ↦ by
      have hc : ∑ x : {a : A // ¬ 0 < r a}, f x.val = 0 :=
          Finset.sum_eq_zero fun x _ ↦ hf0 x.val x.property
      linarith [Fintype.sum_subtype_add_sum_subtype (fun a ↦ 0 < r a) f]
  have hpS : IsProbDist (fun x : S ↦ p x.val) :=
    isProbDist_iff.mpr ⟨fun x ↦ hp.nonneg x.val, (hrest p hzp).trans hp.sum_eq_one⟩
  have hrS : IsProbDist (fun x : S ↦ r x.val) :=
    isProbDist_iff.mpr ⟨fun x ↦ hr.nonneg x.val, (hrest r hzr).trans hr.sum_eq_one⟩
  let μ := hpS.toPMF.toMeasure; let ν := hrS.toPMF.toMeasure
  have hreal : ∀ (q : S → ℝ) (hq : IsProbDist q) (x : S), (hq.toPMF.toMeasure).real {x} = q x :=
    fun q hq x ↦ by rw [Measure.real, hq.toPMF.toMeasure_apply_singleton x trivial,
      hq.toReal_toPMF_apply]
  have hν_ne : ∀ x : S, ν {x} ≠ 0 := fun x h0 ↦ x.property.ne' <| by
    rw [← hreal _ hrS x, Measure.real, h0]; simp
  have hsum_eq : ∑ x : S, p x.val * Real.log (p x.val / r x.val) =
      ∑ a : A, p a * Real.log (p a / r a) :=
    hrest (fun a ↦ p a * Real.log (p a / r a)) fun a hn ↦ by simp [hzp a hn]
  have hkl_S : klDiv μ ν = ENNReal.ofReal (∑ a : A, p a * Real.log (p a / r a)) := by
    rw [← hsum_eq, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hreal _ hpS x, hreal _ hrS x]
  have hkl_nn : 0 ≤ ∑ a : A, p a * Real.log (p a / r a) := by
    rw [← hsum_eq]
    have hnn : 0 ≤ ∑ x : S, r x.val * klFun (p x.val / r x.val) := Finset.sum_nonneg fun x _ ↦
      mul_nonneg x.property.le (klFun_nonneg (div_nonneg (hp.nonneg x.val) x.property.le))
    have hrew : ∑ x : S, r x.val * klFun (p x.val / r x.val) =
        (∑ x : S, p x.val * Real.log (p x.val / r x.val)) +
            (∑ x : S, r x.val) - (∑ x : S, p x.val) := by
      simp only [fun x : S ↦ mul_klFun_div_eq (x := p x.val) x.property.ne', Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    linarith [hpS.sum_eq_one, hrS.sum_eq_one]
  have hetv : etvDist μ ν = ENNReal.ofReal (l1NormVec (p - r)) := by
    have hl1_eq : l1NormVec ((fun x : S ↦ p x.val) - (fun x : S ↦ r x.val)) = l1NormVec (p - r) :=
      hrest (fun a ↦ |p a - r a|) fun a hn ↦ by simp [hzp a hn, hzr a hn]
    rw [← hl1_eq, l1NormVec_eq_two_mul_tvDistVec, two_mul_tvDistVec_eq_tvDist hpS hrS,
      MeasureTheory.tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [hetv, hkl_S, ← ENNReal.ofReal_pow (l1NormVec_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpin
  linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hkl_nn)).mp hpin]

/-- **Pinsker $1$-strong convexity of `shiftedNegEntropy` on the probability simplex**:
`shiftedNegEntropy` is $1$-strongly convex on `{p : A → ℝ | IsProbDist p}` wrt `l1NormVec`. -/
theorem isStronglyConvexWrt_l1NormVec_shiftedNegEntropy :
    TauCeti.IsStronglyConvexWrt {p : A → ℝ | IsProbDist p} l1NormVec 1 shiftedNegEntropy := by
  refine ⟨convex_isProbDist, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  set r : A → ℝ := a • p + b • q
  have hr : IsProbDist r := convex_isProbDist hp hq ha hb hab
  have habs_p : ∀ x, r x = 0 → p x = 0 := fun x (hrx : a * p x + b * q x = 0) ↦ by
    have hap : a * p x = 0 := by
      linarith [mul_nonneg ha_pos.le (hp.nonneg x), mul_nonneg hb_pos.le (hq.nonneg x)]
    exact (mul_eq_zero.mp hap).resolve_left ha_pos.ne'
  have habs_q : ∀ x, r x = 0 → q x = 0 := fun x (hrx : a * p x + b * q x = 0) ↦ by
    have hbq : b * q x = 0 := by
      linarith [mul_nonneg ha_pos.le (hp.nonneg x), mul_nonneg hb_pos.le (hq.nonneg x)]
    exact (mul_eq_zero.mp hbq).resolve_left hb_pos.ne'
  have hbessel : a * shiftedNegEntropy p + b * shiftedNegEntropy q - shiftedNegEntropy r =
      a * (∑ x, p x * Real.log (p x / r x)) + b * (∑ x, q x * Real.log (q x / r x)) := by
    have hpt : ∀ x : A,
        a * (p x * Real.log (p x)) + b * (q x * Real.log (q x)) - r x * Real.log (r x) =
          a * (p x * Real.log (p x / r x)) + b * (q x * Real.log (q x / r x)) := fun x ↦ by
      by_cases hrx : r x = 0
      · simp [hrx, habs_p x hrx, habs_q x hrx]
      · rw [mul_log_div hrx, mul_log_div hrx]; change _ - (a * p x + b * q x) * _ = _; ring
    calc a * shiftedNegEntropy p + b * shiftedNegEntropy q - shiftedNegEntropy r
        = a * (∑ x, p x * Real.log (p x)) + b * (∑ x, q x * Real.log (q x)) -
            (∑ x, r x * Real.log (r x)) + (a + b - 1) * Real.log (Fintype.card A) := by
          simp only [shiftedNegEntropy_apply]; ring
      _ = ∑ x, (a * (p x * Real.log (p x / r x)) + b * (q x * Real.log (q x / r x))) := by
          rw [hab, sub_self, zero_mul, add_zero, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ hpt x
      _ = a * (∑ x, p x * Real.log (p x / r x)) + b * (∑ x, q x * Real.log (q x / r x)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpin_p := half_mul_l1NormVec_sq_le_sum_mul_log_div hp hr habs_p
  have hpin_q := half_mul_l1NormVec_sq_le_sum_mul_log_div hq hr habs_q
  have hpr : p - r = b • (p - q) := by
    ext x; simp only [r, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congrArg (· * p x) hab]
  have hqr : q - r = (-a) • (p - q) := by
    ext x; simp only [r, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congrArg (· * q x) hab]
  rw [hpr, l1NormVec_smul, abs_of_nonneg hb] at hpin_p
  rw [hqr, l1NormVec_smul, abs_neg, abs_of_nonneg ha] at hpin_q
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hpin_p ha)
    (mul_le_mul_of_nonneg_left hpin_q hb)
  have halg : a * ((1 / 2 : ℝ) * (b * l1NormVec (p - q)) ^ 2) +
      b * ((1 / 2 : ℝ) * (a * l1NormVec (p - q)) ^ 2) =
      a * b * (a + b) * (1 / 2 * l1NormVec (p - q) ^ 2) := by ring
  rw [halg, hab, mul_one] at hcomb; linarith
end ShiftedNegEntropy

/-! ### 7. Binary non-vacuity and $\tau = 0$ sharpness witnesses on `Fin 2` -/

section FinTwoWitnesses
private lemma isProbDist_uniform_fin_two : IsProbDist (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using isProbDist_uniform (A := Fin 2)

private lemma shiftedNegEntropy_uniform_fin_two :
    shiftedNegEntropy (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = 0 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using shiftedNegEntropy_uniform (A := Fin 2)

/-- Matching Pennies regularized by `shiftedNegEntropy` at `τ = 1` has `(uniform, uniform)` as a
saddle point on `Δ_{Fin 2} × Δ_{Fin 2}`. -/
theorem isSaddlePointOn_regMatrixPayoff_matchingPennies_fin_two :
    IsSaddlePointOn {p : Fin 2 → ℝ | IsProbDist p} {q : Fin 2 → ℝ | IsProbDist q}
      (regMatrixPayoff shiftedNegEntropy shiftedNegEntropy 1 (Matrix.of matchingPenniesMatrix))
      (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) := fun p hp q hq ↦ by
  have hL : ∑ i : Fin 2, ∑ j : Fin 2,
      (2 : ℝ)⁻¹ * (Matrix.of matchingPenniesMatrix) i j * q j = 0 := by
    simp only [Fin.sum_univ_two, Matrix.of_apply, matchingPenniesMatrix_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero]; linarith
  have hR : ∑ i : Fin 2, ∑ j : Fin 2,
      p i * (Matrix.of matchingPenniesMatrix) i j * (2 : ℝ)⁻¹ = 0 := by
    simp only [Fin.sum_univ_two, Matrix.of_apply, matchingPenniesMatrix_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero]; linarith
  rw [regMatrixPayoff_apply, regMatrixPayoff_apply, hL, hR, shiftedNegEntropy_uniform_fin_two]
  linarith [shiftedNegEntropy_nonneg hp, shiftedNegEntropy_nonneg hq]

/-- At `τ = 1`, `regMatrixSaddle` of entropy-regularized Matching Pennies is uniform. -/
theorem regMatrixSaddle_matchingPennies_fin_two :
    regMatrixSaddle shiftedNegEntropy shiftedNegEntropy 1 (Matrix.of matchingPenniesMatrix) =
      (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹, fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) :=
  regMatrixSaddle_eq_of_isSaddlePointOn zero_lt_one zero_lt_one
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy isStronglyConvexWrt_l1NormVec_shiftedNegEntropy
    continuous_shiftedNegEntropy.continuousOn continuous_shiftedNegEntropy.continuousOn
    isProbDist_uniform_fin_two isProbDist_uniform_fin_two
    isSaddlePointOn_regMatrixPayoff_matchingPennies_fin_two

/-- At `τ = 1`, the entropy-regularized minimax value of Matching Pennies on `Fin 2` equals `0`. -/
theorem regMatrixValue_matchingPennies_fin_two :
    regMatrixValue shiftedNegEntropy shiftedNegEntropy 1 (Matrix.of matchingPenniesMatrix) = 0 := by
  have hval := (maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
    continuous_shiftedNegEntropy.continuousOn continuous_shiftedNegEntropy.continuousOn
    isProbDist_uniform_fin_two isProbDist_uniform_fin_two
    isSaddlePointOn_regMatrixPayoff_matchingPennies_fin_two).2
  rw [← hval, regMatrixPayoff_apply, shiftedNegEntropy_uniform_fin_two]
  simp only [Fin.sum_univ_two, Matrix.of_apply, matchingPenniesMatrix_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero]; norm_num

/-- Active nontrivial positive witness on `Fin 2`: entropy-regularized Matching Pennies at `τ = 1`
satisfies all strong-convexity hypotheses, has a unique saddle point, and has value `0`. -/
theorem exists_nontrivial_unique_regMatrixSaddle :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nontrivial A) (_ : Nontrivial B)
      (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (M : Matrix A B ℝ),
      TauCeti.IsStronglyConvexWrt {p | IsProbDist p} l1NormVec 1 wA ∧
      TauCeti.IsStronglyConvexWrt {q | IsProbDist q} l1NormVec 1 wB ∧
      (∃! pq : (A → ℝ) × (B → ℝ), IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
        IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
          (regMatrixPayoff wA wB 1 M) pq.1 pq.2) ∧
      regMatrixValue wA wB 1 M = 0 :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    shiftedNegEntropy, shiftedNegEntropy, Matrix.of matchingPenniesMatrix,
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy,
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy,
    existsUnique_isSaddlePointOn_regMatrixPayoff zero_lt_one zero_lt_one
      isStronglyConvexWrt_l1NormVec_shiftedNegEntropy
      isStronglyConvexWrt_l1NormVec_shiftedNegEntropy (Matrix.of matchingPenniesMatrix)
      continuous_shiftedNegEntropy.continuousOn continuous_shiftedNegEntropy.continuousOn,
    regMatrixValue_matchingPennies_fin_two⟩

/-- **Sharpness of `0 < τ` for saddle-point uniqueness**: at `τ = 0` on `Fin 2`, even with
$1$-strongly convex `shiftedNegEntropy`, the zero matrix admits distinct pure saddle points. -/
theorem exists_distinct_isSaddlePointOn_regMatrixPayoff_zero_tau_fin_two :
    ∃ (p₁ p₂ q₁ q₂ : Fin 2 → ℝ),
      IsProbDist p₁ ∧ IsProbDist q₁ ∧ IsProbDist p₂ ∧ IsProbDist q₂ ∧ p₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (regMatrixPayoff shiftedNegEntropy shiftedNegEntropy 0
          (0 : Matrix (Fin 2) (Fin 2) ℝ)) p₁ q₁ ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (regMatrixPayoff shiftedNegEntropy shiftedNegEntropy 0
          (0 : Matrix (Fin 2) (Fin 2) ℝ)) p₂ q₂ := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, Pi.single 0 1, Pi.single 1 1,
    isProbDist_pi_single 0, isProbDist_pi_single 0,
    isProbDist_pi_single 1, isProbDist_pi_single 1, ?_, ?_, ?_, ?_⟩ <;>
    try (intro h; have h0 := congrFun h 0; simp at h0)
  all_goals intro _ _ _ _; simp
end FinTwoWitnesses

end GameTheory
end
