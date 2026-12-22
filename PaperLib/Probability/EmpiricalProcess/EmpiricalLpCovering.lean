module

public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Empirical $L_p$ Covering Numbers, Vector-Space Pseudo-Dimension, and Pollard–Haussler Bounds

This module develops symmetric truncation at level $\beta$, empirical $L_p$ pseudometrics and
strict empirical $L_p$ covering numbers $\mathcal{N}_p(\varepsilon, \mathcal{F}, x)$ on finite
samples $x : \mathrm{Fin}\,n \to \alpha$, Dudley's linear-subspace pseudo-dimension bound, and
the Pollard–Haussler sample-size-independent empirical $L_p$ covering inequality for bounded
function classes of finite pseudo-dimension (Györfi, Kohler, Krzyżak, and Walk 2002,
Theorems 9.4 and 9.5).

## Main declarations

* `ProbabilityTheory.truncBeta`, `ProbabilityTheory.truncBetaFun` — symmetric truncation
  $T_\beta(z) = \mathrm{clip}_\beta(z) = \max(-\beta, \min(\beta, z))$ on $\mathbb{R}$ and
  pointwise postcomposition on functions $\alpha \to \mathbb{R}$, factored onto `Real.clipReal` and
  `ProbabilityTheory.clipClass` together with $1$-Lipschitz contraction, fixed-point and
  distance-contraction properties on $[-\beta, \beta]$, continuity, measurability, and
  preservation of bounded pseudo-dimension (`ProbabilityTheory.HasPseudoDimLe.image_truncBetaFun`).
* `ProbabilityTheory.empLpDist`, `ProbabilityTheory.IsEmpLpCover`,
  `ProbabilityTheory.empLpCoveringNumber` — empirical $L_p$ distance on $x : \mathrm{Fin}\,n \to
  \alpha$, strict empirical $L_p$ $\varepsilon$-covers, and empirical $L_p$ covering numbers in
  $\mathbb{N}_\infty$, with Minkowski's triangle inequality (`empLpDist_triangle`), truncation
  contraction (`empLpDist_truncBetaFun_le`), scale-division invariance
  (`empLpCoveringNumber_div_const`), bounded cover extraction
  (`exists_isEmpLpCover_bdd_of_ne_top`), and uniform-approximation reduction
  (`empLpCoveringNumber_truncBetaFun_le_of_uniform_approx`).
* `ProbabilityTheory.HasPseudoDimLe.of_subset_affine_submodule_finrank_le`,
  `ProbabilityTheory.HasPseudoDimLe.of_subset_submodule_finrank_le` — Dudley's theorem that every
  subset of an affine translate $f_0 + W$ of a finite-dimensional $\mathbb{R}$-linear subspace
  $W \subseteq (\alpha \to \mathbb{R})$ with $\dim_{\mathbb{R}} W \le d$ has pseudo-dimension at
  most $d$.
* `ProbabilityTheory.HasVCDimLe.card_hammingSeparated_le` — exponential-extraction and
  Sauer–Shelah–Perles packing bound $|\mathcal{S}| \le 8 (4 / \eta)^{2V}$ for $\eta |U|$-Hamming
  separated subfamilies of a VC-$V$ class on a finite nonempty universe $U$.
* `ProbabilityTheory.HasPseudoDimLe.empLpCoveringNumber_le` — Pollard–Haussler uniform empirical
  $L_p$ covering bound $\mathcal{N}_p(\varepsilon, \mathcal{F}, x) \le
  8 (6 (2\beta / \varepsilon)^p)^{2 \max(V, 1)}$ independent of sample size $n$.
* `ProbabilityTheory.boolNatClass` — boolean function class on $\mathbb{N}$ witnessing unbounded
  empirical $L_1$ covering numbers in the absence of finite pseudo-dimension.

## References

* Michael Kohler, Adam Krzyżak, *Analysis of the Rate of Convergence of an Over-Parametrized
  Deep Neural Network Estimate Learned by Gradient Descent*, arXiv:2210.01443 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Symmetric Truncation `truncBeta` and Pseudo-Dimension Preservation -/

section Truncation

/-- Symmetric truncation at level $\beta$: $T_\beta(z) = \mathrm{clip}_\beta(z)$. -/
@[expose] def truncBeta (β z : ℝ) : ℝ := Real.clipReal β z

/-- Definitional expansion of `truncBeta`. -/
lemma truncBeta_def (β z : ℝ) : truncBeta β z = max (-β) (min β z) := rfl

/-- Symmetric truncation at level $0$ vanishes identically. -/
@[simp, grind =] theorem truncBeta_zero_left (z : ℝ) : truncBeta 0 z = 0 :=
  Real.clipReal_zero z

/-- When $\beta \le 0$, $T_\beta(z) = -\beta$ is constant on $\mathbb{R}$. -/
theorem truncBeta_of_nonpos {β : ℝ} (hβ : β ≤ 0) (z : ℝ) : truncBeta β z = -β :=
  Real.clipReal_of_nonpos hβ z

/-- For $\beta \ge 0$, $|T_\beta(z)| \le \beta$ for all $z \in \mathbb{R}$. -/
theorem abs_truncBeta_le {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) : |truncBeta β z| ≤ β :=
  Real.abs_clipReal_le hβ z

/-- Lower bound $-\beta \le T_\beta(z)$ valid for every $\beta, z \in \mathbb{R}$. -/
theorem neg_le_truncBeta (β z : ℝ) : -β ≤ truncBeta β z := Real.neg_le_clipReal β z

/-- Upper bound $T_\beta(z) \le \beta$ valid whenever $0 \le \beta$. -/
theorem truncBeta_le {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) : truncBeta β z ≤ β :=
  Real.clipReal_le hβ z

/-- Points satisfying $|z| \le \beta$ are fixed by $T_\beta$. -/
theorem truncBeta_eq_self {β z : ℝ} (hz : |z| ≤ β) : truncBeta β z = z :=
  Real.clipReal_eq_self_of_abs_le hz

/-- Monotonicity of $z \mapsto T_\beta(z)$ on $\mathbb{R}$. -/
theorem truncBeta_mono (β : ℝ) : Monotone (truncBeta β) := Real.monotone_clipReal β

/-- Global $1$-Lipschitz contraction $|T_\beta(z) - T_\beta(w)| \le |z - w|$. -/
theorem abs_truncBeta_sub_truncBeta_le (β z w : ℝ) :
    |truncBeta β z - truncBeta β w| ≤ |z - w| :=
  Real.abs_clipReal_sub_clipReal_le β z w

/-- Truncating $z$ at level $\beta$ does not increase distance to any $y \in [-\beta, \beta]$. -/
theorem abs_truncBeta_sub_le {β z y : ℝ} (hy : |y| ≤ β) :
    |truncBeta β z - y| ≤ |z - y| :=
  Real.abs_clipReal_sub_le_abs_sub hy

/-- Continuity of symmetric truncation $z \mapsto T_\beta(z)$. -/
@[fun_prop] theorem continuous_truncBeta (β : ℝ) : Continuous (truncBeta β) :=
  Real.continuous_clipReal β

/-- Borel measurability of symmetric truncation $z \mapsto T_\beta(z)$. -/
@[fun_prop] theorem measurable_truncBeta (β : ℝ) : Measurable (truncBeta β) :=
  Real.measurable_clipReal β

/-- Pointwise symmetric truncation $(T_\beta f)(a) = \mathrm{clip}_\beta(f(a))$ on
$\alpha \to \mathbb{R}$. -/
@[expose] def truncBetaFun {α : Type*} (β : ℝ) (f : α → ℝ) (a : α) : ℝ :=
  Real.clipReal β (f a)

/-- Definitional expansion of `truncBetaFun`. -/
lemma truncBetaFun_def {α : Type*} (β : ℝ) (f : α → ℝ) :
    truncBetaFun β f = fun a ↦ truncBeta β (f a) := rfl

/-- Pointwise evaluation of `truncBetaFun`. -/
@[simp, grind =] theorem truncBetaFun_apply {α : Type*} (β : ℝ) (f : α → ℝ) (a : α) :
    truncBetaFun β f a = truncBeta β (f a) := rfl

/-- Pointwise uniform bound $|(T_\beta f)(a)| \le \beta$ for $\beta \ge 0$. -/
theorem abs_truncBetaFun_le {α : Type*} {β : ℝ} (hβ : 0 ≤ β) (f : α → ℝ) (a : α) :
    |truncBetaFun β f a| ≤ β :=
  Real.abs_clipReal_le hβ (f a)

/-- Functions uniformly bounded by $\beta$ are fixed by `truncBetaFun β`. -/
theorem truncBetaFun_eq_self {α : Type*} {β : ℝ} {f : α → ℝ} (hf : ∀ a, |f a| ≤ β) :
    truncBetaFun β f = f :=
  funext fun a ↦ Real.clipReal_eq_self_of_abs_le (hf a)

/-- Measurability preservation under pointwise symmetric truncation `truncBetaFun`. -/
@[fun_prop] theorem Measurable.truncBetaFun {α : Type*} [MeasurableSpace α] (β : ℝ)
    {f : α → ℝ} (hf : Measurable f) : Measurable (ProbabilityTheory.truncBetaFun β f) :=
  (Real.measurable_clipReal β).comp hf

/-- Symmetric truncation $f \mapsto T_\beta \circ f$ preserves bounded pseudo-dimension. -/
theorem HasPseudoDimLe.image_truncBetaFun {α : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (β : ℝ) :
    HasPseudoDimLe (truncBetaFun β '' ℱ) d :=
  hasPseudoDimLe_clipClass β hpdim

end Truncation

/-! ### 2. Empirical $L_p$ Pseudometric and Covering Numbers -/

section EmpiricalLp

variable {α : Type*}

/-- Empirical $L_p$ distance on a sample $x : \mathrm{Fin}\,n \to \alpha$, equal to $0$ when
$n = 0$ and $\bigl(n^{-1} \sum_{i=0}^{n-1} |f(x_i) - g(x_i)|^p\bigr)^{1/p}$ when $n \ge 1$. -/
@[expose] noncomputable def empLpDist (p : ℝ) {n : ℕ} (x : Fin n → α) (f g : α → ℝ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ p⁻¹

/-- Definitional expansion of `empLpDist`. -/
lemma empLpDist_def (p : ℝ) {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    empLpDist p x f g =
      if n = 0 then 0 else ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ p⁻¹ := rfl

/-- On an empty sample ($n = 0$), `empLpDist` vanishes. -/
@[simp, grind =] theorem empLpDist_zero_sample (p : ℝ) (x : Fin 0 → α) (f g : α → ℝ) :
    empLpDist p x f g = 0 := by simp [empLpDist]

/-- Explicit average-$p$-norm formula for `empLpDist` when $n \ne 0$. -/
theorem empLpDist_of_ne_zero {n : ℕ} (hn : n ≠ 0) (p : ℝ) (x : Fin n → α) (f g : α → ℝ) :
    empLpDist p x f g = ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ p⁻¹ := by
  simp [empLpDist, hn]

/-- Nonnegativity of `empLpDist`. -/
theorem empLpDist_nonneg (p : ℝ) {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    0 ≤ empLpDist p x f g := by
  by_cases hn : n = 0
  · simp [empLpDist, hn]
  · rw [empLpDist_of_ne_zero hn]
    exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) p⁻¹

/-- Symmetry $d_{p, x}(f, g) = d_{p, x}(g, f)$ of `empLpDist`. -/
theorem empLpDist_comm (p : ℝ) {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    empLpDist p x f g = empLpDist p x g f := by simp only [empLpDist, abs_sub_comm]

/-- Self-distance $d_{p, x}(f, f) = 0$ for $p > 0$. -/
@[simp, grind =] theorem empLpDist_self {p : ℝ} (hp : 0 < p) {n : ℕ} (x : Fin n → α) (f : α → ℝ) :
    empLpDist p x f f = 0 := by
  by_cases hn : n = 0
  · simp [empLpDist, hn]
  · rw [empLpDist_of_ne_zero hn]; simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Coordinatewise domination implies domination of empirical $L_p$ distances ($p > 0$). -/
theorem empLpDist_mono_of_forall_le {p : ℝ} (hp : 0 < p) {n : ℕ} {x : Fin n → α}
    {f₁ g₁ f₂ g₂ : α → ℝ}
    (hle : ∀ i : Fin n, |f₁ (x i) - g₁ (x i)| ≤ |f₂ (x i) - g₂ (x i)|) :
    empLpDist p x f₁ g₁ ≤ empLpDist p x f₂ g₂ := by
  by_cases hn : n = 0
  · simp [empLpDist, hn]
  · rw [empLpDist_of_ne_zero hn, empLpDist_of_ne_zero hn]
    exact Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hle i) hp.le)
        (inv_nonneg.mpr (Nat.cast_nonneg n)))
      (inv_nonneg.mpr hp.le)

/-- Uniform coordinatewise bound $|f(x_i) - g(x_i)| \le \eta$ implies $d_{p, x}(f, g) \le \eta$. -/
theorem empLpDist_le_of_forall_le {p : ℝ} (hp : 0 < p) {n : ℕ} {x : Fin n → α}
    {f g : α → ℝ} {η : ℝ} (hη : 0 ≤ η) (hle : ∀ i : Fin n, |f (x i) - g (x i)| ≤ η) :
    empLpDist p x f g ≤ η := by
  by_cases hn : n = 0
  · simpa [empLpDist, hn] using hη
  · rw [empLpDist_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p ≤ η ^ p :=
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hle i) hp.le)
        (inv_nonneg.mpr hn_pos.le)).trans_eq (by simp [hn_pos.ne'])
    exact (Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
      hsum (inv_nonneg.mpr hp.le)).trans_eq (Real.rpow_rpow_inv hη hp.ne')

/-- Minkowski triangle inequality for the empirical $L_p$ pseudometric ($p \ge 1$). -/
theorem empLpDist_triangle {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → α) (f g h : α → ℝ) :
    empLpDist p x f h ≤ empLpDist p x f g + empLpDist p x g h := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hn : n = 0
  · simp [empLpDist, hn]
  · rw [empLpDist_of_ne_zero hn, empLpDist_of_ne_zero hn, empLpDist_of_ne_zero hn]
    let u : Fin n → ℝ := fun i ↦ |f (x i) - g (x i)|
    let v : Fin n → ℝ := fun i ↦ |g (x i) - h (x i)|
    have hsum_le : ∑ i : Fin n, |f (x i) - h (x i)| ^ p ≤ ∑ i : Fin n, |u i + v i| ^ p :=
      Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
        ((abs_sub_le (f (x i)) (g (x i)) (h (x i))).trans (le_abs_self _)) hp0.le
    have hmink := Real.Lp_add_le (Finset.univ : Finset (Fin n)) u v hp
    simp only [one_div, u, v, abs_abs] at hmink
    have hc_nn : 0 ≤ ((n : ℝ)⁻¹) ^ p⁻¹ :=
      Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) p⁻¹
    have hmul_fg : ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ p⁻¹ =
        ((n : ℝ)⁻¹) ^ p⁻¹ * (∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ p⁻¹ :=
      Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hmul_gh : ((n : ℝ)⁻¹ * ∑ i : Fin n, |g (x i) - h (x i)| ^ p) ^ p⁻¹ =
        ((n : ℝ)⁻¹) ^ p⁻¹ * (∑ i : Fin n, |g (x i) - h (x i)| ^ p) ^ p⁻¹ :=
      Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hmul_fh : ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - h (x i)| ^ p) ^ p⁻¹ ≤
        ((n : ℝ)⁻¹) ^ p⁻¹ *
          (∑ i : Fin n, (|f (x i) - g (x i)| + |g (x i) - h (x i)|) ^ p) ^ p⁻¹ := by
      rw [Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
        (inv_nonneg.mpr hp0.le)) hc_nn
      exact hsum_le.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))])
    have hmink' :
        (∑ i : Fin n, (|f (x i) - g (x i)| + |g (x i) - h (x i)|) ^ p) ^ p⁻¹ ≤
          (∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ p⁻¹ +
            (∑ i : Fin n, |g (x i) - h (x i)| ^ p) ^ p⁻¹ := by
      refine (congr_arg (· ^ p⁻¹) (Finset.sum_congr rfl fun i _ ↦ ?_)).trans_le hmink
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (f (x i) - g (x i)))
        (abs_nonneg (g (x i) - h (x i))))]
    exact (hmul_fh.trans (mul_le_mul_of_nonneg_left hmink' hc_nn)).trans_eq
      (by rw [mul_add, ← hmul_fg, ← hmul_gh])

/-- Symmetric truncation contracts empirical $L_p$ distances ($p > 0$). -/
theorem empLpDist_truncBetaFun_le {p : ℝ} (hp : 0 < p) (β : ℝ) {n : ℕ} (x : Fin n → α)
    (f g : α → ℝ) :
    empLpDist p x (truncBetaFun β f) (truncBetaFun β g) ≤ empLpDist p x f g :=
  empLpDist_mono_of_forall_le hp fun i ↦ abs_truncBeta_sub_truncBeta_le β (f (x i)) (g (x i))

/-- Positive rescaling homogeneity $d_{p, x}(f / \beta, g / \beta) = d_{p, x}(f, g) / \beta$. -/
theorem empLpDist_div_const {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) {n : ℕ} (x : Fin n → α)
    (f g : α → ℝ) :
    empLpDist p x (fun a ↦ f a / β) (fun a ↦ g a / β) = empLpDist p x f g / β := by
  by_cases hn : n = 0
  · simp [empLpDist, hn]
  · rw [empLpDist_of_ne_zero hn, empLpDist_of_ne_zero hn]
    have hterm : ∀ i : Fin n,
        |f (x i) / β - g (x i) / β| ^ p = |f (x i) - g (x i)| ^ p * (β ^ p)⁻¹ := fun i ↦ by
      rw [← sub_div, abs_div, abs_of_pos hβ, div_eq_mul_inv,
        Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hβ.le), Real.inv_rpow hβ.le]
    simp_rw [hterm, ← Finset.sum_mul]
    rw [← mul_assoc ((n : ℝ)⁻¹),
      Real.mul_rpow
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
        (inv_nonneg.mpr (Real.rpow_nonneg hβ.le p)),
      ← Real.inv_rpow hβ.le, Real.rpow_rpow_inv (inv_nonneg.mpr hβ.le) hp.ne', div_eq_mul_inv]

/-- Strict empirical $L_p$ $\varepsilon$-cover of $\mathcal{F}$ on $x : \mathrm{Fin}\,n \to \alpha$:
every $f \in \mathcal{F}$ lies at empirical $L_p$ distance strictly less than $\varepsilon$ from
some $g \in C$. -/
@[expose] def IsEmpLpCover (p ε : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (C : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ C, empLpDist p x f g < ε

/-- Definitional expansion of `IsEmpLpCover`. -/
lemma isEmpLpCover_def (p ε : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (C : Finset (α → ℝ)) :
    IsEmpLpCover p ε ℱ x C = (∀ f ∈ ℱ, ∃ g ∈ C, empLpDist p x f g < ε) := rfl

/-- Explicit membership characterization of `IsEmpLpCover`. -/
@[simp, grind =] theorem isEmpLpCover_iff {p ε : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {C : Finset (α → ℝ)} :
    IsEmpLpCover p ε ℱ x C ↔ ∀ f ∈ ℱ, ∃ g ∈ C, empLpDist p x f g < ε := Iff.rfl

/-- Every finite set covers the empty function class. -/
theorem isEmpLpCover_empty (p ε : ℝ) {n : ℕ} (x : Fin n → α) (C : Finset (α → ℝ)) :
    IsEmpLpCover p ε (∅ : Set (α → ℝ)) x C := fun _ hf ↦ False.elim hf

/-- Restriction of an empirical $L_p$ cover to a subclass $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem IsEmpLpCover.mono_set {p ε : ℝ} {n : ℕ} {ℱ 𝒢 : Set (α → ℝ)} {x : Fin n → α}
    {C : Finset (α → ℝ)} (hC : IsEmpLpCover p ε 𝒢 x C) (hsub : ℱ ⊆ 𝒢) :
    IsEmpLpCover p ε ℱ x C := fun f hf ↦ hC f (hsub hf)

/-- Monotonicity of `IsEmpLpCover` in the radius $\varepsilon_1 \le \varepsilon_2$. -/
theorem IsEmpLpCover.mono_eps {p ε₁ ε₂ : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {C : Finset (α → ℝ)} (hC : IsEmpLpCover p ε₁ ℱ x C) (hle : ε₁ ≤ ε₂) :
    IsEmpLpCover p ε₂ ℱ x C :=
  fun f hf ↦ let ⟨g, hg, hlt⟩ := hC f hf; ⟨g, hg, hlt.trans_le hle⟩

/-- Empirical $L_p$ $\varepsilon$-covering number $\mathcal{N}_p(\varepsilon, \mathcal{F}, x) \in
\mathbb{N}_\infty$, defined as the minimum cardinality of a finite strict empirical $L_p$
$\varepsilon$-cover of $\mathcal{F}$ on $x$ (or $\top$ if none exists). -/
@[expose] noncomputable def empLpCoveringNumber (p ε : ℝ) {n : ℕ} (ℱ : Set (α → ℝ))
    (x : Fin n → α) : ℕ∞ :=
  ⨅ (C : Finset (α → ℝ)) (_ : IsEmpLpCover p ε ℱ x C), (C.card : ℕ∞)

/-- Definitional expansion of `empLpCoveringNumber`. -/
lemma empLpCoveringNumber_def (p ε : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p ε ℱ x =
      ⨅ (C : Finset (α → ℝ)) (_ : IsEmpLpCover p ε ℱ x C), (C.card : ℕ∞) := rfl

/-- Any strict empirical $L_p$ $\varepsilon$-cover $C$ witnesses
$\mathcal{N}_p(\varepsilon, \mathcal{F}, x) \le |C|$. -/
theorem IsEmpLpCover.empLpCoveringNumber_le_card {p ε : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {C : Finset (α → ℝ)} (hC : IsEmpLpCover p ε ℱ x C) :
    empLpCoveringNumber p ε ℱ x ≤ (C.card : ℕ∞) := iInf₂_le C hC

/-- Empirical $L_p$ covering number of the empty class is $0$. -/
@[simp, grind =] theorem empLpCoveringNumber_empty (p ε : ℝ) {n : ℕ} (x : Fin n → α) :
    empLpCoveringNumber p ε (∅ : Set (α → ℝ)) x = 0 :=
  nonpos_iff_eq_zero.mp
    ((isEmpLpCover_empty p ε x ∅).empLpCoveringNumber_le_card.trans_eq (by simp))

/-- `empLpCoveringNumber` vanishes if and only if the function class is empty. -/
@[simp] theorem empLpCoveringNumber_eq_zero_iff (p ε : ℝ) {n : ℕ} (ℱ : Set (α → ℝ))
    (x : Fin n → α) : empLpCoveringNumber p ε ℱ x = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_,
    fun h ↦ h ▸ empLpCoveringNumber_empty p ε x⟩
  have hlt : empLpCoveringNumber p ε ℱ x < 1 := h0 ▸ zero_lt_one
  rw [empLpCoveringNumber_def, iInf_lt_iff] at hlt
  obtain ⟨C, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨hC, hcard⟩ := hlt
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hcard))
  obtain ⟨g, hg, _⟩ := hC f hf
  simp [hC0] at hg

/-- Covering number of a singleton class `{f}` is $1$ when $p > 0$ and $\varepsilon > 0$. -/
@[simp] theorem empLpCoveringNumber_singleton {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) {n : ℕ}
    (f : α → ℝ) (x : Fin n → α) :
    empLpCoveringNumber p ε ({f} : Set (α → ℝ)) x = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
  · have hcov : IsEmpLpCover p ε ({f} : Set (α → ℝ)) x {f} := fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]
      exact ⟨f, Finset.mem_singleton_self f, by simpa [empLpDist_self hp] using hε⟩
    simpa using hcov.empLpCoveringNumber_le_card
  · obtain ⟨g, hg, _⟩ := hC f (Set.mem_singleton f)
    exact_mod_cast Finset.one_le_card.mpr ⟨g, hg⟩

/-- Covariant monotonicity of `empLpCoveringNumber` in $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem empLpCoveringNumber_mono_set (p ε : ℝ) {n : ℕ} {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢)
    (x : Fin n → α) :
    empLpCoveringNumber p ε ℱ x ≤ empLpCoveringNumber p ε 𝒢 x :=
  le_iInf₂ fun _ hC ↦ (hC.mono_set hsub).empLpCoveringNumber_le_card

/-- Antitonicity of `empLpCoveringNumber` in the radius $\varepsilon_1 \le \varepsilon_2$. -/
theorem empLpCoveringNumber_anti_eps (p : ℝ) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) {n : ℕ}
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p ε₂ ℱ x ≤ empLpCoveringNumber p ε₁ ℱ x :=
  le_iInf₂ fun _ hC ↦ (hC.mono_eps hle).empLpCoveringNumber_le_card

/-- Scale-division inequality $\mathcal{N}_p(\delta, \beta^{-1}\mathcal{F}, x) \le
\mathcal{N}_p(\delta \beta, \mathcal{F}, x)$ for $p > 0$ and $\beta > 0$. -/
theorem empLpCoveringNumber_div_const {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) (δ : ℝ)
    {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p δ ((fun f a ↦ f a / β) '' ℱ) x ≤
      empLpCoveringNumber p (δ * β) ℱ x := by
  classical
  refine le_iInf₂ fun C hC ↦ ?_
  have hcov : IsEmpLpCover p δ ((fun f a ↦ f a / β) '' ℱ) x (C.image fun g a ↦ g a / β) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hC f hf
    refine ⟨fun a ↦ g a / β, Finset.mem_image_of_mem _ hg, ?_⟩
    rwa [empLpDist_div_const hp hβ, div_lt_iff₀ hβ]
  exact hcov.empLpCoveringNumber_le_card.trans (by exact_mod_cast Finset.card_image_le)

/-- Exact scale-division invariance $\mathcal{N}_p(\delta, \beta^{-1}\mathcal{F}, x) =
\mathcal{N}_p(\delta \beta, \mathcal{F}, x)$ for $p > 0$ and $\beta > 0$. -/
theorem empLpCoveringNumber_div_const_eq {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) (δ : ℝ)
    {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p δ ((fun f a ↦ f a / β) '' ℱ) x =
      empLpCoveringNumber p (δ * β) ℱ x := by
  refine le_antisymm (empLpCoveringNumber_div_const hp hβ δ ℱ x) ?_
  have hinv := empLpCoveringNumber_div_const hp (inv_pos.mpr hβ) (δ * β)
    ((fun f a ↦ f a / β) '' ℱ) x
  have himg : ((fun f a ↦ f a / β⁻¹) '' ((fun f a ↦ f a / β) '' ℱ)) = ℱ := by
    ext f; simp only [Set.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨g, hg, hgf⟩ ↦ ?_, fun hf ↦ ⟨f, hf, by ext a; field_simp [hβ.ne']⟩⟩
    have hgf' : g = f := funext fun a ↦ by
      have h1 : g a / β / β⁻¹ = f a := congr_fun hgf a
      field_simp [hβ.ne'] at h1; exact h1
    exact hgf' ▸ hg
  have hmul : δ * β * β⁻¹ = δ := by field_simp [hβ.ne']
  rw [himg, hmul] at hinv; exact hinv

/-- **Bounded cover extraction**: whenever $\mathcal{N}_p(\varepsilon, \mathcal{F}, x) < \infty$,
$p > 0$, $\beta \ge 0$, and every $f \in \mathcal{F}$ satisfies $|f| \le \beta$ globally on
$\alpha$, truncating an optimal cover at level $\beta$ produces a strict empirical $L_p$
$\varepsilon$-cover whose elements also satisfy $|g| \le \beta$ globally and have cardinality at
most $\mathcal{N}_p(\varepsilon, \mathcal{F}, x)$. -/
theorem exists_isEmpLpCover_bdd_of_ne_top {p ε β : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    (hfin : empLpCoveringNumber p ε ℱ x ≠ ⊤) (hp : 0 < p) (hβ : 0 ≤ β)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ β) :
    ∃ C : Finset (α → ℝ), IsEmpLpCover p ε ℱ x C ∧
      (∀ g ∈ C, ∀ a : α, |g a| ≤ β) ∧
      C.card ≤ (empLpCoveringNumber p ε ℱ x).toNat := by
  classical
  let m : ℕ := (empLpCoveringNumber p ε ℱ x).toNat
  have hlt : empLpCoveringNumber p ε ℱ x < (m + 1 : ℕ∞) := by
    rw [← ENat.natCast_toNat hfin]; exact_mod_cast Nat.lt_succ_self m
  rw [empLpCoveringNumber_def, iInf_lt_iff] at hlt
  obtain ⟨C₀, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨hC₀, hcard₀⟩ := hlt
  have hC₀_le : C₀.card ≤ m := Nat.lt_succ_iff.mp (by exact_mod_cast hcard₀)
  refine ⟨C₀.image (truncBetaFun β), fun f hf ↦ ?_, fun g hg a ↦ ?_,
    Finset.card_image_le.trans hC₀_le⟩
  · obtain ⟨g, hg, hfg⟩ := hC₀ f hf
    refine ⟨truncBetaFun β g, Finset.mem_image_of_mem _ hg, ?_⟩
    rw [← truncBetaFun_eq_self (hbdd f hf)]
    exact (empLpDist_truncBetaFun_le hp β x f g).trans_lt hfg
  · rcases Finset.mem_image.mp hg with ⟨g₀, _, rfl⟩
    exact abs_truncBetaFun_le hβ g₀ a

/-- **Uniform-approximation perturbation of empirical $L_p$ covering numbers**: if $p \ge 1$,
$\eta \ge 0$, and every $f \in \mathcal{F}$ can be approximated within $\eta$ on the sample $x$ by
some $g \in \mathcal{G}$, then $\mathcal{N}_p(\varepsilon, T_\beta \mathcal{F}, x) \le
\mathcal{N}_p(\varepsilon - \eta, T_\beta \mathcal{G}, x)$. -/
theorem empLpCoveringNumber_truncBetaFun_le_of_uniform_approx {p : ℝ} (hp : 1 ≤ p)
    (β ε : ℝ) {η : ℝ} (hη : 0 ≤ η) {n : ℕ} {ℱ 𝒢 : Set (α → ℝ)} {x : Fin n → α}
    (happrox : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ i : Fin n, |f (x i) - g (x i)| ≤ η) :
    empLpCoveringNumber p ε (truncBetaFun β '' ℱ) x ≤
      empLpCoveringNumber p (ε - η) (truncBetaFun β '' 𝒢) x := by
  refine le_iInf₂ fun C hC ↦ (IsEmpLpCover.empLpCoveringNumber_le_card ?_)
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hfg⟩ := happrox f hf
  obtain ⟨h, hh, hgh⟩ := hC (truncBetaFun β g) ⟨g, hg, rfl⟩
  have h1 : empLpDist p x (truncBetaFun β f) (truncBetaFun β g) ≤ η :=
    (empLpDist_truncBetaFun_le (zero_lt_one.trans_le hp) β x f g).trans
      (empLpDist_le_of_forall_le (zero_lt_one.trans_le hp) hη hfg)
  exact ⟨h, hh, by linarith [empLpDist_triangle hp x (truncBetaFun β f) (truncBetaFun β g) h]⟩

end EmpiricalLp

/-! ### 3. Dudley's Vector-Space Pseudo-Dimension Bound -/

section VectorSpacePseudoDim

/-- **Dudley's vector-space pseudo-dimension theorem (affine form)** (Dudley 1978; Györfi, Kohler,
Krzyżak, and Walk 2002, Theorem 9.5): if $W \subseteq (\alpha \to \mathbb{R})$ is a
finite-dimensional $\mathbb{R}$-linear subspace of dimension at most $d$, then every subset of an
affine translate $f_0 + W$ has pseudo-dimension at most $d$. -/
theorem HasPseudoDimLe.of_subset_affine_submodule_finrank_le {α : Type*}
    (W : Submodule ℝ (α → ℝ)) [Module.Finite ℝ W] {d : ℕ} (hdim : Module.finrank ℝ W ≤ d)
    (f₀ : α → ℝ) {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ {f | ∃ g ∈ W, f = f₀ + g}) :
    HasPseudoDimLe ℱ d := by
  refine hasPseudoDimLe_iff.mpr fun x y hshat ↦ ?_
  let T : (Fin (d + 1) → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun c ↦
        { toFun := fun g ↦ ∑ i : Fin (d + 1), c i * g.val (x i)
          map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r g ↦ by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun g ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ LinearMap.ext fun g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hlt : Module.finrank ℝ (Module.Dual ℝ W) < Module.finrank ℝ (Fin (d + 1) → ℝ) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]; exact Nat.lt_succ_of_le hdim
  have hex_c : ∃ c ∈ LinearMap.ker T, c ≠ 0 := by
    by_contra! hall
    exact LinearMap.ker_ne_bot_of_finrank_lt hlt ((Submodule.eq_bot_iff _).mpr hall)
  obtain ⟨c, hc_ker, hc_ne⟩ := hex_c
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
  simp only [Pi.zero_apply] at hi₀
  have hc_eval : ∀ g ∈ W, ∑ i : Fin (d + 1), c i * g (x i) = 0 := fun g hg ↦ by
    simpa [T] using LinearMap.congr_fun (LinearMap.mem_ker.mp hc_ker) ⟨g, hg⟩
  have hshat' := pseudoShatters_iff.mp hshat
  obtain ⟨f₁, hf₁, hiff₁⟩ := hshat' (fun i ↦ decide (0 < c i))
  obtain ⟨f₂, hf₂, hiff₂⟩ := hshat' (fun i ↦ decide (c i < 0))
  obtain ⟨g₁, hg₁, rfl⟩ := hsub hf₁
  obtain ⟨g₂, hg₂, rfl⟩ := hsub hf₂
  have hterm_pos_of_ne : ∀ i : Fin (d + 1), c i ≠ 0 → 0 < c i * (g₁ (x i) - g₂ (x i)) :=
    fun i hci ↦ by
      rcases lt_or_gt_of_ne hci with hneg | hpos
      · have h1 : ¬ y i < f₀ (x i) + g₁ (x i) := by simpa [not_lt.mpr hneg.le] using (hiff₁ i).not
        have h2 : y i < f₀ (x i) + g₂ (x i) := (hiff₂ i).mpr (decide_eq_true hneg)
        nlinarith
      · have h1 : y i < f₀ (x i) + g₁ (x i) := (hiff₁ i).mpr (decide_eq_true hpos)
        have h2 : ¬ y i < f₀ (x i) + g₂ (x i) := by simpa [not_lt.mpr hpos.le] using (hiff₂ i).not
        nlinarith
  have hterm_nonneg : ∀ i : Fin (d + 1), 0 ≤ c i * (g₁ (x i) - g₂ (x i)) := fun i ↦
    if hci : c i = 0 then by simp [hci] else (hterm_pos_of_ne i hci).le
  have hsum_pos : 0 < ∑ i : Fin (d + 1), c i * (g₁ (x i) - g₂ (x i)) :=
    Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, hterm_pos_of_ne i₀ hi₀⟩
  have hsum_zero : ∑ i : Fin (d + 1), c i * (g₁ (x i) - g₂ (x i)) = 0 :=
    hc_eval (g₁ - g₂) (W.sub_mem hg₁ hg₂)
  linarith

/-- **Dudley's vector-space pseudo-dimension theorem (linear form)**: every subset of a
finite-dimensional $\mathbb{R}$-linear subspace $W \subseteq (\alpha \to \mathbb{R})$ of dimension
at most $d$ has pseudo-dimension at most $d$. -/
theorem HasPseudoDimLe.of_subset_submodule_finrank_le {α : Type*}
    (W : Submodule ℝ (α → ℝ)) [Module.Finite ℝ W] {d : ℕ} (hdim : Module.finrank ℝ W ≤ d)
    {ℱ : Set (α → ℝ)} (hsub : ℱ ⊆ (W : Set (α → ℝ))) :
    HasPseudoDimLe ℱ d :=
  HasPseudoDimLe.of_subset_affine_submodule_finrank_le W hdim 0
    (fun f hf ↦ ⟨f, hsub hf, (zero_add f).symm⟩)

end VectorSpacePseudoDim

/-! ### 4. VC Hamming Packing and Pollard–Haussler Empirical $L_p$ Covering Bounds -/

section PollardHaussler

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_le_div_exp_one {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith

/-- **VC Hamming packing bound** on a finite nonempty universe $U$: any finite subfamily
$\mathcal{S} \subseteq \mathcal{C}$ of a VC-$V$ class ($V \ge 1$) whose distinct members disagree
on at least $\eta |U|$ elements of $U$ ($\eta \in (0, 1]$) satisfies
$|\mathcal{S}| \le 8 (4 / \eta)^{2V}$. -/
theorem HasVCDimLe.card_hammingSeparated_le {U : Type*} [Fintype U] [Nonempty U]
    {𝒞 : Set (Set U)} {V : ℕ} (hvc : HasVCDimLe 𝒞 V) (hV : 1 ≤ V)
    {S : Finset (Set U)} (hS : (S : Set (Set U)) ⊆ 𝒞) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsep : ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
      η * (Fintype.card U : ℝ) ≤
        (let _ := Classical.propDecidable;
          ((Finset.univ.filter fun u : U ↦ (u ∈ A) ≠ (u ∈ B)).card : ℝ))) :
    (S.card : ℝ) ≤ 8 * (4 / η) ^ (2 * V) := by
  classical
  let M : ℕ := S.card
  have h4η : 1 ≤ 4 / η := (one_le_div hη0).mpr (by linarith)
  by_cases hM : M ≤ 1
  · have hM' : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    linarith [one_le_pow₀ (n := 2 * V) h4η]
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  let x_log : ℝ := Real.log (2 * (M : ℝ)) / η
  let m : ℕ := max V ⌈x_log⌉₊
  have hVm : V ≤ m := le_max_left V _
  let N : ℕ := Fintype.card U
  have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) m
  have hbad_pair : ∀ A ∈ S, ∀ B ∈ S.erase A,
      (((Finset.univ : Finset (Fin m → U)).filter
        (fun z : Fin m → U ↦ ∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B))).card : ℝ) ≤
          (1 - η) ^ m * (N : ℝ) ^ m := by
    intro A hA B hB
    let EqAB : Finset U := Finset.univ.filter fun u : U ↦ (u ∈ A) ↔ (u ∈ B)
    let DiffAB : Finset U := Finset.univ.filter fun u : U ↦ (u ∈ A) ≠ (u ∈ B)
    have hpart : EqAB.card + DiffAB.card = N := by
      dsimp only [EqAB, DiffAB, N]; simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
      trans (∑ _u : U, 1)
      · exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : ((u ∈ A) ↔ (u ∈ B)) <;> simp [hu]
      · simp
    have hpartR : (EqAB.card : ℝ) + (DiffAB.card : ℝ) = (N : ℝ) := by exact_mod_cast hpart
    have hdiff_ge : η * (N : ℝ) ≤ (DiffAB.card : ℝ) := by
      convert hsep A hA B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm using 2
      exact congr_arg Finset.card (Finset.filter_congr_decidable _ _ _).symm
    have htuple_eq :
        ((Finset.univ : Finset (Fin m → U)).filter
          (fun z : Fin m → U ↦ ∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B))) =
        Fintype.piFinset (fun _ : Fin m ↦ EqAB) := by ext z; simp [EqAB, Fintype.mem_piFinset]
    rw [htuple_eq, Fintype.card_piFinset_const, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) m
  have hexp_decay : ((M : ℝ) - 1) * (1 - η) ^ m < 1 / 2 := by
    have hpow_le : (1 - η) ^ m ≤ Real.exp (-η * (m : ℝ)) := by
      calc (1 - η) ^ m ≤ (Real.exp (-η)) ^ m :=
            pow_le_pow_left₀ (sub_nonneg.mpr hη1) (by linarith [Real.add_one_le_exp (-η)]) m
        _ = Real.exp (-η * (m : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hm_ge_log : Real.log (2 * (M : ℝ)) ≤ η * (m : ℝ) := by
      have hceil : x_log ≤ (m : ℝ) :=
        (Nat.le_ceil x_log).trans (by exact_mod_cast le_max_right V ⌈x_log⌉₊)
      linarith [(div_le_iff₀ hη0).mp hceil]
    have hexp_le : Real.exp (-η * (m : ℝ)) ≤ (2 * (M : ℝ))⁻¹ :=
      (Real.exp_le_exp.mpr (show -η * (m : ℝ) ≤ -Real.log (2 * (M : ℝ)) by linarith)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log h2M_pos])
    have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    calc ((M : ℝ) - 1) * (1 - η) ^ m
        ≤ ((M : ℝ) - 1) * (2 * (M : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) (by linarith)
      _ < (M : ℝ) * (2 * (M : ℝ))⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr h2M_pos)
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  let Good (A : Set U) : Finset (Fin m → U) :=
    Finset.univ.filter fun z : Fin m → U ↦ ∀ B ∈ S.erase A, ¬ (∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B))
  have hgood_card : ∀ A ∈ S, (1 / 2 : ℝ) * (N : ℝ) ^ m ≤ ((Good A).card : ℝ) := by
    intro A hA
    let Bad : Finset (Fin m → U) := Finset.univ.filter fun z : Fin m → U ↦
      ¬ (∀ B ∈ S.erase A, ¬ (∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B)))
    have hpart : (Good A).card + Bad.card = N ^ m := by
      dsimp only [Good, Bad, N]; simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
      trans (∑ _z : Fin m → U, 1)
      · exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> rfl
      · simp
    have hpartR : ((Good A).card : ℝ) + (Bad.card : ℝ) = (N : ℝ) ^ m := by exact_mod_cast hpart
    have hbad_sub : Bad ⊆ (S.erase A).biUnion (fun B ↦
        Finset.univ.filter fun z : Fin m → U ↦ ∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B)) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨_, hz'⟩
      have hex : ∃ B ∈ S.erase A, ∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B) := by
        by_contra hno; exact hz' fun B hB hiff ↦ hno ⟨B, hB, hiff⟩
      obtain ⟨B, hB, hiff⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hiff⟩⟩
    have h1R : (Bad.card : ℝ) ≤ ∑ B ∈ S.erase A,
        ((Finset.univ.filter fun z : Fin m → U ↦
          ∀ s : Fin m, (z s ∈ A) ↔ (z s ∈ B)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have herase_card : ((S.erase A).card : ℝ) = (M : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hA, Nat.cast_sub (by omega), Nat.cast_one]
    have hbad_le : (Bad.card : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ m := by
      calc (Bad.card : ℝ)
          ≤ ∑ _B ∈ S.erase A, (1 - η) ^ m * (N : ℝ) ^ m :=
            h1R.trans (Finset.sum_le_sum fun B hB ↦ hbad_pair A hA B hB)
        _ = (((M : ℝ) - 1) * (1 - η) ^ m) * (N : ℝ) ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul, herase_card, mul_assoc]
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ m := mul_le_mul_of_nonneg_right hexp_decay.le hNm_pos.le
    linarith
  have hex_z : ∃ z₀ : Fin m → U, (M : ℝ) / 2 ≤ ((S.filter fun A ↦ z₀ ∈ Good A).card : ℝ) := by
    by_contra! hlt_all
    have hsum_lt : ∑ z : Fin m → U, ((S.filter fun A ↦ z ∈ Good A).card : ℝ) <
        ((M : ℝ) / 2) * (N : ℝ) ^ m :=
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hlt_all z).trans_eq
        (by simp [N, mul_comm])
    have hswap : ∑ z : Fin m → U, (S.filter fun A ↦ z ∈ Good A).card =
        ∑ A ∈ S, (Good A).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext z; simp
    have hswapR : ∑ z : Fin m → U, ((S.filter fun A ↦ z ∈ Good A).card : ℝ) =
        ∑ A ∈ S, ((Good A).card : ℝ) := by exact_mod_cast hswap
    have hsum_ge : ((M : ℝ) / 2) * (N : ℝ) ^ m ≤
        ∑ z : Fin m → U, ((S.filter fun A ↦ z ∈ Good A).card : ℝ) := by
      rw [hswapR]
      calc ((M : ℝ) / 2) * (N : ℝ) ^ m = ∑ _A ∈ S, (1 / 2 : ℝ) * (N : ℝ) ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]; dsimp [M]; ring
        _ ≤ ∑ A ∈ S, ((Good A).card : ℝ) := Finset.sum_le_sum hgood_card
    linarith
  obtain ⟨z₀, hz₀⟩ := hex_z
  let S₀ : Finset (Set U) := S.filter fun A ↦ z₀ ∈ Good A
  let trMap : Set U → Finset (Fin m) :=
    fun A ↦ let _ := Classical.propDecidable; Finset.univ.filter fun s : Fin m ↦ z₀ s ∈ A
  have htr_inj : Set.InjOn trMap (S₀ : Set (Set U)) := fun A hA B hB heq ↦ by
    by_contra hne
    have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2).2 B
      (Finset.mem_erase.mpr ⟨Ne.symm hne, (Finset.mem_filter.mp hB).1⟩)
    exact hnot fun s ↦ by simpa [trMap] using Finset.ext_iff.mp heq s
  have htr_sub : S₀.image trMap ⊆ tupleTrace 𝒞 z₀ := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨A, hA, rfl⟩
    exact filter_mem_tupleTrace (hS (Finset.mem_filter.mp hA).1) z₀
  have hsauer : (M : ℝ) / 2 ≤ (Real.exp 1 * (m : ℝ) / (V : ℝ)) ^ V := by
    have hcardR : (S₀.card : ℝ) ≤ ((tupleTrace 𝒞 z₀).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn htr_inj).symm.trans_le
        (Finset.card_le_card htr_sub)
    have hvc_le : ((tupleTrace 𝒞 z₀).card : ℝ) ≤
        ((Finset.range (V + 1)).sum (fun k ↦ m.choose k) : ℝ) := by
      exact_mod_cast hvc.card_tupleTrace_fin_le_sum_choose m z₀
    exact hz₀.trans (hcardR.trans (hvc_le.trans (sum_choose_le_exp_mul_div_pow hV hVm)))
  have h2M_le : 2 * (M : ℝ) ≤ 4 * (Real.exp 1 * (m : ℝ) / (V : ℝ)) ^ V := by linarith
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  by_cases hcase : ⌈x_log⌉₊ ≤ V
  · have hm_eq : m = V := max_eq_left hcase
    have hbase : Real.exp 1 * (m : ℝ) / (V : ℝ) ≤ 4 / η := by
      rw [hm_eq, mul_div_cancel_right₀ _ hV_pos.ne']
      exact exp_one_le_four.trans ((le_div_iff₀ hη0).mpr (by linarith))
    have hpow1 : (Real.exp 1 * (m : ℝ) / (V : ℝ)) ^ V ≤ (4 / η) ^ V :=
      pow_le_pow_left₀ (by positivity) hbase V
    linarith [pow_le_pow_right₀ h4η (by omega : V ≤ 2 * V)]
  · have hm_eq : m = ⌈x_log⌉₊ := max_eq_right (not_le.mp hcase).le
    have hx_gt_one : 1 < x_log := by
      by_contra hle
      have : ⌈x_log⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using not_lt.mp hle)
      omega
    have hm_lt : (m : ℝ) ≤ 2 * x_log := by
      rw [hm_eq]; linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx_gt_one.le)]
    let u : ℝ := (2 * (M : ℝ)) ^ ((2 * (V : ℝ))⁻¹)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos h2M_pos _
    have hlog_2M : Real.log (2 * (M : ℝ)) ≤ 2 * (V : ℝ) * u / Real.exp 1 := by
      have hru : u ^ (2 * V) = 2 * (M : ℝ) := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_pos.le, Nat.cast_mul, Nat.cast_ofNat,
          inv_mul_cancel₀ (by positivity), Real.rpow_one]
      have hlog_u : Real.log (2 * (M : ℝ)) = (2 * (V : ℝ)) * Real.log u := by
        rw [← hru, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := mul_le_mul_of_nonneg_left (log_le_div_exp_one hu_pos)
        (by positivity : 0 ≤ 2 * (V : ℝ))
      linarith [mul_div_assoc (2 * (V : ℝ)) u (Real.exp 1)]
    have hbase : Real.exp 1 * (m : ℝ) / (V : ℝ) ≤ (4 / η) * u := by
      have hm_le' : (m : ℝ) ≤ 4 * (V : ℝ) * u / (η * Real.exp 1) := by
        calc (m : ℝ) ≤ 2 * (Real.log (2 * (M : ℝ)) / η) := hm_lt
          _ ≤ 2 * ((2 * (V : ℝ) * u / Real.exp 1) / η) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_2M hη0.le) zero_le_two
          _ = 4 * (V : ℝ) * u / (η * Real.exp 1) := by ring
      calc Real.exp 1 * (m : ℝ) / (V : ℝ)
          ≤ Real.exp 1 * (4 * (V : ℝ) * u / (η * Real.exp 1)) / (V : ℝ) := by gcongr
        _ = (4 / η) * u := by field_simp [(Real.exp_pos 1).ne', hV_pos.ne', hη0.ne']
    have huV : u ^ V = √(2 * (M : ℝ)) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h2M_pos.le, Real.sqrt_eq_rpow]
      congr 1; field_simp [hV_pos.ne']
    have hpow : (Real.exp 1 * (m : ℝ) / (V : ℝ)) ^ V ≤ (4 / η) ^ V * √(2 * (M : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) hbase V).trans_eq (by rw [mul_pow, huV])
    have hsqrt_le : √(2 * (M : ℝ)) ≤ 4 * (4 / η) ^ V := by
      nlinarith [Real.sqrt_pos.mpr h2M_pos, Real.mul_self_sqrt h2M_pos.le]
    have hsq_both : 2 * (M : ℝ) ≤ (4 * (4 / η) ^ V) ^ 2 :=
      (Real.sq_sqrt h2M_pos.le).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2)
    have hrhs : (4 * (4 / η) ^ V) ^ 2 = 16 * (4 / η) ^ (2 * V) := by
      rw [mul_pow, ← pow_mul, mul_comm V 2]; norm_num
    linarith

private lemma card_grid_thresholds_ge {K : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ((K : ℝ) + 1) * (b - a) - 1 ≤
      (let _ := Classical.propDecidable;
        ((Finset.univ.filter fun k : Fin K ↦
          a ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
            ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < b).card : ℝ)) := by
  classical
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let A : ℝ := ((K : ℝ) + 1) * a
  let B : ℝ := ((K : ℝ) + 1) * b
  have hA0 : 0 ≤ A := mul_nonneg hK1_pos.le ha0
  have hBK : B ≤ ((K + 1 : ℕ) : ℝ) := by dsimp [B]; push_cast; nlinarith
  let L : ℕ := max 1 ⌈A⌉₊
  let R : ℕ := ⌈B⌉₊
  have hR_le : R ≤ K + 1 := Nat.ceil_le.mpr hBK
  have hcard_ge : (Finset.Ico L R).card ≤
      (Finset.univ.filter fun k : Fin K ↦
        a ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
          ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < b).card := by
    by_cases hK0 : K = 0
    · subst hK0; have : 1 ≤ L := le_max_left 1 _
      simp [Finset.Ico_eq_empty (by omega : ¬ L < R)]
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      let f : ℕ → Fin K := fun j ↦ if hj : j - 1 < K then ⟨j - 1, hj⟩ else ⟨0, hK_pos⟩
      have hf_maps : ∀ j ∈ Finset.Ico L R, f j ∈ Finset.univ.filter fun k : Fin K ↦
          a ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
            ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < b := fun j hj ↦ by
        rcases Finset.mem_Ico.mp hj with ⟨hLj, hjR⟩
        have hj1 : 1 ≤ j := (le_max_left 1 ⌈A⌉₊).trans hLj
        have hjK : j - 1 < K := by omega
        have hjcast : ((f j).val : ℝ) + 1 = (j : ℝ) := by
          simp only [f, hjK, ↓reduceDIte]; rw [Nat.cast_sub hj1, Nat.cast_one, sub_add_cancel]
        have hAj : A ≤ (j : ℝ) :=
          (Nat.le_ceil A).trans (by exact_mod_cast (le_max_right 1 ⌈A⌉₊).trans hLj)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hjcast, le_div_iff₀ hK1_pos]; simpa [A, mul_comm] using hAj
        · rw [hjcast, div_lt_iff₀ hK1_pos]; simpa [B, mul_comm] using Nat.lt_ceil.mp hjR
      have hf_inj : Set.InjOn f (Finset.Ico L R : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rcases Finset.mem_Ico.mp hj₁ with ⟨hLj₁, hj₁R⟩
        rcases Finset.mem_Ico.mp hj₂ with ⟨hLj₂, hj₂R⟩
        have h1 : 1 ≤ j₁ := (le_max_left 1 ⌈A⌉₊).trans hLj₁
        have h2 : 1 ≤ j₂ := (le_max_left 1 ⌈A⌉₊).trans hLj₂
        have hk₁ : j₁ - 1 < K := by omega
        have hk₂ : j₂ - 1 < K := by omega
        have hval := congr_arg Fin.val heq
        simp only [f, hk₁, hk₂, ↓reduceDIte] at hval; omega
      exact Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hIcoR : (R : ℝ) - (L : ℝ) ≤ ((Finset.Ico L R).card : ℝ) := by
    rw [Nat.card_Ico]
    by_cases hLR : L ≤ R
    · rw [Nat.cast_sub hLR]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hLR), Nat.cast_zero]
      have : (R : ℝ) < (L : ℝ) := by exact_mod_cast not_le.mp hLR
      linarith
  have hL_le_A1 : (L : ℝ) ≤ A + 1 := by
    dsimp [L]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hA0).le
  have hcardR : ((Finset.Ico L R).card : ℝ) ≤
      ((Finset.univ.filter fun k : Fin K ↦
        a ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
          ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < b).card : ℝ) := by exact_mod_cast hcard_ge
  have hfinal : ((K : ℝ) + 1) * (b - a) - 1 ≤
      ((Finset.univ.filter fun k : Fin K ↦
        a ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
          ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < b).card : ℝ) := by
    have hBA : B - A = ((K : ℝ) + 1) * (b - a) := by dsimp [A, B]; ring
    linarith [Nat.le_ceil B]
  convert hfinal using 2
  exact congr_arg Finset.card (Finset.filter_congr_decidable _ _ _)

private lemma hasVCDimLe_preimage_image {U β : Type*} (Ψ : U → β) {𝒞 : Set (Set β)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) :
    HasVCDimLe ((fun C ↦ Ψ ⁻¹' C) '' 𝒞) d := by
  classical
  refine hasVCDimLe_iff.mpr fun S hcard hshat ↦ ?_
  have hinj : Set.InjOn Ψ (S : Set U) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    by_contra hne
    obtain ⟨_, ⟨C, _, rfl⟩, hC⟩ := shattersSet_iff.mp hshat (Set.singleton_subset_iff.mpr hu₁)
    have h1 : u₁ ∈ (S : Set U) ∩ Ψ ⁻¹' C := hC.symm ▸ Set.mem_singleton u₁
    have h2 : u₂ ∈ (S : Set U) ∩ Ψ ⁻¹' C := ⟨hu₂, show Ψ u₂ ∈ C from heq ▸ h1.2⟩
    rw [hC] at h2
    exact hne (Set.mem_singleton_iff.mp h2).symm
  have himg_card : (S.image Ψ).card = d + 1 := by rw [Finset.card_image_of_injOn hinj, hcard]
  refine hasVCDimLe_iff.mp hvc (S.image Ψ) himg_card (shattersSet_iff.mpr fun T hT ↦ ?_)
  obtain ⟨_, ⟨C, hC, rfl⟩, hpre⟩ :=
    shattersSet_iff.mp hshat (T := (S : Set U) ∩ Ψ ⁻¹' T) Set.inter_subset_left
  refine ⟨C, hC, ?_⟩
  ext b; rw [Finset.coe_image] at hT ⊢
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, huC⟩
    have hu' : u ∈ (S : Set U) ∩ Ψ ⁻¹' C := ⟨hu, huC⟩
    rw [hpre] at hu'; exact hu'.2
  · intro hb
    obtain ⟨u, hu, rfl⟩ := hT hb
    have hu' : u ∈ (S : Set U) ∩ Ψ ⁻¹' T := ⟨hu, hb⟩
    rw [← hpre] at hu'; exact ⟨⟨u, hu, rfl⟩, hu'.2⟩

/-- **Pollard–Haussler sample-size-independent empirical $L_p$ covering bound** (Pollard 1984;
Haussler 1995; Györfi, Kohler, Krzyżak, and Walk 2002, Theorem 9.4): if $\mathcal{F} \subseteq
[-\beta, \beta]^\alpha$ ($\beta > 0$) has pseudo-dimension at most $V$, then for every $p \ge 1$,
$\varepsilon \in (0, 2\beta]$, $n \in \mathbb{N}$, and $x : \mathrm{Fin}\,n \to \alpha$,
$\mathcal{N}_p(\varepsilon, \mathcal{F}, x) < \infty$ and
$\mathcal{N}_p(\varepsilon, \mathcal{F}, x) \le
8 \bigl(6 (2\beta / \varepsilon)^p\bigr)^{2 \max(V, 1)}$. -/
theorem HasPseudoDimLe.empLpCoveringNumber_le {α : Type*} {ℱ : Set (α → ℝ)} {V : ℕ}
    (hpdim : HasPseudoDimLe ℱ V) {β p ε : ℝ} (hβ : 0 < β)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ β) (hp : 1 ≤ p) (hε0 : 0 < ε) (hεβ : ε ≤ 2 * β)
    {n : ℕ} (x : Fin n → α) :
    empLpCoveringNumber p ε ℱ x ≠ ⊤ ∧
      ((empLpCoveringNumber p ε ℱ x).toNat : ℝ) ≤
        8 * (6 * (2 * β / ε) ^ p) ^ (2 * max V 1) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let V' : ℕ := max V 1
  have hV'1 : 1 ≤ V' := le_max_right V 1
  have hpdim' : HasPseudoDimLe ℱ V' := HasPseudoDimLe.mono_dim (le_max_left V 1) hpdim
  let Bnd : ℝ := 8 * (6 * (2 * β / ε) ^ p) ^ (2 * V')
  have hBnd_ge_one : 1 ≤ Bnd := by
    have hratio : 1 ≤ (2 * β / ε) ^ p := Real.one_le_rpow ((one_le_div hε0).mpr hεβ) hp0.le
    have hpow : (1 : ℝ) ≤ (6 * (2 * β / ε) ^ p) ^ (2 * V') := one_le_pow₀ (by linarith)
    dsimp [Bnd]; linarith
  suffices hex_cov : ∃ C : Finset (α → ℝ), IsEmpLpCover p ε ℱ x C ∧ (C.card : ℝ) ≤ Bnd by
    obtain ⟨C, hC, hcard⟩ := hex_cov
    have hle := hC.empLpCoveringNumber_le_card
    have hne_top : empLpCoveringNumber p ε ℱ x ≠ ⊤ :=
      ne_of_lt (hle.trans_lt (ENat.natCast_lt_top C.card))
    have htoNat : (empLpCoveringNumber p ε ℱ x).toNat ≤ C.card := by
      rwa [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_top]
    exact ⟨hne_top, (Nat.cast_le.mpr htoNat).trans hcard⟩
  by_cases hℱ : ℱ = ∅
  · subst hℱ
    exact ⟨∅, isEmpLpCover_empty p ε x ∅, by
      simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity⟩
  obtain ⟨f_wit, _⟩ := Set.ne_empty_iff_nonempty.mp hℱ
  by_cases hn : n = 0
  · exact ⟨{f_wit}, fun _ _ ↦
      ⟨f_wit, Finset.mem_singleton_self _, by simpa [empLpDist, hn] using hε0⟩,
      by simpa using hBnd_ge_one⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have h2β_pos : 0 < 2 * β := by positivity
  let δ : ℝ := (ε / (2 * β)) ^ p
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (div_pos hε0 h2β_pos) p
  have hδ1 : δ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hε0.le h2β_pos.le) ((div_le_one h2β_pos).mpr hεβ) hp0.le
  let η : ℝ := (2 / 3 : ℝ) * δ
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  let K : ℕ := ⌈3 / δ⌉₊
  have hK_pos : 0 < K := by
    have h3 : ((3 : ℕ) : ℝ) ≤ 3 / δ := by simpa using (le_div_iff₀ hδ0).mpr (by linarith)
    have : 3 ≤ K := Nat.cast_le.mp (h3.trans (Nat.le_ceil _))
    omega
  have hKδ : 3 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ0).mp (Nat.le_ceil (3 / δ))
  have : Nonempty (Fin n × Fin K) := ⟨(⟨0, hn_pos⟩, ⟨0, hK_pos⟩)⟩
  let Ψ : Fin n × Fin K → α × ℝ :=
    fun ik ↦ (x ik.1, -β + 2 * β * (((ik.2.val : ℝ) + 1) / ((K : ℝ) + 1)))
  let A_of : (α → ℝ) → Set (Fin n × Fin K) := fun f ↦ Ψ ⁻¹' subgraphSet f
  let 𝒞 : Set (Set (Fin n × Fin K)) := (fun C ↦ Ψ ⁻¹' C) '' subgraphClass ℱ
  have hvc𝒞 : HasVCDimLe 𝒞 V' := by
    rw [hasPseudoDimLe_def] at hpdim'; exact hasVCDimLe_preimage_image Ψ hpdim'
  let IsSep (P : Finset (α → ℝ)) : Prop :=
    (P : Set (α → ℝ)) ⊆ ℱ ∧ ∀ f ∈ P, ∀ g ∈ P, f ≠ g → ε ≤ empLpDist p x f g
  have hpack_le : ∀ P : Finset (α → ℝ), IsSep P → (P.card : ℝ) ≤ Bnd := by
    intro P ⟨hPℱ, hPsep⟩
    have hpair_hamming : ∀ f ∈ P, ∀ g ∈ P, f ≠ g →
        η * (Fintype.card (Fin n × Fin K) : ℝ) ≤
          ((Finset.univ.filter fun u : Fin n × Fin K ↦
            (u ∈ A_of f) ≠ (u ∈ A_of g)).card : ℝ) := by
      intro f hf g hg hfg
      have hf_bdd := hbdd f (hPℱ hf)
      have hg_bdd := hbdd g (hPℱ hg)
      let uf : Fin n → ℝ := fun i ↦ (f (x i) + β) / (2 * β)
      let ug : Fin n → ℝ := fun i ↦ (g (x i) + β) / (2 * β)
      have huf0 : ∀ i, 0 ≤ uf i := fun i ↦
        div_nonneg (by linarith [(abs_le.mp (hf_bdd (x i))).1]) h2β_pos.le
      have huf1 : ∀ i, uf i ≤ 1 := fun i ↦
        (div_le_one h2β_pos).mpr (by linarith [(abs_le.mp (hf_bdd (x i))).2])
      have hug0 : ∀ i, 0 ≤ ug i := fun i ↦
        div_nonneg (by linarith [(abs_le.mp (hg_bdd (x i))).1]) h2β_pos.le
      have hug1 : ∀ i, ug i ≤ 1 := fun i ↦
        (div_le_one h2β_pos).mpr (by linarith [(abs_le.mp (hg_bdd (x i))).2])
      have hdiff_eq : ∀ i, |f (x i) - g (x i)| = (2 * β) * |uf i - ug i| := fun i ↦ by
        have hsub : f (x i) - g (x i) = (2 * β) * (uf i - ug i) := by
          dsimp [uf, ug]; field_simp [h2β_pos.ne']; ring
        rw [hsub, abs_mul, abs_of_pos h2β_pos]
      have hsum_p_ge : δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |uf i - ug i| ^ p := by
        have hdist_ge := hPsep f hf g hg hfg
        rw [empLpDist_of_ne_zero hn] at hdist_ge
        have hrpow := Real.rpow_le_rpow (div_nonneg hε0.le h2β_pos.le)
          (div_le_div_of_nonneg_right hdist_ge h2β_pos.le) hp0.le
        rw [Real.div_rpow (Real.rpow_nonneg
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) p⁻¹) h2β_pos.le,
          Real.rpow_inv_rpow
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) hp0.ne'] at hrpow
        refine hrpow.trans_eq ?_
        rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdiff_eq i, Real.mul_rpow h2β_pos.le (abs_nonneg _)]
        field_simp [(Real.rpow_pos_of_pos h2β_pos p).ne']
      have hsum_l1_ge : δ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |uf i - ug i| :=
        hsum_p_ge.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_self_of_le_one (abs_nonneg _)
            (abs_sub_le_iff.mpr ⟨by linarith [huf1 i, hug0 i], by linarith [hug1 i, huf0 i]⟩) hp)
          (inv_nonneg.mpr (Nat.cast_nonneg n)))
      have hcoord_count : ∀ i : Fin n,
          ((K : ℝ) + 1) * |uf i - ug i| - 1 ≤
            ((Finset.univ.filter fun k : Fin K ↦
              ((i, k) ∈ A_of f) ≠ ((i, k) ∈ A_of g)).card : ℝ) := fun i ↦ by
        let ai : ℝ := min (uf i) (ug i)
        let bi : ℝ := max (uf i) (ug i)
        have hba : bi - ai = |uf i - ug i| := by
          dsimp [ai, bi]; rcases le_total (uf i) (ug i) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (by linarith)]
        have hsub_grid :
            (Finset.univ.filter fun k : Fin K ↦
              ai ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
                ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < bi) ⊆
            (Finset.univ.filter fun k : Fin K ↦
              ((i, k) ∈ A_of f) ≠ ((i, k) ∈ A_of g)) := fun k hk ↦ by
          rcases (Finset.mem_filter.mp hk).2 with ⟨hlo, hhi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          have hmem_f : (i, k) ∈ A_of f ↔ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < uf i := by
            simp only [A_of, Ψ, Set.mem_preimage, mem_subgraphSet_iff]; dsimp [uf]
            exact ⟨fun h ↦ (lt_div_iff₀ h2β_pos).mpr (by linarith),
              fun h ↦ by linarith [(lt_div_iff₀ h2β_pos).mp h]⟩
          have hmem_g : (i, k) ∈ A_of g ↔ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < ug i := by
            simp only [A_of, Ψ, Set.mem_preimage, mem_subgraphSet_iff]; dsimp [ug]
            exact ⟨fun h ↦ (lt_div_iff₀ h2β_pos).mpr (by linarith),
              fun h ↦ by linarith [(lt_div_iff₀ h2β_pos).mp h]⟩
          rw [ne_eq, propext hmem_f, propext hmem_g]
          rcases le_total (uf i) (ug i) with hle | hle
          · have h1 : uf i ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) := by simpa [ai, hle] using hlo
            have h2 : ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < ug i := by simpa [bi, hle] using hhi
            exact fun heq ↦ (not_lt.mpr h1) (heq.mpr h2)
          · have h1 : ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < uf i := by simpa [bi, hle] using hhi
            have h2 : ug i ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) := by simpa [ai, hle] using hlo
            exact fun heq ↦ (not_lt.mpr h2) (heq.mp h1)
        have hgrid := card_grid_thresholds_ge (K := K) (le_min (huf0 i) (hug0 i))
          (max_le (huf1 i) (hug1 i))
        have hgrid' : ((K : ℝ) + 1) * (bi - ai) - 1 ≤
            ((Finset.univ.filter fun k : Fin K ↦
              ai ≤ ((k.val : ℝ) + 1) / ((K : ℝ) + 1) ∧
                ((k.val : ℝ) + 1) / ((K : ℝ) + 1) < bi).card : ℝ) := by
          convert hgrid using 2
          exact congr_arg Finset.card (Finset.filter_congr_decidable _ _ _).symm
        rw [hba] at hgrid'
        exact hgrid'.trans (by exact_mod_cast Finset.card_le_card hsub_grid)
      have hprod_sum :
          (Finset.univ.filter fun u : Fin n × Fin K ↦
            (u ∈ A_of f) ≠ (u ∈ A_of g)).card =
          ∑ i : Fin n, (Finset.univ.filter fun k : Fin K ↦
            ((i, k) ∈ A_of f) ≠ ((i, k) ∈ A_of g)).card := by
        simp_rw [Finset.card_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hsum_abs_ge : (n : ℝ) * δ ≤ ∑ i : Fin n, |uf i - ug i| := by
        simpa [← mul_assoc, mul_inv_cancel₀ hn_posR.ne'] using
          mul_le_mul_of_nonneg_left hsum_l1_ge hn_posR.le
      have hsum_tot :
          (n : ℝ) * (((K : ℝ) + 1) * δ - 1) ≤
            ((Finset.univ.filter fun u : Fin n × Fin K ↦
              (u ∈ A_of f) ≠ (u ∈ A_of g)).card : ℝ) := by
        rw [hprod_sum, Nat.cast_sum]
        calc (n : ℝ) * (((K : ℝ) + 1) * δ - 1)
            = ((K : ℝ) + 1) * ((n : ℝ) * δ) - (n : ℝ) := by ring
          _ ≤ ((K : ℝ) + 1) * (∑ i : Fin n, |uf i - ug i|) - (n : ℝ) := by gcongr
          _ = ∑ i : Fin n, (((K : ℝ) + 1) * |uf i - ug i| - 1) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
          _ ≤ ∑ i : Fin n, ((Finset.univ.filter fun k : Fin K ↦
                ((i, k) ∈ A_of f) ≠ ((i, k) ∈ A_of g)).card : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hcoord_count i
      have hη_le : η * (Fintype.card (Fin n × Fin K) : ℝ) ≤
          (n : ℝ) * (((K : ℝ) + 1) * δ - 1) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, η]
        nlinarith [hKδ, hδ0, hn_posR]
      exact hη_le.trans hsum_tot
    have hA_inj : Set.InjOn A_of (P : Set (α → ℝ)) := fun f hf g hg heq ↦ by
      by_contra hne
      have hge := hpair_hamming f hf g hg hne
      rw [heq] at hge
      simp only [ne_self_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero] at hge
      nlinarith [show (0 : ℝ) < Fintype.card (Fin n × Fin K) from Nat.cast_pos.mpr Fintype.card_pos]
    let S : Finset (Set (Fin n × Fin K)) := P.image A_of
    have hS_sub : (S : Set (Set (Fin n × Fin K))) ⊆ 𝒞 := by
      rw [Finset.coe_image]; rintro _ ⟨f, hf, rfl⟩
      exact ⟨subgraphSet f, mem_subgraphClass_iff.mpr ⟨f, hPℱ hf, rfl⟩, rfl⟩
    have hS_sep : ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
        η * (Fintype.card (Fin n × Fin K) : ℝ) ≤
          (let _ := Classical.propDecidable;
            ((Finset.univ.filter fun u : Fin n × Fin K ↦ (u ∈ A) ≠ (u ∈ B)).card : ℝ)) := by
      intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨g, hg, rfl⟩
      convert hpair_hamming f hf g hg (fun h ↦ hAB (congr_arg A_of h)) using 2
      exact congr_arg Finset.card (Finset.filter_congr_decidable _ _ _)
    have hvc_bound := hvc𝒞.card_hammingSeparated_le hV'1 hS_sub hη0 hη1 hS_sep
    have h4η_eq : 4 / η = 6 * (2 * β / ε) ^ p := by
      dsimp [η, δ]; rw [Real.div_rpow hε0.le h2β_pos.le, Real.div_rpow h2β_pos.le hε0.le]
      field_simp [(Real.rpow_pos_of_pos hε0 p).ne', (Real.rpow_pos_of_pos h2β_pos p).ne']; ring
    rw [(Finset.card_image_of_injOn hA_inj).symm]
    simpa [Bnd, h4η_eq] using hvc_bound
  let Kset : Set ℕ := {k : ℕ | ∃ P : Finset (α → ℝ), IsSep P ∧ P.card = k}
  have hKset_bdd : BddAbove Kset := ⟨⌊Bnd⌋₊, fun _ ⟨P, hP, hk⟩ ↦ hk ▸ Nat.le_floor (hpack_le P hP)⟩
  obtain ⟨P_max, hP_max_sep, hP_max_card⟩ :=
    Nat.sSup_mem (⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩ : Kset.Nonempty) hKset_bdd
  refine ⟨P_max, fun f hf ↦ ?_, hpack_le P_max hP_max_sep⟩
  by_contra! hfar
  have hf_notMem : f ∉ P_max := fun hmem ↦ by
    have := hfar f hmem; rw [empLpDist_self hp0] at this; linarith
  have hins_sep : IsSep (insert f P_max) := by
    refine ⟨Finset.coe_insert f P_max ▸ Set.insert_subset hf hP_max_sep.1,
      fun g₁ hg₁ g₂ hg₂ hne ↦ ?_⟩
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
    · exact False.elim (hne rfl)
    · exact hfar g₂ hg₂'
    · rw [empLpDist_comm]; exact hfar g₁ hg₁'
    · exact hP_max_sep.2 g₁ hg₁' g₂ hg₂' hne
  have hle_sup :=
    le_csSup hKset_bdd (⟨insert f P_max, hins_sep, rfl⟩ : (insert f P_max).card ∈ Kset)
  rw [Finset.card_insert_of_notMem hf_notMem, ← hP_max_card] at hle_sup; omega

end PollardHaussler

/-! ### 5. Canonical `[Nontrivial]` Positive and Sharpness Witnesses -/

section CanonicalWitnesses

/-- Dudley's vector-space theorem and truncation preservation yield $\mathrm{Pdim} \le 2$ for the
truncated affine class $T_\beta(\mathrm{affineRealClass})$ on $\mathbb{R}$. -/
theorem hasPseudoDimLe_truncBetaFun_affineRealClass (β : ℝ) :
    HasPseudoDimLe (truncBetaFun β '' affineRealClass) 2 := by
  classical
  let G : Finset (ℝ → ℝ) := {id, Function.const ℝ 1}
  let W : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (G : Set (ℝ → ℝ))
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ G.finite_toSet
  have hdim : Module.finrank ℝ W ≤ 2 :=
    (finrank_span_le_card (G : Set (ℝ → ℝ))).trans
      (by rw [Finset.toFinset_coe]; exact (Finset.card_insert_le _ _).trans (by simp))
  have hsub : affineRealClass ⊆ (W : Set (ℝ → ℝ)) := fun f hf ↦ by
    obtain ⟨a, b, rfl⟩ := mem_affineRealClass_iff.mp hf
    have hid : (id : ℝ → ℝ) ∈ W := Submodule.subset_span (by simp [G])
    have h1 : Function.const ℝ (1 : ℝ) ∈ W := Submodule.subset_span (by simp [G])
    have hEq : (fun x ↦ a * x + b) = a • (id : ℝ → ℝ) + b • Function.const ℝ (1 : ℝ) := by
      ext t; simp
    exact hEq ▸ W.add_mem (W.smul_mem a hid) (W.smul_mem b h1)
  exact (HasPseudoDimLe.of_subset_submodule_finrank_le W hdim hsub).image_truncBetaFun β

/-- Uniform sample-size-independent Pollard–Haussler bound on truncated affine functions on
$\mathbb{R}$. -/
theorem empLpCoveringNumber_truncBetaFun_affineRealClass_le {β p ε : ℝ} (hβ : 0 < β)
    (hp : 1 ≤ p) (hε0 : 0 < ε) (hεβ : ε ≤ 2 * β) {n : ℕ} (x : Fin n → ℝ) :
    empLpCoveringNumber p ε (truncBetaFun β '' affineRealClass) x ≠ ⊤ ∧
      ((empLpCoveringNumber p ε (truncBetaFun β '' affineRealClass) x).toNat : ℝ) ≤
        8 * (6 * (2 * β / ε) ^ p) ^ 4 := by
  simpa using (hasPseudoDimLe_truncBetaFun_affineRealClass β).empLpCoveringNumber_le hβ
    (by rintro _ ⟨f, _, rfl⟩ a; exact abs_truncBetaFun_le hβ.le f a) hp hε0 hεβ x

/-- Class of $\{0, 1\}$-valued functions on $\mathbb{N}$. -/
@[expose] def boolNatClass : Set (ℕ → ℝ) := {f : ℕ → ℝ | ∀ k : ℕ, f k = 0 ∨ f k = 1}

/-- Definitional expansion of `boolNatClass`. -/
lemma boolNatClass_def : boolNatClass = {f : ℕ → ℝ | ∀ k : ℕ, f k = 0 ∨ f k = 1} := rfl

/-- Membership characterization for `boolNatClass`. -/
@[simp, grind =] theorem mem_boolNatClass_iff {f : ℕ → ℝ} :
    f ∈ boolNatClass ↔ ∀ k : ℕ, f k = 0 ∨ f k = 1 := Iff.rfl

/-- Every function in `boolNatClass` is uniformly bounded by $1$ in absolute value. -/
theorem abs_le_one_of_mem_boolNatClass {f : ℕ → ℝ} (hf : f ∈ boolNatClass) (k : ℕ) :
    |f k| ≤ 1 := by
  rcases mem_boolNatClass_iff.mp hf k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- `boolNatClass` fails to have finite pseudo-dimension on $\mathbb{N}$. -/
theorem not_hasPseudoDimLe_boolNatClass (d : ℕ) : ¬ HasPseudoDimLe boolNatClass d := by
  refine fun h ↦ hasPseudoDimLe_iff.mp h (fun i : Fin (d + 1) ↦ i.val) (fun _ ↦ 1 / 2)
    (pseudoShatters_iff.mpr fun γ ↦ ?_)
  let f : ℕ → ℝ := fun k ↦ if hk : k < d + 1 then (if γ ⟨k, hk⟩ = true then 1 else 0) else 0
  refine ⟨f, mem_boolNatClass_iff.mpr fun k ↦ ?_, fun i ↦ ?_⟩
  · by_cases hk : k < d + 1
    · simp only [f, hk, ↓reduceDIte]; split_ifs <;> simp
    · simp only [f, hk, ↓reduceDIte]; exact Or.inl trivial
  · simp only [f, i.isLt, ↓reduceDIte]; cases γ i <;> norm_num

/-- **Unbounded empirical $L_1$ covering numbers without finite pseudo-dimension**: although every
$f \in \mathrm{boolNatClass}$ satisfies $|f| \le 1$, for every $M \in \mathbb{N}$ there exist a
sample size $n$ and $x : \mathrm{Fin}\,n \to \mathbb{N}$ with
$M \le \mathcal{N}_1(1 / 4, \mathrm{boolNatClass}, x)$. -/
theorem exists_sample_empLpCoveringNumber_boolNatClass_ge (M : ℕ) :
    ∃ (n : ℕ) (x : Fin n → ℕ),
      (M : ℕ∞) ≤ empLpCoveringNumber 1 (1 / 4) boolNatClass x := by
  classical
  let n : ℕ := Fintype.card (Fin M → Bool)
  have hn_ne : n ≠ 0 := Fintype.card_ne_zero
  let e : Fin n ≃ (Fin M → Bool) := (Fintype.equivFin (Fin M → Bool)).symm
  let x : Fin n → ℕ := fun i ↦ i.val
  let f_coord : Fin M → (ℕ → ℝ) := fun r k ↦
    if hk : k < n then (if e ⟨k, hk⟩ r = true then 1 else 0) else 0
  have hf_mem : ∀ r : Fin M, f_coord r ∈ boolNatClass := fun r ↦
    mem_boolNatClass_iff.mpr fun k ↦ by
      by_cases hk : k < n
      · simp only [f_coord, hk, ↓reduceDIte]; split_ifs <;> simp
      · simp only [f_coord, hk, ↓reduceDIte]; exact Or.inl trivial
  have hf_dist : ∀ r s : Fin M, r ≠ s → empLpDist 1 x (f_coord r) (f_coord s) = 1 / 2 := by
    intro r s hrs
    rw [empLpDist_of_ne_zero hn_ne]; simp only [inv_one, Real.rpow_one]
    have hval : ∀ i : Fin n, |f_coord r (x i) - f_coord s (x i)| =
        if e i r ≠ e i s then (1 : ℝ) else 0 := fun i ↦ by
      simp only [f_coord, x, i.isLt, ↓reduceDIte, Fin.eta]
      cases e i r <;> cases e i s <;> simp
    simp_rw [hval, Equiv.sum_comp e fun u ↦ if u r ≠ u s then (1 : ℝ) else 0]
    let flip : (Fin M → Bool) ≃ (Fin M → Bool) :=
      { toFun := fun u ↦ Function.update u r (!u r)
        invFun := fun u ↦ Function.update u r (!u r)
        left_inv := fun u ↦ by ext j; by_cases hj : j = r <;> simp [hj]
        right_inv := fun u ↦ by ext j; by_cases hj : j = r <;> simp [hj] }
    have h2sum : 2 * (∑ u : Fin M → Bool, if u r ≠ u s then (1 : ℝ) else 0) = (n : ℝ) := by
      have hflip_sum := Equiv.sum_comp flip fun u ↦ if u r ≠ u s then (1 : ℝ) else 0
      have hpair : ∀ u : Fin M → Bool,
          (if u r ≠ u s then (1 : ℝ) else 0) + (if (flip u) r ≠ (flip u) s then (1 : ℝ) else 0) =
            1 := fun u ↦ by
        simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hrs.symm]
        cases u r <;> cases u s <;> norm_num
      have hadd := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun u _ ↦ hpair u
      rw [Finset.sum_add_distrib, hflip_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] at hadd
      dsimp [n]; linarith
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
    field_simp [hn_posR.ne']; linarith
  refine ⟨n, x, le_iInf₂ fun C hC ↦ ?_⟩
  choose pick hpick_mem hpick_lt using fun r : Fin M ↦ hC (f_coord r) (hf_mem r)
  have hpick_inj : Function.Injective pick := fun r s heq ↦ by
    by_contra hrs
    have h1 := hpick_lt r
    have h2 := hpick_lt s
    rw [← heq, empLpDist_comm] at h2
    have htri := empLpDist_triangle le_rfl x (f_coord r) (pick r) (f_coord s)
    rw [hf_dist r s hrs] at htri; linarith
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin M))) pick
    (fun r _ ↦ hpick_mem r) hpick_inj.injOn
  exact_mod_cast (by simpa using hcard : M ≤ C.card)

/-- `[Nontrivial]` separation witness combining Dudley's vector-space bound and Pollard–Haussler
polynomial sample-size-independent covering on $\mathbb{R}$ with unbounded empirical $L_1$
covering numbers of uniformly bounded boolean functions on $\mathbb{N}$. -/
private theorem exists_nontrivial_empLpCovering_witness :
    Nontrivial ℝ ∧
      HasPseudoDimLe (truncBetaFun 1 '' affineRealClass) 2 ∧
      (∀ (n : ℕ) (x : Fin n → ℝ),
        empLpCoveringNumber 1 (1 / 4) (truncBetaFun 1 '' affineRealClass) x ≠ ⊤ ∧
          ((empLpCoveringNumber 1 (1 / 4) (truncBetaFun 1 '' affineRealClass) x).toNat : ℝ) ≤
            8 * (6 * (2 * (1 : ℝ) / (1 / 4)) ^ (1 : ℝ)) ^ 4) ∧
      (∀ f ∈ boolNatClass, ∀ k : ℕ, |f k| ≤ 1) ∧
      (∀ d : ℕ, ¬ HasPseudoDimLe boolNatClass d) ∧
      (∀ M : ℕ, ∃ (n : ℕ) (x : Fin n → ℕ),
        (M : ℕ∞) ≤ empLpCoveringNumber 1 (1 / 4) boolNatClass x) :=
  ⟨inferInstance,
    hasPseudoDimLe_truncBetaFun_affineRealClass 1,
    fun _ x ↦ empLpCoveringNumber_truncBetaFun_affineRealClass_le
      zero_lt_one le_rfl (by norm_num) (by norm_num) x,
    fun _ hf k ↦ abs_le_one_of_mem_boolNatClass hf k,
    not_hasPseudoDimLe_boolNatClass,
    exists_sample_empLpCoveringNumber_boolNatClass_ge⟩

end CanonicalWitnesses

end ProbabilityTheory
