module

public import PaperLib.Dynamics.Complex.GreenFunction

import PaperLib.Dynamics.Complex.KoenigsLinearization
import PaperLib.Dynamics.Complex.Multiplier.Invariance
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# The Quadratic Family, Fatou's Critical-Orbit Theorem, and the Mandelbrot Set

This module formalizes the complex quadratic family $Q_c(X) = X^2 + c$ and $q_c(z) = z^2 + c$,
the recursive Mandelbrot polynomials $M_n \in \mathbb{C}[X]$, the Mandelbrot set $\mathcal{M}$,
the main cardioid $\mathcal{C}_1$, and the period-$2$ hyperbolic bulb $\mathcal{B}_2$. Building on
planar polynomial convexity, dynamical Green's functions, Koenigs local inverses, holomorphic
square-root branches on simply connected discs, Cauchy's derivative estimate, and the open mapping
theorem, we establish affine normal-form uniqueness and dynamical invariance for degree-$2$
polynomials, the sharp escape threshold $\max(\lVert c \rVert, 2)$, compactness and polynomial
convexity of $\mathcal{M}$, conjugation symmetry, the exact real slice
$\mathcal{M} \cap \mathbb{R} = [-2, 1/4]$, Fatou's theorem that every attracting periodic cycle of
$q_c$ attracts the critical point $0$ (forcing uniqueness of attracting cycles), and the multiplier
characterizations and interior inclusions of $\mathcal{C}_1$ and $\mathcal{B}_2$.

## Main declarations

- `Complex.quadraticPoly`, `Complex.quadraticMap`, `Complex.mandelbrotPoly`: quadratic polynomial
  $X^2 + C(c)$, evaluation map $z \mapsto z^2 + c$, and recursive Mandelbrot polynomials
  $M_n(c) = q_c^{[n]}(0)$.
- `Complex.mandelbrotSet`, `Complex.mainCardioid`, `Complex.periodTwoBulb`: the Mandelbrot set
  $\mathcal{M}$, main cardioid $\mathcal{C}_1$, and period-$2$ bulb $B(-1, 1/4)$.
- `Complex.existsUnique_quadraticPoly_normalForm`,
  `Complex.tendsto_norm_iterate_quadraticMap_atTop`,
  `Complex.mem_escapingSet_quadraticPoly_of_max_lt`, `Complex.tfae_mem_mandelbrotSet`,
  `Complex.mandelbrotSet_subset_closedBall`: quadratic normal-form uniqueness and invariance, sharp
  escape threshold $\max(\lVert c \rVert, 2)$, and $\lVert q_c^{[n]}(0) \rVert \le 2$ criterion.
- `Complex.mandelbrotSet_eq_iInter`, `Complex.isCompact_mandelbrotSet`,
  `Complex.isPolynomiallyConvex_mandelbrotSet`, `Complex.conj_mem_mandelbrotSet_iff`,
  `Complex.I_mem_mandelbrotSet`, `Complex.ofReal_mem_mandelbrotSet_iff`,
  `Complex.preimage_ofReal_mandelbrotSet`: compactness, polynomial convexity, conjugation symmetry,
  and real slice $[-2, 1/4]$.
- `Complex.zero_mem_cycleAttractingBasin_quadraticMap`,
  `Complex.mem_mandelbrotSet_of_isAttractingPeriodicPt`,
  `Complex.eq_iterate_of_isAttractingPeriodicPt_quadraticMap`,
  `Complex.mem_mainCardioid_iff_exists_isAttractingFixedPt`,
  `Complex.mainCardioid_subset_interior_mandelbrotSet`,
  `Complex.mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two`,
  `Complex.disjoint_mainCardioid_periodTwoBulb`,
  `Complex.periodTwoBulb_subset_interior_mandelbrotSet`: Fatou's critical-orbit theorem, attracting
  cycle uniqueness, and hyperbolic component characterizations.

## References

* Suzanne Boyd, Alexander J. Mitchell, *The Boundedness Locus and baby Mandelbrot sets for some
  generalized McMullen maps*, arXiv:2206.10102 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Polynomial Set
open scoped ComplexConjugate Polynomial Topology

namespace Complex

/-! ### Quadratic family, Mandelbrot polynomials, Mandelbrot set, cardioid, and period-2 bulb -/

section Definitions

/-- The quadratic polynomial $Q_c(X) := X^2 + C(c) \in \mathbb{C}[X]$ with parameter
$c \in \mathbb{C}$. -/
noncomputable def quadraticPoly (c : ℂ) : ℂ[X] := X ^ 2 + C c

/-- Definitional unfolding of `Complex.quadraticPoly`. -/
theorem quadraticPoly_def (c : ℂ) : quadraticPoly c = X ^ 2 + C c := rfl

/-- The complex quadratic map $q_c(z) := z^2 + c$ with parameter $c \in \mathbb{C}$. -/
noncomputable def quadraticMap (c z : ℂ) : ℂ := z ^ 2 + c

/-- Definitional unfolding of `Complex.quadraticMap`. -/
theorem quadraticMap_def (c z : ℂ) : quadraticMap c z = z ^ 2 + c := rfl

/-- Evaluating `Complex.quadraticMap c` at the critical point $0$ yields $c$. -/
@[simp, grind =] theorem quadraticMap_zero_right (c : ℂ) : quadraticMap c 0 = c := by
  simp [quadraticMap]

/-- Evaluating `Complex.quadraticPoly c` at $z$ equals `Complex.quadraticMap c z`. -/
@[simp, grind =] theorem eval_quadraticPoly (c z : ℂ) :
    (quadraticPoly c).eval z = quadraticMap c z := by simp [quadraticPoly, quadraticMap]

/-- Function-level bridge identifying `(quadraticPoly c).eval` with `quadraticMap c`. -/
theorem eval_quadraticPoly_eq_quadraticMap (c : ℂ) : (quadraticPoly c).eval = quadraticMap c :=
  funext (eval_quadraticPoly c)

/-- Every quadratic polynomial `Complex.quadraticPoly c` has natural degree $2$. -/
@[simp, grind =] theorem natDegree_quadraticPoly (c : ℂ) : (quadraticPoly c).natDegree = 2 := by
  rw [quadraticPoly_def, natDegree_add_C, natDegree_X_pow]

/-- Every quadratic polynomial `Complex.quadraticPoly c` is monic. -/
theorem monic_quadraticPoly (c : ℂ) : (quadraticPoly c).Monic :=
  quadraticPoly_def c ▸ monic_X_pow_add_C c two_ne_zero

/-- Every quadratic polynomial `Complex.quadraticPoly c` has leading coefficient $1$. -/
@[simp, grind =] theorem leadingCoeff_quadraticPoly (c : ℂ) :
    (quadraticPoly c).leadingCoeff = 1 := (monic_quadraticPoly c).leadingCoeff

/-- Every quadratic polynomial `Complex.quadraticPoly c` is nonzero. -/
theorem quadraticPoly_ne_zero (c : ℂ) : quadraticPoly c ≠ 0 := (monic_quadraticPoly c).ne_zero

/-- The formal derivative of `Complex.quadraticPoly c` is $2 X$. -/
@[simp, grind =] theorem derivative_quadraticPoly (c : ℂ) :
    (quadraticPoly c).derivative = 2 * X := by
  simp only [quadraticPoly_def, pow_two, derivative_add, derivative_mul, derivative_X,
    derivative_C, one_mul, mul_one, add_zero]
  ring

/-- The unique finite critical point of `Complex.quadraticPoly c` is $0$. -/
@[simp, grind =] theorem criticalPoints_quadraticPoly (c : ℂ) :
    (quadraticPoly c).criticalPoints = {0} := Polynomial.criticalPoints_X_sq_add_C c

/-- `Complex.quadraticMap c` has complex derivative $2 z$ at every $z \in \mathbb{C}$. -/
theorem hasDerivAt_quadraticMap (c z : ℂ) : HasDerivAt (quadraticMap c) (2 * z) z := by
  have hd : ((2 : ℕ) : ℂ) * z ^ (2 - 1) = 2 * z := by simp
  rw [funext (quadraticMap_def c), ← hd]
  exact (hasDerivAt_pow 2 z).add_const c

/-- The complex derivative of `Complex.quadraticMap c` at $z$ is $2 z$. -/
@[simp, grind =] theorem deriv_quadraticMap (c z : ℂ) : deriv (quadraticMap c) z = 2 * z :=
  (hasDerivAt_quadraticMap c z).deriv

/-- `Complex.quadraticMap c` is complex differentiable at every $z \in \mathbb{C}$. -/
theorem differentiableAt_quadraticMap (c z : ℂ) : DifferentiableAt ℂ (quadraticMap c) z :=
  (hasDerivAt_quadraticMap c z).differentiableAt

/-- `Complex.quadraticMap c` is entire on $\mathbb{C}$. -/
theorem differentiable_quadraticMap (c : ℂ) : Differentiable ℂ (quadraticMap c) :=
  differentiableAt_quadraticMap c

/-- `Complex.quadraticMap c` is continuous on $\mathbb{C}$. -/
theorem continuous_quadraticMap (c : ℂ) : Continuous (quadraticMap c) :=
  (differentiable_quadraticMap c).continuous

/-- `Complex.quadraticMap c` is analytic at every $z \in \mathbb{C}$. -/
theorem analyticAt_quadraticMap (c z : ℂ) : AnalyticAt ℂ (quadraticMap c) z :=
  (differentiable_quadraticMap c).analyticAt z

/-- The sequence of Mandelbrot polynomials $M_n \in \mathbb{C}[X]$ defined recursively by
$M_0 = 0$ and $M_{n+1} = M_n^2 + X$. -/
noncomputable def mandelbrotPoly : ℕ → ℂ[X]
  | 0 => 0
  | n + 1 => (mandelbrotPoly n) ^ 2 + X

/-- Base case $M_0 = 0$ of `Complex.mandelbrotPoly`. -/
@[simp, grind =] theorem mandelbrotPoly_zero : mandelbrotPoly 0 = 0 := rfl

/-- Recursive step $M_{n+1} = M_n^2 + X$ of `Complex.mandelbrotPoly`. -/
@[simp, grind =] theorem mandelbrotPoly_succ (n : ℕ) :
    mandelbrotPoly (n + 1) = (mandelbrotPoly n) ^ 2 + X := rfl

/-- First Mandelbrot polynomial $M_1(X) = X$. -/
theorem mandelbrotPoly_one : mandelbrotPoly 1 = X := by simp [mandelbrotPoly_succ]

/-- Second Mandelbrot polynomial $M_2(X) = X^2 + X$. -/
theorem mandelbrotPoly_two : mandelbrotPoly 2 = X ^ 2 + X := by
  rw [mandelbrotPoly_succ, mandelbrotPoly_one]

/-- Evaluating the $n$-th Mandelbrot polynomial at $c$ yields the $n$-th critical iterate
$q_c^{[n]}(0)$. -/
@[simp, grind =] theorem eval_mandelbrotPoly (n : ℕ) (c : ℂ) :
    (mandelbrotPoly n).eval c = (quadraticMap c)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mandelbrotPoly_succ, Function.iterate_succ_apply', eval_add, eval_pow, eval_X, ih,
      quadraticMap_def]

/-- The Mandelbrot set $\mathcal{M} := \{c \in \mathbb{C} \mid 0 \in K(Q_c)\}$, consisting of all
complex parameters $c$ whose critical point $0$ has bounded forward orbit under $q_c$. -/
def mandelbrotSet : Set ℂ := {c : ℂ | (0 : ℂ) ∈ (quadraticPoly c).filledJuliaSet}

/-- Definitional unfolding of `Complex.mandelbrotSet`. -/
theorem mandelbrotSet_def :
    mandelbrotSet = {c : ℂ | (0 : ℂ) ∈ (quadraticPoly c).filledJuliaSet} := rfl

/-- Membership characterization for `Complex.mandelbrotSet`. -/
@[simp, grind =] theorem mem_mandelbrotSet_iff {c : ℂ} :
    c ∈ mandelbrotSet ↔ (0 : ℂ) ∈ (quadraticPoly c).filledJuliaSet := Iff.rfl

/-- The main cardioid
$\mathcal{C}_1 := \{c \in \mathbb{C} \mid \exists \mu \in \mathbb{C},\; \lVert \mu \rVert < 1
\land c = \mu / 2 - \mu^2 / 4\}$ in quadratic parameter space. -/
def mainCardioid : Set ℂ := {c : ℂ | ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4}

/-- Definitional unfolding of `Complex.mainCardioid`. -/
theorem mainCardioid_def :
    mainCardioid = {c : ℂ | ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4} := rfl

/-- Membership characterization for `Complex.mainCardioid`. -/
@[simp, grind =] theorem mem_mainCardioid_iff {c : ℂ} :
    c ∈ mainCardioid ↔ ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4 := Iff.rfl

/-- The period-$2$ hyperbolic bulb $\mathcal{B}_2 := B(-1, 1/4)$ in quadratic parameter space. -/
noncomputable def periodTwoBulb : Set ℂ := Metric.ball (-1 : ℂ) (1 / 4)

/-- Definitional unfolding of `Complex.periodTwoBulb`. -/
theorem periodTwoBulb_def : periodTwoBulb = Metric.ball (-1 : ℂ) (1 / 4) := rfl

/-- Membership characterization for `Complex.periodTwoBulb`: $c \in \mathcal{B}_2$ iff
$\lVert c + 1 \rVert < 1 / 4$. -/
@[simp, grind =] theorem mem_periodTwoBulb_iff {c : ℂ} : c ∈ periodTwoBulb ↔ ‖c + 1‖ < 1 / 4 := by
  rw [periodTwoBulb_def, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]

end Definitions

/-! ### Quadratic normal form invariance and sharp escape threshold -/

section NormalFormAndEscape

/-- Two quadratic polynomials `quadraticPoly c₁` and `quadraticPoly c₂` are affinely conjugate if
and only if $c_1 = c_2$. -/
theorem isLinearlyConjugate_quadraticPoly_iff (c₁ c₂ : ℂ) :
    (quadraticPoly c₁).IsLinearlyConjugate (quadraticPoly c₂) ↔ c₁ = c₂ :=
  Polynomial.isLinearlyConjugate_X_sq_add_C_iff c₁ c₂

/-- Every degree-$2$ polynomial $P \in \mathbb{C}[X]$ is affinely conjugate to `quadraticPoly c`
for a unique parameter $c \in \mathbb{C}$. -/
theorem existsUnique_isLinearlyConjugate_quadraticPoly {P : ℂ[X]} (hP : P.natDegree = 2) :
    ∃! c : ℂ, P.IsLinearlyConjugate (quadraticPoly c) :=
  Polynomial.existsUnique_isLinearlyConjugate_X_sq_add_C hP

/-- An explicit affine conjugacy $(a, b)$ from $P$ to `quadraticPoly c` maps $K(P)$ onto
$K(Q_c)$. -/
theorem image_filledJuliaSet_of_isLinearConjugacy_quadraticPoly {P : ℂ[X]} {c a b : ℂ}
    (hlin : P.IsLinearConjugacy (quadraticPoly c) a b) :
    (fun z : ℂ ↦ a * z + b) '' P.filledJuliaSet = (quadraticPoly c).filledJuliaSet :=
  hlin.image_filledJuliaSet

/-- An explicit affine conjugacy $(a, b)$ from $P$ to `quadraticPoly c` maps $\mathcal{J}(P)$ onto
$\mathcal{J}(q_c)$. -/
theorem image_juliaSet_of_isLinearConjugacy_quadraticPoly {P : ℂ[X]} {c a b : ℂ}
    (hlin : P.IsLinearConjugacy (quadraticPoly c) a b) :
    (fun z : ℂ ↦ a * z + b) '' Dynamics.juliaSet P.eval = Dynamics.juliaSet (quadraticMap c) := by
  rw [← eval_quadraticPoly_eq_quadraticMap c]
  exact Dynamics.image_juliaSet_affine_conj hlin.1.ne_zero hlin.eval_eq

/-- An explicit affine conjugacy $(a, b)$ from $P$ to `quadraticPoly c` intertwines dynamical
Green's functions: $G_P(z) = G_{Q_c}(a z + b)$. -/
theorem dynamicalGreen_eq_of_isLinearConjugacy_quadraticPoly {P : ℂ[X]} {c a b : ℂ}
    (hlin : P.IsLinearConjugacy (quadraticPoly c) a b) (z : ℂ) :
    P.dynamicalGreen z = (quadraticPoly c).dynamicalGreen (a * z + b) := by
  have hd : 2 ≤ P.natDegree := by rw [hlin.natDegree_eq, natDegree_quadraticPoly]
  exact (hlin.dynamicalGreen_eq hd z).symm

/-- Quadratic normal-form classification with dynamical invariants: every $P \in \mathbb{C}[X]$ of
degree $2$ is affinely conjugate via some $\alpha(z) = a z + b$ ($a \ne 0$) to `quadraticPoly c`
for a unique $c \in \mathbb{C}$, transporting $K(P)$, $\mathcal{J}(P)$, and $G_P$. -/
theorem existsUnique_quadraticPoly_normalForm {P : ℂ[X]} (hP : P.natDegree = 2) :
    ∃! c : ℂ, ∃ a b : ℂ, a ≠ 0 ∧ P.IsLinearConjugacy (quadraticPoly c) a b ∧
      (fun z : ℂ ↦ a * z + b) '' P.filledJuliaSet = (quadraticPoly c).filledJuliaSet ∧
      (fun z : ℂ ↦ a * z + b) '' Dynamics.juliaSet P.eval =
        Dynamics.juliaSet (quadraticMap c) ∧
      ∀ z : ℂ, P.dynamicalGreen z = (quadraticPoly c).dynamicalGreen (a * z + b) := by
  obtain ⟨c, ⟨a, b, hlin⟩, huniq⟩ := existsUnique_isLinearlyConjugate_quadraticPoly hP
  refine ⟨c, ⟨a, b, hlin.1.ne_zero, hlin,
    image_filledJuliaSet_of_isLinearConjugacy_quadraticPoly hlin,
    image_juliaSet_of_isLinearConjugacy_quadraticPoly hlin,
    dynamicalGreen_eq_of_isLinearConjugacy_quadraticPoly hlin⟩, ?_⟩
  rintro c' ⟨a', b', _, hlin', _, _, _⟩
  exact huniq c' ⟨a', b', hlin'⟩

private lemma norm_sq_sub_norm_le_norm_quadraticMap (c w : ℂ) :
    ‖w‖ ^ 2 - ‖c‖ ≤ ‖quadraticMap c w‖ := by
  have htri := norm_add_le (w ^ 2 + c) (-c)
  rw [add_neg_cancel_right, norm_pow, norm_neg, ← quadraticMap_def] at htri
  linarith

/-- Sharp quadratic escape rate: whenever $\max(\lVert c \rVert, 2) < \lVert z \rVert$, the orbit
norms $\lVert q_c^{[n]}(z) \rVert$ diverge to $+\infty$. -/
theorem tendsto_norm_iterate_quadraticMap_atTop {c z : ℂ} (hz : max ‖c‖ 2 < ‖z‖) :
    Tendsto (fun n : ℕ ↦ ‖(quadraticMap c)^[n] z‖) atTop atTop := by
  have hc_lt : ‖c‖ < ‖z‖ := (le_max_left ‖c‖ 2).trans_lt hz
  have h2_lt : 2 < ‖z‖ := (le_max_right ‖c‖ 2).trans_lt hz
  set δ : ℝ := ‖z‖ - 2
  have hδ : 0 < δ := sub_pos.mpr h2_lt
  have hgrow : ∀ n : ℕ, (1 + δ) ^ n * ‖z‖ ≤ ‖(quadraticMap c)^[n] z‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      set w : ℂ := (quadraticMap c)^[n] z
      have hz_le_w : ‖z‖ ≤ ‖w‖ := (one_mul ‖z‖).symm.le.trans
        ((mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) (norm_nonneg z)).trans ih)
      have hc_le_w : ‖c‖ ≤ ‖w‖ := hc_lt.le.trans hz_le_w
      have h1δ_le : 1 + δ ≤ ‖w‖ - 1 := by dsimp [δ]; linarith
      rw [Function.iterate_succ_apply', pow_succ]
      calc (1 + δ) ^ n * (1 + δ) * ‖z‖ = ((1 + δ) ^ n * ‖z‖) * (1 + δ) := by ring
        _ ≤ ‖w‖ * (‖w‖ - 1) := mul_le_mul ih h1δ_le (by positivity) (norm_nonneg w)
        _ ≤ ‖quadraticMap c w‖ := by nlinarith [norm_sq_sub_norm_le_norm_quadraticMap c w]
  exact tendsto_atTop_mono hgrow
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (by linarith))

/-- Sharp quadratic escape threshold: if $\max(\lVert c \rVert, 2) < \lVert z \rVert$, then
$z \in I(Q_c)$. -/
theorem mem_escapingSet_quadraticPoly_of_max_lt {c z : ℂ} (hz : max ‖c‖ 2 < ‖z‖) :
    z ∈ (quadraticPoly c).escapingSet := by
  have hd : 2 ≤ (quadraticPoly c).natDegree := by simp
  rw [Polynomial.mem_escapingSet_iff_tendsto_norm_atTop hd, eval_quadraticPoly_eq_quadraticMap]
  exact tendsto_norm_iterate_quadraticMap_atTop hz

private lemma iterate_mem_filledJuliaSet_quadraticPoly {c z : ℂ}
    (hz : z ∈ (quadraticPoly c).filledJuliaSet) (n : ℕ) :
    (quadraticMap c)^[n] z ∈ (quadraticPoly c).filledJuliaSet := by
  rw [← eval_quadraticPoly_eq_quadraticMap c]
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Set.ext_iff.mp (quadraticPoly c).preimage_filledJuliaSet _).mpr ih

/-- Dynamical Green's function characterization of the Mandelbrot set:
$c \in \mathcal{M} \iff G_{Q_c}(0) = 0$. -/
theorem mem_mandelbrotSet_iff_dynamicalGreen_eq_zero {c : ℂ} :
    c ∈ mandelbrotSet ↔ (quadraticPoly c).dynamicalGreen 0 = 0 :=
  mem_mandelbrotSet_iff.trans (Polynomial.dynamicalGreen_eq_zero_iff (by simp)).symm

/-- Critical-orbit bound characterization of the Mandelbrot set:
$c \in \mathcal{M} \iff \forall n \in \mathbb{N},\; \lVert q_c^{[n]}(0) \rVert \le 2$. -/
theorem mem_mandelbrotSet_iff_forall_norm_iterate_le_two {c : ℂ} :
    c ∈ mandelbrotSet ↔ ∀ n : ℕ, ‖(quadraticMap c)^[n] 0‖ ≤ 2 := by
  constructor
  · intro hc n
    have hmem : ∀ k : ℕ, ‖(quadraticMap c)^[k] 0‖ ≤ max ‖c‖ 2 := fun k ↦ by
      by_contra hlt; push Not at hlt
      exact (Polynomial.mem_escapingSet_iff.mp (mem_escapingSet_quadraticPoly_of_max_lt hlt))
        (iterate_mem_filledJuliaSet_quadraticPoly (mem_mandelbrotSet_iff.mp hc) k)
    have hc_le : ‖c‖ ≤ 2 := by
      by_contra hc_gt; push Not at hc_gt
      have h2 := hmem 2
      have hiter2 : (quadraticMap c)^[2] 0 = quadraticMap c c := by
        simp [Function.iterate_succ_apply']
      rw [hiter2, max_eq_left hc_gt.le] at h2
      nlinarith [norm_sq_sub_norm_le_norm_quadraticMap c c]
    exact (hmem n).trans (max_le hc_le le_rfl)
  · intro hle
    rw [mem_mandelbrotSet_iff, Polynomial.mem_filledJuliaSet_iff,
      eval_quadraticPoly_eq_quadraticMap]
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
    rintro _ ⟨n, rfl⟩; simpa [mem_closedBall, dist_zero_right] using hle n

/-- Equivalence of the defining bounded-orbit condition, vanishing critical Green's potential, and
uniform bound $\lVert q_c^{[n]}(0) \rVert \le 2$ for $c \in \mathcal{M}$. -/
theorem tfae_mem_mandelbrotSet (c : ℂ) :
    List.TFAE [c ∈ mandelbrotSet, (quadraticPoly c).dynamicalGreen 0 = 0,
      ∀ n : ℕ, ‖(quadraticMap c)^[n] 0‖ ≤ 2] := by
  tfae_have 1 ↔ 2 := mem_mandelbrotSet_iff_dynamicalGreen_eq_zero
  tfae_have 1 ↔ 3 := mem_mandelbrotSet_iff_forall_norm_iterate_le_two
  tfae_finish

/-- Every parameter $c \in \mathcal{M}$ satisfies $\lVert c \rVert \le 2$. -/
theorem norm_le_two_of_mem_mandelbrotSet {c : ℂ} (hc : c ∈ mandelbrotSet) : ‖c‖ ≤ 2 := by
  simpa using (mem_mandelbrotSet_iff_forall_norm_iterate_le_two.mp hc) 1

/-- The Mandelbrot set $\mathcal{M}$ is contained in the closed disc $\overline{B}(0, 2)$. -/
theorem mandelbrotSet_subset_closedBall : mandelbrotSet ⊆ Metric.closedBall 0 2 := fun _ hc ↦ by
  simpa [mem_closedBall, dist_zero_right] using norm_le_two_of_mem_mandelbrotSet hc

end NormalFormAndEscape

/-! ### Compactness, polynomial convexity, conjugation symmetry, and real slice -/

section CompactnessSymmetryAndRealSlice

/-- Representation of $\mathcal{M}$ as the intersection of polynomial sublevel sets
$\{c \in \mathbb{C} \mid \lVert M_n(c) \rVert \le 2\}$. -/
theorem mandelbrotSet_eq_iInter :
    mandelbrotSet = ⋂ n : ℕ, {c : ℂ | ‖(mandelbrotPoly n).eval c‖ ≤ 2} := by
  ext c
  simp only [mem_mandelbrotSet_iff_forall_norm_iterate_le_two, mem_iInter, mem_ofPred_eq,
    eval_mandelbrotPoly]

/-- The origin $0$ belongs to the Mandelbrot set $\mathcal{M}$. -/
theorem zero_mem_mandelbrotSet : (0 : ℂ) ∈ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff_forall_norm_iterate_le_two]
  intro n
  have h0 : (quadraticMap 0)^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, quadraticMap_zero_right]
  rw [h0]; norm_num

/-- The Mandelbrot set $\mathcal{M}$ is nonempty. -/
theorem mandelbrotSet_nonempty : mandelbrotSet.Nonempty := ⟨0, zero_mem_mandelbrotSet⟩

/-- The Mandelbrot set $\mathcal{M}$ is closed in $\mathbb{C}$. -/
theorem isClosed_mandelbrotSet : IsClosed mandelbrotSet :=
  mandelbrotSet_eq_iInter ▸
    isClosed_iInter fun n ↦ isClosed_le (mandelbrotPoly n).continuous.norm continuous_const

/-- The Mandelbrot set $\mathcal{M}$ is bounded in $\mathbb{C}$. -/
theorem isBounded_mandelbrotSet : Bornology.IsBounded mandelbrotSet :=
  isBounded_closedBall.subset mandelbrotSet_subset_closedBall

/-- The Mandelbrot set $\mathcal{M}$ is compact in $\mathbb{C}$. -/
theorem isCompact_mandelbrotSet : IsCompact mandelbrotSet :=
  (isCompact_closedBall 0 2).of_isClosed_subset isClosed_mandelbrotSet
    mandelbrotSet_subset_closedBall

/-- The Mandelbrot set $\mathcal{M}$ is polynomially convex in $\mathbb{C}$. -/
theorem isPolynomiallyConvex_mandelbrotSet : Complex.IsPolynomiallyConvex mandelbrotSet :=
  mandelbrotSet_eq_iInter ▸ Complex.isPolynomiallyConvex_iInter fun n ↦
    Complex.isPolynomiallyConvex_setOf_norm_eval_le (mandelbrotPoly n) 2

/-- Supremum polynomial-convexity membership criterion for the Mandelbrot set $\mathcal{M}$. -/
theorem mem_mandelbrotSet_of_forall_norm_eval_le_sSup {c : ℂ}
    (hc : ∀ Q : ℂ[X], ‖Q.eval c‖ ≤ sSup ((fun w ↦ ‖Q.eval w‖) '' mandelbrotSet)) :
    c ∈ mandelbrotSet :=
  isPolynomiallyConvex_mandelbrotSet.mem_of_forall_norm_eval_le_sSup isCompact_mandelbrotSet
    mandelbrotSet_nonempty hc

/-- Complex conjugation commutes with iteration of `Complex.quadraticMap`:
$q_{\overline{c}}^{[n]}(\overline{z}) = \overline{q_c^{[n]}(z)}$. -/
theorem iterate_quadraticMap_conj (c z : ℂ) (n : ℕ) :
    (quadraticMap (starRingEnd ℂ c))^[n] (starRingEnd ℂ z) =
      starRingEnd ℂ ((quadraticMap c)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [quadraticMap_def]

/-- Complex conjugation symmetry of the Mandelbrot set:
$\overline{c} \in \mathcal{M} \iff c \in \mathcal{M}$. -/
theorem conj_mem_mandelbrotSet_iff {c : ℂ} :
    starRingEnd ℂ c ∈ mandelbrotSet ↔ c ∈ mandelbrotSet := by
  simp only [mem_mandelbrotSet_iff_forall_norm_iterate_le_two]
  have hconj (n : ℕ) : ‖(quadraticMap (starRingEnd ℂ c))^[n] 0‖ = ‖(quadraticMap c)^[n] 0‖ := by
    have h := iterate_quadraticMap_conj c 0 n
    rw [map_zero] at h; rw [h, Complex.norm_conj]
  simp only [hconj]

/-- Non-real Mandelbrot witness: $\mathrm{i} \in \mathcal{M}$ (with preperiodic critical orbit
$0 \mapsto \mathrm{i} \mapsto -1 + \mathrm{i} \mapsto -\mathrm{i} \mapsto -1 + \mathrm{i}$). -/
theorem I_mem_mandelbrotSet : Complex.I ∈ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff, Polynomial.mem_filledJuliaSet_iff, eval_quadraticPoly_eq_quadraticMap]
  let S : Set ℂ := {0, Complex.I, -1 + Complex.I, -Complex.I}
  refine S.toFinite.isBounded.subset ?_
  have horb : ∀ n : ℕ, (quadraticMap Complex.I)^[n] 0 ∈ S := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h
      · rw [h, quadraticMap_zero_right]; exact Or.inr (Or.inl rfl)
      · rw [h]; exact Or.inr (Or.inr (Or.inl (by rw [quadraticMap_def, Complex.I_sq, add_comm])))
      · rw [h]; refine Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr ?_)))
        rw [quadraticMap_def]; linear_combination Complex.I_sq
      · rw [h]; exact Or.inr (Or.inr (Or.inl
          (by rw [quadraticMap_def, neg_sq, Complex.I_sq, add_comm])))
  rintro _ ⟨n, rfl⟩; exact horb n

/-- Conjugate non-real Mandelbrot witness: $-\mathrm{i} \in \mathcal{M}$. -/
theorem neg_I_mem_mandelbrotSet : -Complex.I ∈ mandelbrotSet := by
  have h := conj_mem_mandelbrotSet_iff.mpr I_mem_mandelbrotSet
  rwa [Complex.conj_I] at h

/-- Escape witness inside $\overline{B}(0, 2)$: $1 \notin \mathcal{M}$. -/
theorem notMem_mandelbrotSet_one : (1 : ℂ) ∉ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff_forall_norm_iterate_le_two]; intro h
  have h3 := h 3
  have hval : (quadraticMap 1)^[3] (0 : ℂ) = 5 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, quadraticMap_def]
    norm_num
  rw [hval] at h3; norm_num at h3

/-- Exterior escape witness: $3 \notin \mathcal{M}$. -/
theorem notMem_mandelbrotSet_three : (3 : ℂ) ∉ mandelbrotSet := fun h ↦ by
  have hle := norm_le_two_of_mem_mandelbrotSet h; norm_num at hle

private lemma iterate_quadraticMap_ofReal (x y : ℝ) (n : ℕ) :
    (quadraticMap (x : ℂ))^[n] (y : ℂ) = (((fun t : ℝ ↦ t ^ 2 + x)^[n] y : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, quadraticMap_def]
    push_cast; rfl

/-- Exact real slice of the Mandelbrot set: for $x \in \mathbb{R}$,
$(x : \mathbb{C}) \in \mathcal{M} \iff -2 \le x \le 1/4$. -/
theorem ofReal_mem_mandelbrotSet_iff {x : ℝ} :
    (x : ℂ) ∈ mandelbrotSet ↔ x ∈ Set.Icc (-2 : ℝ) (1 / 4) := by
  let f : ℝ → ℝ := fun y ↦ y ^ 2 + x
  have hnorm (n : ℕ) : ‖(quadraticMap (x : ℂ))^[n] 0‖ = |f^[n] 0| := by
    have h := iterate_quadraticMap_ofReal x 0 n
    rw [Complex.ofReal_zero] at h; rw [h, Complex.norm_real, Real.norm_eq_abs]
  rw [mem_mandelbrotSet_iff_forall_norm_iterate_le_two, Set.mem_Icc]
  simp only [hnorm]
  constructor
  · intro hle
    refine ⟨by have h1 : |x| ≤ 2 := (by simpa [f] using hle 1); linarith [neg_abs_le x], ?_⟩
    by_contra hx; push Not at hx
    set δ : ℝ := x - 1 / 4
    have hδ : 0 < δ := sub_pos.mpr hx
    have hlow : ∀ n : ℕ, (n : ℝ) * δ ≤ f^[n] 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
        have hsq : δ ≤ f (f^[n] 0) - f^[n] 0 := by
          dsimp [f, δ]; nlinarith [sq_nonneg (f^[n] 0 - 1 / 2)]
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
    linarith [(div_lt_iff₀ hδ).mp hn, hlow n, le_abs_self (f^[n] 0), hle n]
  · rintro ⟨hx_lo, hx_hi⟩ n
    set s : ℝ := Real.sqrt (1 - 4 * x)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - 4 * x := Real.sq_sqrt (by linarith)
    have hs3 : s ≤ 3 := by nlinarith
    set R : ℝ := (1 + s) / 2
    have hR_lo : 1 / 2 ≤ R := by dsimp [R]; linarith
    have hR_hi : R ≤ 2 := by dsimp [R]; linarith
    have hR_fix : R ^ 2 + x = R := by dsimp [R]; linear_combination hs_sq / 4
    have hx_ge_negR : -R ≤ x := by nlinarith
    have hinv : ∀ k : ℕ, |f^[k] 0| ≤ R := fun k ↦ by
      induction k with
      | zero => rw [Function.iterate_zero_apply, abs_zero]; linarith
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hy := abs_le.mp ih
        have hsq_le : (f^[k] 0) ^ 2 ≤ R ^ 2 := by nlinarith
        exact abs_le.mpr ⟨by dsimp [f]; nlinarith [sq_nonneg (f^[k] 0)], by dsimp [f]; linarith⟩
    exact (hinv n).trans hR_hi

/-- Preimage form of the real slice: $\mathcal{M} \cap \mathbb{R} = [-2, 1/4]$. -/
theorem preimage_ofReal_mandelbrotSet :
    ((↑) : ℝ → ℂ) ⁻¹' mandelbrotSet = Set.Icc (-2 : ℝ) (1 / 4) :=
  Set.ext fun _ ↦ Set.mem_preimage.trans ofReal_mem_mandelbrotSet_iff

/-- Left real-slice endpoint witness: $-2 \in \mathcal{M}$. -/
theorem neg_two_mem_mandelbrotSet : (-2 : ℂ) ∈ mandelbrotSet := by
  simpa using (ofReal_mem_mandelbrotSet_iff (x := -2)).mpr (by norm_num)

/-- Right real-slice endpoint witness: $1 / 4 \in \mathcal{M}$. -/
theorem quarter_mem_mandelbrotSet : (1 / 4 : ℂ) ∈ mandelbrotSet := by
  simpa using (ofReal_mem_mandelbrotSet_iff (x := 1 / 4)).mpr (by norm_num)

end CompactnessSymmetryAndRealSlice

/-! ### Fatou's critical-orbit theorem, cycle uniqueness, cardioid, and period-2 bulb -/

section CriticalOrbitAndBulbs

private lemma cycleAttractingBasin_quadraticMap_subset_filledJuliaSet {c z₀ : ℂ} {p : ℕ}
    (hp : 0 < p) :
    Dynamics.cycleAttractingBasin (quadraticMap c) p z₀ ⊆ (quadraticPoly c).filledJuliaSet := by
  intro z hz
  rcases Dynamics.mem_cycleAttractingBasin_iff.mp hz with ⟨j, _, hzj⟩
  rw [Dynamics.mem_attractingBasin_iff] at hzj
  by_contra hnotK
  have hesc : Tendsto (fun m : ℕ ↦ ‖(quadraticMap c)^[m] z‖) atTop atTop := by
    rw [← eval_quadraticPoly_eq_quadraticMap c]
    exact (Polynomial.mem_escapingSet_iff_tendsto_norm_atTop (by simp)).mp hnotK
  have hmul : Tendsto (fun n : ℕ ↦ p * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hp) tendsto_id
  have hsub : Tendsto (fun n : ℕ ↦ ‖((quadraticMap c)^[p])^[n] z‖) atTop atTop :=
    (hesc.comp hmul).congr fun n ↦ by simp [Function.iterate_mul]
  exact not_tendsto_nhds_of_tendsto_atTop hsub _ hzj.norm

private lemma exists_quadratic_step_lift {c : ℂ} {A : Set ℂ}
    (hpre : quadraticMap c ⁻¹' A = A) (hc_not : c ∉ A) {r : ℝ} (hr : 0 < r) (w : ℂ)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 r)) (hg_maps : MapsTo g (ball 0 r) A)
    (hg0 : g 0 = quadraticMap c w) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 r) ∧ MapsTo s (ball 0 r) A ∧ s 0 = w ∧
      ∀ u ∈ ball 0 r, quadraticMap c (s u) = g u := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) r) := by
    have : ContractibleSpace (ball (0 : ℂ) r) :=
      Convex.contractibleSpace (convex_ball (0 : ℂ) r) (Metric.nonempty_ball.mpr hr)
    exact SimplyConnectedSpace.ofContractible _
  have hh_ne : (0 : ℂ) ∉ (fun u ↦ g u - c) '' ball 0 r := by
    rintro ⟨u, hu, hu0⟩; exact hc_not (sub_eq_zero.mp hu0 ▸ hg_maps hu)
  obtain ⟨f, hf_diff, hf_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball (hg_diff.sub_const c) hh_ne two_ne_zero
  have hf0_sq : f 0 ^ 2 = w ^ 2 := by
    have h0 := hf_sq (mem_ball_self hr)
    dsimp only at h0; rwa [hg0, quadraticMap_def, add_sub_cancel_right] at h0
  have hq_eq : ∀ u ∈ ball 0 r, quadraticMap c (f u) = g u := fun u hu ↦ by
    have h := hf_sq hu; dsimp only at h; rw [quadraticMap_def, h, sub_add_cancel]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf0_sq with hf0 | hf0
  · refine ⟨f, hf_diff, fun u hu ↦ (Set.ext_iff.mp hpre (f u)).mp ?_, hf0, hq_eq⟩
    change quadraticMap c (f u) ∈ A; rw [hq_eq u hu]; exact hg_maps hu
  · have hq_neg : ∀ u ∈ ball 0 r, quadraticMap c (-f u) = g u := fun u hu ↦ by
      rw [quadraticMap_def, neg_sq, ← quadraticMap_def, hq_eq u hu]
    refine ⟨fun u ↦ -f u, hf_diff.neg, fun u hu ↦ (Set.ext_iff.mp hpre (-f u)).mp ?_,
      by dsimp only; rw [hf0, neg_neg], hq_neg⟩
    change quadraticMap c (-f u) ∈ A; rw [hq_neg u hu]; exact hg_maps hu

private lemma exists_quadratic_iterate_lift {c z₀ : ℂ} {A : Set ℂ}
    (hpre : quadraticMap c ⁻¹' A = A) (hc_not : c ∉ A) {r : ℝ} (hr : 0 < r) :
    ∀ (m : ℕ) {g : ℂ → ℂ},
      DifferentiableOn ℂ g (ball 0 r) → MapsTo g (ball 0 r) A →
        g 0 = (quadraticMap c)^[m] z₀ →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ MapsTo h (ball 0 r) A ∧ h 0 = z₀ ∧
        ∀ u ∈ ball 0 r, (quadraticMap c)^[m] (h u) = g u
  | 0, g, hg_diff, hg_maps, hg0 => ⟨g, hg_diff, hg_maps, hg0, fun _ _ ↦ rfl⟩
  | m + 1, g, hg_diff, hg_maps, hg0 => by
    rw [Function.iterate_succ_apply'] at hg0
    obtain ⟨g₁, hg₁_diff, hg₁_maps, hg₁0, hg₁_eq⟩ :=
      exists_quadratic_step_lift hpre hc_not hr ((quadraticMap c)^[m] z₀) hg_diff hg_maps hg0
    obtain ⟨h, hh_diff, hh_maps, hh0, hh_eq⟩ :=
      exists_quadratic_iterate_lift hpre hc_not hr m hg₁_diff hg₁_maps hg₁0
    refine ⟨h, hh_diff, hh_maps, hh0, fun u hu ↦ ?_⟩
    rw [Function.iterate_succ_apply', hh_eq u hu, hg₁_eq u hu]

/-- **Fatou's quadratic critical-orbit theorem**: if $z_0 \in \mathbb{C}$ is an attracting
$p$-periodic point of $q_c(z) = z^2 + c$, then the critical point $0$ belongs to the cycle
attracting basin $\mathcal{A}_p(q_c, z_0)$. -/
theorem zero_mem_cycleAttractingBasin_quadraticMap {c z₀ : ℂ} {p : ℕ}
    (hper : Dynamics.IsAttractingPeriodicPt (quadraticMap c) p z₀) :
    (0 : ℂ) ∈ Dynamics.cycleAttractingBasin (quadraticMap c) p z₀ := by
  set q := quadraticMap c
  set A : Set ℂ := Dynamics.cycleAttractingBasin q p z₀
  obtain ⟨hp, hfix⟩ := Dynamics.isAttractingPeriodicPt_iff.mp hper
  have hz₀_per : Function.IsPeriodicPt q p z₀ := hfix.isFixedPt
  have hz₀_A : z₀ ∈ A := Dynamics.mem_cycleAttractingBasin_of_isPeriodicPt hp hz₀_per
  have hpre : q ⁻¹' A = A :=
    Dynamics.preimage_cycleAttractingBasin hp hz₀_per (continuous_quadraticMap c)
  have hmaps : MapsTo q A A :=
    Dynamics.mapsTo_cycleAttractingBasin hp hz₀_per (continuous_quadraticMap c)
  set lam : ℂ := deriv (q^[p]) z₀
  by_cases hlam0 : lam = 0
  · have hprod : lam = ∏ j ∈ Finset.range p, deriv q (q^[j] z₀) :=
      Dynamics.deriv_iterate_eq_prod fun j _ ↦ differentiableAt_quadraticMap c (q^[j] z₀)
    rw [hprod] at hlam0
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hlam0
    rw [deriv_quadraticMap, mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)] at hj0
    exact hj0 ▸ hmaps.iterate j hz₀_A
  · by_contra h0_not
    have hc_not : c ∉ A := fun hcA ↦
      h0_not ((Set.ext_iff.mp hpre 0).mp (by change q 0 ∈ A; simpa [q] using hcA))
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    have hlam_lt : ‖lam‖ < 1 := hfix.norm_deriv_lt_one
    have hqp_diff : Differentiable ℂ (q^[p]) := (differentiable_quadraticMap c).iterate p
    obtain ⟨r₀, ψ₀, hr₀, hψ₀_an, _, hψ₀_0, hψ₀_deriv, _, _, hψ₀_tend⟩ :=
      Dynamics.exists_koenigs_inverse_ball (hqp_diff.analyticAt z₀) hz₀_per hlam_pos hlam_lt
    have hψ₀_maps : MapsTo ψ₀ (ball 0 r₀) A := fun u hu ↦
      Dynamics.mem_cycleAttractingBasin_iff.mpr ⟨0, hp, hψ₀_tend u hu⟩
    have hlifts : ∀ k : ℕ, ∃ ψ : ℂ → ℂ,
        DifferentiableOn ℂ ψ (ball 0 (r₀ / ‖lam‖ ^ k)) ∧
        MapsTo ψ (ball 0 (r₀ / ‖lam‖ ^ k)) A ∧ ψ 0 = z₀ ∧ deriv ψ 0 = 1 := fun k ↦ by
      induction k with
      | zero =>
        simpa only [pow_zero, div_one] using
          ⟨ψ₀, hψ₀_an.differentiableOn, hψ₀_maps, hψ₀_0, hψ₀_deriv⟩
      | succ k ih =>
        rcases ih with ⟨ψ, hψ_diff, hψ_maps, hψ_0, hψ_deriv⟩
        set Rk : ℝ := r₀ / ‖lam‖ ^ k
        set Rk1 : ℝ := r₀ / ‖lam‖ ^ (k + 1)
        have hRk : 0 < Rk := div_pos hr₀ (pow_pos hlam_pos k)
        have hRk1 : 0 < Rk1 := div_pos hr₀ (pow_pos hlam_pos (k + 1))
        have hscale : MapsTo (fun v : ℂ ↦ lam * v) (ball 0 Rk1) (ball 0 Rk) := fun v hv ↦ by
          rw [mem_ball_zero_iff] at hv ⊢; rw [norm_mul]
          calc ‖lam‖ * ‖v‖ < ‖lam‖ * (r₀ / ‖lam‖ ^ (k + 1)) := mul_lt_mul_of_pos_left hv hlam_pos
            _ = r₀ / ‖lam‖ ^ k := by rw [pow_succ']; field_simp [hlam_pos.ne']
        have hg_diff : DifferentiableOn ℂ (fun v ↦ ψ (lam * v)) (ball 0 Rk1) :=
          hψ_diff.comp (differentiableOn_id.const_mul lam) hscale
        have hg0 : ψ (lam * 0) = q^[p] z₀ := by rw [mul_zero, hψ_0, hz₀_per.eq]
        obtain ⟨ψ', hψ'_diff, hψ'_maps, hψ'_0, hψ'_eq⟩ :=
          exists_quadratic_iterate_lift hpre hc_not hRk1 p hg_diff (hψ_maps.comp hscale) hg0
        refine ⟨ψ', hψ'_diff, hψ'_maps, hψ'_0, ?_⟩
        have hψ'_at : HasDerivAt ψ' (deriv ψ' 0) 0 :=
          (hψ'_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hRk1))).hasDerivAt
        have hqp_at : HasDerivAt (q^[p]) lam (ψ' 0) :=
          hψ'_0.symm ▸ hqp_diff.differentiableAt.hasDerivAt
        have hψ_at : HasDerivAt ψ 1 (lam * 0) := by
          rw [mul_zero, ← hψ_deriv]
          exact (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hRk))).hasDerivAt
        have hmul_at : HasDerivAt (fun v : ℂ ↦ lam * v) lam 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
        have hev : (fun v ↦ q^[p] (ψ' v)) =ᶠ[𝓝 (0 : ℂ)] fun v ↦ ψ (lam * v) :=
          eventuallyEq_iff_exists_mem.mpr ⟨ball 0 Rk1, ball_mem_nhds 0 hRk1, hψ'_eq⟩
        have hd_eq : lam * deriv ψ' 0 = 1 * lam :=
          (hqp_at.comp 0 hψ'_at).unique ((hψ_at.comp 0 hmul_at).congr_of_eventuallyEq hev)
        exact mul_left_cancel₀ hlam0 (by linear_combination hd_eq)
    set R_esc : ℝ := (quadraticPoly c).escapeRadius
    have hA_bdd : ∀ w ∈ A, ‖w‖ ≤ R_esc := fun w hw ↦ by
      simpa [mem_closedBall, dist_zero_right] using
        Polynomial.filledJuliaSet_subset_closedBall (by simp)
          (cycleAttractingBasin_quadraticMap_subset_filledJuliaSet hp hw)
    have hcauchy : ∀ k : ℕ, 1 ≤ (2 * R_esc / r₀) * ‖lam‖ ^ k := fun k ↦ by
      obtain ⟨ψ, hψ_diff, hψ_maps, _, hψ_deriv⟩ := hlifts k
      set ρ : ℝ := r₀ / (2 * ‖lam‖ ^ k)
      have hρ : 0 < ρ := div_pos hr₀ (mul_pos two_pos (pow_pos hlam_pos k))
      have hρ_lt : ρ < r₀ / ‖lam‖ ^ k := by
        dsimp [ρ]
        rw [div_lt_div_iff₀ (mul_pos two_pos (pow_pos hlam_pos k)) (pow_pos hlam_pos k)]
        nlinarith [pow_pos hlam_pos k]
      have hsub_cl : closure (ball (0 : ℂ) ρ) ⊆ ball 0 (r₀ / ‖lam‖ ^ k) :=
        closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ_lt)
      have h_est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
        (hψ_diff.mono hsub_cl).diffContOnCl fun v hv ↦
          hA_bdd (ψ v) (hψ_maps (closedBall_subset_ball hρ_lt (sphere_subset_closedBall hv)))
      rw [hψ_deriv, norm_one] at h_est
      have hdiv : R_esc / ρ = (2 * R_esc / r₀) * ‖lam‖ ^ k := by
        dsimp [ρ]; field_simp [hr₀.ne', (pow_pos hlam_pos k).ne']
      rwa [hdiv] at h_est
    have htend0 : Tendsto (fun k : ℕ ↦ (2 * R_esc / r₀) * ‖lam‖ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt).const_mul (2 * R_esc / r₀)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend0).2 1 zero_lt_one).exists
    linarith [hcauchy k]

/-- Any parameter $c \in \mathbb{C}$ for which $q_c$ possesses an attracting periodic point belongs
to the Mandelbrot set $\mathcal{M}$. -/
theorem mem_mandelbrotSet_of_isAttractingPeriodicPt {c z₀ : ℂ} {p : ℕ}
    (hper : Dynamics.IsAttractingPeriodicPt (quadraticMap c) p z₀) :
    c ∈ mandelbrotSet :=
  mem_mandelbrotSet_iff.mpr (cycleAttractingBasin_quadraticMap_subset_filledJuliaSet hper.1
    (zero_mem_cycleAttractingBasin_quadraticMap hper))

/-- Any parameter $c \in \mathbb{C}$ for which $q_c$ possesses an attracting fixed point belongs to
the Mandelbrot set $\mathcal{M}$. -/
theorem mem_mandelbrotSet_of_isAttractingFixedPt {c z₀ : ℂ}
    (hfix : Dynamics.IsAttractingFixedPt (quadraticMap c) z₀) :
    c ∈ mandelbrotSet :=
  mem_mandelbrotSet_of_isAttractingPeriodicPt (Dynamics.isAttractingPeriodicPt_one_iff.mpr hfix)

/-- **Uniqueness of attracting cycles for quadratic polynomials**: if $z_0$ and $w_0$ are
attracting periodic points of $q_c$ of periods $p, q \ge 1$, then $w_0 = q_c^{[j]}(z_0)$ for some
$j < p$. -/
theorem eq_iterate_of_isAttractingPeriodicPt_quadraticMap {c z₀ w₀ : ℂ} {p q : ℕ}
    (hz₀ : Dynamics.IsAttractingPeriodicPt (quadraticMap c) p z₀)
    (hw₀ : Dynamics.IsAttractingPeriodicPt (quadraticMap c) q w₀) :
    ∃ j < p, w₀ = (quadraticMap c)^[j] z₀ :=
  Dynamics.eq_iterate_of_nonempty_inter_cycleAttractingBasin hz₀.1 hz₀.isPeriodicPt hw₀.1
    hw₀.isPeriodicPt ⟨0, zero_mem_cycleAttractingBasin_quadraticMap hz₀,
      zero_mem_cycleAttractingBasin_quadraticMap hw₀⟩

/-- A quadratic map $q_c$ admits at most one attracting fixed point in $\mathbb{C}$. -/
theorem eq_of_isAttractingFixedPt_quadraticMap {c z₀ w₀ : ℂ}
    (hz₀ : Dynamics.IsAttractingFixedPt (quadraticMap c) z₀)
    (hw₀ : Dynamics.IsAttractingFixedPt (quadraticMap c) w₀) :
    w₀ = z₀ := by
  obtain ⟨j, hj, rfl⟩ := eq_iterate_of_isAttractingPeriodicPt_quadraticMap
    (Dynamics.isAttractingPeriodicPt_one_iff.mpr hz₀)
    (Dynamics.isAttractingPeriodicPt_one_iff.mpr hw₀)
  have hj0 : j = 0 := by omega
  simp [hj0]

/-- Dynamical characterization of the main cardioid $\mathcal{C}_1$: $c \in \mathcal{C}_1$ if and
only if $q_c$ possesses an attracting fixed point in $\mathbb{C}$. -/
theorem mem_mainCardioid_iff_exists_isAttractingFixedPt {c : ℂ} :
    c ∈ mainCardioid ↔ ∃ z : ℂ, Dynamics.IsAttractingFixedPt (quadraticMap c) z := by
  rw [mem_mainCardioid_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨μ / 2, Dynamics.isAttractingFixedPt_iff.mpr
      ⟨by change (μ / 2) ^ 2 + (μ / 2 - μ ^ 2 / 4) = μ / 2; ring,
       differentiableAt_quadraticMap _ _, ?_⟩⟩
    rw [deriv_quadraticMap, (by ring : 2 * (μ / 2) = μ)]
    exact hμ
  · rintro ⟨z, hz⟩
    refine ⟨2 * z, by have hlt := hz.norm_deriv_lt_one; rwa [deriv_quadraticMap] at hlt, ?_⟩
    have hfix : z ^ 2 + c = z := hz.isFixedPt.eq
    linear_combination hfix

/-- The main cardioid $\mathcal{C}_1$ is contained in the Mandelbrot set $\mathcal{M}$. -/
theorem mainCardioid_subset_mandelbrotSet : mainCardioid ⊆ mandelbrotSet := fun _ hc ↦
  let ⟨_, hz⟩ := mem_mainCardioid_iff_exists_isAttractingFixedPt.mp hc
  mem_mandelbrotSet_of_isAttractingFixedPt hz

/-- The main cardioid $\mathcal{C}_1$ is open in $\mathbb{C}$. -/
theorem isOpen_mainCardioid : IsOpen mainCardioid := by
  let φ : ℂ → ℂ := fun μ ↦ μ / 2 - μ ^ 2 / 4
  have himg : mainCardioid = φ '' ball (0 : ℂ) 1 := by
    ext c; simp only [mem_mainCardioid_iff, Set.mem_image, mem_ball_zero_iff]
    exact ⟨fun ⟨μ, hμ, hc⟩ ↦ ⟨μ, hμ, hc.symm⟩, fun ⟨μ, hμ, hc⟩ ↦ ⟨μ, hμ, hc.symm⟩⟩
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_id.div_const 2).sub ((differentiable_id.pow 2).div_const 4)
  have hφ_an : AnalyticOnNhd ℂ φ Set.univ := fun z _ ↦ hφ_diff.analyticAt z
  have hnot_const : ¬ ∃ w : ℂ, ∀ μ : ℂ, φ μ = w := by
    rintro ⟨w, hw⟩
    have heq : (0 : ℂ) / 2 - 0 ^ 2 / 4 = 1 / 2 - 1 ^ 2 / 4 := (hw 0).trans (hw 1).symm
    norm_num at heq
  rw [himg]
  exact ((AnalyticOnNhd.is_constant_or_isOpenMap hφ_an).resolve_left hnot_const) _ isOpen_ball

/-- The main cardioid $\mathcal{C}_1$ lies in the topological interior of $\mathcal{M}$. -/
theorem mainCardioid_subset_interior_mandelbrotSet :
    mainCardioid ⊆ interior mandelbrotSet :=
  interior_maximal mainCardioid_subset_mandelbrotSet isOpen_mainCardioid

private lemma deriv_iterate_two_quadraticMap (c z : ℂ) :
    deriv ((quadraticMap c)^[2]) z = 4 * z * (z ^ 2 + c) := by
  rw [Dynamics.deriv_iterate_eq_prod fun k _ ↦ differentiableAt_quadraticMap c _]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Function.iterate_zero_apply,
    Function.iterate_one, deriv_quadraticMap, quadraticMap_def]
  ring

/-- Dynamical characterization of the period-$2$ bulb $\mathcal{B}_2 = B(-1, 1/4)$:
$c \in \mathcal{B}_2$ if and only if $q_c$ possesses an attracting $2$-periodic point that is not a
fixed point of $q_c$. -/
theorem mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two {c : ℂ} :
    c ∈ periodTwoBulb ↔
      ∃ z : ℂ, Dynamics.IsAttractingPeriodicPt (quadraticMap c) 2 z ∧
        ¬ Function.IsFixedPt (quadraticMap c) z := by
  rw [mem_periodTwoBulb_iff]
  constructor
  · intro hc
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * (c + 1)) (by omega : 0 < 2)
    obtain ⟨z, hquad⟩ : ∃ z : ℂ, z ^ 2 + z + c + 1 = 0 :=
      ⟨(-1 + w) / 2, by linear_combination hw / 4⟩
    have hper2 : Function.IsPeriodicPt (quadraticMap c) 2 z := by
      change (z ^ 2 + c) ^ 2 + c = z; linear_combination (z ^ 2 - z + c) * hquad
    have hmult : deriv ((quadraticMap c)^[2]) z = 4 * (c + 1) := by
      rw [deriv_iterate_two_quadraticMap]; linear_combination (4 * z - 4) * hquad
    have hattr : Dynamics.IsAttractingPeriodicPt (quadraticMap c) 2 z := by
      rw [Dynamics.isAttractingPeriodicPt_iff, Dynamics.isAttractingFixedPt_iff]
      refine ⟨two_pos, hper2, ((differentiable_quadraticMap c).iterate 2).differentiableAt, ?_⟩
      rw [hmult, norm_mul, (by norm_num : ‖(4 : ℂ)‖ = 4)]; linarith
    refine ⟨z, hattr, fun hfix ↦ ?_⟩
    have hfix_eq : z ^ 2 + c = z := hfix.eq
    have hz_val : 2 * z + 1 = 0 := by linear_combination hquad - hfix_eq
    have hc_eq : c + 1 = 1 / 4 := by linear_combination hfix_eq - ((2 * z - 3) / 4) * hz_val
    rw [hc_eq] at hc; norm_num at hc
  · rintro ⟨z, hattr, hnot_fix⟩
    have hper2 : (z ^ 2 + c) ^ 2 + c = z := hattr.isPeriodicPt.eq
    have hfac : (z ^ 2 - z + c) * (z ^ 2 + z + c + 1) = 0 := by linear_combination hper2
    have hne_fix : z ^ 2 - z + c ≠ 0 := fun h0 ↦
      hnot_fix (by change z ^ 2 + c = z; linear_combination h0)
    have hquad : z ^ 2 + z + c + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne_fix
    have hmult : deriv ((quadraticMap c)^[2]) z = 4 * (c + 1) := by
      rw [deriv_iterate_two_quadraticMap]; linear_combination (4 * z - 4) * hquad
    have hlt := hattr.2.norm_deriv_lt_one
    rw [hmult, norm_mul, (by norm_num : ‖(4 : ℂ)‖ = 4)] at hlt; linarith

/-- The period-$2$ bulb $\mathcal{B}_2$ is open in $\mathbb{C}$. -/
theorem isOpen_periodTwoBulb : IsOpen periodTwoBulb := Metric.isOpen_ball

/-- The period-$2$ bulb $\mathcal{B}_2$ is contained in the Mandelbrot set $\mathcal{M}$. -/
theorem periodTwoBulb_subset_mandelbrotSet : periodTwoBulb ⊆ mandelbrotSet := fun _ hc ↦
  let ⟨_, hz, _⟩ := mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two.mp hc
  mem_mandelbrotSet_of_isAttractingPeriodicPt hz

/-- The period-$2$ bulb $\mathcal{B}_2$ lies in the topological interior of $\mathcal{M}$. -/
theorem periodTwoBulb_subset_interior_mandelbrotSet :
    periodTwoBulb ⊆ interior mandelbrotSet :=
  interior_maximal periodTwoBulb_subset_mandelbrotSet isOpen_periodTwoBulb

/-- The main cardioid $\mathcal{C}_1$ and the period-$2$ bulb $\mathcal{B}_2$ are disjoint. -/
theorem disjoint_mainCardioid_periodTwoBulb : Disjoint mainCardioid periodTwoBulb := by
  refine Set.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
  obtain ⟨z₀, hz₀⟩ := mem_mainCardioid_iff_exists_isAttractingFixedPt.mp hc1
  obtain ⟨w₀, hw₀, hnot_fix⟩ := mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two.mp hc2
  obtain ⟨j, hj, rfl⟩ := eq_iterate_of_isAttractingPeriodicPt_quadraticMap
    (Dynamics.isAttractingPeriodicPt_one_iff.mpr hz₀) hw₀
  have hj0 : j = 0 := by omega
  exact hnot_fix (by simpa [hj0] using hz₀.isFixedPt)

/-- The intersection $\mathcal{C}_1 \cap \mathcal{B}_2$ of the main cardioid and period-$2$ bulb
is empty. -/
@[simp] theorem mainCardioid_inter_periodTwoBulb : mainCardioid ∩ periodTwoBulb = ∅ :=
  disjoint_mainCardioid_periodTwoBulb.eq_bot

end CriticalOrbitAndBulbs

/-! ### Concrete witnesses and boundary sharpness -/

section Witnesses

/-- Positive witness for `Complex.mainCardioid`: $0 \in \mathcal{C}_1$. -/
theorem zero_mem_mainCardioid : (0 : ℂ) ∈ mainCardioid :=
  mem_mainCardioid_iff.mpr ⟨0, by norm_num, by norm_num⟩

/-- Positive witness for `Complex.periodTwoBulb`: $-1 \in \mathcal{B}_2$. -/
theorem neg_one_mem_periodTwoBulb : (-1 : ℂ) ∈ periodTwoBulb := by
  rw [mem_periodTwoBulb_iff]; norm_num

/-- Negative witness for `Complex.mainCardioid`: $-1 \notin \mathcal{C}_1$. -/
theorem notMem_mainCardioid_neg_one : (-1 : ℂ) ∉ mainCardioid :=
  fun h ↦ disjoint_mainCardioid_periodTwoBulb.le_bot ⟨h, neg_one_mem_periodTwoBulb⟩

/-- Negative witness for `Complex.periodTwoBulb`: $0 \notin \mathcal{B}_2$. -/
theorem zero_notMem_periodTwoBulb : (0 : ℂ) ∉ periodTwoBulb := by
  rw [mem_periodTwoBulb_iff]; norm_num

/-- Interior witness in the main cardioid: $0 \in \mathrm{int}(\mathcal{M})$. -/
theorem zero_mem_interior_mandelbrotSet : (0 : ℂ) ∈ interior mandelbrotSet :=
  mainCardioid_subset_interior_mandelbrotSet zero_mem_mainCardioid

/-- Interior witness in the period-$2$ bulb: $-1 \in \mathrm{int}(\mathcal{M})$. -/
theorem neg_one_mem_interior_mandelbrotSet : (-1 : ℂ) ∈ interior mandelbrotSet :=
  periodTwoBulb_subset_interior_mandelbrotSet neg_one_mem_periodTwoBulb

/-- The cusp $1 / 4$ lies on the topological boundary $\partial \mathcal{M}$. -/
theorem quarter_mem_frontier_mandelbrotSet : (1 / 4 : ℂ) ∈ frontier mandelbrotSet := by
  refine ⟨subset_closure quarter_mem_mandelbrotSet, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
  have hmem : ((1 / 4 + r / 2 : ℝ) : ℂ) ∈ ball (1 / 4 : ℂ) r := by
    rw [mem_ball, dist_eq_norm,
      (by push_cast; ring : ((1 / 4 + r / 2 : ℝ) : ℂ) - (1 / 4 : ℂ) = ((r / 2 : ℝ) : ℂ)),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  linarith [(ofReal_mem_mandelbrotSet_iff.mp (interior_subset (hsub hmem))).2]

/-- The tip $-2$ lies on the topological boundary $\partial \mathcal{M}$. -/
theorem neg_two_mem_frontier_mandelbrotSet : (-2 : ℂ) ∈ frontier mandelbrotSet := by
  refine ⟨subset_closure neg_two_mem_mandelbrotSet, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
  have hmem : ((-2 - r / 2 : ℝ) : ℂ) ∈ ball (-2 : ℂ) r := by
    rw [mem_ball, dist_eq_norm,
      (by push_cast; ring : ((-2 - r / 2 : ℝ) : ℂ) - (-2 : ℂ) = -((r / 2 : ℝ) : ℂ)),
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  linarith [(ofReal_mem_mandelbrotSet_iff.mp (interior_subset (hsub hmem))).1]

/-- The topological boundary $\partial \mathcal{M}$ of the Mandelbrot set is nonempty. -/
theorem frontier_mandelbrotSet_nonempty : (frontier mandelbrotSet).Nonempty :=
  ⟨1 / 4, quarter_mem_frontier_mandelbrotSet⟩

/-- Superattracting period-$2$ witness (the basilica map $q_{-1}(z) = z^2 - 1$): $0$ is a
superattracting $2$-periodic point that is not fixed by $q_{-1}$. -/
theorem isSuperattractingPeriodicPt_quadraticMap_neg_one_zero :
    Dynamics.IsSuperattractingPeriodicPt (quadraticMap (-1)) 2 0 ∧
      ¬ Function.IsFixedPt (quadraticMap (-1)) 0 := by
  refine ⟨⟨two_pos, Dynamics.isSuperattractingFixedPt_iff.mpr
    ⟨by change ((0 : ℂ) ^ 2 + -1) ^ 2 + -1 = 0; norm_num,
     ((differentiable_quadraticMap (-1)).iterate 2).differentiableAt,
     by rw [deriv_iterate_two_quadraticMap]; norm_num⟩⟩, fun hfix ↦ ?_⟩
  have h : (0 : ℂ) ^ 2 + -1 = 0 := hfix.eq
  norm_num at h

end Witnesses

end Complex

end
