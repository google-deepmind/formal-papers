module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Basic

/-!
# Isochronous Averaging: Strict Lyapunov-Increment Iterate Isolation and Hyperbolic Blocks

Periodic-point isolation across all iterate orders $k \ge 1$ for discrete return maps and explicit
symmetric bilinear Lyapunov forms for hyperbolic return-map linearizations:

1. **Strict Lyapunov-increment iterate isolation and monotone fixed-point reduction**:
   - `PaperLib.Dynamics.eq_of_iterate_eq_of_strictLyapunovIncrement`: any periodic point $y$ of
     period $k \ge 1$ whose forward orbit segment $\{y, P(y), \dots, P^{k-1}(y)\}$ lies in $W$
     must coincide with a fixed point $y_*$ whenever $V : X \to \mathbb{R}$ satisfies
     $V(P(y)) > V(y)$ on $W \setminus \{y_*\}$.
   - `PaperLib.Dynamics.iterate_eq_iff_fix_of_strictMonoOn`,
     `PaperLib.Dynamics.iterate_two_eq_of_strictAntiOn`, and
     `PaperLib.Dynamics.iterate_eq_iff_fix_of_strictAntiOn_of_odd`: on a linearly ordered space,
     strictly increasing maps collapse all $k$-periodic orbits in $W$ to fixed points, while
     strictly decreasing maps collapse $k$-periodic orbits in $W$ to period $2$ (and to fixed
     points when $k$ is odd).
2. **Nonlinear local strict increment from bilinear coercivity and $\varepsilon$-perturbations**:
   - `PaperLib.Dynamics.exists_ball_strictLyapunovIncrement_of_bilinearCoercive` and
     `PaperLib.Dynamics.exists_ball_iterate_eq_of_bilinearCoercive`: Fréchet differentiability at
     a fixed point $y_*$ with bilinearly coercive linearization $S(Ah, Ah) - S(h, h) \ge c\|h\|^2$
     propagates strict Lyapunov increment and all-order periodic-orbit isolation to an open ball
     $B(y_*, r)$.
   - `PaperLib.Dynamics.coercive_perturb_id_add_smul`: for
     $A_\varepsilon = \mathrm{id}_E + \varepsilon J + R(\varepsilon)$ with
     $\|R(\varepsilon)\| = o(\varepsilon)$ as $\varepsilon \to 0^+$ and
     $2 S(h, J h) \ge c_0 \|h\|^2$, discrete coercivity holds for all sufficiently small
     $\varepsilon > 0$.
3. **Explicit symmetric bilinear Lyapunov forms for hyperbolic blocks**:
   - One-dimensional discrete and continuous scalar blocks
     (`PaperLib.Dynamics.scalarDiscreteLyapunov_increment`,
     `PaperLib.Dynamics.scalarContinuousLyapunov_pairing`).
   - Two-dimensional Hurwitz/anti-Hurwitz blocks
     (`PaperLib.Dynamics.matrix2HurwitzLyapunov_pairing`,
     `PaperLib.Dynamics.matrix2HurwitzLyapunov_bilinear_pairing`) and $2 \times 2$ real
     spectral-idempotent saddle blocks
     (`PaperLib.Dynamics.matrix2SaddleLyapunov_pairing`,
     `PaperLib.Dynamics.matrix2DiscreteSaddleLyapunov_increment`).
   - Three-dimensional planar similitude-rotation plus scalar blocks
     (`PaperLib.Dynamics.similitudeRotationDiscreteLyapunov_increment`,
     `PaperLib.Dynamics.similitudeRotationContinuousLyapunov_pairing`).
   - Block-triangular coupling and two-timescale slow-fast perturbed return maps
     (`PaperLib.Dynamics.blockTriangularLyapunov_increment`,
     `PaperLib.Dynamics.twoTimescaleLyapunov_increment`).

## Main declarations

- `PaperLib.Dynamics.eq_of_iterate_eq_of_strictLyapunovIncrement`,
  `PaperLib.Dynamics.iterate_eq_iff_fix_of_strictMonoOn`,
  `PaperLib.Dynamics.iterate_two_eq_of_strictAntiOn`,
  `PaperLib.Dynamics.iterate_eq_iff_fix_of_strictAntiOn_of_odd`: abstract strict
  Lyapunov-increment and one-dimensional monotone/antitone periodic-orbit isolation.
- `PaperLib.Dynamics.exists_ball_strictLyapunovIncrement_of_bilinearCoercive`,
  `PaperLib.Dynamics.exists_ball_iterate_eq_of_bilinearCoercive`,
  `PaperLib.Dynamics.coercive_perturb_id_add_smul`: local nonlinear strict Lyapunov increment and
  $\varepsilon$-perturbed identity coercivity.
- `PaperLib.Dynamics.scalarDiscreteLyapunov_increment`,
  `PaperLib.Dynamics.scalarContinuousLyapunov_pairing`: 1D hyperbolic block forms.
- `PaperLib.Dynamics.matrix2HurwitzLyapunovMatrix`,
  `PaperLib.Dynamics.matrix2HurwitzLyapunov_pairing`,
  `PaperLib.Dynamics.matrix2HurwitzLyapunov_bilinear_pairing`,
  `PaperLib.Dynamics.spectralIdempotent₁`, `PaperLib.Dynamics.spectralIdempotent₂`,
  `PaperLib.Dynamics.matrix2SaddleLyapunov_pairing`,
  `PaperLib.Dynamics.matrix2DiscreteSaddleLyapunov_increment`: 2D Hurwitz/anti-Hurwitz and saddle
  forms.
- `PaperLib.Dynamics.similitudeRotationDiscreteLyapunov_increment`,
  `PaperLib.Dynamics.similitudeRotationContinuousLyapunov_pairing`: 3D similitude-rotation plus
  scalar block forms.
- `PaperLib.Dynamics.blockTriangularLyapunov_increment`,
  `PaperLib.Dynamics.twoTimescaleLyapunov_increment`: block-triangular and slow-fast perturbed
  return-map forms.

## References

* Clara Cufí-Cabré, Jaume Llibre, *Limit cycles of linear vector fields on $(\mathbb{S}^2)^m
  \times \mathbb{R}^n$*, arXiv:2207.07006 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Matrix Topology

namespace PaperLib.Dynamics

/-! ### Strict Lyapunov-increment iterate isolation and monotone reduction -/

section IterateIsolation

/-- **Strict Lyapunov-increment iterate isolation**: if $y_*$ is a fixed point of $P$ and
$V : X \to \mathbb{R}$ satisfies $V(y) < V(P(y))$ for all $y \in W \setminus \{y_*\}$, then any
periodic point $y$ of period $k \ge 1$ whose orbit segment $\{y, P(y), \dots, P^{k-1}(y)\}$
remains in $W$ must equal $y_*$. -/
theorem eq_of_iterate_eq_of_strictLyapunovIncrement {X : Type*} {P : X → X} {W : Set X}
    {yStar : X} {V : X → ℝ} (hfix : P yStar = yStar)
    (hinc : ∀ y ∈ W \ {yStar}, V y < V (P y)) {k : ℕ} (hk : 1 ≤ k) {y : X}
    (hyW : ∀ j < k, P^[j] y ∈ W) (hper : P^[k] y = y) : y = yStar := by
  by_contra hne
  have hne_iter : ∀ j < k, P^[j] y ≠ yStar := by
    intro j hj hEq
    have hsplit : P^[k] y = P^[k - j] (P^[j] y) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    rw [hper, hEq, Function.iterate_fixed hfix] at hsplit
    exact hne hsplit
  have hstep : ∀ j ∈ Finset.range k, V (P^[j] y) < V (P^[j + 1] y) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Function.iterate_succ_apply']
    exact hinc (P^[j] y) ⟨hyW j hj, hne_iter j hj⟩
  have hsum :
      ∑ j ∈ Finset.range k, V (P^[j] y) < ∑ j ∈ Finset.range k, V (P^[j + 1] y) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hstep
  have htele :
      ∑ j ∈ Finset.range k, (V (P^[j + 1] y) - V (P^[j] y)) = V (P^[k] y) - V (P^[0] y) :=
    Finset.sum_range_sub (fun j ↦ V (P^[j] y)) k
  rw [Finset.sum_sub_distrib, hper, Function.iterate_zero_apply] at htele
  linarith

/-- On a linearly ordered type, if $P$ is strictly increasing on $W$, any $k$-periodic orbit
($k \ge 1$) remaining in $W$ up to step $k$ reduces to a fixed point of $P$. -/
theorem iterate_eq_iff_fix_of_strictMonoOn {X : Type*} [LinearOrder X] {P : X → X} {W : Set X}
    (hmono : ∀ x ∈ W, ∀ y ∈ W, x < y → P x < P y) {k : ℕ} (hk : 1 ≤ k) {y : X}
    (hyW : ∀ j ≤ k, P^[j] y ∈ W) : P^[k] y = y ↔ P y = y := by
  refine ⟨fun hper ↦ ?_, fun hfix ↦ Function.iterate_fixed hfix k⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : ∀ j < k, P^[j + 1] y < P^[j] y := by
      intro j hj
      induction j with
      | zero => simpa using hlt
      | succ m ih =>
        have ihm := ih (by omega)
        have hm1 := hyW (m + 1) (by omega)
        rw [Function.iterate_succ_apply' P (m + 1)]
        rw [Function.iterate_succ_apply' P m] at ihm hm1 ⊢
        exact hmono (P (P^[m] y)) hm1 (P^[m] y) (hyW m (by omega)) ihm
    have hchain : ∀ j ≤ k, j ≠ 0 → P^[j] y < P^[0] y := by
      intro j hj hj0
      induction j with
      | zero => exact (hj0 rfl).elim
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using hlt
        · exact (hstep m (by omega)).trans (ih (by omega) hm0)
    exact (hchain k le_rfl (by omega)).ne (by simpa using hper)
  · have hstep : ∀ j < k, P^[j] y < P^[j + 1] y := by
      intro j hj
      induction j with
      | zero => simpa using hgt
      | succ m ih =>
        have ihm := ih (by omega)
        have hm1 := hyW (m + 1) (by omega)
        rw [Function.iterate_succ_apply' P (m + 1)]
        rw [Function.iterate_succ_apply' P m] at ihm hm1 ⊢
        exact hmono (P^[m] y) (hyW m (by omega)) (P (P^[m] y)) hm1 ihm
    have hchain : ∀ j ≤ k, j ≠ 0 → P^[0] y < P^[j] y := by
      intro j hj hj0
      induction j with
      | zero => exact (hj0 rfl).elim
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using hgt
        · exact (ih (by omega) hm0).trans (hstep m (by omega))
    exact (hchain k le_rfl (by omega)).ne' (by simpa using hper)

/-- On a linearly ordered type, if $P$ is strictly decreasing on $W$, any $k$-periodic orbit
($k \ge 1$) remaining in $W$ for $2k$ steps satisfies $P^2(y) = y$. -/
theorem iterate_two_eq_of_strictAntiOn {X : Type*} [LinearOrder X] {P : X → X} {W : Set X}
    (hanti : ∀ x ∈ W, ∀ y ∈ W, x < y → P y < P x) {k : ℕ} (hk : 1 ≤ k) {y : X}
    (hyW : ∀ j ≤ 2 * k, P^[j] y ∈ W) (hper : P^[k] y = y) : P^[2] y = y := by
  let W' : Set X := {z ∈ W | P z ∈ W}
  have hmono2 : ∀ a ∈ W', ∀ b ∈ W', a < b → (P^[2]) a < (P^[2]) b := by
    intro a ha b hb hab
    exact hanti (P b) hb.2 (P a) ha.2 (hanti a ha.1 b hb.1 hab)
  have hyW' : ∀ j ≤ k, (P^[2])^[j] y ∈ W' := by
    intro j hj
    rw [← Function.iterate_mul]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · refine ⟨hyW (2 * j) (by omega), ?_⟩
      rw [(Function.iterate_succ_apply' P (2 * j) y).symm]
      exact hyW (2 * j + 1) (by omega)
    · have h2j : P^[2 * j] y = y := by
        rw [two_mul, Function.iterate_add_apply, hper, hper]
      rw [h2j]
      refine ⟨hyW 0 (by omega), ?_⟩
      simpa only [Function.iterate_one] using hyW 1 (by omega)
  have hper2 : (P^[2])^[k] y = y := by
    rw [← Function.iterate_mul, two_mul, Function.iterate_add_apply, hper, hper]
  exact (iterate_eq_iff_fix_of_strictMonoOn hmono2 hk hyW').mp hper2

/-- On a linearly ordered type, if $P$ is strictly decreasing on $W$ and $k$ is odd, then
$P^k(y) = y$ if and only if $P(y) = y$ whenever the first $2k$ iterates stay in $W$. -/
theorem iterate_eq_iff_fix_of_strictAntiOn_of_odd {X : Type*} [LinearOrder X] {P : X → X}
    {W : Set X} (hanti : ∀ x ∈ W, ∀ y ∈ W, x < y → P y < P x) {k : ℕ} (hk : Odd k) {y : X}
    (hyW : ∀ j ≤ 2 * k, P^[j] y ∈ W) : P^[k] y = y ↔ P y = y := by
  refine ⟨fun hper ↦ ?_, fun hfix ↦ Function.iterate_fixed hfix k⟩
  rcases hk with ⟨m, rfl⟩
  have h2 : P^[2] y = y := iterate_two_eq_of_strictAntiOn hanti (by omega) hyW hper
  have h2m : P^[2 * m] y = y := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed h2 m
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, h2m] at hper
  exact hper

end IterateIsolation

/-! ### Nonlinear local strict increment and perturbed-identity coercivity -/

section BilinearCoercivity

private lemma young_mul_le {a b c x y : ℝ} (hc : 0 < c) :
    2 * a * b * x * y ≤ c * x ^ 2 + ((a * b) ^ 2 / c) * y ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt c * x - (a * b / Real.sqrt c) * y) ^ 2 := sq_nonneg _
  have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hne : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr hc
  have hid :
      (Real.sqrt c * x - (a * b / Real.sqrt c) * y) ^ 2 =
        c * x ^ 2 - 2 * a * b * x * y + ((a * b) ^ 2 / c) * y ^ 2 := by
    calc (Real.sqrt c * x - (a * b / Real.sqrt c) * y) ^ 2
        = Real.sqrt c ^ 2 * x ^ 2 - 2 * (Real.sqrt c * (a * b / Real.sqrt c)) * x * y +
            ((a * b) ^ 2 / Real.sqrt c ^ 2) * y ^ 2 := by ring
      _ = c * x ^ 2 - 2 * a * b * x * y + ((a * b) ^ 2 / c) * y ^ 2 := by
          rw [hsc, mul_div_cancel₀ _ hne]
          ring
  linarith

private lemma clm_bilinear_quad_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v, S u v = S v u) (x δ : E) :
    S (x + δ) (x + δ) - S x x = 2 * S x δ + S δ δ := by
  have h1 : S (x + δ) (x + δ) = S x x + S x δ + S δ x + S δ δ := by
    simp only [map_add, add_apply]
    ring
  rw [h1, hsym δ x]
  ring

/-- **Local strict Lyapunov increment from linear bilinear coercivity**: if $P(y_*) = y_*$,
$DP(y_*) = A$, and $S$ is a continuous symmetric bilinear form satisfying
$S(Ah, Ah) - S(h, h) \ge c\|h\|^2$ ($c > 0$), then $V(y) = S(y - y_*, y - y_*)$ satisfies
$V(P(y)) - V(y) \ge \frac{c}{2}\|y - y_*\|^2 > 0$ on a punctured ball
$B(y_*, r) \setminus \{y_*\}$. -/
theorem exists_ball_strictLyapunovIncrement_of_bilinearCoercive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → E} {yStar : E} {A : E →L[ℝ] E}
    {S : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hfix : P yStar = yStar) (hderiv : HasFDerivAt P A yStar)
    (hsym : ∀ u v, S u v = S v u) (hc : 0 < c)
    (hcoerc : ∀ h, c * ‖h‖ ^ 2 ≤ S (A h) (A h) - S h h) :
    ∃ r > 0, ∀ y ∈ Metric.ball yStar r \ {yStar},
      (c / 2) * ‖y - yStar‖ ^ 2 ≤
        S (P y - yStar) (P y - yStar) - S (y - yStar) (y - yStar) := by
  let M : ℝ := ‖S‖ + 1
  have hM : 0 < M := by positivity
  let η : ℝ := min 1 (c / (8 * M * (‖A‖ + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hc (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_bound : 2 * ‖S‖ * ‖A‖ * η + ‖S‖ * η ^ 2 ≤ c / 2 := by
    have hη_le : η ≤ c / (8 * M * (‖A‖ + 1)) := min_le_right _ _
    have h1 : 2 * ‖S‖ * ‖A‖ * η ≤ c / 4 := by
      calc 2 * ‖S‖ * ‖A‖ * η ≤ 2 * M * (‖A‖ + 1) * (c / (8 * M * (‖A‖ + 1))) := by
            gcongr
            · linarith [norm_nonneg S]
            · linarith [norm_nonneg A]
        _ = c / 4 := by field_simp; ring
    have h2 : ‖S‖ * η ^ 2 ≤ c / 4 := by
      have hsq : η ^ 2 ≤ 1 * η := by nlinarith
      have hsim : M * (c / (8 * M * (‖A‖ + 1))) = c / (8 * (‖A‖ + 1)) := by
        field_simp [hM.ne']
      calc ‖S‖ * η ^ 2 ≤ M * (1 * η) := by gcongr; linarith [norm_nonneg S]
        _ = M * η := by ring
        _ ≤ M * (c / (8 * M * (‖A‖ + 1))) := by gcongr
        _ = c / (8 * (‖A‖ + 1)) := hsim
        _ ≤ c / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg A]
    linarith
  have hlittle := hderiv.isLittleO.bound hη_pos
  rw [Metric.eventually_nhds_iff] at hlittle
  rcases hlittle with ⟨r, hr_pos, hr⟩
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  have hrem : ‖P y - P yStar - A (y - yStar)‖ ≤ η * ‖y - yStar‖ := hr (Metric.mem_ball.mp hy.1)
  rw [hfix] at hrem
  set h : E := y - yStar
  set ρ : E := P y - yStar - A h
  have hPy : P y - yStar = A h + ρ := by simp [ρ]
  have hdiff := clm_bilinear_quad_diff S hsym (A h) ρ
  have hsplit : S (A h + ρ) (A h + ρ) - S h h =
      (S (A h + ρ) (A h + ρ) - S (A h) (A h)) + (S (A h) (A h) - S h h) := by
    ring
  rw [hPy, hsplit, hdiff]
  have hcross : -2 * (‖S‖ * ‖A‖ * η) * ‖h‖ ^ 2 ≤ 2 * S (A h) ρ := by
    have h1 : |S (A h) ρ| ≤ ‖S‖ * (‖A‖ * ‖h‖) * (η * ‖h‖) := by
      calc |S (A h) ρ| ≤ ‖S‖ * ‖A h‖ * ‖ρ‖ := S.le_opNorm₂ (A h) ρ
        _ ≤ ‖S‖ * (‖A‖ * ‖h‖) * (η * ‖h‖) := by gcongr; exact A.le_opNorm h
    have h2 := neg_le_of_abs_le h1
    nlinarith
  have hquad : -(‖S‖ * η ^ 2) * ‖h‖ ^ 2 ≤ S ρ ρ := by
    have h1 : |S ρ ρ| ≤ ‖S‖ * (η * ‖h‖) * (η * ‖h‖) := by
      calc |S ρ ρ| ≤ ‖S‖ * ‖ρ‖ * ‖ρ‖ := S.le_opNorm₂ ρ ρ
        _ ≤ ‖S‖ * (η * ‖h‖) * (η * ‖h‖) := by gcongr
    have h2 := neg_le_of_abs_le h1
    nlinarith
  have hmain := hcoerc h
  nlinarith [sq_nonneg ‖h‖]

/-- **Periodic-orbit isolation near a bilinearly hyperbolic fixed point**: under the hypotheses of
`PaperLib.Dynamics.exists_ball_strictLyapunovIncrement_of_bilinearCoercive`, there exists
$r > 0$ such that no point in $B(y_*, r) \setminus \{y_*\}$ has a periodic orbit of any period
$k \ge 1$ contained in $B(y_*, r)$. -/
theorem exists_ball_iterate_eq_of_bilinearCoercive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → E} {yStar : E} {A : E →L[ℝ] E}
    {S : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hfix : P yStar = yStar) (hderiv : HasFDerivAt P A yStar)
    (hsym : ∀ u v, S u v = S v u) (hc : 0 < c)
    (hcoerc : ∀ h, c * ‖h‖ ^ 2 ≤ S (A h) (A h) - S h h) :
    ∃ r > 0, ∀ k : ℕ, 1 ≤ k → ∀ y : E,
      (∀ j < k, P^[j] y ∈ Metric.ball yStar r) → P^[k] y = y → y = yStar := by
  rcases exists_ball_strictLyapunovIncrement_of_bilinearCoercive hfix hderiv hsym hc hcoerc with
    ⟨r, hr, hball⟩
  refine ⟨r, hr, fun k hk y hyW hper ↦ ?_⟩
  refine eq_of_iterate_eq_of_strictLyapunovIncrement
    (V := fun z ↦ S (z - yStar) (z - yStar)) hfix ?_ hk hyW hper
  intro z hz
  have hpos : 0 < (c / 2) * ‖z - yStar‖ ^ 2 := by
    have hnorm : 0 < ‖z - yStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
    positivity
  linarith [hball z hz]

private lemma coercive_perturb_id_add_smul_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E →L[ℝ] E →L[ℝ] ℝ} (hsym : ∀ u v, S u v = S v u) {J : E →L[ℝ] E}
    {c₀ θ : ℝ} (hc₀ : 0 < c₀) (hθ : θ < 1) (hcoerc : ∀ h, c₀ * ‖h‖ ^ 2 ≤ 2 * S h (J h))
    {R : ℝ → E →L[ℝ] E}
    (hR : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) R (fun ε : ℝ ↦ ε)) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ h,
      (θ * c₀) * ε * ‖h‖ ^ 2 ≤
        S ((ContinuousLinearMap.id ℝ E + ε • J + R ε) h)
          ((ContinuousLinearMap.id ℝ E + ε • J + R ε) h) - S h h := by
  let gap : ℝ := (1 - θ) * c₀
  have hgap : 0 < gap := mul_pos (sub_pos.mpr hθ) hc₀
  let M : ℝ := ‖S‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (gap / (4 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hgap (by positivity))
  have hR_bound : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ‖R ε‖ ≤ δ * ‖ε‖ := hR.bound hδ
  have hε_pos : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < ε := eventually_mem_nhdsWithin
  have hε_small :
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε < gap / (2 * M * (‖J‖ + 1) ^ 2) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually
      (gt_mem_nhds (div_pos hgap (by positivity)))
  filter_upwards [hR_bound, hε_pos, hε_small] with ε hRε hε0 hεs h
  rw [Real.norm_eq_abs, abs_of_pos hε0] at hRε
  set Q : E →L[ℝ] E := ε • J + R ε
  have hdecomp : (ContinuousLinearMap.id ℝ E + ε • J + R ε) h = h + Q h := by simp [Q, add_assoc]
  rw [hdecomp, clm_bilinear_quad_diff S hsym h (Q h)]
  have hlin : 2 * S h (Q h) = 2 * ε * S h (J h) + 2 * S h (R ε h) := by
    simp only [Q, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_add, map_smul]
    ring
  rw [hlin]
  have hJ_term : c₀ * ε * ‖h‖ ^ 2 ≤ 2 * ε * S h (J h) := by
    have := mul_le_mul_of_nonneg_left (hcoerc h) hε0.le
    linarith
  have hR_term : -(gap / 2) * ε * ‖h‖ ^ 2 ≤ 2 * S h (R ε h) := by
    have h1 : |S h (R ε h)| ≤ ‖S‖ * ‖h‖ * (δ * ε * ‖h‖) := by
      calc |S h (R ε h)| ≤ ‖S‖ * ‖h‖ * ‖R ε h‖ := S.le_opNorm₂ h (R ε h)
        _ ≤ ‖S‖ * ‖h‖ * (‖R ε‖ * ‖h‖) := by gcongr; exact (R ε).le_opNorm h
        _ ≤ ‖S‖ * ‖h‖ * (δ * ε * ‖h‖) := by gcongr
    have h2 : ‖S‖ * δ ≤ gap / 4 := by
      calc ‖S‖ * δ ≤ M * (gap / (4 * M)) := by
            gcongr
            · linarith [norm_nonneg S]
            · exact min_le_right _ _
        _ = gap / 4 := by field_simp
    have h2' : (‖S‖ * δ) * (ε * ‖h‖ ^ 2) ≤ (gap / 4) * (ε * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h3 : -(‖S‖ * δ * (ε * ‖h‖ ^ 2)) ≤ S h (R ε h) := by
      have := neg_le_of_abs_le h1
      linarith [show ‖S‖ * ‖h‖ * (δ * ε * ‖h‖) = ‖S‖ * δ * (ε * ‖h‖ ^ 2) by ring]
    linarith
  have hQ_norm : ‖Q‖ ≤ ε * (‖J‖ + 1) := by
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    calc ‖Q‖ ≤ ‖ε • J‖ + ‖R ε‖ := norm_add_le _ _
      _ = ε * ‖J‖ + ‖R ε‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      _ ≤ ε * ‖J‖ + 1 * ε := by nlinarith
      _ = ε * (‖J‖ + 1) := by ring
  have hQ_term : -(gap / 2) * ε * ‖h‖ ^ 2 ≤ S (Q h) (Q h) := by
    have h1 : |S (Q h) (Q h)| ≤ ‖S‖ * (ε * (‖J‖ + 1) * ‖h‖) * (ε * (‖J‖ + 1) * ‖h‖) := by
      calc |S (Q h) (Q h)| ≤ ‖S‖ * ‖Q h‖ * ‖Q h‖ := S.le_opNorm₂ (Q h) (Q h)
        _ ≤ ‖S‖ * (‖Q‖ * ‖h‖) * (‖Q‖ * ‖h‖) := by gcongr <;> exact Q.le_opNorm h
        _ ≤ ‖S‖ * (ε * (‖J‖ + 1) * ‖h‖) * (ε * (‖J‖ + 1) * ‖h‖) := by gcongr
    have h2 : ‖S‖ * (‖J‖ + 1) ^ 2 * ε ≤ gap / 2 := by
      have hpos : 0 < M * (‖J‖ + 1) ^ 2 := by positivity
      calc ‖S‖ * (‖J‖ + 1) ^ 2 * ε ≤ M * (‖J‖ + 1) ^ 2 * (gap / (2 * M * (‖J‖ + 1) ^ 2)) := by
            gcongr; linarith [norm_nonneg S]
        _ = gap / 2 := by field_simp
    have h2' : (‖S‖ * (‖J‖ + 1) ^ 2 * ε) * (ε * ‖h‖ ^ 2) ≤ (gap / 2) * (ε * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h3 : -(‖S‖ * (‖J‖ + 1) ^ 2 * ε * (ε * ‖h‖ ^ 2)) ≤ S (Q h) (Q h) := by
      have := neg_le_of_abs_le h1
      linarith [show ‖S‖ * (ε * (‖J‖ + 1) * ‖h‖) * (ε * (‖J‖ + 1) * ‖h‖) =
        ‖S‖ * (‖J‖ + 1) ^ 2 * ε * (ε * ‖h‖ ^ 2) by ring]
    linarith
  have hθ_eq : c₀ - gap = θ * c₀ := by simp only [gap]; ring
  nlinarith [sq_nonneg ‖h‖]

/-- **Discrete bilinear coercivity for $\varepsilon$-perturbations of the identity**: if
$2 S(h, J h) \ge c_0 \|h\|^2$ with $c_0 > 0$ and $\|R(\varepsilon)\| = o(\varepsilon)$ as
$\varepsilon \to 0^+$, then $A_\varepsilon = \mathrm{id}_E + \varepsilon J + R(\varepsilon)$
satisfies $S(A_\varepsilon h, A_\varepsilon h) - S(h, h) \ge \frac{c_0}{2}\varepsilon \|h\|^2$
for all sufficiently small $\varepsilon > 0$. -/
theorem coercive_perturb_id_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] E →L[ℝ] ℝ} (hsym : ∀ u v, S u v = S v u) {J : E →L[ℝ] E} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hcoerc : ∀ h, c₀ * ‖h‖ ^ 2 ≤ 2 * S h (J h)) {R : ℝ → E →L[ℝ] E}
    (hR : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) R (fun ε : ℝ ↦ ε)) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ h,
      (c₀ / 2) * ε * ‖h‖ ^ 2 ≤
        S ((ContinuousLinearMap.id ℝ E + ε • J + R ε) h)
          ((ContinuousLinearMap.id ℝ E + ε • J + R ε) h) - S h h := by
  have h := coercive_perturb_id_add_smul_of_lt_one hsym hc₀ (by norm_num : (1 / 2 : ℝ) < 1)
    hcoerc hR
  filter_upwards [h] with ε hε h'
  linarith [hε h']

end BilinearCoercivity

/-! ### Explicit symmetric bilinear Lyapunov forms for hyperbolic blocks -/

section HyperbolicBlocks

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx, abs_of_pos hx]

/-- Symmetric continuous bilinear Lyapunov form $S(u, v) = \mathrm{sgn}(\lambda^2 - 1)\,u v$
on $\mathbb{R}$ for a scalar discrete multiplier $\lambda$. -/
noncomputable def scalarDiscreteLyapunovForm (lam : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  Real.sign (lam ^ 2 - 1) • ContinuousLinearMap.mul ℝ ℝ

@[simp]
theorem scalarDiscreteLyapunovForm_apply (lam u v : ℝ) :
    scalarDiscreteLyapunovForm lam u v = Real.sign (lam ^ 2 - 1) * u * v := by
  simp [scalarDiscreteLyapunovForm, mul_assoc]

theorem scalarDiscreteLyapunovForm_symm (lam u v : ℝ) :
    scalarDiscreteLyapunovForm lam u v = scalarDiscreteLyapunovForm lam v u := by
  simp only [scalarDiscreteLyapunovForm_apply]
  ring

/-- **One-dimensional discrete scalar block**: for $u \mapsto \lambda u$ on $\mathbb{R}$,
$S(u, v) = \mathrm{sgn}(\lambda^2 - 1)\,u v$ satisfies
$S(\lambda u, \lambda u) - S(u, u) = |\lambda^2 - 1|\,u^2$ (strictly coercive when
$|\lambda| \neq 1$). -/
theorem scalarDiscreteLyapunov_increment (lam u : ℝ) :
    scalarDiscreteLyapunovForm lam (lam * u) (lam * u) - scalarDiscreteLyapunovForm lam u u =
      |lam ^ 2 - 1| * u ^ 2 := by
  simp only [scalarDiscreteLyapunovForm_apply]
  calc Real.sign (lam ^ 2 - 1) * (lam * u) * (lam * u) - Real.sign (lam ^ 2 - 1) * u * u
      = (Real.sign (lam ^ 2 - 1) * (lam ^ 2 - 1)) * u ^ 2 := by ring
    _ = |lam ^ 2 - 1| * u ^ 2 := by rw [sign_mul_self_eq_abs]

/-- Symmetric continuous bilinear Lyapunov form $S(u, v) = \mathrm{sgn}(\mu)\,u v$ on
$\mathbb{R}$ for a scalar continuous generator $\mu$. -/
noncomputable def scalarContinuousLyapunovForm (mu : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  Real.sign mu • ContinuousLinearMap.mul ℝ ℝ

@[simp]
theorem scalarContinuousLyapunovForm_apply (mu u v : ℝ) :
    scalarContinuousLyapunovForm mu u v = Real.sign mu * u * v := by
  simp [scalarContinuousLyapunovForm, mul_assoc]

theorem scalarContinuousLyapunovForm_symm (mu u v : ℝ) :
    scalarContinuousLyapunovForm mu u v = scalarContinuousLyapunovForm mu v u := by
  simp only [scalarContinuousLyapunovForm_apply]
  ring

/-- **One-dimensional continuous scalar block**: for $u \mapsto \mu u$ on $\mathbb{R}$,
$S(u, v) = \mathrm{sgn}(\mu)\,u v$ satisfies $2 S(u, \mu u) = 2|\mu|\,u^2$. -/
theorem scalarContinuousLyapunov_pairing (mu u : ℝ) :
    2 * scalarContinuousLyapunovForm mu u (mu * u) = 2 * |mu| * u ^ 2 := by
  simp only [scalarContinuousLyapunovForm_apply]
  calc 2 * (Real.sign mu * u * (mu * u)) = 2 * (Real.sign mu * mu) * u ^ 2 := by ring
    _ = 2 * |mu| * u ^ 2 := by rw [sign_mul_self_eq_abs]

/-- Continuous linear operator on $\mathbb{R}^2 = \mathrm{EuclideanSpace}\;\mathbb{R}\;
(\mathrm{Fin}\;2)$ induced by a $2 \times 2$ real matrix $M$. -/
noncomputable def matrix2EuclideanOp (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ
    M.mulVecLin) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toContinuousLinearMap

@[simp]
theorem matrix2EuclideanOp_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    matrix2EuclideanOp M u i = ∑ j : Fin 2, M i j * u j := by
  simp [matrix2EuclideanOp, Matrix.mulVec, dotProduct]

theorem matrix2EuclideanOp_one :
    matrix2EuclideanOp (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext u i
  simp [Matrix.one_apply]

theorem matrix2EuclideanOp_mul (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    matrix2EuclideanOp (M * N) u = matrix2EuclideanOp M (matrix2EuclideanOp N u) := by
  ext i
  simp only [matrix2EuclideanOp_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Continuous bilinear form $S(u, v) = \langle u, M v \rangle$ on
$\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ induced by a $2 \times 2$ real
matrix $M$. -/
noncomputable def matrix2BilinearForm (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (matrix2EuclideanOp M)

@[simp]
theorem matrix2BilinearForm_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2BilinearForm M u v = inner ℝ u (matrix2EuclideanOp M v) := by rfl

theorem matrix2BilinearForm_symm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2BilinearForm M u v = matrix2BilinearForm M v u := by
  simp only [matrix2BilinearForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    matrix2EuclideanOp_apply, Fin.sum_univ_two]
  have h01 : M 0 1 = M 1 0 := congr_fun (congr_fun hM 1) 0
  rw [h01]
  ring

theorem matrix2BilinearForm_op_left (M A : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2BilinearForm M (matrix2EuclideanOp A u) v = matrix2BilinearForm (Aᵀ * M) u v := by
  simp only [matrix2BilinearForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    matrix2EuclideanOp_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

theorem matrix2BilinearForm_op_right (M A : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2BilinearForm M u (matrix2EuclideanOp A v) = matrix2BilinearForm (M * A) u v := by
  rw [matrix2BilinearForm_apply, matrix2BilinearForm_apply, ← matrix2EuclideanOp_mul]

/-- Explicit symmetric Lyapunov matrix
$M_J = \mathrm{sgn}(\mathrm{tr}\,J)\bigl((\det J)\,I_2 + ((\mathrm{tr}\,J)\,I_2 - J)^\top
((\mathrm{tr}\,J)\,I_2 - J)\bigr)$ for a $2 \times 2$ Hurwitz or anti-Hurwitz matrix $J$. -/
noncomputable def matrix2HurwitzLyapunovMatrix (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sign J.trace •
    (J.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (J.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J)ᵀ *
        (J.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J))

theorem matrix2HurwitzLyapunovMatrix_isSymm (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (matrix2HurwitzLyapunovMatrix J).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, matrix2HurwitzLyapunovMatrix, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      smul_eq_mul] <;> ring

/-- **Two-dimensional Hurwitz / anti-Hurwitz Lyapunov matrix identity**: for every
$J \in M_2(\mathbb{R})$, the symmetric matrix $M_J$ satisfies
$J^\top M_J + M_J J = (2 \det J \cdot |\mathrm{tr}\,J|)\,I_2$. -/
theorem matrix2HurwitzLyapunov_pairing (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Jᵀ * matrix2HurwitzLyapunovMatrix J + matrix2HurwitzLyapunovMatrix J * J =
      (2 * J.det * |J.trace|) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← sign_mul_self_eq_abs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix2HurwitzLyapunovMatrix, Matrix.det_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Two-dimensional Hurwitz / anti-Hurwitz bilinear coercivity**: on
$\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$,
$2 S(u, J u) = 2(\det J)\,|\mathrm{tr}\,J|\,\|u\|^2$ (strictly positive when
$\mathrm{tr}\,J \neq 0$ and $\det J > 0$). -/
theorem matrix2HurwitzLyapunov_bilinear_pairing (J : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    2 * matrix2BilinearForm (matrix2HurwitzLyapunovMatrix J) u (matrix2EuclideanOp J u) =
      2 * J.det * |J.trace| * ‖u‖ ^ 2 := by
  have h1 :
      2 * matrix2BilinearForm (matrix2HurwitzLyapunovMatrix J) u (matrix2EuclideanOp J u) =
        matrix2BilinearForm
          (Jᵀ * matrix2HurwitzLyapunovMatrix J + matrix2HurwitzLyapunovMatrix J * J) u u := by
    have hsym := matrix2BilinearForm_symm (matrix2HurwitzLyapunovMatrix_isSymm J) u
      (matrix2EuclideanOp J u)
    have hleft := matrix2BilinearForm_op_left (matrix2HurwitzLyapunovMatrix J) J u u
    have hright := matrix2BilinearForm_op_right (matrix2HurwitzLyapunovMatrix J) J u u
    simp only [matrix2BilinearForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      matrix2EuclideanOp_apply, Matrix.add_apply, Fin.sum_univ_two] at hsym hleft hright ⊢
    linarith
  rw [h1, matrix2HurwitzLyapunov_pairing]
  simp only [matrix2BilinearForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    matrix2EuclideanOp_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    ite_true, ite_false, zero_ne_one, one_ne_zero]
  ring

/-- First spectral idempotent $E_1 = (\lambda_1 - \lambda_2)^{-1}(J - \lambda_2 I_2)$ of a
$2 \times 2$ real matrix with distinct real eigenvalues $\lambda_1 \neq \lambda_2$. -/
noncomputable def spectralIdempotent₁ (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (lam₁ - lam₂)⁻¹ • (J - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Second spectral idempotent $E_2 = (\lambda_2 - \lambda_1)^{-1}(J - \lambda_1 I_2)$ of a
$2 \times 2$ real matrix with distinct real eigenvalues $\lambda_1 \neq \lambda_2$. -/
noncomputable def spectralIdempotent₂ (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (lam₂ - lam₁)⁻¹ • (J - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem spectralIdempotent₁_add_spectralIdempotent₂ (J : Matrix (Fin 2) (Fin 2) ℝ)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) :
    spectralIdempotent₁ J lam₁ lam₂ + spectralIdempotent₂ J lam₁ lam₂ = 1 := by
  have h12 : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralIdempotent₁, spectralIdempotent₂] <;>
    · field_simp; ring

theorem spectralIdempotent₁_mul_spectralIdempotent₂ (J : Matrix (Fin 2) (Fin 2) ℝ)
    {lam₁ lam₂ : ℝ}
    (hchar : J ^ 2 - (lam₁ + lam₂) • J + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) :
    spectralIdempotent₁ J lam₁ lam₂ * spectralIdempotent₂ J lam₁ lam₂ = 0 := by
  have hfac :
      (J - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (J - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    calc (J - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (J - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        = J ^ 2 - (lam₁ + lam₂) • J + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [sq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring
      _ = 0 := hchar
  simp [spectralIdempotent₁, spectralIdempotent₂, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, hfac]

/-- Orthogonality $E_2 E_1 = 0$ of the spectral idempotents of $J$. -/
theorem spectralIdempotent₂_mul_spectralIdempotent₁ (J : Matrix (Fin 2) (Fin 2) ℝ)
    {lam₁ lam₂ : ℝ}
    (hchar : J ^ 2 - (lam₁ + lam₂) • J + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) :
    spectralIdempotent₂ J lam₁ lam₂ * spectralIdempotent₁ J lam₁ lam₂ = 0 := by
  have hchar' :
      J ^ 2 - (lam₂ + lam₁) • J + (lam₂ * lam₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simpa [add_comm, mul_comm] using hchar
  simpa [spectralIdempotent₁, spectralIdempotent₂] using
    spectralIdempotent₁_mul_spectralIdempotent₂ J hchar'

theorem mul_spectralIdempotent₁ (J : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℝ}
    (hne : lam₁ ≠ lam₂)
    (hchar : J ^ 2 - (lam₁ + lam₂) • J + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) :
    J * spectralIdempotent₁ J lam₁ lam₂ = lam₁ • spectralIdempotent₁ J lam₁ lam₂ := by
  have h12 : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  have h00 := congr_fun (congr_fun hchar 0) 0
  have h01 := congr_fun (congr_fun hchar 0) 1
  have h10 := congr_fun (congr_fun hchar 1) 0
  have h11 := congr_fun (congr_fun hchar 1) 1
  simp only [sq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul,
    ite_true, ite_false, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralIdempotent₁, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
    · field_simp; linarith

theorem mul_spectralIdempotent₂ (J : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℝ}
    (hne : lam₁ ≠ lam₂)
    (hchar : J ^ 2 - (lam₁ + lam₂) • J + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) :
    J * spectralIdempotent₂ J lam₁ lam₂ = lam₂ • spectralIdempotent₂ J lam₁ lam₂ := by
  have hchar' :
      J ^ 2 - (lam₂ + lam₁) • J + (lam₂ * lam₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simpa [add_comm, mul_comm] using hchar
  simpa [spectralIdempotent₁, spectralIdempotent₂] using
    mul_spectralIdempotent₁ J hne.symm hchar'

private lemma matrix2_comm_spectralIdempotent₁ (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ) :
    spectralIdempotent₁ J lam₁ lam₂ * J = J * spectralIdempotent₁ J lam₁ lam₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralIdempotent₁, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring

private lemma matrix2_comm_spectralIdempotent₂ (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ) :
    spectralIdempotent₂ J lam₁ lam₂ * J = J * spectralIdempotent₂ J lam₁ lam₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralIdempotent₂, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring

private lemma euclideanSpace_fin2_norm_sq_le_two_sum (u v w : EuclideanSpace ℝ (Fin 2))
    (h : u = v + w) : ‖u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have htri : ‖u‖ ≤ ‖v‖ + ‖w‖ := by rw [h]; exact norm_add_le v w
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg w, sq_nonneg (‖v‖ - ‖w‖)]

/-- Symmetric continuous bilinear Lyapunov form
$S(u, v) = \mathrm{sgn}(\lambda_1)\langle E_1 u, E_1 v \rangle +
\mathrm{sgn}(\lambda_2)\langle E_2 u, E_2 v \rangle$ for a $2 \times 2$ real saddle matrix. -/
noncomputable def matrix2SaddleLyapunovForm (J : Matrix (Fin 2) (Fin 2) ℝ)
    (lam₁ lam₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  Real.sign lam₁ •
      (innerSL ℝ).bilinearComp
        (matrix2EuclideanOp (spectralIdempotent₁ J lam₁ lam₂))
        (matrix2EuclideanOp (spectralIdempotent₁ J lam₁ lam₂)) +
    Real.sign lam₂ •
      (innerSL ℝ).bilinearComp
        (matrix2EuclideanOp (spectralIdempotent₂ J lam₁ lam₂))
        (matrix2EuclideanOp (spectralIdempotent₂ J lam₁ lam₂))

@[simp]
theorem matrix2SaddleLyapunovForm_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2SaddleLyapunovForm J lam₁ lam₂ u v =
      Real.sign lam₁ *
          inner ℝ (matrix2EuclideanOp (spectralIdempotent₁ J lam₁ lam₂) u)
            (matrix2EuclideanOp (spectralIdempotent₁ J lam₁ lam₂) v) +
        Real.sign lam₂ *
          inner ℝ (matrix2EuclideanOp (spectralIdempotent₂ J lam₁ lam₂) u)
            (matrix2EuclideanOp (spectralIdempotent₂ J lam₁ lam₂) v) := by rfl

theorem matrix2SaddleLyapunovForm_symm (J : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2SaddleLyapunovForm J lam₁ lam₂ u v = matrix2SaddleLyapunovForm J lam₁ lam₂ v u := by
  simp only [matrix2SaddleLyapunovForm_apply, real_inner_comm]

/-- **Two-dimensional saddle spectral-idempotent Lyapunov coercivity**: for
$J \in M_2(\mathbb{R})$ with distinct real eigenvalues $\lambda_1 \neq \lambda_2$
($J^2 - (\lambda_1 + \lambda_2) J + \lambda_1 \lambda_2 I_2 = 0$), the spectral idempotent form
satisfies $2 S(u, J u) = 2|\lambda_1|\,\|E_1 u\|^2 + 2|\lambda_2|\,\|E_2 u\|^2 \ge
\min(|\lambda_1|, |\lambda_2|)\,\|u\|^2$. -/
theorem matrix2SaddleLyapunov_pairing (J : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℝ}
    (hne : lam₁ ≠ lam₂)
    (hchar : J ^ 2 - (lam₁ + lam₂) • J + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    min |lam₁| |lam₂| * ‖u‖ ^ 2 ≤
      2 * matrix2SaddleLyapunovForm J lam₁ lam₂ u (matrix2EuclideanOp J u) := by
  set E₁ := spectralIdempotent₁ J lam₁ lam₂
  set E₂ := spectralIdempotent₂ J lam₁ lam₂
  have hEJ₁ : matrix2EuclideanOp E₁ (matrix2EuclideanOp J u) =
      lam₁ • matrix2EuclideanOp E₁ u := by
    rw [← matrix2EuclideanOp_mul, matrix2_comm_spectralIdempotent₁,
      mul_spectralIdempotent₁ J hne hchar]
    ext i
    simp only [matrix2EuclideanOp_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hEJ₂ : matrix2EuclideanOp E₂ (matrix2EuclideanOp J u) =
      lam₂ • matrix2EuclideanOp E₂ u := by
    rw [← matrix2EuclideanOp_mul, matrix2_comm_spectralIdempotent₂,
      mul_spectralIdempotent₂ J hne hchar]
    ext i
    simp only [matrix2EuclideanOp_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hexact :
      2 * matrix2SaddleLyapunovForm J lam₁ lam₂ u (matrix2EuclideanOp J u) =
        2 * |lam₁| * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
          2 * |lam₂| * ‖matrix2EuclideanOp E₂ u‖ ^ 2 := by
    simp only [matrix2SaddleLyapunovForm_apply, E₁, E₂] at hEJ₁ hEJ₂ ⊢
    rw [hEJ₁, hEJ₂, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    calc 2 * (Real.sign lam₁ * (lam₁ * ‖matrix2EuclideanOp E₁ u‖ ^ 2) +
            Real.sign lam₂ * (lam₂ * ‖matrix2EuclideanOp E₂ u‖ ^ 2))
        = 2 * (Real.sign lam₁ * lam₁) * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
            2 * (Real.sign lam₂ * lam₂) * ‖matrix2EuclideanOp E₂ u‖ ^ 2 := by ring
      _ = 2 * |lam₁| * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
            2 * |lam₂| * ‖matrix2EuclideanOp E₂ u‖ ^ 2 := by
          rw [sign_mul_self_eq_abs, sign_mul_self_eq_abs]
  have hdecomp : u = matrix2EuclideanOp E₁ u + matrix2EuclideanOp E₂ u := by
    have h1 := congr_arg (fun M ↦ matrix2EuclideanOp M u)
      (spectralIdempotent₁_add_spectralIdempotent₂ J hne)
    rw [matrix2EuclideanOp_one, ContinuousLinearMap.id_apply] at h1
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h1
    simpa [E₁, E₂, Matrix.add_apply, add_mul, Finset.sum_add_distrib] using hi.symm
  have hpara := euclideanSpace_fin2_norm_sq_le_two_sum u _ _ hdecomp
  rw [hexact]
  have hmin1 : min |lam₁| |lam₂| ≤ |lam₁| := min_le_left _ _
  have hmin2 : min |lam₁| |lam₂| ≤ |lam₂| := min_le_right _ _
  have hmin_nonneg : 0 ≤ min |lam₁| |lam₂| := le_min (abs_nonneg _) (abs_nonneg _)
  nlinarith [sq_nonneg ‖matrix2EuclideanOp E₁ u‖, sq_nonneg ‖matrix2EuclideanOp E₂ u‖]

/-- Symmetric continuous bilinear Lyapunov form
$S(u, v) = \mathrm{sgn}(\mu_1^2 - 1)\langle E_1 u, E_1 v \rangle +
\mathrm{sgn}(\mu_2^2 - 1)\langle E_2 u, E_2 v \rangle$ for a discrete $2 \times 2$ saddle. -/
noncomputable def matrix2DiscreteSaddleLyapunovForm (A : Matrix (Fin 2) (Fin 2) ℝ)
    (μ₁ μ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  Real.sign (μ₁ ^ 2 - 1) •
      (innerSL ℝ).bilinearComp
        (matrix2EuclideanOp (spectralIdempotent₁ A μ₁ μ₂))
        (matrix2EuclideanOp (spectralIdempotent₁ A μ₁ μ₂)) +
    Real.sign (μ₂ ^ 2 - 1) •
      (innerSL ℝ).bilinearComp
        (matrix2EuclideanOp (spectralIdempotent₂ A μ₁ μ₂))
        (matrix2EuclideanOp (spectralIdempotent₂ A μ₁ μ₂))

@[simp]
theorem matrix2DiscreteSaddleLyapunovForm_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matrix2DiscreteSaddleLyapunovForm A μ₁ μ₂ u v =
      Real.sign (μ₁ ^ 2 - 1) *
          inner ℝ (matrix2EuclideanOp (spectralIdempotent₁ A μ₁ μ₂) u)
            (matrix2EuclideanOp (spectralIdempotent₁ A μ₁ μ₂) v) +
        Real.sign (μ₂ ^ 2 - 1) *
          inner ℝ (matrix2EuclideanOp (spectralIdempotent₂ A μ₁ μ₂) u)
            (matrix2EuclideanOp (spectralIdempotent₂ A μ₁ μ₂) v) := by rfl

/-- **Two-dimensional discrete saddle spectral-idempotent Lyapunov coercivity**: for
$A \in M_2(\mathbb{R})$ with distinct real eigenvalues $\mu_1 \neq \mu_2$,
$S(A u, A u) - S(u, u) \ge \frac{1}{2}\min(|\mu_1^2 - 1|, |\mu_2^2 - 1|)\,\|u\|^2$. -/
theorem matrix2DiscreteSaddleLyapunov_increment (A : Matrix (Fin 2) (Fin 2) ℝ) {μ₁ μ₂ : ℝ}
    (hne : μ₁ ≠ μ₂)
    (hchar : A ^ 2 - (μ₁ + μ₂) • A + (μ₁ * μ₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2) * min |μ₁ ^ 2 - 1| |μ₂ ^ 2 - 1| * ‖u‖ ^ 2 ≤
      matrix2DiscreteSaddleLyapunovForm A μ₁ μ₂ (matrix2EuclideanOp A u)
          (matrix2EuclideanOp A u) -
        matrix2DiscreteSaddleLyapunovForm A μ₁ μ₂ u u := by
  set E₁ := spectralIdempotent₁ A μ₁ μ₂
  set E₂ := spectralIdempotent₂ A μ₁ μ₂
  have hEA₁ : matrix2EuclideanOp E₁ (matrix2EuclideanOp A u) =
      μ₁ • matrix2EuclideanOp E₁ u := by
    rw [← matrix2EuclideanOp_mul, matrix2_comm_spectralIdempotent₁,
      mul_spectralIdempotent₁ A hne hchar]
    ext i
    simp only [matrix2EuclideanOp_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hEA₂ : matrix2EuclideanOp E₂ (matrix2EuclideanOp A u) =
      μ₂ • matrix2EuclideanOp E₂ u := by
    rw [← matrix2EuclideanOp_mul, matrix2_comm_spectralIdempotent₂,
      mul_spectralIdempotent₂ A hne hchar]
    ext i
    simp only [matrix2EuclideanOp_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hexact :
      matrix2DiscreteSaddleLyapunovForm A μ₁ μ₂ (matrix2EuclideanOp A u)
          (matrix2EuclideanOp A u) -
        matrix2DiscreteSaddleLyapunovForm A μ₁ μ₂ u u =
        |μ₁ ^ 2 - 1| * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
          |μ₂ ^ 2 - 1| * ‖matrix2EuclideanOp E₂ u‖ ^ 2 := by
    simp only [matrix2DiscreteSaddleLyapunovForm_apply, E₁, E₂] at hEA₁ hEA₂ ⊢
    rw [hEA₁, hEA₂, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    calc (Real.sign (μ₁ ^ 2 - 1) * (μ₁ * (μ₁ * ‖matrix2EuclideanOp E₁ u‖ ^ 2)) +
            Real.sign (μ₂ ^ 2 - 1) * (μ₂ * (μ₂ * ‖matrix2EuclideanOp E₂ u‖ ^ 2))) -
          (Real.sign (μ₁ ^ 2 - 1) * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
            Real.sign (μ₂ ^ 2 - 1) * ‖matrix2EuclideanOp E₂ u‖ ^ 2)
        = (Real.sign (μ₁ ^ 2 - 1) * (μ₁ ^ 2 - 1)) * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
            (Real.sign (μ₂ ^ 2 - 1) * (μ₂ ^ 2 - 1)) * ‖matrix2EuclideanOp E₂ u‖ ^ 2 := by ring
      _ = |μ₁ ^ 2 - 1| * ‖matrix2EuclideanOp E₁ u‖ ^ 2 +
            |μ₂ ^ 2 - 1| * ‖matrix2EuclideanOp E₂ u‖ ^ 2 := by
          rw [sign_mul_self_eq_abs, sign_mul_self_eq_abs]
  have hdecomp : u = matrix2EuclideanOp E₁ u + matrix2EuclideanOp E₂ u := by
    have h1 := congr_arg (fun M ↦ matrix2EuclideanOp M u)
      (spectralIdempotent₁_add_spectralIdempotent₂ A hne)
    rw [matrix2EuclideanOp_one, ContinuousLinearMap.id_apply] at h1
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h1
    simpa [E₁, E₂, Matrix.add_apply, add_mul, Finset.sum_add_distrib] using hi.symm
  have hpara := euclideanSpace_fin2_norm_sq_le_two_sum u _ _ hdecomp
  rw [hexact]
  have hmin1 : min |μ₁ ^ 2 - 1| |μ₂ ^ 2 - 1| ≤ |μ₁ ^ 2 - 1| := min_le_left _ _
  have hmin2 : min |μ₁ ^ 2 - 1| |μ₂ ^ 2 - 1| ≤ |μ₂ ^ 2 - 1| := min_le_right _ _
  have hmin_nonneg : 0 ≤ min |μ₁ ^ 2 - 1| |μ₂ ^ 2 - 1| := le_min (abs_nonneg _) (abs_nonneg _)
  nlinarith [sq_nonneg ‖matrix2EuclideanOp E₁ u‖, sq_nonneg ‖matrix2EuclideanOp E₂ u‖]

/-! ### Block-triangular, similitude-rotation, and two-timescale Lyapunov forms -/

/-- Weighted product bilinear form $S_\gamma((u_1, u_2), (v_1, v_2)) = S_1(u_1, v_1) +
\gamma S_2(u_2, v_2)$ on $E_1 \times E_2$. -/
noncomputable def prodWeightedBilinearForm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (S₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ) (S₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) (γ : ℝ) :
    (E₁ × E₂) →L[ℝ] (E₁ × E₂) →L[ℝ] ℝ :=
  S₁.bilinearComp (ContinuousLinearMap.fst ℝ E₁ E₂) (ContinuousLinearMap.fst ℝ E₁ E₂) +
    γ • S₂.bilinearComp (ContinuousLinearMap.snd ℝ E₁ E₂) (ContinuousLinearMap.snd ℝ E₁ E₂)

@[simp]
theorem prodWeightedBilinearForm_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (S₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ) (S₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) (γ : ℝ) (u v : E₁ × E₂) :
    prodWeightedBilinearForm S₁ S₂ γ u v = S₁ u.1 v.1 + γ * S₂ u.2 v.2 := by rfl

theorem prodWeightedBilinearForm_symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {S₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ} {S₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ}
    (hsym₁ : ∀ u v, S₁ u v = S₁ v u) (hsym₂ : ∀ u v, S₂ u v = S₂ v u) (γ : ℝ)
    (u v : E₁ × E₂) :
    prodWeightedBilinearForm S₁ S₂ γ u v = prodWeightedBilinearForm S₁ S₂ γ v u := by
  simp only [prodWeightedBilinearForm_apply, hsym₁ u.1 v.1, hsym₂ u.2 v.2]

/-- Planar similitude-rotation matrix
$\begin{psmallmatrix} p & -q \\ q & p \end{psmallmatrix} \in M_2(\mathbb{R})$. -/
def similitudeRotationMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => p
    | 0, 1 => -q
    | 1, 0 => q
    | 1, 1 => p

/-- Symmetric continuous bilinear form on $\mathbb{R}^2 \times \mathbb{R}$ for a discrete
similitude-rotation plus scalar block. -/
noncomputable def similitudeRotationDiscreteForm (p q μ γ : ℝ) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  prodWeightedBilinearForm (Real.sign (p ^ 2 + q ^ 2 - 1) • innerSL ℝ)
    (scalarDiscreteLyapunovForm μ) γ

@[simp]
theorem similitudeRotationDiscreteForm_apply (p q μ γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    similitudeRotationDiscreteForm p q μ γ u v =
      Real.sign (p ^ 2 + q ^ 2 - 1) * inner ℝ u.1 v.1 +
        γ * (Real.sign (μ ^ 2 - 1) * u.2 * v.2) := by
  simp only [similitudeRotationDiscreteForm, prodWeightedBilinearForm_apply,
    scalarDiscreteLyapunovForm_apply, smul_apply, smul_eq_mul]
  rfl

/-- Symmetric continuous bilinear form on $\mathbb{R}^2 \times \mathbb{R}$ for a continuous
similitude-rotation plus scalar block. -/
noncomputable def similitudeRotationContinuousForm (α lam γ : ℝ) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  prodWeightedBilinearForm (Real.sign α • innerSL ℝ) (scalarContinuousLyapunovForm lam) γ

@[simp]
theorem similitudeRotationContinuousForm_apply (α lam γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    similitudeRotationContinuousForm α lam γ u v =
      Real.sign α * inner ℝ u.1 v.1 + γ * (Real.sign lam * u.2 * v.2) := by
  simp only [similitudeRotationContinuousForm, prodWeightedBilinearForm_apply,
    scalarContinuousLyapunovForm_apply, smul_apply, smul_eq_mul]
  rfl

/-- **Three-dimensional discrete similitude-rotation plus scalar block**: for
$A(u, z) = (R u + z c, \mu z)$ with $R = \begin{psmallmatrix} p & -q \\ q & p \end{psmallmatrix}$,
$r^2 = p^2 + q^2 \neq 1$, $|\mu| \neq 1$, and
$\gamma > \frac{\|c\|^2}{|\mu^2 - 1|}\bigl(\frac{2 r^2}{|r^2 - 1|} + 1\bigr)$,
there exists $c_0 > 0$ such that $S(A w, A w) - S(w, w) \ge c_0(\|u\|^2 + z^2)$. -/
theorem similitudeRotationDiscreteLyapunov_increment (p q μ γ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (hr : p ^ 2 + q ^ 2 ≠ 1) (hμ : |μ| ≠ 1)
    (hγ : ‖c‖ ^ 2 / |μ ^ 2 - 1| * (2 * (p ^ 2 + q ^ 2) / |p ^ 2 + q ^ 2 - 1| + 1) < γ) :
    ∃ c₀ > 0, ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      c₀ * (‖w.1‖ ^ 2 + w.2 ^ 2) ≤
        similitudeRotationDiscreteForm p q μ γ
            (matrix2EuclideanOp (similitudeRotationMatrix p q) w.1 + w.2 • c, μ * w.2)
            (matrix2EuclideanOp (similitudeRotationMatrix p q) w.1 + w.2 • c, μ * w.2) -
          similitudeRotationDiscreteForm p q μ γ w w := by
  set r2 : ℝ := p ^ 2 + q ^ 2
  have hr_pos : 0 < |r2 - 1| := abs_pos.mpr (sub_ne_zero.mpr hr)
  have hμ_pos : 0 < |μ ^ 2 - 1| := by
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    intro hsq
    have habs : |μ| ^ 2 = 1 := by simpa [sq_abs] using hsq
    have : |μ| = 1 := by nlinarith [abs_nonneg μ]
    exact hμ this
  set R := matrix2EuclideanOp (similitudeRotationMatrix p q)
  have hR_norm_sq : ∀ u : EuclideanSpace ℝ (Fin 2), ‖R u‖ ^ 2 = r2 * ‖u‖ ^ 2 := by
    intro u
    simp only [R, similitudeRotationMatrix, matrix2EuclideanOp_apply, Matrix.of_apply,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, r2]
    ring
  have hR_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖R u‖ ≤ Real.sqrt r2 * ‖u‖ := by
    intro u
    have hsq : ‖R u‖ ^ 2 = (Real.sqrt r2 * ‖u‖) ^ 2 := by
      rw [hR_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have hdiff : (Real.sqrt r2 * ‖u‖ - ‖R u‖) * (Real.sqrt r2 * ‖u‖ + ‖R u‖) = 0 := by
      nlinarith [hsq]
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · have : 0 ≤ Real.sqrt r2 * ‖u‖ := by positivity
      linarith [norm_nonneg (R u)]
  let cz : ℝ := γ * |μ ^ 2 - 1| - 2 * r2 * ‖c‖ ^ 2 / |r2 - 1| - ‖c‖ ^ 2
  have hcz : 0 < cz := by
    have hγ' : ‖c‖ ^ 2 * (2 * r2 / |r2 - 1| + 1) / |μ ^ 2 - 1| < γ := by
      simpa [div_mul_eq_mul_div, r2] using hγ
    have h1 : ‖c‖ ^ 2 * (2 * r2 / |r2 - 1| + 1) < γ * |μ ^ 2 - 1| :=
      (div_lt_iff₀ hμ_pos).mp hγ'
    have h1' : ‖c‖ ^ 2 * (2 * r2 / |r2 - 1| + 1) = 2 * r2 * ‖c‖ ^ 2 / |r2 - 1| + ‖c‖ ^ 2 := by
      ring
    simp only [cz]
    linarith
  refine ⟨min (|r2 - 1| / 2) cz, lt_min (by positivity) hcz, fun w ↦ ?_⟩
  simp only [similitudeRotationDiscreteForm_apply, r2]
  have h_inner :
      inner ℝ (R w.1 + w.2 • c) (R w.1 + w.2 • c) =
        inner ℝ (R w.1) (R w.1) + 2 * w.2 * inner ℝ (R w.1) c + w.2 ^ 2 * inner ℝ c c := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_comm c (R w.1)]
    simp only [conj_trivial]
    ring
  rw [h_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hR_norm_sq]
  have h_rot :
      Real.sign (r2 - 1) * (r2 * ‖w.1‖ ^ 2) - Real.sign (r2 - 1) * ‖w.1‖ ^ 2 =
        |r2 - 1| * ‖w.1‖ ^ 2 := by
    calc Real.sign (r2 - 1) * (r2 * ‖w.1‖ ^ 2) - Real.sign (r2 - 1) * ‖w.1‖ ^ 2
        = (Real.sign (r2 - 1) * (r2 - 1)) * ‖w.1‖ ^ 2 := by ring
      _ = |r2 - 1| * ‖w.1‖ ^ 2 := by rw [sign_mul_self_eq_abs]
  have h_z :
      γ * (Real.sign (μ ^ 2 - 1) * (μ * w.2) * (μ * w.2)) -
          γ * (Real.sign (μ ^ 2 - 1) * w.2 * w.2) =
        γ * |μ ^ 2 - 1| * w.2 ^ 2 := by
    calc γ * (Real.sign (μ ^ 2 - 1) * (μ * w.2) * (μ * w.2)) -
            γ * (Real.sign (μ ^ 2 - 1) * w.2 * w.2)
        = γ * (Real.sign (μ ^ 2 - 1) * (μ ^ 2 - 1)) * w.2 ^ 2 := by ring
      _ = γ * |μ ^ 2 - 1| * w.2 ^ 2 := by rw [sign_mul_self_eq_abs]
  have h_cross :
      -(|r2 - 1| / 2) * ‖w.1‖ ^ 2 - (2 * r2 * ‖c‖ ^ 2 / |r2 - 1|) * w.2 ^ 2 ≤
        Real.sign (r2 - 1) * (2 * w.2 * inner ℝ (R w.1) c) := by
    have hcs : |inner ℝ (R w.1) c| ≤ Real.sqrt r2 * ‖w.1‖ * ‖c‖ := by
      calc |inner ℝ (R w.1) c| ≤ ‖R w.1‖ * ‖c‖ := abs_real_inner_le_norm (R w.1) c
        _ ≤ Real.sqrt r2 * ‖w.1‖ * ‖c‖ := by gcongr; exact hR_norm w.1
    have hsgn : |Real.sign (r2 - 1)| ≤ 1 := by
      rcases lt_trichotomy (r2 - 1) 0 with h1 | h1 | h1
      · rw [Real.sign_of_neg h1]; norm_num
      · rw [h1, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h1]; norm_num
    have habs :
        |Real.sign (r2 - 1) * (2 * w.2 * inner ℝ (R w.1) c)| ≤
          2 * (Real.sqrt r2 * ‖c‖) * 1 * ‖w.1‖ * |w.2| := by
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
      calc |Real.sign (r2 - 1)| * (2 * |w.2| * |inner ℝ (R w.1) c|)
          ≤ 1 * (2 * |w.2| * (Real.sqrt r2 * ‖w.1‖ * ‖c‖)) := by gcongr
        _ = 2 * (Real.sqrt r2 * ‖c‖) * 1 * ‖w.1‖ * |w.2| := by ring
    have hy := young_mul_le (a := Real.sqrt r2 * ‖c‖) (b := 1) (x := ‖w.1‖) (y := |w.2|)
      (by positivity : 0 < |r2 - 1| / 2)
    have hcoeff :
        ((Real.sqrt r2 * ‖c‖ * 1) ^ 2 / (|r2 - 1| / 2)) * |w.2| ^ 2 =
          (2 * r2 * ‖c‖ ^ 2 / |r2 - 1|) * w.2 ^ 2 := by
      rw [mul_one, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      field_simp [hr_pos.ne']
    have h2 := neg_le_of_abs_le habs
    linarith
  have h_c2 : -‖c‖ ^ 2 * w.2 ^ 2 ≤ Real.sign (r2 - 1) * (w.2 ^ 2 * ‖c‖ ^ 2) := by
    rcases lt_trichotomy (r2 - 1) 0 with h1 | h1 | h1
    · rw [Real.sign_of_neg h1]
      linarith [show -‖c‖ ^ 2 * w.2 ^ 2 = -1 * (w.2 ^ 2 * ‖c‖ ^ 2) by ring]
    · rw [h1, Real.sign_zero, zero_mul]
      nlinarith [sq_nonneg ‖c‖, sq_nonneg w.2]
    · rw [Real.sign_of_pos h1]
      nlinarith [sq_nonneg ‖c‖, sq_nonneg w.2]
  have hmin1 : min (|r2 - 1| / 2) cz ≤ |r2 - 1| / 2 := min_le_left _ _
  have hmin2 : min (|r2 - 1| / 2) cz ≤ cz := min_le_right _ _
  have htot :
      (|r2 - 1| / 2) * ‖w.1‖ ^ 2 + cz * w.2 ^ 2 ≤
        Real.sign (r2 - 1) * (r2 * ‖w.1‖ ^ 2 + 2 * w.2 * inner ℝ (R w.1) c + w.2 ^ 2 * ‖c‖ ^ 2) +
          γ * (Real.sign (μ ^ 2 - 1) * (μ * w.2) * (μ * w.2)) -
          (Real.sign (r2 - 1) * ‖w.1‖ ^ 2 + γ * (Real.sign (μ ^ 2 - 1) * w.2 * w.2)) := by
    simp only [cz]
    linarith
  nlinarith [sq_nonneg ‖w.1‖, sq_nonneg w.2]

/-- **Three-dimensional continuous similitude-rotation plus scalar block**: for
$J(u, z) = (R_0 u + z c, \lambda z)$ with
$R_0 = \begin{psmallmatrix} \alpha & -\beta \\ \beta & \alpha \end{psmallmatrix}$,
$\alpha \neq 0$, $\lambda \neq 0$, and $\gamma > \frac{\|c\|^2}{2|\alpha|\,|\lambda|}$,
there exists $c_0 > 0$ such that $2 S(w, J w) \ge c_0(\|u\|^2 + z^2)$. -/
theorem similitudeRotationContinuousLyapunov_pairing (α β lam γ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (hα : α ≠ 0) (hlam : lam ≠ 0)
    (hγ : ‖c‖ ^ 2 / (2 * |α| * |lam|) < γ) :
    ∃ c₀ > 0, ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      c₀ * (‖w.1‖ ^ 2 + w.2 ^ 2) ≤
        2 * similitudeRotationContinuousForm α lam γ w
          (matrix2EuclideanOp (similitudeRotationMatrix α β) w.1 + w.2 • c, lam * w.2) := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  let cz : ℝ := 2 * γ * |lam| - ‖c‖ ^ 2 / |α|
  have hcz : 0 < cz := by
    have h1 : ‖c‖ ^ 2 < γ * (2 * |α| * |lam|) :=
      (div_lt_iff₀ (mul_pos (mul_pos two_pos hα_pos) hlam_pos)).mp hγ
    have h2 : ‖c‖ ^ 2 / |α| < 2 * γ * |lam| := by rw [div_lt_iff₀ hα_pos]; linarith
    simp only [cz]
    linarith
  refine ⟨min |α| cz, lt_min hα_pos hcz, fun w ↦ ?_⟩
  simp only [similitudeRotationContinuousForm_apply]
  have h_inner :
      inner ℝ w.1 (matrix2EuclideanOp (similitudeRotationMatrix α β) w.1 + w.2 • c) =
        α * ‖w.1‖ ^ 2 + w.2 * inner ℝ w.1 c := by
    rw [inner_add_right, inner_smul_right]
    have hR0 :
        inner ℝ w.1 (matrix2EuclideanOp (similitudeRotationMatrix α β) w.1) = α * ‖w.1‖ ^ 2 := by
      simp only [similitudeRotationMatrix, matrix2EuclideanOp_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      ring
    rw [hR0]
  rw [h_inner]
  have h_rot : 2 * (Real.sign α * (α * ‖w.1‖ ^ 2)) = 2 * |α| * ‖w.1‖ ^ 2 := by
    calc 2 * (Real.sign α * (α * ‖w.1‖ ^ 2)) = 2 * (Real.sign α * α) * ‖w.1‖ ^ 2 := by ring
      _ = 2 * |α| * ‖w.1‖ ^ 2 := by rw [sign_mul_self_eq_abs]
  have h_z : 2 * (γ * (Real.sign lam * w.2 * (lam * w.2))) = 2 * γ * |lam| * w.2 ^ 2 := by
    calc 2 * (γ * (Real.sign lam * w.2 * (lam * w.2)))
        = 2 * γ * (Real.sign lam * lam) * w.2 ^ 2 := by ring
      _ = 2 * γ * |lam| * w.2 ^ 2 := by rw [sign_mul_self_eq_abs]
  have h_cross :
      -|α| * ‖w.1‖ ^ 2 - (‖c‖ ^ 2 / |α|) * w.2 ^ 2 ≤
        2 * (Real.sign α * (w.2 * inner ℝ w.1 c)) := by
    have hcs : |inner ℝ w.1 c| ≤ ‖w.1‖ * ‖c‖ := abs_real_inner_le_norm w.1 c
    have hsgn : |Real.sign α| ≤ 1 := by
      rcases lt_trichotomy α 0 with h1 | h1 | h1
      · rw [Real.sign_of_neg h1]; norm_num
      · rw [h1, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h1]; norm_num
    have habs :
        |2 * (Real.sign α * (w.2 * inner ℝ w.1 c))| ≤ 2 * ‖c‖ * 1 * ‖w.1‖ * |w.2| := by
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
      calc 2 * (|Real.sign α| * (|w.2| * |inner ℝ w.1 c|))
          ≤ 2 * (1 * (|w.2| * (‖w.1‖ * ‖c‖))) := by gcongr
        _ = 2 * ‖c‖ * 1 * ‖w.1‖ * |w.2| := by ring
    have hy := young_mul_le (a := ‖c‖) (b := 1) (x := ‖w.1‖) (y := |w.2|) hα_pos
    have hcoeff : ((‖c‖ * 1) ^ 2 / |α|) * |w.2| ^ 2 = (‖c‖ ^ 2 / |α|) * w.2 ^ 2 := by
      rw [mul_one, sq_abs]
    have h2 := neg_le_of_abs_le habs
    linarith
  have hmin1 : min |α| cz ≤ |α| := min_le_left _ _
  have hmin2 : min |α| cz ≤ cz := min_le_right _ _
  have htot :
      |α| * ‖w.1‖ ^ 2 + cz * w.2 ^ 2 ≤
        2 * (Real.sign α * (α * ‖w.1‖ ^ 2 + w.2 * inner ℝ w.1 c) +
          γ * (Real.sign lam * w.2 * (lam * w.2))) := by
    simp only [cz]
    linarith
  nlinarith [sq_nonneg ‖w.1‖, sq_nonneg w.2]

/-- Upper block-triangular operator $(u_1, u_2) \mapsto (A_1 u_1 + B u_2, A_2 u_2)$ on
$E_1 \times E_2$. -/
noncomputable def upperBlockTriangularOp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A₁ : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₁) (A₂ : E₂ →L[ℝ] E₂) :
    (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
  (A₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + B.comp (ContinuousLinearMap.snd ℝ E₁ E₂)).prod
    (A₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))

@[simp]
theorem upperBlockTriangularOp_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A₁ : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₁) (A₂ : E₂ →L[ℝ] E₂) (u : E₁ × E₂) :
    upperBlockTriangularOp A₁ B A₂ u = (A₁ u.1 + B u.2, A₂ u.2) := by rfl

/-- **Block-triangular discrete Lyapunov coercivity**: if $A_1$ and $A_2$ are discrete-coercive
with respect to continuous symmetric bilinear forms $S_1, S_2$ with constants $c_1, c_2 > 0$, then
for any coupling $B \in \mathcal{L}(E_2, E_1)$ there exists $\gamma > 0$ such that
$S_\gamma((u_1, u_2), (v_1, v_2)) = S_1(u_1, v_1) + \gamma S_2(u_2, v_2)$ satisfies
$S_\gamma(A u, A u) - S_\gamma(u, u) \ge \frac{c_1}{2}\|u_1\|^2 + \frac{c_2}{2}\gamma \|u_2\|^2$
for $A(u_1, u_2) = (A_1 u_1 + B u_2, A_2 u_2)$. -/
theorem blockTriangularLyapunov_increment {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {S₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ} {S₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ}
    (hsym₁ : ∀ u v, S₁ u v = S₁ v u) {A₁ : E₁ →L[ℝ] E₁} {A₂ : E₂ →L[ℝ] E₂}
    (B : E₂ →L[ℝ] E₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∀ u₁, c₁ * ‖u₁‖ ^ 2 ≤ S₁ (A₁ u₁) (A₁ u₁) - S₁ u₁ u₁)
    (h₂ : ∀ u₂, c₂ * ‖u₂‖ ^ 2 ≤ S₂ (A₂ u₂) (A₂ u₂) - S₂ u₂ u₂) :
    ∃ γ > 0, ∀ u : E₁ × E₂,
      (c₁ / 2) * ‖u.1‖ ^ 2 + (c₂ / 2) * γ * ‖u.2‖ ^ 2 ≤
        prodWeightedBilinearForm S₁ S₂ γ (upperBlockTriangularOp A₁ B A₂ u)
            (upperBlockTriangularOp A₁ B A₂ u) -
          prodWeightedBilinearForm S₁ S₂ γ u u := by
  let K : ℝ := ‖S₁‖ * ‖A₁‖ * ‖B‖
  let L : ℝ := ‖S₁‖ * ‖B‖ ^ 2
  have hK : 0 ≤ K := by positivity
  have hL : 0 ≤ L := by positivity
  let γ : ℝ := (2 / c₂) * (2 * K ^ 2 / c₁ + L + 1)
  have hγ : 0 < γ := by positivity
  refine ⟨γ, hγ, fun u ↦ ?_⟩
  simp only [prodWeightedBilinearForm_apply, upperBlockTriangularOp_apply]
  have hexp :
      S₁ (A₁ u.1 + B u.2) (A₁ u.1 + B u.2) - S₁ u.1 u.1 =
        (S₁ (A₁ u.1) (A₁ u.1) - S₁ u.1 u.1) + 2 * S₁ (A₁ u.1) (B u.2) + S₁ (B u.2) (B u.2) := by
    have := clm_bilinear_quad_diff S₁ hsym₁ (A₁ u.1) (B u.2)
    linarith
  have hcross : -(c₁ / 2) * ‖u.1‖ ^ 2 - (2 * K ^ 2 / c₁) * ‖u.2‖ ^ 2 ≤ 2 * S₁ (A₁ u.1) (B u.2) := by
    have hb : |S₁ (A₁ u.1) (B u.2)| ≤ ‖S₁‖ * (‖A₁‖ * ‖u.1‖) * (‖B‖ * ‖u.2‖) := by
      calc |S₁ (A₁ u.1) (B u.2)| ≤ ‖S₁‖ * ‖A₁ u.1‖ * ‖B u.2‖ := S₁.le_opNorm₂ (A₁ u.1) (B u.2)
        _ ≤ ‖S₁‖ * (‖A₁‖ * ‖u.1‖) * (‖B‖ * ‖u.2‖) := by
          gcongr
          · exact A₁.le_opNorm u.1
          · exact B.le_opNorm u.2
    have hy := young_mul_le (a := K) (b := 1) (x := ‖u.1‖) (y := ‖u.2‖) (by positivity : 0 < c₁ / 2)
    have hcoeff : ((K * 1) ^ 2 / (c₁ / 2)) * ‖u.2‖ ^ 2 = (2 * K ^ 2 / c₁) * ‖u.2‖ ^ 2 := by
      field_simp [hc₁.ne']
    have h2 := neg_le_of_abs_le hb
    have heq : 2 * (‖S₁‖ * (‖A₁‖ * ‖u.1‖) * (‖B‖ * ‖u.2‖)) = 2 * K * 1 * ‖u.1‖ * ‖u.2‖ := by
      simp only [K]; ring
    linarith
  have hdiag : -L * ‖u.2‖ ^ 2 ≤ S₁ (B u.2) (B u.2) := by
    have hb : |S₁ (B u.2) (B u.2)| ≤ ‖S₁‖ * (‖B‖ * ‖u.2‖) * (‖B‖ * ‖u.2‖) := by
      calc |S₁ (B u.2) (B u.2)| ≤ ‖S₁‖ * ‖B u.2‖ * ‖B u.2‖ := S₁.le_opNorm₂ (B u.2) (B u.2)
        _ ≤ ‖S₁‖ * (‖B‖ * ‖u.2‖) * (‖B‖ * ‖u.2‖) := by gcongr <;> exact B.le_opNorm u.2
    have h2 := neg_le_of_abs_le hb
    have heq : ‖S₁‖ * (‖B‖ * ‖u.2‖) * (‖B‖ * ‖u.2‖) = L * ‖u.2‖ ^ 2 := by simp only [L]; ring
    linarith
  have h2_mul : γ * (c₂ * ‖u.2‖ ^ 2) ≤ γ * (S₂ (A₂ u.2) (A₂ u.2) - S₂ u.2 u.2) :=
    mul_le_mul_of_nonneg_left (h₂ u.2) hγ.le
  have hγ_bal : (2 * K ^ 2 / c₁ + L) * ‖u.2‖ ^ 2 ≤ (c₂ / 2) * γ * ‖u.2‖ ^ 2 := by
    have hcoeff : 2 * K ^ 2 / c₁ + L ≤ (c₂ / 2) * γ := by
      have heq : (c₂ / 2) * γ = 2 * K ^ 2 / c₁ + L + 1 := by simp only [γ]; field_simp
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖u.2‖)
  have h1_u := h₁ u.1
  linarith

private lemma twoTimescale_combine {c₁ c₂ ε n₁ n₂ q₁ d₁ c₁s q₂ d₂ c₂s a₁ a₂ b₁ b₂ b₃ b₄ : ℝ}
    (h1 : (3 / 4) * c₁ * ε * n₁ ≤ q₁)
    (h1c : -(c₁ / 8) * ε * n₁ - a₁ * n₂ ≤ d₁)
    (h1q : -a₂ * n₂ ≤ c₁s)
    (h2 : c₂ * n₂ ≤ q₂)
    (h2c : -b₁ * n₁ - (c₂ / 4 + b₂) * n₂ ≤ d₂)
    (h2q : -b₃ * n₁ - b₄ * n₂ ≤ c₂s)
    (ha : (a₁ + a₂ + b₂ + b₄) * n₂ ≤ (c₂ / 4) * n₂)
    (hb : (b₁ + b₃) * n₁ ≤ (c₁ / 8) * ε * n₁) :
    (c₁ / 2) * ε * n₁ + (c₂ / 2) * n₂ ≤ d₁ + q₁ + d₂ + q₂ + c₁s + c₂s := by
  linarith

private lemma twoTimescale_s1_cross_bound {M₁ B₁ K c₁ ε n₁ n₂ s : ℝ}
    (hc₁ : 0 < c₁) (hε : 0 ≤ ε) (hb : |s| ≤ M₁ * (B₁ * n₁) * (K * ε * n₂)) :
    -(c₁ / 8) * ε * n₁ ^ 2 - ((4 * M₁ * B₁ * K) ^ 2 / c₁ * ε) * n₂ ^ 2 ≤ 2 * s := by
  have hy := young_mul_le (a := M₁ * B₁ * K) (b := 1) (x := n₁) (y := n₂)
    (by positivity : 0 < c₁ / 8)
  have hcoeff : (M₁ * B₁ * K * 1) ^ 2 / (c₁ / 8) ≤ (4 * M₁ * B₁ * K) ^ 2 / c₁ := by
    rw [mul_one, div_le_div_iff₀ (by positivity) hc₁]
    have hpos : 0 ≤ (M₁ * B₁ * K) ^ 2 * c₁ := by positivity
    linarith
  have hcoeff' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg n₂)) hε
  have h2 := neg_le_of_abs_le hb
  have hmul := mul_le_mul_of_nonneg_left hy hε
  have hrew :
      ε * (2 * (M₁ * B₁ * K) * 1 * n₁ * n₂) = 2 * (M₁ * (B₁ * n₁) * (K * ε * n₂)) := by ring
  have hrew2 :
      ε * (c₁ / 8 * n₁ ^ 2 + (M₁ * B₁ * K * 1) ^ 2 / (c₁ / 8) * n₂ ^ 2) =
        (c₁ / 8) * ε * n₁ ^ 2 + ε * ((M₁ * B₁ * K * 1) ^ 2 / (c₁ / 8) * n₂ ^ 2) := by ring
  have hrew3 :
      ε * ((4 * M₁ * B₁ * K) ^ 2 / c₁ * n₂ ^ 2) = ((4 * M₁ * B₁ * K) ^ 2 / c₁ * ε) * n₂ ^ 2 := by
    ring
  linarith

private lemma twoTimescale_s1_quad_bound {M₁ K ε n₂ s : ℝ}
    (hM₁ : 0 ≤ M₁) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hb : |s| ≤ M₁ * (K * ε * n₂) * (K * ε * n₂)) :
    -(M₁ * K ^ 2 * ε) * n₂ ^ 2 ≤ s := by
  have h2 := neg_le_of_abs_le hb
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hmono : M₁ * K ^ 2 * ε ^ 2 * n₂ ^ 2 ≤ M₁ * K ^ 2 * ε * n₂ ^ 2 := by gcongr
  linarith [show M₁ * (K * ε * n₂) * (K * ε * n₂) = M₁ * K ^ 2 * ε ^ 2 * n₂ ^ 2 by ring]

private lemma twoTimescale_s2_cross_bound {M₂ B₂ K c₂ ε n₁ n₂ s : ℝ}
    (hc₂ : 0 < c₂) (hb : |s| ≤ M₂ * (B₂ * n₂) * (K * ε * (n₁ + n₂))) :
    -((2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) * ε ^ 2) * n₁ ^ 2 -
        (c₂ / 4 + 2 * M₂ * B₂ * K * ε) * n₂ ^ 2 ≤ 2 * s := by
  have hy := young_mul_le (a := M₂ * B₂ * K * ε) (b := 1) (x := n₂) (y := n₁)
    (by positivity : 0 < c₂ / 4)
  have hcoeff :
      (M₂ * B₂ * K * ε * 1) ^ 2 / (c₂ / 4) ≤ ((2 * M₂ * K * B₂) ^ 2 / (c₂ / 2)) * ε ^ 2 := by
    rw [mul_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 ≤ M₂ ^ 2 * B₂ ^ 2 * K ^ 2 * ε ^ 2 * c₂ := by positivity
    linarith [show (M₂ * B₂ * K * ε) ^ 2 * (c₂ / 2) =
        M₂ ^ 2 * B₂ ^ 2 * K ^ 2 * ε ^ 2 * c₂ * (1 / 2) by ring,
      show ((2 * M₂ * K * B₂) ^ 2 * ε ^ 2) * (c₂ / 4) =
        M₂ ^ 2 * B₂ ^ 2 * K ^ 2 * ε ^ 2 * c₂ by ring]
  have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg n₁)
  have h2 := neg_le_of_abs_le hb
  have hexp :
      2 * (M₂ * (B₂ * n₂) * (K * ε * (n₁ + n₂))) =
        2 * (M₂ * B₂ * K * ε) * 1 * n₂ * n₁ + 2 * M₂ * B₂ * K * ε * n₂ ^ 2 := by ring
  linarith

private lemma twoTimescale_s2_quad_bound {M₂ K ε n₁ n₂ s : ℝ}
    (hM₂ : 0 ≤ M₂) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hb : |s| ≤ M₂ * (K * ε * (n₁ + n₂)) * (K * ε * (n₁ + n₂))) :
    -(2 * M₂ * K ^ 2 * ε ^ 2) * n₁ ^ 2 - (2 * M₂ * K ^ 2 * ε) * n₂ ^ 2 ≤ s := by
  have h2 := neg_le_of_abs_le hb
  have hsum_sq : (n₁ + n₂) ^ 2 ≤ 2 * n₁ ^ 2 + 2 * n₂ ^ 2 := by
    nlinarith [sq_nonneg (n₁ - n₂)]
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have h1 :
      M₂ * K ^ 2 * ε ^ 2 * (n₁ + n₂) ^ 2 ≤
        M₂ * K ^ 2 * ε ^ 2 * (2 * n₁ ^ 2 + 2 * n₂ ^ 2) := by
    gcongr
  have h2' : 2 * M₂ * K ^ 2 * ε ^ 2 * n₂ ^ 2 ≤ 2 * M₂ * K ^ 2 * ε * n₂ ^ 2 := by
    gcongr
  linarith [show M₂ * (K * ε * (n₁ + n₂)) * (K * ε * (n₁ + n₂)) =
    M₂ * K ^ 2 * ε ^ 2 * (n₁ + n₂) ^ 2 by ring]

/-- **Two-timescale slow-fast perturbed return-map coercivity**: if $2 S_1(u_1, J_1 u_1) \ge
c_1 \|u_1\|^2$ ($c_1 > 0$) and $S_2(A_2 u_2, A_2 u_2) - S_2(u_2, u_2) \ge c_2 \|u_2\|^2$
($c_2 > 0$), and $R_{11}(\varepsilon) = o(\varepsilon)$ while
$R_{12}(\varepsilon), R_{21}(\varepsilon), R_{22}(\varepsilon) = O(\varepsilon)$ as
$\varepsilon \to 0^+$, then the unweighted sum $S((u_1, u_2), (v_1, v_2)) = S_1(u_1, v_1) +
S_2(u_2, v_2)$ satisfies
$S(A_\varepsilon u, A_\varepsilon u) - S(u, u) \ge \frac{c_1}{2}\varepsilon \|u_1\|^2 +
\frac{c_2}{2}\|u_2\|^2$ for all sufficiently small $\varepsilon > 0$. -/
theorem twoTimescaleLyapunov_increment {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {S₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℝ} {S₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ}
    (hsym₁ : ∀ u v, S₁ u v = S₁ v u) (hsym₂ : ∀ u v, S₂ u v = S₂ v u)
    {J₁ : E₁ →L[ℝ] E₁} {A₂ : E₂ →L[ℝ] E₂} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∀ u₁, c₁ * ‖u₁‖ ^ 2 ≤ 2 * S₁ u₁ (J₁ u₁))
    (h₂ : ∀ u₂, c₂ * ‖u₂‖ ^ 2 ≤ S₂ (A₂ u₂) (A₂ u₂) - S₂ u₂ u₂)
    {R₁₁ : ℝ → E₁ →L[ℝ] E₁} {R₁₂ : ℝ → E₂ →L[ℝ] E₁}
    {R₂₁ : ℝ → E₁ →L[ℝ] E₂} {R₂₂ : ℝ → E₂ →L[ℝ] E₂}
    (hR₁₁ : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) R₁₁ (fun ε : ℝ ↦ ε))
    (hR₁₂ : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) R₁₂ (fun ε : ℝ ↦ ε))
    (hR₂₁ : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) R₂₁ (fun ε : ℝ ↦ ε))
    (hR₂₂ : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) R₂₂ (fun ε : ℝ ↦ ε)) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ u : E₁ × E₂,
      (c₁ / 2) * ε * ‖u.1‖ ^ 2 + (c₂ / 2) * ‖u.2‖ ^ 2 ≤
        prodWeightedBilinearForm S₁ S₂ 1
            ((ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε) u.1 + R₁₂ ε u.2,
              R₂₁ ε u.1 + (A₂ + R₂₂ ε) u.2)
            ((ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε) u.1 + R₁₂ ε u.2,
              R₂₁ ε u.1 + (A₂ + R₂₂ ε) u.2) -
          prodWeightedBilinearForm S₁ S₂ 1 u u := by
  have h1_ev := coercive_perturb_id_add_smul_of_lt_one hsym₁ hc₁ (by norm_num : (3 / 4 : ℝ) < 1)
    h₁ hR₁₁
  have hR₁₁_o : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ‖R₁₁ ε‖ ≤ 1 * ‖ε‖ :=
    hR₁₁.bound zero_lt_one
  rcases hR₁₂.bound with ⟨C₁₂, hC₁₂⟩
  rcases hR₂₁.bound with ⟨C₂₁, hC₂₁⟩
  rcases hR₂₂.bound with ⟨C₂₂, hC₂₂⟩
  let K : ℝ := max (max |C₁₂| |C₂₁|) |C₂₂| + 1
  have hK : 0 < K := by positivity
  let M₁ : ℝ := ‖S₁‖ + 1
  let M₂ : ℝ := ‖S₂‖ + 1
  let B₁ : ℝ := ‖J₁‖ + 2
  let B₂ : ℝ := ‖A₂‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hε_pos : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < ε := eventually_mem_nhdsWithin
  have hlim : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hε_one : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε < (1 : ℝ) :=
    hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  let D₁ : ℝ :=
    (4 * M₁ * B₁ * K) ^ 2 / c₁ + M₁ * K ^ 2 + 2 * M₂ * B₂ * K + 2 * M₂ * K ^ 2 + 1
  let D₂ : ℝ := (2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) + 2 * M₂ * K ^ 2 + 1
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have hε_D₁ : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε < (c₂ / 4) / D₁ :=
    hlim.eventually (gt_mem_nhds (div_pos (by positivity) hD₁))
  have hε_D₂ : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε < (c₁ / 8) / D₂ :=
    hlim.eventually (gt_mem_nhds (div_pos (by positivity) hD₂))
  filter_upwards [h1_ev, hR₁₁_o, hC₁₂, hC₂₁, hC₂₂, hε_pos, hε_one, hε_D₁, hε_D₂] with
    ε h1ε h11 h12 h21 h22 hε0 hε1 hεD₁ hεD₂ u
  rw [Real.norm_eq_abs, abs_of_pos hε0] at h11 h12 h21 h22
  have hR₁₂_le : ‖R₁₂ ε‖ ≤ K * ε := by
    have : C₁₂ ≤ K := le_trans (le_abs_self _)
      (le_add_of_le_of_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)) zero_le_one)
    nlinarith
  have hR₂₁_le : ‖R₂₁ ε‖ ≤ K * ε := by
    have : C₂₁ ≤ K := le_trans (le_abs_self _)
      (le_add_of_le_of_nonneg (le_trans (le_max_right _ _) (le_max_left _ _)) zero_le_one)
    nlinarith
  have hR₂₂_le : ‖R₂₂ ε‖ ≤ K * ε := by
    have : C₂₂ ≤ K := le_trans (le_abs_self _)
      (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one)
    nlinarith
  have hw₁_norm_pre : ‖(ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε) u.1‖ ≤ B₁ * ‖u.1‖ := by
    have hop : ‖ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε‖ ≤ B₁ := by
      calc ‖ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε‖
          ≤ ‖ContinuousLinearMap.id ℝ E₁ + ε • J₁‖ + ‖R₁₁ ε‖ := norm_add_le _ _
        _ ≤ ‖ContinuousLinearMap.id ℝ E₁‖ + ‖ε • J₁‖ + ‖R₁₁ ε‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ 1 + ε * ‖J₁‖ + 1 * ε := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        _ ≤ B₁ := by simp only [B₁]; nlinarith [norm_nonneg J₁]
    calc ‖(ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε) u.1‖
        ≤ ‖ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε‖ * ‖u.1‖ :=
          (ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε).le_opNorm u.1
      _ ≤ B₁ * ‖u.1‖ := by gcongr
  have hw₂_norm_pre : ‖A₂ u.2‖ ≤ B₂ * ‖u.2‖ := by
    calc ‖A₂ u.2‖ ≤ ‖A₂‖ * ‖u.2‖ := A₂.le_opNorm u.2
      _ ≤ B₂ * ‖u.2‖ := by gcongr; simp [B₂]
  have hd₂_norm_pre : ‖R₂₁ ε u.1 + R₂₂ ε u.2‖ ≤ K * ε * (‖u.1‖ + ‖u.2‖) := by
    calc ‖R₂₁ ε u.1 + R₂₂ ε u.2‖ ≤ ‖R₂₁ ε u.1‖ + ‖R₂₂ ε u.2‖ := norm_add_le _ _
      _ ≤ ‖R₂₁ ε‖ * ‖u.1‖ + ‖R₂₂ ε‖ * ‖u.2‖ := by
        gcongr
        · exact (R₂₁ ε).le_opNorm u.1
        · exact (R₂₂ ε).le_opNorm u.2
      _ ≤ K * ε * ‖u.1‖ + K * ε * ‖u.2‖ := by gcongr
      _ = K * ε * (‖u.1‖ + ‖u.2‖) := by ring
  have h1_u := h1ε u.1
  have h2_u := h₂ u.2
  have h2_eq : R₂₁ ε u.1 + (A₂ + R₂₂ ε) u.2 = A₂ u.2 + (R₂₁ ε u.1 + R₂₂ ε u.2) := by
    simp only [add_apply]
    abel
  simp only [prodWeightedBilinearForm_apply, one_mul]
  rw [h2_eq]
  generalize (ContinuousLinearMap.id ℝ E₁ + ε • J₁ + R₁₁ ε) u.1 = w₁
    at hw₁_norm_pre h1_u ⊢
  generalize A₂ u.2 = w₂ at hw₂_norm_pre h2_u ⊢
  generalize R₂₁ ε u.1 + R₂₂ ε u.2 = d₂ at hd₂_norm_pre ⊢
  have hsplit :
      (S₁ (w₁ + R₁₂ ε u.2) (w₁ + R₁₂ ε u.2) + S₂ (w₂ + d₂) (w₂ + d₂)) -
          (S₁ u.1 u.1 + S₂ u.2 u.2) =
        (S₁ (w₁ + R₁₂ ε u.2) (w₁ + R₁₂ ε u.2) - S₁ w₁ w₁) + (S₁ w₁ w₁ - S₁ u.1 u.1) +
          (S₂ (w₂ + d₂) (w₂ + d₂) - S₂ w₂ w₂) + (S₂ w₂ w₂ - S₂ u.2 u.2) := by
    ring
  rw [hsplit,
    clm_bilinear_quad_diff S₁ hsym₁ w₁ (R₁₂ ε u.2),
    clm_bilinear_quad_diff S₂ hsym₂ w₂ d₂]
  have hb1c : |S₁ w₁ (R₁₂ ε u.2)| ≤ M₁ * (B₁ * ‖u.1‖) * (K * ε * ‖u.2‖) := by
    calc |S₁ w₁ (R₁₂ ε u.2)| ≤ ‖S₁‖ * ‖w₁‖ * ‖R₁₂ ε u.2‖ := S₁.le_opNorm₂ w₁ (R₁₂ ε u.2)
      _ ≤ M₁ * (B₁ * ‖u.1‖) * (‖R₁₂ ε‖ * ‖u.2‖) := by
        gcongr
        · linarith [norm_nonneg S₁]
        · exact (R₁₂ ε).le_opNorm u.2
      _ ≤ M₁ * (B₁ * ‖u.1‖) * (K * ε * ‖u.2‖) := by gcongr
  have hS₁_cross := twoTimescale_s1_cross_bound hc₁ hε0.le hb1c
  have hb1q : |S₁ (R₁₂ ε u.2) (R₁₂ ε u.2)| ≤ M₁ * (K * ε * ‖u.2‖) * (K * ε * ‖u.2‖) := by
    calc |S₁ (R₁₂ ε u.2) (R₁₂ ε u.2)| ≤ ‖S₁‖ * ‖R₁₂ ε u.2‖ * ‖R₁₂ ε u.2‖ :=
          S₁.le_opNorm₂ (R₁₂ ε u.2) (R₁₂ ε u.2)
      _ ≤ M₁ * (‖R₁₂ ε‖ * ‖u.2‖) * (‖R₁₂ ε‖ * ‖u.2‖) := by
        gcongr
        · linarith [norm_nonneg S₁]
        · exact (R₁₂ ε).le_opNorm u.2
        · exact (R₁₂ ε).le_opNorm u.2
      _ ≤ M₁ * (K * ε * ‖u.2‖) * (K * ε * ‖u.2‖) := by gcongr
  have hS₁_quad := twoTimescale_s1_quad_bound hM₁.le hε0.le hε1 hb1q
  have hb2c : |S₂ w₂ d₂| ≤ M₂ * (B₂ * ‖u.2‖) * (K * ε * (‖u.1‖ + ‖u.2‖)) := by
    calc |S₂ w₂ d₂| ≤ ‖S₂‖ * ‖w₂‖ * ‖d₂‖ := S₂.le_opNorm₂ w₂ d₂
      _ ≤ M₂ * (B₂ * ‖u.2‖) * (K * ε * (‖u.1‖ + ‖u.2‖)) := by
        gcongr
        linarith [norm_nonneg S₂]
  have hS₂_cross := twoTimescale_s2_cross_bound hc₂ hb2c
  have hb2q : |S₂ d₂ d₂| ≤ M₂ * (K * ε * (‖u.1‖ + ‖u.2‖)) * (K * ε * (‖u.1‖ + ‖u.2‖)) := by
    calc |S₂ d₂ d₂| ≤ ‖S₂‖ * ‖d₂‖ * ‖d₂‖ := S₂.le_opNorm₂ d₂ d₂
      _ ≤ M₂ * (K * ε * (‖u.1‖ + ‖u.2‖)) * (K * ε * (‖u.1‖ + ‖u.2‖)) := by
        gcongr
        linarith [norm_nonneg S₂]
  have hS₂_quad := twoTimescale_s2_quad_bound hM₂.le hε0.le hε1 hb2q
  have hD₁_bound : D₁ * ε ≤ c₂ / 4 := by
    have := (lt_div_iff₀ hD₁).mp hεD₁
    linarith
  have hD₂_bound : D₂ * ε ≤ c₁ / 8 := by
    have := (lt_div_iff₀ hD₂).mp hεD₂
    linarith
  have hu2_absorb :
      (((4 * M₁ * B₁ * K) ^ 2 / c₁ * ε + M₁ * K ^ 2 * ε +
          2 * M₂ * B₂ * K * ε + 2 * M₂ * K ^ 2 * ε)) * ‖u.2‖ ^ 2 ≤
        (c₂ / 4) * ‖u.2‖ ^ 2 := by
    have hle :
        (4 * M₁ * B₁ * K) ^ 2 / c₁ * ε + M₁ * K ^ 2 * ε +
            2 * M₂ * B₂ * K * ε + 2 * M₂ * K ^ 2 * ε ≤
          D₁ * ε := by
      have hsub :
          (4 * M₁ * B₁ * K) ^ 2 / c₁ + M₁ * K ^ 2 + 2 * M₂ * B₂ * K + 2 * M₂ * K ^ 2 ≤ D₁ := by
        simp only [D₁]
        linarith
      calc (4 * M₁ * B₁ * K) ^ 2 / c₁ * ε + M₁ * K ^ 2 * ε +
              2 * M₂ * B₂ * K * ε + 2 * M₂ * K ^ 2 * ε
          = ((4 * M₁ * B₁ * K) ^ 2 / c₁ + M₁ * K ^ 2 + 2 * M₂ * B₂ * K + 2 * M₂ * K ^ 2) * ε := by
              ring
        _ ≤ D₁ * ε := mul_le_mul_of_nonneg_right hsub hε0.le
    exact mul_le_mul_of_nonneg_right (hle.trans hD₁_bound) (sq_nonneg ‖u.2‖)
  have hu1_absorb :
      (((2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) * ε ^ 2 + 2 * M₂ * K ^ 2 * ε ^ 2)) * ‖u.1‖ ^ 2 ≤
        (c₁ / 8) * ε * ‖u.1‖ ^ 2 := by
    have hle :
        (2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) * ε ^ 2 + 2 * M₂ * K ^ 2 * ε ^ 2 ≤ D₂ * ε * ε := by
      have hsub : (2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) + 2 * M₂ * K ^ 2 ≤ D₂ := by
        simp only [D₂]
        linarith
      calc (2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) * ε ^ 2 + 2 * M₂ * K ^ 2 * ε ^ 2
          = ((2 * M₂ * K * B₂) ^ 2 / (c₂ / 2) + 2 * M₂ * K ^ 2) * (ε * ε) := by ring
        _ ≤ D₂ * (ε * ε) := mul_le_mul_of_nonneg_right hsub (mul_nonneg hε0.le hε0.le)
        _ = D₂ * ε * ε := by ring
    have hε_bound : D₂ * ε * ε ≤ (c₁ / 8) * ε := mul_le_mul_of_nonneg_right hD₂_bound hε0.le
    exact mul_le_mul_of_nonneg_right (hle.trans hε_bound) (sq_nonneg ‖u.1‖)
  exact (twoTimescale_combine h1_u hS₁_cross hS₁_quad h2_u hS₂_cross hS₂_quad
    hu2_absorb hu1_absorb).trans_eq (by ring)

end HyperbolicBlocks

end PaperLib.Dynamics
