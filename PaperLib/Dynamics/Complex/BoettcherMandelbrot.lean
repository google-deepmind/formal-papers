module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.Boettcher
public import PaperLib.Dynamics.Complex.GreenFunction
public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.Complex.PolynomialLemniscate
public import PaperLib.Dynamics.Complex.ParabolicMandelbrot
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

import PaperLib.Dynamics.Complex.DouadyHubbardMap
import PaperLib.NumericalAnalysis.Approximation.Joukowsky
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.FilledHull

/-!
# Böttcher Coordinates at Infinity, Dichotomy, and Mandelbrot Connectivity

This module bridges local Böttcher uniformization at infinity for monic polynomials of degree
$d \ge 2$, the dynamical Green's function pole asymptotics, the unicritical and quadratic
connected-versus-Cantor filled Julia set dichotomy, Mandelbrot cohesion and complement
path-connectivity, the Douady–Hubbard Mandelbrot connectivity theorem
(`Complex.douadyHubbard_mandelbrot_isConnected`), and concrete witnesses and sharpness
counterexamples, all proved unconditionally under standard Lean axioms.

## Main definitions

- `Complex.polyInfinityConjugate`: conjugation $w \mapsto P(w^{-1})^{-1}$ at $0$.
- `Complex.boettcherCoordPolynomialInfinity`: canonical normalized Böttcher coordinate at infinity.

## Main results

- `Complex.hasSuperattractingDegree_polyInfinityConjugate`,
  `Complex.boettcher_coord_polynomial_infinity_exists`,
  `Complex.eventually_dynamicalGreen_eq_boettcherCoordPolynomialInfinity`,
  `Complex.tendsto_dynamicalGreen_sub_dynamicalGreen_X_pow_boettcherCoord`: superattracting local
  degree $d$ at $\infty$, normalized Böttcher coordinate with univalent simply connected local
  inverse disc, and exact near-infinity agreement with `Polynomial.dynamicalGreen` and
  `(X ^ d : ℂ[X]).dynamicalGreen`.
- `Complex.boettcher_filledJuliaSet_connected_of_bounded_crit`,
  `Complex.boettcher_filledJuliaSet_cantor_of_escaping_crit`,
  `Complex.boettcher_filledJuliaSet_connected_dichotomy`,
  `Complex.quadratic_filledJuliaSet_connected_dichotomy`: unicritical and quadratic connected vs.
  Cantor filled Julia set dichotomy.
- `Complex.isConnected_compl_mandelbrotSet`, `Complex.quadratic_mandelbrot_connected_summary`:
  Mandelbrot compactness, polynomial convexity, complement path connectivity, conjugation symmetry,
  real slice $[-2, 1/4]$, hyperbolic components, and frontier points.
- `Complex.douadyHubbard_mandelbrot_isConnected`: Douady–Hubbard theorem that
  `Complex.mandelbrotSet` is connected, proved under standard Lean axioms via
  `PaperLib.Dynamics.Complex.isConnected_mandelbrotSet`.
- `Complex.isConnected_mandelbrotSet_props`: connectedness, compactness, polynomial convexity,
  complement path connectivity, frontier witnesses, and component containment consequences for
  `Complex.mandelbrotSet`.
- `Complex.juliaSet_quadraticMap_zero`, `Complex.filledJuliaSet_quadraticPoly_neg_two`,
  `Complex.juliaSet_quadraticMap_neg_two`, `Complex.boettcher_infinity_witness_X_pow_vs_perturbed`,
  `Complex.unicritical_dichotomy_witnesses_and_sharpness`,
  `Complex.boettcher_mandelbrot_witnesses`: base cases (including $J(Q_0) = S^1$ and
  $K(Q_{-2}) = J(Q_{-2}) = [-2, 2]$ via Joukowsky semiconjugacy) and hypothesis-sharpness
  counterexamples.

## References

- A. Douady and J. H. Hubbard, *Itération des polynômes quadratiques complexes*,
  C. R. Acad. Sci. Paris Sér. I Math. **294** (1982), no. 3, 123–126.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer-Verlag, New York,
  1993, Chapter VIII, §1. ISBN 978-0-387-97942-7.
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies,
  vol. 160, Princeton University Press, Princeton, NJ, 2006, §§9, 18. ISBN 978-0-691-12488-9.
* Nicolae Mihalache, Francois Vigneron, *Factorization of the quadratic Misiurewicz-Thurston
  polynomials*, arXiv:2506.17662 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Polynomial Set
open scoped ComplexConjugate Polynomial Topology

namespace Complex

/-! ### Böttcher Coordinates at Infinity and Dynamical Green Compatibility -/

section BoettcherAtInfinity

/-- Conjugated polynomial map $w \mapsto P(w^{-1})^{-1}$ at infinity, extended by $0$ at $w = 0$.
-/
noncomputable def polyInfinityConjugate (P : ℂ[X]) (w : ℂ) : ℂ :=
  if w = 0 then 0 else (P.eval w⁻¹)⁻¹

/-- Definitional unfolding of `Complex.polyInfinityConjugate`. -/
theorem polyInfinityConjugate_def (P : ℂ[X]) (w : ℂ) :
    polyInfinityConjugate P w = if w = 0 then 0 else (P.eval w⁻¹)⁻¹ := by rfl

/-- Evaluation formula for `Complex.polyInfinityConjugate`. -/
@[simp, grind =] theorem polyInfinityConjugate_apply (P : ℂ[X]) (w : ℂ) :
    polyInfinityConjugate P w = if w = 0 then 0 else (P.eval w⁻¹)⁻¹ := by rfl

/-- At $w = 0$ (representing $\infty$), `Complex.polyInfinityConjugate P` fixes $0$. -/
theorem polyInfinityConjugate_zero (P : ℂ[X]) : polyInfinityConjugate P 0 = 0 := by simp

/-- Away from $w = 0$, `Complex.polyInfinityConjugate P w` equals $(P(w^{-1}))^{-1}$. -/
theorem polyInfinityConjugate_of_ne_zero (P : ℂ[X]) {w : ℂ} (hw : w ≠ 0) :
    polyInfinityConjugate P w = (P.eval w⁻¹)⁻¹ := by simp [hw]

/-- For a pure monomial $X^d$ ($1 \le d$), conjugation at $\infty$ gives $w \mapsto w^d$. -/
theorem polyInfinityConjugate_X_pow {d : ℕ} (hd : 1 ≤ d) (w : ℂ) :
    polyInfinityConjugate (X ^ d : ℂ[X]) w = w ^ d := by
  by_cases hw : w = 0
  · subst hw; simp [zero_pow (by omega : d ≠ 0)]
  · rw [polyInfinityConjugate_of_ne_zero _ hw, eval_pow, eval_X, inv_pow, inv_inv]

private lemma exists_cofactor_polyInfinityConjugate {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧
      (fun w ↦ polyInfinityConjugate P w - 0) =ᶠ[𝓝 0] fun w ↦ (w - 0) ^ P.natDegree * g w := by
  let d : ℕ := P.natDegree
  let Q : ℂ[X] := ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ (d - k)
  have hQ_eval : ∀ w : ℂ, Q.eval w = ∑ k ∈ Finset.range (d + 1), P.coeff k * w ^ (d - k) := by
    intro w
    rw [← Polynomial.coe_evalRingHom]
    simp only [Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, eval_C, eval_X]
  have hQ0 : Q.eval 0 = 1 := by
    rw [hQ_eval, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hzero : ∑ k ∈ Finset.range d, P.coeff k * (0 : ℂ) ^ (d - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hlt : k < d := Finset.mem_range.mp hk
        rw [zero_pow (by omega), mul_zero]
    rw [hzero, zero_add]
    simpa [d] using hmon.leadingCoeff
  let g : ℂ → ℂ := fun w ↦ (Q.eval w)⁻¹
  have hg_an : AnalyticAt ℂ g 0 :=
    (Q.differentiable.analyticAt 0).inv (by rw [hQ0]; exact one_ne_zero)
  have hg0 : g 0 = 1 := by simp [g, hQ0]
  have hQ_ne : ∀ᶠ w in 𝓝 (0 : ℂ), Q.eval w ≠ 0 :=
    Q.continuous.continuousAt.eventually_ne (by rw [hQ0]; exact one_ne_zero)
  refine ⟨g, hg_an, hg0, hQ_ne.mono fun w hwQ ↦ ?_⟩
  simp only [sub_zero]
  by_cases hw : w = 0
  · subst hw; rw [polyInfinityConjugate_zero, zero_pow (by omega : d ≠ 0), zero_mul]
  · have hP_eq : P.eval w⁻¹ = (w ^ d)⁻¹ * Q.eval w := by
      rw [eval_eq_sum_range, hQ_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        P.coeff k * (w⁻¹) ^ k
            = P.coeff k * ((w ^ (d - k) * (w⁻¹) ^ (d - k)) * (w⁻¹) ^ k) := by
              rw [← mul_pow, mul_inv_cancel₀ hw, one_pow, one_mul]
        _ = (w ^ d)⁻¹ * (P.coeff k * w ^ (d - k)) := by
              rw [mul_assoc (w ^ (d - k)), ← pow_add, Nat.sub_add_cancel hkd, inv_pow]
              ring
    rw [polyInfinityConjugate_of_ne_zero P hw, hP_eq, mul_inv, inv_inv]

/-- For a monic complex polynomial $P$ of degree $d \ge 2$, the conjugate map
$w \mapsto P(w^{-1})^{-1}$ has superattracting local degree $d$ at $0$. -/
theorem hasSuperattractingDegree_polyInfinityConjugate {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) :
    Dynamics.HasSuperattractingDegree (polyInfinityConjugate P) 0 P.natDegree := by
  obtain ⟨g, hg_an, hg1, hfg⟩ := exists_cofactor_polyInfinityConjugate hd hmon
  exact Dynamics.hasSuperattractingDegree_iff_exists_eventuallyEq_pow_mul.mpr
    ⟨hd, g, hg_an, hg1 ▸ one_ne_zero, hfg⟩

private lemma dynamicalGreen_eq_at_large_norm {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    {φ φ₀ : ℂ → ℂ} {r : ℝ}
    (hmaps : MapsTo (polyInfinityConjugate P) (Metric.ball 0 r) (Metric.ball 0 r))
    (hφ₀_conj : ∀ w ∈ Metric.ball 0 r, φ₀ (polyInfinityConjugate P w) = φ₀ w ^ P.natDegree)
    (hφ₀_lim : Tendsto (fun w : ℂ ↦ w⁻¹ * φ₀ w) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)))
    {ζ : ℂ} (hζ_norm : ‖ζ‖ = 1) {z : ℂ} (hz_esc : P.escapeRadius < ‖z‖)
    (hzinv_ballr : z⁻¹ ∈ Metric.ball 0 r) (hφz_eq : φ z⁻¹ = ζ * φ₀ z⁻¹)
    (hφz_lt : ‖φ z⁻¹‖ < 1) (hφz_ne : φ z⁻¹ ≠ 0) :
    P.dynamicalGreen z = -Real.log ‖φ z⁻¹‖ ∧
    P.dynamicalGreen z = (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹ := by
  have hφ₀_norm_eq : ‖φ₀ z⁻¹‖ = ‖φ z⁻¹‖ := by
    rw [hφz_eq, norm_mul, hζ_norm, one_mul]
  have hφ₀_ne : φ₀ z⁻¹ ≠ 0 := fun h0 ↦ hφz_ne (by rw [hφz_eq, h0, mul_zero])
  have hiter_ne : ∀ n : ℕ, P.eval^[n] z ≠ 0 := fun n ↦ by
    have hz_pos : 0 < ‖z‖ := P.escapeRadius_pos.trans hz_esc
    have hge : 2 ^ n * ‖z‖ ≤ ‖P.eval^[n] z‖ :=
      P.two_pow_mul_norm_le_norm_iterate_eval hd hz_esc.le n
    have hpos : 0 < ‖P.eval^[n] z‖ := lt_of_lt_of_le (by positivity) hge
    exact norm_ne_zero_iff.mp hpos.ne'
  have hiter_conj : ∀ n : ℕ, (P.eval^[n] z)⁻¹ = (polyInfinityConjugate P)^[n] z⁻¹ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        polyInfinityConjugate_of_ne_zero P (inv_ne_zero (hiter_ne n)), inv_inv]
  have hφ₀_iter : ∀ n : ℕ, φ₀ ((polyInfinityConjugate P)^[n] z⁻¹) =
      (φ₀ z⁻¹) ^ (P.natDegree ^ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hφ₀_conj _ (hmaps.iterate n hzinv_ballr), ih,
        ← pow_mul, pow_succ]
  have hwn_tend_0 : Tendsto (fun n : ℕ ↦ (P.eval^[n] z)⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ inv_ne_zero (hiter_ne n)⟩
    have hnorm_atTop : Tendsto (fun n : ℕ ↦ ‖P.eval^[n] z‖) atTop atTop :=
      (P.mem_escapingSet_iff_tendsto_norm_atTop hd).mp
        ((P.mem_escapingSet_iff_exists_escapeRadius_lt hd).mpr ⟨0, hz_esc⟩)
    exact tendsto_inv₀_cobounded.comp
      ((hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff.mpr fun R _ ↦
        ((Filter.tendsto_atTop.mp hnorm_atTop) (R + 1)).mono fun n hn ↦ by
          simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
          linarith)
  have hlog_ratio_tend : Tendsto (fun n : ℕ ↦
      Real.log ‖((P.eval^[n] z)⁻¹)⁻¹ * φ₀ ((P.eval^[n] z)⁻¹)‖) atTop (𝓝 0) := by
    have ht := (hφ₀_lim.comp hwn_tend_0).norm
    rw [norm_one] at ht
    have hclog := (Real.continuousAt_log one_ne_zero).tendsto.comp ht
    simpa only [Function.comp_def, Real.log_one] using hclog
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hd_inv_lt : (P.natDegree : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < P.natDegree))
  have hscale_tend : Tendsto (fun n : ℕ ↦ ((P.natDegree : ℝ)⁻¹) ^ n *
      Real.log ‖((P.eval^[n] z)⁻¹)⁻¹ * φ₀ ((P.eval^[n] z)⁻¹)‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd_inv_lt).mul hlog_ratio_tend
  have happrox_eq : ∀ n : ℕ, P.greenApprox n z = -Real.log ‖φ z⁻¹‖ +
      ((P.natDegree : ℝ)⁻¹) ^ n *
        Real.log ‖((P.eval^[n] z)⁻¹)⁻¹ * φ₀ ((P.eval^[n] z)⁻¹)‖ := fun n ↦ by
    have hge_one : 1 ≤ ‖P.eval^[n] z‖ := by
      have hz1 : 1 ≤ ‖z‖ := by linarith [P.two_lt_escapeRadius]
      exact (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hz1).trans
        (P.two_pow_mul_norm_le_norm_iterate_eval hd hz_esc.le n)
    have hwn_norm_pos : 0 < ‖(P.eval^[n] z)⁻¹‖ :=
      norm_pos_iff.mpr (inv_ne_zero (hiter_ne n))
    have hφ₀_pow_pos : 0 < ‖φ₀ ((P.eval^[n] z)⁻¹)‖ := by
      rw [hiter_conj n, hφ₀_iter n, norm_pow]
      exact pow_pos (norm_pos_iff.mpr hφ₀_ne) _
    have hratio_eq : Real.log ‖((P.eval^[n] z)⁻¹)⁻¹ * φ₀ ((P.eval^[n] z)⁻¹)‖ =
        Real.log ‖φ₀ ((P.eval^[n] z)⁻¹)‖ - Real.log ‖(P.eval^[n] z)⁻¹‖ := by
      rw [norm_mul, norm_inv, Real.log_mul (inv_ne_zero hwn_norm_pos.ne') hφ₀_pow_pos.ne',
        Real.log_inv]
      ring
    have hlog_φ₀ : Real.log ‖φ₀ ((P.eval^[n] z)⁻¹)‖ =
        (P.natDegree : ℝ) ^ n * Real.log ‖φ z⁻¹‖ := by
      rw [hiter_conj n, hφ₀_iter n, norm_pow, Real.log_pow, Nat.cast_pow, hφ₀_norm_eq]
    rw [P.greenApprox_def, max_eq_right hge_one, hratio_eq, hlog_φ₀, norm_inv, Real.log_inv]
    have hd_ne : ((P.natDegree : ℝ) ^ n) ≠ 0 := pow_ne_zero n hd_pos.ne'
    rw [mul_sub, ← mul_assoc, inv_pow, inv_mul_cancel₀ hd_ne, one_mul]
    ring
  have hgreen_tend : Tendsto (fun n : ℕ ↦ P.greenApprox n z) atTop (𝓝 (-Real.log ‖φ z⁻¹‖)) := by
    have ht := (tendsto_const_nhds (x := -Real.log ‖φ z⁻¹‖)).add hscale_tend
    rw [add_zero] at ht
    exact ht.congr fun n ↦ (happrox_eq n).symm
  have hgreen_eq : P.dynamicalGreen z = -Real.log ‖φ z⁻¹‖ :=
    P.dynamicalGreen_eq_of_tendsto hgreen_tend
  have hinv_norm_gt : 1 < ‖(φ z⁻¹)⁻¹‖ := by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hφz_ne)]
    exact hφz_lt
  refine ⟨hgreen_eq, hgreen_eq.trans ?_⟩
  symm
  rw [Polynomial.dynamicalGreen_X_pow hd, max_eq_right hinv_norm_gt.le, norm_inv, Real.log_inv]

private lemma eventually_dynamicalGreen_eq_of_isBoettcherCoord {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hmon : P.Monic) {φ : ℂ → ℂ}
    (hφ : Dynamics.IsBoettcherCoord (polyInfinityConjugate P) φ 0 P.natDegree) :
    (∀ᶠ z in Bornology.cobounded ℂ,
      P.dynamicalGreen z = -Real.log ‖φ z⁻¹‖ ∧
      P.dynamicalGreen z = (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹) ∧
    Tendsto (fun z : ℂ ↦
      P.dynamicalGreen z - (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  have hf := hasSuperattractingDegree_polyInfinityConjugate hd hmon
  obtain ⟨g, hg_an, hg1, hfg⟩ := exists_cofactor_polyInfinityConjugate hd hmon
  obtain ⟨r, φ₀, hr, _, _, hmaps, _, hφ₀_0, hφ₀_deriv, hφ₀_conj, hφ₀⟩ :=
    hf.exists_boettcher_ball_of_eq_one hg_an hg1 hfg
  obtain ⟨hζ_root, hφ_rel⟩ :=
    hφ₀.deriv_div_pow_eq_one_and_eventuallyEq hφ hf.analyticAt hf.isFixedPt
  let ζ : ℂ := deriv φ 0 / deriv φ₀ 0
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ (P.natDegree - 1) = 1 := by rw [← norm_pow, hζ_root, norm_one]
    have hpow_ne : P.natDegree - 1 ≠ 0 := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.not_lt (pow_lt_one₀ (norm_nonneg _) hlt hpow_ne)
    · exact h1.not_gt (one_lt_pow₀ hgt hpow_ne)
  have hφ_lim : Tendsto (fun w : ℂ ↦ w⁻¹ * φ w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv φ 0)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hφ.differentiableAt.hasDerivAt
    simpa [smul_eq_mul, hφ.map_eq_zero] using h
  have hφ₀_lim : Tendsto (fun w : ℂ ↦ w⁻¹ * φ₀ w) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hφ₀.differentiableAt.hasDerivAt
    simpa [smul_eq_mul, hφ₀_0, hφ₀_deriv] using h
  have hφ_ne_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), φ w ≠ 0 := by
    filter_upwards [(tendsto_order.mp hφ_lim.norm).1 (‖deriv φ 0‖ / 2)
      (half_lt_self (norm_pos_iff.mpr hφ.deriv_ne_zero))] with w hw
    intro h0
    rw [h0, mul_zero, norm_zero] at hw
    linarith [norm_pos_iff.mpr hφ.deriv_ne_zero]
  have hφ_lt_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ‖φ w‖ < 1 := by
    have ht : Tendsto (fun w : ℂ ↦ ‖φ w‖) (𝓝 0) (𝓝 0) := by
      simpa [hφ.map_eq_zero] using hφ.continuousAt.norm.tendsto
    exact (tendsto_order.mp ht).2 1 zero_lt_one
  obtain ⟨δ₁, hδ₁, hball_eq⟩ := Metric.mem_nhds_iff.mp (hφ_rel.and hφ_lt_ev)
  obtain ⟨δ₂, hδ₂, hball_ne⟩ := Metric.mem_nhdsWithin_iff.mp hφ_ne_ev
  let R₀ : ℝ := max P.escapeRadius (max δ₁⁻¹ (max δ₂⁻¹ r⁻¹))
  have hev : ∀ᶠ z in Bornology.cobounded ℂ,
      P.dynamicalGreen z = -Real.log ‖φ z⁻¹‖ ∧
      P.dynamicalGreen z = (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹ := by
    refine (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mpr
      ⟨R₀, trivial, fun z hz ↦ ?_⟩
    have hzR : R₀ < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hz_esc : P.escapeRadius < ‖z‖ := (le_max_left _ _).trans_lt hzR
    have hz_pos : 0 < ‖z‖ := P.escapeRadius_pos.trans hz_esc
    have hzinv_ne : z⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp hz_pos.ne')
    have hlt_inv {δ : ℝ} (hδ : 0 < δ) (hle : δ⁻¹ ≤ R₀) : z⁻¹ ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, inv_lt_iff_one_lt_mul₀ hz_pos,
        ← inv_lt_iff_one_lt_mul₀' hδ]
      exact hle.trans_lt hzR
    have hzinv_ball1 : z⁻¹ ∈ Metric.ball 0 δ₁ :=
      hlt_inv hδ₁ ((le_max_left _ _).trans (le_max_right _ _))
    have hzinv_ball2 : z⁻¹ ∈ Metric.ball 0 δ₂ :=
      hlt_inv hδ₂ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hzinv_ballr : z⁻¹ ∈ Metric.ball 0 r :=
      hlt_inv hr ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact dynamicalGreen_eq_at_large_norm hd hmaps hφ₀_conj hφ₀_lim hζ_norm hz_esc hzinv_ballr
      (hball_eq hzinv_ball1).1 (hball_eq hzinv_ball1).2 (hball_ne ⟨hzinv_ball2, hzinv_ne⟩)
  refine ⟨hev, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hev] with z hz
  rw [hz.2, sub_self]

/-- **Böttcher uniformization at infinity for monic polynomials**: every monic polynomial
$P \in \mathbb{C}[X]$ of degree $d \ge 2$ admits a normalized Böttcher coordinate $\varphi$ of
degree $d$ at $0$ for `Complex.polyInfinityConjugate P` ($\varphi(0) = 0$, $\varphi'(0) = 1$)
with an invariant analytic disc, a univalent local inverse on $B(0, r_0)$ with simply connected
image in the basin of $\infty$, exact near-$\infty$ identity
$G_P(z) = G_{X^d}(\varphi(z^{-1})^{-1}) = -\log \lVert \varphi(z^{-1}) \rVert$, and asymptotic
pole compatibility $G_P(z) - G_{X^d}(\varphi(z^{-1})^{-1}) \to 0$. -/
theorem boettcher_coord_polynomial_infinity_exists {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) :
    ∃ (r : ℝ) (φ : ℂ → ℂ) (r₀ : ℝ) (ψ : ℂ → ℂ),
      0 < r ∧ 0 < r₀ ∧ r₀ < 1 ∧
      AnalyticOnNhd ℂ (polyInfinityConjugate P) (Metric.ball 0 r) ∧
      AnalyticOnNhd ℂ φ (Metric.ball 0 r) ∧
      MapsTo (polyInfinityConjugate P) (Metric.ball 0 r) (Metric.ball 0 r) ∧
      Metric.ball 0 r ⊆ Dynamics.attractingBasin (polyInfinityConjugate P) 0 ∧
      φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      (∀ w ∈ Metric.ball 0 r, φ (polyInfinityConjugate P w) = φ w ^ P.natDegree) ∧
      Dynamics.IsBoettcherCoord (polyInfinityConjugate P) φ 0 P.natDegree ∧
      AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) ∧ InjOn ψ (Metric.ball 0 r₀) ∧
      IsOpen (ψ '' Metric.ball 0 r₀) ∧ IsSimplyConnected (ψ '' Metric.ball 0 r₀) ∧
      ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      ψ '' Metric.ball 0 r₀ ⊆ Dynamics.attractingBasin (polyInfinityConjugate P) 0 ∧
      (∀ w ∈ Metric.ball 0 r₀,
        polyInfinityConjugate P (ψ w) = ψ (w ^ P.natDegree) ∧
        ∀ n : ℕ, (polyInfinityConjugate P)^[n] (ψ w) = ψ (w ^ (P.natDegree ^ n))) ∧
      (∀ᶠ z in Bornology.cobounded ℂ,
        P.dynamicalGreen z = -Real.log ‖φ z⁻¹‖ ∧
        P.dynamicalGreen z = (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹) ∧
      Tendsto (fun z : ℂ ↦
        P.dynamicalGreen z - (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹)
        (Bornology.cobounded ℂ) (𝓝 0) := by
  have hf := hasSuperattractingDegree_polyInfinityConjugate hd hmon
  obtain ⟨g, hg_an, hg1, hfg⟩ := exists_cofactor_polyInfinityConjugate hd hmon
  obtain ⟨r, φ, hr, hf_an, hφ_an, hmaps, hbas, hφ0, hφ_deriv, hφ_conj, hφ⟩ :=
    hf.exists_boettcher_ball_of_eq_one hg_an hg1 hfg
  obtain ⟨r₀, ψ, hr₀_pos, hr₀_lt, hψ_an, hψ_inj, hψ0, hψ_deriv, hψ_bas, hψ_conj⟩ :=
    hφ.exists_inverse_ball hf
  have hψ_open : IsOpen (ψ '' Metric.ball 0 r₀) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hψ_an.differentiableOn hψ_inj
  have hsc_ball : IsSimplyConnected (Metric.ball (0 : ℂ) r₀) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) r₀) :=
      Convex.contractibleSpace (convex_ball (0 : ℂ) r₀) (Metric.nonempty_ball.mpr hr₀_pos)
    exact SimplyConnectedSpace.ofContractible _
  have hψ_sc : IsSimplyConnected (ψ '' Metric.ball 0 r₀) :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hsc_ball
      hψ_an.differentiableOn hψ_inj
  obtain ⟨hgreen_ev, hgreen_tend⟩ := eventually_dynamicalGreen_eq_of_isBoettcherCoord hd hmon hφ
  refine ⟨r, φ, r₀, ψ, hr, hr₀_pos, hr₀_lt, hf_an, hφ_an, hmaps, hbas, hφ0, hφ_deriv, hφ_conj, hφ,
    hψ_an, hψ_inj, hψ_open, hψ_sc, hψ0, by simpa [hφ_deriv] using hψ_deriv, hψ_bas, hψ_conj,
    hgreen_ev, hgreen_tend⟩

/-- Canonical normalized Böttcher coordinate $\varphi$ at $0$ for
`Complex.polyInfinityConjugate P` ($\varphi(0) = 0$, $\varphi'(0) = 1$) of a monic complex
polynomial $P$ of degree $d \ge 2$. -/
noncomputable def boettcherCoordPolynomialInfinity (P : ℂ[X]) (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) : ℂ → ℂ :=
  Classical.choose (Classical.choose_spec (boettcher_coord_polynomial_infinity_exists hd hmon))

/-- Definitional unfolding of `Complex.boettcherCoordPolynomialInfinity`. -/
theorem boettcherCoordPolynomialInfinity_def (P : ℂ[X]) (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) :
    boettcherCoordPolynomialInfinity P hd hmon =
      Classical.choose
        (Classical.choose_spec (boettcher_coord_polynomial_infinity_exists hd hmon)) := by
  rfl

/-- Core Böttcher specification for `Complex.boettcherCoordPolynomialInfinity P hd hmon`:
$\varphi$ is a normalized Böttcher coordinate of degree $d$ at $0$ with $\varphi'(0) = 1$. -/
theorem boettcherCoordPolynomialInfinity_spec (P : ℂ[X]) (hd : 2 ≤ P.natDegree)
    (hmon : P.Monic) :
    Dynamics.IsBoettcherCoord (polyInfinityConjugate P)
      (boettcherCoordPolynomialInfinity P hd hmon) 0 P.natDegree ∧
    deriv (boettcherCoordPolynomialInfinity P hd hmon) 0 = 1 := by
  have hspec := Classical.choose_spec
    (Classical.choose_spec (boettcher_coord_polynomial_infinity_exists hd hmon))
  obtain ⟨_, _, hrest⟩ := hspec
  exact ⟨hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1⟩

/-- `Complex.boettcherCoordPolynomialInfinity` vanishes at $0$. -/
@[simp, grind =] theorem boettcherCoordPolynomialInfinity_zero (P : ℂ[X])
    (hd : 2 ≤ P.natDegree) (hmon : P.Monic) :
    boettcherCoordPolynomialInfinity P hd hmon 0 = 0 :=
  (boettcherCoordPolynomialInfinity_spec P hd hmon).1.map_eq_zero

/-- `Complex.boettcherCoordPolynomialInfinity` is normalized to have derivative $1$ at $0$. -/
@[simp, grind =] theorem deriv_boettcherCoordPolynomialInfinity_zero (P : ℂ[X])
    (hd : 2 ≤ P.natDegree) (hmon : P.Monic) :
    deriv (boettcherCoordPolynomialInfinity P hd hmon) 0 = 1 :=
  (boettcherCoordPolynomialInfinity_spec P hd hmon).2

/-- Uniqueness of the normalized Böttcher germ at infinity: any Böttcher coordinate $\varphi$ for
`Complex.polyInfinityConjugate P` at $0$ with $\varphi'(0) = 1$ agrees on a neighborhood of $0$
with `Complex.boettcherCoordPolynomialInfinity P hd hmon`. -/
theorem boettcherCoordPolynomialInfinity_eventuallyEq_of_isBoettcherCoord {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hmon : P.Monic) {φ : ℂ → ℂ}
    (hφ : Dynamics.IsBoettcherCoord (polyInfinityConjugate P) φ 0 P.natDegree)
    (hφ' : deriv φ 0 = 1) :
    φ =ᶠ[𝓝 (0 : ℂ)] boettcherCoordPolynomialInfinity P hd hmon := by
  have hf := hasSuperattractingDegree_polyInfinityConjugate hd hmon
  have hspec := boettcherCoordPolynomialInfinity_spec P hd hmon
  exact (hφ.eventuallyEq_iff_deriv_eq hspec.1 hf.analyticAt hf.isFixedPt).mpr
    (hφ'.trans hspec.2.symm)

/-- Near $\infty$, the dynamical Green's function of a monic polynomial $P$ of degree $d \ge 2$
equals $-\log \lVert \varphi(z^{-1}) \rVert$ and $G_{X^d}(\varphi(z^{-1})^{-1})$ for
$\varphi =$ `Complex.boettcherCoordPolynomialInfinity P hd hmon`. -/
theorem eventually_dynamicalGreen_eq_boettcherCoordPolynomialInfinity {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hmon : P.Monic) :
    let φ := boettcherCoordPolynomialInfinity P hd hmon
    ∀ᶠ z in Bornology.cobounded ℂ,
      P.dynamicalGreen z = -Real.log ‖φ z⁻¹‖ ∧
      P.dynamicalGreen z = (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹ :=
  (eventually_dynamicalGreen_eq_of_isBoettcherCoord hd hmon
    (boettcherCoordPolynomialInfinity_spec P hd hmon).1).1

/-- Pole asymptotic compatibility between the canonical Böttcher coordinate at $\infty$ and
`Polynomial.dynamicalGreen`: both $G_P(z) - \log \lVert z \rVert$ and
$G_{X^d}(\varphi(z^{-1})^{-1}) - \log \lVert z \rVert$ converge to $0$ as
$\lVert z \rVert \to \infty$. -/
theorem tendsto_dynamicalGreen_sub_dynamicalGreen_X_pow_boettcherCoord {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hmon : P.Monic) :
    let φ := boettcherCoordPolynomialInfinity P hd hmon
    Tendsto (fun z : ℂ ↦ P.dynamicalGreen z - Real.log ‖z‖) (Bornology.cobounded ℂ) (𝓝 0) ∧
    Tendsto (fun z : ℂ ↦
      (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹ - Real.log ‖z‖)
      (Bornology.cobounded ℂ) (𝓝 0) ∧
    Tendsto (fun z : ℂ ↦
      P.dynamicalGreen z - (X ^ P.natDegree : ℂ[X]).dynamicalGreen (φ z⁻¹)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  intro φ
  have h1 : Tendsto (fun z : ℂ ↦ P.dynamicalGreen z - Real.log ‖z‖)
      (Bornology.cobounded ℂ) (𝓝 0) :=
    P.tendsto_dynamicalGreen_sub_log_norm_of_monic hd hmon
  obtain ⟨_, hdiff⟩ := eventually_dynamicalGreen_eq_of_isBoettcherCoord hd hmon
    (boettcherCoordPolynomialInfinity_spec P hd hmon).1
  refine ⟨h1, ?_, hdiff⟩
  simpa only [sub_zero] using (h1.sub hdiff).congr fun z ↦ by ring

end BoettcherAtInfinity

/-! ### Unicritical and Quadratic Connected-versus-Cantor Dichotomy -/

section Dichotomy

/-- **Connected filled Julia set under bounded critical orbit**: for $P(z) = a z^d + b$ with
$d \ge 2$ and $a \ne 0$, if the forward critical orbit $\{P^{[n]}(0) \mid n \in \mathbb{N}\}$ is
bounded, then $K(P)$ is connected, compact, polynomially convex, and not a Cantor set. -/
theorem boettcher_filledJuliaSet_connected_of_bounded_crit {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0)
    (hcrit : Bornology.IsBounded (Set.range fun n : ℕ ↦ (unicriticalMap d a b)^[n] 0)) :
    IsConnected (unicriticalPoly d a b).filledJuliaSet ∧
    IsCompact (unicriticalPoly d a b).filledJuliaSet ∧
    IsPolynomiallyConvex (unicriticalPoly d a b).filledJuliaSet ∧
    ¬ Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet := by
  have h0 : (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet := by
    simpa [Polynomial.mem_filledJuliaSet_iff, eval_unicriticalPoly_eq_unicriticalMap] using hcrit
  have hdeg : 2 ≤ (unicriticalPoly d a b).natDegree := by
    rw [natDegree_unicriticalPoly ha b]; exact hd
  refine ⟨isConnected_filledJuliaSet_unicriticalPoly_of_zero_mem hd ha h0,
    (unicriticalPoly d a b).isCompact_filledJuliaSet hdeg,
    (unicriticalPoly d a b).isPolynomiallyConvex_filledJuliaSet hdeg, ?_⟩
  exact fun hc ↦ (isCantorSet_filledJuliaSet_unicriticalPoly_iff hd ha).mp hc h0

/-- **Cantor filled Julia set under escaping critical orbit**: for $P(z) = a z^d + b$ with
$d \ge 2$ and $a \ne 0$, if $\lVert P^{[n]}(0) \rVert \to \infty$, then $K(P)$ is a Cantor set
homeomorphic to `ℕ → Bool` and is disconnected. -/
theorem boettcher_filledJuliaSet_cantor_of_escaping_crit {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0)
    (hesc : Tendsto (fun n : ℕ ↦ ‖(unicriticalMap d a b)^[n] 0‖) atTop atTop) :
    Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet ∧
    Nonempty ((unicriticalPoly d a b).filledJuliaSet ≃ₜ (ℕ → Bool)) ∧
    ¬ IsConnected (unicriticalPoly d a b).filledJuliaSet := by
  have hdeg : 2 ≤ (unicriticalPoly d a b).natDegree := by
    rw [natDegree_unicriticalPoly ha b]; exact hd
  have h0_esc : (0 : ℂ) ∈ (unicriticalPoly d a b).escapingSet := by
    rw [Polynomial.mem_escapingSet_iff_tendsto_norm_atTop hdeg,
      eval_unicriticalPoly_eq_unicriticalMap]
    exact hesc
  have h0_not : (0 : ℂ) ∉ (unicriticalPoly d a b).filledJuliaSet :=
    Polynomial.mem_escapingSet_iff.mp h0_esc
  have hcantor := isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem hd ha h0_not
  refine ⟨hcantor, hcantor.nonempty_homeomorph_cantorSpace, fun hconn ↦ ?_⟩
  exact h0_not ((isConnected_filledJuliaSet_unicriticalPoly_iff hd ha).mp hconn)

/-- **Unicritical connected-versus-Cantor dichotomy**: for $P(z) = a z^d + b$ ($d \ge 2$,
$a \ne 0$), connectedness of $K(P)$, non-Cantorness, $0 \in K(P)$, boundedness of the critical
orbit, and vanishing critical dynamical Green's function $G_P(0) = 0$ are equivalent, and $K(P)$
is either connected or a Cantor set. -/
theorem boettcher_filledJuliaSet_connected_dichotomy {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) :
    List.TFAE [
      IsConnected (unicriticalPoly d a b).filledJuliaSet,
      ¬ Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet,
      (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet,
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (unicriticalMap d a b)^[n] 0),
      (unicriticalPoly d a b).dynamicalGreen 0 = 0] ∧
    (IsConnected (unicriticalPoly d a b).filledJuliaSet ↔
      ¬ Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet) ∧
    (IsConnected (unicriticalPoly d a b).filledJuliaSet ∨
      Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet) := by
  have hdeg : 2 ≤ (unicriticalPoly d a b).natDegree := by
    rw [natDegree_unicriticalPoly ha b]; exact hd
  have h13 : IsConnected (unicriticalPoly d a b).filledJuliaSet ↔
      (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet :=
    isConnected_filledJuliaSet_unicriticalPoly_iff hd ha
  have h23 : ¬ Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet ↔
      (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet := by
    rw [isCantorSet_filledJuliaSet_unicriticalPoly_iff hd ha, not_not]
  have h34 : (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (unicriticalMap d a b)^[n] 0) := by
    simp [Polynomial.mem_filledJuliaSet_iff]
  have h35 : (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet ↔
      (unicriticalPoly d a b).dynamicalGreen 0 = 0 :=
    ((unicriticalPoly d a b).dynamicalGreen_eq_zero_iff hdeg).symm
  have htfae : List.TFAE [
      IsConnected (unicriticalPoly d a b).filledJuliaSet,
      ¬ Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet,
      (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet,
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (unicriticalMap d a b)^[n] 0),
      (unicriticalPoly d a b).dynamicalGreen 0 = 0] := by
    tfae_have 1 ↔ 3 := h13
    tfae_have 2 ↔ 3 := h23
    tfae_have 3 ↔ 4 := h34
    tfae_have 3 ↔ 5 := h35
    tfae_finish
  refine ⟨htfae, h13.trans h23.symm, ?_⟩
  by_cases h0 : (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet
  · exact Or.inl (h13.mpr h0)
  · exact Or.inr ((isCantorSet_filledJuliaSet_unicriticalPoly_iff hd ha).mpr h0)

/-- Algebraic identification of `Complex.quadraticPoly c` as `Complex.unicriticalPoly 2 1 c`. -/
theorem quadraticPoly_eq_unicriticalPoly (c : ℂ) :
    quadraticPoly c = unicriticalPoly 2 1 c := by
  simp [quadraticPoly_def, unicriticalPoly_def]

/-- Quadratic dichotomy (connected branch): $K(Q_c)$ is connected iff $c \in \mathcal{M}$. -/
theorem isConnected_filledJuliaSet_quadraticPoly_iff_mem_mandelbrotSet (c : ℂ) :
    IsConnected (quadraticPoly c).filledJuliaSet ↔ c ∈ mandelbrotSet := by
  rw [quadraticPoly_eq_unicriticalPoly,
    isConnected_filledJuliaSet_unicriticalPoly_iff (by norm_num) one_ne_zero,
    ← quadraticPoly_eq_unicriticalPoly, mem_mandelbrotSet_iff]

/-- Quadratic dichotomy (Cantor branch): $K(Q_c)$ is a Cantor set iff $c \notin \mathcal{M}$. -/
theorem isCantorSet_filledJuliaSet_quadraticPoly_iff_notMem_mandelbrotSet (c : ℂ) :
    Descriptive.IsCantorSet (quadraticPoly c).filledJuliaSet ↔ c ∉ mandelbrotSet := by
  rw [quadraticPoly_eq_unicriticalPoly,
    isCantorSet_filledJuliaSet_unicriticalPoly_iff (by norm_num) one_ne_zero,
    ← quadraticPoly_eq_unicriticalPoly, mem_mandelbrotSet_iff]

private lemma not_connectedSpace_cantorSpace : ¬ ConnectedSpace (ℕ → Bool) := by
  intro hconn
  have htd : IsTotallyDisconnected (Set.univ : Set (ℕ → Bool)) :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ
  have hne : (fun _ : ℕ ↦ true) ≠ (fun _ : ℕ ↦ false) := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  exact hne (htd Set.univ Subset.rfl hconn.isPreconnected_univ (Set.mem_univ _)
    (Set.mem_univ _))

/-- **Quadratic Böttcher–Mandelbrot dichotomy**: for every $c \in \mathbb{C}$, $c \in \mathcal{M}$,
connectedness of $K(Q_c)$, non-Cantorness of $K(Q_c)$, non-homeomorphism to `ℕ → Bool`,
$G_{Q_c}(0) = 0$, and $\forall n,\; \lVert q_c^{[n]}(0) \rVert \le 2$ are all equivalent; when
$c \in \mathcal{M}$ the filled Julia set $K(Q_c)$ is connected, and when $c \notin \mathcal{M}$
it is a Cantor set homeomorphic to `ℕ → Bool`. -/
theorem quadratic_filledJuliaSet_connected_dichotomy (c : ℂ) :
    List.TFAE [
      c ∈ mandelbrotSet,
      IsConnected (quadraticPoly c).filledJuliaSet,
      ¬ Descriptive.IsCantorSet (quadraticPoly c).filledJuliaSet,
      ¬ Nonempty ((quadraticPoly c).filledJuliaSet ≃ₜ (ℕ → Bool)),
      (quadraticPoly c).dynamicalGreen 0 = 0,
      ∀ n : ℕ, ‖(quadraticMap c)^[n] 0‖ ≤ 2] ∧
    (c ∈ mandelbrotSet → IsConnected (quadraticPoly c).filledJuliaSet) ∧
    (c ∉ mandelbrotSet →
      Descriptive.IsCantorSet (quadraticPoly c).filledJuliaSet ∧
      Nonempty ((quadraticPoly c).filledJuliaSet ≃ₜ (ℕ → Bool))) := by
  have h12 : c ∈ mandelbrotSet ↔ IsConnected (quadraticPoly c).filledJuliaSet :=
    (isConnected_filledJuliaSet_quadraticPoly_iff_mem_mandelbrotSet c).symm
  have h13 : c ∈ mandelbrotSet ↔ ¬ Descriptive.IsCantorSet (quadraticPoly c).filledJuliaSet := by
    rw [isCantorSet_filledJuliaSet_quadraticPoly_iff_notMem_mandelbrotSet, not_not]
  have h14 : c ∈ mandelbrotSet ↔ ¬ Nonempty ((quadraticPoly c).filledJuliaSet ≃ₜ (ℕ → Bool)) := by
    constructor
    · intro hc ⟨e⟩
      have hconn_sub : ConnectedSpace (quadraticPoly c).filledJuliaSet :=
        isConnected_iff_connectedSpace.mp (h12.mp hc)
      have hconn_cantor : ConnectedSpace (ℕ → Bool) := e.surjective.connectedSpace e.continuous
      exact not_connectedSpace_cantorSpace hconn_cantor
    · intro hnot
      by_contra hc
      have hcant := (isCantorSet_filledJuliaSet_quadraticPoly_iff_notMem_mandelbrotSet c).mpr hc
      exact hnot hcant.nonempty_homeomorph_cantorSpace
  have h15 : c ∈ mandelbrotSet ↔ (quadraticPoly c).dynamicalGreen 0 = 0 :=
    mem_mandelbrotSet_iff_dynamicalGreen_eq_zero
  have h16 : c ∈ mandelbrotSet ↔ ∀ n : ℕ, ‖(quadraticMap c)^[n] 0‖ ≤ 2 :=
    mem_mandelbrotSet_iff_forall_norm_iterate_le_two
  have htfae : List.TFAE [
      c ∈ mandelbrotSet,
      IsConnected (quadraticPoly c).filledJuliaSet,
      ¬ Descriptive.IsCantorSet (quadraticPoly c).filledJuliaSet,
      ¬ Nonempty ((quadraticPoly c).filledJuliaSet ≃ₜ (ℕ → Bool)),
      (quadraticPoly c).dynamicalGreen 0 = 0,
      ∀ n : ℕ, ‖(quadraticMap c)^[n] 0‖ ≤ 2] := by
    tfae_have 1 ↔ 2 := h12
    tfae_have 1 ↔ 3 := h13
    tfae_have 1 ↔ 4 := h14
    tfae_have 1 ↔ 5 := h15
    tfae_have 1 ↔ 6 := h16
    tfae_finish
  refine ⟨htfae, h12.mp, fun hc ↦ ?_⟩
  have hcant := (isCantorSet_filledJuliaSet_quadraticPoly_iff_notMem_mandelbrotSet c).mpr hc
  exact ⟨hcant, hcant.nonempty_homeomorph_cantorSpace⟩

end Dichotomy

/-! ### Under standard Lean axioms Mandelbrot Cohesion and Complement Connectivity -/

section StandardMandelbrotCohesion

private lemma filledHull_subset_polynomialHull_of_isClosed {K : Set ℂ} (hK : IsClosed K) :
    TauCeti.filledHull K ⊆ polynomialHull K := by
  intro z hz
  by_cases hzK : z ∈ K
  · exact subset_polynomialHull K hzK
  · intro Q c hQc
    have hbdd : Bornology.IsBounded (connectedComponentIn Kᶜ z) :=
      TauCeti.mem_filledHull_iff.mp hz
    have hfr : frontier (connectedComponentIn Kᶜ z) ⊆ K := fun w hw ↦ by
      simpa only [compl_compl] using
        TauCeti.frontier_connectedComponentIn_subset_compl hK.isOpen_compl z hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hbdd Q.differentiable.diffContOnCl
      (fun w hw ↦ hQc w (hfr hw)) (subset_closure (mem_connectedComponentIn hzK))

/-- Every compact polynomially convex subset $K \subseteq \mathbb{C}$ has connected and
path-connected complement $\mathbb{C} \setminus K$. -/
theorem isConnected_compl_of_isCompact_of_isPolynomiallyConvex {K : Set ℂ} (hK : IsCompact K)
    (hconv : IsPolynomiallyConvex K) :
    IsConnected Kᶜ ∧ IsPathConnected Kᶜ := by
  have hfill_eq : TauCeti.filledHull K = K :=
    Subset.antisymm ((filledHull_subset_polynomialHull_of_isClosed hK.isClosed).trans hconv)
      TauCeti.subset_filledHull
  have hconn : IsConnected Kᶜ := by
    rw [← hfill_eq]
    exact TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; norm_num)
      hK.isBounded
  exact ⟨hconn, hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hconn⟩

/-- Under standard Lean axioms, the complement $\mathbb{C} \setminus \mathcal{M}$ of the
Mandelbrot set is connected and path-connected. -/
theorem isConnected_compl_mandelbrotSet :
    IsConnected mandelbrotSetᶜ ∧ IsPathConnected mandelbrotSetᶜ :=
  isConnected_compl_of_isCompact_of_isPolynomiallyConvex isCompact_mandelbrotSet
    isPolynomiallyConvex_mandelbrotSet

private lemma isConnected_mainCardioid_aux : IsConnected mainCardioid := by
  let φ : ℂ → ℂ := fun μ ↦ μ / 2 - μ ^ 2 / 4
  have himg : mainCardioid = φ '' Metric.ball (0 : ℂ) 1 := by
    ext c
    simp only [mem_mainCardioid_iff, Set.mem_image, Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨μ, hμ, hc⟩ ↦ ⟨μ, hμ, hc.symm⟩, fun ⟨μ, hμ, hc⟩ ↦ ⟨μ, hμ, hc.symm⟩⟩
  have hφ_cont : Continuous φ :=
    (continuous_id.div_const 2).sub ((continuous_id.pow 2).div_const 4)
  rw [himg]
  exact ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)).image φ
    hφ_cont.continuousOn

private lemma isConnected_periodTwoBulb_aux : IsConnected periodTwoBulb := by
  rw [periodTwoBulb_def]
  exact (convex_ball (-1 : ℂ) (1 / 4)).isConnected (Metric.nonempty_ball.mpr (by norm_num))

/-- **Under standard Lean axioms Mandelbrot cohesion theorem**: under standard Lean axioms,
`Complex.mandelbrotSet` is nonempty, compact, contained in $\overline{B}(0, 2)$, polynomially
convex, has connected and path-connected complement, is conjugation-invariant, satisfies
$\mathcal{M} \cap \mathbb{R} = [-2, 1/4]$, contains the disjoint open connected hyperbolic regions
`Complex.mainCardioid` and `Complex.periodTwoBulb` in its interior, contains a single connected
backbone uniting `mainCardioid`, $[-2, 1/4]$, and `periodTwoBulb`, and has $1/4, -2 \in
\partial \mathcal{M}$. -/
theorem quadratic_mandelbrot_connected_summary :
    mandelbrotSet.Nonempty ∧
    IsCompact mandelbrotSet ∧
    mandelbrotSet ⊆ Metric.closedBall 0 2 ∧
    IsPolynomiallyConvex mandelbrotSet ∧
    IsConnected mandelbrotSetᶜ ∧
    IsPathConnected mandelbrotSetᶜ ∧
    (∀ c : ℂ, starRingEnd ℂ c ∈ mandelbrotSet ↔ c ∈ mandelbrotSet) ∧
    (((↑) : ℝ → ℂ) ⁻¹' mandelbrotSet = Set.Icc (-2 : ℝ) (1 / 4) ∧
      IsConnected (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4))) ∧
    (IsOpen mainCardioid ∧ IsConnected mainCardioid ∧
      mainCardioid ⊆ interior mandelbrotSet) ∧
    (IsOpen periodTwoBulb ∧ IsConnected periodTwoBulb ∧
      periodTwoBulb ⊆ interior mandelbrotSet ∧ Disjoint mainCardioid periodTwoBulb) ∧
    (IsConnected (mainCardioid ∪ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4)) ∪ periodTwoBulb) ∧
      (mainCardioid ∪ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4)) ∪ periodTwoBulb) ⊆
        mandelbrotSet) ∧
    ((1 / 4 : ℂ) ∈ frontier mandelbrotSet ∧ (-2 : ℂ) ∈ frontier mandelbrotSet) := by
  have hreal_conn : IsConnected (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4)) :=
    (isConnected_Icc (by norm_num : (-2 : ℝ) ≤ 1 / 4)).image ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.continuousOn
  have hreal_sub : ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4) ⊆ mandelbrotSet := by
    rintro _ ⟨x, hx, rfl⟩
    exact ofReal_mem_mandelbrotSet_iff.mpr hx
  have hbackbone_12 :
      IsConnected (mainCardioid ∪ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4))) :=
    isConnected_mainCardioid_aux.union
      ⟨0, zero_mem_mainCardioid, ⟨0, by norm_num, by simp⟩⟩ hreal_conn
  have hbackbone_conn :
      IsConnected (mainCardioid ∪ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4)) ∪ periodTwoBulb) :=
    hbackbone_12.union
      ⟨-1, Or.inr ⟨-1, by norm_num, by simp⟩, neg_one_mem_periodTwoBulb⟩
      isConnected_periodTwoBulb_aux
  have hbackbone_sub :
      mainCardioid ∪ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4)) ∪ periodTwoBulb ⊆ mandelbrotSet :=
    union_subset (union_subset mainCardioid_subset_mandelbrotSet hreal_sub)
      periodTwoBulb_subset_mandelbrotSet
  exact ⟨mandelbrotSet_nonempty, isCompact_mandelbrotSet, mandelbrotSet_subset_closedBall,
    isPolynomiallyConvex_mandelbrotSet, isConnected_compl_mandelbrotSet.1,
    isConnected_compl_mandelbrotSet.2, fun _ ↦ conj_mem_mandelbrotSet_iff,
    ⟨preimage_ofReal_mandelbrotSet, hreal_conn⟩,
    ⟨isOpen_mainCardioid, isConnected_mainCardioid_aux, mainCardioid_subset_interior_mandelbrotSet⟩,
    ⟨isOpen_periodTwoBulb, isConnected_periodTwoBulb_aux,
      periodTwoBulb_subset_interior_mandelbrotSet, disjoint_mainCardioid_periodTwoBulb⟩,
    ⟨hbackbone_conn, hbackbone_sub⟩,
    ⟨quarter_mem_frontier_mandelbrotSet, neg_two_mem_frontier_mandelbrotSet⟩⟩

end StandardMandelbrotCohesion

/-! ### Douady–Hubbard Mandelbrot Connectivity Theorem and Consequences -/

section DouadyHubbardConnectivity

/-- **Douady–Hubbard Mandelbrot Connectivity Theorem**
(Adrien Douady & John H. Hubbard (1982), *Itération des polynômes quadratiques complexes*,
*C. R. Acad. Sci. Paris Sér. I Math.* 294(3), 123–126, Theorem 1):
the Mandelbrot set `Complex.mandelbrotSet` is connected in $\mathbb{C}$. -/
theorem douadyHubbard_mandelbrot_isConnected : IsConnected mandelbrotSet :=
  PaperLib.Dynamics.Complex.isConnected_mandelbrotSet

/-- `Complex.mandelbrotSet` is preconnected in $\mathbb{C}$. -/
theorem preconnected_mandelbrotSet : IsPreconnected mandelbrotSet :=
  douadyHubbard_mandelbrot_isConnected.isPreconnected

/-- The subtype `↥Complex.mandelbrotSet` is a connected topological space. -/
theorem connectedSpace_mandelbrotSet : ConnectedSpace ↥mandelbrotSet :=
  isConnected_iff_connectedSpace.mp douadyHubbard_mandelbrot_isConnected

/-- Every point in `Complex.mandelbrotSet` lies in a single connected component. -/
theorem subsingleton_connectedComponents_mandelbrotSet :
    Subsingleton (ConnectedComponents ↥mandelbrotSet) := by
  have : ConnectedSpace ↥mandelbrotSet := connectedSpace_mandelbrotSet
  infer_instance

/-- The connected component of $0$ inside `Complex.mandelbrotSet` is all of
`Complex.mandelbrotSet`. -/
theorem connectedComponentIn_mandelbrotSet_zero :
    connectedComponentIn mandelbrotSet 0 = mandelbrotSet :=
  Subset.antisymm (connectedComponentIn_subset _ _)
    (preconnected_mandelbrotSet.subset_connectedComponentIn zero_mem_mandelbrotSet Subset.rfl)

/-- Combined structural consequences of Douady–Hubbard Mandelbrot connectivity together with
compactness, polynomial convexity, complement path-connectivity, real slice, hyperbolic
components, and frontier witnesses. -/
theorem isConnected_mandelbrotSet_props :
    IsConnected mandelbrotSet ∧
    IsPreconnected mandelbrotSet ∧
    ConnectedSpace ↥mandelbrotSet ∧
    IsCompact mandelbrotSet ∧
    IsPolynomiallyConvex mandelbrotSet ∧
    IsConnected mandelbrotSetᶜ ∧
    IsPathConnected mandelbrotSetᶜ ∧
    (1 / 4 : ℂ) ∈ frontier mandelbrotSet ∧
    (-2 : ℂ) ∈ frontier mandelbrotSet ∧
    IsConnected (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) (1 / 4)) ∧
    IsConnected mainCardioid ∧
    IsConnected periodTwoBulb ∧
    mainCardioid ⊆ connectedComponentIn mandelbrotSet 0 ∧
    periodTwoBulb ⊆ connectedComponentIn mandelbrotSet 0 := by
  have hsum := quadratic_mandelbrot_connected_summary
  have hcomp0 := connectedComponentIn_mandelbrotSet_zero
  exact ⟨douadyHubbard_mandelbrot_isConnected, preconnected_mandelbrotSet,
    connectedSpace_mandelbrotSet, hsum.2.1, hsum.2.2.2.1, hsum.2.2.2.2.1,
    hsum.2.2.2.2.2.1, hsum.2.2.2.2.2.2.2.2.2.2.2.1, hsum.2.2.2.2.2.2.2.2.2.2.2.2,
    hsum.2.2.2.2.2.2.2.1.2, hsum.2.2.2.2.2.2.2.2.1.2.1,
    hsum.2.2.2.2.2.2.2.2.2.1.2.1, hcomp0.symm ▸ mainCardioid_subset_mandelbrotSet,
    hcomp0.symm ▸ periodTwoBulb_subset_mandelbrotSet⟩

end DouadyHubbardConnectivity

/-! ### Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section WitnessesAndSharpness

/-- Base case and sharpness at $\infty$ under standard Lean axioms: for $P = X^d$ ($d \ge 2$), the
conjugation at $\infty$ equals $w \mapsto w^d$, admits `id` as a Böttcher coordinate matching
`Complex.boettcherCoordPolynomialInfinity`, and satisfies $G_{X^d}(z) = \log \max(1, \lVert z
\rVert)$; conversely, `quadraticPoly 1` ($X^2 + 1$) has a non-identity Böttcher germ at $\infty$,
`z ↦ z^2 + z^3` has a non-identity Böttcher germ at $0$, and degree-$1$ monic `Polynomial.X`
fails superattracting degree $1$ and admits no Böttcher coordinate of degree $1$. -/
theorem boettcher_infinity_witness_X_pow_vs_perturbed {d : ℕ} (hd : 2 ≤ d) (z : ℂ) :
    (X ^ d : ℂ[X]).Monic ∧
    (∀ w : ℂ, polyInfinityConjugate (X ^ d : ℂ[X]) w = w ^ d) ∧
    Dynamics.IsBoettcherCoord (polyInfinityConjugate (X ^ d : ℂ[X])) id 0 d ∧
    (id =ᶠ[𝓝 (0 : ℂ)]
      boettcherCoordPolynomialInfinity (X ^ d : ℂ[X]) (by simpa using hd) (monic_X_pow d)) ∧
    ((X ^ d : ℂ[X]).dynamicalGreen z = Real.log (max 1 ‖z‖)) ∧
    ¬ Dynamics.IsBoettcherCoord (polyInfinityConjugate (quadraticPoly 1)) id 0 2 ∧
    ¬ (boettcherCoordPolynomialInfinity (quadraticPoly 1)
        (by simp [natDegree_quadraticPoly]) (monic_quadraticPoly 1) =ᶠ[𝓝 (0 : ℂ)] id) ∧
    (∃ φ : ℂ → ℂ, Dynamics.IsBoettcherCoord (fun w : ℂ ↦ w ^ 2 + w ^ 3) φ 0 2 ∧
      deriv φ 0 = 1 ∧ ¬ (φ =ᶠ[𝓝 (0 : ℂ)] id)) ∧
    ¬ Dynamics.HasSuperattractingDegree (polyInfinityConjugate Polynomial.X) 0 1 ∧
    ¬ ∃ φ : ℂ → ℂ, Dynamics.IsBoettcherCoord (polyInfinityConjugate Polynomial.X) φ 0 1 := by
  have hXpow_deg : (X ^ d : ℂ[X]).natDegree = d := natDegree_X_pow d
  have hXpow_eq : polyInfinityConjugate (X ^ d : ℂ[X]) = fun w ↦ w ^ d :=
    funext (polyInfinityConjugate_X_pow (by omega))
  have hXpow_id : Dynamics.IsBoettcherCoord (polyInfinityConjugate (X ^ d : ℂ[X])) id 0 d :=
    hXpow_eq ▸ Dynamics.isBoettcherCoord_id_pow_zero hd
  have hXpow_ev : id =ᶠ[𝓝 (0 : ℂ)]
      boettcherCoordPolynomialInfinity (X ^ d : ℂ[X]) (by simpa using hd) (monic_X_pow d) :=
    boettcherCoordPolynomialInfinity_eventuallyEq_of_isBoettcherCoord (by simpa using hd)
      (monic_X_pow d) (by simpa [hXpow_deg] using hXpow_id) (by simp)
  have hq1_not_id :
      ¬ Dynamics.IsBoettcherCoord (polyInfinityConjugate (quadraticPoly 1)) id 0 2 := by
    intro hid
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hid.comp_eventuallyEq
    let w : ℂ := ((min (r / 2) (1 / 2) : ℝ) : ℂ)
    have hw_pos : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr) (by norm_num)
    have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hconj : ((w⁻¹) ^ 2 + 1)⁻¹ = w ^ 2 := by
      have hm := hball hw_mem
      change polyInfinityConjugate (quadraticPoly 1) w = w ^ 2 at hm
      rwa [polyInfinityConjugate_of_ne_zero _ hw_ne, eval_quadraticPoly, quadraticMap_def] at hm
    have hden : (w⁻¹) ^ 2 + 1 ≠ 0 := fun h0 ↦ by
      have hw_sq : w ^ 2 = -1 := by
        have hmul := congrArg (fun x ↦ w ^ 2 * x) h0
        rw [mul_zero] at hmul
        have h1 : w ^ 2 * ((w⁻¹) ^ 2 + 1) = 1 + w ^ 2 := by
          rw [mul_add, ← mul_pow, mul_inv_cancel₀ hw_ne, one_pow, mul_one]
        linear_combination h1.symm.trans hmul
      have hnorm := congrArg norm hw_sq
      rw [norm_pow, norm_neg, norm_one] at hnorm
      have hlt : ‖w‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        exact (min_le_right _ _).trans_lt (by norm_num)
      nlinarith [norm_nonneg w]
    have h1 := congrArg (fun x ↦ x * ((w⁻¹) ^ 2 + 1)) hconj
    rw [inv_mul_cancel₀ hden] at h1
    have h2 : w ^ 2 * ((w⁻¹) ^ 2 + 1) = 1 + w ^ 2 := by
      rw [mul_add, ← mul_pow, mul_inv_cancel₀ hw_ne, one_pow, mul_one]
    have hw2_0 : w ^ 2 = 0 := by linear_combination h2.symm.trans h1.symm
    exact hw_ne (sq_eq_zero_iff.mp hw2_0)
  have hq1_not_ev : ¬ (boettcherCoordPolynomialInfinity (quadraticPoly 1)
      (by simp [natDegree_quadraticPoly]) (monic_quadraticPoly 1) =ᶠ[𝓝 (0 : ℂ)] id) := by
    intro hev
    have hspec := boettcherCoordPolynomialInfinity_spec (quadraticPoly 1)
      (by simp [natDegree_quadraticPoly]) (monic_quadraticPoly 1)
    have hf := hasSuperattractingDegree_polyInfinityConjugate
      (by simp [natDegree_quadraticPoly]) (monic_quadraticPoly 1)
    exact hq1_not_id (by simpa using hspec.1.congr_right hev hf.continuousAt hf.isFixedPt)
  refine ⟨monic_X_pow d, polyInfinityConjugate_X_pow (by omega), hXpow_id, hXpow_ev,
    Polynomial.dynamicalGreen_X_pow hd z, hq1_not_id, hq1_not_ev,
    Dynamics.exists_isBoettcherCoord_sq_add_cube_deriv_eq_one_and_not_eventuallyEq_id,
    Dynamics.not_hasSuperattractingDegree_one _ 0, fun ⟨φ, hφ⟩ ↦
      Dynamics.not_isBoettcherCoord_one _ φ 0 hφ⟩

/-- Unicritical base cases and hypothesis-sharpness counterexamples under standard Lean axioms:
$z^2$ has connected filled Julia set $\overline{B}(0, 1)$, $z^2 - 3$ has a Cantor filled Julia
set homeomorphic to `ℕ → Bool`, dropping $2 \le d$ to $d = 1$ ($X + 1$) yields $0 \notin K(X + 1)
= \emptyset$ (not Cantor), and dropping $a \ne 0$ ($0 \cdot X^2 + 1$) yields $K(1) = \mathbb{C}$
(non-compact). -/
theorem unicritical_dichotomy_witnesses_and_sharpness :
    ((0 : ℂ) ∈ mandelbrotSet ∧
      IsConnected (unicriticalPoly 2 1 0).filledJuliaSet ∧
      (unicriticalPoly 2 1 0).filledJuliaSet = Metric.closedBall 0 1 ∧
      ¬ Descriptive.IsCantorSet (unicriticalPoly 2 1 0).filledJuliaSet) ∧
    ((-3 : ℂ) ∉ mandelbrotSet ∧
      Descriptive.IsCantorSet (unicriticalPoly 2 1 (-3)).filledJuliaSet ∧
      Nonempty ((unicriticalPoly 2 1 (-3)).filledJuliaSet ≃ₜ (ℕ → Bool)) ∧
      ¬ IsConnected (unicriticalPoly 2 1 (-3)).filledJuliaSet) ∧
    ((0 : ℂ) ∉ (unicriticalPoly 1 1 1).filledJuliaSet ∧
      (unicriticalPoly 1 1 1).filledJuliaSet = ∅ ∧
      ¬ Descriptive.IsCantorSet (unicriticalPoly 1 1 1).filledJuliaSet) ∧
    ((unicriticalPoly 2 0 1).filledJuliaSet = Set.univ ∧
      ¬ IsCompact (unicriticalPoly 2 0 1).filledJuliaSet) := by
  have hm3 : (-3 : ℂ) ∉ mandelbrotSet := fun h ↦ by
    have hle := norm_le_two_of_mem_mandelbrotSet h
    norm_num at hle
  have h0_eq : unicriticalPoly 2 1 0 = (X ^ 2 : ℂ[X]) := by simp [unicriticalPoly_def]
  have h111_eval : ∀ n : ℕ, ∀ z : ℂ, (unicriticalPoly 1 1 1).eval^[n] z = z + n := fun n z ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, eval_unicriticalPoly, unicriticalMap_def]
      push_cast; ring
  have h111_empty : (unicriticalPoly 1 1 1).filledJuliaSet = ∅ := by
    ext z
    simp only [Polynomial.mem_filledJuliaSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt (C + ‖z‖)
    have hle : ‖(unicriticalPoly 1 1 1).eval^[n] z‖ ≤ C := hC _ ⟨n, rfl⟩
    rw [h111_eval n z] at hle
    have htri := norm_add_le (z + (n : ℂ)) (-z)
    rw [add_neg_cancel_comm, norm_neg, Complex.norm_natCast] at htri
    linarith
  have h111_not_cantor : ¬ Descriptive.IsCantorSet (unicriticalPoly 1 1 1).filledJuliaSet := by
    intro hcant
    obtain ⟨w, hw⟩ := hcant.nonempty
    rw [h111_empty] at hw
    exact hw
  have h201_eq : unicriticalPoly 2 0 1 = C 1 := by simp [unicriticalPoly_def]
  have h201_univ : (unicriticalPoly 2 0 1).filledJuliaSet = Set.univ := by
    rw [h201_eq, Polynomial.filledJuliaSet_C]
  have h201_not_cpt : ¬ IsCompact (unicriticalPoly 2 0 1).filledJuliaSet := by
    rw [h201_univ]
    exact fun hc ↦ NormedSpace.unbounded_univ ℝ ℂ hc.isBounded
  refine ⟨⟨zero_mem_mandelbrotSet, isConnected_filledJuliaSet_unicriticalPoly_sq_zero.1,
      h0_eq ▸ Polynomial.filledJuliaSet_X_pow (by norm_num),
      isConnected_filledJuliaSet_unicriticalPoly_sq_zero.2⟩,
    ⟨hm3, isCantorSet_filledJuliaSet_unicriticalPoly_sq_sub_three.1,
      isCantorSet_filledJuliaSet_unicriticalPoly_sq_sub_three.2.1,
      isCantorSet_filledJuliaSet_unicriticalPoly_sq_sub_three.2.2⟩,
    ⟨by rw [h111_empty]; exact Set.notMem_empty 0, h111_empty, h111_not_cantor⟩,
    ⟨h201_univ, h201_not_cpt⟩⟩

private lemma iterate_quadraticMap_neg_two_joukowsky {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    (quadraticMap (-2))^[n] (2 * joukowsky w) = 2 * joukowsky (w ^ (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, quadraticMap_def, joukowsky_def, joukowsky_def]
    have hpow : w ^ (2 ^ n) ≠ 0 := pow_ne_zero _ hw
    have hmul :
        2 * ((w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹) / 2) = w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹ := by ring
    have hpow2 : w ^ (2 ^ (n + 1)) = (w ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [hmul, hpow2]
    field_simp [hpow]
    ring

/-- The Julia set of the squaring map `z ↦ z^2` (`Complex.quadraticMap 0`) is the unit circle
$\mathbb{S}^1$. -/
theorem juliaSet_quadraticMap_zero :
    Dynamics.juliaSet (quadraticMap 0) = Metric.sphere (0 : ℂ) 1 := by
  have heq : quadraticMap 0 = fun z : ℂ ↦ z ^ 2 := funext fun z ↦ by simp [quadraticMap_def]
  rw [heq]
  exact Dynamics.juliaSet_pow (by norm_num)

/-- Under the Joukowsky semiconjugacy $Q_{-2}(w + w^{-1}) = w^2 + w^{-2}$, the filled Julia set
$K(Q_{-2})$ of the Chebyshev quadratic $Q_{-2}(z) = z^2 - 2$ equals the real segment
$[-2, 2]$. -/
theorem filledJuliaSet_quadraticPoly_neg_two :
    (quadraticPoly (-2)).filledJuliaSet = Complex.ofReal '' Set.Icc (-2 : ℝ) 2 := by
  ext z
  rw [Polynomial.mem_filledJuliaSet_iff, eval_quadraticPoly_eq_quadraticMap]
  constructor
  · intro hbdd
    let p : ℂ[X] := X ^ 2 - C z * X + 1
    have hp_deg : p.degree ≠ 0 := by
      have hp2 : p.natDegree = 2 := by
        dsimp only [p]
        compute_degree!
      intro h0
      have hle : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      omega
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root p hp_deg
    have hu_eq : u ^ 2 - z * u + 1 = 0 := by simpa [p] using hu
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_eq
    have hz_u : z = 2 * joukowsky u := by
      rw [joukowsky_def]
      field_simp [hu_ne]
      linear_combination -hu_eq
    have hnorm_u : ‖u‖ = 1 := by
      by_contra hne
      let w : ℂ := if 1 < ‖u‖ then u else u⁻¹
      have hw_ne : w ≠ 0 := by
        dsimp only [w]
        split_ifs <;> simp [hu_ne]
      have hw_gt : 1 < ‖w‖ := by
        dsimp only [w]
        split_ifs with hlt
        · exact hlt
        · have hlt' : ‖u‖ < 1 := lt_of_le_of_ne (le_of_not_gt hlt) hne
          rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hu_ne)]
          exact hlt'
      have hz_w : z = 2 * joukowsky w := by
        dsimp only [w]
        split_ifs
        · exact hz_u
        · rw [joukowsky_inv]; exact hz_u
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hw_gt).eventually_gt_atTop (C + 1))
      have hle := hC _ ⟨n, rfl⟩
      dsimp only at hle
      rw [hz_w, iterate_quadraticMap_neg_two_joukowsky hw_ne n, joukowsky_def] at hle
      have hmul2 :
          2 * ((w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹) / 2) = w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹ := by ring
      rw [hmul2] at hle
      have hinv_le : ‖(w ^ (2 ^ n))⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hw_gt.le)
      have htri := norm_add_le (w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹) (-(w ^ (2 ^ n))⁻¹)
      rw [add_neg_cancel_right, norm_neg, norm_pow] at htri
      have hpow_le : ‖w‖ ^ n ≤ ‖w‖ ^ (2 ^ n) :=
        pow_le_pow_right₀ hw_gt.le (Nat.lt_two_pow_self (n := n)).le
      have hgt := hn n le_rfl
      linarith
    have hj_mem : joukowsky u ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      rw [← image_joukowsky_sphere_one]
      exact ⟨u, mem_sphere_zero_iff_norm.mpr hnorm_u, rfl⟩
    obtain ⟨t, ht, htu⟩ := hj_mem
    refine ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [hz_u, ← htu]
    push_cast
    ring
  · rintro ⟨x, hx, rfl⟩
    have hx2 : (x / 2 : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 :=
      ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by push_cast; ring⟩
    rw [← image_joukowsky_sphere_one] at hx2
    obtain ⟨w, hw_sph, hw_eq⟩ := hx2
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    have hcoe_eq : (x : ℂ) = 2 * joukowsky w := by
      rw [hw_eq]
      ring
    refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hcoe_eq, iterate_quadraticMap_neg_two_joukowsky hw_ne n, joukowsky_def]
    have hmul2 :
        2 * ((w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹) / 2) = w ^ (2 ^ n) + (w ^ (2 ^ n))⁻¹ := by ring
    rw [hmul2]
    have hwn : ‖w ^ (2 ^ n)‖ = 1 := by rw [norm_pow, hw_norm, one_pow]
    have hwinv : ‖(w ^ (2 ^ n))⁻¹‖ = 1 := by rw [norm_inv, hwn, inv_one]
    linarith [norm_add_le (w ^ (2 ^ n)) (w ^ (2 ^ n))⁻¹]

/-- The Julia set $J(Q_{-2})$ of the Chebyshev polynomial $Q_{-2}(z) = z^2 - 2$ equals its
filled Julia set $[-2, 2]$. -/
theorem juliaSet_quadraticMap_neg_two :
    Dynamics.juliaSet (quadraticMap (-2)) = Complex.ofReal '' Set.Icc (-2 : ℝ) 2 := by
  have heval : Dynamics.juliaSet (quadraticMap (-2)) =
      Dynamics.juliaSet (quadraticPoly (-2)).eval := by
    rw [eval_quadraticPoly_eq_quadraticMap]
  rw [heval, Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet
    (by simp [natDegree_quadraticPoly]), filledJuliaSet_quadraticPoly_neg_two]
  have hclosed : IsClosed (Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hint : interior (Complex.ofReal '' Set.Icc (-2 : ℝ) 2) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hw_mem : z + (ε / 2 : ℝ) * Complex.I ∈ Complex.ofReal '' Set.Icc (-2 : ℝ) 2 :=
      interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε))
    obtain ⟨t, _, ht⟩ := hw_mem
    obtain ⟨s, _, rfl⟩ := interior_subset hz
    have him := congrArg Complex.im ht
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
    linarith
  rw [frontier, hclosed.closure_eq, hint, sdiff_empty]

/-- Combined under standard Lean axioms Mandelbrot and Böttcher witness suite: $z^2$ ($J(Q_0) =
  \mathbb{S}^1$)
vs. $z^2 - 3$ (Cantor) vs. $z^2 - 2$ ($K(Q_{-2}) = J(Q_{-2}) = [-2, 2]$), non-identity Böttcher
germ for $z^2 + z^3$, $(1 : \mathbb{C}) \notin \mathcal{M}$ vs. $0, -1, \mathrm{i}, 1/4, -2 \in
\mathcal{M}$, and parabolic-versus-PCF contrasts ($1/4$ vs. $-1, -2$). -/
theorem boettcher_mandelbrot_witnesses :
    (IsConnected (quadraticPoly 0).filledJuliaSet ∧
      ¬ Descriptive.IsCantorSet (quadraticPoly 0).filledJuliaSet ∧
      Dynamics.juliaSet (quadraticMap 0) = Metric.sphere (0 : ℂ) 1) ∧
    (Descriptive.IsCantorSet (quadraticPoly (-3)).filledJuliaSet ∧
      Nonempty ((quadraticPoly (-3)).filledJuliaSet ≃ₜ (ℕ → Bool)) ∧
      ¬ IsConnected (quadraticPoly (-3)).filledJuliaSet) ∧
    ((quadraticPoly (-2)).filledJuliaSet = Complex.ofReal '' Set.Icc (-2 : ℝ) 2 ∧
      Dynamics.juliaSet (quadraticMap (-2)) = Complex.ofReal '' Set.Icc (-2 : ℝ) 2) ∧
    (∃ φ : ℂ → ℂ, Dynamics.IsBoettcherCoord (fun w : ℂ ↦ w ^ 2 + w ^ 3) φ 0 2 ∧
      deriv φ 0 = 1 ∧ ¬ (φ =ᶠ[𝓝 (0 : ℂ)] id)) ∧
    ((1 : ℂ) ∉ mandelbrotSet ∧ Descriptive.IsCantorSet (quadraticPoly 1).filledJuliaSet) ∧
    ((0 : ℂ) ∈ mandelbrotSet ∧ (-1 : ℂ) ∈ mandelbrotSet ∧ Complex.I ∈ mandelbrotSet ∧
      (1 / 4 : ℂ) ∈ mandelbrotSet ∧ (-2 : ℂ) ∈ mandelbrotSet) ∧
    ((1 / 4 : ℂ).IsParabolicQuadratic ∧ ¬ (1 / 4 : ℂ).IsPostcriticallyFiniteQuadratic ∧
      (1 / 4 : ℂ) ∈ frontier mandelbrotSet) ∧
    ((-1 : ℂ).IsPostcriticallyFiniteQuadratic ∧ ¬ (-1 : ℂ).IsParabolicQuadratic ∧
      (-1 : ℂ) ∈ periodTwoBulb) ∧
    ((-2 : ℂ).IsPostcriticallyFiniteQuadratic ∧ ¬ (-2 : ℂ).IsParabolicQuadratic ∧
      (-2 : ℂ) ∈ frontier mandelbrotSet) := by
  have hu := unicritical_dichotomy_witnesses_and_sharpness
  rw [← quadraticPoly_eq_unicriticalPoly 0, ← quadraticPoly_eq_unicriticalPoly (-3)] at hu
  exact ⟨⟨hu.1.2.1, hu.1.2.2.2, juliaSet_quadraticMap_zero⟩,
    ⟨hu.2.1.2.1, hu.2.1.2.2.1, hu.2.1.2.2.2⟩,
    ⟨filledJuliaSet_quadraticPoly_neg_two, juliaSet_quadraticMap_neg_two⟩,
    Dynamics.exists_isBoettcherCoord_sq_add_cube_deriv_eq_one_and_not_eventuallyEq_id,
    ⟨notMem_mandelbrotSet_one,
      (isCantorSet_filledJuliaSet_quadraticPoly_iff_notMem_mandelbrotSet 1).mpr
        notMem_mandelbrotSet_one⟩,
    ⟨zero_mem_mandelbrotSet, periodTwoBulb_subset_mandelbrotSet neg_one_mem_periodTwoBulb,
      I_mem_mandelbrotSet, quarter_mem_mandelbrotSet, neg_two_mem_mandelbrotSet⟩,
    ⟨isParabolicQuadratic_quarter, not_isPostcriticallyFiniteQuadratic_quarter,
      quarter_mem_frontier_mandelbrotSet⟩,
    ⟨isPostcriticallyFiniteQuadratic_neg_one, not_isParabolicQuadratic_neg_one,
      neg_one_mem_periodTwoBulb⟩,
    ⟨isPostcriticallyFiniteQuadratic_neg_two, not_isParabolicQuadratic_neg_two,
      neg_two_mem_frontier_mandelbrotSet⟩⟩

end WitnessesAndSharpness

end Complex

end
