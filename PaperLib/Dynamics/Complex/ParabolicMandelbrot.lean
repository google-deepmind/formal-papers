module

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Postcritically Finite and Parabolic Quadratic Parameters

This module develops the parameter-plane theory of postcritically finite and parabolic quadratic
polynomials $Q_c(Z) = Z^2 + c$ and $q_c(z) = z^2 + c$ ($c \in \mathbb{C}$). We define
`Complex.IsPostcriticallyFiniteQuadratic` and `Complex.IsParabolicQuadratic`, bridge postcritical
finiteness to `Polynomial.IsPostcriticallyFinite`, establish Mandelbrot containment, ring
automorphism invariance under $\mathrm{Aut}_{\mathrm{ring}}(\mathbb{C})$, strict monotonicity of
the critical orbit for real parameters $r > 0$, the five-way characterization of parabolic
parameters (via minimal multipliers, `Dynamics.IsParabolicPeriodicPt`, unit-multiplier periodic
points, non-separability of $Q_c^{[n]}(Z) - Z$, and vanishing of
$\mathrm{discr}(Q_c^{[n]}(Z) - Z)$), and Fatou's parabolic critical-orbit theorem proving that
every parabolic cycle of $q_c$ attracts the critical point $0$, together with Mandelbrot
containment, mutual exclusion with attracting cycles (including $\mathcal{C}_1$ and
$\mathcal{B}_2$), parabolic cycle uniqueness, and concrete parameter witnesses.

## Main declarations

- `Complex.IsPostcriticallyFiniteQuadratic`,
  `Complex.isPostcriticallyFiniteQuadratic_iff_isPostcriticallyFinite`,
  `Complex.IsPostcriticallyFiniteQuadratic.mem_mandelbrotSet`,
  `Complex.iterate_quadraticMap_ringEquiv`,
  `Complex.isPostcriticallyFiniteQuadratic_map_ringEquiv_iff`,
  `Complex.strictMono_iterate_real_quadratic_of_pos`,
  `Complex.not_isPostcriticallyFiniteQuadratic_ofReal_of_pos`: postcritically finite quadratic
  parameters, polynomial bridge, Mandelbrot containment, ring-automorphism invariance, and real
  positivity exclusion.
- `Complex.IsParabolicQuadratic`, `Complex.isParabolicQuadratic_tfae`,
  `Complex.isParabolicQuadratic_iff_exists_isParabolicPeriodicPt`,
  `Complex.isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one`,
  `Complex.isParabolicQuadratic_iff_exists_not_separable`,
  `Complex.isParabolicQuadratic_iff_exists_discr_eq_zero`,
  `Complex.isParabolicQuadratic_map_ringEquiv_iff`: parabolic quadratic parameters, five-way
  characterization, and ring-automorphism invariance.
- `Complex.zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt`,
  `Complex.IsParabolicQuadratic.mem_mandelbrotSet`,
  `Complex.not_isParabolicQuadratic_of_isAttractingPeriodicPt`,
  `Complex.not_isParabolicQuadratic_of_mem_mainCardioid`,
  `Complex.not_isParabolicQuadratic_of_mem_periodTwoBulb`,
  `Complex.eq_iterate_of_isParabolicPeriodicPt_quadraticMap`: Fatou's parabolic critical-orbit
  theorem, Mandelbrot containment, hyperbolic exclusion, and parabolic cycle uniqueness.

## References

* Xavier Buff, Sarah Koch, *Totally real points in the Mandelbrot set*, arXiv:2211.15725 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Polynomial Set
open scoped Polynomial Real Topology

namespace Complex

/-! ### Postcritically finite quadratic parameters -/

section PostcriticallyFiniteQuadratic

/-- A complex parameter $c \in \mathbb{C}$ is a postcritically finite quadratic parameter if the
forward critical orbit $\{q_c^{[n]}(0) \mid n \in \mathbb{N}\}$ is finite. -/
def IsPostcriticallyFiniteQuadratic (c : ℂ) : Prop :=
  (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite

/-- Definitional unfolding of `Complex.IsPostcriticallyFiniteQuadratic`. -/
theorem isPostcriticallyFiniteQuadratic_def (c : ℂ) :
    c.IsPostcriticallyFiniteQuadratic =
      (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite := rfl

/-- Simp characterization of `Complex.IsPostcriticallyFiniteQuadratic`. -/
@[simp, grind =] theorem isPostcriticallyFiniteQuadratic_iff {c : ℂ} :
    c.IsPostcriticallyFiniteQuadratic ↔
      (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite := Iff.rfl

/-- Characterization of `Complex.IsPostcriticallyFiniteQuadratic` via finiteness of
$\{q_c^{[n]}(0) \mid n \ge 1\}$. -/
theorem isPostcriticallyFiniteQuadratic_iff_Ici_one_finite {c : ℂ} :
    c.IsPostcriticallyFiniteQuadratic ↔
      {z : ℂ | ∃ n ≥ 1, (quadraticMap c)^[n] 0 = z}.Finite := by
  have heq : Set.range (fun n : ℕ ↦ (quadraticMap c)^[n] 0) =
      insert (0 : ℂ) {z : ℂ | ∃ n ≥ 1, (quadraticMap c)^[n] 0 = z} := by
    ext z; simp only [mem_range, mem_insert_iff, mem_ofPred_eq]
    exact ⟨fun ⟨n, h⟩ ↦ h ▸ (Nat.eq_zero_or_pos n).imp
        (fun h0 ↦ by simp [h0]) (fun hn ↦ ⟨n, hn, rfl⟩),
      by rintro (rfl | ⟨n, _, rfl⟩); exacts [⟨0, rfl⟩, ⟨n, rfl⟩]⟩
  rw [isPostcriticallyFiniteQuadratic_def, heq, Set.finite_insert]

/-- Bridge between `Complex.IsPostcriticallyFiniteQuadratic` and
`Polynomial.IsPostcriticallyFinite` on `Complex.quadraticPoly c`. -/
theorem isPostcriticallyFiniteQuadratic_iff_isPostcriticallyFinite {c : ℂ} :
    c.IsPostcriticallyFiniteQuadratic ↔ (quadraticPoly c).IsPostcriticallyFinite := by
  have hpost : (quadraticPoly c).postCriticalSet =
      {z : ℂ | ∃ n ≥ 1, (quadraticMap c)^[n] 0 = z} := by
    ext z; simp [Polynomial.mem_postCriticalSet]
  rw [isPostcriticallyFiniteQuadratic_iff_Ici_one_finite, Polynomial.isPostcriticallyFinite_iff,
    hpost]

/-- Every postcritically finite quadratic parameter belongs to the Mandelbrot set $\mathcal{M}$. -/
theorem IsPostcriticallyFiniteQuadratic.mem_mandelbrotSet {c : ℂ}
    (hc : c.IsPostcriticallyFiniteQuadratic) : c ∈ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff, Polynomial.mem_filledJuliaSet_iff, eval_quadraticPoly_eq_quadraticMap]
  exact hc.isBounded

/-- Every ring automorphism $\sigma \in \mathrm{Aut}_{\mathrm{ring}}(\mathbb{C})$ commutes with
iteration of `Complex.quadraticMap`: $q_{\sigma(c)}^{[n]}(\sigma(z)) = \sigma(q_c^{[n]}(z))$. -/
theorem iterate_quadraticMap_ringEquiv (σ : ℂ ≃+* ℂ) (c z : ℂ) (n : ℕ) :
    (quadraticMap (σ c))^[n] (σ z) = σ ((quadraticMap c)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [quadraticMap_def]

/-- `Complex.IsPostcriticallyFiniteQuadratic` is preserved under ring automorphisms of
$\mathbb{C}$. -/
theorem IsPostcriticallyFiniteQuadratic.map_ringEquiv {c : ℂ}
    (hc : c.IsPostcriticallyFiniteQuadratic) (σ : ℂ ≃+* ℂ) :
    (σ c).IsPostcriticallyFiniteQuadratic := by
  rw [isPostcriticallyFiniteQuadratic_def]
  refine (hc.image σ).subset ?_; rintro _ ⟨n, rfl⟩
  exact ⟨(quadraticMap c)^[n] 0, ⟨n, rfl⟩,
    by simpa using (iterate_quadraticMap_ringEquiv σ c 0 n).symm⟩

/-- Ring-automorphism invariance equivalence for `Complex.IsPostcriticallyFiniteQuadratic`. -/
theorem isPostcriticallyFiniteQuadratic_map_ringEquiv_iff (σ : ℂ ≃+* ℂ) {c : ℂ} :
    (σ c).IsPostcriticallyFiniteQuadratic ↔ c.IsPostcriticallyFiniteQuadratic :=
  ⟨fun h ↦ by simpa using h.map_ringEquiv σ.symm, fun h ↦ h.map_ringEquiv σ⟩

/-- For every real parameter $r > 0$, the real quadratic critical orbit
$n \mapsto (x \mapsto x^2 + r)^{[n]}(0)$ is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_iterate_real_quadratic_of_pos {r : ℝ} (hr : 0 < r) :
    StrictMono fun n : ℕ ↦ (fun x : ℝ ↦ x ^ 2 + r)^[n] 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + r
  have hnonneg : ∀ n : ℕ, 0 ≤ f^[n] 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n _ => rw [Function.iterate_succ_apply']; dsimp only [f]; positivity
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero => simpa [f] using hr
  | succ n ih =>
    conv_lhs => rw [Function.iterate_succ_apply']
    conv_rhs => rw [Function.iterate_succ_apply']
    exact (add_lt_add_iff_right r).mpr (pow_lt_pow_left₀ ih (hnonneg n) two_ne_zero)

/-- No positive real parameter $r > 0$ defines a postcritically finite quadratic polynomial. -/
theorem not_isPostcriticallyFiniteQuadratic_ofReal_of_pos {r : ℝ} (hr : 0 < r) :
    ¬ ((r : ℂ)).IsPostcriticallyFiniteQuadratic := by
  rw [isPostcriticallyFiniteQuadratic_def, ← Set.Infinite]
  have hiter : ∀ n : ℕ, (quadraticMap (r : ℂ))^[n] 0 =
      (((fun x : ℝ ↦ x ^ 2 + r)^[n] 0 : ℝ) : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, quadraticMap_def]
      push_cast; rfl
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  rw [hiter m, hiter n] at hmn
  exact (strictMono_iterate_real_quadratic_of_pos hr).injective (Complex.ofReal_injective hmn)

/-- Positive witness for `Complex.IsPostcriticallyFiniteQuadratic`: $c = 0$. -/
theorem isPostcriticallyFiniteQuadratic_zero : (0 : ℂ).IsPostcriticallyFiniteQuadratic := by
  rw [isPostcriticallyFiniteQuadratic_def]
  refine (Set.finite_singleton (0 : ℂ)).subset ?_; rintro _ ⟨n, rfl⟩; simp only [mem_singleton_iff]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, quadraticMap_zero_right]

/-- Positive witness for `Complex.IsPostcriticallyFiniteQuadratic`: $c = -1$ (the basilica). -/
theorem isPostcriticallyFiniteQuadratic_neg_one : (-1 : ℂ).IsPostcriticallyFiniteQuadratic := by
  rw [isPostcriticallyFiniteQuadratic_def]
  let S : Set ℂ := {0, -1}
  have horb : ∀ n : ℕ, (quadraticMap (-1))^[n] 0 ∈ S := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h, quadraticMap_zero_right]; exact Or.inr rfl
      · rw [Set.mem_singleton_iff.mp h, quadraticMap_def]; norm_num; exact Or.inl rfl
  refine S.toFinite.subset ?_; rintro _ ⟨n, rfl⟩; exact horb n

/-- Positive witness for `Complex.IsPostcriticallyFiniteQuadratic`: $c = -2$ (the Chebyshev tip). -/
theorem isPostcriticallyFiniteQuadratic_neg_two : (-2 : ℂ).IsPostcriticallyFiniteQuadratic := by
  rw [isPostcriticallyFiniteQuadratic_def]
  let S : Set ℂ := {0, -2, 2}
  have horb : ∀ n : ℕ, (quadraticMap (-2))^[n] 0 ∈ S := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h
      · rw [h, quadraticMap_zero_right]; exact Or.inr (Or.inl rfl)
      · rw [h, quadraticMap_def]; refine Or.inr (Or.inr ?_); norm_num
      · rw [Set.mem_singleton_iff.mp h, quadraticMap_def]; refine Or.inr (Or.inr ?_); norm_num
  refine S.toFinite.subset ?_; rintro _ ⟨n, rfl⟩; exact horb n

/-- Negative witness for `Complex.IsPostcriticallyFiniteQuadratic`: $c = 1$. -/
theorem not_isPostcriticallyFiniteQuadratic_one : ¬ (1 : ℂ).IsPostcriticallyFiniteQuadratic := by
  simpa using not_isPostcriticallyFiniteQuadratic_ofReal_of_pos (r := 1) one_pos

/-- Negative witness for `Complex.IsPostcriticallyFiniteQuadratic`: $c = 1 / 4$. -/
theorem not_isPostcriticallyFiniteQuadratic_quarter :
    ¬ (1 / 4 : ℂ).IsPostcriticallyFiniteQuadratic := by
  simpa using not_isPostcriticallyFiniteQuadratic_ofReal_of_pos (r := 1 / 4) (by positivity)

end PostcriticallyFiniteQuadratic

/-! ### Parabolic quadratic parameters and five-way equivalence -/

section ParabolicQuadratic

/-- A complex parameter $c \in \mathbb{C}$ is a parabolic quadratic parameter if $q_c$ admits a
periodic point whose minimal-period multiplier is a root of unity. -/
def IsParabolicQuadratic (c : ℂ) : Prop :=
  ∃ z ∈ Function.periodicPts (quadraticMap c),
    ∃ m : ℕ, 0 < m ∧ Dynamics.minimalMultiplier (quadraticMap c) z ^ m = 1

/-- Definitional unfolding of `Complex.IsParabolicQuadratic`. -/
theorem isParabolicQuadratic_def (c : ℂ) :
    c.IsParabolicQuadratic =
      (∃ z ∈ Function.periodicPts (quadraticMap c),
        ∃ m : ℕ, 0 < m ∧ Dynamics.minimalMultiplier (quadraticMap c) z ^ m = 1) := rfl

/-- Simp characterization of `Complex.IsParabolicQuadratic`. -/
@[simp, grind =] theorem isParabolicQuadratic_iff {c : ℂ} :
    c.IsParabolicQuadratic ↔
      ∃ z ∈ Function.periodicPts (quadraticMap c),
        ∃ m : ℕ, 0 < m ∧ Dynamics.minimalMultiplier (quadraticMap c) z ^ m = 1 := Iff.rfl

private lemma deriv_iterate_of_isFixedPt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hfix : Function.IsFixedPt f z) (m : ℕ) : deriv (f^[m]) z = deriv f z ^ m := by
  rw [Dynamics.deriv_iterate_eq_prod fun k _ ↦ by rw [(hfix.iterate k).eq]; exact hf]
  simp_rw [(hfix.iterate _).eq]; simp

private lemma monic_polyIterate_quadraticPoly_sub_X (c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ((quadraticPoly c).polyIterate n - Polynomial.X).Monic := by
  have hmon : ∀ k : ℕ, ((quadraticPoly c).polyIterate k).Monic := fun k ↦ by
    induction k with
    | zero => exact monic_X
    | succ k ih =>
      rw [Polynomial.polyIterate_succ]
      exact (monic_quadraticPoly c).comp ih (by
        rw [natDegree_polyIterate, natDegree_quadraticPoly]; exact pow_ne_zero k two_ne_zero)
  refine (hmon n).sub_of_left ?_
  rw [degree_X, degree_eq_natDegree (hmon n).ne_zero, natDegree_polyIterate,
    natDegree_quadraticPoly]
  exact_mod_cast (lt_of_lt_of_le one_lt_two (Nat.pow_le_pow_right two_pos hn))

private lemma eval_derivative_polyIterate_quadraticPoly_sub_X (c : ℂ) (n : ℕ) (z : ℂ) :
    ((quadraticPoly c).polyIterate n - Polynomial.X).derivative.eval z =
      deriv ((quadraticMap c)^[n]) z - 1 := by
  let H : ℂ[X] := (quadraticPoly c).polyIterate n - Polynomial.X
  have hfun : H.eval = fun w : ℂ ↦ (quadraticMap c)^[n] w - w := by
    ext w; simp [H, Polynomial.eval_polyIterate]
  exact (H.hasDerivAt z).unique
    (hfun ▸ (((differentiable_quadraticMap c).iterate n z).hasDerivAt).sub (hasDerivAt_id z))

/-- Equivalence between `Complex.IsParabolicQuadratic` and existence of a parabolic periodic point
`Dynamics.IsParabolicPeriodicPt` of `Complex.quadraticMap c`. -/
theorem isParabolicQuadratic_iff_exists_isParabolicPeriodicPt {c : ℂ} :
    c.IsParabolicQuadratic ↔
      ∃ n : ℕ, ∃ z : ℂ, Dynamics.IsParabolicPeriodicPt (quadraticMap c) n z := by
  constructor
  · rintro ⟨z, hz_per, m, hm, hpow⟩
    let p : ℕ := Function.minimalPeriod (quadraticMap c) z
    refine ⟨p, z, Function.minimalPeriod_pos_iff_mem_periodicPts.mpr hz_per,
      Function.isPeriodicPt_minimalPeriod (quadraticMap c) z,
      ((differentiable_quadraticMap c).iterate p) z, m, hm, ?_⟩
    simpa [Dynamics.minimalMultiplier_def, Dynamics.periodicMultiplier_def, p] using hpow
  · rintro ⟨n, z, hn, hfix, _, m, hm, hpow⟩
    have hz_per : z ∈ Function.periodicPts (quadraticMap c) := ⟨n, hn, hfix⟩
    obtain ⟨k, hnk⟩ := Function.IsPeriodicPt.minimalPeriod_dvd hfix
    let p : ℕ := Function.minimalPeriod (quadraticMap c) z
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk; · simp at hnk; omega
      exact hk
    have hd_eq : deriv ((quadraticMap c)^[n]) z =
        Dynamics.minimalMultiplier (quadraticMap c) z ^ k := by
      rw [hnk, Function.iterate_mul, deriv_iterate_of_isFixedPt
        (((differentiable_quadraticMap c).iterate p) z)
        (Function.isPeriodicPt_minimalPeriod (quadraticMap c) z) k]; rfl
    exact ⟨z, hz_per, k * m, Nat.mul_pos hk_pos hm, by rw [pow_mul, ← hd_eq, hpow]⟩

/-- Equivalence between `Complex.IsParabolicQuadratic` and existence of a periodic point of period
$n \ge 1$ with multiplier $1$. -/
theorem isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one {c : ℂ} :
    c.IsParabolicQuadratic ↔
      ∃ n ≥ 1, ∃ z : ℂ, Function.IsPeriodicPt (quadraticMap c) n z ∧
        deriv ((quadraticMap c)^[n]) z = 1 := by
  rw [isParabolicQuadratic_iff_exists_isParabolicPeriodicPt]
  constructor
  · rintro ⟨p, z, hp, hfix, _, m, hm, hpow⟩
    refine ⟨p * m, Nat.mul_pos hp hm, z, ?_, ?_⟩
    · change ((quadraticMap c)^[p * m]) z = z; rw [Function.iterate_mul]; exact (hfix.iterate m).eq
    · rw [Function.iterate_mul,
        deriv_iterate_of_isFixedPt (((differentiable_quadraticMap c).iterate p) z) hfix m, hpow]
  · rintro ⟨n, hn, z, hper, hd1⟩
    exact ⟨n, z, hn, hper, ((differentiable_quadraticMap c).iterate n) z, 1, zero_lt_one,
      by rw [pow_one, hd1]⟩

/-- Equivalence between `Complex.IsParabolicQuadratic` and non-separability of $Q_c^{[n]}(X) - X$
for some $n \ge 1$. -/
theorem isParabolicQuadratic_iff_exists_not_separable {c : ℂ} :
    c.IsParabolicQuadratic ↔
      ∃ n ≥ 1, ¬ ((quadraticPoly c).polyIterate n - Polynomial.X).Separable := by
  rw [isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
  let H : ℂ[X] := (quadraticPoly c).polyIterate n - Polynomial.X
  have hH_mon : H.Monic := monic_polyIterate_quadraticPoly_sub_X c hn
  constructor
  · rintro ⟨z, hper, hd1⟩ hsep
    rcases (hsep : IsCoprime H H.derivative) with ⟨u, v, huv⟩
    have hHz : H.eval z = 0 := by simp [H, Polynomial.eval_polyIterate, hper.eq]
    have hH'z : H.derivative.eval z = 0 := by
      rw [eval_derivative_polyIterate_quadraticPoly_sub_X, hd1, sub_self]
    have h1 := congrArg (Polynomial.eval z) huv
    rw [eval_add, eval_mul, eval_mul, hHz, hH'z, mul_zero, mul_zero, add_zero, eval_one] at h1
    exact zero_ne_one h1
  · intro hnot_sep
    let g : ℂ[X] := EuclideanDomain.gcd H H.derivative
    have hg_not_unit : ¬ IsUnit g := fun hu ↦ hnot_sep (EuclideanDomain.gcd_isUnit_iff.mp hu)
    have hg_ne_zero : g ≠ 0 := fun hg0 ↦
      hH_mon.ne_zero (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_left H H.derivative))
    have hg_deg_pos : 0 < g.degree := by
      by_contra hle; push Not at hle
      rw [Polynomial.eq_C_of_degree_le_zero hle] at hg_not_unit hg_ne_zero
      exact hg_not_unit (isUnit_C.mpr (IsUnit.mk0 _ (C_ne_zero.mp hg_ne_zero)))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hg_deg_pos.ne'
    have hHz := eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left H H.derivative) hz
    have hH'z := eval_eq_zero_of_dvd_of_eval_eq_zero
      (EuclideanDomain.gcd_dvd_right H H.derivative) hz
    simp only [H, eval_sub, Polynomial.eval_polyIterate, eval_quadraticPoly, eval_X,
      sub_eq_zero] at hHz
    exact ⟨z, hHz, by rwa [eval_derivative_polyIterate_quadraticPoly_sub_X, sub_eq_zero] at hH'z⟩

/-- Equivalence between `Complex.IsParabolicQuadratic` and vanishing of the discriminant
$\mathrm{discr}(Q_c^{[n]}(X) - X) = 0$ for some $n \ge 1$. -/
theorem isParabolicQuadratic_iff_exists_discr_eq_zero {c : ℂ} :
    c.IsParabolicQuadratic ↔
      ∃ n ≥ 1, ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0 := by
  rw [isParabolicQuadratic_iff_exists_not_separable]
  refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
  rw [← (monic_polyIterate_quadraticPoly_sub_X c hn).discr_ne_zero_iff, not_not]

/-- Five-way equivalence characterizing parabolic quadratic parameters $c \in \mathbb{C}$. -/
theorem isParabolicQuadratic_tfae (c : ℂ) :
    List.TFAE [c.IsParabolicQuadratic,
      ∃ n : ℕ, ∃ z : ℂ, Dynamics.IsParabolicPeriodicPt (quadraticMap c) n z,
      ∃ n ≥ 1, ∃ z : ℂ, Function.IsPeriodicPt (quadraticMap c) n z ∧
        deriv ((quadraticMap c)^[n]) z = 1,
      ∃ n ≥ 1, ¬ ((quadraticPoly c).polyIterate n - Polynomial.X).Separable,
      ∃ n ≥ 1, ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0] := by
  tfae_have 1 ↔ 2 := isParabolicQuadratic_iff_exists_isParabolicPeriodicPt
  tfae_have 1 ↔ 3 := isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one
  tfae_have 1 ↔ 4 := isParabolicQuadratic_iff_exists_not_separable
  tfae_have 1 ↔ 5 := isParabolicQuadratic_iff_exists_discr_eq_zero
  tfae_finish

private lemma deriv_iterate_quadraticMap_ringEquiv (σ : ℂ ≃+* ℂ) (c z : ℂ) (n : ℕ) :
    deriv ((quadraticMap (σ c))^[n]) (σ z) = σ (deriv ((quadraticMap c)^[n]) z) := by
  rw [Dynamics.deriv_iterate_eq_prod fun _ _ ↦ differentiableAt_quadraticMap _ _,
    Dynamics.deriv_iterate_eq_prod fun _ _ ↦ differentiableAt_quadraticMap _ _, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [deriv_quadraticMap, deriv_quadraticMap, iterate_quadraticMap_ringEquiv, map_mul, map_ofNat]

/-- `Complex.IsParabolicQuadratic` is preserved under ring automorphisms of $\mathbb{C}$. -/
theorem IsParabolicQuadratic.map_ringEquiv {c : ℂ} (hc : c.IsParabolicQuadratic)
    (σ : ℂ ≃+* ℂ) : (σ c).IsParabolicQuadratic := by
  rw [isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one] at hc ⊢
  obtain ⟨n, hn, z, hper, hd1⟩ := hc
  refine ⟨n, hn, σ z, ?_, by rw [deriv_iterate_quadraticMap_ringEquiv, hd1, map_one]⟩
  change (quadraticMap (σ c))^[n] (σ z) = σ z; rw [iterate_quadraticMap_ringEquiv, hper.eq]

/-- Ring-automorphism invariance equivalence for `Complex.IsParabolicQuadratic`. -/
theorem isParabolicQuadratic_map_ringEquiv_iff (σ : ℂ ≃+* ℂ) {c : ℂ} :
    (σ c).IsParabolicQuadratic ↔ c.IsParabolicQuadratic :=
  ⟨fun h ↦ by simpa using h.map_ringEquiv σ.symm, fun h ↦ h.map_ringEquiv σ⟩

end ParabolicQuadratic

/-! ### Fatou's parabolic critical-orbit theorem, hyperbolic exclusion, and cycle uniqueness -/

section FatouParabolicCriticalOrbit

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
  have hsub : Tendsto (fun n : ℕ ↦ ‖((quadraticMap c)^[p])^[n] z‖) atTop atTop :=
    (hesc.comp (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hp) tendsto_id)).congr
      fun n ↦ by simp [Function.iterate_mul]
  exact not_tendsto_nhds_of_tendsto_atTop hsub _ hzj.norm

private lemma exists_quadratic_step_lift_ball {c c₀ : ℂ} {A : Set ℂ}
    (hpre : quadraticMap c ⁻¹' A = A) (hc_not : c ∉ A) {r : ℝ} (hr : 0 < r) (w : ℂ)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball c₀ r)) (hg_maps : MapsTo g (ball c₀ r) A)
    (hg0 : g c₀ = quadraticMap c w) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball c₀ r) ∧ MapsTo s (ball c₀ r) A ∧ s c₀ = w ∧
      ∀ u ∈ ball c₀ r, quadraticMap c (s u) = g u := by
  have hsc : IsSimplyConnected (ball c₀ r) := by
    have : ContractibleSpace (ball c₀ r) :=
      Convex.contractibleSpace (convex_ball c₀ r) (Metric.nonempty_ball.mpr hr)
    exact SimplyConnectedSpace.ofContractible _
  have hh_ne : (0 : ℂ) ∉ (fun u ↦ g u - c) '' ball c₀ r := by
    rintro ⟨u, hu, hu0⟩; exact hc_not (sub_eq_zero.mp hu0 ▸ hg_maps hu)
  obtain ⟨f, hf_diff, hf_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball (hg_diff.sub_const c) hh_ne two_ne_zero
  have hf0_sq : f c₀ ^ 2 = w ^ 2 := by
    have h0 := hf_sq (mem_ball_self hr); dsimp only at h0
    rwa [hg0, quadraticMap_def, add_sub_cancel_right] at h0
  have hq_eq : ∀ u ∈ ball c₀ r, quadraticMap c (f u) = g u := fun u hu ↦ by
    have h := hf_sq hu; dsimp only at h; rw [quadraticMap_def, h, sub_add_cancel]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf0_sq with hf0 | hf0
  · refine ⟨f, hf_diff, fun u hu ↦ (Set.ext_iff.mp hpre (f u)).mp ?_, hf0, hq_eq⟩
    change quadraticMap c (f u) ∈ A; rw [hq_eq u hu]; exact hg_maps hu
  · have hq_neg : ∀ u ∈ ball c₀ r, quadraticMap c (-f u) = g u := fun u hu ↦ by
      rw [quadraticMap_def, neg_sq, ← quadraticMap_def, hq_eq u hu]
    refine ⟨fun u ↦ -f u, hf_diff.neg, fun u hu ↦ (Set.ext_iff.mp hpre (-f u)).mp ?_,
      by dsimp only; rw [hf0, neg_neg], hq_neg⟩
    change quadraticMap c (-f u) ∈ A; rw [hq_neg u hu]; exact hg_maps hu

private lemma exists_quadratic_iterate_lift_ball {c c₀ z₀ : ℂ} {A : Set ℂ}
    (hpre : quadraticMap c ⁻¹' A = A) (hc_not : c ∉ A) {r : ℝ} (hr : 0 < r) :
    ∀ (m : ℕ) {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball c₀ r) → MapsTo g (ball c₀ r) A →
        g c₀ = (quadraticMap c)^[m] z₀ →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c₀ r) ∧ MapsTo h (ball c₀ r) A ∧ h c₀ = z₀ ∧
        ∀ u ∈ ball c₀ r, (quadraticMap c)^[m] (h u) = g u
  | 0, g, hg_diff, hg_maps, hg0 => ⟨g, hg_diff, hg_maps, hg0, fun _ _ ↦ rfl⟩
  | m + 1, g, hg_diff, hg_maps, hg0 => by
    rw [Function.iterate_succ_apply'] at hg0
    obtain ⟨g₁, hg₁_diff, hg₁_maps, hg₁0, hg₁_eq⟩ :=
      exists_quadratic_step_lift_ball hpre hc_not hr ((quadraticMap c)^[m] z₀) hg_diff hg_maps hg0
    obtain ⟨h, hh_diff, hh_maps, hh0, hh_eq⟩ :=
      exists_quadratic_iterate_lift_ball hpre hc_not hr m hg₁_diff hg₁_maps hg₁0
    exact ⟨h, hh_diff, hh_maps, hh0, fun u hu ↦ by
      rw [Function.iterate_succ_apply', hh_eq u hu, hg₁_eq u hu]⟩

private lemma exists_petalNumber_of_tangent_ne_id {g : ℂ → ℂ} {z₀ : ℂ}
    (htan : Dynamics.IsTangentToIdentityAt g z₀) (hne : ¬ (g =ᶠ[𝓝 z₀] id)) :
    ∃ ν : ℕ, Dynamics.HasParabolicPetalNumber g z₀ ν := by
  have hsub_an : AnalyticAt ℂ (fun z ↦ g z - z) z₀ := htan.analyticAt.fun_sub analyticAt_id
  have hnot_top : analyticOrderAt (fun z ↦ g z - z) z₀ ≠ ⊤ := fun htop ↦
    hne ((analyticOrderAt_eq_top.mp htop).mono fun _ (h : g _ - _ = 0) ↦ sub_eq_zero.mp h)
  obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.mp hnot_top
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ g z - z) z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub_an]
    intro i hi; interval_cases i
    · simp [htan.isFixedPt.eq]
    · rw [iteratedDeriv_one]
      have hd : deriv (fun z ↦ g z - z) z₀ = deriv g z₀ - 1 := by
        simpa only [id_eq] using (htan.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id z₀)).deriv
      rw [hd, htan.deriv_eq_one, sub_self]
  rw [← hk₀] at hle; have hk₀_ge : 2 ≤ k₀ := Nat.cast_le.mp hle
  exact ⟨k₀ - 1, htan, by omega, by rw [← hk₀, show k₀ - 1 + 1 = k₀ by omega]⟩

private lemma cexp_neg_div_nat_log_pow {w : ℂ} (hw : w ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    (exp (-(log w / (ν : ℂ)))) ^ ν = w⁻¹ := by
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← exp_natCast_mul, show (ν : ℂ) * -(log w / (ν : ℂ)) = -log w by field_simp [hν_ne],
    exp_neg, exp_log hw]

private lemma norm_cexp_neg_div_nat_log {w : ℂ} (hw : w ≠ 0) (ν : ℕ) :
    ‖exp (-(log w / (ν : ℂ)))‖ = ‖w‖ ^ (-(1 / (ν : ℝ))) := by
  rw [norm_exp, show (-(log w / (ν : ℂ))).re = -(Real.log ‖w‖ / (ν : ℝ)) by
    simp [div_natCast_re, log_re], Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  congr 1; ring

private lemma exists_petal_germs_entire {f g : ℂ → ℂ} {z₀ a u : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    (hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1) :
    let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (z₀ + u * w)
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ ball (0 : ℂ) r,
      q w ∈ slitPlane ∧ ‖log (q w)‖ < 1 / (ν : ℝ) ∧ f (z₀ + u * w) - z₀ = u * w * q w ∧
      (w ≠ 0 → ‖(w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1‖ ≤ M * ‖w‖) := by
  intro q
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzu : AnalyticAt ℂ (fun w ↦ z₀ + u * w) 0 := by fun_prop
  let c_germ : ℂ → ℂ := fun w ↦ u ^ ν * g (z₀ + u * w)
  have hc_an : AnalyticAt ℂ c_germ 0 := analyticAt_const.fun_mul (hg.comp_of_eq hzu (by simp))
  have hc0 : c_germ 0 = -(ν : ℂ)⁻¹ := by
    dsimp only [c_germ]; rw [mul_zero, add_zero, hga]
    calc u ^ ν * a = -(ν : ℂ)⁻¹ * ((-(ν : ℂ) * a) * u ^ ν) := by
            rw [← mul_assoc, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hν_ne, one_mul, mul_comm]
      _ = -(ν : ℂ)⁻¹ := by rw [hu_pow, mul_one]
  have hq_eq : ∀ w : ℂ, q w = 1 + w ^ ν * c_germ w := fun w ↦ by dsimp only [q, c_germ]; ring
  have hq_an : AnalyticAt ℂ q 0 :=
    (analyticAt_const.fun_add ((analyticAt_id.fun_pow ν).fun_mul hc_an)).congr
      (Eventually.of_forall fun w ↦ (hq_eq w).symm)
  have hq0 : q 0 = 1 := by rw [hq_eq, zero_pow (by omega), zero_mul, add_zero]
  let S : ℂ → ℂ := fun w ↦ -c_germ w * ∑ j ∈ Finset.range ν, q w ^ j
  have hsum_an : ∀ k : ℕ, AnalyticAt ℂ (fun w ↦ ∑ j ∈ Finset.range k, q w ^ j) 0 := fun k ↦ by
    induction k with
    | zero => simpa using analyticAt_const
    | succ k ih => simpa only [Finset.sum_range_succ] using ih.fun_add (hq_an.fun_pow k)
  have hS_an : AnalyticAt ℂ S 0 := (hc_an.fun_neg).fun_mul (hsum_an ν)
  have hS0 : S 0 = 1 := by
    dsimp only [S]
    simp only [hq0, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hc0,
      neg_neg]
    exact inv_mul_cancel₀ hν_ne
  have hq_pow_S : ∀ w : ℂ, 1 - q w ^ ν = w ^ ν * S w := fun w ↦ by
    have hgeom := geom_sum_mul (q w) ν
    rw [show q w - 1 = w ^ ν * c_germ w by rw [hq_eq]; ring] at hgeom
    calc 1 - q w ^ ν = -((∑ j ∈ Finset.range ν, q w ^ j) * (w ^ ν * c_germ w)) := by
            rw [hgeom]; ring
      _ = w ^ ν * S w := by dsimp only [S]; ring
  let K₀ : ℂ → ℂ := fun w ↦ (S w - q w ^ ν) * (q w ^ ν)⁻¹
  have hK₀_an : AnalyticAt ℂ K₀ 0 :=
    (hS_an.fun_sub (hq_an.fun_pow ν)).fun_mul ((hq_an.fun_pow ν).inv (by simp [hq0]))
  have hK₀_0 : K₀ 0 = 0 := by simp [K₀, hS0, hq0]
  let K : ℂ → ℂ := dslope K₀ 0
  have hlim_log : Tendsto (fun w : ℂ ↦ ‖log (q w)‖) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_clog (hq0 ▸ one_mem_slitPlane)).norm.tendsto.comp hq_an.continuousAt
    simpa only [Function.comp_def, hq0, log_one, norm_zero] using h
  have hzu_tend : Tendsto (fun w ↦ z₀ + u * w) (𝓝 0) (𝓝 z₀) :=
    hzu.continuousAt.tendsto.mono_right (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hzu_tend.eventually hfg).and
      ((hq_an.continuousAt.eventually (isOpen_slitPlane.mem_nhds (hq0 ▸ one_mem_slitPlane))).and
        (((tendsto_order.mp hlim_log).2 (1 / (ν : ℝ)) (by positivity)).and
          ((hK₀_an.dslope 0).continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one ‖K 0‖))))))
  refine ⟨r, ‖K 0‖ + 1, hr, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨hfg_w, hslit, hlog, hK_lt⟩ := hball w hw
  have hfg_w' : f (z₀ + u * w) - (z₀ + u * w) =
      (z₀ + u * w - z₀) ^ (ν + 1) * g (z₀ + u * w) := hfg_w
  have hq_ne : q w ≠ 0 := slitPlane_ne_zero hslit
  refine ⟨hslit, hlog, ?_, fun hw_ne ↦ ?_⟩
  · calc f (z₀ + u * w) - z₀ = u * w + (f (z₀ + u * w) - (z₀ + u * w)) := by ring
      _ = u * w + (u * w) ^ (ν + 1) * g (z₀ + u * w) := by rw [hfg_w', add_sub_cancel_left]
      _ = u * w * q w := by dsimp only [q]; rw [pow_succ', mul_pow]; ring
  · have hden_ne : w ^ ν * q w ^ ν ≠ 0 := mul_ne_zero (pow_ne_zero ν hw_ne) (pow_ne_zero ν hq_ne)
    have hK₀_eq : K₀ w = w * K w := by simpa [K, hK₀_0] using (sub_smul_dslope K₀ 0 w).symm
    have hident : (w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1 = w * K w := by
      rw [← hK₀_eq]; apply mul_left_cancel₀ hden_ne
      have h1 : (w ^ ν * q w ^ ν) * (w ^ ν)⁻¹ = q w ^ ν := by
        rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero ν hw_ne), one_mul]
      calc (w ^ ν * q w ^ ν) * ((w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1)
          = 1 - q w ^ ν - w ^ ν * q w ^ ν := by
              rw [mul_sub, mul_sub, mul_inv_cancel₀ hden_ne, h1, mul_one]
        _ = w ^ ν * (S w - q w ^ ν) := by rw [hq_pow_S w]; ring
        _ = (w ^ ν * q w ^ ν) * K₀ w := by
              dsimp only [K₀]; rw [mul_comm (S w - q w ^ ν), ← mul_assoc, mul_assoc (w ^ ν),
                mul_inv_cancel₀ (pow_ne_zero ν hq_ne), mul_one]
    rw [hident, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg w)

private lemma wMap_exp_mul_of_pow_inv_eq {W FW Q : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hW_re : 0 < W.re) (hFW_re : 0 < FW.re) (hQ_slit : Q ∈ slitPlane)
    (hQ_log : ‖log Q‖ < 1 / (ν : ℝ))
    (hFW_eq : FW = ((exp (-(log W / (ν : ℂ)))) ^ ν * Q ^ ν)⁻¹) :
    exp (-(log FW / (ν : ℂ))) = exp (-(log W / (ν : ℂ))) * Q := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hW_ne : W ≠ 0 := fun h ↦ by simp [h] at hW_re
  have hFW_ne : FW ≠ 0 := fun h ↦ by simp [h] at hFW_re
  have hQ_exp : exp (log Q) = Q := exp_log (slitPlane_ne_zero hQ_slit)
  let α : ℂ := -(log W / (ν : ℂ)) + log Q
  let β : ℂ := -(log FW / (ν : ℂ))
  have h1α : (ν : ℂ) * α = -log W + (ν : ℂ) * log Q := by dsimp only [α]; field_simp [hν_ne]
  have h2β : (ν : ℂ) * β = -log FW := by dsimp only [β]; field_simp [hν_ne]
  have hexp_να : exp ((ν : ℂ) * α) = exp ((ν : ℂ) * β) := by
    rw [h1α, h2β, exp_add, exp_neg, exp_log hW_ne, exp_natCast_mul, hQ_exp, exp_neg, exp_log hFW_ne,
      hFW_eq, inv_inv, cexp_neg_div_nat_log_pow hW_ne hν]
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hexp_να
  have hW_arg : |W.arg| < π / 2 := abs_lt.mpr
    ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hW_re), arg_lt_pi_div_two_iff.mpr (Or.inl hW_re)⟩
  have hFW_arg : |FW.arg| < π / 2 := abs_lt.mpr
    ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hFW_re), arg_lt_pi_div_two_iff.mpr (Or.inl hFW_re)⟩
  have hQ_arg : |(ν : ℝ) * Q.arg| < π := by
    have harg_le : |Q.arg| ≤ ‖log Q‖ := by simpa only [log_im] using Complex.abs_im_le_norm (log Q)
    rw [abs_mul, abs_of_pos hν_pos]
    exact ((mul_le_mul_of_nonneg_left harg_le hν_pos.le).trans_lt
      (mul_lt_mul_of_pos_left hQ_log hν_pos)).trans
        (by rw [mul_one_div_cancel hν_pos.ne']; linarith [Real.two_le_pi])
  have hk0 : k = 0 := by
    have him := congrArg im hk; rw [h1α, h2β] at him
    have him' : -W.arg + (ν : ℝ) * Q.arg = -FW.arg + (k : ℝ) * (2 * π) := by
      simpa [log_im, mul_assoc] using him
    have htri1 := abs_add_le (FW.arg - W.arg) ((ν : ℝ) * Q.arg)
    rw [show FW.arg - W.arg + (ν : ℝ) * Q.arg =
      (-W.arg + (ν : ℝ) * Q.arg) - -FW.arg by ring] at htri1
    have hdiff_lt : |(-W.arg + (ν : ℝ) * Q.arg) - -FW.arg| < 2 * π := by
      linarith [abs_sub FW.arg W.arg]
    by_contra hk_ne
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have habs_eq : |(-W.arg + (ν : ℝ) * Q.arg) - -FW.arg| = |(k : ℝ)| * (2 * π) := by
      rw [show (-W.arg + (ν : ℝ) * Q.arg) - -FW.arg =
        (k : ℝ) * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  simp only [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  change exp β = exp (-(log W / (ν : ℂ))) * Q
  rw [← mul_left_cancel₀ hν_ne hk]; dsimp only [α]; rw [exp_add, hQ_exp]

private lemma exists_halfPlane_petal_chart_entire {f g : ℂ → ℂ} {z₀ a : ℂ} {ν : ℕ}
    (hf_ent : Differentiable ℂ f) (hf : Dynamics.HasParabolicPetalNumber f z₀ ν)
    (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) :
    ∃ (R M_w ε : ℝ) (u : ℂ) (ι F Φ : ℂ → ℂ),
      0 < R ∧ 0 ≤ M_w ∧ 0 < ε ∧ M_w * R ^ (-ε) < 1 / 2 ∧
      AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re} ∧
      (∀ W : ℂ, 0 < W.re → ‖ι W - z₀‖ = ‖u‖ * ‖W‖ ^ (-ε)) ∧
      (∀ W : ℂ, 0 < W.re → deriv ι W ≠ 0) ∧
      DifferentiableOn ℂ F {W : ℂ | R < W.re} ∧
      (∀ W : ℂ, R < W.re → ‖F W - W - 1‖ ≤ M_w * W.re ^ (-ε)) ∧
      (∀ W : ℂ, R < W.re → ι (F W) = f (ι W)) ∧
      Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re} ∧
      ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2 := by
  have hν : 1 ≤ ν := hf.one_le
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hna_ne : -(ν : ℂ) * a ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hν_ne) (hga ▸ hf.cofactor_ne_zero hg hfg)
  let u : ℂ := exp (-(log (-(ν : ℂ) * a) / (ν : ℂ)))
  have hu_ne : u ≠ 0 := exp_ne_zero _
  have hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1 := by
    dsimp only [u]; rw [cexp_neg_div_nat_log_pow hna_ne hν, mul_inv_cancel₀ hna_ne]
  let wMap : ℂ → ℂ := fun W ↦ exp (-(log W / (ν : ℂ)))
  let ι : ℂ → ℂ := fun W ↦ z₀ + u * wMap W
  let Wmap : ℂ → ℂ := fun z ↦ (-(ν : ℂ) * a * (z - z₀) ^ ν)⁻¹
  let F : ℂ → ℂ := fun W ↦ Wmap (f (ι W))
  let ε : ℝ := 1 / (ν : ℝ)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hι_an_pos : AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re} := fun W hW ↦
    analyticAt_const.fun_add (analyticAt_const.fun_mul
      ((((analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hW))).fun_div
        analyticAt_const hν_ne).fun_neg).cexp))
  have hw_pow : ∀ W : ℂ, 0 < W.re → (wMap W) ^ ν = W⁻¹ := fun W hW ↦
    cexp_neg_div_nat_log_pow (fun h ↦ by simp [h] at hW) hν
  have hw_norm : ∀ W : ℂ, 0 < W.re → ‖wMap W‖ = ‖W‖ ^ (-ε) := fun W hW ↦
    norm_cexp_neg_div_nat_log (fun h ↦ by simp [h] at hW) ν
  have hι_norm : ∀ W : ℂ, 0 < W.re → ‖ι W - z₀‖ = ‖u‖ * ‖W‖ ^ (-ε) := fun W hW ↦ by
    rw [show ι W - z₀ = u * wMap W from add_sub_cancel_left z₀ _, norm_mul, hw_norm W hW]
  have hι_deriv_ne : ∀ W : ℂ, 0 < W.re → deriv ι W ≠ 0 := fun W hW ↦ by
    have hW_ne : W ≠ 0 := fun h ↦ by simp [h] at hW
    have hd_exp : HasDerivAt wMap (wMap W * -(W⁻¹ / (ν : ℂ))) W := by
      simpa only [wMap] using
        (((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hW))).div_const
          (ν : ℂ)).fun_neg).cexp
    have hd_ι : HasDerivAt ι (u * (wMap W * -(W⁻¹ / (ν : ℂ)))) W := by
      simpa only [ι, zero_add] using (hasDerivAt_const W z₀).fun_add (hd_exp.const_mul u)
    rw [hd_ι.deriv]
    exact mul_ne_zero hu_ne (mul_ne_zero (exp_ne_zero _)
      (neg_ne_zero.mpr (div_ne_zero (inv_ne_zero hW_ne) hν_ne)))
  obtain ⟨r_w, M_w, hr_w, hMw_nonneg, hw_ball⟩ := exists_petal_germs_entire hν hg hga hfg hu_pow
  have ht_r : Tendsto (fun R : ℝ ↦ R ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε_pos
  have ht_M : Tendsto (fun R : ℝ ↦ M_w * R ^ (-ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht_r.const_mul M_w
  obtain ⟨R₀, hR₀_pos, hR₀_rw, hR₀_ME⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_order.mp ht_r).2 r_w hr_w).and
      ((tendsto_order.mp ht_M).2 (1 / 2) (by norm_num)))).exists
  have hw_mem_ball : ∀ W : ℂ, R₀ < W.re → wMap W ∈ ball (0 : ℂ) r_w := fun W hW ↦ by
    rw [mem_ball, dist_zero_right, hw_norm W (hR₀_pos.trans hW)]
    exact (Real.rpow_le_rpow_of_nonpos hR₀_pos (hW.le.trans (Complex.re_le_norm W))
      (neg_nonpos.mpr hε_pos.le)).trans_lt hR₀_rw
  let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (z₀ + u * w)
  have hFW_eq_wq : ∀ W : ℂ, R₀ < W.re → F W = (wMap W ^ ν * q (wMap W) ^ ν)⁻¹ := fun W hW ↦ by
    obtain ⟨_, _, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    dsimp only [F, Wmap, ι]; rw [hfz_w, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, hu_pow, one_mul]
  have hF_error : ∀ W : ℂ, R₀ < W.re → ‖F W - W - 1‖ ≤ M_w * W.re ^ (-ε) := fun W hW ↦ by
    have hWp : 0 < W.re := hR₀_pos.trans hW
    have h1 := (hw_ball (wMap W) (hw_mem_ball W hW)).2.2.2 (exp_ne_zero _)
    rw [← hFW_eq_wq W hW, hw_pow W hWp, inv_inv, hw_norm W hWp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hWp (Complex.re_le_norm W) (neg_nonpos.mpr hε_pos.le))
      hMw_nonneg)
  have hF_diff : DifferentiableOn ℂ F {W : ℂ | R₀ < W.re} := fun W hW ↦ by
    obtain ⟨hslit_w, _, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    have hfι_an := (hf_ent.analyticAt (ι W)).comp (hι_an_pos W (hR₀_pos.trans hW))
    have hfz_ne : f (ι W) - z₀ ≠ 0 := by
      dsimp only [ι]; rw [hfz_w]
      exact mul_ne_zero (mul_ne_zero hu_ne (exp_ne_zero _)) (slitPlane_ne_zero hslit_w)
    exact ((analyticAt_const.fun_mul ((hfι_an.fun_sub analyticAt_const).fun_pow ν)).inv
      (mul_ne_zero hna_ne (pow_ne_zero ν hfz_ne))).differentiableAt.differentiableWithinAt
  have hι_semiconj : ∀ W : ℂ, R₀ < W.re → ι (F W) = f (ι W) := fun W hW ↦ by
    have herr_half : ‖F W - W - 1‖ ≤ 1 / 2 := (hF_error W hW).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR₀_pos hW.le (neg_nonpos.mpr hε_pos.le))
        hMw_nonneg).trans hR₀_ME.le)
    have hFW_re : 0 < (F W).re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr_half)).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    obtain ⟨hslit, hlog_lt, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    have hexp_eq : wMap (F W) = wMap W * q (wMap W) :=
      wMap_exp_mul_of_pow_inv_eq hν (hR₀_pos.trans hW) hFW_re hslit hlog_lt (hFW_eq_wq W hW)
    calc ι (F W) = z₀ + u * wMap W * q (wMap W) := by dsimp only [ι]; rw [hexp_eq, mul_assoc]
      _ = f (ι W) := by dsimp only [ι]; rw [← hfz_w, add_sub_cancel]
  obtain ⟨R, Φ, hR_gt_R₀, hΦ_coord, _, hΦ_deriv⟩ :=
    Dynamics.exists_isAbelFatouCoordOn_halfPlane hR₀_pos hMw_nonneg hε_pos hF_diff hF_error
  have hR_pos : 0 < R := hR₀_pos.trans hR_gt_R₀
  have hR_ME : M_w * R ^ (-ε) < 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR₀_pos hR_gt_R₀.le (neg_nonpos.mpr hε_pos.le))
      hMw_nonneg).trans_lt hR₀_ME
  exact ⟨R, M_w, ε, u, ι, F, Φ, hR_pos, hMw_nonneg, hε_pos, hR_ME, hι_an_pos, hι_norm,
    hι_deriv_ne, hF_diff.mono fun _ hW ↦ hR_gt_R₀.trans hW,
    fun W hW ↦ hF_error W (hR_gt_R₀.trans hW),
    fun W hW ↦ hι_semiconj W (hR_gt_R₀.trans hW),
    hΦ_coord, fun W hW ↦ hΦ_deriv W hW⟩

private lemma tendsto_iterate_of_tendsto_iterate_mul {g : ℂ → ℂ} {z z₀ : ℂ} {r : ℕ}
    (hg : Continuous g) (hfix : Function.IsFixedPt g z₀) (hr : 0 < r)
    (htend : Tendsto (fun s : ℕ ↦ (g^[r])^[s] z) atTop (𝓝 z₀)) :
    Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 z₀) := by
  rw [Filter.tendsto_def]; intro U hU
  have hpre : ∀ t : Fin r, (g^[t.val]) ⁻¹' U ∈ 𝓝 z₀ := fun t ↦ by
    have hU' : U ∈ 𝓝 (g^[t.val] z₀) := by rwa [(hfix.iterate t.val).eq]
    exact (hg.iterate t.val).continuousAt.preimage_mem_nhds hU'
  obtain ⟨S, hS⟩ := Filter.mem_atTop_sets.mp (htend (Filter.iInter_mem.mpr hpre))
  refine Filter.mem_atTop_sets.mpr ⟨r * S, fun n hn ↦ ?_⟩
  let t : Fin r := ⟨n % r, Nat.mod_lt n hr⟩
  have hs_ge : S ≤ n / r := (Nat.mul_div_right S hr).symm.le.trans (Nat.div_le_div_right hn)
  have hmem := Set.mem_iInter.mp (hS (n / r) hs_ge) t
  change g^[t.val] ((g^[r])^[n / r] z) ∈ U at hmem
  rwa [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div] at hmem

private lemma norm_deriv_iterate_le_three_of_abelFatou {R : ℝ} {F Φ : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {W : ℂ | R < W.re})
    (hΦ_coord : Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re})
    (hΦ_deriv : ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2)
    {W₀ : ℂ} (hW₀ : R < W₀.re) (N : ℕ) :
    DifferentiableAt ℂ (F^[N]) W₀ ∧ ‖deriv (F^[N]) W₀‖ ≤ 3 := by
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hHR_open : IsOpen HR := isOpen_lt continuous_const Complex.continuous_re
  have hF_iter_diff : DifferentiableAt ℂ (F^[N]) W₀ := by
    induction N with
    | zero => exact differentiableAt_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact (hF_diff.differentiableAt (hHR_open.mem_nhds (hΦ_coord.mapsTo.iterate k hW₀))).comp
        W₀ ih
  refine ⟨hF_iter_diff, ?_⟩
  let W_N : ℂ := F^[N] W₀
  have hWN_HR : W_N ∈ HR := hΦ_coord.mapsTo.iterate N hW₀
  have hev_Φ : Φ ∘ F^[N] =ᶠ[𝓝 W₀] fun W ↦ Φ W + (N : ℂ) := by
    filter_upwards [hHR_open.mem_nhds hW₀] with W hW using hΦ_coord.iterate_apply hW N
  have hda_Φ0 := (hΦ_coord.analyticOnNhd W₀ hW₀).differentiableAt
  have hda_ΦN := (hΦ_coord.analyticOnNhd W_N hWN_HR).differentiableAt
  have heq_dΦ : deriv Φ W_N * deriv (F^[N]) W₀ = deriv Φ W₀ := by
    rw [← (hda_ΦN.hasDerivAt.comp W₀ hF_iter_diff.hasDerivAt).deriv, hev_Φ.deriv_eq,
      (hda_Φ0.hasDerivAt.add_const (N : ℂ)).deriv]
  have hΦ0_le : ‖deriv Φ W₀‖ ≤ 3 / 2 := by
    have htri := norm_add_le (deriv Φ W₀ - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith [hΦ_deriv W₀ hW₀]
  have hΦN_ge : 1 / 2 ≤ ‖deriv Φ W_N‖ := by
    have htri := norm_add_le (deriv Φ W_N) (1 - deriv Φ W_N)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at htri; linarith [hΦ_deriv W_N hWN_HR]
  have hprod : (1 / 2 : ℝ) * ‖deriv (F^[N]) W₀‖ ≤ 3 / 2 := by
    calc (1 / 2 : ℝ) * ‖deriv (F^[N]) W₀‖
        ≤ ‖deriv Φ W_N‖ * ‖deriv (F^[N]) W₀‖ := mul_le_mul_of_nonneg_right hΦN_ge (norm_nonneg _)
      _ = ‖deriv Φ W₀‖ := by rw [← norm_mul, heq_dΦ]
      _ ≤ 3 / 2 := hΦ0_le
  linarith

private lemma norm_deriv_petal_chart_le {c : ℂ} {A : Set ℂ} {R R_esc : ℝ} {ι F Φ : ℂ → ℂ}
    {m N : ℕ} (hR : 0 < R) (hResc : 0 < R_esc) (hN : 1 ≤ N)
    (hpre : quadraticMap c ⁻¹' A = A) (hmaps : MapsTo (quadraticMap c) A A) (h0_not : (0 : ℂ) ∉ A)
    (hc_not : c ∉ A) (hA_bdd : ∀ w ∈ A, ‖w‖ ≤ R_esc)
    (hι_an : AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re})
    (hF_diff : DifferentiableOn ℂ F {W : ℂ | R < W.re})
    (hΦ_coord : Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re})
    (hΦ_deriv : ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2)
    (hF_iter_re : ∀ W : ℂ, R < W.re → W.re + (N : ℝ) / 2 ≤ (F^[N] W).re)
    (hι_iter : ∀ W : ℂ, R < W.re → ι (F^[N] W) = (quadraticMap c)^[m * N] (ι W))
    (hι_maps : ∀ W : ℂ, R < W.re → ι W ∈ A) :
    ‖deriv ι ((R + 2 : ℝ) : ℂ)‖ ≤ 12 * R_esc / (N : ℝ) := by
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hHR_open : IsOpen HR := isOpen_lt continuous_const Complex.continuous_re
  let W₀ : ℂ := ((R + 2 : ℝ) : ℂ)
  have hW₀_HR : W₀ ∈ HR := by change R < W₀.re; simp [W₀]
  let W_N : ℂ := F^[N] W₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hball_HR : ball W_N ((N : ℝ) / 2) ⊆ HR := fun W hW ↦ by
    rw [mem_ball, dist_eq_norm] at hW
    have h1 := (abs_lt.mp ((Complex.abs_re_le_norm (W - W_N)).trans_lt hW)).1
    have h2 := hF_iter_re W₀ hW₀_HR
    have hW₀_re : W₀.re = R + 2 := by simp [W₀]
    change R < W.re; simp only [Complex.sub_re] at h1; linarith
  have hι_diff_ball : DifferentiableOn ℂ ι (ball W_N ((N : ℝ) / 2)) := fun W hW ↦
    (hι_an W (hR.trans (hball_HR hW))).differentiableAt.differentiableWithinAt
  obtain ⟨ψ_N, hψN_diff, hψN_maps, hψN_WN, hψN_eq⟩ :=
    exists_quadratic_iterate_lift_ball hpre hc_not (half_pos hN_pos) (m * N) hι_diff_ball
      (fun W hW ↦ hι_maps W (hball_HR hW)) (hι_iter W₀ hW₀_HR)
  obtain ⟨hFN_diff, hderiv_FN_le⟩ :=
    norm_deriv_iterate_le_three_of_abelFatou hF_diff hΦ_coord hΦ_deriv hW₀_HR N
  have hderiv_ψN_le : ‖deriv ψ_N W_N‖ ≤ 4 * R_esc / (N : ℝ) := by
    have hmaps_cb : MapsTo ψ_N (ball W_N ((N : ℝ) / 2))
        (closedBall (ψ_N W_N) (2 * R_esc)) := fun W hW ↦ by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (ψ_N W) (ψ_N W_N), hA_bdd (ψ_N W) (hψN_maps hW),
        hA_bdd (ψ_N W_N) (hψN_WN.symm ▸ hι_maps W₀ hW₀_HR)]
    calc ‖deriv ψ_N W_N‖
        ≤ 2 * R_esc / ((N : ℝ) / 2) :=
          Complex.norm_deriv_le_div_of_mapsTo_ball hψN_diff hmaps_cb (half_pos hN_pos)
      _ = 4 * R_esc / (N : ℝ) := by field_simp [hN_pos.ne']; ring
  have hev_comp : (fun W ↦ (quadraticMap c)^[m * N] (ψ_N (F^[N] W))) =ᶠ[𝓝 W₀]
      fun W ↦ (quadraticMap c)^[m * N] (ι W) := by
    filter_upwards [hHR_open.mem_nhds hW₀_HR,
      hFN_diff.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos hN_pos)))] with W hW hFW
    rw [hψN_eq (F^[N] W) hFW, hι_iter W hW]
  have hda_q := ((differentiable_quadraticMap c).iterate (m * N)) (ι W₀)
  have hda_ψN := hψN_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hN_pos)))
  have hda_ι := (hι_an W₀ (hR.trans hW₀_HR)).differentiableAt
  have hq_deriv_ne : deriv ((quadraticMap c)^[m * N]) (ι W₀) ≠ 0 := by
    rw [Dynamics.deriv_iterate_eq_prod fun _ _ ↦ differentiableAt_quadraticMap c _]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [deriv_quadraticMap]
    exact mul_ne_zero two_ne_zero fun hj0 ↦ h0_not (hj0 ▸ hmaps.iterate j (hι_maps W₀ hW₀_HR))
  have hda_q_WN : HasDerivAt ((quadraticMap c)^[m * N])
      (deriv ((quadraticMap c)^[m * N]) (ι W₀)) (ψ_N (F^[N] W₀)) := by
    rw [show F^[N] W₀ = W_N from rfl, hψN_WN]; exact hda_q.hasDerivAt
  have hchain_L : HasDerivAt (fun W ↦ (quadraticMap c)^[m * N] (ψ_N (F^[N] W)))
      (deriv ((quadraticMap c)^[m * N]) (ι W₀) * (deriv ψ_N W_N * deriv (F^[N]) W₀)) W₀ :=
    hda_q_WN.comp W₀ (hda_ψN.hasDerivAt.comp W₀ hFN_diff.hasDerivAt)
  have hchain_R : HasDerivAt (fun W ↦ (quadraticMap c)^[m * N] (ι W))
      (deriv ((quadraticMap c)^[m * N]) (ι W₀) * deriv ι W₀) W₀ :=
    hda_q.hasDerivAt.comp W₀ hda_ι.hasDerivAt
  have hι_eq : deriv ι W₀ = deriv ψ_N W_N * deriv (F^[N]) W₀ :=
    (mul_left_cancel₀ hq_deriv_ne
      (by rw [← hchain_L.deriv, hev_comp.deriv_eq, hchain_R.deriv])).symm
  calc ‖deriv ι W₀‖ = ‖deriv ψ_N W_N‖ * ‖deriv (F^[N]) W₀‖ := by rw [hι_eq, norm_mul]
    _ ≤ (4 * R_esc / (N : ℝ)) * 3 :=
        mul_le_mul hderiv_ψN_le hderiv_FN_le (norm_nonneg _) (by positivity)
    _ = 12 * R_esc / (N : ℝ) := by ring

/-- **Fatou's parabolic critical-orbit theorem**: if $z_0 \in \mathbb{C}$ is a parabolic
$p$-periodic point of $q_c(z) = z^2 + c$, then the critical point $0$ belongs to the cycle
attracting basin $\mathcal{A}_p(q_c, z_0)$. -/
theorem zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt {c z₀ : ℂ} {p : ℕ}
    (hper : Dynamics.IsParabolicPeriodicPt (quadraticMap c) p z₀) :
    (0 : ℂ) ∈ Dynamics.cycleAttractingBasin (quadraticMap c) p z₀ := by
  set q := quadraticMap c
  set A : Set ℂ := Dynamics.cycleAttractingBasin q p z₀
  obtain ⟨hp, hz₀_per, _, r, hr, hpow⟩ := hper
  have hpre : q ⁻¹' A = A :=
    Dynamics.preimage_cycleAttractingBasin hp hz₀_per (continuous_quadraticMap c)
  have hmaps : MapsTo q A A :=
    Dynamics.mapsTo_cycleAttractingBasin hp hz₀_per (continuous_quadraticMap c)
  by_contra h0_not
  have hc_not : c ∉ A := fun hcA ↦
    h0_not ((Set.ext_iff.mp hpre 0).mp (by change q 0 ∈ A; simpa [q] using hcA))
  let m : ℕ := p * r
  have hm_pos : 1 ≤ m := Nat.mul_pos hp hr
  have hqm_diff : Differentiable ℂ (q^[m]) := (differentiable_quadraticMap c).iterate m
  have htan : Dynamics.IsTangentToIdentityAt (q^[m]) z₀ := by
    refine ⟨hqm_diff.analyticAt z₀, ?_, ?_⟩
    · change (q^[p * r]) z₀ = z₀; rw [Function.iterate_mul]; exact (hz₀_per.iterate r).eq
    · change deriv (q^[p * r]) z₀ = 1
      rw [Function.iterate_mul,
        deriv_iterate_of_isFixedPt (((differentiable_quadraticMap c).iterate p) z₀) hz₀_per r,
        hpow]
  have hne_id : ¬ (q^[m] =ᶠ[𝓝 z₀] id) := fun hev ↦ by
    have han_qm : AnalyticOnNhd ℂ (q^[m]) Set.univ := fun z _ ↦ hqm_diff.analyticAt z
    have heq_univ := han_qm.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      isPreconnected_univ (mem_univ z₀) hev
    have hpoly_eq : (quadraticPoly c).polyIterate m = Polynomial.X :=
      Polynomial.funext fun z ↦ by
        rw [Polynomial.eval_polyIterate, eval_quadraticPoly_eq_quadraticMap, eval_X]
        exact heq_univ (mem_univ z)
    have hdeg := congrArg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_polyIterate, natDegree_quadraticPoly, natDegree_X] at hdeg
    have hge2 : 2 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm_pos
    omega
  obtain ⟨ν, hpetal⟩ := exists_petalNumber_of_tangent_ne_id htan hne_id
  obtain ⟨_, g_cof, hg_an, _, hfg⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp hpetal
  obtain ⟨R, M_w, ε, u, ι, F, Φ, hR_pos, hMw_nonneg, hε_pos, hR_ME, hι_an_pos, hι_norm,
    hι_deriv_ne, hF_diff, hF_error, hι_semi, hΦ_coord, hΦ_deriv⟩ :=
    exists_halfPlane_petal_chart_entire hqm_diff hpetal hg_an rfl hfg
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hF_re : ∀ W ∈ HR, W.re + 1 / 2 ≤ (F W).re := fun W hW ↦ by
    have herr : ‖F W - W - 1‖ ≤ 1 / 2 := (hF_error W hW).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR_pos (le_of_lt hW) (neg_nonpos.mpr hε_pos.le))
        hMw_nonneg).trans hR_ME.le)
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr)).1
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith
  have hF_iter_re : ∀ (N : ℕ), ∀ W ∈ HR, W.re + (N : ℝ) / 2 ≤ (F^[N] W).re := fun N ↦ by
    induction N with
    | zero => intro W _; simp
    | succ N ih =>
      intro W hW; rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      linarith [ih W hW, hF_re (F^[N] W) (hΦ_coord.mapsTo.iterate N hW)]
  have hι_iter : ∀ (N : ℕ), ∀ W ∈ HR, ι (F^[N] W) = q^[m * N] (ι W) := fun N ↦ by
    induction N with
    | zero => intro _ _; simp
    | succ N ih =>
      intro W hW
      have hFN_HR : F^[N] W ∈ HR := hΦ_coord.mapsTo.iterate N hW
      rw [Function.iterate_succ_apply', hι_semi (F^[N] W) hFN_HR, ih W hW,
        ← Function.iterate_add_apply, show m + m * N = m * (N + 1) by ring]
  have hι_maps_A : ∀ W ∈ HR, ι W ∈ A := fun W hW ↦ by
    have htend_m : Tendsto (fun s : ℕ ↦ ((q^[p])^[r])^[s] (ι W)) atTop (𝓝 z₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hre_tend := tendsto_atTop_add_const_left atTop W.re
        (Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop)
      have hnorm_tend := tendsto_atTop_mono
        (fun s ↦ (hF_iter_re s W hW).trans (Complex.re_le_norm _)) hre_tend
      have hrpow_zero : Tendsto (fun s : ℕ ↦ ‖u‖ * ‖F^[s] W‖ ^ (-ε)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop hε_pos).comp hnorm_tend).const_mul ‖u‖
      refine hrpow_zero.congr fun s ↦ ?_
      have heq_s : ((q^[p])^[r])^[s] (ι W) = ι (F^[s] W) := by
        rw [← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc, show p * r = m from rfl,
          ← hι_iter s W hW]
      rw [heq_s, hι_norm (F^[s] W) (hR_pos.trans (hΦ_coord.mapsTo.iterate s hW))]
    exact Dynamics.mem_cycleAttractingBasin_iff.mpr ⟨0, hp, Dynamics.mem_attractingBasin_iff.mpr
      (tendsto_iterate_of_tendsto_iterate_mul ((continuous_quadraticMap c).iterate p) hz₀_per hr
        htend_m)⟩
  set R_esc : ℝ := (quadraticPoly c).escapeRadius
  have hResc_pos : 0 < R_esc := zero_lt_two.trans (Polynomial.two_lt_escapeRadius (quadraticPoly c))
  have hA_bdd : ∀ w ∈ A, ‖w‖ ≤ R_esc := fun w hw ↦ by
    simpa [mem_closedBall, dist_zero_right] using
      Polynomial.filledJuliaSet_subset_closedBall (by simp)
        (cycleAttractingBasin_quadraticMap_subset_filledJuliaSet hp hw)
  let W₀ : ℂ := ((R + 2 : ℝ) : ℂ)
  have hd_pos : 0 < ‖deriv ι W₀‖ :=
    norm_pos_iff.mpr (hι_deriv_ne W₀ (by simp [W₀]; linarith))
  let N : ℕ := Nat.floor (12 * R_esc / ‖deriv ι W₀‖) + 1
  have hN_ge : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : 12 * R_esc / ‖deriv ι W₀‖ < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge
  have hle := norm_deriv_petal_chart_le hR_pos hResc_pos hN_ge hpre hmaps h0_not hc_not hA_bdd
    hι_an_pos hF_diff hΦ_coord hΦ_deriv (hF_iter_re N) (hι_iter N) hι_maps_A
  linarith [(div_lt_iff₀ hd_pos).mp hN_gt, (le_div_iff₀ hN_pos).mp hle]

/-- Every parabolic quadratic parameter belongs to the Mandelbrot set $\mathcal{M}$. -/
theorem IsParabolicQuadratic.mem_mandelbrotSet {c : ℂ} (hc : c.IsParabolicQuadratic) :
    c ∈ mandelbrotSet := by
  obtain ⟨p, z₀, hper⟩ := isParabolicQuadratic_iff_exists_isParabolicPeriodicPt.mp hc
  exact mem_mandelbrotSet_iff.mpr
    (cycleAttractingBasin_quadraticMap_subset_filledJuliaSet hper.1
      (zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt hper))

/-- **Mutual exclusion of attracting and parabolic cycles for `Complex.quadraticMap`**: if $q_c$
possesses an attracting periodic point, then $c$ is not a parabolic quadratic parameter. -/
theorem not_isParabolicQuadratic_of_isAttractingPeriodicPt {c z₀ : ℂ} {p : ℕ}
    (hattr : Dynamics.IsAttractingPeriodicPt (quadraticMap c) p z₀) :
    ¬ c.IsParabolicQuadratic := fun hpara ↦ by
  obtain ⟨q, w₀, hw₀⟩ := isParabolicQuadratic_iff_exists_isParabolicPeriodicPt.mp hpara
  obtain ⟨j, _, rfl⟩ := Dynamics.eq_iterate_of_nonempty_inter_cycleAttractingBasin
    hattr.1 hattr.isPeriodicPt hw₀.1 hw₀.isPeriodicPt
    ⟨0, zero_mem_cycleAttractingBasin_quadraticMap hattr,
      zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt hw₀⟩
  have hw_attr : Dynamics.IsAttractingPeriodicPt (quadraticMap c) p ((quadraticMap c)^[j] z₀) :=
    hattr.iterate (fun _ _ ↦ differentiableAt_quadraticMap c _) j
  have hd_pq1 : deriv ((quadraticMap c)^[p * q]) ((quadraticMap c)^[j] z₀) =
      deriv ((quadraticMap c)^[p]) ((quadraticMap c)^[j] z₀) ^ q := by
    rw [Function.iterate_mul]
    exact deriv_iterate_of_isFixedPt (((differentiable_quadraticMap c).iterate p) _)
      hw_attr.isPeriodicPt q
  have hd_pq2 : deriv ((quadraticMap c)^[p * q]) ((quadraticMap c)^[j] z₀) =
      deriv ((quadraticMap c)^[q]) ((quadraticMap c)^[j] z₀) ^ p := by
    rw [mul_comm p q, Function.iterate_mul]
    exact deriv_iterate_of_isFixedPt (((differentiable_quadraticMap c).iterate q) _)
      hw₀.isPeriodicPt p
  have hnorm_lt : ‖deriv ((quadraticMap c)^[p * q]) ((quadraticMap c)^[j] z₀)‖ < 1 := by
    rw [hd_pq1, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hw_attr.2.norm_deriv_lt_one hw₀.1.ne'
  have hnorm_eq : ‖deriv ((quadraticMap c)^[p * q]) ((quadraticMap c)^[j] z₀)‖ = 1 := by
    rw [hd_pq2, norm_pow, hw₀.2.isIndifferentFixedPt.2.2, one_pow]
  linarith

/-- No parameter in the main cardioid $\mathcal{C}_1$ is parabolic. -/
theorem not_isParabolicQuadratic_of_mem_mainCardioid {c : ℂ} (hc : c ∈ mainCardioid) :
    ¬ c.IsParabolicQuadratic := by
  obtain ⟨z, hz⟩ := mem_mainCardioid_iff_exists_isAttractingFixedPt.mp hc
  exact not_isParabolicQuadratic_of_isAttractingPeriodicPt
    (Dynamics.isAttractingPeriodicPt_one_iff.mpr hz)

/-- No parameter in the period-$2$ hyperbolic bulb $\mathcal{B}_2$ is parabolic. -/
theorem not_isParabolicQuadratic_of_mem_periodTwoBulb {c : ℂ} (hc : c ∈ periodTwoBulb) :
    ¬ c.IsParabolicQuadratic := by
  obtain ⟨z, hz, _⟩ := mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two.mp hc
  exact not_isParabolicQuadratic_of_isAttractingPeriodicPt hz

/-- **Uniqueness of parabolic cycles for quadratic polynomials**: if $z_0$ and $w_0$ are parabolic
periodic points of $q_c$ of periods $p, q \ge 1$, then $w_0 = q_c^{[j]}(z_0)$ for some
$j < p$. -/
theorem eq_iterate_of_isParabolicPeriodicPt_quadraticMap {c z₀ w₀ : ℂ} {p q : ℕ}
    (hz₀ : Dynamics.IsParabolicPeriodicPt (quadraticMap c) p z₀)
    (hw₀ : Dynamics.IsParabolicPeriodicPt (quadraticMap c) q w₀) :
    ∃ j < p, w₀ = (quadraticMap c)^[j] z₀ :=
  Dynamics.eq_iterate_of_nonempty_inter_cycleAttractingBasin hz₀.1 hz₀.isPeriodicPt hw₀.1
    hw₀.isPeriodicPt ⟨0, zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt hz₀,
      zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt hw₀⟩

end FatouParabolicCriticalOrbit

/-! ### Concrete parabolic and non-parabolic parameter witnesses -/

section ParabolicWitnesses

/-- Positive witness for `Complex.IsParabolicQuadratic`: the main-cardioid cusp $c = 1 / 4$
(where $z = 1 / 2$ is a fixed point of multiplier $1$). -/
theorem isParabolicQuadratic_quarter : (1 / 4 : ℂ).IsParabolicQuadratic := by
  rw [isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one]
  refine ⟨1, le_rfl, 1 / 2, by change (1 / 2 : ℂ) ^ 2 + 1 / 4 = 1 / 2; norm_num, ?_⟩
  rw [Function.iterate_one, deriv_quadraticMap]; norm_num

/-- Positive witness for `Complex.IsParabolicQuadratic`: the period-doubling root $c = -3 / 4$
(where $z = -1 / 2$ is a fixed point of multiplier $-1$). -/
theorem isParabolicQuadratic_neg_three_quarters : (-3 / 4 : ℂ).IsParabolicQuadratic := by
  rw [isParabolicQuadratic_iff_exists_isParabolicPeriodicPt]
  refine ⟨1, -1 / 2, zero_lt_one, by change (-1 / 2 : ℂ) ^ 2 + (-3 / 4) = -1 / 2; norm_num,
    differentiableAt_quadraticMap _ _, 2, two_pos, ?_⟩
  rw [Function.iterate_one, deriv_quadraticMap]; norm_num

/-- Negative witness for `Complex.IsParabolicQuadratic`: $c = 0$ (center of $\mathcal{C}_1$). -/
theorem not_isParabolicQuadratic_zero : ¬ (0 : ℂ).IsParabolicQuadratic :=
  not_isParabolicQuadratic_of_mem_mainCardioid zero_mem_mainCardioid

/-- Negative witness for `Complex.IsParabolicQuadratic`: $c = -1$ (center of $\mathcal{B}_2$). -/
theorem not_isParabolicQuadratic_neg_one : ¬ (-1 : ℂ).IsParabolicQuadratic :=
  not_isParabolicQuadratic_of_mem_periodTwoBulb neg_one_mem_periodTwoBulb

/-- Negative witness for `Complex.IsParabolicQuadratic`: $c = 1 \notin \mathcal{M}$. -/
theorem not_isParabolicQuadratic_one : ¬ (1 : ℂ).IsParabolicQuadratic :=
  fun h ↦ notMem_mandelbrotSet_one h.mem_mandelbrotSet

/-- Negative witness for `Complex.IsParabolicQuadratic`: the Chebyshev Misiurewicz tip
$c = -2$. -/
theorem not_isParabolicQuadratic_neg_two : ¬ (-2 : ℂ).IsParabolicQuadratic := fun hpara ↦ by
  obtain ⟨p, z₀, hper⟩ := isParabolicQuadratic_iff_exists_isParabolicPeriodicPt.mp hpara
  obtain ⟨j, _, hzj⟩ := Dynamics.mem_cycleAttractingBasin_iff.mp
    (zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt hper)
  rw [Dynamics.mem_attractingBasin_iff] at hzj
  have horb2 : ∀ k : ℕ, (quadraticMap (-2 : ℂ))^[k + 2] 0 = 2 := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_zero_apply,
        quadraticMap_def]
      norm_num
    | succ k ih => rw [Nat.succ_add, Function.iterate_succ_apply', ih, quadraticMap_def]; norm_num
  have htend_two : Tendsto (fun n : ℕ ↦ ((quadraticMap (-2 : ℂ))^[p])^[n] 0) atTop
      (𝓝 (2 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpn : 2 ≤ p * n := le_trans hn (Nat.le_mul_of_pos_left n hper.1)
    rw [← Function.iterate_mul, ← Nat.sub_add_cancel hpn, horb2]
  have hw_eq : (quadraticMap (-2 : ℂ))^[j] z₀ = 2 := tendsto_nhds_unique hzj htend_two
  have hper_two := hper.iterate (fun _ _ ↦ differentiableAt_quadraticMap _ _) j
  rw [hw_eq] at hper_two
  have hfix_two : Function.IsFixedPt (quadraticMap (-2 : ℂ)) 2 := by
    change (2 : ℂ) ^ 2 + (-2) = 2; norm_num
  have hd_two : deriv ((quadraticMap (-2 : ℂ))^[p]) 2 = (4 : ℂ) ^ p := by
    rw [deriv_iterate_of_isFixedPt (differentiableAt_quadraticMap _ _) hfix_two p,
      deriv_quadraticMap]
    norm_num
  have hnorm1 : ‖deriv ((quadraticMap (-2 : ℂ))^[p]) 2‖ = 1 :=
    hper_two.2.isIndifferentFixedPt.2.2
  rw [hd_two, norm_pow, (by norm_num : ‖(4 : ℂ)‖ = 4)] at hnorm1
  have hge4 : (4 : ℝ) ≤ (4 : ℝ) ^ p := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hper.1
  linarith

end ParabolicWitnesses

end Complex

end
