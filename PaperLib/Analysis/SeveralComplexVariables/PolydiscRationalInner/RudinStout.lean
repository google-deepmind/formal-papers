module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
public import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.Reflection
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import TauCeti.Algebra.MvPolynomial.Equiv

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Polydisc Stability, Pole Elimination, and the Rudin--Stout Theorem

This module establishes the foundational characterization of rational inner functions on the open
unit polydisc $\mathbb{D}^d \subset \mathbb{C}^d$:

1. **Polydisc stability and atoral polynomials**: `MvPolynomial.IsStableOnPolydisc` (zero-freeness
   on $\mathbb{D}^d$), closed-polydisc reflection domination
   `MvPolynomial.IsStableOnPolydisc.norm_eval_reflection_le`, Hurwitz slice persistence
   `MvPolynomial.IsStableOnPolydisc.ne_zero_on_radial_slice`, and atorality
   `MvPolynomial.IsAtoral` (`IsRelPrime p p.reflection`).
2. **Polydisc inner and rational inner functions**: `Complex.IsPolydiscInner`,
   `Complex.IsPolydiscRationalInner`, torus nullity for nonzero polynomials
   (`Complex.polydiscTorusMeasure_eval_eq_zero_eq_zero`), and polytorus identity theorem
   (`MvPolynomial.eq_of_eval_eq_on_polytorus`).
3. **Pole elimination and the Rudin--Stout theorem**: Bézout--Hurwitz zero separation on open sets
   (`MvPolynomial.exists_eval_eq_zero_eval_ne_zero_of_isRelPrime`), pole elimination for
   coprime rational functions on $\mathbb{D}^d$ (`Complex.isStableOnPolydisc_of_mul_eq`),
   yielding the algebraic characterization `Complex.rudinStout_polynomial_characterization` and
   the full theorem `Complex.rudinStout_iff`.

## Main declarations

* `MvPolynomial.IsStableOnPolydisc`, `MvPolynomial.IsStableOnPolydisc.norm_eval_reflection_le`,
  `MvPolynomial.IsStableOnPolydisc.ne_zero_on_radial_slice`, `MvPolynomial.IsAtoral`.
* `Complex.IsPolydiscInner`, `Complex.IsPolydiscRationalInner`,
  `Complex.polydiscTorusMeasure_eval_eq_zero_eq_zero`, `MvPolynomial.eq_of_eval_eq_on_polytorus`,
  `MvPolynomial.exists_eval_eq_zero_eval_ne_zero_of_isRelPrime`.
* `Complex.isStableOnPolydisc_of_mul_eq`, `Complex.isPolydiscInner_reflection_div`,
  `Complex.rudinStout_polynomial_characterization`,
  `Complex.isRelPrime_C_mul_prod_X_pow_mul_reflection`, `Complex.rudinStout_iff`.

## References

* Alan Sola, *A note on polydegree $(n,1)$ rational inner functions, slice matrices, and
  singularities*, arXiv:2207.08961 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace MvPolynomial

/-! ### Polydisc stability and atoral polynomials -/

section Stability

/-- A polynomial `p : MvPolynomial (Fin d) ℂ` is *stable on the unit polydisc* if it has no zeros
in `unitPolydisc d`. -/
def IsStableOnPolydisc {d : ℕ} (p : MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ z ∈ unitPolydisc d, eval z p ≠ 0

theorem isStableOnPolydisc_def {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    p.IsStableOnPolydisc = (∀ z ∈ unitPolydisc d, eval z p ≠ 0) := rfl

@[simp, grind =]
theorem isStableOnPolydisc_iff {d : ℕ} {p : MvPolynomial (Fin d) ℂ} :
    p.IsStableOnPolydisc ↔ ∀ z ∈ unitPolydisc d, eval z p ≠ 0 := Iff.rfl

theorem IsStableOnPolydisc.eval_zero_ne_zero {d : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsStableOnPolydisc) : eval 0 p ≠ 0 := hp 0 (zero_mem_unitPolydisc d)

theorem IsStableOnPolydisc.ne_zero {d : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsStableOnPolydisc) : p ≠ 0 := fun h ↦ hp.eval_zero_ne_zero (by simp [h])

theorem IsStableOnPolydisc.not_X_dvd {d : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsStableOnPolydisc) (i : Fin d) : ¬ X i ∣ p := by
  rintro ⟨q, rfl⟩; apply hp.eval_zero_ne_zero; simp

theorem IsStableOnPolydisc.reflection_reflection {d : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsStableOnPolydisc) : p.reflection.reflection = p :=
  MvPolynomial.reflection_reflection hp.not_X_dvd

theorem isStableOnPolydisc_C {d : ℕ} {a : ℂ} :
    (C a : MvPolynomial (Fin d) ℂ).IsStableOnPolydisc ↔ a ≠ 0 :=
  ⟨fun h ↦ by simpa using h 0 (zero_mem_unitPolydisc d), fun ha z _ ↦ by simpa using ha⟩

theorem isStableOnPolydisc_mul_iff {d : ℕ} {p q : MvPolynomial (Fin d) ℂ} :
    (p * q).IsStableOnPolydisc ↔ p.IsStableOnPolydisc ∧ q.IsStableOnPolydisc := by
  simp [isStableOnPolydisc_iff, forall_and]

private noncomputable def dilatePoly {σ : Type*} (r : ℝ) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ ℂ :=
  ∑ m ∈ p.support, monomial m (p.coeff m * (r : ℂ) ^ (m.sum fun _ e ↦ e))

private lemma coeff_dilatePoly {σ : Type*} (r : ℝ) (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (dilatePoly r p).coeff m = p.coeff m * (r : ℂ) ^ (m.sum fun _ e ↦ e) := by
  classical
  rw [dilatePoly, coeff_sum]; simp_rw [coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm.symm]
    · intro h; exact (h hm).elim
  · rw [notMem_support_iff.mp hm, zero_mul]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [ite_eq_right_iff]; exact fun h ↦ (hm (h ▸ hk)).elim

private lemma eval_dilatePoly {σ : Type*} [Finite σ] (r : ℝ) (p : MvPolynomial σ ℂ)
    (z : σ → ℂ) : eval z (dilatePoly r p) = eval (fun i ↦ (r : ℂ) * z i) p := by
  classical
  cases nonempty_fintype σ
  rw [dilatePoly, map_sum]; conv_rhs => rw [p.as_sum]; rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [eval_monomial]
  have hm_prod : (m.prod fun i e ↦ ((r : ℂ) * z i) ^ e) =
      (r : ℂ) ^ (m.sum fun _ e ↦ e) * m.prod fun i e ↦ z i ^ e := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hm_prod, mul_assoc]

private lemma support_dilatePoly_of_ne_zero {σ : Type*} {r : ℝ} (hr : r ≠ 0)
    (p : MvPolynomial σ ℂ) : (dilatePoly r p).support = p.support := by
  ext m; rw [mem_support_iff, mem_support_iff, coeff_dilatePoly]
  simp [Complex.ofReal_ne_zero.mpr hr]

private lemma degreeOf_dilatePoly_of_ne_zero {σ : Type*} {r : ℝ} (hr : r ≠ 0)
    (p : MvPolynomial σ ℂ) (i : σ) : (dilatePoly r p).degreeOf i = p.degreeOf i := by
  simp only [degreeOf_eq_sup, support_dilatePoly_of_ne_zero hr p]

private lemma eval_reflection_dilatePoly_of_ne_zero {σ : Type*} [Fintype σ] {r : ℝ} (hr : r ≠ 0)
    (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    eval z (dilatePoly r p).reflection = ∑ m ∈ p.support,
      star (p.coeff m) * (r : ℂ) ^ (m.sum fun _ e ↦ e) * ∏ i, z i ^ (p.degreeOf i - m i) := by
  rw [eval_reflection_eq_sum, support_dilatePoly_of_ne_zero hr p]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_dilatePoly]; simp_rw [degreeOf_dilatePoly_of_ne_zero hr p]
  simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]

/-- On the closed unit polydisc, a polydisc-stable polynomial dominates its reflection. -/
theorem IsStableOnPolydisc.norm_eval_reflection_le {d : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsStableOnPolydisc) {z : Fin d → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖eval z p.reflection‖ ≤ ‖eval z p‖ := by
  classical
  have h_le_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖eval z (dilatePoly r p).reflection‖ ≤ ‖eval z (dilatePoly r p)‖ := by
    intro r ⟨hr0, hr1⟩
    let U : Set (Fin d → ℂ) := univ.pi fun _ ↦ closedBall (0 : ℂ) 1
    have hne_U : ∀ w ∈ U, eval w (dilatePoly r p) ≠ 0 := fun w hw ↦ by
      rw [eval_dilatePoly]
      refine hp _ (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
      have hwi : ‖w i‖ ≤ 1 := by simpa [U] using hw i (mem_univ i)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; nlinarith
    have hdiff : DifferentiableOn ℂ (fun w ↦ eval w (dilatePoly r p).reflection /
        eval w (dilatePoly r p)) U := by
      simp_rw [div_eq_mul_inv]
      exact (differentiable_eval (dilatePoly r p).reflection).differentiableOn.mul
        ((differentiable_eval (dilatePoly r p)).differentiableOn.inv hne_U)
    have hbd : ∀ ζ ∈ univ.pi (fun _ : Fin d ↦ sphere (0 : ℂ) 1),
        ‖eval ζ (dilatePoly r p).reflection / eval ζ (dilatePoly r p)‖ ≤ 1 := by
      intro ζ hζ
      have hζ_torus : ζ ∈ Complex.polytorus (Fin d) :=
        Complex.mem_polytorus_iff.mpr fun i ↦ by simpa using hζ i (mem_univ i)
      have hζ_mem : ζ ∈ U := fun i _ ↦ sphere_subset_closedBall (hζ i (mem_univ i))
      rw [norm_div, norm_eval_reflection_polytorus _ hζ_torus,
        div_self (norm_ne_zero_iff.mpr (hne_U ζ hζ_mem))]
    have hz_U : z ∈ U := fun i _ ↦ by simpa using hz i
    have hmax := Complex.norm_le_of_forall_mem_pi_sphere_of_differentiableOn_closedBall
      (fun _ ↦ zero_lt_one) hdiff hbd hz_U
    rwa [norm_div, div_le_one (norm_pos_iff.mpr (hne_U z hz_U))] at hmax
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ‖eval z (dilatePoly r p).reflection‖ ≤ ‖eval z (dilatePoly r p)‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using h_le_r r hr
  have htend_rhs : Tendsto (fun r : ℝ ↦ ‖eval z (dilatePoly r p)‖) (𝓝[<] 1) (𝓝 ‖eval z p‖) := by
    have hcont : Continuous (fun r : ℝ ↦ eval (fun i ↦ (r : ℂ) * z i) p) :=
      (continuous_eval p).comp (continuous_pi fun i ↦
        (Complex.continuous_ofReal.mul continuous_const : Continuous fun r : ℝ ↦ (r : ℂ) * z i))
    have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rw [show (fun i ↦ ((1 : ℝ) : ℂ) * z i) = z from funext fun i ↦ by simp] at h1
    exact (h1.congr' (Eventually.of_forall fun r ↦ (eval_dilatePoly r p z).symm)).norm
  have htend_lhs :
      Tendsto (fun r : ℝ ↦ ‖eval z (dilatePoly r p).reflection‖) (𝓝[<] 1)
        (𝓝 ‖eval z p.reflection‖) := by
    let ψ : ℝ → ℂ := fun r ↦ ∑ m ∈ p.support,
      star (p.coeff m) * (r : ℂ) ^ (m.sum fun _ e ↦ e) * ∏ i, z i ^ (p.degreeOf i - m i)
    have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
    have hψ1 : ψ 1 = eval z p.reflection := by
      rw [eval_reflection_eq_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp
    have h1 : Tendsto (fun r : ℝ ↦ eval z (dilatePoly r p).reflection) (𝓝[<] 1)
        (𝓝 (eval z p.reflection)) := by
      refine Tendsto.congr' ?_ (hψ1 ▸ hψ_cont.continuousWithinAt.tendsto)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (eval_reflection_dilatePoly_of_ne_zero hr.1.ne' p z).symm
    exact h1.norm
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev

/-- If `p` is polydisc-stable and `eval ζ p ≠ 0` at `ζ ∈ polytorus (Fin d)`, moving coordinate `k`
into the open unit disc keeps `p` zero-free. -/
theorem IsStableOnPolydisc.ne_zero_on_radial_slice {d : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsStableOnPolydisc) {ζ : Fin d → ℂ} (hζ : ζ ∈ Complex.polytorus (Fin d))
    (hζp : eval ζ p ≠ 0) (k : Fin d) {w : ℂ} (hw : ‖w‖ < 1) :
    eval (Function.update ζ k (w * ζ k)) p ≠ 0 := by
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let F : ℕ → ℂ → ℂ := fun n z ↦ eval (Function.update (rSeq n • ζ) k (z * ζ k)) p
  let g : ℂ → ℂ := fun z ↦ eval (Function.update ζ k (z * ζ k)) p
  have hrSeq_mem : ∀ n : ℕ, rSeq n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hF_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1) :=
    Eventually.of_forall fun n ↦ ((differentiable_eval p).comp <|
      differentiable_pi.mpr fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp [Function.update]
        · simp [Function.update, hjk]).differentiableOn
  have hF_ne : ∃ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, F n z ≠ 0 :=
    Frequently.of_forall fun n z hz ↦ hp _ (mem_unitPolydisc_iff.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self, norm_mul, Complex.mem_polytorus_iff.mp hζ j, mul_one]
        simpa using hz
      · rw [Function.update_of_ne hjk, Pi.smul_apply, Complex.real_smul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hrSeq_mem n).1,
          Complex.mem_polytorus_iff.mp hζ j, mul_one]
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [rSeq]; linarith)
  have hconv : TendstoLocallyUniformlyOn F g atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K _ hK_comp
    let Φ : ℝ × ℂ → ℂ := fun rx ↦ eval (Function.update (rx.1 • ζ) k (rx.2 * ζ k)) p
    have hΦ_cont : Continuous Φ := (continuous_eval p).comp <| continuous_pi fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_self]
        exact (continuous_snd.mul continuous_const : Continuous fun a : ℝ × ℂ ↦ a.2 * ζ j)
      · simp only [Function.update, hjk, ↓reduceDIte]
        exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
    have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      hK_comp).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have hrSeq_tend : Tendsto rSeq atTop (𝓝 (1 : ℝ)) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by dsimp only [Function.comp_apply]; push_cast; simp [one_div]; ring
      simpa [rSeq] using tendsto_const_nhds.sub hsub
    filter_upwards [hrSeq_tend (Metric.ball_mem_nhds 1 hδ)] with n hn z hzK
    have hdist : dist (rSeq n, z) ((1 : ℝ), z) < δ := by
      simpa [Prod.dist_eq, dist_self] using hn
    simpa [F, g, Φ, dist_comm] using
      hδ_bound (rSeq n, z) ⟨hrSeq_mem n, hzK⟩ ((1 : ℝ), z) ⟨⟨zero_le_one, le_rfl⟩, hzK⟩ hdist
  have hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, g z = 0 := by
    have hg_cont : Continuous g := (continuous_eval p).comp <| continuous_pi fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_self]
        exact (continuous_id.mul continuous_const : Continuous fun a : ℂ ↦ a * ζ j)
      · simp only [Function.update, hjk, ↓reduceDIte]; exact continuous_const
    have hg1 : g 1 ≠ 0 := by simpa [g, Function.update_eq_self] using hζp
    obtain ⟨δ, hδ, hδ_ne⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (‖g 1‖) (norm_pos_iff.mpr hg1)
    let r₀ : ℝ := 1 - min (1 / 2) (δ / 2)
    have hr₀_mem : (r₀ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      · have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by positivity) (by positivity)
        linarith
      · have : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _; linarith
    intro hall
    have hzero := hall (r₀ : ℂ) hr₀_mem
    have hdist : dist (r₀ : ℂ) 1 < δ := by
      rw [dist_eq_norm, show (r₀ : ℂ) - 1 = ((-min (1 / 2 : ℝ) (δ / 2) : ℝ) : ℂ) by
        push_cast [r₀]; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hlt := hδ_ne hdist
    rw [hzero, dist_zero_left] at hlt; exact lt_irrefl _ hlt
  exact Complex.hurwitz_forall_ne isOpen_ball (convex_ball 0 1).isPreconnected hF_diff hconv
    hF_ne hnc w (mem_ball_zero_iff.mpr hw)

/-- A polynomial `p : MvPolynomial σ ℂ` is *atoral* if `IsRelPrime p p.reflection`. -/
def IsAtoral {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) : Prop :=
  IsRelPrime p p.reflection

theorem isAtoral_def {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    p.IsAtoral = IsRelPrime p p.reflection := rfl

@[simp, grind =]
theorem isAtoral_iff {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ} :
    p.IsAtoral ↔ IsRelPrime p p.reflection := Iff.rfl

theorem isAtoral_one {σ : Type*} [Fintype σ] : (1 : MvPolynomial σ ℂ).IsAtoral :=
  isRelPrime_one_left

theorem isAtoral_C {σ : Type*} [Fintype σ] {a : ℂ} (ha : a ≠ 0) :
    (C a : MvPolynomial σ ℂ).IsAtoral := (ha.isUnit.map C).isRelPrime_left

theorem isAtoral_X {σ : Type*} [Fintype σ] (i : σ) : (X i : MvPolynomial σ ℂ).IsAtoral := by
  rw [isAtoral_iff, reflection_X]; exact isRelPrime_one_right

theorem isAtoral_of_irreducible_not_dvd {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    (hirr : Irreducible p) (hdvd : ¬ p ∣ p.reflection) : p.IsAtoral := by
  intro d hdp hdq
  rcases hirr.dvd_iff.mp hdp with hu | hassoc
  · exact hu
  · exact (hdvd (hassoc.dvd.trans hdq)).elim

theorem IsAtoral.symm_of_not_X_dvd {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    (hp : ∀ i, ¬ X i ∣ p) : p.IsAtoral ↔ p.reflection.IsAtoral := by
  rw [isAtoral_iff, isAtoral_iff, reflection_reflection hp, isRelPrime_comm]

end Stability

end MvPolynomial

namespace Complex

/-! ### Polydisc inner functions and torus nullity -/

section PolydiscInner

/-- A function `f : (Fin d → ℂ) → ℂ` is a *polydisc inner function* on `unitPolydisc d`. -/
def IsPolydiscInner {d : ℕ} (f : (Fin d → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitPolydisc d) ∧
    (∀ z ∈ unitPolydisc d, ‖f z‖ ≤ 1) ∧
    ∀ᵐ θ ∂(polydiscTorusMeasure d),
      ∃ w : ℂ, ‖w‖ = 1 ∧
        Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] 1) (𝓝 w)

theorem isPolydiscInner_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    IsPolydiscInner f =
      (DifferentiableOn ℂ f (unitPolydisc d) ∧ (∀ z ∈ unitPolydisc d, ‖f z‖ ≤ 1) ∧
        ∀ᵐ θ ∂(polydiscTorusMeasure d), ∃ w : ℂ, ‖w‖ = 1 ∧
          Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] 1) (𝓝 w)) := rfl

@[simp, grind =]
theorem isPolydiscInner_iff {d : ℕ} {f : (Fin d → ℂ) → ℂ} :
    IsPolydiscInner f ↔
      (DifferentiableOn ℂ f (unitPolydisc d) ∧ (∀ z ∈ unitPolydisc d, ‖f z‖ ≤ 1) ∧
        ∀ᵐ θ ∂(polydiscTorusMeasure d), ∃ w : ℂ, ‖w‖ = 1 ∧
          Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] 1) (𝓝 w)) :=
  Iff.rfl

theorem isPolydiscInner_const {d : ℕ} {c : ℂ} (hc : ‖c‖ = 1) :
    IsPolydiscInner (fun _ : Fin d → ℂ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc.le,
    Eventually.of_forall fun _ ↦ ⟨c, hc, tendsto_const_nhds⟩⟩

theorem IsPolydiscInner.mul {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    (hf : IsPolydiscInner f) (hg : IsPolydiscInner g) :
    IsPolydiscInner (fun z ↦ f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun z hz ↦ ?_, ?_⟩
  · rw [norm_mul]
    calc ‖f z‖ * ‖g z‖ ≤ 1 * ‖g z‖ := mul_le_mul_of_nonneg_right (hf.2.1 z hz) (norm_nonneg _)
      _ ≤ 1 := by simpa using hg.2.1 z hz
  · filter_upwards [hf.2.2, hg.2.2] with θ ⟨wf, hwf, htf⟩ ⟨wg, hwg, htg⟩
    exact ⟨wf * wg, by simp [hwf, hwg], htf.mul htg⟩

theorem IsPolydiscInner.eqOn_const_of_norm_zero_eq_one {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf_diff : DifferentiableOn ℂ f (unitPolydisc d))
    (hf_le : ∀ z ∈ unitPolydisc d, ‖f z‖ ≤ 1) (hf0 : ‖f 0‖ = 1) :
    ∀ z ∈ unitPolydisc d, f z = f 0 := by
  intro z hz
  by_cases hz0 : z = 0; · subst hz0; rfl
  let R : ℝ := 1 / ‖z‖
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ mem_unitPolydisc_iff.mp hz i
  have hR_gt : 1 < R := (one_lt_div hz_pos).mpr hz_lt
  let g : ℂ → ℂ := fun w ↦ f (w • z)
  have hmaps : MapsTo (fun w : ℂ ↦ w • z) (ball (0 : ℂ) R) (unitPolydisc d) := fun w hw ↦
    mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [mem_ball_zero_iff, lt_div_iff₀ hz_pos] at hw
      dsimp only; rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (norm_nonneg w)).trans_lt hw
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    hf_diff.comp (differentiable_id.smul_const z).differentiableOn hmaps
  have hg_max : IsMaxOn (norm ∘ g) (ball (0 : ℂ) R) 0 := fun w hw ↦ by
    dsimp [g]; rw [zero_smul, hf0]; exact hf_le _ (hmaps hw)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) R).isPreconnected isOpen_ball hg_diff
    (mem_ball_zero_iff.mpr (by rw [norm_zero]; exact div_pos one_pos hz_pos)) hg_max
  have h1 := hconst (mem_ball_zero_iff.mpr (by rw [norm_one]; exact hR_gt))
  dsimp only [g] at h1
  rw [one_smul, zero_smul] at h1
  exact h1

/-- A function `f : (Fin d → ℂ) → ℂ` is a *rational inner function* on `unitPolydisc d`. -/
def IsPolydiscRationalInner {d : ℕ} (f : (Fin d → ℂ) → ℂ) : Prop :=
  IsPolydiscInner f ∧
    ∃ P Q : MvPolynomial (Fin d) ℂ, P ≠ 0 ∧ IsRelPrime P Q ∧
      ∀ z ∈ unitPolydisc d, MvPolynomial.eval z P * f z = MvPolynomial.eval z Q

theorem isPolydiscRationalInner_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    IsPolydiscRationalInner f = (IsPolydiscInner f ∧
      ∃ P Q : MvPolynomial (Fin d) ℂ, P ≠ 0 ∧ IsRelPrime P Q ∧
        ∀ z ∈ unitPolydisc d, MvPolynomial.eval z P * f z = MvPolynomial.eval z Q) := rfl

@[simp, grind =]
theorem isPolydiscRationalInner_iff {d : ℕ} {f : (Fin d → ℂ) → ℂ} :
    IsPolydiscRationalInner f ↔ (IsPolydiscInner f ∧
      ∃ P Q : MvPolynomial (Fin d) ℂ, P ≠ 0 ∧ IsRelPrime P Q ∧
        ∀ z ∈ unitPolydisc d, MvPolynomial.eval z P * f z = MvPolynomial.eval z Q) := Iff.rfl

theorem polydiscRadialPoint_one_mem_polytorus {d : ℕ} (θ : Fin d → AddCircle (1 : ℝ)) :
    polydiscRadialPoint (fun _ ↦ 1) θ ∈ polytorus (Fin d) :=
  mem_polytorus_iff.mpr fun i ↦ by rw [norm_polydiscRadialPoint_apply]; simp

theorem exists_polydiscRadialPoint_one_eq {d : ℕ} {u : Fin d → ℂ} (hu : u ∈ polytorus (Fin d)) :
    ∃ θ : Fin d → AddCircle (1 : ℝ), polydiscRadialPoint (fun _ ↦ 1) θ = u := by
  refine ⟨fun i ↦ ((Complex.arg (u i) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  ext i; rw [polydiscRadialPoint_apply, AddCircle.fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
        ((Complex.arg (u i) / (2 * Real.pi) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
      (Complex.arg (u i) : ℂ) * Complex.I := by push_cast; field_simp [hpi]
  rw [harg]
  simp [← mem_polytorus_iff.mp hu i]

/-- Any nonzero polynomial vanishes on a `polydiscTorusMeasure d`-null set of the polytorus. -/
theorem polydiscTorusMeasure_eval_eq_zero_eq_zero :
    ∀ {d : ℕ} {P : MvPolynomial (Fin d) ℂ}, P ≠ 0 →
      polydiscTorusMeasure d
        {θ : Fin d → AddCircle (1 : ℝ) |
          MvPolynomial.eval (polydiscRadialPoint (fun _ ↦ 1) θ) P = 0} = 0
  | 0, P, hP => by
    have hPc := MvPolynomial.eq_C_of_isEmpty P
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hPc, h0, map_zero])
    have hempty : {θ : Fin 0 → AddCircle (1 : ℝ) |
        MvPolynomial.eval (polydiscRadialPoint (fun _ ↦ 1) θ) P = 0} = ∅ := by
      ext θ; rw [hPc]; simp [hc]
    rw [hempty, measure_empty]
  | d + 1, P, hP => by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ₀ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
    let μ' : Measure (Fin d → AddCircle (1 : ℝ)) := polydiscTorusMeasure d
    let P₁ : Polynomial (MvPolynomial (Fin d) ℂ) := MvPolynomial.finSuccEquiv ℂ d P
    have hP₁ : P₁ ≠ 0 :=
      fun h0 ↦ hP ((MvPolynomial.finSuccEquiv ℂ d).injective (by simp [P₁, h0]))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, P₁.coeff k ≠ 0 := by
      by_contra h; push Not at h; apply hP₁; ext k; simp [h k]
    have hc_null := polydiscTorusMeasure_eval_eq_zero_eq_zero hk
    let S : Set (Fin (d + 1) → AddCircle (1 : ℝ)) :=
      {θ | MvPolynomial.eval (polydiscRadialPoint (fun _ ↦ 1) θ) P = 0}
    have hS_meas : MeasurableSet S :=
      (isClosed_singleton.preimage ((MvPolynomial.continuous_eval P).comp
        (continuous_polydiscRadialPoint _))).measurableSet
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ AddCircle (1 : ℝ)) 0).symm
    have hmp : MeasurePreserving e (μ₀.prod μ') (polydiscTorusMeasure (d + 1)) := by
      have hmp' := measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) ↦ AddCircle.haarAddCircle (T := 1)) 0
      have hd1 := polydiscTorusMeasure_def (d + 1)
      have hd := polydiscTorusMeasure_def d
      simpa [e, hd1, hd, μ₀, μ'] using hmp'.symm
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply_symm (hS_meas.preimage e.measurable)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae :
        ∀ᵐ θ' ∂μ', MvPolynomial.eval (polydiscRadialPoint (fun _ ↦ 1) θ') (P₁.coeff k) ≠ 0 :=
      ae_iff.mpr (by simpa using hc_null)
    filter_upwards [hae] with θ' hθ'
    dsimp only [Pi.zero_apply]
    let q : Polynomial ℂ :=
      P₁.map (MvPolynomial.eval₂Hom (RingHom.id ℂ) (polydiscRadialPoint (fun _ ↦ 1) θ'))
    have hq_ne : q ≠ 0 := fun h0 ↦ hθ' (by
      have hqk := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) h0
      dsimp only [q] at hqk
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, MvPolynomial.coe_eval₂Hom] at hqk
      exact hqk)
    have hslice_eq : (fun θ₀ ↦ (θ₀, θ')) ⁻¹' (e ⁻¹' S) =
        {θ₀ : AddCircle (1 : ℝ) | q.eval (AddCircle.fourier (T := 1) (1 : ℤ) θ₀) = 0} := by
      ext θ₀
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      dsimp only [S, e]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      have hcons : polydiscRadialPoint (fun _ ↦ 1) (Fin.insertNth 0 θ₀ θ') =
          Fin.cons (AddCircle.fourier (T := 1) (1 : ℤ) θ₀)
            (polydiscRadialPoint (fun _ ↦ 1) θ') := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [polydiscRadialPoint_apply, Fin.insertNth_zero, Fin.cons_zero,
            Complex.ofReal_one, one_mul]
        · simp only [polydiscRadialPoint_apply, Fin.cons_succ, Complex.ofReal_one, one_mul]
          have h0j : (0 : Fin (d + 1)).succAbove j = j.succ := rfl
          rw [← h0j, Fin.insertNth_apply_succAbove]
      rw [hcons]
      change (MvPolynomial.eval₂ (RingHom.id ℂ)
        (Fin.cons (AddCircle.fourier (T := 1) (1 : ℤ) θ₀)
          (polydiscRadialPoint (fun _ ↦ 1) θ'))) P = 0 ↔
        q.eval (AddCircle.fourier (T := 1) (1 : ℤ) θ₀) = 0
      rw [← MvPolynomial.polynomial_eval_map_finSuccEquiv (RingHom.id ℂ)]
    rw [hslice_eq]
    have hfin :
        {θ₀ : AddCircle (1 : ℝ) | q.eval (AddCircle.fourier (T := 1) (1 : ℤ) θ₀) = 0}.Finite := by
      have hinj : Function.Injective (fun θ₀ : AddCircle (1 : ℝ) ↦
          (AddCircle.fourier (T := 1) (1 : ℤ) θ₀ : ℂ)) := fun a b hab ↦
        AddCircle.injective_toCircle one_ne_zero
          (Subtype.ext (by simpa [AddCircle.fourier_one] using hab))
      have hroots : {z : ℂ | q.eval z = 0}.Finite :=
        q.roots.toFinset.finite_toSet.subset fun z hz ↦ by
          simpa [Polynomial.mem_roots hq_ne] using hz
      exact hroots.preimage hinj.injOn
    have hsing : ∀ x : AddCircle (1 : ℝ), μ₀ {x} = 0 := fun x ↦ by
      have hinf : Infinite (AddCircle (1 : ℝ)) :=
        (AddCircle.equivIco (1 : ℝ) 0).symm.infinite_iff.mp
          (Set.Ico.infinite (by norm_num : (0 : ℝ) < 0 + 1))
      have htr : ∀ y : AddCircle (1 : ℝ), μ₀ {y} = μ₀ {0} := fun y ↦ by
        have hpre : (fun z : AddCircle (1 : ℝ) ↦ y + z) ⁻¹' {y} = {0} := by ext z; simp
        rw [← hpre, MeasureTheory.measure_preimage_add]
      rw [htr x]; by_contra h0
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h0 ENNReal.one_ne_top
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (AddCircle (1 : ℝ)) N
      have hsum : (∑ y ∈ s, μ₀ {y}) = μ₀ (s : Set (AddCircle (1 : ℝ))) := by
        calc (∑ y ∈ s, μ₀ {y}) = μ₀ (⋃ y ∈ s, {y}) :=
            (measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
              (fun _ _ ↦ measurableSet_singleton _)).symm
          _ = μ₀ (s : Set (AddCircle (1 : ℝ))) := by congr 1; ext z; simp
      have hle : (N : ℝ≥0∞) * μ₀ {0} ≤ 1 := by
        have hcard : (N : ℝ≥0∞) * μ₀ {0} = ∑ y ∈ s, μ₀ {y} := by
          simp_rw [htr]; rw [Finset.sum_const, hs, nsmul_eq_mul]
        rw [hcard, hsum]
        exact (measure_mono (subset_univ _)).trans (by dsimp [μ₀]; rw [measure_univ])
      exact not_lt_of_ge hle hN
    have : NullSingletonClass μ₀ := ⟨hsing⟩
    exact hfin.measure_zero μ₀

theorem exists_polytorus_eval_ne_zero {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : P ≠ 0) :
    ∃ θ : Fin d → AddCircle (1 : ℝ),
      MvPolynomial.eval (polydiscRadialPoint (fun _ ↦ 1) θ) P ≠ 0 := by
  by_contra hall; push Not at hall
  have huniv : {θ : Fin d → AddCircle (1 : ℝ) |
      MvPolynomial.eval (polydiscRadialPoint (fun _ ↦ 1) θ) P = 0} = univ := by
    ext θ; simp [hall θ]
  have hnull := polydiscTorusMeasure_eval_eq_zero_eq_zero hP
  rw [huniv, measure_univ] at hnull; exact one_ne_zero hnull

theorem tendsto_polydiscRadialPoint_one {d : ℕ} (θ : Fin d → AddCircle (1 : ℝ)) :
    Tendsto (fun r : ℝ ↦ polydiscRadialPoint (fun _ ↦ r) θ) (𝓝[<] 1)
      (𝓝 (polydiscRadialPoint (fun _ ↦ 1) θ)) := by
  have hcont : Continuous (fun r : ℝ ↦ polydiscRadialPoint (fun _ ↦ r) θ) :=
    continuous_pi fun i ↦ by simp_rw [polydiscRadialPoint_apply]; fun_prop
  exact hcont.continuousWithinAt.tendsto

end PolydiscInner

end Complex

namespace MvPolynomial

open Complex

theorem eq_of_eval_eq_on_polytorus {d : ℕ} {P Q : MvPolynomial (Fin d) ℂ}
    (h : ∀ ζ ∈ Complex.polytorus (Fin d), eval ζ P = eval ζ Q) : P = Q := by
  by_contra hne
  have hnull := Complex.polydiscTorusMeasure_eval_eq_zero_eq_zero (sub_ne_zero.mpr hne)
  have huniv : {θ : Fin d → AddCircle (1 : ℝ) |
      eval (polydiscRadialPoint (fun _ ↦ 1) θ) (P - Q) = 0} = univ := by
    ext θ; simp [h _ (Complex.polydiscRadialPoint_one_mem_polytorus θ)]
  rw [huniv, measure_univ] at hnull; exact one_ne_zero hnull

/-! ### Bézout--Hurwitz zero separation on open sets -/

section ZeroSeparation

private lemma exists_denom_clear_poly {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (c : R) (p₀ : Polynomial R), c ≠ 0 ∧ p₀.map (algebraMap R (FractionRing R)) = c • p := by
  obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  exact ⟨b, IsLocalization.integerNormalization (nonZeroDivisors R) p,
    nonZeroDivisors.ne_zero hb, hbp⟩

private lemma exists_bezout_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P Q : Polynomial R} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : IsRelPrime P Q) :
    ∃ (A B : Polynomial R) (r : R), r ≠ 0 ∧ A * P + B * Q = Polynomial.C r := by
  classical
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  let PK : Polynomial K := P.map ι
  let QK : Polynomial K := Q.map ι
  have hPK : PK ≠ 0 := fun h0 ↦ hP (Polynomial.map_injective ι hι (by simpa [PK] using h0))
  have hQK : QK ≠ 0 := fun h0 ↦ hQ (Polynomial.map_injective ι hι (by simpa [QK] using h0))
  let g : Polynomial K := EuclideanDomain.gcd PK QK
  have hg_ne : g ≠ 0 := fun h0 ↦ hPK (eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_left PK QK))
  have hg_deg : g.natDegree = 0 := by
    by_contra hpos
    have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero hpos
    obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left PK QK
    obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right PK QK
    obtain ⟨cg, g₁, hcg, hg₁⟩ := exists_denom_clear_poly g
    obtain ⟨cu, u₁, hcu, hu₁⟩ := exists_denom_clear_poly u
    obtain ⟨cv, v₁, hcv, hv₁⟩ := exists_denom_clear_poly v
    have hcg_k : ι cg ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hcg)
    have hdeg_g₁ : g₁.natDegree = g.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hι (p := g₁), hg₁,
        Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.natDegree_C_mul hcg_k]
    have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg_g₁; omega
    have hmul_clear : ∀ (X₁ Y₁ : Polynomial R) (Y : Polynomial K) (cY : R),
        Y₁.map ι = cY • Y → X₁.map ι = g * Y → Polynomial.C (cg * cY) * X₁ = g₁ * Y₁ := by
      intro X₁ Y₁ Y cY hY hX
      apply Polynomial.map_injective ι hι
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hg₁, hY, hX]
      simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
      ring
    have hP_eq := hmul_clear P u₁ u cu hu₁ hu
    have hQ_eq := hmul_clear Q v₁ v cv hv₁ hv
    obtain ⟨w, hw_prime, hw_prod⟩ := UniqueFactorizationMonoid.exists_prime_factors g₁ hg₁_ne
    have hsome : ∃ π ∈ w, 0 < π.natDegree := by
      by_contra hall; push Not at hall
      have hprod_deg : w.prod.natDegree = 0 := by
        have : ∀ m : Multiset (Polynomial R),
            (∀ π ∈ m, π.natDegree = 0) → m.prod.natDegree = 0 := by
          intro m hm; induction m using Multiset.induction_on with
          | empty => simp
          | cons a m ih =>
            rw [Multiset.prod_cons]
            have hle := Polynomial.natDegree_mul_le (p := a) (q := m.prod)
            rw [hm a (Multiset.mem_cons_self _ _),
              ih fun π hπ ↦ hm π (Multiset.mem_cons_of_mem hπ)] at hle
            omega
        exact this w fun π hπ ↦ Nat.eq_zero_of_le_zero (hall π hπ)
      obtain ⟨r, hr⟩ := hw_prod
      obtain ⟨_, _, hrc⟩ := Polynomial.isUnit_iff.mp r.isUnit
      have hg₁_deg : g₁.natDegree = 0 := by
        rw [← hr]; exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_mul_le).trans
          (by rw [hprod_deg, ← hrc, Polynomial.natDegree_C]))
      omega
    obtain ⟨π, hπ_mem, hπ_deg⟩ := hsome
    have hπ_prime : Prime π := hw_prime π hπ_mem
    have hπ_dvd_g₁ : π ∣ g₁ := (Multiset.dvd_prod hπ_mem).trans hw_prod.dvd
    have hπ_not_dvd_C : ∀ c : R, c ≠ 0 → ¬ π ∣ Polynomial.C c := fun c hc hdvd ↦ by
      have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hc)
      rw [Polynomial.natDegree_C] at hle; omega
    have hπ_dvd_P := (hπ_prime.dvd_or_dvd (hπ_dvd_g₁.trans ⟨u₁, hP_eq⟩)).resolve_left
      (hπ_not_dvd_C _ (mul_ne_zero hcg hcu))
    have hπ_dvd_Q := (hπ_prime.dvd_or_dvd (hπ_dvd_g₁.trans ⟨v₁, hQ_eq⟩)).resolve_left
      (hπ_not_dvd_C _ (mul_ne_zero hcg hcv))
    exact hπ_prime.not_isUnit (hPQ hπ_dvd_P hπ_dvd_Q)
  have hg_eq : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
  have hg0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg_ne (by rw [hg_eq, h0, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab PK QK
  change g = PK * EuclideanDomain.gcdA PK QK + QK * EuclideanDomain.gcdB PK QK at hbez
  obtain ⟨ca, a₁, hca, ha₁⟩ := exists_denom_clear_poly (EuclideanDomain.gcdA PK QK)
  obtain ⟨cb, b₁, hcb, hb₁⟩ := exists_denom_clear_poly (EuclideanDomain.gcdB PK QK)
  obtain ⟨cd, k₁, hcd, hk₁⟩ := exists_denom_clear_poly (Polynomial.C (g.coeff 0)⁻¹)
  have hkinv : ι (k₁.coeff 0) * g.coeff 0 = ι cd := by
    have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hk₁
    rw [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_zero,
      Algebra.smul_def] at hc0
    calc ι (k₁.coeff 0) * g.coeff 0 = (ι cd * (g.coeff 0)⁻¹) * g.coeff 0 := by rw [hc0]
      _ = ι cd := inv_mul_cancel_right₀ hg0 _
  refine ⟨Polynomial.C (k₁.coeff 0 * cb) * a₁, Polynomial.C (k₁.coeff 0 * ca) * b₁,
    cd * ca * cb, mul_ne_zero (mul_ne_zero hcd hca) hcb, ?_⟩
  apply Polynomial.map_injective ι hι
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  rw [ha₁, hb₁]; simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  calc Polynomial.C (ι (k₁.coeff 0)) * Polynomial.C (ι cb) *
          (Polynomial.C (ι ca) * EuclideanDomain.gcdA PK QK) * PK +
        Polynomial.C (ι (k₁.coeff 0)) * Polynomial.C (ι ca) *
          (Polynomial.C (ι cb) * EuclideanDomain.gcdB PK QK) * QK
        = Polynomial.C (ι (k₁.coeff 0)) * Polynomial.C (ι ca) * Polynomial.C (ι cb) *
            (PK * EuclideanDomain.gcdA PK QK + QK * EuclideanDomain.gcdB PK QK) := by ring
    _ = Polynomial.C (ι (k₁.coeff 0)) * Polynomial.C (ι ca) *
          Polynomial.C (ι cb) * g := by rw [← hbez]
    _ = Polynomial.C (ι (k₁.coeff 0) * g.coeff 0) *
          Polynomial.C (ι ca) * Polynomial.C (ι cb) := by
        nth_rw 1 [hg_eq]; simp only [map_mul]; ring
    _ = Polynomial.C (ι cd) * Polynomial.C (ι ca) * Polynomial.C (ι cb) := by rw [hkinv]

private lemma prod_linear_natDegree_and_coeff {R ι : Type*} [CommRing R] (s : Finset ι)
    (a b : ι → R) (e : ι → ℕ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e i).natDegree ≤
        ∑ i ∈ s, e i ∧
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e i).coeff
          (∑ i ∈ s, e i) = ∏ i ∈ s, b i ^ e i := by
  classical
  have coeff_mul_add : ∀ {p q : Polynomial R} {m n : ℕ}, p.natDegree ≤ m → q.natDegree ≤ n →
      (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
    intro p q m n hp hq; rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
    · intro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
      by_cases him : m < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp him), zero_mul]
      · have hjn : n < j := by by_contra hle; apply hne; ext <;> dsimp <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hjn), mul_zero]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hsingle : ∀ (x y : R) (k : ℕ),
      ((Polynomial.C x + Polynomial.C y * Polynomial.X) ^ k).natDegree ≤ k ∧
      ((Polynomial.C x + Polynomial.C y * Polynomial.X) ^ k).coeff k = y ^ k := fun x y k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdeg1 : (Polynomial.C x + Polynomial.C y * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le])))
      have hcoeff1 : (Polynomial.C x + Polynomial.C y * Polynomial.X).coeff 1 = y := by simp
      rw [pow_succ]
      exact ⟨(Polynomial.natDegree_mul_le).trans (add_le_add ih.1 hdeg1),
        by rw [coeff_mul_add ih.1 hdeg1, ih.2, hcoeff1, pow_succ]⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, Finset.prod_insert his]
    exact ⟨(Polynomial.natDegree_mul_le).trans (add_le_add (hsingle _ _ _).1 ih.1),
      by rw [coeff_mul_add (hsingle _ _ _).1 ih.1, (hsingle _ _ _).2, ih.2]⟩

private lemma exists_linear_shear_degree {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    ∃ (v : Fin (n + 1) → ℂ)
      (Φ : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ),
      v 0 ≠ 0 ∧
      (∀ (t : ℂ) (w : Fin n → ℂ) (A : MvPolynomial (Fin (n + 1)) ℂ),
        eval (Fin.cons t w) (Φ A) =
          eval (fun i ↦ (Fin.cons (0 : ℂ) w : Fin (n + 1) → ℂ) i + t * v i) A) ∧
      (finSuccEquiv ℂ n (Φ P)).natDegree = P.totalDegree ∧
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
        (finSuccEquiv ℂ n (Φ P)).coeff P.totalDegree = MvPolynomial.C c₀ := by
  classical
  let m := P.totalDegree
  let P_hom : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ s ∈ P.support.filter (fun s ↦ s.sum (fun _ e ↦ e) = m), monomial s (P.coeff s)
  have hP_hom_ne : P_hom ≠ 0 := by
    obtain ⟨s₀, hs₀, hsup⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
      (fun s ↦ (Finsupp.toMultiset s).card)
    have hs₀_sum : s₀.sum (fun _ e ↦ e) = m := by
      dsimp only [m]; rw [totalDegree_eq, hsup]; exact (Finsupp.card_toMultiset s₀).symm
    have hcoeff : P_hom.coeff s₀ = P.coeff s₀ := by
      dsimp only [P_hom]; rw [coeff_sum]; simp_rw [coeff_monomial]; rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨hs₀, hs₀_sum⟩)).elim
    intro h0; rw [h0] at hcoeff; simp at hcoeff; exact mem_support_iff.mp hs₀ hcoeff.symm
  have hv_ex : ∃ v : Fin (n + 1) → ℂ, eval v (P_hom * X 0) ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero hP_hom_ne (X_ne_zero 0)
      (eq_zero_of_eval_eq_zero_on_nonempty_open isOpen_univ ⟨0, trivial⟩ fun z _ ↦ hall z)
  obtain ⟨v, hv⟩ := hv_ex
  rw [map_mul, eval_X, mul_ne_zero_iff] at hv; obtain ⟨hv_hom, hv0⟩ := hv
  let fwd : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
    Fin.cons (v 0 • X 0) (fun j ↦ X j.succ + v j.succ • X 0)
  let bwd : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
    Fin.cons ((v 0)⁻¹ • X 0) (fun j ↦ X j.succ - (v j.succ / v 0) • X 0)
  have hfb : (aeval bwd).comp (aeval fwd) = AlgHom.id ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [fwd, bwd, smul_smul, div_eq_mul_inv, hv0]
  have hbf : (aeval fwd).comp (aeval bwd) = AlgHom.id ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [fwd, bwd, smul_smul, div_eq_mul_inv, hv0]
  let Φ : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
    AlgEquiv.ofAlgHom (aeval fwd) (aeval bwd) hbf hfb
  have heval : ∀ (t : ℂ) (w : Fin n → ℂ) (A : MvPolynomial (Fin (n + 1)) ℂ),
      eval (Fin.cons t w) (Φ A) =
        eval (fun i ↦ (Fin.cons (0 : ℂ) w : Fin (n + 1) → ℂ) i + t * v i) A := by
    intro t w A; change eval (Fin.cons t w) (aeval fwd A) = _
    induction A using MvPolynomial.induction_on with
    | C a => simp
    | add A B hA hB => simp [map_add, hA, hB]
    | mul_X A i hA =>
      rw [map_mul, map_mul, hA]
      conv_rhs => rw [map_mul, eval_X]
      congr 1
      exact Fin.cases (by simp [fwd, Algebra.smul_def, mul_comm])
        (fun j ↦ by simp [fwd, Algebra.smul_def, mul_comm]) i
  let a_coef : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    Fin.cons (0 : MvPolynomial (Fin n) ℂ) (X : Fin n → MvPolynomial (Fin n) ℂ)
  let b_coef : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i ↦ MvPolynomial.C (v i)
  let L_univ : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) ℂ) :=
    fun i ↦ Polynomial.C (a_coef i) + Polynomial.C (b_coef i) * Polynomial.X
  have hC : ∀ z : ℂ, finSuccEquiv ℂ n (MvPolynomial.C z) = Polynomial.C (MvPolynomial.C z) :=
    fun z ↦ by rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
  have hcomp : ∀ A : MvPolynomial (Fin (n + 1)) ℂ, finSuccEquiv ℂ n (Φ A) = aeval L_univ A :=
    DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ Fin.cases
      (by simp [Φ, fwd, L_univ, a_coef, b_coef, Algebra.smul_def, hC, finSuccEquiv_X_zero])
      (fun j ↦ by simp [Φ, fwd, L_univ, a_coef, b_coef, Algebra.smul_def, hC,
        finSuccEquiv_X_zero, finSuccEquiv_X_succ]) i :
      ((finSuccEquiv ℂ n).toAlgHom.comp Φ.toAlgHom :
        MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ)) = aeval L_univ)
  have hmon : ∀ s : Fin (n + 1) →₀ ℕ, aeval L_univ (monomial s (P.coeff s)) =
      Polynomial.C (MvPolynomial.C (P.coeff s)) *
        ∏ i : Fin (n + 1), (L_univ i) ^ s i := fun s ↦ by
    rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Polynomial.algebraMap_apply]
    simp only [map_pow, aeval_X]
    congr 1
    exact (Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _).trans rfl
  have hP_deg_le : (finSuccEquiv ℂ n (Φ P)).natDegree ≤ m := by
    rw [hcomp]; conv_lhs => rw [P.as_sum]; rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [hmon]
    have hs_le : ∑ i : Fin (n + 1), s i ≤ m := by
      have h1 : (∑ i : Fin (n + 1), s i) = s.sum (fun _ ↦ id) :=
        (Finsupp.sum_fintype s (fun _ ↦ id) fun _ ↦ rfl).symm
      rw [h1, ← Finsupp.card_toMultiset]
      dsimp only [m]; rw [totalDegree_eq]
      exact Finset.le_sup (f := fun s ↦ (Finsupp.toMultiset s).card) hs
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((prod_linear_natDegree_and_coeff Finset.univ a_coef b_coef s).1.trans hs_le)
  have hcoeff_m : (finSuccEquiv ℂ n (Φ P)).coeff m = MvPolynomial.C (eval v P_hom) := by
    rw [hcomp]; conv_lhs => rw [P.as_sum]
    rw [map_sum]
    change (Polynomial.lcoeff (MvPolynomial (Fin n) ℂ) m)
      (∑ x ∈ P.support, aeval L_univ (monomial x (P.coeff x))) = MvPolynomial.C (eval v P_hom)
    rw [map_sum]; simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ s ∈ P.support, (aeval L_univ (monomial s (P.coeff s))).coeff m =
        if s.sum (fun _ e ↦ e) = m then MvPolynomial.C (P.coeff s * ∏ i, v i ^ s i) else 0 := by
      intro s hs
      have hs_le : s.sum (fun _ e ↦ e) ≤ m := by
        change (s.sum fun _ ↦ id) ≤ m
        rw [← Finsupp.card_toMultiset]
        dsimp only [m]; rw [totalDegree_eq]
        exact Finset.le_sup (f := fun s ↦ (Finsupp.toMultiset s).card) hs
      have hsum_eq : ∑ i : Fin (n + 1), s i = s.sum (fun _ e ↦ e) :=
        (Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl).symm
      rw [hmon, Polynomial.coeff_C_mul]
      split_ifs with hsm
      · rw [← hsm, ← hsum_eq, (prod_linear_natDegree_and_coeff Finset.univ a_coef b_coef s).2]
        simp [b_coef, map_mul, map_prod, map_pow]
      · have hlt : (∏ i : Fin (n + 1), (L_univ i) ^ s i).natDegree < m :=
          (prod_linear_natDegree_and_coeff Finset.univ a_coef b_coef s).1.trans_lt
            (hsum_eq.symm ▸ lt_of_le_of_ne hs_le hsm)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    dsimp only [P_hom]; rw [eval_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  exact ⟨v, Φ, hv0, heval, le_antisymm hP_deg_le
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [hcoeff_m]; exact MvPolynomial.C_ne_zero.mpr hv_hom)),
    eval v P_hom, hv_hom, hcoeff_m⟩

/-- **Bézout--Hurwitz zero separation on open sets**: if `P, Q : MvPolynomial (Fin d) ℂ` are
relatively prime with `P ≠ 0`, and `eval z₀ P = 0` at a point `z₀` in an open set `U`, then
there exists `z ∈ U` where `eval z P = 0` and `eval z Q ≠ 0`. -/
theorem exists_eval_eq_zero_eval_ne_zero_of_isRelPrime {d : ℕ} {P Q : MvPolynomial (Fin d) ℂ}
    (hP : P ≠ 0) (hPQ : IsRelPrime P Q) {z₀ : Fin d → ℂ} (hz₀P : eval z₀ P = 0)
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hz₀U : z₀ ∈ U) :
    ∃ z ∈ U, eval z P = 0 ∧ eval z Q ≠ 0 := by
  by_cases hd : d = 0
  · subst hd
    exfalso
    have hPc := MvPolynomial.eq_C_of_isEmpty P
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hPc, h0, map_zero])
    rw [hPc, MvPolynomial.eval_C] at hz₀P
    exact hc hz₀P
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hm_pos : 0 < P.totalDegree := by
      by_contra h0
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0))
      have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP (by rw [hc, h, map_zero])
      rw [hc, eval_C] at hz₀P; exact hc0 hz₀P
    obtain ⟨v, Φ, hv0, heval, hm_deg, c₀, hc₀, hcoeff_m⟩ := exists_linear_shear_degree hP
    let R := MvPolynomial (Fin n) ℂ
    let P' : Polynomial R := finSuccEquiv ℂ n (Φ P)
    let Q' : Polynomial R := finSuccEquiv ℂ n (Φ Q)
    have hP'_ne : P' ≠ 0 := fun h0 ↦ hc₀ (by
      have h := congrArg (fun p : Polynomial R ↦ p.coeff P.totalDegree) h0
      rwa [hcoeff_m, Polynomial.coeff_zero, MvPolynomial.C_eq_zero] at h)
    have hrel' : IsRelPrime P' Q' := fun d hdP hdQ ↦ by
      have hPQ' : IsRelPrime (Φ P) (Φ Q) := fun q hqP hqQ ↦ by
        have hu := hPQ (d := Φ.symm q) (by simpa using map_dvd Φ.symm hqP)
          (by simpa using map_dvd Φ.symm hqQ)
        simpa using hu.map Φ.toMonoidHom
      have hu := hPQ' (d := (finSuccEquiv ℂ n).symm d)
        (by simpa [P'] using map_dvd (finSuccEquiv ℂ n).symm hdP)
        (by simpa [Q'] using map_dvd (finSuccEquiv ℂ n).symm hdQ)
      simpa using hu.map (finSuccEquiv ℂ n).toMonoidHom
    have hQ'_ne : Q' ≠ 0 := fun h0 ↦ by
      rw [h0, isRelPrime_zero_right] at hrel'
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hrel'
      rw [show P'.natDegree = P.totalDegree from hm_deg] at hdeg0; omega
    obtain ⟨A, B, r, hr_ne, hbez⟩ := exists_bezout_of_isRelPrime hP'_ne hQ'_ne hrel'
    let t₀ : ℂ := z₀ 0 / v 0
    let w₀ : Fin n → ℂ := fun j ↦ z₀ j.succ - t₀ * v j.succ
    let L : ℂ → (Fin n → ℂ) → (Fin (n + 1) → ℂ) :=
      fun t w i ↦ (Fin.cons (0 : ℂ) w : Fin (n + 1) → ℂ) i + t * v i
    have hL_z₀ : L t₀ w₀ = z₀ := by
      ext i
      exact Fin.cases (by simp [L, t₀, div_mul_cancel₀ _ hv0]) (fun j ↦ by simp [L, w₀]) i
    have hL_cont : Continuous fun p : ℂ × (Fin n → ℂ) ↦ L p.1 p.2 :=
      continuous_pi fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [L, Fin.cons_zero]; fun_prop
        · simp only [L, Fin.cons_succ]; fun_prop
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp
      (hU.preimage hL_cont) (t₀, w₀) (by simpa [hL_z₀] using hz₀U)
    let F : (Fin n → ℂ) → ℂ → ℂ := fun w t ↦ eval (Fin.cons t w) (Φ P)
    let g : ℂ → ℂ := fun t ↦ eval (Fin.cons t w₀) (Φ P)
    have hF_diff : ∀ᶠ w in 𝓝 w₀, DifferentiableOn ℂ (F w) (ball t₀ ε) :=
      Eventually.of_forall fun w ↦ ((differentiable_eval (Φ P)).comp <|
        differentiable_pi.mpr fun i ↦
          Fin.cases differentiable_id (fun _ ↦ differentiable_const _) i).differentiableOn
    have hconv : TendstoLocallyUniformlyOn F g (𝓝 w₀) (ball t₀ ε) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K _ hK_comp
      let Ψ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ eval (Fin.cons p.2 p.1) (Φ P)
      have hΨ_cont : Continuous Ψ := (continuous_eval (Φ P)).comp <| continuous_pi fun i ↦
        Fin.cases continuous_snd (fun j ↦ (continuous_apply j).comp continuous_fst) i
      have huc := ((isCompact_closedBall w₀ 1).prod
        hK_comp).uniformContinuousOn_of_continuous hΨ_cont.continuousOn
      rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
      obtain ⟨η, hη, hη_bound⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
      filter_upwards [Metric.ball_mem_nhds w₀ (lt_min one_pos hη)] with w hw t htK
      have hw1 : w ∈ closedBall w₀ 1 :=
        ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hw)
      have hdist : dist (w, t) (w₀, t) < η := by
        simpa [Prod.dist_eq, dist_self] using
          lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
      simpa [F, g, Ψ, dist_comm] using
        hη_bound (w, t) ⟨hw1, htK⟩ (w₀, t) ⟨mem_closedBall_self zero_le_one, htK⟩ hdist
    have hg_t₀ : g t₀ = 0 := by
      dsimp only [g]; rw [heval]; change eval (L t₀ w₀) P = 0; rw [hL_z₀, hz₀P]
    have hg_nc : ¬ ∀ t ∈ ball t₀ ε, g t = 0 := by
      let gp : Polynomial ℂ := P'.map (eval w₀)
      have hgp_ne : gp ≠ 0 := fun h0 ↦ hc₀ (by
        have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff P.totalDegree) h0
        dsimp only [gp] at hc
        rw [Polynomial.coeff_map, hcoeff_m, eval_C, Polynomial.coeff_zero] at hc; exact hc)
      have hgp_eq : ∀ t : ℂ, gp.eval t = g t := fun t ↦ by
        dsimp only [gp, P', g]
        exact MvPolynomial.polynomial_eval_map_finSuccEquiv (RingHom.id ℂ) w₀ t (Φ P)
      intro hall
      have hinf : (ball t₀ ε).Infinite := Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ t₀ + ((ε / ((k : ℝ) + 2) : ℝ) : ℂ))
        (fun a b hab ↦ by
          have hreal : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) := by
            exact_mod_cast add_left_cancel hab
          have ha0 : (a : ℝ) + 2 ≠ 0 := by positivity
          have hb0 : (b : ℝ) + 2 ≠ 0 := by positivity
          field_simp at hreal; exact Nat.cast_injective (by linarith : (a : ℝ) = b))
        (fun k ↦ by
          rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact div_lt_self hε (by linarith))
      have hsub : ball t₀ ε ⊆ (gp.roots.toFinset : Set ℂ) := fun t ht ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hgp_ne, Polynomial.IsRoot,
          hgp_eq]
        exact hall t ht
      exact hinf (gp.roots.toFinset.finite_toSet.subset hsub)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
      (Complex.hurwitz_eventually_exists_eq_zero isOpen_ball (convex_ball t₀ ε).isPreconnected
        hF_diff hconv (mem_ball_self hε) hg_t₀ hg_nc hε)
    have hw_ex : ∃ w ∈ ball w₀ (min ε δ), eval w r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hr_ne (eq_zero_of_eval_eq_zero_on_nonempty_open isOpen_ball
        ⟨w₀, mem_ball_self (lt_min hε hδ)⟩ hall)
    obtain ⟨w, hw_mem, hwr⟩ := hw_ex
    obtain ⟨t, ht_ball, hFtP⟩ :=
      hδ_prop (lt_of_lt_of_le (Metric.mem_ball.mp hw_mem) (min_le_right _ _))
    have htw_ball : (t, w) ∈ ball (t₀, w₀) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hw_ball : dist w w₀ < ε :=
        lt_of_lt_of_le (Metric.mem_ball.mp hw_mem) (min_le_left _ _)
      exact ⟨Metric.mem_ball.mp ht_ball.1, hw_ball⟩
    have hL_in : L t w ∈ U := hball_sub htw_ball
    have hLP : eval (L t w) P = 0 := by
      change eval (fun i ↦ (Fin.cons (0 : ℂ) w : Fin (n + 1) → ℂ) i + t * v i) P = 0
      dsimp only [F] at hFtP; rw [← heval, hFtP]
    refine ⟨L t w, hL_in, hLP, fun hLQ ↦ ?_⟩
    have hFtQ : eval (Fin.cons t w) (Φ Q) = 0 := by rw [heval]; exact hLQ
    have hbez_eval := congrArg
      (fun p : Polynomial R ↦ (p.map (eval₂Hom (RingHom.id ℂ) w)).eval t) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at hbez_eval
    dsimp only [P', Q'] at hbez_eval; dsimp only [F] at hFtP
    have hFtP' : eval₂ (RingHom.id ℂ) (Fin.cons t w) (Φ P) = 0 := hFtP
    have hFtQ' : eval₂ (RingHom.id ℂ) (Fin.cons t w) (Φ Q) = 0 := hFtQ
    rw [polynomial_eval_map_finSuccEquiv (RingHom.id ℂ) w t (Φ P), hFtP',
      polynomial_eval_map_finSuccEquiv (RingHom.id ℂ) w t (Φ Q), hFtQ',
      mul_zero, mul_zero, add_zero] at hbez_eval
    exact hwr hbez_eval.symm

end ZeroSeparation

end MvPolynomial

namespace Complex

/-! ### Pole elimination and the Rudin--Stout theorem -/

section RudinStoutMain

open MvPolynomial

/-- **Pole-elimination theorem for coprime rational functions**: if `P ≠ 0`, `IsRelPrime P Q`, and
`eval z P * f z = eval z Q` on `unitPolydisc d`, then `P.IsStableOnPolydisc`. -/
theorem isStableOnPolydisc_of_mul_eq {d : ℕ} {f : (Fin d → ℂ) → ℂ} {P Q : MvPolynomial (Fin d) ℂ}
    (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (heq : ∀ z ∈ unitPolydisc d, eval z P * f z = eval z Q) :
    P.IsStableOnPolydisc := by
  intro z₀ hz₀ hz₀P
  obtain ⟨z, hz, hzP, hzQ⟩ := MvPolynomial.exists_eval_eq_zero_eval_ne_zero_of_isRelPrime
    hP hPQ hz₀P (isOpen_unitPolydisc d) hz₀
  have hmul := heq z hz
  rw [hzP, zero_mul] at hmul
  exact hzQ hmul.symm

/-- **Rudin--Stout sufficiency**. -/
theorem isPolydiscInner_reflection_div {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) {c : ℂ} (hc : ‖c‖ = 1) (α : Fin d → ℕ)
    {f : (Fin d → ℂ) → ℂ}
    (hf : ∀ z ∈ unitPolydisc d,
      f z = c * (∏ i, z i ^ α i) * eval z P.reflection / eval z P) :
    IsPolydiscInner f := by
  let Q₀ : MvPolynomial (Fin d) ℂ :=
    MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection
  let g : (Fin d → ℂ) → ℂ := fun z ↦ eval z Q₀ / eval z P
  have hg_eq : ∀ z : Fin d → ℂ, g z = c * (∏ i, z i ^ α i) * eval z P.reflection / eval z P :=
    fun z ↦ by simp [g, Q₀]
  have hg_diff : DifferentiableOn ℂ g (unitPolydisc d) := by
    dsimp [g]; simp_rw [div_eq_mul_inv]
    exact (differentiable_eval Q₀).differentiableOn.mul
      ((differentiable_eval P).differentiableOn.inv hP)
  have hf_diff : DifferentiableOn ℂ f (unitPolydisc d) :=
    hg_diff.congr fun z hz ↦ by rw [hf z hz, hg_eq z]
  have hf_le : ∀ z ∈ unitPolydisc d, ‖f z‖ ≤ 1 := fun z hz ↦ by
    rw [hf z hz, norm_div, norm_mul, norm_mul, hc, one_mul, norm_prod]
    have hprod_le : (∏ i : Fin d, ‖z i ^ α i‖) ≤ 1 := Finset.prod_le_one₀
      (fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_unitPolydisc_iff.mp hz i).le)
    have hnum_le : (∏ i : Fin d, ‖z i ^ α i‖) * ‖eval z P.reflection‖ ≤ ‖eval z P‖ :=
      (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans
        (by simpa using hP.norm_eval_reflection_le fun i ↦ (mem_unitPolydisc_iff.mp hz i).le)
    exact (div_le_one (norm_pos_iff.mpr (hP z hz))).mpr hnum_le
  have hf_ae : ∀ᵐ θ ∂(polydiscTorusMeasure d),
      ∃ w : ℂ, ‖w‖ = 1 ∧
        Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] 1) (𝓝 w) := by
    have hae : ∀ᵐ θ ∂(polydiscTorusMeasure d),
        eval (polydiscRadialPoint (fun _ ↦ 1) θ) P ≠ 0 :=
      ae_iff.mpr (by simpa using polydiscTorusMeasure_eval_eq_zero_eq_zero hP.ne_zero)
    filter_upwards [hae] with θ hθ
    let ζ := polydiscRadialPoint (fun _ ↦ 1) θ
    have hζ := polydiscRadialPoint_one_mem_polytorus θ
    have hw_norm : ‖g ζ‖ = 1 := by
      rw [hg_eq, norm_div, norm_mul, norm_mul, hc, one_mul, norm_prod,
        norm_eval_reflection_polytorus P hζ]
      have hprod1 : ∏ i : Fin d, ‖ζ i ^ α i‖ = 1 := Finset.prod_eq_one fun i _ ↦ by
        rw [norm_pow, mem_polytorus_iff.mp hζ i, one_pow]
      rw [hprod1, one_mul, div_self (norm_ne_zero_iff.mpr hθ)]
    refine ⟨g ζ, hw_norm, ?_⟩
    have hg_cont : ContinuousAt g ζ :=
      (continuous_eval Q₀).continuousAt.div (continuous_eval P).continuousAt hθ
    refine (hg_cont.tendsto.comp (tendsto_polydiscRadialPoint_one θ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    dsimp only [Function.comp_apply]
    rw [hf _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr.1.le, hr.2⟩) θ), hg_eq]
  exact ⟨hf_diff, hf_le, hf_ae⟩

/-- **Rudin--Stout algebraic characterization**. -/
theorem rudinStout_polynomial_characterization {d : ℕ} {P Q : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) (hPQ : IsRelPrime P Q) :
    (∀ ζ ∈ polytorus (Fin d), ‖eval ζ Q‖ = ‖eval ζ P‖) ↔
      ∃ (c : ℂ) (α : Fin d → ℕ), ‖c‖ = 1 ∧ P.IsAtoral ∧
        Q = MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection := by
  constructor
  · intro hnorm
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      obtain ⟨θ, hθ⟩ := exists_polytorus_eval_ne_zero hP.ne_zero
      have h1 := hnorm _ (polydiscRadialPoint_one_mem_polytorus θ)
      rw [h0, map_zero, norm_zero] at h1; exact hθ (norm_eq_zero.mp h1.symm)
    let N : Fin d → ℕ := fun i ↦ max (P.degreeOf i) (Q.degreeOf i)
    have hNP : ∀ i, P.degreeOf i ≤ N i := fun i ↦ le_max_left _ _
    have hNQ : ∀ i, Q.degreeOf i ≤ N i := fun i ↦ le_max_right _ _
    have h_eq_poly : Q * Q.reflectWith N = P * P.reflectWith N := by
      refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
      rw [map_mul, map_mul, eval_reflectWith_polytorus hNQ hζ, eval_reflectWith_polytorus hNP hζ]
      have hsq : eval ζ Q * star (eval ζ Q) = eval ζ P * star (eval ζ P) := by
        simp_rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm ζ hζ]
      calc eval ζ Q * ((∏ i, ζ i ^ N i) * star (eval ζ Q))
            = (∏ i, ζ i ^ N i) * (eval ζ Q * star (eval ζ Q)) := by ring
        _ = (∏ i, ζ i ^ N i) * (eval ζ P * star (eval ζ P)) := by rw [hsq]
        _ = eval ζ P * ((∏ i, ζ i ^ N i) * star (eval ζ P)) := by ring
    obtain ⟨α, Q₀, hQ_eq, hQ₀_ne, hQ₀_not_X, hQ_refl, _⟩ := exists_monomial_mul_not_X_dvd hQ_ne
    rw [reflectWith_eq_prod_mul_reflection hNQ, reflectWith_eq_prod_mul_reflection hNP,
      hQ_refl] at h_eq_poly
    let M₁ : Fin d → ℕ := fun i ↦ α i + (N i - Q.degreeOf i)
    let M₂ : Fin d → ℕ := fun i ↦ N i - P.degreeOf i
    let U₁ : MvPolynomial (Fin d) ℂ := ∏ i, MvPolynomial.X i ^ M₁ i
    let U₂ : MvPolynomial (Fin d) ℂ := ∏ i, MvPolynomial.X i ^ M₂ i
    have h_eq' : U₁ * (Q₀ * Q₀.reflection) = U₂ * (P * P.reflection) := by
      have hU₁_eq : U₁ = (∏ i, MvPolynomial.X i ^ α i) *
          (∏ i, MvPolynomial.X i ^ (N i - Q.degreeOf i)) := by
        dsimp [U₁, M₁]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ pow_add _ _ _
      rw [hU₁_eq]
      calc ((∏ i, X i ^ α i) * (∏ i, X i ^ (N i - Q.degreeOf i))) * (Q₀ * Q₀.reflection)
            = ((∏ i, X i ^ α i) * Q₀) *
                ((∏ i, X i ^ (N i - Q.degreeOf i)) * Q₀.reflection) := by ring
        _ = U₂ * (P * P.reflection) := by rw [← hQ_eq, h_eq_poly]; dsimp [U₂, M₂]; ring
    have hX_prime : ∀ i : Fin d, Prime (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) :=
      fun _ ↦ MvPolynomial.prime_X
    have hcop_prod : ∀ (A : MvPolynomial (Fin d) ℂ) (M : Fin d → ℕ),
        (∀ i, ¬ MvPolynomial.X i ∣ A) → IsRelPrime (∏ i, MvPolynomial.X i ^ M i) A := by
      intro A M hA
      have hX_rel : ∀ i, IsRelPrime (MvPolynomial.X i) A := fun i q hqX hqA ↦
        ((hX_prime i).irreducible.dvd_iff.mp hqX).elim id
          (fun hassoc ↦ (hA i (hassoc.dvd.trans hqA)).elim)
      clear hQ_eq h_eq_poly h_eq'
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp [isRelPrime_one_left]
      | @insert i s his ih =>
        rw [Finset.prod_insert his]; exact IsRelPrime.mul_left (hX_rel i).pow_left ih
    have hnotX_P : ∀ i, ¬ MvPolynomial.X i ∣ P * P.reflection := fun i hd ↦
      ((hX_prime i).dvd_or_dvd hd).elim (hP.not_X_dvd i) (not_X_dvd_reflection hP.ne_zero i)
    have hnotX_Q : ∀ i, ¬ MvPolynomial.X i ∣ Q₀ * Q₀.reflection := fun i hd ↦
      ((hX_prime i).dvd_or_dvd hd).elim (hQ₀_not_X i) (not_X_dvd_reflection hQ₀_ne i)
    have hU₁_ne : U₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (X_ne_zero i)
    have hdvd₁ : U₁ ∣ U₂ := (hcop_prod (P * P.reflection) M₁ hnotX_P).dvd_of_dvd_mul_right
      ⟨Q₀ * Q₀.reflection, h_eq'.symm⟩
    have hdvd₂ : U₂ ∣ U₁ := (hcop_prod (Q₀ * Q₀.reflection) M₂ hnotX_Q).dvd_of_dvd_mul_right
      ⟨P * P.reflection, h_eq'⟩
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd₁ hdvd₂
    have hcancel : Q₀ * Q₀.reflection = (u : MvPolynomial (Fin d) ℂ) * (P * P.reflection) := by
      apply mul_left_cancel₀ hU₁_ne
      have hu' : U₁ * (u : MvPolynomial (Fin d) ℂ) = U₂ := hu
      calc U₁ * (Q₀ * Q₀.reflection) = U₂ * (P * P.reflection) := h_eq'
        _ = U₁ * ((u : MvPolynomial (Fin d) ℂ) * (P * P.reflection)) := by rw [← hu']; ring
    have hPQ₀ : IsRelPrime P Q₀ := fun d hdP hdQ₀ ↦ hPQ hdP (hdQ₀.trans ⟨_, by rw [hQ_eq]; ring⟩)
    obtain ⟨K, hK⟩ := hPQ₀.dvd_of_dvd_mul_left
      ⟨(u : MvPolynomial (Fin d) ℂ) * P.reflection, by rw [hcancel]; ring⟩
    obtain ⟨K₁, hK₁⟩ : P.reflection ∣ Q₀ := ⟨K.reflection, by
      rw [← reflection_mul, ← hK, reflection_reflection hQ₀_not_X]⟩
    have hK_prod : K₁ * K = (u : MvPolynomial (Fin d) ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero hP.ne_zero (reflection_ne_zero hP.ne_zero))
      calc (P * P.reflection) * (K₁ * K) = (P.reflection * K₁) * (P * K) := by ring
        _ = Q₀ * Q₀.reflection := by rw [← hK₁, ← hK]
        _ = (P * P.reflection) * (u : MvPolynomial (Fin d) ℂ) := by rw [hcancel]; ring
    obtain ⟨c, _, hc_eq⟩ := isUnit_iff_eq_C_of_isReduced.mp
      (isUnit_of_mul_isUnit_left (hK_prod ▸ u.isUnit))
    have hQ_final : Q = MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection := by
      rw [hQ_eq, hK₁, hc_eq]; ring
    have hc_norm : ‖c‖ = 1 := by
      obtain ⟨θ, hθ⟩ := exists_polytorus_eval_ne_zero hP.ne_zero
      have hζ := polydiscRadialPoint_one_mem_polytorus θ
      have h1 := hnorm _ hζ
      rw [hQ_final, map_mul, map_mul, eval_C, map_prod, norm_mul, norm_mul, norm_prod,
        norm_eval_reflection_polytorus P hζ] at h1
      have hprod1 : ∏ i : Fin d, ‖(polydiscRadialPoint (fun _ ↦ 1) θ i) ^ α i‖ = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, mem_polytorus_iff.mp hζ i, one_pow]
      simp only [map_pow, eval_X] at h1; rw [hprod1, mul_one] at h1
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hθ) (by simpa using h1)
    have hatoral : P.IsAtoral := fun d hdP hdPr ↦
      hPQ hdP (hdPr.trans ⟨MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i),
        by rw [hQ_final]; ring⟩)
    exact ⟨c, α, hc_norm, hatoral, hQ_final⟩
  · rintro ⟨c, α, hc, _, rfl⟩ ζ hζ
    rw [map_mul, map_mul, eval_C, map_prod, norm_mul, norm_mul, hc, one_mul, norm_prod,
      norm_eval_reflection_polytorus P hζ]
    simp only [map_pow, eval_X, norm_pow, mem_polytorus_iff.mp hζ, one_pow,
      Finset.prod_const_one, one_mul]

/-- If `P` is polydisc-stable and atoral and `c ≠ 0`, then `P` is relatively prime to
`C c * (∏ i, X i ^ α i) * P.reflection`. -/
theorem isRelPrime_C_mul_prod_X_pow_mul_reflection {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsStableOnPolydisc) (hPat : P.IsAtoral) {c : ℂ} (hc : c ≠ 0) (α : Fin d → ℕ) :
    IsRelPrime P (MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection) := by
  have hX_rel : ∀ i : Fin d, IsRelPrime P (MvPolynomial.X i) := fun i q hqP hqX ↦
    ((MvPolynomial.prime_X (R := ℂ) (i := i)).irreducible.dvd_iff.mp hqX).elim id
      fun hassoc ↦ (hP.not_X_dvd i (hassoc.dvd.trans hqP)).elim
  have hc_unit : IsUnit (MvPolynomial.C c : MvPolynomial (Fin d) ℂ) := hc.isUnit.map MvPolynomial.C
  refine IsRelPrime.mul_right (IsRelPrime.mul_right hc_unit.isRelPrime_right ?_) hPat
  clear hc_unit hPat
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [isRelPrime_one_right]
  | @insert i s his ih =>
    rw [Finset.prod_insert his]; exact IsRelPrime.mul_right (hX_rel i).pow_right ih

/-- **Rudin--Stout theorem**. -/
theorem rudinStout_iff {d : ℕ} {f : (Fin d → ℂ) → ℂ} :
    IsPolydiscRationalInner f ↔
      ∃ (P : MvPolynomial (Fin d) ℂ) (c : ℂ) (α : Fin d → ℕ),
        ‖c‖ = 1 ∧ P.IsStableOnPolydisc ∧ P.IsAtoral ∧
          ∀ z ∈ unitPolydisc d,
            f z = c * (∏ i, z i ^ α i) * eval z P.reflection / eval z P := by
  constructor
  · rintro ⟨hf_in, P, Q, hP, hPQ, heq⟩
    have hP_st := isStableOnPolydisc_of_mul_eq hP hPQ heq
    have hnorm_ae : ∀ᵐ θ ∂(polydiscTorusMeasure d),
        ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) Q‖ =
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) P‖ := by
      have hae_ne : ∀ᵐ θ ∂(polydiscTorusMeasure d),
          eval (polydiscRadialPoint (fun _ ↦ 1) θ) P ≠ 0 :=
        ae_iff.mpr (by simpa using polydiscTorusMeasure_eval_eq_zero_eq_zero hP)
      filter_upwards [hf_in.2.2, hae_ne] with θ ⟨w, hw_norm, htw⟩ hθP
      let ζ := polydiscRadialPoint (fun _ ↦ 1) θ
      have hdiv_tend : Tendsto (fun r : ℝ ↦ eval (polydiscRadialPoint (fun _ ↦ r) θ) Q /
            eval (polydiscRadialPoint (fun _ ↦ r) θ) P)
          (𝓝[<] 1) (𝓝 (eval ζ Q / eval ζ P)) :=
        ((continuous_eval Q).continuousAt.tendsto.comp (tendsto_polydiscRadialPoint_one θ)).div
          ((continuous_eval P).continuousAt.tendsto.comp
            (tendsto_polydiscRadialPoint_one θ)) hθP
      have hf_eq_tend : Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ))
          (𝓝[<] 1) (𝓝 (eval ζ Q / eval ζ P)) := by
        refine hdiv_tend.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hmem := polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr.1.le, hr.2⟩) θ
        exact (eq_div_of_mul_eq (hP_st _ hmem) (by rw [mul_comm]; exact heq _ hmem)).symm
      have hdiv1 : ‖eval ζ Q / eval ζ P‖ = 1 := (tendsto_nhds_unique htw hf_eq_tend) ▸ hw_norm
      rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hθP)] at hdiv1
    have hnorm_all : ∀ ζ ∈ polytorus (Fin d), ‖eval ζ Q‖ = ‖eval ζ P‖ := by
      let U : Set (Fin d → AddCircle (1 : ℝ)) :=
        {θ | ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) Q‖ ≠
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) P‖}
      have hU_open : IsOpen U :=
        (isClosed_eq
          ((continuous_eval Q).comp (continuous_polydiscRadialPoint (fun _ ↦ 1))).norm
          ((continuous_eval P).comp (continuous_polydiscRadialPoint (fun _ ↦ 1))).norm).isOpen_compl
      have hU_empty : U = ∅ :=
        (IsOpen.measure_eq_zero_iff (polydiscTorusMeasure d) hU_open).mp (ae_iff.mp hnorm_ae)
      intro ζ hζ; obtain ⟨θ, rfl⟩ := exists_polydiscRadialPoint_one_eq hζ
      by_contra hne
      have hmem : θ ∈ U := hne
      rw [hU_empty] at hmem; exact hmem
    obtain ⟨c, α, hc, hatoral, rfl⟩ :=
      (rudinStout_polynomial_characterization hP_st hPQ).mp hnorm_all
    refine ⟨P, c, α, hc, hP_st, hatoral, fun z hz ↦ ?_⟩
    have hm := heq z hz
    rw [map_mul, map_mul, eval_C, map_prod] at hm; simp only [map_pow, eval_X] at hm
    exact eq_div_of_mul_eq (hP_st z hz) (by rw [mul_comm]; exact hm)
  · rintro ⟨P, c, α, hc, hP_st, hatoral, hf_eq⟩
    refine ⟨isPolydiscInner_reflection_div hP_st hc α hf_eq, P,
      MvPolynomial.C c * (∏ i, MvPolynomial.X i ^ α i) * P.reflection, hP_st.ne_zero, ?_, ?_⟩
    · exact isRelPrime_C_mul_prod_X_pow_mul_reflection hP_st hatoral
        (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)) α
    · intro z hz; rw [hf_eq z hz, map_mul, map_mul, eval_C, map_prod]
      simp only [map_pow, eval_X]; exact mul_div_cancel₀ _ (hP_st z hz)

end RudinStoutMain

end Complex
