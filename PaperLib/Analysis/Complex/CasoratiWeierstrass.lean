module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Polynomial.Basic

/-!
# Isolated Essential Singularities and the Casorati--Weierstrass Theorem

This module develops the local Casorati--Weierstrass theorem at an isolated singularity, the
class of transcendental entire functions, the global Casorati--Weierstrass theorem at infinity,
the Riemann-sphere (`OnePoint ℂ`) neighborhood density corollary, and concrete transcendental
examples:

1. **Local Casorati--Weierstrass theorem**:
   `Complex.casoratiWeierstrass_at_point` and `Complex.dense_image_puncturedBall_or_meromorphicAt`:
   if `f : ℂ → ℂ` is complex differentiable on a punctured ball `Metric.ball c r \ {c}`
   (`0 < r`) and its image omits a disc `Metric.ball a ε` (`0 < ε`), then there exist `k : ℕ`
   and `0 < r'` such that `z ↦ (z - c) ^ k * f z` extends holomorphically across `c` on
   `Metric.ball c r'` (and `MeromorphicAt f c`). Equivalently, if `f` has an essential singularity
   at `c`, then `f '' (Metric.ball c r \ {c})` is dense in `ℂ`.
2. **Transcendental entire functions and Casorati--Weierstrass at infinity**:
   `Complex.IsTranscendentalEntire` (`Differentiable ℂ f ∧ ∀ p : ℂ[X], f ≠ p.eval`),
   together with `Complex.IsTranscendentalEntire.dense_image_exterior`,
   `Complex.IsTranscendentalEntire.dense_range`, and the `OnePoint ℂ` density corollary
   `Complex.IsTranscendentalEntire.dense_onePoint_image_nhds_infty`.
3. **Concrete transcendental witnesses**:
   `Complex.not_isTranscendentalEntire_polynomial`, `Complex.isTranscendentalEntire_exp`,
   `Complex.isTranscendentalEntire_sin`, `Complex.isTranscendentalEntire_add_exp_sub_one`
   (together with the fixed-point family along `2 * Real.pi * Complex.I * k`), and
   `Complex.isTranscendentalEntire_const_mul_exp_add`.

## Main declarations

* `Complex.IsTranscendentalEntire`, `Complex.isTranscendentalEntire_def`,
  `Complex.isTranscendentalEntire_iff`, `Complex.not_isTranscendentalEntire_polynomial`:
  transcendental entire functions and polynomial negation witnesses.
* `Complex.casoratiWeierstrass_at_point`, `Complex.dense_image_puncturedBall_or_meromorphicAt`:
  local Casorati--Weierstrass dichotomy at an isolated singularity.
* `Complex.IsTranscendentalEntire.dense_image_exterior`,
  `Complex.IsTranscendentalEntire.dense_range`,
  `Complex.IsTranscendentalEntire.exists_norm_gt_norm_sub_lt`,
  `Complex.IsTranscendentalEntire.dense_onePoint_image_nhds_infty`: Casorati--Weierstrass theorem
  at infinity on exterior discs, global range density, and `OnePoint ℂ` neighborhood density.
* `Complex.isTranscendentalEntire_exp`, `Complex.isTranscendentalEntire_sin`,
  `Complex.isTranscendentalEntire_add_exp_sub_one`,
  `Complex.add_exp_sub_one_two_pi_I_mul_int`,
  `Complex.isTranscendentalEntire_const_mul_exp_add`: concrete transcendental entire functions.

## References

* Bishnu Hari Subedi, Ajaya Singh, *Dynamics on the Wandering Components of the Fatou Set of
  Three Transcendental Entire Functions and Their Composites*, arXiv:1803.09259 (2018) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Polynomial Set Topology
open scoped OnePoint

namespace Complex

section Defs

/-- An entire function `f : ℂ → ℂ` is *transcendental* if it is complex differentiable on
`ℂ` and not equal to the evaluation map of any complex polynomial. -/
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ p : ℂ[X], f ≠ p.eval

/-- Definitional equivalence for `Complex.IsTranscendentalEntire`. -/
theorem isTranscendentalEntire_def (f : ℂ → ℂ) :
    IsTranscendentalEntire f ↔ Differentiable ℂ f ∧ ∀ p : ℂ[X], f ≠ p.eval := by
  rfl

/-- Simp characterization of `Complex.IsTranscendentalEntire`. -/
@[simp, grind =]
theorem isTranscendentalEntire_iff {f : ℂ → ℂ} :
    IsTranscendentalEntire f ↔ Differentiable ℂ f ∧ ∀ p : ℂ[X], f ≠ p.eval := by
  rfl

/-- A transcendental entire function is complex differentiable on `ℂ`. -/
theorem IsTranscendentalEntire.differentiable {f : ℂ → ℂ} (hf : IsTranscendentalEntire f) :
    Differentiable ℂ f :=
  hf.1

/-- A transcendental entire function does not equal the evaluation map of any polynomial. -/
theorem IsTranscendentalEntire.ne_polynomial_eval {f : ℂ → ℂ} (hf : IsTranscendentalEntire f)
    (p : ℂ[X]) : f ≠ p.eval :=
  hf.2 p

/-- No complex polynomial evaluation map is transcendental entire. -/
theorem not_isTranscendentalEntire_polynomial (p : ℂ[X]) :
    ¬ IsTranscendentalEntire p.eval := fun h ↦
  h.ne_polynomial_eval p rfl

end Defs

section LocalCasoratiWeierstrass

/-- **Local Casorati--Weierstrass theorem at an isolated singularity**: if `f : ℂ → ℂ` is
complex differentiable on a punctured ball `Metric.ball c r \ {c}` (`0 < r`) and stays bounded
away from some `a : ℂ` there (`∀ z ∈ Metric.ball c r \ {c}, ε ≤ ‖f z - a‖` for some
`0 < ε`), then there exist `k : ℕ`, `0 < r'`, and a function `F : ℂ → ℂ` complex
differentiable on `Metric.ball c r'` agreeing with `z ↦ (z - c) ^ k * f z` on
`Metric.ball c r' \ {c}`. In particular, `MeromorphicAt f c`. -/
theorem casoratiWeierstrass_at_point {f : ℂ → ℂ} {c a : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hf : DifferentiableOn ℂ f (ball c r \ {c}))
    (hmiss : ∀ z ∈ ball c r \ {c}, ε ≤ ‖f z - a‖) :
    (∃ (k : ℕ) (r' : ℝ) (F : ℂ → ℂ), 0 < r' ∧ DifferentiableOn ℂ F (ball c r') ∧
      ∀ z ∈ ball c r' \ {c}, F z = (z - c) ^ k * f z) ∧ MeromorphicAt f c := by
  let g : ℂ → ℂ := fun z ↦ (f z - a)⁻¹
  have hg_ne : ∀ z ∈ ball c r \ {c}, f z - a ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (hε.trans_le (hmiss z hz))
  have hg_diff : DifferentiableOn ℂ g (ball c r \ {c}) :=
    (hf.sub (differentiableOn_const a)).inv hg_ne
  have hg_bdd : BddAbove (norm ∘ g '' (ball c r \ {c})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, g, norm_inv]
    exact inv_anti₀ hε (hmiss z hz)
  let G : ℂ → ℂ := update g c (limUnder (𝓝[≠] c) g)
  have hG_diff : DifferentiableOn ℂ G (ball c r) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr) hg_diff hg_bdd
  have hG_an : AnalyticAt ℂ G c := hG_diff.analyticAt (ball_mem_nhds c hr)
  have hG_not_zero : ¬ ∀ᶠ z in 𝓝 c, G z = 0 := by
    intro hzero
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.1 hzero
    let w : ℂ := c + (min (r / 2) (ρ / 2) : ℝ)
    have hmin_pos : 0 < min (r / 2) (ρ / 2) := lt_min (half_pos hr) (half_pos hρ)
    have hw_ne : w ≠ c := by
      intro hwc
      have : ((min (r / 2) (ρ / 2) : ℝ) : ℂ) = 0 := by
        simpa [w] using congrArg (· - c) hwc
      exact hmin_pos.ne' (Complex.ofReal_eq_zero.mp this)
    have hw_ball_r : w ∈ ball c r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_of_nonneg hmin_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hw_ball_rho : w ∈ ball c ρ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_of_nonneg hmin_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hρ)
    have hGw0 : G w = 0 := hρ_sub hw_ball_rho
    have hGwg : G w = g w := update_of_ne hw_ne _ _
    have hgw_ne : g w ≠ 0 := inv_ne_zero (hg_ne w ⟨hw_ball_r, hw_ne⟩)
    exact hgw_ne (hGwg.symm.trans hGw0)
  obtain ⟨k, h, hh_an, hh_ne, hG_fac⟩ :=
    hG_an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hG_not_zero
  have hh_inv_an : AnalyticAt ℂ h⁻¹ c := hh_an.inv hh_ne
  have h_eq_nhds : ∀ᶠ z in 𝓝 c,
      z ∈ ball c r ∧ G z = (z - c) ^ k * h z ∧ h z ≠ 0 ∧ AnalyticAt ℂ h⁻¹ z :=
    Filter.Eventually.and (ball_mem_nhds c hr) (hG_fac.and
      ((hh_an.continuousAt.eventually_ne hh_ne).and hh_inv_an.eventually_analyticAt))
  obtain ⟨r', hr', hr'_spec⟩ := Metric.nhds_basis_ball.mem_iff.1 h_eq_nhds
  let F : ℂ → ℂ := fun z ↦ (z - c) ^ k * a + h⁻¹ z
  have hF_diff : DifferentiableOn ℂ F (ball c r') := by
    refine (((differentiableOn_id.sub_const c).pow k).mul_const a).add fun z hz ↦ ?_
    exact (hr'_spec hz).2.2.2.differentiableAt.differentiableWithinAt
  have hF_eq : ∀ z ∈ ball c r' \ {c}, F z = (z - c) ^ k * f z := by
    intro z hz
    obtain ⟨hz_r, hGz, _, _⟩ := hr'_spec hz.1
    have hz_ne : z ≠ c := hz.2
    have hG_inv : (f z - a)⁻¹ = (z - c) ^ k * h z := by
      have hupd : G z = g z := update_of_ne hz_ne _ _
      simpa [G, g, hupd, smul_eq_mul] using hGz
    have hpow_ne : (z - c) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hz_ne)
    have hf_sub : f z - a = ((z - c) ^ k)⁻¹ * (h z)⁻¹ := by
      rw [← inv_inv (f z - a), hG_inv, mul_inv]
    calc
      F z = (z - c) ^ k * a + (h z)⁻¹ := rfl
      _ = (z - c) ^ k * a + (z - c) ^ k * (((z - c) ^ k)⁻¹ * (h z)⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      _ = (z - c) ^ k * a + (z - c) ^ k * (f z - a) := by rw [hf_sub]
      _ = (z - c) ^ k * f z := by ring
  have hF_an : AnalyticAt ℂ F c := hF_diff.analyticAt (ball_mem_nhds c hr')
  have hmer : MeromorphicAt f c := by
    rw [MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt]
    refine ⟨-(k : ℤ), F, hF_an, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr'), self_mem_nhdsWithin]
      with z hz hzne
    have hpow_ne : (z - c) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hzne)
    rw [zpow_neg, zpow_natCast, smul_eq_mul, hF_eq z ⟨hz, hzne⟩, ← mul_assoc,
      inv_mul_cancel₀ hpow_ne, one_mul]
  exact ⟨⟨k, r', F, hr', hF_diff, hF_eq⟩, hmer⟩

/-- **Casorati--Weierstrass dichotomy at an isolated singularity**: if `f : ℂ → ℂ` is complex
differentiable on `Metric.ball c r \ {c}` (`0 < r`), then either `f '' (Metric.ball c r \ {c})` is
dense in `ℂ`, or `f` is meromorphic at `c` (and in fact `z ↦ (z - c) ^ k * f z` extends
holomorphically across `c` on some smaller ball). -/
theorem dense_image_puncturedBall_or_meromorphicAt {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r \ {c})) :
    Dense (f '' (ball c r \ {c})) ∨
      ((∃ (k : ℕ) (r' : ℝ) (F : ℂ → ℂ), 0 < r' ∧
        DifferentiableOn ℂ F (ball c r') ∧
        ∀ z ∈ ball c r' \ {c}, F z = (z - c) ^ k * f z) ∧ MeromorphicAt f c) := by
  by_cases hdense : Dense (f '' (ball c r \ {c}))
  · exact Or.inl hdense
  · right
    rw [Metric.dense_iff] at hdense
    push Not at hdense
    obtain ⟨a, ε, hε, hdisj⟩ := hdense
    refine casoratiWeierstrass_at_point (a := a) hr hε hf fun z hz ↦ not_lt.mp fun hlt ↦ ?_
    exact Set.not_nonempty_iff_eq_empty.mpr hdisj
      ⟨f z, mem_ball_iff_norm.mpr hlt, mem_image_of_mem f hz⟩

end LocalCasoratiWeierstrass

section CasoratiWeierstrassAtInfty

/-- If an entire function `f : ℂ → ℂ` omits an open ball `Metric.ball a ε` (`0 < ε`) on an
exterior domain `{z : ℂ | R < ‖z‖}`, then `f` equals the evaluation map of some polynomial. -/
private theorem exists_eq_polynomial_eval_of_omits_exterior_ball {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a : ℂ} {R ε : ℝ} (hε : 0 < ε)
    (hmiss : ∀ z : ℂ, R < ‖z‖ → ε ≤ ‖f z - a‖) :
    ∃ p : ℂ[X], f = p.eval := by
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right R 1)
  let r : ℝ := R₀⁻¹
  have hr : 0 < r := inv_pos.mpr hR₀
  let f₀ : ℂ → ℂ := fun w ↦ f w⁻¹
  have hf₀_diff : DifferentiableOn ℂ f₀ (ball 0 r \ {0}) := by
    intro w hw
    have hw_ne : w ≠ 0 := hw.2
    exact ((hf w⁻¹).comp w (differentiableAt_inv hw_ne)).differentiableWithinAt
  have hinv_gt : ∀ w ∈ ball (0 : ℂ) r \ {0}, R < ‖w⁻¹‖ := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    have hw_lt : ‖w‖ < r := by simpa [mem_ball_zero_iff] using hw.1
    have hlt_inv : R₀ < ‖w‖⁻¹ := (lt_inv_comm₀ hw_pos hR₀).mp hw_lt
    rw [norm_inv]
    exact (le_max_left R 1).trans_lt hlt_inv
  have hf₀_miss : ∀ w ∈ ball (0 : ℂ) r \ {0}, ε ≤ ‖f₀ w - a‖ := fun w hw ↦
    hmiss w⁻¹ (hinv_gt w hw)
  obtain ⟨⟨k, r', F, hr', hF_diff, hF_eq⟩, _⟩ :=
    casoratiWeierstrass_at_point hr hε hf₀_diff hf₀_miss
  let ρ : ℝ := min (r' / 2) 1
  have hρ : 0 < ρ := lt_min (half_pos hr') one_pos
  have hF_cont : ContinuousOn F (closedBall 0 ρ) :=
    (hF_diff.mono (closedBall_subset_ball ((min_le_left _ _).trans_lt
      (half_lt_self hr')))).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).bddAbove_image hF_cont.norm
  have hO : f =O[cobounded ℂ] (· ^ k) := by
    refine Asymptotics.IsBigO.of_bound (max M 0) ?_
    filter_upwards [eventually_cobounded_le_norm ρ⁻¹] with z hz
    have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ).trans_le hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hinv_mem_cb : z⁻¹ ∈ closedBall (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff, norm_inv]
      exact (inv_le_comm₀ hρ hz_pos).mp hz
    have hinv_mem_ball : z⁻¹ ∈ ball (0 : ℂ) r' \ {0} :=
      ⟨closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr')) hinv_mem_cb,
        inv_ne_zero hz_ne⟩
    have hFz_eq : F z⁻¹ = z⁻¹ ^ k * f z := by
      have h := hF_eq z⁻¹ hinv_mem_ball
      simpa [f₀, sub_zero, inv_inv] using h
    have hFz_le : ‖F z⁻¹‖ ≤ max M 0 :=
      (hM (mem_image_of_mem (norm ∘ F) hinv_mem_cb)).trans (le_max_left M 0)
    have hfz_eq : f z = z ^ k * F z⁻¹ := by
      rw [hFz_eq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, one_mul]
    calc
      ‖f z‖ = ‖z‖ ^ k * ‖F z⁻¹‖ := by rw [hfz_eq, norm_mul, norm_pow]
      _ ≤ ‖z‖ ^ k * max M 0 :=
        mul_le_mul_of_nonneg_left hFz_le (pow_nonneg (norm_nonneg z) k)
      _ = max M 0 * ‖z ^ k‖ := by rw [norm_pow, mul_comm]
  obtain ⟨p, _, hp⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow hO
  exact ⟨p, hp⟩

/-- **Casorati--Weierstrass theorem at infinity (exterior density)**: if `f : ℂ → ℂ` is
transcendental entire, then for every `R : ℝ`, `f '' {z : ℂ | R < ‖z‖}` is dense in
`ℂ`. -/
theorem IsTranscendentalEntire.dense_image_exterior {f : ℂ → ℂ}
    (hf : IsTranscendentalEntire f) (R : ℝ) :
    Dense (f '' {z : ℂ | R < ‖z‖}) := by
  rw [Metric.dense_iff]
  intro a ε hε
  by_contra h_empty
  push Not at h_empty
  have hmiss : ∀ z : ℂ, R < ‖z‖ → ε ≤ ‖f z - a‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hmem : f z ∈ ball a ε ∩ f '' {z : ℂ | R < ‖z‖} :=
      ⟨mem_ball_iff_norm.mpr hlt, mem_image_of_mem f hz⟩
    rw [h_empty] at hmem
    exact hmem
  obtain ⟨p, hp⟩ := exists_eq_polynomial_eval_of_omits_exterior_ball hf.differentiable hε hmiss
  exact hf.ne_polynomial_eval p hp

/-- **Casorati--Weierstrass theorem at infinity (quantifier form)**: if `f : ℂ → ℂ` is
transcendental entire, then for every `a : ℂ`, `ε > 0`, and `R : ℝ`, there exists `z : ℂ`
with `R < ‖z‖` and `‖f z - a‖ < ε`. -/
theorem IsTranscendentalEntire.exists_norm_gt_norm_sub_lt {f : ℂ → ℂ}
    (hf : IsTranscendentalEntire f) (a : ℂ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ z : ℂ, R < ‖z‖ ∧ ‖f z - a‖ < ε := by
  obtain ⟨w, hw_ball, z, hz, rfl⟩ :=
    Metric.dense_iff.mp (hf.dense_image_exterior R) a ε hε
  exact ⟨z, hz, mem_ball_iff_norm.mp hw_ball⟩

/-- Every transcendental entire function has dense range in `ℂ`. -/
theorem IsTranscendentalEntire.dense_range {f : ℂ → ℂ} (hf : IsTranscendentalEntire f) :
    Dense (Set.range f) :=
  (hf.dense_image_exterior 0).mono (image_subset_range f _)

/-- **Riemann-sphere Casorati--Weierstrass theorem at infinity**: for any transcendental entire
function `f : ℂ → ℂ` and any neighborhood `V ∈ 𝓝 (∞ : OnePoint ℂ)` in the one-point
compactification `OnePoint ℂ`, `(OnePoint.some ∘ f) '' (OnePoint.some ⁻¹' V)` is dense in
`OnePoint ℂ`. -/
theorem IsTranscendentalEntire.dense_onePoint_image_nhds_infty {f : ℂ → ℂ}
    (hf : IsTranscendentalEntire f) {V : Set (OnePoint ℂ)}
    (hV : V ∈ 𝓝 (∞ : OnePoint ℂ)) :
    Dense ((OnePoint.some ∘ f) '' (OnePoint.some ⁻¹' V)) := by
  obtain ⟨K, ⟨-, hK_cpt⟩, hK_sub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hV
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  have hsub : {z : ℂ | max R 0 < ‖z‖} ⊆ OnePoint.some ⁻¹' V := by
    intro z hz
    have hzK : z ∉ K := fun hzK ↦ by
      have hz_le : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hzK)
      have hz_gt : R < ‖z‖ := (le_max_left R 0).trans_lt hz
      exact hz_gt.not_ge hz_le
    exact hK_sub (Or.inl ⟨z, hzK, rfl⟩)
  have hdense_C : Dense (f '' {z : ℂ | max R 0 < ‖z‖}) :=
    hf.dense_image_exterior (max R 0)
  have hdense_OP : Dense (OnePoint.some '' (f '' {z : ℂ | max R 0 < ‖z‖})) :=
    OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe hdense_C
  refine hdense_OP.mono ?_
  rw [← Set.image_comp]
  exact Set.image_mono hsub

end CasoratiWeierstrassAtInfty

section Examples

/-- The complex exponential `Complex.exp` is transcendental entire. -/
theorem isTranscendentalEntire_exp : IsTranscendentalEntire Complex.exp := by
  refine ⟨Complex.differentiable_exp, fun p hp ↦ ?_⟩
  have hexp_eval : ∀ x : ℝ, Real.exp x = ‖p.eval (x : ℂ)‖ := by
    intro x
    have h := congrArg (fun g : ℂ → ℂ ↦ ‖g (x : ℂ)‖) hp
    simpa [Complex.norm_exp_ofReal] using h
  have hO : (fun x : ℝ ↦ Real.exp x) =O[atTop] fun x : ℝ ↦ x ^ p.natDegree := by
    have hpoly : (fun x : ℝ ↦ p.eval (x : ℂ)) =O[atTop] fun x : ℝ ↦ x ^ p.natDegree := by
      have h_tend : Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
      have hc := p.isBigO_cobounded_pow_natDegree.comp_tendsto h_tend
      refine hc.norm_right.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [abs_of_nonneg hx]
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hpoly.norm_left
    filter_upwards with x
    simp [hexp_eval x]
  have h_id : (fun x : ℝ ↦ x ^ (p.natDegree + 1)) =o[atTop] fun x : ℝ ↦ x ^ p.natDegree :=
    (Real.isLittleO_pow_exp_atTop (n := p.natDegree + 1)).trans_isBigO hO
  have h_not : (fun x : ℝ ↦ x ^ p.natDegree) =o[atTop] fun x : ℝ ↦ x ^ (p.natDegree + 1) :=
    Asymptotics.isLittleO_pow_pow_atTop_of_lt (Nat.lt_succ_self _)
  exact absurd (h_id.trans h_not) (Asymptotics.isLittleO_irrefl' <|
    (eventually_gt_atTop (0 : ℝ)).frequently.mono fun x hx ↦
      norm_ne_zero_iff.mpr (pow_ne_zero _ hx.ne'))

/-- For `a ≠ 0` and `b ≠ 0`, `z ↦ a * Complex.exp (b * z) + c` is transcendental entire. -/
theorem isTranscendentalEntire_const_mul_exp_add {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsTranscendentalEntire (fun z ↦ a * Complex.exp (b * z) + c) := by
  refine ⟨((Complex.differentiable_exp.comp
    (differentiable_id.const_mul b)).const_mul a).add_const c, fun p hp ↦ ?_⟩
  let q : ℂ[X] :=
    Polynomial.C a⁻¹ * ((p.comp (Polynomial.C b⁻¹ * Polynomial.X)) - Polynomial.C c)
  refine isTranscendentalEntire_exp.ne_polynomial_eval q ?_
  ext z
  have h := congrFun hp (b⁻¹ * z)
  have hmul : b * (b⁻¹ * z) = z := by
    rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  rw [hmul] at h
  simp only [q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, ← h]
  field_simp [ha]
  ring

/-- The complex sine `Complex.sin` is transcendental entire. -/
theorem isTranscendentalEntire_sin : IsTranscendentalEntire Complex.sin := by
  refine ⟨Complex.differentiable_sin, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have h := congrFun hp (Real.pi / 2 : ℂ)
    simp at h
  · have hfin : ({z : ℂ | p.eval z = 0}).Finite := Polynomial.finite_setOfPred_isRoot hp0
    have hinf : ({z : ℂ | Complex.sin z = 0}).Infinite := by
      refine (Set.infinite_range_of_injective (f := fun k : ℤ ↦ (k : ℂ) * Real.pi) ?_).mono ?_
      · intro k₁ k₂ hk
        exact_mod_cast mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hk
      · rintro _ ⟨k, rfl⟩
        exact Complex.sin_int_mul_pi k
    have heq : {z : ℂ | Complex.sin z = 0} = {z : ℂ | p.eval z = 0} := by
      ext z
      simp [congrFun hp z]
    rw [heq] at hinf
    exact hinf hfin

/-- The function `z ↦ z + Complex.exp z - 1` is transcendental entire. -/
theorem isTranscendentalEntire_add_exp_sub_one :
    IsTranscendentalEntire (fun z : ℂ ↦ z + Complex.exp z - 1) := by
  refine ⟨((differentiable_id.add Complex.differentiable_exp).sub_const 1), fun p hp ↦ ?_⟩
  refine isTranscendentalEntire_exp.ne_polynomial_eval (p - Polynomial.X + Polynomial.C 1) ?_
  ext z
  have h := congrFun hp z
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -h.symm

/-- Every integer multiple `2 * Real.pi * Complex.I * k` is fixed by
`z ↦ z + Complex.exp z - 1`. -/
theorem add_exp_sub_one_two_pi_I_mul_int (k : ℤ) :
    (2 * Real.pi * Complex.I * k) + Complex.exp (2 * Real.pi * Complex.I * k) - 1 =
      2 * Real.pi * Complex.I * k := by
  have hexp : Complex.exp (2 * Real.pi * Complex.I * k) = 1 := by
    rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (k : ℂ)]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hexp, add_sub_cancel_right]

end Examples

end Complex
