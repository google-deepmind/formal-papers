module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.Schwarz

/-!
# Jack's Lemma, Miller–Mocanu Differential Subordination, and Half-Plane Subordination

This module develops foundational tools in geometric function theory on `Metric.ball (0 : ℂ) 1`:

1. **Jack's lemma (`Complex.exists_deriv_eq_mul_of_isMaxOn_closedBall`, `Complex.jack_lemma`)**:
   if `q : ℂ → ℂ` is complex differentiable on an open set containing `Metric.closedBall 0 r` and
   attains a nonzero maximum modulus on `Metric.closedBall 0 r` at `z₀ ∈ Metric.sphere 0 r`, then
   `z₀ * deriv q z₀ = (k : ℂ) * q z₀` for some real `k ≥ 0`; when `0 < r` and `q 0 = 0`, one has
   `1 ≤ k`.
2. **Miller–Mocanu positive-real-part differential subordination
   (`Complex.re_pos_of_differentialSubordination`)**:
   if `p` is complex differentiable on `Metric.ball 0 1` with `0 < (p 0).re` and
   `ψ (p z) (z * deriv p z) z ∈ Ξ` throughout `Metric.ball 0 1`, where `ψ (iρ) σ z ∉ Ξ` whenever
   `σ ≤ -‖p 0 - iρ‖^2 / (2 * (p 0).re)`, then `0 < (p z).re` for all `z ∈ Metric.ball 0 1`.
3. **Cayley–Carathéodory half-plane subordination
   (`Complex.cayleyCaratheodoryKernel_image_ball`, `Complex.isSubordinate_mul_div_one_sub_iff`)**:
   conformal bijectivity of `Complex.cayleyCaratheodoryKernel` onto the open right half-plane
   and the exact real-part equivalence for subordination to `z ↦ a * z / (1 - z)` (`0 < a`).

## Main declarations

* `Complex.exists_deriv_eq_mul_of_isMaxOn_closedBall`, `Complex.jack_lemma`,
  `Complex.norm_deriv_ge_of_isMaxOn_closedBall`: Jack's boundary derivative lemma.
* `Complex.re_pos_of_differentialSubordination`,
  `Complex.exists_differentialSubordination_witness`,
  `Complex.not_forall_re_pos_of_drop_admissibility`: Miller–Mocanu positive-real-part lemma,
  non-vacuity witness, and sharpness counterexample.
* `Complex.cayleyCaratheodoryKernel_injOn`,
  `Complex.cayleyCaratheodoryKernel_mapsTo_rightHalfPlane`,
  `Complex.cayleyCaratheodoryKernel_image_ball`, `Complex.isSubordinate_mul_div_one_sub_iff`:
  Cayley–Carathéodory conformal bijection and right-half-plane subordination criterion.

## References

* Rahim Kargar, Hesam Mahzoon, *Notes on the starlike log--harmonic mappings of order alpha*,
  arXiv:1711.00896 (2017) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Jack's boundary derivative lemma -/

section JackLemma

private lemma hasDerivAt_normSq_real {u : ℝ → ℂ} {u' : ℂ} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t : ℝ ↦ normSq (u t)) (2 * (starRingEnd ℂ (u t₀) * u').re) t₀ := by
  have hre : HasDerivAt (fun t : ℝ ↦ (u t).re) u'.re t₀ :=
    reCLM.hasFDerivAt.comp_hasDerivAt t₀ hu
  have him : HasDerivAt (fun t : ℝ ↦ (u t).im) u'.im t₀ :=
    imCLM.hasFDerivAt.comp_hasDerivAt t₀ hu
  have hsq : HasDerivAt (fun t : ℝ ↦ (u t).re * (u t).re + (u t).im * (u t).im)
      ((u'.re * (u t₀).re + (u t₀).re * u'.re) + (u'.im * (u t₀).im + (u t₀).im * u'.im)) t₀ :=
    (hre.mul hre).add (him.mul him)
  refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [normSq_apply]
  · simp only [mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add]
    ring

private lemma deriv_mul_radial_is_real {U : Set ℂ} (hU : IsOpen U) {r : ℝ}
    (hsub : closedBall (0 : ℂ) r ⊆ U) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) r) (hmax : IsMaxOn (norm ∘ q) (closedBall 0 r) z₀) :
    (starRingEnd ℂ (q z₀) * (z₀ * deriv q z₀)).im = 0 := by
  let γ : ℝ → ℂ := fun θ ↦ z₀ * Complex.exp ((θ : ℂ) * I)
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ closedBall (0 : ℂ) r := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      mem_sphere_zero_iff_norm.mp hz₀]
  have hγ_d : HasDerivAt γ (z₀ * I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * I) I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
    have h2 : HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) (Complex.exp (0 * I) * I) 0 :=
      (hasDerivAt_exp _).comp 0 h1
    simpa [γ] using h2.const_mul z₀
  have hq_d : HasDerivAt q (deriv q z₀) (γ 0) := by
    rw [hγ0]
    exact (hq.differentiableAt (hU.mem_nhds (hsub (sphere_subset_closedBall hz₀)))).hasDerivAt
  have hcomp : HasDerivAt (q ∘ γ) (deriv q z₀ * (z₀ * I)) 0 := hq_d.comp 0 hγ_d
  have hφ_d : HasDerivAt (fun θ : ℝ ↦ normSq (q (γ θ)))
      (2 * (starRingEnd ℂ (q z₀) * (deriv q z₀ * (z₀ * I))).re) 0 := by
    simpa [γ] using hasDerivAt_normSq_real hcomp
  have hφ_max : IsLocalMax (fun θ : ℝ ↦ normSq (q (γ θ))) 0 := by
    filter_upwards with θ
    have hle : ‖q (γ θ)‖ ≤ ‖q z₀‖ := hmax (hγ_mem θ)
    simpa only [normSq_eq_norm_sq, hγ0] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have h0 : 2 * (starRingEnd ℂ (q z₀) * (deriv q z₀ * (z₀ * I))).re = 0 :=
    hφ_max.hasDerivAt_eq_zero hφ_d
  have hmul : starRingEnd ℂ (q z₀) * (deriv q z₀ * (z₀ * I)) =
      (starRingEnd ℂ (q z₀) * (z₀ * deriv q z₀)) * I := by ring
  rw [hmul, mul_I_re] at h0
  linarith

private lemma tendsto_radial_normSq_slope {U : Set ℂ} (hU : IsOpen U) {r : ℝ}
    (hsub : closedBall (0 : ℂ) r ⊆ U) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) r) {k : ℝ}
    (heq : z₀ * deriv q z₀ = (k : ℂ) * q z₀) :
    Tendsto (fun t : ℝ ↦ (normSq (q ((t : ℂ) * z₀)) - normSq (q z₀)) / (t - 1)) (𝓝[<] 1)
      (𝓝 (2 * k * normSq (q z₀))) := by
  let ρ : ℝ → ℂ := fun t ↦ (t : ℂ) * z₀
  let ψ : ℝ → ℝ := fun t ↦ normSq (q (ρ t))
  have hρ1 : ρ 1 = z₀ := by simp [ρ]
  have hρ_d : HasDerivAt ρ z₀ 1 := by
    simpa [ρ] using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z₀
  have hq_d : HasDerivAt q (deriv q z₀) (ρ 1) := by
    rw [hρ1]
    exact (hq.differentiableAt (hU.mem_nhds (hsub (sphere_subset_closedBall hz₀)))).hasDerivAt
  have hcomp : HasDerivAt (q ∘ ρ) (deriv q z₀ * z₀) 1 := hq_d.comp 1 hρ_d
  have hψ_d : HasDerivAt ψ (2 * k * normSq (q z₀)) 1 := by
    have hd := hasDerivAt_normSq_real hcomp
    have hid : (starRingEnd ℂ (q z₀) * (deriv q z₀ * z₀)).re = k * normSq (q z₀) := by
      rw [show deriv q z₀ * z₀ = (k : ℂ) * q z₀ by linear_combination heq]
      rw [show starRingEnd ℂ (q z₀) * ((k : ℂ) * q z₀) =
          ((k : ℂ) * (q z₀ * starRingEnd ℂ (q z₀))) by ring, mul_conj]
      simp [← ofReal_mul]
    simpa [ψ, ρ, hid, mul_assoc] using hd
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
    (nhdsWithin_mono (1 : ℝ) (s := Set.Iio (1 : ℝ)) fun t ht ↦ ne_of_lt ht)
  exact hslope.congr fun t ↦ by simp [ψ, ρ, slope_def_field]

/-- If `q : ℂ → ℂ` is complex differentiable on an open set containing `Metric.closedBall 0 r`
and attains a nonzero maximum modulus on `Metric.closedBall 0 r` at `z₀ ∈ sphere 0 r`, then
`z₀ * deriv q z₀ = (k : ℂ) * q z₀` for some nonnegative real `k : ℝ`. -/
theorem exists_deriv_eq_mul_of_isMaxOn_closedBall {r : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedBall (0 : ℂ) r ⊆ U) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q U) {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) r)
    (hmax : IsMaxOn (norm ∘ q) (closedBall 0 r) z₀) (hq0 : q z₀ ≠ 0) :
    ∃ k : ℝ, 0 ≤ k ∧ z₀ * deriv q z₀ = (k : ℂ) * q z₀ := by
  let k : ℝ := (z₀ * deriv q z₀ / q z₀).re
  have him : (z₀ * deriv q z₀ / q z₀).im = 0 := by
    have him0 := deriv_mul_radial_is_real hU hsub hq hz₀ hmax
    have hns : (normSq (q z₀) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr hq0).ne'
    have hcc : starRingEnd ℂ (q z₀) * q z₀ = (normSq (q z₀) : ℂ) := by
      rw [mul_comm, mul_conj]
    have heq : z₀ * deriv q z₀ / q z₀ =
        (starRingEnd ℂ (q z₀) * (z₀ * deriv q z₀)) / (normSq (q z₀) : ℂ) := by
      rw [div_eq_div_iff hq0 hns]
      linear_combination -(z₀ * deriv q z₀) * hcc
    rw [heq, div_ofReal_im, him0, zero_div]
  have heq_mul : z₀ * deriv q z₀ = (k : ℂ) * q z₀ := by
    have hk_eq : (k : ℂ) = z₀ * deriv q z₀ / q z₀ := Complex.ext rfl (by simp [him])
    rw [hk_eq, div_mul_cancel₀ _ hq0]
  refine ⟨k, ?_, heq_mul⟩
  have htend := tendsto_radial_normSq_slope hU hsub hq hz₀ heq_mul
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[<] 1,
      0 ≤ (normSq (q ((t : ℂ) * z₀)) - normSq (q z₀)) / (t - 1) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hmem : (t : ℂ) * z₀ ∈ closedBall (0 : ℂ) r := by
      have hr : 0 ≤ r := (mem_sphere_zero_iff_norm.mp hz₀).symm ▸ norm_nonneg z₀
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        mem_sphere_zero_iff_norm.mp hz₀]
      nlinarith [ht.2]
    have hle : normSq (q ((t : ℂ) * z₀)) ≤ normSq (q z₀) := by
      simpa only [normSq_eq_norm_sq] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmax hmem)
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr ht.2.le)
  have hlim : 0 ≤ 2 * k * normSq (q z₀) := ge_of_tendsto htend hnonneg
  have hns_pos : 0 < normSq (q z₀) := normSq_pos.mpr hq0
  nlinarith

/-- **Jack's lemma.** If `q : ℂ → ℂ` is complex differentiable on an open set containing
`Metric.closedBall 0 r` (`0 < r`), satisfies `q 0 = 0`, and attains a nonzero maximum modulus on
`Metric.closedBall 0 r` at `z₀ ∈ Metric.sphere 0 r`, then `z₀ * deriv q z₀ = (k : ℂ) * q z₀` for
some real `k ≥ 1`. -/
theorem jack_lemma {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall (0 : ℂ) r ⊆ U) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q U)
    (hq_zero : q 0 = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) r)
    (hmax : IsMaxOn (norm ∘ q) (closedBall 0 r) z₀) (hq0 : q z₀ ≠ 0) :
    ∃ k : ℝ, 1 ≤ k ∧ z₀ * deriv q z₀ = (k : ℂ) * q z₀ := by
  obtain ⟨k, _, heq_mul⟩ := exists_deriv_eq_mul_of_isMaxOn_closedBall hU hsub hq hz₀ hmax hq0
  refine ⟨k, ?_, heq_mul⟩
  let Q : ℂ → ℂ := fun u ↦ q ((r : ℂ) * u) / q z₀
  have hQ_maps : MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (ball 0 1) U := fun u hu ↦
    hsub (by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hu)).le)
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 1) :=
    (hq.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hQ_maps).div_const _
  have hQ_ball : MapsTo Q (ball 0 1) (closedBall 0 1) := fun u hu ↦ by
    have hmem : (r : ℂ) * u ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hu)).le
    rw [mem_closedBall_zero_iff, show Q u = q ((r : ℂ) * u) / q z₀ from rfl, norm_div]
    exact (div_le_one (norm_pos_iff.mpr hq0)).mpr (hmax hmem)
  have hQ0 : Q 0 = 0 := by simp [Q, hq_zero]
  have hschwarz : ∀ u ∈ ball (0 : ℂ) 1, ‖Q u‖ ≤ ‖u‖ := fun u hu ↦
    norm_le_norm_of_mapsTo_ball hQ_diff hQ_ball hQ0 (mem_ball_zero_iff.mp hu)
  have htend_rhs := tendsto_radial_normSq_slope hU hsub hq hz₀ heq_mul
  have htend_lhs : Tendsto (fun t : ℝ ↦ (t + 1) * normSq (q z₀)) (𝓝[<] 1)
      (𝓝 (2 * normSq (q z₀))) := by
    have hlim : Tendsto (fun t : ℝ ↦ (t + 1) * normSq (q z₀)) (𝓝 1)
        (𝓝 ((1 + 1) * normSq (q z₀))) :=
      ((continuous_id.add continuous_const).mul continuous_const).continuousAt.tendsto
    simpa [one_add_one_eq_two] using hlim.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ t : ℝ in 𝓝[<] 1,
      (t + 1) * normSq (q z₀) ≤ (normSq (q ((t : ℂ) * z₀)) - normSq (q z₀)) / (t - 1) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    let u : ℂ := (t : ℂ) * (z₀ / (r : ℂ))
    have hu_norm : ‖u‖ = t := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hz₀, div_self hr.ne', mul_one]
    have hu_mem : u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu_norm]; exact ht.2
    have hru : (r : ℂ) * u = (t : ℂ) * z₀ := by
      have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      simp only [u]
      field_simp [hr0]
    have hnorm : ‖q ((t : ℂ) * z₀)‖ ≤ t * ‖q z₀‖ := by
      have hs := hschwarz u hu_mem
      rw [show Q u = q ((r : ℂ) * u) / q z₀ from rfl, hru, norm_div, hu_norm,
        div_le_iff₀ (norm_pos_iff.mpr hq0)] at hs
      exact hs
    have hnsq : normSq (q ((t : ℂ) * z₀)) ≤ t ^ 2 * normSq (q z₀) := by
      rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
      calc ‖q ((t : ℂ) * z₀)‖ ^ 2 ≤ (t * ‖q z₀‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht.1.le (norm_nonneg _))).mpr hnorm
        _ = t ^ 2 * ‖q z₀‖ ^ 2 := by ring
    have ht1 : t - 1 < 0 := sub_neg.mpr ht.2
    have hnum : normSq (q ((t : ℂ) * z₀)) - normSq (q z₀) ≤
        (t - 1) * ((t + 1) * normSq (q z₀)) := by
      nlinarith
    exact (le_div_iff_of_neg ht1).mpr (by linarith)
  have hle : 2 * normSq (q z₀) ≤ 2 * k * normSq (q z₀) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hbound
  have hns_pos : 0 < normSq (q z₀) := normSq_pos.mpr hq0
  nlinarith

/-- Lower derivative modulus bound at a boundary maximum in Jack's lemma: under the hypotheses of
`Complex.jack_lemma`, `‖q z₀‖ ≤ r * ‖deriv q z₀‖`. -/
theorem norm_deriv_ge_of_isMaxOn_closedBall {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall (0 : ℂ) r ⊆ U) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q U)
    (hq_zero : q 0 = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ sphere (0 : ℂ) r)
    (hmax : IsMaxOn (norm ∘ q) (closedBall 0 r) z₀) (hq0 : q z₀ ≠ 0) :
    ‖q z₀‖ ≤ r * ‖deriv q z₀‖ := by
  obtain ⟨k, hk, heq⟩ := jack_lemma hr hU hsub hq hq_zero hz₀ hmax hq0
  have hnorm : r * ‖deriv q z₀‖ = k * ‖q z₀‖ := by
    have h1 := congrArg norm heq
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      mem_sphere_zero_iff_norm.mp hz₀] at h1
    exact h1
  rw [hnorm]
  exact le_mul_of_one_le_left (norm_nonneg _) hk

end JackLemma

/-! ### Miller–Mocanu positive-real-part differential subordination -/

section MillerMocanu

private lemma normSq_add_conj_sub_normSq_sub (w b : ℂ) :
    normSq (w + starRingEnd ℂ b) - normSq (w - b) = 4 * w.re * b.re := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, conj_re, conj_im]
  ring

private lemma exists_min_norm_re_nonpos {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1))
    (hbad : ∃ z ∈ ball (0 : ℂ) 1, (p z).re ≤ 0) :
    ∃ z₀ ∈ ball (0 : ℂ) 1, (p z₀).re ≤ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, (p z).re ≤ 0 → ‖z₀‖ ≤ ‖z‖ := by
  let T : Set ℂ := {z ∈ ball (0 : ℂ) 1 | (p z).re ≤ 0}
  obtain ⟨z₁, hz₁_ball, hz₁_re⟩ := hbad
  have hT_ne : (norm '' T).Nonempty := ⟨‖z₁‖, z₁, ⟨hz₁_ball, hz₁_re⟩, rfl⟩
  let r₀ : ℝ := sInf (norm '' T)
  have hr₀_ge : 0 ≤ r₀ := le_csInf hT_ne (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z)
  have hr₀_lt : r₀ < 1 :=
    lt_of_le_of_lt
      (csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩ ⟨z₁, ⟨hz₁_ball, hz₁_re⟩, rfl⟩)
      (mem_ball_zero_iff.mp hz₁_ball)
  let R : ℝ := (r₀ + 1) / 2
  have hr₀_lt_R : r₀ < R := by dsimp only [R]; linarith
  have hR_lt_one : R < 1 := by dsimp only [R]; linarith
  let K : Set ℂ := closedBall (0 : ℂ) R ∩ {z : ℂ | (p z).re ≤ 0}
  have hK_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hR_lt_one
  have hK_closed : IsClosed K := by
    have hcont : ContinuousOn (fun z : ℂ ↦ (p z).re) (closedBall (0 : ℂ) R) :=
      Complex.continuous_re.comp_continuousOn (hp.continuousOn.mono hK_sub)
    have hpre : IsClosed {z ∈ closedBall (0 : ℂ) R | (p z).re ≤ 0} :=
      hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    simpa [K, Set.inter_def] using hpre
  have hK_compact : IsCompact K := isCompact_closedBall (0 : ℂ) R |>.of_isClosed_subset hK_closed
    inter_subset_left
  have hK_ne : K.Nonempty := by
    obtain ⟨_, ⟨z₂, hz₂, rfl⟩, hz₂_lt⟩ := exists_lt_of_csInf_lt hT_ne hr₀_lt_R
    exact ⟨z₂, mem_closedBall_zero_iff.mpr hz₂_lt.le, hz₂.2⟩
  obtain ⟨z₀, hz₀_K, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine ⟨z₀, hK_sub hz₀_K.1, hz₀_K.2, fun z hz_ball hz_re ↦ ?_⟩
  by_cases hz_R : ‖z‖ ≤ R
  · exact hz₀_min ⟨mem_closedBall_zero_iff.mpr hz_R, hz_re⟩
  · push Not at hz_R
    obtain ⟨z₂, hz₂_K⟩ := hK_ne
    have h1 : ‖z₀‖ ≤ ‖z₂‖ := hz₀_min hz₂_K
    have h2 : ‖z₂‖ ≤ R := mem_closedBall_zero_iff.mp hz₂_K.1
    linarith

/-- **Miller–Mocanu positive-real-part differential subordination lemma.**
Let `Ξ : Set ℂ`, let `b : ℂ` satisfy `0 < b.re`, and suppose `ψ : ℂ → ℂ → ℂ → ℂ` satisfies
`ψ (ρ * I) σ z ∉ Ξ` for every real `ρ`, every real `σ ≤ -‖b - ρ * I‖ ^ 2 / (2 * b.re)`, and
every `z ∈ Metric.ball (0 : ℂ) 1`. If `p : ℂ → ℂ` is complex differentiable on `Metric.ball 0 1`
with `p 0 = b` and `ψ (p z) (z * deriv p z) z ∈ Ξ` for all `z ∈ Metric.ball 0 1`, then
`0 < (p z).re` for all `z ∈ Metric.ball 0 1`. -/
theorem re_pos_of_differentialSubordination {Ξ : Set ℂ} {b : ℂ} (hb : 0 < b.re)
    {ψ : ℂ → ℂ → ℂ → ℂ}
    (hadm : ∀ ρ σ : ℝ, σ ≤ -‖b - (ρ : ℂ) * I‖ ^ 2 / (2 * b.re) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) z ∉ Ξ)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = b)
    (hψ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ξ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, hz₀_ball, hz₀_re_le, hz₀_min⟩ := exists_min_norm_re_nonpos hp hnot
  set r₀ : ℝ := ‖z₀‖
  have hr₀_pos : 0 < r₀ := by
    by_contra hr0
    have hz0 : z₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hr0) (norm_nonneg z₀))
    rw [hz0, hp0] at hz₀_re_le
    linarith
  have hr₀_lt : r₀ < 1 := mem_ball_zero_iff.mp hz₀_ball
  have hball_pos : ∀ z ∈ ball (0 : ℂ) r₀, 0 < (p z).re := fun z hz ↦ by
    by_contra hle
    push Not at hle
    have hz_ball : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀_lt.le hz
    have hmin := hz₀_min z hz_ball hle
    linarith [mem_ball_zero_iff.mp hz]
  have hclosed_nonneg : ∀ z ∈ closedBall (0 : ℂ) r₀, 0 ≤ (p z).re := fun z hz ↦ by
    by_cases hz_lt : ‖z‖ < r₀
    · exact (hball_pos z (mem_ball_zero_iff.mpr hz_lt)).le
    · have hcont : ContinuousAt (fun t : ℝ ↦ (p ((t : ℂ) * z)).re) 1 := by
        have hpc : ContinuousAt p (((1 : ℝ) : ℂ) * z) := by
          simpa using hp.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (closedBall_subset_ball hr₀_lt hz))
        have hmul : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * z) 1 :=
          (Complex.continuous_ofReal.mul continuous_const).continuousAt
        exact Complex.continuous_re.continuousAt.comp
          (ContinuousAt.comp (g := p) (f := fun t : ℝ ↦ (t : ℂ) * z) hpc hmul)
      have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 ≤ (p ((t : ℂ) * z)).re := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hmem : (t : ℂ) * z ∈ ball (0 : ℂ) r₀ := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          have hzr : ‖z‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz
          nlinarith [ht.2]
        exact (hball_pos _ hmem).le
      simpa using ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hz₀_re_eq : (p z₀).re = 0 :=
    le_antisymm hz₀_re_le (hclosed_nonneg z₀ (mem_closedBall_zero_iff.mpr le_rfl))
  let ρ : ℝ := (p z₀).im
  have hpz₀ : p z₀ = (ρ : ℂ) * I := by
    apply Complex.ext
    · simp [hz₀_re_eq]
    · simp [ρ]
  let U : Set ℂ := {z ∈ ball (0 : ℂ) 1 | -b.re < (p z).re}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_ball, hz_re⟩
    have hcont : ContinuousAt (fun w : ℂ ↦ (p w).re) z :=
      Complex.continuous_re.continuousAt.comp
        (hp.continuousOn.continuousAt (isOpen_ball.mem_nhds hz_ball))
    exact Filter.inter_mem (isOpen_ball.mem_nhds hz_ball) (hcont.eventually (Ioi_mem_nhds hz_re))
  have hsub : closedBall (0 : ℂ) r₀ ⊆ U := fun z hz ↦
    ⟨closedBall_subset_ball hr₀_lt hz, by linarith [hclosed_nonneg z hz]⟩
  let q : ℂ → ℂ := fun z ↦ (p z - b) / (p z + starRingEnd ℂ b)
  have hden_ne : ∀ z ∈ U, p z + starRingEnd ℂ b ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg re h0
    simp only [add_re, conj_re, zero_re] at hre
    linarith [hz.2]
  have hpU : DifferentiableOn ℂ p U := hp.mono (fun _ hz ↦ hz.1)
  have hq_diff : DifferentiableOn ℂ q U :=
    (hpU.sub (differentiableOn_const b)).div
      (hpU.add (differentiableOn_const (starRingEnd ℂ b))) hden_ne
  have hq_zero : q 0 = 0 := by simp [q, hp0]
  have hq_norm_le : ∀ z ∈ closedBall (0 : ℂ) r₀, ‖q z‖ ≤ 1 := fun z hz ↦ by
    have hne := hden_ne z (hsub hz)
    have hns_diff := normSq_add_conj_sub_normSq_sub (p z) b
    have hnn : 0 ≤ 4 * (p z).re * b.re :=
      mul_nonneg (mul_nonneg (by norm_num) (hclosed_nonneg z hz)) hb.le
    have hsq : ‖p z - b‖ ^ 2 ≤ ‖p z + starRingEnd ℂ b‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      linarith
    rw [show q z = (p z - b) / (p z + starRingEnd ℂ b) from rfl, norm_div,
      div_le_one (norm_pos_iff.mpr hne)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hq_z₀_norm : ‖q z₀‖ = 1 := by
    have hne := hden_ne z₀ (hsub (mem_closedBall_zero_iff.mpr le_rfl))
    have hns_diff := normSq_add_conj_sub_normSq_sub (p z₀) b
    rw [hz₀_re_eq, mul_zero, zero_mul] at hns_diff
    have hsq : ‖p z₀ - b‖ ^ 2 = ‖p z₀ + starRingEnd ℂ b‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      linarith
    have hnm : ‖p z₀ - b‖ = ‖p z₀ + starRingEnd ℂ b‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [show q z₀ = (p z₀ - b) / (p z₀ + starRingEnd ℂ b) from rfl, norm_div, hnm,
      div_self (norm_pos_iff.mpr hne).ne']
  have hq_z₀_ne : q z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq_z₀_norm
    norm_num at hq_z₀_norm
  have hmax : IsMaxOn (norm ∘ q) (closedBall 0 r₀) z₀ := fun z hz ↦ by
    simp only [Function.comp_apply, hq_z₀_norm]
    exact hq_norm_le z hz
  obtain ⟨k, hk, hjack⟩ := jack_lemma hr₀_pos hU_open hsub hq_diff hq_zero
    (mem_sphere_zero_iff_norm.mpr rfl) hmax hq_z₀_ne
  have hp_at : HasDerivAt p (deriv p z₀) z₀ :=
    (hp.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
  have hden_z₀ : p z₀ + starRingEnd ℂ b ≠ 0 :=
    hden_ne z₀ (hsub (mem_closedBall_zero_iff.mpr le_rfl))
  have hq_at : HasDerivAt q
      (((deriv p z₀ * (p z₀ + starRingEnd ℂ b)) - (p z₀ - b) * deriv p z₀) /
        (p z₀ + starRingEnd ℂ b) ^ 2) z₀ :=
    (hp_at.sub_const b).div (hp_at.add_const (starRingEnd ℂ b)) hden_z₀
  have hderiv_q : deriv q z₀ = 2 * (b.re : ℂ) * deriv p z₀ / (p z₀ + starRingEnd ℂ b) ^ 2 := by
    rw [hq_at.deriv]
    congr 1
    have hbb : b + starRingEnd ℂ b = 2 * (b.re : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    linear_combination deriv p z₀ * hbb
  have hprod : 2 * (b.re : ℂ) * (z₀ * deriv p z₀) =
      (k : ℂ) * (p z₀ - b) * (p z₀ + starRingEnd ℂ b) := by
    have h1 : z₀ * deriv q z₀ =
        (2 * (b.re : ℂ) * (z₀ * deriv p z₀)) / (p z₀ + starRingEnd ℂ b) ^ 2 := by
      rw [hderiv_q]; ring
    have h2 : (k : ℂ) * q z₀ =
        ((k : ℂ) * (p z₀ - b) * (p z₀ + starRingEnd ℂ b)) / (p z₀ + starRingEnd ℂ b) ^ 2 := by
      change (k : ℂ) * ((p z₀ - b) / (p z₀ + starRingEnd ℂ b)) = _
      field_simp [hden_z₀]
    rw [h1, h2] at hjack
    exact div_left_inj₀ (pow_ne_zero 2 hden_z₀) |>.mp hjack
  have hrhs : (p z₀ - b) * (p z₀ + starRingEnd ℂ b) = -(‖b - (ρ : ℂ) * I‖ ^ 2 : ℂ) := by
    rw [hpz₀]
    have hconj : starRingEnd ℂ (b - (ρ : ℂ) * I) = starRingEnd ℂ b + (ρ : ℂ) * I := by
      simp [map_sub, map_mul, conj_ofReal, conj_I]
    calc ((ρ : ℂ) * I - b) * ((ρ : ℂ) * I + starRingEnd ℂ b)
        = -((b - (ρ : ℂ) * I) * (starRingEnd ℂ b + (ρ : ℂ) * I)) := by ring
      _ = -((b - (ρ : ℂ) * I) * starRingEnd ℂ (b - (ρ : ℂ) * I)) := by rw [hconj]
      _ = -(‖b - (ρ : ℂ) * I‖ ^ 2 : ℂ) := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
  let σ : ℝ := -k * (‖b - (ρ : ℂ) * I‖ ^ 2 / (2 * b.re))
  have hz₀_dp : z₀ * deriv p z₀ = (σ : ℂ) := by
    have hb2 : 2 * (b.re : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hb.ne')
    rw [mul_assoc (k : ℂ), hrhs, mul_neg] at hprod
    have hσ_c : (σ : ℂ) = -((k : ℂ) * (‖b - (ρ : ℂ) * I‖ ^ 2 : ℂ)) / (2 * (b.re : ℂ)) := by
      simp only [σ, ofReal_mul, ofReal_neg, ofReal_div, ofReal_pow, ofReal_ofNat]
      ring
    rw [hσ_c, eq_div_iff hb2, mul_comm _ (2 * (b.re : ℂ))]
    exact hprod
  have hσ_le : σ ≤ -‖b - (ρ : ℂ) * I‖ ^ 2 / (2 * b.re) := by
    have hnum_nn : 0 ≤ ‖b - (ρ : ℂ) * I‖ ^ 2 / (2 * b.re) := by positivity
    rw [neg_div]
    dsimp only [σ]
    nlinarith
  have hin : ψ ((ρ : ℂ) * I) (σ : ℂ) z₀ ∈ Ξ := by
    rw [← hpz₀, ← hz₀_dp]
    exact hψ z₀ hz₀_ball
  exact hadm ρ σ hσ_le z₀ hz₀_ball hin

/-- Non-vacuity witness for `Complex.re_pos_of_differentialSubordination`:
with `Ξ = {w : ℂ | 1 / 2 < w.re}`, `ψ x y _ = x + y`, `b = 1`, and `p z = 1 + z / 4`, the
admissibility and inclusion hypotheses hold and yield `0 < (p z).re` on `Metric.ball 0 1`. -/
theorem exists_differentialSubordination_witness :
    ∃ (Ξ : Set ℂ) (b : ℂ) (ψ : ℂ → ℂ → ℂ → ℂ) (p : ℂ → ℂ),
      0 < b.re ∧
      (∀ ρ σ : ℝ, σ ≤ -‖b - (ρ : ℂ) * I‖ ^ 2 / (2 * b.re) →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) z ∉ Ξ) ∧
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = b ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ξ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) := by
  let Ξ : Set ℂ := {w : ℂ | 1 / 2 < w.re}
  let ψ : ℂ → ℂ → ℂ → ℂ := fun x y _ ↦ x + y
  let p : ℂ → ℂ := fun z ↦ 1 + z / 4
  have hadm : ∀ ρ σ : ℝ, σ ≤ -‖(1 : ℂ) - (ρ : ℂ) * I‖ ^ 2 / (2 * (1 : ℂ).re) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) z ∉ Ξ := by
    intro ρ σ hσ z _ hmem
    have hre : 1 / 2 < (((ρ : ℂ) * I) + (σ : ℂ)).re := hmem
    simp only [add_re, mul_I_re, ofReal_im, neg_zero, ofReal_re, zero_add] at hre
    have hnonneg : 0 ≤ ‖(1 : ℂ) - (ρ : ℂ) * I‖ ^ 2 := sq_nonneg _
    simp only [one_re] at hσ
    linarith
  have hp : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiable_const (1 : ℂ)).add (differentiable_id.div_const 4) |>.differentiableOn
  have hp0 : p 0 = 1 := by simp [p]
  have hψ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ξ := by
    intro z hz
    have hd : deriv p z = 1 / 4 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w / 4) (1 / 4) z := by
        simpa using (hasDerivAt_id z |>.div_const (4 : ℂ)).const_add 1
      exact h1.deriv
    have hval : ψ (p z) (z * deriv p z) z = 1 + z / 2 := by
      simp only [ψ, p, hd]
      ring
    change 1 / 2 < (ψ (p z) (z * deriv p z) z).re
    rw [hval, add_re, one_re, show (z / 2 : ℂ).re = z.re / 2 by simp [div_eq_mul_inv]]
    have hz_re : |z.re| < 1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    linarith [abs_lt.mp hz_re]
  exact ⟨Ξ, 1, ψ, p, by norm_num, hadm, hp, hp0, hψ,
    re_pos_of_differentialSubordination (by norm_num) hadm hp hp0 hψ⟩

/-- Sharpness counterexample: dropping boundary admissibility in
`Complex.re_pos_of_differentialSubordination` allows `p z = 1 - 2 * z` with `p 0 = 1` and
`ψ (p z) (z * deriv p z) z = 1 ∈ {w | 0 < w.re}` while `(p (3 / 4)).re = -1 / 2 ≤ 0`. -/
theorem not_forall_re_pos_of_drop_admissibility :
    ∃ (Ξ : Set ℂ) (b : ℂ) (ψ : ℂ → ℂ → ℂ → ℂ) (p : ℂ → ℂ),
      0 < b.re ∧ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = b ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ξ) ∧
      ¬ (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) := by
  let Ξ : Set ℂ := {w : ℂ | 0 < w.re}
  let ψ : ℂ → ℂ → ℂ → ℂ := fun x y _ ↦ x - y
  let p : ℂ → ℂ := fun z ↦ 1 - 2 * z
  refine ⟨Ξ, 1, ψ, p, by norm_num,
    ((differentiable_const 1).sub
      ((differentiable_const 2).mul differentiable_id)).differentiableOn,
    by simp [p], ?_, ?_⟩
  · intro z _
    have hd : deriv p z = -2 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - 2 * w) (-2) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub 1
      exact h1.deriv
    have hval : ψ (p z) (z * deriv p z) z = 1 := by
      simp only [ψ, p, hd]
      ring
    change 0 < (ψ (p z) (z * deriv p z) z).re
    rw [hval, one_re]
    exact zero_lt_one
  · intro h
    have hbad := h (3 / 4 : ℂ) (by rw [mem_ball_zero_iff]; norm_num)
    simp only [p] at hbad
    norm_num at hbad

end MillerMocanu

/-! ### Cayley–Carathéodory conformal bijection and half-plane subordination -/

section CayleySubordination

/-- `Complex.cayleyCaratheodoryKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem cayleyCaratheodoryKernel_injOn :
    Set.InjOn cayleyCaratheodoryKernel (Metric.ball (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : 1 - z₁ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)).ne_zero
  have h2 : 1 - z₂ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₂)).ne_zero
  rw [cayleyCaratheodoryKernel_apply, cayleyCaratheodoryKernel_apply, div_eq_div_iff h1 h2] at heq
  linear_combination heq / 2

/-- `Complex.cayleyCaratheodoryKernel` maps `Metric.ball (0 : ℂ) 1` into `{w : ℂ | 0 < w.re}`. -/
theorem cayleyCaratheodoryKernel_mapsTo_rightHalfPlane :
    Set.MapsTo cayleyCaratheodoryKernel (Metric.ball (0 : ℂ) 1) {w : ℂ | 0 < w.re} :=
  fun _ hz ↦ isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.cayleyCaratheodoryKernel` is the open
right half-plane `{w : ℂ | 0 < w.re}`. -/
theorem cayleyCaratheodoryKernel_image_ball :
    cayleyCaratheodoryKernel '' Metric.ball (0 : ℂ) 1 = {w : ℂ | 0 < w.re} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact cayleyCaratheodoryKernel_mapsTo_rightHalfPlane hz
  · intro hw
    have hw_pos : 0 < w.re := hw
    have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg re h0
      simp only [add_re, one_re, zero_re] at hre
      linarith
    let z : ℂ := (w - 1) / (w + 1)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, show z = (w - 1) / (w + 1) from rfl, norm_div,
        div_lt_one (norm_pos_iff.mpr hw1)]
      have hsq : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        simp only [normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im]
        linarith
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hz1 : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz_ball)).ne_zero
    refine ⟨z, hz_ball, ?_⟩
    rw [cayleyCaratheodoryKernel_apply]
    simp only [z]
    field_simp [hw1, hz1]
    ring

/-- **Right-half-plane subordination criterion.** For any `a : ℝ` with `0 < a` and any holomorphic
function `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, `f` is subordinate to
`z ↦ (a : ℂ) * z / (1 - z)` if and only if `-(a / 2) < (f z).re` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_mul_div_one_sub_iff {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    IsSubordinate f (fun z : ℂ ↦ (a : ℂ) * z / (1 - z)) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, -(a / 2) < (f z).re := by
  let g : ℂ → ℂ := fun z ↦ (a : ℂ) * z / (1 - z)
  have hg_eq : ∀ z : ℂ, z ≠ 1 → g z = ((a / 2 : ℝ) : ℂ) * (cayleyCaratheodoryKernel z - 1) := by
    intro z hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    rw [cayleyCaratheodoryKernel_apply]
    simp only [g, ofReal_div, ofReal_ofNat]
    field_simp [h1z]
    ring
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((differentiableOn_const (a : ℂ)).mul differentiableOn_id).div
      ((differentiableOn_const 1).sub differentiableOn_id)
      fun z hz ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_ne : z₁ ≠ 1 := fun h1 ↦ by
      have hm := mem_ball_zero_iff.mp hz₁; rw [h1, norm_one] at hm; linarith
    have hz₂_ne : z₂ ≠ 1 := fun h2 ↦ by
      have hm := mem_ball_zero_iff.mp hz₂; rw [h2, norm_one] at hm; linarith
    rw [hg_eq z₁ hz₁_ne, hg_eq z₂ hz₂_ne] at heq
    have ha2 : (((a / 2 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hck : cayleyCaratheodoryKernel z₁ = cayleyCaratheodoryKernel z₂ :=
      sub_left_inj.mp (mul_left_cancel₀ ha2 heq)
    exact cayleyCaratheodoryKernel_injOn hz₁ hz₂ hck
  have hg0 : g 0 = 0 := by simp [g]
  rw [isSubordinate_iff_of_injOn hf hg_diff hg_inj, hg0]
  refine ⟨fun ⟨_, hsub⟩ z hz ↦ ?_, fun hre ↦ ⟨hf0, ?_⟩⟩
  · obtain ⟨w, hw, hgw⟩ := hsub ⟨z, hz, rfl⟩
    have hw_ne : w ≠ 1 := fun h1 ↦ by
      have hm := mem_ball_zero_iff.mp hw; rw [h1, norm_one] at hm; linarith
    rw [← hgw, hg_eq w hw_ne]
    have hre_pos : 0 < (cayleyCaratheodoryKernel w).re :=
      cayleyCaratheodoryKernel_mapsTo_rightHalfPlane hw
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, one_re]
    nlinarith
  · rintro _ ⟨z, hz, rfl⟩
    let w : ℂ := ((2 / a : ℝ) : ℂ) * f z + 1
    have hw_re : 0 < w.re := by
      simp only [w, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re]
      have hfz := hre z hz
      have : (2 / a) * (f z).re > -1 := by
        calc (2 / a) * (f z).re > (2 / a) * -(a / 2) := by gcongr
          _ = -1 := by field_simp [ha.ne']
      linarith
    have himg : w ∈ cayleyCaratheodoryKernel '' Metric.ball (0 : ℂ) 1 := by
      rw [cayleyCaratheodoryKernel_image_ball]
      exact hw_re
    obtain ⟨u, hu, hku⟩ := himg
    have hu_ne : u ≠ 1 := fun h1 ↦ by
      have hm := mem_ball_zero_iff.mp hu; rw [h1, norm_one] at hm; linarith
    refine ⟨u, hu, ?_⟩
    rw [hg_eq u hu_ne, hku]
    simp only [w, add_sub_cancel_right]
    rw [← mul_assoc, ← ofReal_mul]
    have ha_mul : (a / 2) * (2 / a) = 1 := by field_simp [ha.ne']
    rw [ha_mul, ofReal_one, one_mul]

end CayleySubordination

end Complex
