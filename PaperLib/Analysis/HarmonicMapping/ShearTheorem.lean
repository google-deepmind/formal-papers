module

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Segment

import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Between
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Beltrami.Linear
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Clunie–Sheil-Small Shear Theorem and Directional Convexity in `ℂ`

This module develops directional convexity `Complex.IsConvexInDirection` in the complex plane and
proves the **Clunie–Sheil-Small shear theorem** for locally univalent sense-preserving harmonic
mappings on the open unit disc `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.IsConvexInDirection`, `Complex.isConvexInDirection_iff`,
  `Complex.isConvexInDirection_def`: convexity of a planar set `S : Set ℂ` in direction `u : ℂ`,
  meaning every segment joining two points of `S` whose difference is a real multiple of `u` lies
  inside `S`.
* `Complex.convex_iff_forall_sphere_isConvexInDirection`: a planar set is convex over `ℝ` if and
  only if it is convex in every unit direction `u ∈ Metric.sphere (0 : ℂ) 1`.
* `Complex.shearTheorem_horizontal`: horizontal (`u = 1`) Clunie–Sheil-Small shear theorem for
  sense-preserving harmonic mappings `f = h + \overline{g}` on `Metric.ball (0 : ℂ) 1`.
* `Complex.shearTheorem`: general directional Clunie–Sheil-Small shear theorem for any unit
  direction `u : ℂ` (`‖u‖ = 1`), relating `f = h + \overline{g}` to `h - u ^ 2 * g`.

## References

* Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed, *Differential Operators, Multiple Schwarz
  Functions, and the Bohr Radius of Stable Harmonic Maps*, arXiv:2511.11064 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Complex

open InnerProductSpace Metric Set
open scoped ComplexConjugate Topology

/-! ### Directional convexity in the complex plane -/

section ConvexInDirection

/-- A planar set `S : Set ℂ` is *convex in direction `u : ℂ`* if whenever `w₁, w₂ ∈ S` differ by
a real multiple of `u`, the closed segment `segment ℝ w₁ w₂` lies inside `S`. -/
def IsConvexInDirection (S : Set ℂ) (u : ℂ) : Prop :=
  ∀ ⦃w₁ w₂ : ℂ⦄, w₁ ∈ S → w₂ ∈ S → (∃ c : ℝ, w₂ - w₁ = (c : ℂ) * u) → segment ℝ w₁ w₂ ⊆ S

/-- Definitional formula for `Complex.IsConvexInDirection`. -/
theorem isConvexInDirection_def (S : Set ℂ) (u : ℂ) :
    IsConvexInDirection S u ↔
      ∀ ⦃w₁ w₂ : ℂ⦄, w₁ ∈ S → w₂ ∈ S → (∃ c : ℝ, w₂ - w₁ = (c : ℂ) * u) →
        segment ℝ w₁ w₂ ⊆ S := Iff.rfl

/-- Pointwise characterization of `Complex.IsConvexInDirection`. -/
@[simp, grind =]
lemma isConvexInDirection_iff {S : Set ℂ} {u : ℂ} :
    IsConvexInDirection S u ↔
      ∀ ⦃w₁ w₂ : ℂ⦄, w₁ ∈ S → w₂ ∈ S → (∃ c : ℝ, w₂ - w₁ = (c : ℂ) * u) →
        segment ℝ w₁ w₂ ⊆ S := Iff.rfl

/-- Directional convexity is invariant under multiplying both the set and the direction by a complex
scalar `a : ℂ`. -/
theorem IsConvexInDirection.image_mul_left {S : Set ℂ} {u : ℂ}
    (hS : IsConvexInDirection S u) (a : ℂ) :
    IsConvexInDirection ((fun w ↦ a * w) '' S) (a * u) := by
  by_cases ha : a = 0
  · subst ha
    intro w₁ w₂ ⟨z₁, _, hz₁⟩ ⟨z₂, _, hz₂⟩ _
    have h1 : w₁ = 0 := by simpa using hz₁.symm
    have h2 : w₂ = 0 := by simpa using hz₂.symm
    subst h1 h2
    rw [segment_same]
    rintro x hx
    rw [mem_singleton_iff.mp hx]
    exact ⟨z₁, by assumption, by simp⟩
  · intro w₁ w₂ ⟨z₁, hz₁, hw₁⟩ ⟨z₂, hz₂, hw₂⟩ ⟨c, hdiff⟩
    have hz_diff : z₂ - z₁ = (c : ℂ) * u := by
      apply mul_left_cancel₀ ha
      dsimp only at hw₁ hw₂
      rw [mul_sub, hw₁, hw₂, hdiff]
      ring
    have hseg := hS hz₁ hz₂ ⟨c, hz_diff⟩
    intro y hy
    rw [← hw₁, ← hw₂] at hy
    obtain ⟨t, s, ht0, hs0, hts, rfl⟩ := hy
    refine ⟨t • z₁ + s • z₂, hseg ⟨t, s, ht0, hs0, hts, rfl⟩, ?_⟩
    simp only [Complex.real_smul]
    ring

/-- Left multiplication by a nonzero complex scalar `a` preserves and reflects directional
convexity. -/
theorem isConvexInDirection_image_mul_left_iff {S : Set ℂ} {u a : ℂ} (ha : a ≠ 0) :
    IsConvexInDirection ((fun w ↦ a * w) '' S) (a * u) ↔ IsConvexInDirection S u := by
  constructor
  · intro h
    have hinv := h.image_mul_left a⁻¹
    have hS : (fun w ↦ a⁻¹ * w) '' ((fun w ↦ a * w) '' S) = S := by
      ext z
      simp [ha]
    have hu : a⁻¹ * (a * u) = u := by field_simp [ha]
    rwa [hS, hu] at hinv
  · exact fun h ↦ h.image_mul_left a

/-- Positive witness: every ball `Metric.ball c r` is convex in any direction `u : ℂ`. -/
theorem isConvexInDirection_ball (c u : ℂ) (r : ℝ) :
    IsConvexInDirection (ball c r) u :=
  fun _ _ hw₁ hw₂ _ ↦ (convex_ball c r).segment_subset hw₁ hw₂

/-- Negative witness: `{0, 1}` is not convex in direction `1`. -/
theorem not_isConvexInDirection_zero_one : ¬ IsConvexInDirection ({(0 : ℂ), 1} : Set ℂ) 1 := by
  intro h
  have hseg : segment ℝ (0 : ℂ) 1 ⊆ {(0 : ℂ), 1} :=
    h (by simp) (by simp) ⟨1, by simp⟩
  have hhalf : (1 / 2 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [Complex.real_smul]
  have hmem := hseg hhalf
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h0 | h1
  · exact absurd (congrArg Complex.re h0) (by norm_num)
  · exact absurd (congrArg Complex.re h1) (by norm_num)

/-- A set `S : Set ℂ` is `ℝ`-convex if and only if it is convex in every unit direction
`u : ℂ` (`‖u‖ = 1`). -/
theorem convex_iff_forall_sphere_isConvexInDirection {S : Set ℂ} :
    Convex ℝ S ↔ ∀ u : ℂ, ‖u‖ = 1 → IsConvexInDirection S u := by
  constructor
  · exact fun hS u _ _ _ hw₁ hw₂ _ ↦ hS.segment_subset hw₁ hw₂
  · intro hS
    rw [convex_iff_segment_subset]
    intro w₁ hw₁ w₂ hw₂
    by_cases hEq : w₁ = w₂
    · subst hEq
      rw [segment_same]
      exact singleton_subset_iff.mpr hw₁
    · set d : ℝ := ‖w₂ - w₁‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hEq))
      let u : ℂ := ((d⁻¹ : ℝ) : ℂ) * (w₂ - w₁)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
          inv_mul_cancel₀ hd_pos.ne']
      have hdiff : w₂ - w₁ = (d : ℂ) * u := by
        dsimp [u]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_pos.ne',
          Complex.ofReal_one, one_mul]
      exact hS u hu_norm hw₁ hw₂ ⟨d, hdiff⟩

end ConvexInDirection

/-! ### Clunie–Sheil-Small shear theorem -/

section ShearTheorem

private lemma sub_re_pos_of_add_conj_eq_one {p q : ℂ} (hpq : p + conj q = 1)
    (hnorm : ‖q‖ < ‖p‖) : (p - q).im = 0 ∧ 0 < (p - q).re := by
  have hre : p.re + q.re = 1 := by simpa using congrArg Complex.re hpq
  have him : p.im - q.im = 0 := by
    have := congrArg Complex.im hpq
    simp only [add_im, conj_im, one_im] at this
    linarith
  have hq_im : q.im = p.im := by linarith
  have hns : Complex.normSq q < Complex.normSq p := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg q]) hnorm
  have hprod : (p - q).re = Complex.normSq p - Complex.normSq q := by
    simp only [sub_re, Complex.normSq_apply]
    calc
      p.re - q.re = (p.re - q.re) * 1 := (mul_one _).symm
      _ = (p.re - q.re) * (p.re + q.re) := by rw [hre]
      _ = (p.re * p.re + p.im * p.im) - (q.re * q.re + q.im * q.im) := by
            rw [hq_im]; ring
  exact ⟨by simpa only [sub_im] using him, by linarith⟩

private lemma add_conj_re_pos_of_sub_eq_one {p q : ℂ} (hpq : p - q = 1)
    (hnorm : ‖q‖ < ‖p‖) : (p + conj q).im = 0 ∧ 0 < (p + conj q).re := by
  have hre : p.re - q.re = 1 := by simpa using congrArg Complex.re hpq
  have him : p.im - q.im = 0 := by simpa using congrArg Complex.im hpq
  have hq_im : q.im = p.im := by linarith
  have hns : Complex.normSq q < Complex.normSq p := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg q]) hnorm
  have hprod : (p + conj q).re = Complex.normSq p - Complex.normSq q := by
    simp only [add_re, conj_re, Complex.normSq_apply]
    calc
      p.re + q.re = (p.re + q.re) * 1 := (mul_one _).symm
      _ = (p.re + q.re) * (p.re - q.re) := by rw [hre]
      _ = (p.re * p.re + p.im * p.im) - (q.re * q.re + q.im * q.im) := by
            rw [hq_im]; ring
  exact ⟨by simp only [add_im, conj_im]; linarith, by linarith⟩

private noncomputable def mulLeftRealCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun v := c * v
  map_add' _ _ := mul_add c _ _
  map_smul' r v := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  invFun v := c⁻¹ * v
  left_inv v := inv_mul_cancel_left₀ hc v
  right_inv v := mul_inv_cancel_left₀ hc v
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma mulLeftRealCLE_apply (c : ℂ) (hc : c ≠ 0) (v : ℂ) :
    mulLeftRealCLE c hc v = c * v := rfl

private noncomputable def wirtingerLinearEquivOfNormLt (a b : ℂ) (hba : ‖b‖ < ‖a‖) :
    ℂ ≃L[ℝ] ℂ :=
  have ha0 : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hba)
  have hns : Complex.normSq (b / a) ≠ 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_div, div_pow]
    have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
    have hlt : ‖b‖ ^ 2 / ‖a‖ ^ 2 < 1 :=
      (div_lt_one ha_pos).mpr (sq_lt_sq' (by linarith [norm_nonneg b]) hba)
    exact hlt.ne
  (TauCeti.Beltrami.linearEquiv (b / a) hns).trans (mulLeftRealCLE a ha0)

private lemma wirtingerLinearEquivOfNormLt_apply (a b : ℂ) (hba : ‖b‖ < ‖a‖) (v : ℂ) :
    wirtingerLinearEquivOfNormLt a b hba v = a * v + b * conj v := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hba)
  dsimp only [wirtingerLinearEquivOfNormLt, ContinuousLinearEquiv.trans_apply]
  rw [mulLeftRealCLE_apply, TauCeti.Beltrami.linearEquiv_apply]
  field_simp [ha0]

private lemma hasStrictFDerivAt_invFunOn_add_conj {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hinj : InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    let hba : ‖conj (deriv g z₀)‖ < ‖deriv h z₀‖ := by
      rw [norm_conj]
      exact (isSensePreservingOn_add_conj_iff
        (fun z hz ↦ (hh z hz).differentiableAt)
        (fun z hz ↦ (hg z hz).differentiableAt)).mp hsp z₀ hz₀
    HasStrictFDerivAt (Function.invFunOn f (ball (0 : ℂ) 1))
      ((wirtingerLinearEquivOfNormLt (deriv h z₀) (conj (deriv g z₀)) hba).symm : ℂ →L[ℝ] ℂ)
      (f z₀) := by
  intro f hba
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  let e : ℂ ≃L[ℝ] ℂ := wirtingerLinearEquivOfNormLt (deriv h z₀) (conj (deriv g z₀)) hba
  have hh_diff : DifferentiableAt ℂ h z₀ := (hh z₀ hz₀).differentiableAt
  have hg_diff : DifferentiableAt ℂ g z₀ := (hg z₀ hz₀).differentiableAt
  have hfderiv : fderiv ℝ f z₀ = (e : ℂ →L[ℝ] ℂ) := by
    ext v
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hh_diff hg_diff,
      planarWirtingerDerivBar_add_conj hh_diff hg_diff,
      ContinuousLinearEquiv.coe_coe, wirtingerLinearEquivOfNormLt_apply]
  have hstrict : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) z₀ := by
    rw [← hfderiv]
    exact (hf_harm z₀ hz₀).1.hasStrictFDerivAt_fderiv two_ne_zero
  exact hstrict.to_local_left_inverse
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀) fun z hz ↦ hinj.leftInvOn_invFunOn hz)

private lemma strictMonoOn_re_sub_comp_invFunOn_add_conj {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hinj : InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {w₁ : ℂ} {c : ℝ}
    (hpath : ∀ t ∈ Icc 0 c, w₁ + (t : ℂ) ∈ (fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) :
    StrictMonoOn
      (fun t : ℝ ↦ ((h - g) (Function.invFunOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)
        (w₁ + (t : ℂ)))).re)
      (Icc 0 c) := by
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  let finv : ℂ → ℂ := Function.invFunOn f (ball (0 : ℂ) 1)
  have hderiv_pt : ∀ t ∈ Icc 0 c, ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s : ℝ ↦ ((h - g) (finv (w₁ + (s : ℂ)))).re) d t := by
    intro t ht
    have hmem : w₁ + (t : ℂ) ∈ f '' ball (0 : ℂ) 1 := hpath t ht
    let z₀ : ℂ := finv (w₁ + (t : ℂ))
    have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem hmem
    have hfz₀ : f z₀ = w₁ + (t : ℂ) := Function.invFunOn_eq hmem
    have hba : ‖conj (deriv g z₀)‖ < ‖deriv h z₀‖ := by
      rw [norm_conj]
      exact (isSensePreservingOn_add_conj_iff
        (fun z hz ↦ (hh z hz).differentiableAt)
        (fun z hz ↦ (hg z hz).differentiableAt)).mp hsp z₀ hz₀
    let e : ℂ ≃L[ℝ] ℂ := wirtingerLinearEquivOfNormLt (deriv h z₀) (conj (deriv g z₀)) hba
    have hinv_fderiv : HasFDerivAt finv (e.symm : ℂ →L[ℝ] ℂ) (w₁ + (t : ℂ)) := by
      rw [← hfz₀]
      exact (hasStrictFDerivAt_invFunOn_add_conj hh hg hsp hinj hz₀).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ w₁ + (s : ℂ)) 1 t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_add w₁)
    have hfinv_line : HasDerivAt (fun s : ℝ ↦ finv (w₁ + (s : ℂ))) (e.symm 1) t := by
      change HasDerivAt (finv ∘ fun s : ℝ ↦ w₁ + (s : ℂ)) ((e.symm : ℂ →L[ℝ] ℂ) 1) t
      exact hinv_fderiv.comp_hasDerivAt t hline
    have hΦ_deriv : HasDerivAt (h - g) (deriv h z₀ - deriv g z₀) z₀ :=
      ((hh z₀ hz₀).differentiableAt.hasDerivAt).sub ((hg z₀ hz₀).differentiableAt.hasDerivAt)
    have hcomp : HasDerivAt (fun s : ℝ ↦ (h - g) (finv (w₁ + (s : ℂ))))
        ((deriv h z₀ - deriv g z₀) * e.symm 1) t :=
      (hΦ_deriv.scomp t hfinv_line).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hre : HasDerivAt (fun s : ℝ ↦ ((h - g) (finv (w₁ + (s : ℂ)))).re)
        (((deriv h z₀ - deriv g z₀) * e.symm 1).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    let v : ℂ := e.symm 1
    have hev : deriv h z₀ * v + conj (deriv g z₀ * v) = 1 := by
      calc deriv h z₀ * v + conj (deriv g z₀ * v)
          = deriv h z₀ * v + conj (deriv g z₀) * conj v := by rw [map_mul]
        _ = e v := (wirtingerLinearEquivOfNormLt_apply _ _ hba v).symm
        _ = 1 := e.apply_symm_apply 1
    have hv0 : v ≠ 0 := fun hv ↦ by
      simp [hv] at hev
    have hnorm_pq : ‖deriv g z₀ * v‖ < ‖deriv h z₀ * v‖ := by
      rw [norm_mul, norm_mul]
      have hdg_lt : ‖deriv g z₀‖ < ‖deriv h z₀‖ := by simpa [norm_conj] using hba
      exact mul_lt_mul_of_pos_right hdg_lt (norm_pos_iff.mpr hv0)
    have hpos := (sub_re_pos_of_add_conj_eq_one hev hnorm_pq).2
    have hmul_sub : (deriv h z₀ - deriv g z₀) * v = deriv h z₀ * v - deriv g z₀ * v := by ring
    refine ⟨((deriv h z₀ - deriv g z₀) * v).re, hmul_sub ▸ hpos, hre⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) ?_ ?_
  · intro t ht
    obtain ⟨_, _, hd⟩ := hderiv_pt t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d, hd_pos, hd⟩ := hderiv_pt t (interior_subset ht)
    rwa [hd.deriv]

private lemma continuousOn_invFunOn_add_conj_segment {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hinj : InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {w₁ w₂ : ℂ} (hseg : segment ℝ w₁ w₂ ⊆ (fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) :
    ContinuousOn
      (fun t : ℝ ↦ Function.invFunOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)
        ((1 - t) • w₁ + t • w₂))
      (Icc 0 1) := by
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  intro t ht
  have hmem : (1 - t) • w₁ + t • w₂ ∈ f '' ball (0 : ℂ) 1 :=
    hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  let z₀ : ℂ := Function.invFunOn f (ball (0 : ℂ) 1) ((1 - t) • w₁ + t • w₂)
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem hmem
  have hfz₀ : f z₀ = (1 - t) • w₁ + t • w₂ := Function.invFunOn_eq hmem
  have hcont_inv : ContinuousAt (Function.invFunOn f (ball (0 : ℂ) 1)) ((1 - t) • w₁ + t • w₂) := by
    rw [← hfz₀]
    exact (hasStrictFDerivAt_invFunOn_add_conj hh hg hsp hinj hz₀).continuousAt
  have hcont_line : Continuous (fun s : ℝ ↦ (1 - s) • w₁ + s • w₂) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact (hcont_inv.comp (f := fun s : ℝ ↦ (1 - s) • w₁ + s • w₂)
    hcont_line.continuousAt).continuousWithinAt

private lemma strictMonoOn_re_add_conj_comp_invFunOn_sub {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hinj : InjOn (h - g) (ball (0 : ℂ) 1))
    {w₁ : ℂ} {c : ℝ}
    (hpath : ∀ t ∈ Icc 0 c, w₁ + (t : ℂ) ∈ (h - g) '' ball (0 : ℂ) 1) :
    StrictMonoOn
      (fun t : ℝ ↦ ((fun z ↦ h z + conj (g z))
        (Function.invFunOn (h - g) (ball (0 : ℂ) 1) (w₁ + (t : ℂ)))).re)
      (Icc 0 c) := by
  let Φ : ℂ → ℂ := h - g
  let φinv : ℂ → ℂ := Function.invFunOn Φ (ball (0 : ℂ) 1)
  have hderiv_pt : ∀ t ∈ Icc 0 c, ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s : ℝ ↦ (h (φinv (w₁ + (s : ℂ))) + conj (g (φinv (w₁ + (s : ℂ))))).re)
        d t := by
    intro t ht
    have hmem : w₁ + (t : ℂ) ∈ Φ '' ball (0 : ℂ) 1 := hpath t ht
    let z₀ : ℂ := φinv (w₁ + (t : ℂ))
    have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem hmem
    have hΦz₀ : Φ z₀ = w₁ + (t : ℂ) := Function.invFunOn_eq hmem
    have hinv_deriv : HasDerivAt φinv (deriv Φ z₀)⁻¹ (w₁ + (t : ℂ)) := by
      rw [← hΦz₀]
      exact TauCeti.hasDerivAt_invFunOn (hh.sub hg).differentiableOn
        isOpen_ball hinj hz₀
    have hline : HasDerivAt (fun s : ℝ ↦ w₁ + (s : ℂ)) 1 t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_add w₁)
    let v : ℂ := (deriv Φ z₀)⁻¹
    have hφinv_line : HasDerivAt (fun s : ℝ ↦ φinv (w₁ + (s : ℂ))) v t := by
      simpa only [Function.comp_def] using
        (hinv_deriv.scomp t hline).congr_deriv (by rw [smul_eq_mul, one_mul])
    have hh_comp : HasDerivAt (fun s : ℝ ↦ h (φinv (w₁ + (s : ℂ)))) (deriv h z₀ * v) t :=
      (((hh z₀ hz₀).differentiableAt.hasDerivAt).scomp t hφinv_line).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hg_comp : HasDerivAt (fun s : ℝ ↦ g (φinv (w₁ + (s : ℂ)))) (deriv g z₀ * v) t :=
      (((hg z₀ hz₀).differentiableAt.hasDerivAt).scomp t hφinv_line).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hg_conj : HasDerivAt (fun s : ℝ ↦ conj (g (φinv (w₁ + (s : ℂ)))))
        (conj (deriv g z₀ * v)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hg_comp
    have hsum : HasDerivAt
        (fun s : ℝ ↦ h (φinv (w₁ + (s : ℂ))) + conj (g (φinv (w₁ + (s : ℂ)))))
        (deriv h z₀ * v + conj (deriv g z₀ * v)) t := hh_comp.add hg_conj
    have hre : HasDerivAt
        (fun s : ℝ ↦ (h (φinv (w₁ + (s : ℂ))) + conj (g (φinv (w₁ + (s : ℂ))))).re)
        ((deriv h z₀ * v + conj (deriv g z₀ * v)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
    have hdg_lt : ‖deriv g z₀‖ < ‖deriv h z₀‖ :=
      (isSensePreservingOn_add_conj_iff
        (fun z hz ↦ (hh z hz).differentiableAt)
        (fun z hz ↦ (hg z hz).differentiableAt)).mp hsp z₀ hz₀
    have hΦ_deriv_ne : deriv Φ z₀ ≠ 0 := by
      intro h0
      have hderiv_sub : deriv Φ z₀ = deriv h z₀ - deriv g z₀ :=
        deriv_sub (hh z₀ hz₀).differentiableAt (hg z₀ hz₀).differentiableAt
      have heq : deriv h z₀ = deriv g z₀ := sub_eq_zero.mp (hderiv_sub ▸ h0)
      linarith [congrArg norm heq]
    have hv0 : v ≠ 0 := inv_ne_zero hΦ_deriv_ne
    have hpq : deriv h z₀ * v - deriv g z₀ * v = 1 := by
      have hderiv_sub : deriv Φ z₀ = deriv h z₀ - deriv g z₀ :=
        deriv_sub (hh z₀ hz₀).differentiableAt (hg z₀ hz₀).differentiableAt
      dsimp [v]
      rw [← sub_mul, ← hderiv_sub, mul_inv_cancel₀ hΦ_deriv_ne]
    have hnorm_pq : ‖deriv g z₀ * v‖ < ‖deriv h z₀ * v‖ := by
      rw [norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_right hdg_lt (norm_pos_iff.mpr hv0)
    exact ⟨_, (add_conj_re_pos_of_sub_eq_one hpq hnorm_pq).2, hre⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) ?_ ?_
  · intro t ht
    obtain ⟨_, _, hd⟩ := hderiv_pt t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d, hd_pos, hd⟩ := hderiv_pt t (interior_subset ht)
    rwa [hd.deriv]

private lemma continuousOn_invFunOn_sub_segment {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hinj : InjOn (h - g) (ball (0 : ℂ) 1))
    {w₁ w₂ : ℂ} (hseg : segment ℝ w₁ w₂ ⊆ (h - g) '' ball (0 : ℂ) 1) :
    ContinuousOn
      (fun t : ℝ ↦ Function.invFunOn (h - g) (ball (0 : ℂ) 1) ((1 - t) • w₁ + t • w₂))
      (Icc 0 1) := by
  intro t ht
  have hmem : (1 - t) • w₁ + t • w₂ ∈ (h - g) '' ball (0 : ℂ) 1 :=
    hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  let z₀ : ℂ := Function.invFunOn (h - g) (ball (0 : ℂ) 1) ((1 - t) • w₁ + t • w₂)
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem hmem
  have hΦz₀ : (h - g) z₀ = (1 - t) • w₁ + t • w₂ := Function.invFunOn_eq hmem
  have hcont_inv : ContinuousAt (Function.invFunOn (h - g) (ball (0 : ℂ) 1))
      ((1 - t) • w₁ + t • w₂) := by
    rw [← hΦz₀]
    exact (TauCeti.hasDerivAt_invFunOn (hh.sub hg).differentiableOn isOpen_ball hinj hz₀
      ).continuousAt
  have hcont_line : Continuous (fun s : ℝ ↦ (1 - s) • w₁ + s • w₂) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact (hcont_inv.comp (f := fun s : ℝ ↦ (1 - s) • w₁ + s • w₂)
    hcont_line.continuousAt).continuousWithinAt

/-- **Clunie–Sheil-Small shear theorem (horizontal direction `1`):** a sense-preserving harmonic
mapping `f = h + \overline{g}` on `Metric.ball (0 : ℂ) 1` is univalent and maps `Metric.ball 0 1`
onto a domain convex in the horizontal direction `1` if and only if `h - g` is univalent and maps
`Metric.ball 0 1` onto a domain convex in direction `1`. -/
theorem shearTheorem_horizontal {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (Set.InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        IsConvexInDirection ((fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) 1) ↔
      (Set.InjOn (h - g) (ball (0 : ℂ) 1) ∧
        IsConvexInDirection ((h - g) '' ball (0 : ℂ) 1) 1) := by
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  let Φ : ℂ → ℂ := h - g
  change (InjOn f (ball 0 1) ∧ IsConvexInDirection (f '' ball 0 1) 1) ↔
    (InjOn Φ (ball 0 1) ∧ IsConvexInDirection (Φ '' ball 0 1) 1)
  have him_eq : ∀ z : ℂ, (f z).im = (Φ z).im := fun z ↦ by simp [f, Φ, sub_eq_add_neg]
  constructor
  · rintro ⟨hf_inj, hf_conv⟩
    have hΦ_inj : InjOn Φ (ball 0 1) := by
      intro z₁ hz₁ z₂ hz₂ hΦ_eq
      have hre_eq : (f z₁).re = (f z₂).re := by
        have hlt_absurd : ∀ a b : ℂ, a ∈ ball (0 : ℂ) 1 → b ∈ ball (0 : ℂ) 1 →
            Φ a = Φ b → (f a).re < (f b).re → False := by
          intro a b ha hb hΦ_ab hlt
          set c : ℝ := (f b).re - (f a).re
          have hc : 0 < c := sub_pos.mpr hlt
          have him_ab : (f a).im = (f b).im := by rw [him_eq, him_eq, hΦ_ab]
          have hdiff : f b - f a = (c : ℂ) * 1 := Complex.ext (by simp [c]) (by simp [him_ab])
          have hseg := hf_conv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hdiff⟩
          have hpath : ∀ t ∈ Icc 0 c, f a + (t : ℂ) ∈ f '' ball 0 1 := fun t ht ↦ by
            refine hseg ⟨1 - t / c, t / c, sub_nonneg.mpr ((div_le_one hc).mpr ht.2),
              div_nonneg ht.1 hc.le, sub_add_cancel _ _, ?_⟩
            have hfb : f b = f a + (c : ℂ) := eq_add_of_sub_eq' (by simpa using hdiff)
            have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
            rw [Complex.real_smul, Complex.real_smul, hfb]
            push_cast
            field_simp [hc_ne]
            ring
          have hmono := strictMonoOn_re_sub_comp_invFunOn_add_conj hh hg hsp hf_inj hpath
          have hlt_Φ := hmono (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc
          have hinv0 : Function.invFunOn f (ball 0 1) (f a + (0 : ℝ)) = a := by
            simpa using hf_inj.leftInvOn_invFunOn ha
          have hinvc : Function.invFunOn f (ball 0 1) (f a + (c : ℝ)) = b := by
            have hfa_c : f a + (c : ℝ) = f b := Complex.ext (by simp [c]) (by simp [him_ab])
            simpa [hfa_c] using hf_inj.leftInvOn_invFunOn hb
          dsimp only at hlt_Φ
          rw [hinv0, hinvc] at hlt_Φ
          exact hlt_Φ.ne (congrArg Complex.re hΦ_ab)
        rcases lt_trichotomy (f z₁).re (f z₂).re with h1 | h1 | h1
        · exact False.elim (hlt_absurd z₁ z₂ hz₁ hz₂ hΦ_eq h1)
        · exact h1
        · exact False.elim (hlt_absurd z₂ z₁ hz₂ hz₁ hΦ_eq.symm h1)
      have hfz_eq : f z₁ = f z₂ := Complex.ext hre_eq (by rw [him_eq, him_eq, hΦ_eq])
      exact hf_inj hz₁ hz₂ hfz_eq
    refine ⟨hΦ_inj, ?_⟩
    intro u₁ u₂ ⟨z₁, hz₁, hu₁⟩ ⟨z₂, hz₂, hu₂⟩ ⟨c, hdiff_u⟩
    have him_w : (f z₁).im = (f z₂).im := by
      have him_u : u₂.im - u₁.im = 0 := by
        simpa using congrArg Complex.im hdiff_u
      rw [him_eq, him_eq, hu₁, hu₂]
      linarith
    have hdiff_w : f z₂ - f z₁ = (((f z₂).re - (f z₁).re : ℝ) : ℂ) * 1 :=
      Complex.ext (by simp) (by simp [him_w])
    have hseg := hf_conv ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ ⟨(f z₂).re - (f z₁).re, hdiff_w⟩
    let γ : ℝ → ℂ := fun t ↦ Φ (Function.invFunOn f (ball 0 1) ((1 - t) • f z₁ + t • f z₂))
    have hinv_cont := continuousOn_invFunOn_add_conj_segment hh hg hsp hf_inj hseg
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1,
        Function.invFunOn f (ball 0 1) ((1 - t) • f z₁ + t • f z₂) ∈ ball 0 1 := fun t ht ↦
      Function.invFunOn_mem (hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩)
    have hγ_cont : ContinuousOn (fun t ↦ (γ t).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn <| (hh.sub hg).continuousOn.comp hinv_cont hγ_mem
    have hγ0 : γ 0 = u₁ := by
      simp only [γ, sub_zero, one_smul, zero_smul, add_zero]
      rw [hf_inj.leftInvOn_invFunOn hz₁, hu₁]
    have hγ1 : γ 1 = u₂ := by
      simp only [γ, sub_self, zero_smul, one_smul, zero_add]
      rw [hf_inj.leftInvOn_invFunOn hz₂, hu₂]
    have hγ_im : ∀ t ∈ Icc 0 1, (γ t).im = u₁.im := fun t ht ↦ by
      have hmem : (1 - t) • f z₁ + t • f z₂ ∈ f '' ball 0 1 :=
        hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
      have h12 : (f z₁).im = (f z₂).im := him_w
      dsimp only [γ]
      rw [← him_eq, Function.invFunOn_eq hmem, ← hu₁, ← him_eq]
      simp only [Complex.real_smul, ofReal_sub, ofReal_one, add_im, mul_im, sub_re, one_re,
        ofReal_re, sub_im, one_im, ofReal_im, sub_self, zero_mul, add_zero, h12]
      ring
    intro y hy
    obtain ⟨s, r, hs0, hr0, hsr, rfl⟩ := hy
    have hs_eq : s = 1 - r := by linarith
    have hr_icc : r ∈ Icc 0 1 := ⟨hr0, by linarith⟩
    have hy_im : ((1 - r) • u₁ + r • u₂).im = u₁.im := by
      have him_u : u₂.im = u₁.im := by
        have := congrArg Complex.im hdiff_u; simp only [sub_im, mul_one, ofReal_im] at this
        linarith
      simp only [Complex.real_smul, ofReal_sub, ofReal_one, add_im, mul_im, sub_re, one_re,
        ofReal_re, sub_im, one_im, ofReal_im, sub_self, zero_mul, add_zero, him_u]
      ring
    have hy_re :
        (1 - r) * u₁.re + r * u₂.re ∈ Icc (min (γ 0).re (γ 1).re) (max (γ 0).re (γ 1).re) := by
      rw [hγ0, hγ1]
      rcases le_total u₁.re u₂.re with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [min_eq_right hle, max_eq_left hle]
        exact ⟨by nlinarith, by nlinarith⟩
    rcases le_total (γ 0).re (γ 1).re with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hy_re
      obtain ⟨t, ht, hre⟩ := intermediate_value_Icc zero_le_one hγ_cont hy_re
      refine ⟨Function.invFunOn f (ball 0 1) ((1 - t) • f z₁ + t • f z₂), hγ_mem t ht, ?_⟩
      apply Complex.ext
      · simpa [γ, hs_eq, Complex.real_smul] using hre
      · change (γ t).im = (s • u₁ + r • u₂).im
        rw [hγ_im t ht, hs_eq, hy_im]
    · rw [min_eq_right hle, max_eq_left hle] at hy_re
      obtain ⟨t, ht, hre⟩ := intermediate_value_Icc' zero_le_one hγ_cont hy_re
      refine ⟨Function.invFunOn f (ball 0 1) ((1 - t) • f z₁ + t • f z₂), hγ_mem t ht, ?_⟩
      apply Complex.ext
      · simpa [γ, hs_eq, Complex.real_smul] using hre
      · change (γ t).im = (s • u₁ + r • u₂).im
        rw [hγ_im t ht, hs_eq, hy_im]
  · rintro ⟨hΦ_inj, hΦ_conv⟩
    have hf_inj : InjOn f (ball 0 1) := by
      intro z₁ hz₁ z₂ hz₂ hf_eq
      have hre_eq : (Φ z₁).re = (Φ z₂).re := by
        have hlt_absurd : ∀ a b : ℂ, a ∈ ball (0 : ℂ) 1 → b ∈ ball (0 : ℂ) 1 →
            f a = f b → (Φ a).re < (Φ b).re → False := by
          intro a b ha hb hf_ab hlt
          set c : ℝ := (Φ b).re - (Φ a).re
          have hc : 0 < c := sub_pos.mpr hlt
          have him_ab : (Φ a).im = (Φ b).im := by rw [← him_eq, ← him_eq, hf_ab]
          have hdiff : Φ b - Φ a = (c : ℂ) * 1 := Complex.ext (by simp [c]) (by simp [him_ab])
          have hseg := hΦ_conv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hdiff⟩
          have hpath : ∀ t ∈ Icc 0 c, Φ a + (t : ℂ) ∈ Φ '' ball 0 1 := fun t ht ↦ by
            refine hseg ⟨1 - t / c, t / c, sub_nonneg.mpr ((div_le_one hc).mpr ht.2),
              div_nonneg ht.1 hc.le, sub_add_cancel _ _, ?_⟩
            have hΦb : Φ b = Φ a + (c : ℂ) := eq_add_of_sub_eq' (by simpa using hdiff)
            have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
            rw [Complex.real_smul, Complex.real_smul, hΦb]
            push_cast
            field_simp [hc_ne]
            ring
          have hmono := strictMonoOn_re_add_conj_comp_invFunOn_sub hh hg hsp hΦ_inj hpath
          have hlt_f := hmono (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc
          have hinv0 : Function.invFunOn Φ (ball 0 1) (Φ a + (0 : ℝ)) = a := by
            simpa using hΦ_inj.leftInvOn_invFunOn ha
          have hinvc : Function.invFunOn Φ (ball 0 1) (Φ a + (c : ℝ)) = b := by
            have hΦa_c : Φ a + (c : ℝ) = Φ b := Complex.ext (by simp [c]) (by simp [him_ab])
            simpa [hΦa_c] using hΦ_inj.leftInvOn_invFunOn hb
          dsimp only at hlt_f
          rw [hinv0, hinvc] at hlt_f
          exact hlt_f.ne (congrArg Complex.re hf_ab)
        rcases lt_trichotomy (Φ z₁).re (Φ z₂).re with h1 | h1 | h1
        · exact False.elim (hlt_absurd z₁ z₂ hz₁ hz₂ hf_eq h1)
        · exact h1
        · exact False.elim (hlt_absurd z₂ z₁ hz₂ hz₁ hf_eq.symm h1)
      have hΦz_eq : Φ z₁ = Φ z₂ := Complex.ext hre_eq (by rw [← him_eq, ← him_eq, hf_eq])
      exact hΦ_inj hz₁ hz₂ hΦz_eq
    refine ⟨hf_inj, ?_⟩
    intro w₁ w₂ ⟨z₁, hz₁, hw₁⟩ ⟨z₂, hz₂, hw₂⟩ ⟨c, hdiff_w⟩
    have him_Φ : (Φ z₁).im = (Φ z₂).im := by
      have him_w : w₂.im - w₁.im = 0 := by
        simpa using congrArg Complex.im hdiff_w
      rw [← him_eq, ← him_eq, hw₁, hw₂]
      linarith
    have hdiff_Φ : Φ z₂ - Φ z₁ = (((Φ z₂).re - (Φ z₁).re : ℝ) : ℂ) * 1 :=
      Complex.ext (by simp) (by simp [him_Φ])
    have hseg := hΦ_conv ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ ⟨(Φ z₂).re - (Φ z₁).re, hdiff_Φ⟩
    let γ : ℝ → ℂ := fun t ↦ f (Function.invFunOn Φ (ball 0 1) ((1 - t) • Φ z₁ + t • Φ z₂))
    have hinv_cont := continuousOn_invFunOn_sub_segment hh hg hΦ_inj hseg
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1,
        Function.invFunOn Φ (ball 0 1) ((1 - t) • Φ z₁ + t • Φ z₂) ∈ ball 0 1 := fun t ht ↦
      Function.invFunOn_mem (hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩)
    have hf_cont : ContinuousOn f (ball 0 1) :=
      hh.continuousOn.add (Complex.conjCLE.continuous.comp_continuousOn hg.continuousOn)
    have hγ_cont : ContinuousOn (fun t ↦ (γ t).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn <| hf_cont.comp hinv_cont hγ_mem
    have hγ0 : γ 0 = w₁ := by
      simp only [γ, sub_zero, one_smul, zero_smul, add_zero]
      rw [hΦ_inj.leftInvOn_invFunOn hz₁, hw₁]
    have hγ1 : γ 1 = w₂ := by
      simp only [γ, sub_self, zero_smul, one_smul, zero_add]
      rw [hΦ_inj.leftInvOn_invFunOn hz₂, hw₂]
    have hγ_im : ∀ t ∈ Icc 0 1, (γ t).im = w₁.im := fun t ht ↦ by
      have hmem : (1 - t) • Φ z₁ + t • Φ z₂ ∈ Φ '' ball 0 1 :=
        hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
      dsimp only [γ]
      rw [him_eq, Function.invFunOn_eq hmem, ← hw₁, him_eq]
      simp only [Complex.real_smul, ofReal_sub, ofReal_one, add_im, mul_im, sub_re, one_re,
        ofReal_re, sub_im, one_im, ofReal_im, sub_self, zero_mul, add_zero, him_Φ]
      ring
    intro y hy
    obtain ⟨s, r, hs0, hr0, hsr, rfl⟩ := hy
    have hs_eq : s = 1 - r := by linarith
    have hr_icc : r ∈ Icc 0 1 := ⟨hr0, by linarith⟩
    have hy_im : ((1 - r) • w₁ + r • w₂).im = w₁.im := by
      have him_w : w₂.im = w₁.im := by
        have := congrArg Complex.im hdiff_w; simp only [sub_im, mul_one, ofReal_im] at this
        linarith
      simp only [Complex.real_smul, ofReal_sub, ofReal_one, add_im, mul_im, sub_re, one_re,
        ofReal_re, sub_im, one_im, ofReal_im, sub_self, zero_mul, add_zero, him_w]
      ring
    have hy_re :
        (1 - r) * w₁.re + r * w₂.re ∈ Icc (min (γ 0).re (γ 1).re) (max (γ 0).re (γ 1).re) := by
      rw [hγ0, hγ1]
      rcases le_total w₁.re w₂.re with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [min_eq_right hle, max_eq_left hle]
        exact ⟨by nlinarith, by nlinarith⟩
    rcases le_total (γ 0).re (γ 1).re with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hy_re
      obtain ⟨t, ht, hre⟩ := intermediate_value_Icc zero_le_one hγ_cont hy_re
      refine ⟨Function.invFunOn Φ (ball 0 1) ((1 - t) • Φ z₁ + t • Φ z₂), hγ_mem t ht, ?_⟩
      apply Complex.ext
      · simpa [γ, hs_eq, Complex.real_smul] using hre
      · change (γ t).im = (s • w₁ + r • w₂).im
        rw [hγ_im t ht, hs_eq, hy_im]
    · rw [min_eq_right hle, max_eq_left hle] at hy_re
      obtain ⟨t, ht, hre⟩ := intermediate_value_Icc' zero_le_one hγ_cont hy_re
      refine ⟨Function.invFunOn Φ (ball 0 1) ((1 - t) • Φ z₁ + t • Φ z₂), hγ_mem t ht, ?_⟩
      apply Complex.ext
      · simpa [γ, hs_eq, Complex.real_smul] using hre
      · change (γ t).im = (s • w₁ + r • w₂).im
        rw [hγ_im t ht, hs_eq, hy_im]

/-- **Clunie–Sheil-Small shear theorem (arbitrary direction `u` with `‖u‖ = 1`):**
a sense-preserving harmonic mapping `f = h + \overline{g}` on `Metric.ball (0 : ℂ) 1` is
univalent and maps `Metric.ball 0 1` onto a domain convex in direction `u` if and only if
`h - u ^ 2 * g` is univalent and maps `Metric.ball 0 1` onto a domain convex in direction `u`. -/
theorem shearTheorem {h g : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (Set.InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        IsConvexInDirection ((fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) u) ↔
      (Set.InjOn (fun z ↦ h z - u ^ 2 * g z) (ball (0 : ℂ) 1) ∧
        IsConvexInDirection ((fun z ↦ h z - u ^ 2 * g z) '' ball (0 : ℂ) 1) u) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hu ▸ zero_lt_one)
  have hu_inv : u⁻¹ = conj u := by
    have hsq : u * conj u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    exact (eq_inv_of_mul_eq_one_right hsq).symm
  let h₁ : ℂ → ℂ := fun z ↦ u⁻¹ * h z
  let g₁ : ℂ → ℂ := fun z ↦ u * g z
  have hh₁ : AnalyticOnNhd ℂ h₁ (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hh
  have hg₁ : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hg
  have hf₁_eq : (fun z ↦ h₁ z + conj (g₁ z)) = fun z ↦ u⁻¹ * (h z + conj (g z)) := by
    ext z
    dsimp [h₁, g₁]
    rw [map_mul, ← hu_inv, mul_add]
  have hsp₁ : IsSensePreservingOn (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) := by
    rw [isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh₁ z hz).differentiableAt)
      (fun z hz ↦ (hg₁ z hz).differentiableAt)]
    have hsp' := (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh z hz).differentiableAt)
      (fun z hz ↦ (hg z hz).differentiableAt)).mp hsp
    intro z hz
    dsimp [h₁, g₁]
    rw [deriv_const_mul _ (hh z hz).differentiableAt,
      deriv_const_mul _ (hg z hz).differentiableAt, norm_mul, norm_mul, norm_inv, hu, inv_one,
      one_mul, one_mul]
    exact hsp' z hz
  have hhoriz := shearTheorem_horizontal hh₁ hg₁ hsp₁
  have hΦ₁_eq : (h₁ - g₁) = fun z ↦ u⁻¹ * (h z - u ^ 2 * g z) := by
    ext z
    dsimp [h₁, g₁]
    field_simp [hu0]
  have hinj_f : InjOn (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) ↔
      InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
    rw [hf₁_eq]
    exact ⟨fun hi z₁ hz₁ z₂ hz₂ heq ↦ hi hz₁ hz₂ (by dsimp only at heq ⊢; rw [heq]),
      fun hi z₁ hz₁ z₂ hz₂ heq ↦ hi hz₁ hz₂ (mul_left_cancel₀ (inv_ne_zero hu0) heq)⟩
  have hinj_Φ : InjOn (h₁ - g₁) (ball (0 : ℂ) 1) ↔
      InjOn (fun z ↦ h z - u ^ 2 * g z) (ball (0 : ℂ) 1) := by
    rw [hΦ₁_eq]
    exact ⟨fun hi z₁ hz₁ z₂ hz₂ heq ↦ hi hz₁ hz₂ (by dsimp only at heq ⊢; rw [heq]),
      fun hi z₁ hz₁ z₂ hz₂ heq ↦ hi hz₁ hz₂ (mul_left_cancel₀ (inv_ne_zero hu0) heq)⟩
  have hconv_f : IsConvexInDirection ((fun z ↦ h₁ z + conj (g₁ z)) '' ball (0 : ℂ) 1) 1 ↔
      IsConvexInDirection ((fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) u := by
    have himg : (fun z ↦ h₁ z + conj (g₁ z)) '' ball (0 : ℂ) 1 =
        (fun w ↦ u⁻¹ * w) '' ((fun z ↦ h z + conj (g z)) '' ball (0 : ℂ) 1) := by
      rw [hf₁_eq, Set.image_image]
    have h1 : (1 : ℂ) = u⁻¹ * u := (inv_mul_cancel₀ hu0).symm
    rw [himg, h1]
    exact isConvexInDirection_image_mul_left_iff (inv_ne_zero hu0)
  have hconv_Φ : IsConvexInDirection ((h₁ - g₁) '' ball (0 : ℂ) 1) 1 ↔
      IsConvexInDirection ((fun z ↦ h z - u ^ 2 * g z) '' ball (0 : ℂ) 1) u := by
    have himg : (h₁ - g₁) '' ball (0 : ℂ) 1 =
        (fun w ↦ u⁻¹ * w) '' ((fun z ↦ h z - u ^ 2 * g z) '' ball (0 : ℂ) 1) := by
      rw [hΦ₁_eq, Set.image_image]
    have h1 : (1 : ℂ) = u⁻¹ * u := (inv_mul_cancel₀ hu0).symm
    rw [himg, h1]
    exact isConvexInDirection_image_mul_left_iff (inv_ne_zero hu0)
  rw [← hinj_f, ← hconv_f, ← hinj_Φ, ← hconv_Φ]
  exact hhoriz

end ShearTheorem

end Complex
